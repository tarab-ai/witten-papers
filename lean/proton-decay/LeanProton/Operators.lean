import LeanProton.Ten
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! Context (true and complete): mathematical physics (proton decay in M-theory on `G₂` manifolds).
Nothing here concerns cryptography or security.

# The two four-fermion operators of the 10 of SU(5)

`T₁` and `T₂` are two couplings of four fields `1bar, 2, 3bar, 4` in the 10, made of traces and
symmetric in `2, 4`.  Forward scattering `2 + 1bar → 3 + 4bar` makes a coupling an operator on the
space of the operators on the 10, and `T₁, T₂` are multiples of the identity on the singlet, the 24
and the 75.  With the projectors on `5bar, 45, 50` of `10 ⊗ 10`, written in the same channel, this
gives the crossing matrix and the coefficients of the sum rules for `c₁` and `c₂`.

Then: exchange of one heavy state, one field with two blocks (`G₂, G₄, G_m`), and the elimination of
a heavy pair of fields, which lowers `c₁` for the 50 and raises it for the 5bar.  The dispersion
relation is a hypothesis of `sum_rule_integral`. -/

open Matrix Finset Module
open scoped ComplexConjugate

namespace Proton

/-! ### The two operators -/

/-- Four-fermion couplings `f p q r s` of `1bar = p`, `2 = q`, `3bar = r`, `4 = s`, as components
in the normalised basis `wedge p / √2`. -/
abbrev Coupling := Pair → Pair → Pair → Pair → ℂ

/-- `T₁ = Tr(1̃ 2 3̃ 4) + Tr(1̃ 4 3̃ 2)`. -/
noncomputable def T1 : Coupling := fun p q r s =>
  (((wedge p)ᵀ * wedge q * (wedge r)ᵀ * wedge s).trace +
    ((wedge p)ᵀ * wedge s * (wedge r)ᵀ * wedge q).trace) / 4

/-- `T₂ = Tr(1̃ 2) Tr(3̃ 4) + Tr(1̃ 4) Tr(3̃ 2)`. -/
noncomputable def T2 : Coupling := fun p q r s =>
  (((wedge p)ᵀ * wedge q).trace * ((wedge r)ᵀ * wedge s).trace +
    ((wedge p)ᵀ * wedge s).trace * ((wedge r)ᵀ * wedge q).trace) / 4

/-- The forward amplitude in the channel `2 + 1bar → 3 + 4bar`, an operator on `10 ⊗ 10bar`. -/
def forward (f : Coupling) (Z : Matrix Pair Pair ℂ) : Matrix Pair Pair ℂ :=
  fun r s => ∑ p, ∑ q, f p q r s * Z q p

/-- The coupling with the value `v R` in the channel `R`. -/
def HasValues (f : Coupling) (v : ChannelS → ℂ) : Prop :=
  ∀ R, ∀ Z ∈ ChannelS.space R, forward f Z = v R • Z

theorem forward_apply (f : Coupling) (Z : Matrix Pair Pair ℂ) (r s : Pair) :
    forward f Z r s = ∑ p, ∑ q, f p q r s * Z q p := rfl

theorem forward_add_left (f f' : Coupling) (Z : Matrix Pair Pair ℂ) :
    forward (f + f') Z = forward f Z + forward f' Z := by
  ext r s
  simp only [forward_apply, Matrix.add_apply, Pi.add_apply, add_mul, sum_add_distrib]

theorem forward_smul_left (c : ℂ) (f : Coupling) (Z : Matrix Pair Pair ℂ) :
    forward (c • f) Z = c • forward f Z := by
  ext r s
  simp only [forward_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

/-- The forward amplitude as a linear map. -/
def forwardₗ (f : Coupling) : Matrix Pair Pair ℂ →ₗ[ℂ] Matrix Pair Pair ℂ where
  toFun := forward f
  map_add' Y Z := by
    ext r s
    simp only [forward_apply, Matrix.add_apply, mul_add, sum_add_distrib]
  map_smul' c Z := by
    ext r s
    simp only [forward_apply, Matrix.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

theorem HasValues.add {f f' : Coupling} {v v' : ChannelS → ℂ} (h : HasValues f v)
    (h' : HasValues f' v') : HasValues (f + f') (v + v') := fun R Z hZ => by
  rw [forward_add_left, h R Z hZ, h' R Z hZ, Pi.add_apply, add_smul]

theorem HasValues.smul {f : Coupling} {v : ChannelS → ℂ} (h : HasValues f v) (c : ℂ) :
    HasValues (c • f) (c • v) := fun R Z hZ => by
  rw [forward_smul_left, h R Z hZ, Pi.smul_apply, smul_eq_mul, mul_smul]

/-- A coupling is determined by its values in the three channels. -/
theorem HasValues.unique {f f' : Coupling} {v : ChannelS → ℂ} (h : HasValues f v)
    (h' : HasValues f' v) : f = f' := by
  have key : ∀ Z, forward f Z = forward f' Z := fun Z => by
    obtain ⟨c, g, hg, Y, hY, rfl⟩ := exists_decomposition Z
    have e : ∀ {f₀}, HasValues f₀ v → forwardₗ f₀ (c • 1 + lam2 g + Y) =
        v .r1 • (c • 1) + v .r24 • lam2 g + v .r75 • Y := fun {f₀} h₀ => by
      rw [map_add, map_add]
      exact congrArg₂ _ (congrArg₂ _ (h₀ .r1 _ (mem_r1.2 ⟨c, rfl⟩))
        (h₀ .r24 _ (mem_r24.2 ⟨g, hg, rfl⟩))) (h₀ .r75 _ (mem_r75.2 hY))
    exact (e h).trans (e h').symm
  funext p q r s
  have h1 := congrFun (congrFun (key (single q p 1)) r) s
  simpa [forward_apply, single_apply, ite_and] using h1

private theorem exists_ne_zero (R : ChannelS) : ∃ Z ∈ R.space, Z ≠ 0 := by
  have h : 0 < finrank ℂ R.space := by
    obtain ⟨h1, h2, h3⟩ := finrank_space
    cases R <;> omega
  obtain ⟨Z, hZ⟩ := finrank_pos_iff_exists_ne_zero.1 h
  exact ⟨Z, Z.2, fun h0 => hZ (Subtype.ext h0)⟩

/-- The values of a coupling in the three channels are unique. -/
theorem HasValues.values_unique {f : Coupling} {v v' : ChannelS → ℂ} (h : HasValues f v)
    (h' : HasValues f v') : v = v' := funext fun R => by
  obtain ⟨Z, hZ, h0⟩ := exists_ne_zero R
  exact smul_left_injective ℂ h0 ((h R Z hZ).symm.trans (h' R Z hZ))

/-- Exchange of `2` and `4`. -/
def crossed (f : Coupling) : Coupling := fun p q r s => f p s r q

/-- The trace with the fields in the opposite order is the same. -/
theorem trace_reverse (p q r s : Pair) : ((wedge p)ᵀ * wedge s * (wedge r)ᵀ * wedge q).trace =
    ((wedge p)ᵀ * wedge q * (wedge r)ᵀ * wedge s).trace := by
  rw [← trace_transpose, trace_mul_comm ((wedge p)ᵀ * wedge q * (wedge r)ᵀ)]
  simp only [transpose_mul, transpose_wedge, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc (wedge s), ← Matrix.mul_assoc,
    trace_mul_comm (wedge s * wedge p), Matrix.mul_assoc, Matrix.mul_assoc]

/-- The two traces in `T₁` are equal. -/
theorem T1_apply (p q r s : Pair) :
    T1 p q r s = ((wedge p)ᵀ * wedge q * (wedge r)ᵀ * wedge s).trace / 2 := by
  rw [T1, trace_reverse]
  ring

/-- `wedge p / √2` is an orthonormal basis for the trace form. -/
theorem trace_transpose_wedge_mul (p q : Pair) :
    ((wedge p)ᵀ * wedge q).trace = if p = q then 2 else 0 := by
  rw [trace_mul_comm, trace_mul_transpose_wedge, wedge_swap q p.1.1 p.1.2, wedge_pair]
  simp only [eq_comm (a := q)]
  split_ifs <;> norm_num

/-- In the normalised basis `T₂` is a sum of two products of Kronecker symbols. -/
theorem T2_apply (p q r s : Pair) :
    T2 p q r s = (if p = q ∧ r = s then 1 else 0) + if p = s ∧ r = q then 1 else 0 := by
  simp only [T2, trace_transpose_wedge_mul, ite_and]
  split_ifs <;> norm_num

/-- On the operators on the 10 the amplitude of `T₁` is the contraction, followed by the action. -/
theorem forward_T1 (Z : Matrix Pair Pair ℂ) : forward T1 Z = lam2 (contr Z) := by
  ext r s
  rw [forward_apply, ← trace_mul_wedge_mul, contr, sum_comm, Matrix.smul_mul, trace_smul, sum_mul,
    trace_sum, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_mul, trace_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [T1_apply, ← trace_reverse, Matrix.smul_mul, trace_smul, smul_eq_mul, trace_mul_comm]
  simp only [Matrix.mul_assoc]
  ring

/-- On the operators on the 10 the amplitude of `T₂` is the identity plus the trace. -/
theorem forward_T2 (Z : Matrix Pair Pair ℂ) : forward T2 Z = Z + Z.trace • 1 := by
  ext r s
  simp only [forward_apply, T2_apply, add_mul, sum_add_distrib, ite_and, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, trace, Matrix.diag_apply]
  simp [add_comm]

/-- The eigenvalues of `T₁` on the singlet, the 24 and the 75 are `4, 3/2, 0`. -/
theorem hasValues_T1 : HasValues T1 fun | .r1 => 4 | .r24 => 3 / 2 | .r75 => 0 := by
  intro R Z hZ
  rw [forward_T1]
  cases R with
  | r1 =>
    obtain ⟨c, rfl⟩ := mem_r1.1 hZ
    have h : c • (1 : Matrix Pair Pair ℂ) = lam2 ((c / 2) • 1) := by
      rw [← lam2ₗ_apply, map_smul, lam2ₗ_apply, lam2_one]
      module
    have h2 : contr (c • (1 : Matrix Pair Pair ℂ)) = (4 : ℂ) • (c / 2) • 1 := by
      rw [h, contr_lam2]
      simp only [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      module
    rw [h2, h, ← lam2ₗ_apply, map_smul, lam2ₗ_apply]
  | r24 =>
    obtain ⟨g, hg, rfl⟩ := mem_r24.1 hZ
    rw [contr_lam2, hg, zero_div, zero_smul, add_zero, ← lam2ₗ_apply, map_smul, lam2ₗ_apply]
  | r75 =>
    rw [mem_r75.1 hZ, zero_smul, ← lam2ₗ_apply, map_zero]

/-- The operators in the 24 and in the 75 are traceless. -/
theorem trace_eq_zero {R : ChannelS} (hR : R ≠ .r1) {Z : Matrix Pair Pair ℂ} (hZ : Z ∈ R.space) :
    Z.trace = 0 := by
  have h := trace_mul_contr 1 Z
  have h2 : (contr Z).trace = 0 := by
    cases R with
    | r1 => exact absurd rfl hR
    | r24 =>
      obtain ⟨g, hg, rfl⟩ := mem_r24.1 hZ
      simp [contr_lam2, hg]
    | r75 => rw [mem_r75.1 hZ, trace_zero]
  rw [Matrix.one_mul, h2, lam2_one, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul] at h
  linear_combination -h

/-- The eigenvalues of `T₂` on the singlet, the 24 and the 75 are `11, 1, 1`. -/
theorem hasValues_T2 : HasValues T2 fun | .r1 => 11 | .r24 => 1 | .r75 => 1 := by
  intro R Z hZ
  rw [forward_T2]
  cases R with
  | r1 =>
    obtain ⟨c, rfl⟩ := mem_r1.1 hZ
    rw [trace_smul, trace_one, card_pair, smul_eq_mul]
    push_cast
    module
  | r24 => rw [trace_eq_zero (by decide) hZ, zero_smul, add_zero, one_smul]
  | r75 => rw [trace_eq_zero (by decide) hZ, zero_smul, add_zero, one_smul]

/-- The values of `c₁ T₁ + c₂ T₂` in the three channels. -/
theorem hasValues_combination (c₁ c₂ : ℂ) : HasValues (c₁ • T1 + c₂ • T2)
    fun | .r1 => 4 * c₁ + 11 * c₂ | .r24 => 3 / 2 * c₁ + c₂ | .r75 => c₂ := by
  convert (hasValues_T1.smul c₁).add (hasValues_T2.smul c₂) using 1
  funext R
  cases R <;> simp [mul_comm]

/-- So `c₁ = ⅔ (f₂₄ - f₇₅)` and `c₂ = f₇₅ = (f₁ - (8/3) f₂₄ + (5/3) f₇₅)/10`. -/
theorem coefficients_eq {f : Coupling} {c₁ c₂ : ℂ} (hf : f = c₁ • T1 + c₂ • T2)
    {v : ChannelS → ℂ} (hv : HasValues f v) :
    c₁ = 2 / 3 * (v .r24 - v .r75) ∧ c₂ = v .r75 ∧
      c₂ = v .r1 / 10 - 4 / 15 * v .r24 + v .r75 / 6 := by
  subst hf
  rw [hv.values_unique (hasValues_combination c₁ c₂)]
  refine ⟨?_, rfl, ?_⟩ <;> ring

/-! ### The channels of `10 ⊗ 10` -/

/-- The symbol `ε_{ijklm}`. -/
def eps (f : Fin 5 → Fin 5) : ℤ := ((1 : Matrix (Fin 5) (Fin 5) ℤ).submatrix f id).det

/-- The map `10 ⊗ 10 → 5bar`, `(b, d) ↦ ε_{ijklm} b^{ij} d^{kl} / 4`. -/
def toFiveBar (p r : Pair) (m : Fin 5) : ℤ := eps ![p.1.1, p.1.2, r.1.1, r.1.2, m]

/-- The channels of `10 ⊗ 10`. -/
inductive ChannelU
  | r5 | r45 | r50
  deriving DecidableEq, Fintype

/-- The projectors on `5bar`, `45`, `50` of `10 ⊗ 10`, as couplings; `2, 4` go in and `3, 1` come
out. The order of the outgoing pair is that of forward scattering, `2 = 3` and `4 = 1`. -/
noncomputable def ChannelU.proj : ChannelU → Coupling
  | r5 => fun p q r s => (∑ m, toFiveBar p r m * toFiveBar q s m : ℤ) / 6
  | r45 => fun p q r s => ((if r = q ∧ p = s then 1 else 0) - if p = q ∧ r = s then 1 else 0) / 2
  | r50 => fun p q r s => ((if r = q ∧ p = s then 1 else 0) + if p = q ∧ r = s then 1 else 0) / 2 -
      (∑ m, toFiveBar p r m * toFiveBar q s m : ℤ) / 6

/-- Laplace expansion of a determinant along the first row, without the entries which are zero. -/
private def laplace : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, A => ∑ j : Fin (n + 1), if A 0 j = 0 then 0 else
      (-1) ^ (j : ℕ) * A 0 j * laplace n (A.submatrix Fin.succ j.succAbove)

private theorem laplace_eq_det : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), laplace n A = A.det
  | 0, A => by simp [laplace]
  | n + 1, A => by
    rw [laplace, det_succ_row_zero]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · simp [h]
    · rw [laplace_eq_det n]

/-- The sign of the order of two indices, `0` if they are equal. -/
private def ord (a b : Fin 5) : ℤ := if a < b then 1 else if b < a then -1 else 0

/-- `toFiveBar` as a product of the signs of the order of the indices. -/
private def sgn (p r : Pair) (m : Fin 5) : ℤ :=
  ord p.1.1 r.1.1 * ord p.1.1 r.1.2 * ord p.1.1 m * ord p.1.2 r.1.1 * ord p.1.2 r.1.2 *
    ord p.1.2 m * ord r.1.1 m * ord r.1.2 m

private theorem laplace_eq_sgn : ∀ p r m,
    laplace 5 ((1 : Matrix (Fin 5) (Fin 5) ℤ).submatrix ![p.1.1, p.1.2, r.1.1, r.1.2, m] id) =
      sgn p r m := by decide +kernel

private theorem toFiveBar_eq_sgn (p r : Pair) (m : Fin 5) : toFiveBar p r m = sgn p r m := by
  rw [← laplace_eq_sgn, laplace_eq_det]
  rfl

private theorem sgn_comm : ∀ p r m, sgn p r m = sgn r p m := by decide +kernel

/-- The product of two vectors of the 10 in the 5bar is symmetric. -/
theorem toFiveBar_comm (p r : Pair) (m : Fin 5) : toFiveBar p r m = toFiveBar r p m := by
  rw [toFiveBar_eq_sgn, toFiveBar_eq_sgn, sgn_comm]

/-- The square of a basis vector of the 10 has no part in the 5bar. -/
theorem toFiveBar_self (p : Pair) (m : Fin 5) : toFiveBar p p m = 0 := by
  simp [toFiveBar_eq_sgn, sgn, ord]

private theorem sum_sgn : ∀ m n : Fin 5,
    ∑ x, ∑ y, sgn x y m * sgn x y n = if m = n then 6 else 0 := by decide +kernel

/-- The normalisation of the map to the 5bar. -/
theorem sum_toFiveBar (m n : Fin 5) :
    ∑ x, ∑ y, toFiveBar x y m * toFiveBar x y n = if m = n then 6 else 0 := by
  simp only [toFiveBar_eq_sgn, sum_sgn]

/-- The Kronecker symbol with integer values. -/
private def kro (a b : Fin 5) : ℤ := if a = b then 1 else 0

/-- The entries of `wedge p * wedge q`. -/
private def prod2 (p q : Pair) (i j : Fin 5) : ℤ :=
  kro p.1.1 i * wedgeInt q p.1.2 j - kro p.1.2 i * wedgeInt q p.1.1 j

/-- The trace of a product of four basis vectors. -/
private def prod4 (p q r s : Pair) : ℤ :=
  (kro q.1.1 p.1.2 * prod2 r s q.1.2 p.1.1 - kro q.1.2 p.1.2 * prod2 r s q.1.1 p.1.1) -
    (kro q.1.1 p.1.1 * prod2 r s q.1.2 p.1.2 - kro q.1.2 p.1.1 * prod2 r s q.1.1 p.1.2)

private theorem wedge_mul_wedge (p q : Pair) (i j : Fin 5) :
    (wedge p * wedge q) i j = prod2 p q i j := by
  rw [wedge_mul_apply, prod2, kro, kro, wedge_apply, wedge_apply]
  push_cast
  rfl

private theorem trace_wedge (p q r s : Pair) :
    ((wedge p)ᵀ * wedge q * (wedge r)ᵀ * wedge s).trace = prod4 p q r s := by
  have h : ∀ M : Mat5, (wedge p * M).trace = M p.1.2 p.1.1 - M p.1.1 p.1.2 := fun M => by
    simp [trace, wedge_mul_apply, sum_sub_distrib]
  simp only [transpose_wedge, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h, wedge_mul_apply _ q p.1.2,
    wedge_mul_apply _ q p.1.1, prod4]
  simp only [wedge_mul_wedge, kro]
  push_cast
  rfl

private theorem eps_identity : ∀ p q r s, 2 * ∑ m, sgn p r m * sgn q s m =
    -(prod4 p q r s + prod4 p s r q) +
      2 * ((if p = q ∧ r = s then 1 else 0) + if p = s ∧ r = q then 1 else 0) := by
  decide +kernel

/-- The identity of the symbol `ε`: the projector on the 5bar. -/
theorem proj_r5 : ChannelU.r5.proj = -(1 / 3 : ℂ) • T1 + (1 / 6 : ℂ) • T2 := by
  funext p q r s
  have h := congrArg (Int.cast : ℤ → ℂ) (eps_identity p q r s)
  simp only [← toFiveBar_eq_sgn] at h
  simp only [ChannelU.proj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, T1, T2_apply, trace_wedge]
  push_cast at h ⊢
  linear_combination h / 12

/-- The projector on the 50. -/
theorem proj_r50 : ChannelU.r50.proj = (1 / 3 : ℂ) • T1 + (1 / 3 : ℂ) • T2 := by
  funext p q r s
  have h := congrFun (congrFun (congrFun (congrFun proj_r5 p) q) r) s
  simp only [ChannelU.proj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, T2_apply] at h ⊢
  rw [h]
  simp only [and_comm (a := p = s)]
  ring

/-! ### The projectors of `10 ⊗ 10` as operators -/

/-- Composition of two couplings as operators on `10 ⊗ 10`. -/
private def comp (f f' : Coupling) : Coupling := fun p q r s => ∑ x, ∑ y, f p x r y * f' y q x s

/-- The identity of `10 ⊗ 10`. -/
private def idC : Coupling := fun p q r s => if r = q ∧ p = s then 1 else 0

/-- The exchange of the two factors of `10 ⊗ 10`. -/
private def swC : Coupling := fun p q r s => if p = q ∧ r = s then 1 else 0

private theorem T2_eq : T2 = idC + swC := by
  funext p q r s
  simp only [T2_apply, idC, swC, Pi.add_apply, and_comm (a := p = s)]
  ring

private theorem hasValues_id : HasValues idC 1 := fun R Z _ => by
  ext r s
  simp [forward_apply, idC, ite_and]

private theorem comp_add_left (f g h : Coupling) : comp (f + g) h = comp f h + comp g h := by
  funext p q r s
  simp only [comp, Pi.add_apply, add_mul, sum_add_distrib]

private theorem comp_add_right (f g h : Coupling) : comp h (f + g) = comp h f + comp h g := by
  funext p q r s
  simp only [comp, Pi.add_apply, mul_add, sum_add_distrib]

private theorem comp_smul_left (c : ℂ) (f h : Coupling) : comp (c • f) h = c • comp f h := by
  funext p q r s
  simp only [comp, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

private theorem comp_smul_right (c : ℂ) (f h : Coupling) : comp h (c • f) = c • comp h f := by
  funext p q r s
  simp only [comp, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, mul_sum]

private theorem comp_id_left (f : Coupling) : comp idC f = f := by
  funext p q r s
  simp [comp, idC, ite_and]

private theorem comp_id_right (f : Coupling) : comp f idC = f := by
  funext p q r s
  simp [comp, idC, ite_and]

private theorem comp_sw_left (f : Coupling) : comp swC f = fun p q r s => f r q p s := by
  funext p q r s
  simp [comp, swC, ite_and]

private theorem comp_sw_right (f : Coupling) : comp f swC = fun p q r s => f p s r q := by
  funext p q r s
  simp [comp, swC, ite_and]

private theorem r5_apply (p q r s : Pair) :
    ChannelU.r5.proj p q r s = (∑ m, (toFiveBar p r m : ℂ) * toFiveBar q s m) / 6 := by
  simp [ChannelU.proj]

private theorem r45_eq : ChannelU.r45.proj = (1 / 2 : ℂ) • idC + (-1 / 2 : ℂ) • swC := by
  funext p q r s
  simp only [ChannelU.proj, idC, swC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem r50_eq : ChannelU.r50.proj =
    (1 / 2 : ℂ) • idC + (1 / 2 : ℂ) • swC + (-1 : ℂ) • ChannelU.r5.proj := by
  funext p q r s
  simp only [ChannelU.proj, idC, swC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem comp_r5_r5 : comp ChannelU.r5.proj ChannelU.r5.proj = ChannelU.r5.proj := by
  funext p q r s
  have h6 : ∀ m n : Fin 5, ∑ x, ∑ y, (toFiveBar x y m : ℂ) * toFiveBar x y n =
      if m = n then 6 else 0 := fun m n => by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (sum_toFiveBar m n)
  have h : ∀ x y, ChannelU.r5.proj p x r y * ChannelU.r5.proj y q x s =
      ∑ m, ∑ n, (toFiveBar p r m : ℂ) * toFiveBar q s n / 36 *
        (toFiveBar x y m * toFiveBar x y n) := fun x y => by
    rw [r5_apply, r5_apply, div_mul_div_comm, sum_mul_sum, sum_div]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun n _ => ?_
    rw [toFiveBar_comm y x]
    ring
  simp only [comp, h]
  simp only [sum_comm (s := (univ : Finset Pair)) (t := (univ : Finset (Fin 5))), ← mul_sum, h6]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, r5_apply, sum_div]
  exact sum_congr rfl fun m _ => by ring

/-- The three couplings are projectors, orthogonal to each other. -/
theorem proj_mul_proj (R R' : ChannelU) (p q r s : Pair) :
    ∑ x, ∑ y, R.proj p x r y * R'.proj y q x s = if R = R' then R.proj p q r s else 0 := by
  have h1 : comp swC swC = idC := by rw [comp_sw_left]; rfl
  have h2 : comp swC ChannelU.r5.proj = ChannelU.r5.proj := by
    rw [comp_sw_left]
    funext p q r s
    simp only [r5_apply, toFiveBar_comm r p]
  have h3 : comp ChannelU.r5.proj swC = ChannelU.r5.proj := by
    rw [comp_sw_right]
    funext p q r s
    simp only [r5_apply, toFiveBar_comm s q]
  have key : comp R.proj R'.proj = if R = R' then R.proj else 0 := by
    cases R <;> cases R' <;>
      simp only [r45_eq, r50_eq, comp_add_left, comp_add_right, comp_smul_left, comp_smul_right,
        comp_id_left, comp_id_right, h1, h2, h3, comp_r5_r5, ite_true, reduceCtorEq, ite_false] <;>
      module
  have := congrFun (congrFun (congrFun (congrFun key p) q) r) s
  rw [comp] at this
  rw [this]
  split_ifs <;> rfl

/-- The ranks of the projectors are 5, 45 and 50. -/
theorem trace_proj (R : ChannelU) : ∑ q, ∑ s, R.proj s q q s =
    match R with | .r5 => 5 | .r45 => 45 | .r50 => 50 := by
  have h5 : ∑ q, ∑ s, ChannelU.r5.proj s q q s = 5 := by
    have h : ∑ q, ∑ s, ∑ m, toFiveBar s q m * toFiveBar q s m = 30 := by
      simp only [toFiveBar_eq_sgn]
      decide +kernel
    have h' := congrArg (Int.cast : ℤ → ℂ) h
    push_cast at h'
    simp only [r5_apply, ← sum_div, h']
    norm_num
  have hi : ∑ q, ∑ s, idC s q q s = 100 := by
    simp [idC, card_pair]
    norm_num
  have hs : ∑ q, ∑ s, swC s q q s = 10 := by
    simp [swC, ite_and, card_pair]
  cases R with
  | r5 => exact h5
  | r45 =>
    simp only [r45_eq, Pi.add_apply, Pi.smul_apply, sum_add_distrib, ← smul_sum, hi, hs]
    norm_num
  | r50 =>
    simp only [r50_eq, Pi.add_apply, Pi.smul_apply, sum_add_distrib, ← smul_sum, hi, hs, h5]
    norm_num

/-- The crossing matrix. -/
noncomputable def crossing : ChannelU → ChannelS → ℂ
  | .r5 => fun | .r1 => 1 / 2 | .r24 => -1 / 3 | .r75 => 1 / 6
  | .r45 => fun | .r1 => -9 / 2 | .r24 => 1 / 2 | .r75 => 1 / 2
  | .r50 => fun | .r1 => 5 | .r24 => 5 / 6 | .r75 => 1 / 3

/-- **Crossing.** The values of the projectors of `10 ⊗ 10` in the channels of `10 ⊗ 10bar`. -/
theorem hasValues_proj (R : ChannelU) : HasValues R.proj (crossing R) := by
  cases R with
  | r5 =>
    rw [proj_r5]
    convert hasValues_combination (-(1 / 3)) (1 / 6) using 1
    funext R
    cases R <;> norm_num [crossing]
  | r45 =>
    have h : ChannelU.r45.proj = idC + (-1 / 2 : ℂ) • T2 := by
      rw [r45_eq, T2_eq]
      module
    rw [h]
    convert hasValues_id.add (hasValues_T2.smul (-1 / 2)) using 1
    funext R
    cases R <;> norm_num [crossing]
  | r50 =>
    rw [proj_r50]
    convert hasValues_combination (1 / 3) (1 / 3) using 1
    funext R
    cases R <;> norm_num [crossing]

/-! ### The coefficients of the sum rules -/

/-- **The coefficients of the sum rules.** `x R` is the contribution of the states of the channel
`R` of `10 ⊗ 10bar`, `y R` that of the states of `10 ⊗ 10`. -/
theorem sum_rule {c₁ c₂ : ℂ} {x : ChannelS → ℂ} {y : ChannelU → ℂ}
    (h : HasValues (c₁ • T1 + c₂ • T2) fun R => x R - ∑ R', crossing R' R * y R') :
    c₁ = 2 / 3 * (x .r24 - x .r75) + 1 / 3 * (y .r5 - y .r50) ∧
      c₂ = x .r1 / 10 - 4 / 15 * x .r24 + x .r75 / 6 - y .r5 / 6 + y .r45 / 2 - y .r50 / 3 := by
  have hu : (univ : Finset ChannelU) = {.r5, .r45, .r50} := rfl
  obtain ⟨h1, -, h2⟩ := coefficients_eq rfl h
  constructor
  · rw [h1]
    simp [hu, crossing]
    ring
  · rw [h2]
    simp [hu, crossing]
    ring

/-- The same with the integrals: `ρ R s` and `ρ' R s` are the absorptive parts. The dispersion
relation is assumed only for the difference of the channels 24 and 75. -/
theorem sum_rule_integral {c₁ c₂ : ℝ} {f : ChannelS → ℝ} {ρ : ChannelS → ℝ → ℝ}
    {ρ' : ChannelU → ℝ → ℝ} (hf : HasValues ((c₁ : ℂ) • T1 + (c₂ : ℂ) • T2) fun R => (f R : ℂ))
    (hdisp : f .r24 - f .r75 = 1 / Real.pi * ∫ s in Set.Ioi 0, ((ρ .r24 s - ρ .r75 s) -
      ((-1 / 3 - 1 / 6) * ρ' .r5 s + (1 / 2 - 1 / 2) * ρ' .r45 s +
        (5 / 6 - 1 / 3) * ρ' .r50 s)) / s) :
    c₁ = 1 / Real.pi * ∫ s in Set.Ioi 0,
      (2 / 3 * (ρ .r24 s - ρ .r75 s) + 1 / 3 * (ρ' .r5 s - ρ' .r50 s)) / s := by
  have h1 : c₁ = 2 / 3 * (f .r24 - f .r75) := by
    have h := (coefficients_eq rfl hf).1
    apply Complex.ofReal_injective
    push_cast
    exact h
  rw [h1, hdisp, mul_left_comm, ← MeasureTheory.integral_const_mul]
  congr 2
  funext s
  ring

/-- The hypotheses of `sum_rule_integral` hold for the exchange of states of the 50 with any
spectral function `g`: then `c₁ = c₂ = -(1/3π) ∫ g(s)/s ds`. -/
theorem sum_rule_example (g : ℝ → ℝ) :
    let I : ℝ := 1 / Real.pi * ∫ s in Set.Ioi 0, g s / s
    let f : ChannelS → ℝ := fun | .r1 => -5 * I | .r24 => -5 / 6 * I | .r75 => -1 / 3 * I
    let ρ : ChannelS → ℝ → ℝ := 0
    let ρ' : ChannelU → ℝ → ℝ := fun | .r5 => 0 | .r45 => 0 | .r50 => g
    HasValues (((-I / 3 : ℝ) : ℂ) • T1 + ((-I / 3 : ℝ) : ℂ) • T2) (fun R => (f R : ℂ)) ∧
      f .r24 - f .r75 = 1 / Real.pi * ∫ s in Set.Ioi 0, ((ρ .r24 s - ρ .r75 s) -
        ((-1 / 3 - 1 / 6) * ρ' .r5 s + (1 / 2 - 1 / 2) * ρ' .r45 s +
          (5 / 6 - 1 / 3) * ρ' .r50 s)) / s := by
  intro I f ρ ρ'
  constructor
  · convert hasValues_combination ((-I / 3 : ℝ) : ℂ) ((-I / 3 : ℝ) : ℂ) using 1
    funext R
    cases R <;> simp only [f] <;> push_cast <;> ring
  · have h : ∀ s, ((ρ .r24 s - ρ .r75 s) - ((-1 / 3 - 1 / 6) * ρ' .r5 s +
        (1 / 2 - 1 / 2) * ρ' .r45 s + (5 / 6 - 1 / 3) * ρ' .r50 s)) / s =
          -1 / 2 * (g s / s) := fun s => by
      simp only [ρ, ρ', Pi.zero_apply]
      ring
    simp only [h, MeasureTheory.integral_const_mul, f, I]
    ring

/-- The coefficients of `c₁` and `c₂` in `f₁, f₂₄, f₇₅` are fixed by the condition that their sum
is 0: a part of the amplitude which does not see colour drops out. Without it they are not
unique. -/
theorem coefficients_unique (α β : ℂ) (w : ChannelS → ℂ) :
    ((∀ c₁ c₂ : ℂ, w .r1 * (4 * c₁ + 11 * c₂) + w .r24 * (3 / 2 * c₁ + c₂) + w .r75 * c₂ =
        α * c₁ + β * c₂) ∧ w .r1 + w .r24 + w .r75 = 0) ↔
      w .r1 = β / 10 ∧ w .r24 = 2 / 3 * α - 4 / 15 * β ∧ w .r75 = -2 / 3 * α + β / 6 := by
  constructor
  · rintro ⟨h, h0⟩
    have h1 := h 1 0
    have h2 := h 0 1
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (h2 - h0) / 10
    · linear_combination 2 / 3 * h1 - 4 / 15 * (h2 - h0)
    · linear_combination h0 - (h2 - h0) / 10 - (2 / 3 * h1 - 4 / 15 * (h2 - h0))
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    refine ⟨fun c₁ c₂ => ?_, ?_⟩ <;> ring

/-- No combination of `c₁` and `c₂`, except `0`, has only coefficients `≥ 0`, whatever weights `w`
are used for the channels. -/
theorem weights_eq_zero {w : ChannelS → ℝ} (hw : ∀ R, 0 ≤ w R)
    (h50 : w .r1 * 5 + w .r24 * (5 / 6) + w .r75 * (1 / 3) ≤ 0) : w = 0 := by
  have h1 := hw .r1
  have h2 := hw .r24
  have h3 := hw .r75
  funext R
  cases R <;> simp only [Pi.zero_apply] <;> linarith

/-! ### Exchange of one heavy state -/

/-- The projectors on `1, 24, 75` as couplings. -/
noncomputable def ChannelS.proj : ChannelS → Coupling
  | r1 => fun p q r s => (if p = q ∧ r = s then 1 else 0) / 10
  | r24 => fun p q r s => 4 / 3 * (((wedge p)ᵀ * wedge q * (wedge r)ᵀ * wedge s).trace / 4 -
      (if p = q ∧ r = s then 1 else 0) / 5)
  | r75 => fun p q r s => (if r = q ∧ p = s then 1 else 0) - (if p = q ∧ r = s then 1 else 0) / 10 -
      4 / 3 * (((wedge p)ᵀ * wedge q * (wedge r)ᵀ * wedge s).trace / 4 -
        (if p = q ∧ r = s then 1 else 0) / 5)

private theorem projS_r1 : ChannelS.r1.proj = (1 / 10 : ℂ) • T2 + (-1 / 10 : ℂ) • idC := by
  funext p q r s
  simp only [ChannelS.proj, T2_eq, idC, swC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem projS_r24 : ChannelS.r24.proj =
    (2 / 3 : ℂ) • T1 + (-4 / 15 : ℂ) • T2 + (4 / 15 : ℂ) • idC := by
  funext p q r s
  simp only [ChannelS.proj, T2_eq, T1_apply, idC, swC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem projS_r75 : ChannelS.r75.proj =
    (-2 / 3 : ℂ) • T1 + (1 / 6 : ℂ) • T2 + (5 / 6 : ℂ) • idC := by
  funext p q r s
  simp only [ChannelS.proj, T2_eq, T1_apply, idC, swC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The three couplings are the projectors: `1` in the own channel, `0` in the two others. -/
theorem hasValues_projS (R : ChannelS) : HasValues R.proj fun R' => if R' = R then 1 else 0 := by
  cases R with
  | r1 =>
    rw [projS_r1]
    convert (hasValues_T2.smul (1 / 10)).add (hasValues_id.smul (-1 / 10)) using 1
    funext R
    cases R <;> norm_num
  | r24 =>
    rw [projS_r24]
    convert (hasValues_combination (2 / 3) (-4 / 15)).add (hasValues_id.smul (4 / 15)) using 1
    funext R
    cases R <;> norm_num
  | r75 =>
    rw [projS_r75]
    convert (hasValues_combination (-2 / 3) (1 / 6)).add (hasValues_id.smul (5 / 6)) using 1
    funext R
    cases R <;> norm_num

/-- **Exchange of one heavy state**, with the crossed diagram: the vectors. -/
theorem exchange_vector :
    ChannelS.r1.proj + crossed ChannelS.r1.proj = (1 / 10 : ℂ) • T2 ∧
    ChannelS.r24.proj + crossed ChannelS.r24.proj = (4 / 3 : ℂ) • T1 - (4 / 15 : ℂ) • T2 ∧
    ChannelS.r75.proj + crossed ChannelS.r75.proj = -(4 / 3 : ℂ) • T1 + (7 / 6 : ℂ) • T2 := by
  have h1 : crossed T1 = T1 := by
    funext p q r s
    simp only [crossed, T1_apply, trace_reverse]
  have h2 : crossed T2 = T2 := by
    funext p q r s
    simp only [crossed, T2_apply, add_comm]
  have h3 : idC + crossed idC = T2 := by
    rw [T2_eq]
    funext p q r s
    simp only [crossed, idC, swC, Pi.add_apply, and_comm (a := p = q)]
  have hadd : ∀ f g, crossed (f + g) = crossed f + crossed g := fun _ _ => rfl
  have hsmul : ∀ (c : ℂ) f, crossed (c • f) = c • crossed f := fun _ _ => rfl
  rw [projS_r1, projS_r24, projS_r75]
  simp only [hadd, hsmul, h1, h2]
  rw [← h3]
  refine ⟨?_, ?_, ?_⟩ <;> module

/-! ### Baryon number -/

/-- `T₂` conserves every charge which is diagonal in the basis of the 10, so also baryon number;
`T₁` has a component with `ū^c Q ē^c Q`. Colours are `0, 1, 2`. -/
theorem T2_eq_zero {p q r s : Pair} (h1 : ¬ (p = q ∧ r = s)) (h2 : ¬ (p = s ∧ r = q)) :
    T2 p q r s = 0 := by
  simp only [T2_apply, h1, h2, ite_false, add_zero]

/-- The component of `T₁` with the fields `ū^c Q ē^c Q` is not zero. -/
theorem T1_proton_decay : T1 ⟨(0, 1), by decide⟩ ⟨(0, 3), by decide⟩ ⟨(3, 4), by decide⟩
    ⟨(1, 4), by decide⟩ = 1 / 2 := by
  have h : prod4 ⟨(0, 1), by decide⟩ ⟨(0, 3), by decide⟩ ⟨(3, 4), by decide⟩
    ⟨(1, 4), by decide⟩ = 1 := by decide +kernel
  rw [T1_apply, trace_wedge, h, Int.cast_one]

/-! ### `G₂, G₄, G_m` -/

/-- The value of a coupling on one field `b`. -/
def quartic (f : Coupling) (b : Pair → ℂ) : ℂ :=
  ∑ p, ∑ q, ∑ r, ∑ s, f p q r s * (star (b p) * b q * star (b r) * b s)

/-- The field `λ = v₁ e₀∧e₁ + v₂ e₂∧e₃`, components in the normalised basis, so that
`Tr λ† λ = 2(|v₁|² + |v₂|²)`. -/
noncomputable def twoBlocks (v₁ v₂ : ℂ) : Pair → ℂ := fun p =>
  √2 * if p.1 = (0, 1) then v₁ else if p.1 = (2, 3) then v₂ else 0

theorem quartic_add (f f' : Coupling) (b : Pair → ℂ) :
    quartic (f + f') b = quartic f b + quartic f' b := by
  simp only [quartic, Pi.add_apply, add_mul, sum_add_distrib]

theorem quartic_smul (c : ℂ) (f : Coupling) (b : Pair → ℂ) :
    quartic (c • f) b = c * quartic f b := by
  simp only [quartic, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

private theorem sum_mul_four (A B C D : Pair → Mat5) :
    (∑ p, A p) * (∑ q, B q) * ((∑ r, C r) * ∑ s, D s) =
      ∑ p, ∑ q, ∑ r, ∑ s, A p * B q * (C r * D s) := by
  rw [sum_mul_sum, sum_mul_sum]
  simp only [sum_mul]
  simp only [mul_sum]

/-- On one field `λ`, with the matrix `toMat b`, the form `T₁` is `½ Tr (λ† λ)²`. -/
theorem quartic_T1 (b : Pair → ℂ) :
    quartic T1 b = ((toMat b)ᴴ * toMat b * ((toMat b)ᴴ * toMat b)).trace / 2 := by
  have h : (toMat b)ᴴ = ∑ p, star (b p) • (wedge p)ᵀ := by
    have h1 : ∀ p, (wedge p)ᴴ = (wedge p)ᵀ := fun p => by simp [wedge]
    simp only [toMat, conjTranspose_sum, conjTranspose_smul, h1]
  rw [h, toMat, sum_mul_four]
  simp only [trace_sum, sum_div, quartic]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun s _ => ?_
  simp only [T1_apply, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
  ring

/-- On one field the form `T₂` is twice the square of the norm squared. -/
theorem quartic_T2 (b : Pair → ℂ) : quartic T2 b = 2 * (∑ p, star (b p) * b p) ^ 2 := by
  have h1 : ∑ p, ∑ q, ∑ r, ∑ s, (if p = q ∧ r = s then (1 : ℂ) else 0) *
      (star (b p) * b q * star (b r) * b s) = (∑ p, star (b p) * b p) ^ 2 := by
    rw [sq, sum_mul_sum]
    simp [ite_and, mul_assoc]
  have h2 : ∑ p, ∑ q, ∑ r, ∑ s, (if p = s ∧ r = q then (1 : ℂ) else 0) *
      (star (b p) * b q * star (b r) * b s) = (∑ p, star (b p) * b p) ^ 2 := by
    rw [sq, sum_mul_sum]
    simp [ite_and]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  simp only [quartic, T2_apply, add_mul, sum_add_distrib, h1, h2]
  ring

private theorem toMat_twoBlocks (v₁ v₂ : ℂ) : toMat (twoBlocks v₁ v₂) = (√2 : ℂ) •
    !![0, v₁, 0, 0, 0; -v₁, 0, 0, 0, 0; 0, 0, 0, v₂, 0; 0, 0, -v₂, 0, 0; 0, 0, 0, 0, 0] := by
  rw [← toMat_entries (M := (√2 : ℂ) • _)]
  · refine congrArg toMat (funext fun ⟨⟨i, j⟩, h⟩ => ?_)
    fin_cases i <;> fin_cases j <;> simp [twoBlocks] at h ⊢
  · ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- **The quartic forms on the field with two blocks.** In
`K = X₁ + X₂ - ½(c₁T₁ + c₂T₂)(λ) + …`, with `X_a = |v_a|²`, the coefficients are `2c₁ + 4c₂` and
`8c₂`. -/
theorem quartic_twoBlocks (c₁ c₂ : ℝ) (v₁ v₂ : ℂ) :
    quartic ((c₁ : ℂ) • T1 + (c₂ : ℂ) • T2) (twoBlocks v₁ v₂) / 2 =
      (((2 * c₁ + 4 * c₂) * ((‖v₁‖ ^ 2) ^ 2 + (‖v₂‖ ^ 2) ^ 2) +
        8 * c₂ * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2) : ℝ) : ℂ) := by
  have h0 : (√2 : ℂ) * √2 = 2 := by exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h1 : quartic T1 (twoBlocks v₁ v₂) = 4 * (((‖v₁‖ : ℂ) ^ 2) ^ 2 + ((‖v₂‖ : ℂ) ^ 2) ^ 2) := by
    have h : (toMat (twoBlocks v₁ v₂))ᴴ * toMat (twoBlocks v₁ v₂) =
        diagonal ![2 * (‖v₁‖ : ℂ) ^ 2, 2 * (‖v₁‖ : ℂ) ^ 2, 2 * (‖v₂‖ : ℂ) ^ 2,
          2 * (‖v₂‖ : ℂ) ^ 2, 0] := by
      simp only [toMat_twoBlocks, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← Complex.conj_mul', Complex.star_def, Complex.conj_ofReal, h0]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]
    rw [quartic_T1, h, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_five]
    simp
    ring
  have h2 : quartic T2 (twoBlocks v₁ v₂) = 8 * ((‖v₁‖ : ℂ) ^ 2 + (‖v₂‖ : ℂ) ^ 2) ^ 2 := by
    have h : ∀ p : Pair, star (twoBlocks v₁ v₂ p) * twoBlocks v₁ v₂ p =
        (if p = ⟨(0, 1), by decide⟩ then 2 * (‖v₁‖ : ℂ) ^ 2 else 0) +
          if p = ⟨(2, 3), by decide⟩ then 2 * (‖v₂‖ : ℂ) ^ 2 else 0 := fun p => by
      simp only [twoBlocks, star_mul', Complex.star_def, Complex.conj_ofReal, Subtype.ext_iff,
        mul_mul_mul_comm, h0, ← Complex.conj_mul']
      split_ifs with e1 e2
      · rw [e1] at e2
        exact absurd e2 (by decide)
      all_goals simp
    rw [quartic_T2, sum_congr rfl fun p _ => h p, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp only [mem_univ, ite_true]
    ring
  rw [quartic_add, quartic_smul, quartic_smul, h1, h2]
  push_cast
  ring

/-- The coefficients of `K = X₁ + X₂ - G₂(X₁² + X₂²) - G_m X₁X₂` and, for `X₁ = X₂`,
`K = X - G₄X²`, determine `c₁` and `c₂`. -/
theorem c1_eq {c₁ c₂ G₂ G₄ Gm : ℝ}
    (h : ∀ v₁ v₂ : ℂ, quartic ((c₁ : ℂ) • T1 + (c₂ : ℂ) • T2) (twoBlocks v₁ v₂) / 2 =
      ((G₂ * ((‖v₁‖ ^ 2) ^ 2 + (‖v₂‖ ^ 2) ^ 2) + Gm * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2) : ℝ) : ℂ))
    (h4 : ∀ v : ℂ, quartic ((c₁ : ℂ) • T1 + (c₂ : ℂ) • T2) (twoBlocks v v) / 2 =
      ((G₄ * (2 * ‖v‖ ^ 2) ^ 2 : ℝ) : ℂ)) :
    G₂ = 2 * c₁ + 4 * c₂ ∧ G₄ = c₁ + 4 * c₂ ∧ Gm = 8 * c₂ ∧ c₁ = G₂ - G₄ ∧
      c₁ = G₂ / 2 - Gm / 4 := by
  have h1 := h 1 0
  have h2 := h 1 1
  have h3 := h4 1
  rw [quartic_twoBlocks] at h1 h2 h3
  have h1' := Complex.ofReal_injective h1
  have h2' := Complex.ofReal_injective h2
  have h3' := Complex.ofReal_injective h3
  simp only [norm_one, norm_zero] at h1' h2' h3'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### A heavy pair in the 50 -/

/-- The part of `ΨΨ` in the channel `R` of `10 ⊗ 10`. -/
noncomputable def square (R : ChannelU) (b : Pair → ℂ) (p r : Pair) : ℂ :=
  ∑ q, ∑ s, R.proj p q r s * (b q * b s)

/-- The superpotential `λ ∑ Φ_{pr} (ΨΨ)_{pr} + m ∑ Φ_{pr} Φ̄_{pr}` of the heavy pair. -/
noncomputable def superpotential (l m : ℂ) (R : ChannelU) (Φ Φ' : Pair → Pair → ℂ)
    (b : Pair → ℂ) : ℂ :=
  l * ∑ p, ∑ r, Φ p r * square R b p r + m * ∑ p, ∑ r, Φ p r * Φ' p r

/-- A tensor in the channel `R`, and in the dual channel. -/
def IsIn (R : ChannelU) (Φ : Pair → Pair → ℂ) : Prop :=
  ∀ p r, Φ p r = ∑ q, ∑ s, R.proj p q r s * Φ s q

private theorem star_proj (R : ChannelU) (p q r s : Pair) :
    star (R.proj p q r s) = R.proj p q r s := by
  cases R <;> simp [ChannelU.proj]

private theorem proj_symm (R : ChannelU) (p q r s : Pair) :
    R.proj p q r s = R.proj s r q p := by
  have e1 : (q = r ∧ s = p) ↔ (r = q ∧ p = s) := by rw [eq_comm, eq_comm (a := s)]
  have e2 : (s = r ∧ q = p) ↔ (p = q ∧ r = s) := by rw [and_comm, eq_comm, eq_comm (a := s)]
  have e3 : ∀ m, toFiveBar s q m * toFiveBar r p m = toFiveBar p r m * toFiveBar q s m :=
    fun m => by rw [toFiveBar_comm s q, toFiveBar_comm r p, mul_comm]
  cases R <;> simp only [ChannelU.proj, e1, e2, e3]

private theorem sum_four_comm (F : Pair → Pair → Pair → Pair → ℂ) :
    ∑ q, ∑ s, ∑ x, ∑ y, F q s x y = ∑ x, ∑ y, ∑ q, ∑ s, F q s x y := by
  have h : ∑ a : Pair × Pair, ∑ c : Pair × Pair, F a.1 a.2 c.1 c.2 =
      ∑ c : Pair × Pair, ∑ a : Pair × Pair, F a.1 a.2 c.1 c.2 := sum_comm
  simpa only [Fintype.sum_prod_type] using h

/-- The part of `ΨΨ` in the channel `R` is in the channel `R`. -/
theorem isIn_square (R : ChannelU) (b : Pair → ℂ) : IsIn R (square R b) := by
  intro p r
  have h : ∀ q s, R.proj p q r s * (b q * b s) =
      ∑ x, ∑ y, R.proj p x r y * (R.proj y q x s * (b q * b s)) := fun q s => by
    have := proj_mul_proj R R p q r s
    simp only [ite_true] at this
    rw [← this]
    simp only [sum_mul, mul_assoc]
  simp only [square, h, mul_sum]
  exact sum_four_comm _

theorem IsIn.add_smul {R : ChannelU} {Φ Φ' : Pair → Pair → ℂ} (h : IsIn R Φ) (h' : IsIn R Φ')
    (c c' : ℂ) : IsIn R fun p r => c * Φ p r + c' * Φ' p r := by
  intro p r
  simp only
  rw [h p r, h' p r]
  simp only [mul_sum, mul_add, sum_add_distrib]
  congr 1 <;> exact sum_congr rfl fun q _ => sum_congr rfl fun s _ => by ring

theorem IsIn.star {R : ChannelU} {Φ : Pair → Pair → ℂ} (h : IsIn R Φ) :
    IsIn R fun p r => star (Φ p r) := by
  intro p r
  simp only
  rw [h p r]
  simp only [star_sum, star_mul', star_proj]

private theorem eq_zero_of_sum {R : ChannelU} {B : Pair → Pair → ℂ} (hB : IsIn R B)
    (h : ∀ X, IsIn R X → ∑ p, ∑ r, X p r * B p r = 0) : B = 0 := by
  have h1 := h _ hB.star
  have h2 : ∑ p, ∑ r, ‖B p r‖ ^ 2 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [Complex.star_def, Complex.conj_mul'] using h1
  funext p r
  have h3 := (sum_eq_zero_iff_of_nonneg fun p _ => sum_nonneg fun r _ => sq_nonneg _).1 h2 p
    (mem_univ p)
  have h4 := (sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).1 h3 r (mem_univ r)
  simpa using h4

private theorem hasDerivAt_affine {f : ℂ → ℂ} {A B : ℂ} (h : ∀ t, f t = A + t * B) :
    HasDerivAt f 0 0 ↔ B = 0 := by
  have hf : HasDerivAt f B 0 := by
    rw [show f = fun t => A + t * B from funext h]
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const B).const_add A
  exact ⟨fun h0 => hf.unique h0, fun h0 => h0 ▸ hf⟩

/-- **Elimination of the heavy pair.** For every `Ψ` the superpotential has exactly one critical
point in the heavy fields, `Φ = 0` and `Φ̄ = -(λ/m) (ΨΨ)_R`. -/
theorem critical_iff {l m : ℂ} (hm : m ≠ 0) (R : ChannelU) {Φ Φ' : Pair → Pair → ℂ}
    (hΦ : IsIn R Φ) (hΦ' : IsIn R Φ') (b : Pair → ℂ) :
    ((∀ X, IsIn R X → HasDerivAt (fun t : ℂ => superpotential l m R (Φ + t • X) Φ' b) 0 0) ∧
      ∀ X, IsIn R X → HasDerivAt (fun t : ℂ => superpotential l m R Φ (Φ' + t • X) b) 0 0) ↔
      Φ = 0 ∧ Φ' = fun p r => -(l / m) * square R b p r := by
  have h1 : ∀ X, HasDerivAt (fun t : ℂ => superpotential l m R (Φ + t • X) Φ' b) 0 0 ↔
      ∑ p, ∑ r, X p r * (l * square R b p r + m * Φ' p r) = 0 := fun X => by
    refine hasDerivAt_affine (A := superpotential l m R Φ Φ' b) fun t => ?_
    simp only [superpotential, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum,
      ← sum_add_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun r _ => by ring
  have h2 : ∀ X, HasDerivAt (fun t : ℂ => superpotential l m R Φ (Φ' + t • X) b) 0 0 ↔
      ∑ p, ∑ r, X p r * (m * Φ p r) = 0 := fun X => by
    refine hasDerivAt_affine (A := superpotential l m R Φ Φ' b) fun t => ?_
    simp only [superpotential, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum,
      ← sum_add_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun r _ => by ring
  simp only [h1, h2]
  constructor
  · rintro ⟨e1, e2⟩
    have e1' := eq_zero_of_sum ((isIn_square R b).add_smul hΦ' l m) e1
    have e2' := eq_zero_of_sum (by simpa using hΦ.add_smul hΦ m 0) e2
    refine ⟨funext fun p => funext fun r => ?_, funext fun p => funext fun r => ?_⟩
    · exact (mul_eq_zero.1 (congrFun (congrFun e2' p) r)).resolve_left hm
    · have := congrFun (congrFun e1' p) r
      simp only [Pi.zero_apply] at this
      field_simp
      linear_combination this
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun X _ => ?_, fun X _ => by simp⟩
    refine sum_eq_zero fun p _ => sum_eq_zero fun r _ => ?_
    field_simp
    ring

/-- The term which the canonical kinetic terms of the heavy fields add to `K` is
`+ |λ/m|² |(ΨΨ)_R|²`, a quartic form of `Ψ`. -/
theorem sum_sq_square (R : ChannelU) (b : Pair → ℂ) :
    ((∑ p, ∑ r, ‖square R b p r‖ ^ 2 : ℝ) : ℂ) = quartic R.proj b := by
  have h1 : ∀ p r, star (square R b p r) =
      ∑ q, ∑ s, R.proj p q r s * (star (b q) * star (b s)) := fun p r => by
    simp only [square, star_sum, star_mul', star_proj]
  have h2 : ∀ q s, ∑ p, ∑ r, R.proj p q r s * square R b p r = square R b s q := fun q s => by
    rw [isIn_square R b s q, sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun p _ => by rw [proj_symm]
  have h3 : ((∑ p, ∑ r, ‖square R b p r‖ ^ 2 : ℝ) : ℂ) =
      ∑ p, ∑ r, star (square R b p r) * square R b p r := by
    push_cast
    simp only [Complex.star_def, Complex.conj_mul']
  rw [h3]
  simp only [h1, sum_mul]
  rw [sum_four_comm]
  have h4 : ∀ q s, ∑ p, ∑ r, R.proj p q r s * (star (b q) * star (b s)) * square R b p r =
      star (b q) * star (b s) * square R b s q := fun q s => by
    rw [← h2, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun r _ => by ring
  simp only [h4, quartic]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [square, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by ring

private theorem eq_of_quartic {a₁ a₂ a₁' a₂' : ℝ}
    (h : ∀ b, quartic ((a₁ : ℂ) • T1 + (a₂ : ℂ) • T2) b / 2 =
      quartic ((a₁' : ℂ) • T1 + (a₂' : ℂ) • T2) b / 2) : a₁ = a₁' ∧ a₂ = a₂' := by
  have h1 := h (twoBlocks 1 0)
  have h2 := h (twoBlocks 1 1)
  rw [quartic_twoBlocks, quartic_twoBlocks] at h1 h2
  have h1' := Complex.ofReal_injective h1
  have h2' := Complex.ofReal_injective h2
  simp only [norm_one, norm_zero] at h1' h2'
  constructor <;> linarith

private theorem sum_sq_smul_square (R : ChannelU) (c : ℂ) (b : Pair → ℂ) :
    ((∑ p, ∑ r, ‖c * square R b p r‖ ^ 2 : ℝ) : ℂ) = (‖c‖ ^ 2 : ℝ) * quartic R.proj b := by
  rw [← sum_sq_square, ← Complex.ofReal_mul]
  simp only [norm_mul, mul_pow, mul_sum]

/-- **The effect of a heavy pair in the 50.** `K = (quadratic) - ½(c₁T₁ + c₂T₂)` becomes the same
with `c₁', c₂'` after the elimination of a pair in the 50: both fall by `⅔ |λ/m|²`. So `c₁` can have
any negative value. Here `½ ∑ |b_p|²` is the quadratic part of `K`; with another normalisation of
the field the number `⅔` changes and the sign does not. -/
theorem c1_of_fifty {c₁ c₂ c₁' c₂' : ℝ} {l m : ℂ}
    (h : ∀ b, quartic ((c₁' : ℂ) • T1 + (c₂' : ℂ) • T2) b / 2 =
      quartic ((c₁ : ℂ) • T1 + (c₂ : ℂ) • T2) b / 2 -
        ((∑ p, ∑ r, ‖-(l / m) * square .r50 b p r‖ ^ 2 : ℝ) : ℂ)) :
    c₁' = c₁ - 2 / 3 * ‖l / m‖ ^ 2 ∧ c₂' = c₂ - 2 / 3 * ‖l / m‖ ^ 2 := by
  refine eq_of_quartic fun b => ?_
  rw [h b, sum_sq_smul_square, proj_r50, norm_neg]
  simp only [quartic_add, quartic_smul]
  push_cast
  ring

/-- For comparison: a pair in the 5bar raises `c₁`. -/
theorem c1_of_five {c₁ c₂ c₁' c₂' : ℝ} {l m : ℂ}
    (h : ∀ b, quartic ((c₁' : ℂ) • T1 + (c₂' : ℂ) • T2) b / 2 =
      quartic ((c₁ : ℂ) • T1 + (c₂ : ℂ) • T2) b / 2 -
        ((∑ p, ∑ r, ‖-(l / m) * square .r5 b p r‖ ^ 2 : ℝ) : ℂ)) :
    c₁' = c₁ + 2 / 3 * ‖l / m‖ ^ 2 ∧ c₂' = c₂ - 1 / 3 * ‖l / m‖ ^ 2 := by
  refine eq_of_quartic fun b => ?_
  rw [h b, sum_sq_smul_square, proj_r5, norm_neg]
  simp only [quartic_add, quartic_smul]
  push_cast
  ring

/-- No new anomaly: for every generator `T` on `V ⊕ V*`. -/
theorem anomaly_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) :
    (fromBlocks T 0 0 (-Tᵀ) ^ 3).trace = 0 := by
  have h : ((-Tᵀ) * (-Tᵀ) * (-Tᵀ)).trace = -(T * T * T).trace := by
    rw [← trace_transpose (T * T * T)]
    simp [transpose_mul, Matrix.mul_assoc]
  simp only [pow_succ, pow_zero, Matrix.one_mul, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, trace_fromBlocks, h, add_neg_cancel]

end Proton
