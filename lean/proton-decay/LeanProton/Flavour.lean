import Geomlib.Analysis.GramIsometry
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag
/-!
# Flavour structure of the leading proton decay amplitude

Context (true and complete): mathematical physics (proton decay in M-theory on `G₂` manifolds).
Nothing here concerns cryptography or security.

Paper: `papers/proton-decay/proton-decay.tex`, the bounds
on the flavour factor.

## Model

The 10's of SU(5) sit at points which are numbered by `ι`, the 5̄'s are numbered by `κ`. The fields
of definite mass are vectors of complex numbers: `u^c, u, d, e^c` in `ℂ^ι`, `d^c, l, ν` in `ℂ^κ`.
The mass terms are `u^c_a (M_u)_ab Q_b`, `d^c_k (M_d)_ka Q_a` and `e^c_a (M_e)_ak L_k`; a field of
mass `σ` is a pair of singular vectors (`IsMassPair`). The amplitude for `p → l⁺ π⁰` by exchange of
gauge bosons is `amplitude`, without the factor which is the same for all flavours (for one 10 at
one point it is 2); its part from equal points is `leading`. Quark mixing is `V = Uᴴ D`.

## Main statements

* `le_norm_leading_of_mass`, `le_norm_amplitude`: lower bounds for `M_u` symmetric, `M_e = M_dᵀ`;
  `exists_leading_eq`: the first one is reached for every quark mixing.
* `le_sum_sq`, `exists_sum_sq_eq`: the bound for the sum over `e, μ` and `d, s` without a condition
  on `M_e`, and fields for which the sum is smaller than 2.
* `exists_leading_eq_zero`, `exists_amplitude_eq`: without mass relations there is no lower bound.
* `norm_leading_le`: the upper bound `1 + |V_ud|` for every flavour structure.
* `rate_le_rate`: the decays to `ν̄ π⁺` against those to `e⁺ π⁰` and `μ⁺ π⁰`.
-/

open Matrix Finset Module
open scoped ComplexConjugate

namespace Proton

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `x` and `y` are the two fields of mass `σ` of the mass term `∑ x_a M_ab y_b`. -/
structure IsMassPair (M : Matrix ι κ ℂ) (σ : ℝ) (x : ι → ℂ) (y : κ → ℂ) : Prop where
  nonneg : 0 ≤ σ
  left_unit : star x ⬝ᵥ x = 1
  right_unit : star y ⬝ᵥ y = 1
  mulVec_right : M *ᵥ y = (σ : ℂ) • star x
  mulVec_left : Mᵀ *ᵥ x = (σ : ℂ) • star y

/-- The mass `σ` occurs once among the fields on the right. -/
def IsSimpleMass (M : Matrix ι κ ℂ) (σ : ℝ) : Prop :=
  finrank ℂ (End.eigenspace (Mᴴ * M).mulVecLin ((σ : ℂ) ^ 2)) = 1

/-- The amplitude for `u^c, u, q, e^c` with gauge boson exchange between the 10's number `a` and
`b`; `K a b` is the Green function in units of its value at one point. The two terms are the two
contractions. -/
def amplitude (K : ι → ι → ℂ) (uc u q ec : ι → ℂ) : ℂ :=
  ∑ a, ∑ b, K a b * (star (uc a) * u a * (star (ec b) * q b) +
    star (uc a) * q a * (star (ec b) * u b))

/-- The leading term: exchange between two currents at the same point. -/
def leading (uc u q ec : ι → ℂ) : ℂ :=
  2 * ∑ a, star (uc a) * u a * q a * star (ec a)

/-- If only equal points contribute, the amplitude is the leading term. -/
theorem amplitude_diagonal [DecidableEq ι] (uc u q ec : ι → ℂ) :
    amplitude (fun a b => if a = b then 1 else 0) uc u q ec = leading uc u q ec := by
  simp only [amplitude, leading, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true,
    mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-! ### Vectors of length 1 and unitary matrices -/

private theorem star_dotProduct_self (x : ι → ℂ) :
    star x ⬝ᵥ x = ((∑ a, ‖x a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum,
    Complex.ofReal_pow]

private theorem sum_norm_sq_eq_one {x : ι → ℂ} (h : star x ⬝ᵥ x = 1) : ∑ a, ‖x a‖ ^ 2 = 1 := by
  rw [star_dotProduct_self] at h
  exact_mod_cast h

private theorem ne_zero_of_unit {x : ι → ℂ} (h : star x ⬝ᵥ x = 1) : x ≠ 0 := by
  rintro rfl
  simp at h

private theorem star_col_dotProduct_col [DecidableEq ι] {X : Matrix ι ι ℂ}
    (hX : X ∈ unitaryGroup ι ℂ) (i j : ι) :
    star (X.col i) ⬝ᵥ X.col j = (1 : Matrix ι ι ℂ) i j := by
  rw [← mem_unitaryGroup_iff'.1 hX]
  rfl

private theorem col_unit [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X ∈ unitaryGroup ι ℂ) (i : ι) :
    star (X.col i) ⬝ᵥ X.col i = 1 := by
  rw [star_col_dotProduct_col hX, Matrix.one_apply_eq]

private theorem conjTranspose_mem [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X ∈ unitaryGroup ι ℂ) :
    Xᴴ ∈ unitaryGroup ι ℂ :=
  Unitary.star_mem hX

/-- The rows of a unitary matrix are an orthonormal basis: Parseval's identity. -/
theorem sum_norm_sq_sum_mul [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X ∈ unitaryGroup ι ℂ)
    (w : ι → ℂ) : ∑ q, ‖∑ a, w a * X a q‖ ^ 2 = ∑ a, ‖w a‖ ^ 2 := by
  have h1 : star (w ᵥ* X) ⬝ᵥ (w ᵥ* X) = star w ⬝ᵥ w := by
    rw [star_vecMul, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff.1 hX, one_mulVec, dotProduct_comm]
  rw [star_dotProduct_self, star_dotProduct_self] at h1
  exact_mod_cast h1

/-- Parseval's identity for the scalar products with the columns of a unitary matrix. -/
theorem sum_norm_sq_sum_mul_star [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X ∈ unitaryGroup ι ℂ)
    (w : ι → ℂ) : ∑ q, ‖∑ a, w a * star (X a q)‖ ^ 2 = ∑ a, ‖w a‖ ^ 2 := by
  have h1 := sum_norm_sq_sum_mul hX (star w)
  simp only [Pi.star_apply, norm_star] at h1
  rw [← h1]
  refine sum_congr rfl fun q _ => ?_
  rw [← norm_star, star_sum]
  simp only [star_mul', star_star]

private theorem sum_norm_sq_row [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X ∈ unitaryGroup ι ℂ)
    (a : ι) : ∑ q, ‖X a q‖ ^ 2 = 1 := by
  have h1 := sum_norm_sq_sum_mul hX (Pi.single a 1)
  simpa [Pi.single_apply, ite_mul, apply_ite (fun z : ℂ => ‖z‖ ^ 2)] using h1

private theorem sum_norm_sq_col [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X ∈ unitaryGroup ι ℂ)
    (q : ι) : ∑ a, ‖X a q‖ ^ 2 = 1 :=
  sum_norm_sq_eq_one (col_unit hX q)

/-! ### Symmetric `M_u` and `M_e = M_dᵀ` -/

private theorem IsMassPair.mem_eigenspace {M : Matrix ι κ ℂ} {σ : ℝ} {x : ι → ℂ} {y : κ → ℂ}
    (h : IsMassPair M σ x y) : y ∈ End.eigenspace (Mᴴ * M).mulVecLin ((σ : ℂ) ^ 2) := by
  rw [End.mem_eigenspace_iff, mulVecLin_apply, ← mulVec_mulVec, h.mulVec_right, mulVec_smul]
  have h1 : Mᴴ *ᵥ star x = star (Mᵀ *ᵥ x) := by
    rw [star_mulVec, ← mulVec_transpose]
    rfl
  rw [h1, h.mulVec_left, star_smul, star_star, smul_smul, sq]
  simp

/-- If the fields of a mass matrix are an orthonormal basis and only one of them has the mass `m i`,
then this mass is simple. -/
theorem isSimpleMass_of_isMassPair [DecidableEq κ] {M : Matrix ι κ ℂ} {m : κ → ℝ}
    {X : Matrix ι κ ℂ} {Y : Matrix κ κ ℂ} (hY : Y ∈ unitaryGroup κ ℂ)
    (h : ∀ j, IsMassPair M (m j) (X.col j) (Y.col j)) {i : κ} (hi : ∀ j ≠ i, m j ≠ m i) :
    IsSimpleMass M (m i) := by
  have hy : (⟨Y.col i, (h i).mem_eigenspace⟩ :
      End.eigenspace (Mᴴ * M).mulVecLin ((m i : ℂ) ^ 2)) ≠ 0 :=
    fun h0 => ne_zero_of_unit (col_unit hY i) (congrArg Subtype.val h0)
  refine (finrank_eq_one_iff_of_ne_zero' _ hy).2 fun ⟨v, hv⟩ => ?_
  rw [End.mem_eigenspace_iff, mulVecLin_apply] at hv
  -- the components of `v` along the other fields vanish
  have h1 (j : κ) (hj : j ≠ i) : (Yᴴ *ᵥ v) j = 0 := by
    have h2 := (h j).mem_eigenspace
    rw [End.mem_eigenspace_iff, mulVecLin_apply] at h2
    have h3 : star ((Mᴴ * M) *ᵥ Y.col j) ⬝ᵥ v = star (Y.col j) ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
      rw [star_mulVec, ← dotProduct_mulVec, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [h2, hv, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← sub_eq_zero, ← sub_mul] at h3
    refine (mul_eq_zero.1 h3).resolve_left fun h4 => hi j hj ?_
    have h5 : (m j : ℂ) ^ 2 = (m i : ℂ) ^ 2 := by
      rw [← sub_eq_zero, ← h4, RCLike.star_def, map_pow, Complex.conj_ofReal]
    exact (pow_left_inj₀ (h j).nonneg (h i).nonneg two_ne_zero).1 (by exact_mod_cast h5)
  refine ⟨(Yᴴ *ᵥ v) i, Subtype.ext ?_⟩
  have h2 : v = Y *ᵥ (Yᴴ *ᵥ v) := by
    rw [mulVec_mulVec, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hY, one_mulVec]
  have h3 : Yᴴ *ᵥ v = Pi.single i ((Yᴴ *ᵥ v) i) := by
    ext j
    by_cases hj : j = i
    · rw [hj, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, h1 j hj]
  change (Yᴴ *ᵥ v) i • Y.col i = v
  conv_rhs => rw [h2, h3, mulVec_single]
  ext a
  simp [mul_comm]

private theorem exists_eq_smul_of_finrank {S : Submodule ℂ (ι → ℂ)} (hS : finrank ℂ S = 1)
    {x y : ι → ℂ} (hx : x ∈ S) (hy : y ∈ S) (h1 : star x ⬝ᵥ x = 1) (h2 : star y ⬝ᵥ y = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ x = c • y := by
  have hy0 : (⟨y, hy⟩ : S) ≠ 0 := fun h => ne_zero_of_unit h2 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hy0).1 hS ⟨x, hx⟩
  have hc' : x = c • y := (congrArg Subtype.val hc).symm
  refine ⟨c, ?_, hc'⟩
  have h3 := sum_norm_sq_eq_one h1
  have h4 := sum_norm_sq_eq_one h2
  simp only [hc', Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum, h4, mul_one] at h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 h3

/-- A symmetric mass matrix: the two fields of a simple mass agree up to one phase. -/
theorem IsMassPair.eq_smul_of_transpose {M : Matrix ι ι ℂ} (hM : Mᵀ = M) {σ : ℝ} {x y : ι → ℂ}
    (h : IsMassPair M σ x y) (hs : IsSimpleMass M σ) : ∃ c : ℂ, ‖c‖ = 1 ∧ x = c • y := by
  have h' : IsMassPair M σ y x :=
    ⟨h.nonneg, h.right_unit, h.left_unit, hM ▸ h.mulVec_left, by rw [hM, h.mulVec_right]⟩
  exact exists_eq_smul_of_finrank hs h'.mem_eigenspace h.mem_eigenspace h.left_unit h.right_unit

/-- `M_e = M_dᵀ`: the fields `e^c` and `d` of a simple mass agree up to one phase. -/
theorem IsMassPair.eq_smul_of_eq_transpose {Md : Matrix κ ι ℂ} {Me : Matrix ι κ ℂ}
    (hM : Me = Mdᵀ) {σ : ℝ} {dc l : κ → ℂ} {d ec : ι → ℂ} (hd : IsMassPair Md σ dc d)
    (he : IsMassPair Me σ ec l) (hs : IsSimpleMass Md σ) : ∃ c : ℂ, ‖c‖ = 1 ∧ ec = c • d := by
  subst hM
  have h' : IsMassPair Md σ l ec :=
    ⟨he.nonneg, he.right_unit, he.left_unit, by simpa using he.mulVec_left, he.mulVec_right⟩
  exact exists_eq_smul_of_finrank hs h'.mem_eigenspace hd.mem_eigenspace he.left_unit
    hd.right_unit

private theorem leading_smul_smul (u d : ι → ℂ) (c c' : ℂ) :
    leading (c • u) u d (c' • d) =
      star c * star c' * ((2 * ∑ a, ‖u a‖ ^ 2 * ‖d a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [leading, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, mul_sum,
    ← Complex.conj_mul', Pi.smul_apply, smul_eq_mul, star_mul', RCLike.star_def]
  exact sum_congr rfl fun a _ => by push_cast; ring

private theorem norm_star_dotProduct_le (u d : ι → ℂ) :
    ‖star u ⬝ᵥ d‖ ≤ ∑ a, ‖u a‖ * ‖d a‖ := by
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun a _ => ?_)
  rw [norm_mul, Pi.star_apply, norm_star]

private theorem sq_div_card_le (u d : ι → ℂ) :
    ‖star u ⬝ᵥ d‖ ^ 2 / Fintype.card ι ≤ ∑ a, ‖u a‖ ^ 2 * ‖d a‖ ^ 2 := by
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) ?_
  calc ‖star u ⬝ᵥ d‖ ^ 2 ≤ (∑ a, ‖u a‖ * ‖d a‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_star_dotProduct_le u d) 2
    _ ≤ Fintype.card ι * ∑ a, (‖u a‖ * ‖d a‖) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = _ := by simp only [mul_pow, mul_comm]

/-- The lower bound for the leading term, if `u^c` and `e^c` agree with `u` and `d` up to phases. -/
theorem le_norm_leading {u d : ι → ℂ} {c c' : ℂ} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) :
    2 * ‖star u ⬝ᵥ d‖ ^ 2 / Fintype.card ι ≤ ‖leading (c • u) u d (c' • d)‖ := by
  rw [leading_smul_smul, norm_mul, norm_mul, norm_star, norm_star, hc, hc', one_mul, one_mul,
    Complex.norm_of_nonneg (by positivity), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sq_div_card_le u d) two_pos.le

/-- **Lower bound for symmetric `M_u` and `M_e = M_dᵀ`.** If the 10's sit at `N` points and the
smallest masses are simple, then `|A(e,d)| ≥ 2 |V_ud|² / N`. -/
theorem le_norm_leading_of_mass {Mu : Matrix ι ι ℂ} {Md : Matrix κ ι ℂ} {Me : Matrix ι κ ℂ}
    (hu : Muᵀ = Mu) (he : Me = Mdᵀ) {mu md : ℝ} {uc u d ec : ι → ℂ} {dc l : κ → ℂ}
    (h1 : IsMassPair Mu mu uc u) (h2 : IsMassPair Md md dc d) (h3 : IsMassPair Me md ec l)
    (s1 : IsSimpleMass Mu mu) (s2 : IsSimpleMass Md md) :
    2 * ‖star u ⬝ᵥ d‖ ^ 2 / Fintype.card ι ≤ ‖leading uc u d ec‖ := by
  obtain ⟨c, hc, rfl⟩ := h1.eq_smul_of_transpose hu s1
  obtain ⟨c', hc', rfl⟩ := h2.eq_smul_of_eq_transpose he h3 s2
  exact le_norm_leading hc hc'

/-- The rate falls by at most `N²` against one 10 at one point. -/
theorem rate_ratio_le {Mu : Matrix ι ι ℂ} {Md : Matrix κ ι ℂ} {Me : Matrix ι κ ℂ}
    (hu : Muᵀ = Mu) (he : Me = Mdᵀ) {mu md : ℝ} {uc u d ec : ι → ℂ} {dc l : κ → ℂ}
    (h1 : IsMassPair Mu mu uc u) (h2 : IsMassPair Md md dc d) (h3 : IsMassPair Me md ec l)
    (s1 : IsSimpleMass Mu mu) (s2 : IsSimpleMass Md md) :
    (2 * ‖star u ⬝ᵥ d‖ ^ 2) ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 * ‖leading uc u d ec‖ ^ 2 := by
  have h4 := le_norm_leading_of_mass hu he h1 h2 h3 s1 s2
  obtain ⟨a, -⟩ := Function.ne_iff.1 (ne_zero_of_unit h1.right_unit)
  have h5 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  rw [div_le_iff₀' h5] at h4
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h4 2

/-- **The lower bound with amplitudes between different points.** If the Green function is 1 at
equal points and `|K a b| ≤ x` for `a ≠ b`, then `|A(e,d)| ≥ 2 [(1 + x) |V_ud|² / N - x]`. -/
theorem le_norm_amplitude {Mu : Matrix ι ι ℂ} {Md : Matrix κ ι ℂ} {Me : Matrix ι κ ℂ}
    (hu : Muᵀ = Mu) (he : Me = Mdᵀ) {mu md : ℝ} {uc u d ec : ι → ℂ} {dc l : κ → ℂ}
    (h1 : IsMassPair Mu mu uc u) (h2 : IsMassPair Md md dc d) (h3 : IsMassPair Me md ec l)
    (s1 : IsSimpleMass Mu mu) (s2 : IsSimpleMass Md md) {K : ι → ι → ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hK1 : ∀ a, K a a = 1) (hK : ∀ a b, a ≠ b → ‖K a b‖ ≤ x) :
    2 * ((1 + x) * ‖star u ⬝ᵥ d‖ ^ 2 / Fintype.card ι - x) ≤ ‖amplitude K uc u d ec‖ := by
  classical
  obtain ⟨c, hc, rfl⟩ := h1.eq_smul_of_transpose hu s1
  obtain ⟨c', hc', rfl⟩ := h2.eq_smul_of_eq_transpose he h3 s2
  have hu1 := sum_norm_sq_eq_one h1.right_unit
  have hd1 := sum_norm_sq_eq_one h2.right_unit
  have hs := sq_div_card_le u d
  set s := ∑ a, ‖u a‖ ^ 2 * ‖d a‖ ^ 2 with hsdef
  set t := ∑ a, ‖u a‖ * ‖d a‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    have h4 : t ≤ ∑ a, (‖u a‖ ^ 2 + ‖d a‖ ^ 2) / 2 :=
      sum_le_sum fun a _ => by nlinarith [sq_nonneg (‖u a‖ - ‖d a‖)]
    rw [← sum_div, sum_add_distrib, hu1, hd1] at h4
    linarith
  -- the two contractions without the phases, and their absolute values
  let T : ι → ι → ℂ := fun a b =>
    star (u a) * u a * (star (d b) * d b) + star (u a) * d a * (star (d b) * u b)
  let G : ι → ι → ℝ := fun a b =>
    ‖u a‖ ^ 2 * ‖d b‖ ^ 2 + ‖u a‖ * ‖d a‖ * (‖u b‖ * ‖d b‖)
  have hT (a b : ι) : ‖T a b‖ ≤ G a b := by
    refine (norm_add_le _ _).trans_eq ?_
    simp only [norm_mul, norm_star, G]
    ring
  have hA : amplitude K (c • u) u d (c' • d) = star c * star c' * ∑ a, ∑ b, K a b * T a b := by
    simp only [amplitude, mul_sum, Pi.smul_apply, smul_eq_mul, star_mul', T]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have hdiag : ∑ a, T a a = ((2 * s : ℝ) : ℂ) := by
    simp only [hsdef, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, mul_sum,
      ← Complex.conj_mul', T, RCLike.star_def]
    exact sum_congr rfl fun a _ => by push_cast; ring
  have hG : ∑ a, ∑ b, G a b = 1 + t ^ 2 := by
    simp only [G, sum_add_distrib, ← mul_sum, ← sum_mul, hu1, hd1, ← ht]
    ring
  have hGdiag : ∑ a, G a a = 2 * s := by
    rw [hsdef, mul_sum]
    exact sum_congr rfl fun a _ => by simp only [G]; ring
  have hsplit : ∑ a, ∑ b, K a b * T a b =
      ((2 * s : ℝ) : ℂ) + ∑ a, ∑ b, (if a = b then 0 else K a b * T a b) := by
    rw [← hdiag, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    have h4 : T a a = ∑ b, if a = b then K a b * T a b else 0 := by simp [hK1]
    rw [h4, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => by split_ifs <;> simp
  have hoff : ‖∑ a, ∑ b, (if a = b then 0 else K a b * T a b)‖ ≤ x * (1 + t ^ 2 - 2 * s) := by
    have h4 (a b : ι) : ‖if a = b then 0 else K a b * T a b‖ ≤
        x * G a b - if a = b then x * G a b else 0 := by
      split_ifs with h
      · simp
      · rw [norm_mul, sub_zero]
        exact mul_le_mul (hK a b h) (hT a b) (norm_nonneg _) hx
    refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => (norm_sum_le _ _).trans
      (sum_le_sum fun b _ => h4 a b)).trans_eq ?_)
    simp only [sum_sub_distrib, Finset.sum_ite_eq, mem_univ, ite_true, ← mul_sum, hG, hGdiag]
    ring
  rw [hA, norm_mul, norm_mul, norm_star, norm_star, hc, hc', one_mul, one_mul, hsplit]
  have h5 := norm_sub_le_norm_add ((2 * s : ℝ) : ℂ)
    (∑ a, ∑ b, (if a = b then 0 else K a b * T a b))
  rw [Complex.norm_of_nonneg (by positivity)] at h5
  have h6 : x * t ^ 2 ≤ x := mul_le_of_le_one_right hx (pow_le_one₀ ht0 ht1)
  have h7 : (1 + x) * ‖star u ⬝ᵥ d‖ ^ 2 / Fintype.card ι ≤ (1 + x) * s := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hs (by linarith)
  linarith

/-! ### Mass matrices with given masses and fields; the bound is reached -/

/-- The mass matrix with the masses `m` and the fields `X` (left) and `Y` (right). -/
noncomputable def massMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (m : Fin n → ℝ)
    (Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  X.map star * diagonal (fun i => (m i : ℂ)) * Yᴴ

/-- The columns of `X` and `Y` are the fields of the mass matrix `massMatrix X m Y`. -/
theorem isMassPair_massMatrix {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ unitaryGroup (Fin n) ℂ) (hY : Y ∈ unitaryGroup (Fin n) ℂ) {m : Fin n → ℝ}
    (hm : ∀ i, 0 ≤ m i) (i : Fin n) :
    IsMassPair (massMatrix X m Y) (m i) (X.col i) (Y.col i) := by
  have h1 (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z ∈ unitaryGroup (Fin n) ℂ) :
      Zᴴ *ᵥ Z.col i = Pi.single i 1 := by
    rw [← mulVec_single_one, mulVec_mulVec, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hZ,
      one_mulVec]
  have h2 : diagonal (fun i => (m i : ℂ)) *ᵥ Pi.single i 1 = (m i : ℂ) • Pi.single i 1 := by
    rw [diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]
  have h3 (Z : Matrix (Fin n) (Fin n) ℂ) : Z.map star *ᵥ Pi.single i 1 = star (Z.col i) := by
    rw [mulVec_single_one]
    rfl
  refine ⟨hm i, col_unit hX i, col_unit hY i, ?_, ?_⟩
  · rw [massMatrix, ← mulVec_mulVec, ← mulVec_mulVec, h1 Y hY, h2, mulVec_smul, h3]
  · have h4 : (massMatrix X m Y)ᵀ = Y.map star * (diagonal (fun i => (m i : ℂ)) * Xᴴ) := by
      rw [massMatrix, transpose_mul, transpose_mul, diagonal_transpose]
      rfl
    rw [h4, ← mulVec_mulVec, ← mulVec_mulVec, h1 X hX, h2, mulVec_smul, h3]

/-- With the same fields on both sides the mass matrix is symmetric. -/
theorem transpose_massMatrix_self {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (m : Fin n → ℝ) :
    (massMatrix X m X)ᵀ = massMatrix X m X := by
  rw [massMatrix, transpose_mul, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  rfl

/-- The hypotheses of the two lower bounds hold for all unitary matrices `U`, `D` of fields and all
lists of different masses. -/
example {n : ℕ} [NeZero n] {U D : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (hD : D ∈ unitaryGroup (Fin n) ℂ) {m m' : Fin n → ℝ} (hm : StrictMono m)
    (hm' : StrictMono m') (h0 : 0 ≤ m 0) (h0' : 0 ≤ m' 0) :
    2 * ‖star (U.col 0) ⬝ᵥ D.col 0‖ ^ 2 / Fintype.card (Fin n) ≤
      ‖leading (U.col 0) (U.col 0) (D.col 0) (D.col 0)‖ := by
  have h1 := isMassPair_massMatrix hU hU fun i => h0.trans (hm.monotone (Fin.zero_le i))
  have h2 := isMassPair_massMatrix hD hD fun i => h0'.trans (hm'.monotone (Fin.zero_le i))
  exact le_norm_leading_of_mass (transpose_massMatrix_self U m) rfl (h1 0) (h2 0)
    ((transpose_massMatrix_self D m').symm ▸ h2 0)
    (isSimpleMass_of_isMassPair hU h1 fun _ hj => hm.injective.ne hj)
    (isSimpleMass_of_isMassPair hD h2 fun _ hj => hm'.injective.ne hj)

private theorem norm_apply_le_one [DecidableEq ι] {V : Matrix ι ι ℂ} (hV : V ∈ unitaryGroup ι ℂ)
    (i j : ι) : ‖V i j‖ ≤ 1 := by
  have h1 := single_le_sum (fun q _ => sq_nonneg ‖V i q‖) (mem_univ j)
  rw [sum_norm_sq_row hV] at h1
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1

/-- Two unit vectors with a given scalar product `z`, such that `|u_a| |d_a|` is the same for all
`a`. -/
private theorem exists_unit_pair {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ u d : Fin n → ℂ, star u ⬝ᵥ u = 1 ∧ star d ⬝ᵥ d = 1 ∧ star u ⬝ᵥ d = z ∧
      ∀ a, ‖u a‖ ^ 2 * ‖d a‖ ^ 2 = (‖z‖ / n) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : ((k + 2 : ℕ) : ℝ) = k + 2 := by push_cast; ring
  have hk0 : (0 : ℝ) < k + 2 := by positivity
  set v := ‖z‖ with hv
  have hv0 : 0 ≤ v := norm_nonneg z
  set w := v / (k + 2) with hw
  have hw0 : 0 ≤ w := by positivity
  have hwv : (k + 2) * w = v := by rw [hw]; field_simp
  -- `a + b` and `a - b` for the first two entries
  set p := √(1 - k * w + 2 * w)
  set q := √(1 - k * w - 2 * w)
  have hp : p ^ 2 = 1 - k * w + 2 * w := Real.sq_sqrt (by nlinarith)
  have hq : q ^ 2 = 1 - k * w - 2 * w := Real.sq_sqrt (by nlinarith)
  have hqp : q ≤ p := Real.sqrt_le_sqrt (by linarith)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hr : √w ^ 2 = w := Real.sq_sqrt hw0
  obtain ⟨e, he, hez⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ (v : ℂ) * e = z :=
    ⟨Complex.exp (z.arg * Complex.I), Complex.norm_exp_ofReal_mul_I _,
      Complex.norm_mul_exp_arg_mul_I z⟩
  let f : Fin (k + 2) → ℝ := Fin.cons ((p + q) / 2) (Fin.cons ((p - q) / 2) fun _ => √w)
  let g : Fin (k + 2) → ℝ := Fin.cons ((p - q) / 2) (Fin.cons ((p + q) / 2) fun _ => √w)
  have hf : ∑ a, f a ^ 2 = 1 := by
    simp only [f, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hr, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linear_combination (hp + hq) / 2
  have hg : ∑ a, g a ^ 2 = 1 := by
    simp only [g, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hr, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linear_combination (hp + hq) / 2
  have hfg (a : Fin (k + 2)) : f a * g a = w := by
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a
    · simp only [f, g, Fin.cons_zero]
      linear_combination (hp - hq) / 4
    · simp only [f, g, Fin.cons_zero, Fin.cons_succ]
      linear_combination (hp - hq) / 4
    · simp only [f, g, Fin.cons_succ]
      rw [← sq, hr]
  refine ⟨fun a => f a, fun a => e * g a, ?_, ?_, ?_, fun a => ?_⟩
  · rw [star_dotProduct_self]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, hf, Complex.ofReal_one]
  · rw [star_dotProduct_self]
    simp only [norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, hg,
      Complex.ofReal_one]
  · have h1 (a : Fin (k + 2)) : star (f a : ℂ) * (e * g a) = w * e := by
      rw [← hfg a, RCLike.star_def, Complex.conj_ofReal]
      push_cast
      ring
    simp only [dotProduct, Pi.star_apply, h1, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← hez, ← hwv]
    push_cast
    ring
  · simp only [norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← mul_pow, hfg, hk]

/-- **The bound `2 |V_ud|² / N` is reached**, for every unitary matrix `V` of quark mixing and all
masses, as soon as there are two points. The field `e^c` is `d`, as it is for
`M_e = M_dᵀ`. -/
theorem exists_leading_eq {n : ℕ} (hn : 2 ≤ n) [NeZero n] {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V ∈ unitaryGroup (Fin n) ℂ) {m m' : Fin n → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hm' : ∀ i, 0 ≤ m' i) :
    ∃ (Mu Md : Matrix (Fin n) (Fin n) ℂ) (U D Uc Dc : Matrix (Fin n) (Fin n) ℂ), Muᵀ = Mu ∧
      (∀ i, IsMassPair Mu (m i) (Uc.col i) (U.col i)) ∧
      (∀ i, IsMassPair Md (m' i) (Dc.col i) (D.col i)) ∧ Uᴴ * D = V ∧
      ‖leading (Uc.col 0) (U.col 0) (D.col 0) (D.col 0)‖ = 2 * ‖V 0 0‖ ^ 2 / n := by
  obtain ⟨u, d, hu, hd, hud, hp⟩ := exists_unit_pair hn (norm_apply_le_one hV 0 0)
  obtain ⟨U, hU, hU'⟩ := Matrix.exists_mem_unitaryGroup_mulVec_eq (𝕜 := ℂ)
    (x := ![Pi.single 0 1, V.col 0]) (y := ![u, d]) (by
      have h1 : star (Pi.single 0 1 : Fin n → ℂ) ⬝ᵥ V.col 0 = V 0 0 := by
        rw [← Pi.single_star, star_one, single_one_dotProduct, col_apply]
      have h2 : star (V.col 0) ⬝ᵥ (Pi.single 0 1 : Fin n → ℂ) = star (V 0 0) := by
        rw [dotProduct_single_one, Pi.star_apply, col_apply]
      have h3 : star d ⬝ᵥ u = star (V 0 0) := by rw [← hud, star_dotProduct]
      have h4 : star (Pi.single 0 1 : Fin n → ℂ) ⬝ᵥ Pi.single 0 1 = 1 := by
        rw [dotProduct_single_one, Pi.star_apply, Pi.single_eq_same, star_one]
      intro i j
      fin_cases i <;> fin_cases j
      · exact h4.trans hu.symm
      · exact h1.trans hud.symm
      · exact h2.trans h3.symm
      · exact (col_unit hV 0).trans hd.symm)
  have hU0 : U.col 0 = u := by simpa using hU' 0
  have hD0 : (U * V).col 0 = d := by
    have h1 : U *ᵥ V.col 0 = d := hU' 1
    rw [← h1, ← mulVec_single_one, ← mulVec_single_one, mulVec_mulVec]
  have hD : U * V ∈ unitaryGroup (Fin n) ℂ := mul_mem hU hV
  refine ⟨massMatrix U m U, massMatrix (U * V) m' (U * V), U, U * V, U, U * V,
    transpose_massMatrix_self U m,
    isMassPair_massMatrix hU hU hm,
    isMassPair_massMatrix hD hD hm', ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hU, Matrix.one_mul]
  · have h1 := leading_smul_smul u d 1 1
    rw [one_smul, one_smul] at h1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    rw [hU0, hD0, h1, star_one, one_mul, one_mul, Complex.norm_of_nonneg (by positivity)]
    simp only [hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-! ### Lepton mixing free, the third family at its own point -/

private theorem norm_leading_smul {u x y : ι → ℂ} {c : ℂ} (hc : ‖c‖ = 1) :
    ‖leading (c • u) u x y‖ ^ 2 = 4 * ‖∑ a, (‖u a‖ : ℂ) ^ 2 * x a * star (y a)‖ ^ 2 := by
  have h1 : leading (c • u) u x y = 2 * star c * ∑ a, (‖u a‖ : ℂ) ^ 2 * x a * star (y a) := by
    simp only [leading, ← Complex.conj_mul', mul_sum, Pi.smul_apply, smul_eq_mul, star_mul',
      RCLike.star_def]
    exact sum_congr rfl fun a _ => by ring
  rw [h1, norm_mul, norm_mul, norm_star, hc, Complex.norm_two]
  ring

/-- **The sum over `e, μ` and `d, s`**, expressed by the third family. The columns `0, 1, 2` of `D`
are `d, s, b`, those of `E` are `e^c, μ^c, τ^c`; `u^c = c u` holds for symmetric `M_u`. -/
theorem sum_sq_leading {D E : Matrix (Fin 3) (Fin 3) ℂ} (hD : D ∈ unitaryGroup (Fin 3) ℂ)
    (hE : E ∈ unitaryGroup (Fin 3) ℂ) {u : Fin 3 → ℂ} {c : ℂ} (hc : ‖c‖ = 1) :
    ∑ l : Fin 2, ∑ q : Fin 2, ‖leading (c • u) u (D.col q.castSucc) (E.col l.castSucc)‖ ^ 2 =
      4 * ∑ a, ‖u a‖ ^ 4 * (1 - ‖D a 2‖ ^ 2 - ‖E a 2‖ ^ 2) +
        ‖leading (c • u) u (D.col 2) (E.col 2)‖ ^ 2 := by
  simp only [norm_leading_smul hc, col_apply]
  set F : Fin 3 → Fin 3 → ℝ := fun l q =>
    ‖∑ a, (‖u a‖ : ℂ) ^ 2 * D a q * star (E a l)‖ ^ 2 with hF
  have hrow (l : Fin 3) : ∑ q, F l q = ∑ a, ‖u a‖ ^ 4 * ‖E a l‖ ^ 2 := by
    have h1 := sum_norm_sq_sum_mul hD fun a => (‖u a‖ : ℂ) ^ 2 * star (E a l)
    simp only [norm_mul, norm_pow, norm_star, Complex.norm_real, norm_norm, mul_pow,
      ← pow_mul] at h1
    rw [← h1]
    refine sum_congr rfl fun q _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (sum_congr rfl fun a _ => ?_)
    ring
  have hcol (q : Fin 3) : ∑ l, F l q = ∑ a, ‖u a‖ ^ 4 * ‖D a q‖ ^ 2 := by
    have h1 := sum_norm_sq_sum_mul_star hE fun a => (‖u a‖ : ℂ) ^ 2 * D a q
    simpa only [norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_pow, ← pow_mul] using h1
  have htot : ∑ l, ∑ q, F l q = ∑ a, ‖u a‖ ^ 4 := by
    simp only [hrow]
    rw [sum_comm]
    simp only [← mul_sum, sum_norm_sq_row hE, mul_one]
  have h1 := hrow 2
  have h2 := hcol 2
  have h3 : ∑ a, ‖u a‖ ^ 4 * (1 - ‖D a 2‖ ^ 2 - ‖E a 2‖ ^ 2) =
      ∑ a, ‖u a‖ ^ 4 - ∑ a, ‖u a‖ ^ 4 * ‖D a 2‖ ^ 2 - ∑ a, ‖u a‖ ^ 4 * ‖E a 2‖ ^ 2 := by
    simp only [mul_sub, mul_one, sum_sub_distrib]
  rw [h3, ← h1, ← h2, ← htot]
  simp only [← mul_sum]
  change 4 * ∑ l : Fin 2, ∑ q : Fin 2, F l.castSucc q.castSucc = _ + 4 * F 2 2
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one]
  ring

/-- **Lower bound 2 without mixing of the third family**: `b` and `τ` have no part at the points of
the other two families, and `u` has none at the third point. Then `V_ub = 0`. -/
theorem two_le_sum_sq {D E : Matrix (Fin 3) (Fin 3) ℂ} (hD : D ∈ unitaryGroup (Fin 3) ℂ)
    (hE : E ∈ unitaryGroup (Fin 3) ℂ) {u : Fin 3 → ℂ} (hu : star u ⬝ᵥ u = 1) {c : ℂ}
    (hc : ‖c‖ = 1) (hu2 : u 2 = 0) (hb : D 0 2 = 0 ∧ D 1 2 = 0) (ht : E 0 2 = 0 ∧ E 1 2 = 0) :
    2 ≤ ∑ l : Fin 2, ∑ q : Fin 2,
      ‖leading (c • u) u (D.col q.castSucc) (E.col l.castSucc)‖ ^ 2 := by
  have hu1 := sum_norm_sq_eq_one hu
  rw [sum_sq_leading hD hE hc]
  rw [Fin.sum_univ_three, hu2] at hu1
  rw [Fin.sum_univ_three, hu2, hb.1, hb.2, ht.1, ht.2]
  simp only [norm_zero] at hu1 ⊢
  nlinarith [sq_nonneg (‖u 0‖ ^ 2 - ‖u 1‖ ^ 2),
    sq_nonneg ‖leading (c • u) u (D.col 2) (E.col 2)‖]

/-- A unitary matrix whose last column lies at the third point. -/
private theorem norm_last_of_col {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (ht : U 0 2 = 0 ∧ U 1 2 = 0) : ‖U 2 2‖ = 1 ∧ U 2 0 = 0 := by
  have h1 := sum_norm_sq_col hU 2
  have h2 := sum_norm_sq_row hU 2
  rw [Fin.sum_univ_three, ht.1, ht.2] at h1
  rw [Fin.sum_univ_three] at h2
  simp only [norm_zero] at h1
  have h3 : ‖U 2 2‖ ^ 2 = 1 := by linarith
  have h4 : ‖U 2 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖U 2 0‖, sq_nonneg ‖U 2 1‖]
  exact ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3,
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)⟩

/-- **Lower bound for every quark mixing** `V = Uᴴ D`, with `t` and `τ` at the third point: the sum
over `e, μ` and `d, s` is at least `4 |V_tb|² / (1 + |V_tb|²)`. -/
theorem le_sum_sq {U D E : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (hD : D ∈ unitaryGroup (Fin 3) ℂ) (hE : E ∈ unitaryGroup (Fin 3) ℂ) {c : ℂ} (hc : ‖c‖ = 1)
    (ht : U 0 2 = 0 ∧ U 1 2 = 0) (hτ : E 0 2 = 0 ∧ E 1 2 = 0) :
    4 * ‖(Uᴴ * D) 2 2‖ ^ 2 / (1 + ‖(Uᴴ * D) 2 2‖ ^ 2) ≤
      ∑ l : Fin 2, ∑ q : Fin 2,
        ‖leading (c • U.col 0) (U.col 0) (D.col q.castSucc) (E.col l.castSucc)‖ ^ 2 := by
  obtain ⟨h22, h20⟩ := norm_last_of_col hU ht
  have hV : ‖(Uᴴ * D) 2 2‖ = ‖D 2 2‖ := by
    rw [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply, conjTranspose_apply,
      conjTranspose_apply, ht.1, ht.2, star_zero, zero_mul, zero_mul, zero_add, zero_add,
      norm_mul, norm_star, h22, one_mul]
  have hu := sum_norm_sq_col hU 0
  have hd := sum_norm_sq_col hD 2
  rw [Fin.sum_univ_three, h20] at hu
  rw [Fin.sum_univ_three] at hd
  rw [sum_sq_leading hD hE hc, hV, Fin.sum_univ_three]
  simp only [col_apply, hτ.1, hτ.2, h20, norm_zero] at hu ⊢
  have h0 := sq_nonneg ‖leading (c • U.col 0) (U.col 0) (D.col 2) (E.col 2)‖
  set p := ‖U 0 0‖ ^ 2
  set q := ‖U 1 0‖ ^ 2
  set x := ‖D 0 2‖ ^ 2 with hx
  set y := ‖D 1 2‖ ^ 2 with hy
  set t := ‖D 2 2‖ ^ 2 with ht
  have hx0 : 0 ≤ x := sq_nonneg _
  have hy0 : 0 ≤ y := sq_nonneg _
  have ht0 : 0 ≤ t := sq_nonneg _
  have hp4 : ‖U 0 0‖ ^ 4 = p ^ 2 := by simp only [p]; ring
  have hq4 : ‖U 1 0‖ ^ 4 = q ^ 2 := by simp only [q]; ring
  have hpq : q = 1 - p := by linarith
  have htxy : t = 1 - x - y := by linarith
  rw [hp4, hq4, div_le_iff₀ (by positivity)]
  have key : t ≤ (p ^ 2 * (1 - x) + q ^ 2 * (1 - y)) * (1 + t) := by
    have h1 : (p ^ 2 * (1 - x) + q ^ 2 * (1 - y)) * (1 + t) =
        (p * (1 - x) - q * (1 - y)) ^ 2 + (t + x * y) := by
      rw [htxy, hpq]
      ring
    rw [h1]
    nlinarith [sq_nonneg (p * (1 - x) - q * (1 - y)), mul_nonneg hx0 hy0]
  nlinarith [mul_nonneg h0 (by linarith : 0 ≤ 1 + t)]

/-- A unitary matrix with the last column at the third point, whose first column is orthogonal to
given numbers `a, b` at the first two points. -/
private theorem exists_col_orthogonal (a b : ℂ) :
    ∃ E ∈ unitaryGroup (Fin 3) ℂ, E 0 2 = 0 ∧ E 1 2 = 0 ∧
      a * star (E 0 0) + b * star (E 1 0) = 0 := by
  by_cases h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0
  · have ha : a = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]))
    have hb : b = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]))
    exact ⟨1, one_mem _, by simp, by simp, by simp [ha, hb]⟩
  set r : ℝ := √(‖a‖ ^ 2 + ‖b‖ ^ 2) with hr
  have hr2 : r ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : (r : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    rintro h0
    rw [h0] at hr2
    exact h (by linarith)
  have hab : a * conj a + b * conj b = (r : ℂ) ^ 2 := by
    rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow r, hr2]
    push_cast
    rfl
  let E : Matrix (Fin 3) (Fin 3) ℂ :=
    !![star b / r, a / r, 0; -star a / r, b / r, 0; 0, 0, 1]
  have hrc : star (r : ℂ) = r := by rw [RCLike.star_def, Complex.conj_ofReal]
  refine ⟨E, ?_, rfl, rfl, ?_⟩
  · rw [mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [E, star_apply] <;> field_simp <;>
      first | linear_combination hab | ring
  · change a * star (star b / r) + b * star (-star a / r) = 0
    rw [star_div₀, star_div₀, star_neg, star_star, star_star, hrc]
    ring

/-- **The constant 2 is wrong as soon as `|V_tb| < 1`**: for every unitary `V` there are fields with
`t` and `τ` at the third point and the sum `1 + |V_tb|²`; the decay to `e⁺π⁰` vanishes for them. -/
theorem exists_sum_sq_eq {V : Matrix (Fin 3) (Fin 3) ℂ} (hV : V ∈ unitaryGroup (Fin 3) ℂ) :
    ∃ U D E : Matrix (Fin 3) (Fin 3) ℂ, U ∈ unitaryGroup (Fin 3) ℂ ∧ E ∈ unitaryGroup (Fin 3) ℂ ∧
      Uᴴ * D = V ∧ (U 0 2 = 0 ∧ U 1 2 = 0) ∧ (E 0 2 = 0 ∧ E 1 2 = 0) ∧
      leading (U.col 0) (U.col 0) (D.col 0) (E.col 0) = 0 ∧
      ∑ l : Fin 2, ∑ q : Fin 2,
        ‖leading (U.col 0) (U.col 0) (D.col q.castSucc) (E.col l.castSucc)‖ ^ 2 =
          1 + ‖V 2 2‖ ^ 2 := by
  set s : ℂ := (((√2)⁻¹ : ℝ) : ℂ) with hs
  have hsr : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt two_pos.le, one_div]
  have hss : s * s = 1 / 2 := by
    rw [← sq, hs, ← Complex.ofReal_pow, hsr]
    norm_num
  have hsn : ‖s‖ ^ 2 = 1 / 2 := by rw [hs, Complex.norm_real, Real.norm_eq_abs, sq_abs, hsr]
  have hsc : star s = s := by rw [hs, RCLike.star_def, Complex.conj_ofReal]
  let U : Matrix (Fin 3) (Fin 3) ℂ := !![s, s, 0; s, -s, 0; 0, 0, 1]
  have hU : U ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [U, star_apply, hsc, hss] <;> norm_num
  have hD : U * V ∈ unitaryGroup (Fin 3) ℂ := mul_mem hU hV
  obtain ⟨E, hE, hE02, hE12, hE0⟩ := exists_col_orthogonal ((U * V) 0 0) ((U * V) 1 0)
  have hUD : Uᴴ * (U * V) = V := by
    rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hU, Matrix.one_mul]
  refine ⟨U, U * V, E, hU, hE, hUD, ⟨rfl, rfl⟩, ⟨hE02, hE12⟩, ?_, ?_⟩
  · have h1 : leading (U.col 0) (U.col 0) ((U * V).col 0) (E.col 0) =
        2 * (s * s) * ((U * V) 0 0 * star (E 0 0) + (U * V) 1 0 * star (E 1 0)) := by
      rw [leading, Fin.sum_univ_three]
      simp only [col_apply, show U 0 0 = s from rfl, show U 1 0 = s from rfl,
        show U 2 0 = 0 from rfl, hsc]
      ring
    rw [h1, hE0, mul_zero]
  · have h1 := sum_sq_leading hD hE (u := U.col 0) (c := 1) norm_one
    rw [one_smul] at h1
    have h2 : leading (U.col 0) (U.col 0) ((U * V).col 2) (E.col 2) = 0 := by
      rw [leading, Fin.sum_univ_three]
      simp only [col_apply, hE02, hE12, show U 2 0 = 0 from rfl]
      simp
    have h3 : (U * V) 2 2 = V 2 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp [U]
    have h4 := sum_norm_sq_col hD 2
    have h5 : ‖s‖ ^ 4 = 1 / 4 := by
      rw [show ‖s‖ ^ 4 = (‖s‖ ^ 2) ^ 2 by ring, hsn]
      norm_num
    rw [Fin.sum_univ_three, h3] at h4
    rw [h1, h2, Fin.sum_univ_three]
    simp only [col_apply, hE02, hE12, show U 0 0 = s from rfl, show U 1 0 = s from rfl,
      show U 2 0 = 0 from rfl, norm_zero, h5]
    linarith

/-! ### No lower bound without mass relations -/

private theorem isDiag_massMatrix_one {n : ℕ} (m : Fin n → ℝ) : (massMatrix 1 m 1).IsDiag := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).map star = 1 := by
    rw [Matrix.map_one _ (star_zero _) (star_one _)]
  rw [massMatrix, h1, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
  exact isDiag_diagonal _

/-- The permutation matrix which exchanges the first and the third point. -/
private def swapFields : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

private theorem swapFields_mem : swapFields ∈ unitaryGroup (Fin 3) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [swapFields, star_apply]

/-- **`τ^c` in the 10 of `u^c`, with the places of the fields.** As `exists_leading_eq_zero`, and
`M_u` is diagonal, `u^c`, `u` and `τ^c` lie in the first 10. -/
theorem exists_isDiag_leading_eq_zero {V : Matrix (Fin 3) (Fin 3) ℂ}
    (hV : V ∈ unitaryGroup (Fin 3) ℂ) {mu md me : Fin 3 → ℝ} (hmu : ∀ i, 0 ≤ mu i)
    (hmd : ∀ i, 0 ≤ md i) (hme : ∀ i, 0 ≤ me i) :
    ∃ Mu Md Me U D E Dc L : Matrix (Fin 3) (Fin 3) ℂ, Mu.IsDiag ∧
      (∀ i, IsMassPair Mu (mu i) (U.col i) (U.col i)) ∧
      (∀ i, IsMassPair Md (md i) (Dc.col i) (D.col i)) ∧
      (∀ i, IsMassPair Me (me i) (E.col i) (L.col i)) ∧ Uᴴ * D = V ∧
      (∀ a ≠ 0, U a 0 = 0) ∧ (∀ a ≠ 0, E a 2 = 0) ∧
      ∀ q, ∀ l ≠ 2, leading (U.col 0) (U.col 0) (D.col q) (E.col l) = 0 := by
  refine ⟨massMatrix 1 mu 1, massMatrix V md V, massMatrix swapFields me swapFields, 1, V,
    swapFields, V, swapFields, isDiag_massMatrix_one mu,
    isMassPair_massMatrix (one_mem _) (one_mem _) hmu, isMassPair_massMatrix hV hV hmd,
    isMassPair_massMatrix swapFields_mem swapFields_mem hme, by simp,
    fun a ha => Matrix.one_apply_ne ha, fun a ha => ?_, fun q l hl => ?_⟩
  · fin_cases a
    · exact absurd rfl ha
    · rfl
    · rfl
  · have h1 : swapFields 0 l = 0 := by
      fin_cases l
      · rfl
      · rfl
      · exact absurd rfl hl
    rw [leading, Fin.sum_univ_three]
    simp [col_apply, h1]

/-- **No lower bound, first example.** For every quark mixing `V` and all masses there are mass
matrices with `M_u` symmetric such that all leading amplitudes with `e` and `μ` vanish. In the
example `τ^c` lies in the 10 of `u^c`, see `exists_isDiag_leading_eq_zero`. -/
theorem exists_leading_eq_zero {V : Matrix (Fin 3) (Fin 3) ℂ} (hV : V ∈ unitaryGroup (Fin 3) ℂ)
    {mu md me : Fin 3 → ℝ} (hmu : ∀ i, 0 ≤ mu i) (hmd : ∀ i, 0 ≤ md i) (hme : ∀ i, 0 ≤ me i) :
    ∃ Mu Md Me U D E Dc L : Matrix (Fin 3) (Fin 3) ℂ, Muᵀ = Mu ∧
      (∀ i, IsMassPair Mu (mu i) (U.col i) (U.col i)) ∧
      (∀ i, IsMassPair Md (md i) (Dc.col i) (D.col i)) ∧
      (∀ i, IsMassPair Me (me i) (E.col i) (L.col i)) ∧ Uᴴ * D = V ∧
      ∀ q, ∀ l ≠ 2, leading (U.col 0) (U.col 0) (D.col q) (E.col l) = 0 := by
  obtain ⟨Mu, Md, Me, U, D, E, Dc, L, h1, h2, h3, h4, h5, -, -, h6⟩ :=
    exists_isDiag_leading_eq_zero hV hmu hmd hme
  exact ⟨Mu, Md, Me, U, D, E, Dc, L, h1.isSymm, h2, h3, h4, h5, h6⟩

/-- **`u^c` in the 10 of `b`, with the places of the fields.** As `exists_amplitude_eq`, and `M_d`
is diagonal, `u^c` and `b` lie in the third 10. So `M_e = M_dᵀ = M_d` is allowed, with
`e^c = d`. -/
theorem exists_isDiag_amplitude_eq {V : Matrix (Fin 3) (Fin 3) ℂ}
    (hV : V ∈ unitaryGroup (Fin 3) ℂ) {mu md : Fin 3 → ℝ} (hmu : ∀ i, 0 ≤ mu i)
    (hmd : ∀ i, 0 ≤ md i) :
    ∃ Mu Md Uc U D : Matrix (Fin 3) (Fin 3) ℂ, Md.IsDiag ∧
      (∀ i, IsMassPair Mu (mu i) (Uc.col i) (U.col i)) ∧
      (∀ i, IsMassPair Md (md i) (D.col i) (D.col i)) ∧ Uᴴ * D = V ∧
      (∀ a ≠ 2, Uc a 0 = 0) ∧ (∀ a ≠ 2, D a 2 = 0) ∧
      (∀ q ≠ 2, ∀ ec, leading (Uc.col 0) (U.col 0) (D.col q) ec = 0) ∧
      ∀ q ≠ 2, ∀ ec K, amplitude K (Uc.col 0) (U.col 0) (D.col q) ec =
        star (V 0 2) * ∑ b, K 2 b * (star (ec b) * D b q) := by
  have hq (q : Fin 3) (h : q ≠ 2) : (1 : Matrix (Fin 3) (Fin 3) ℂ) 2 q = 0 :=
    Matrix.one_apply_ne' h
  refine ⟨massMatrix swapFields mu Vᴴ, massMatrix 1 md 1, swapFields, Vᴴ, 1,
    isDiag_massMatrix_one md, isMassPair_massMatrix swapFields_mem (conjTranspose_mem hV) hmu,
    isMassPair_massMatrix (one_mem _) (one_mem _) hmd, by simp, fun a ha => ?_,
    fun a ha => Matrix.one_apply_ne ha, fun q h ec => ?_, fun q h ec K => ?_⟩
  · fin_cases a
    · rfl
    · rfl
    · exact absurd rfl ha
  · rw [leading, Fin.sum_univ_three]
    simp [col_apply, swapFields, hq q h]
  · rw [amplitude, Fin.sum_univ_three, mul_sum]
    have h0 : swapFields 0 0 = 0 := rfl
    have h1 : swapFields 1 0 = 0 := rfl
    have h2 : swapFields 2 0 = 1 := rfl
    simp only [col_apply, h0, h1, h2, hq q h, conjTranspose_apply, star_zero, star_one, zero_mul,
      mul_zero, add_zero, sum_const_zero, zero_add, one_mul]
    exact sum_congr rfl fun b _ => by ring

/-- **No lower bound, second example.** For every quark mixing `V` and all masses there are mass
matrices such that every amplitude with `q = d, s` is `V_ub*` times a sum over the points, for every
field `e^c` and every Green function `K`, and the leading one vanishes. In the example `u^c` lies in
the 10 of `b`, see `exists_isDiag_amplitude_eq`. -/
theorem exists_amplitude_eq {V : Matrix (Fin 3) (Fin 3) ℂ} (hV : V ∈ unitaryGroup (Fin 3) ℂ)
    {mu md : Fin 3 → ℝ} (hmu : ∀ i, 0 ≤ mu i) (hmd : ∀ i, 0 ≤ md i) :
    ∃ Mu Md Uc U D : Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i, IsMassPair Mu (mu i) (Uc.col i) (U.col i)) ∧
      (∀ i, IsMassPair Md (md i) (D.col i) (D.col i)) ∧ Uᴴ * D = V ∧
      (∀ q ≠ 2, ∀ ec, leading (Uc.col 0) (U.col 0) (D.col q) ec = 0) ∧
      ∀ q ≠ 2, ∀ ec K, amplitude K (Uc.col 0) (U.col 0) (D.col q) ec =
        star (V 0 2) * ∑ b, K 2 b * (star (ec b) * D b q) := by
  obtain ⟨Mu, Md, Uc, U, D, -, h1, h2, h3, -, -, h4, h5⟩ := exists_isDiag_amplitude_eq hV hmu hmd
  exact ⟨Mu, Md, Uc, U, D, h1, h2, h3, h4, h5⟩

/-! ### The upper bound, and the decays to antineutrinos -/

/-- **Upper bound.** For every flavour structure `|A(e,d)| ≤ 1 + |V_ud|`. -/
theorem norm_leading_le {uc u d ec : ι → ℂ} (h1 : star uc ⬝ᵥ uc = 1) (h2 : star u ⬝ᵥ u = 1)
    (h3 : star d ⬝ᵥ d = 1) (h4 : star ec ⬝ᵥ ec = 1) :
    ‖leading uc u d ec‖ ≤ 1 + ‖star u ⬝ᵥ d‖ := by
  classical
  have h1' := sum_norm_sq_eq_one h1
  have h2' := sum_norm_sq_eq_one h2
  have h3' := sum_norm_sq_eq_one h3
  have h4' := sum_norm_sq_eq_one h4
  set v := ‖star u ⬝ᵥ d‖ with hv
  have hv0 : 0 ≤ v := norm_nonneg _
  -- at one point
  have hone (a : ι) : 2 * (‖u a‖ * ‖d a‖) ≤ 1 + v := by
    have h5 : star u ⬝ᵥ d = star (u a) * d a + ∑ b ∈ univ.erase a, star (u b) * d b :=
      (add_sum_erase _ _ (mem_univ a)).symm
    have h6 : ‖∑ b ∈ univ.erase a, star (u b) * d b‖ ≤
        ∑ b ∈ univ.erase a, (‖u b‖ ^ 2 + ‖d b‖ ^ 2) / 2 := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
      rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖u b‖ - ‖d b‖)]
    have h7 : (‖u a‖ ^ 2 + ‖d a‖ ^ 2) / 2 +
        ∑ b ∈ univ.erase a, (‖u b‖ ^ 2 + ‖d b‖ ^ 2) / 2 = 1 := by
      rw [add_sum_erase _ (fun b => (‖u b‖ ^ 2 + ‖d b‖ ^ 2) / 2) (mem_univ a), ← sum_div,
        sum_add_distrib, h2', h3']
      norm_num
    have h8 := norm_sub_le_norm_add (star (u a) * d a) (∑ b ∈ univ.erase a, star (u b) * d b)
    rw [← h5, ← hv, norm_mul, norm_star] at h8
    nlinarith [sq_nonneg (‖u a‖ - ‖d a‖)]
  have h5 : ∑ a, ‖uc a‖ * ‖ec a‖ ≤ 1 := by
    have h6 : ∑ a, ‖uc a‖ * ‖ec a‖ ≤ ∑ a, (‖uc a‖ ^ 2 + ‖ec a‖ ^ 2) / 2 :=
      sum_le_sum fun a _ => by nlinarith [sq_nonneg (‖uc a‖ - ‖ec a‖)]
    rw [← sum_div, sum_add_distrib, h1', h4'] at h6
    linarith
  calc ‖leading uc u d ec‖ ≤ 2 * ∑ a, ‖star (uc a) * u a * d a * star (ec a)‖ := by
        rw [leading, norm_mul, Complex.norm_two]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) two_pos.le
    _ = ∑ a, 2 * (‖u a‖ * ‖d a‖) * (‖uc a‖ * ‖ec a‖) := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        simp only [norm_mul, norm_star]
        ring
    _ ≤ ∑ a, (1 + v) * (‖uc a‖ * ‖ec a‖) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hone a) (by positivity)
    _ ≤ 1 + v := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (by positivity) h5

private theorem sum_castSucc_le {f : Fin 3 → ℝ} (hf : ∀ l, 0 ≤ f l) :
    ∑ l : Fin 2, f l.castSucc ≤ ∑ l, f l := by
  rw [Fin.sum_univ_castSucc (n := 2)]
  exact le_add_of_nonneg_right (hf _)

/-- **The decays to `ν̄ π⁺` against those to `l⁺ π⁰`** in four-dimensional SU(5), where the Green
function is constant (`K = 1`), with `M_u` symmetric, so `u^c = c u`. The columns of `E` and `L` are
the fields `e^c` and `l` of the charged leptons, `Dc.col 0` is the field `d^c` in the space of the
5̄'s, the columns of `N` are the neutrinos, `r` is the ratio of the two running factors. In the same
units the rate to `ν̄ π⁺` is the last factor on the right, the one to `l⁺ π⁰`, summed over `e` and
`μ`, the last factor on the left; the factor 2 is isospin. -/
theorem rate_le_rate {U D E Dc L N : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (hD : D ∈ unitaryGroup (Fin 3) ℂ) (hE : E ∈ unitaryGroup (Fin 3) ℂ)
    (hDc : Dc ∈ unitaryGroup (Fin 3) ℂ) (hL : L ∈ unitaryGroup (Fin 3) ℂ)
    (hN : N ∈ unitaryGroup (Fin 3) ℂ) {c : ℂ} (hc : ‖c‖ = 1) (r : ℝ) :
    2 * ‖(Uᴴ * D) 0 0‖ ^ 2 * (r ^ 2 * ∑ l : Fin 2,
        ‖amplitude (fun _ _ => 1) (c • U.col 0) (U.col 0) (D.col 0) (E.col l.castSucc)‖ ^ 2 +
      ∑ l : Fin 2, ‖(star (c • U.col 0) ⬝ᵥ U.col 0) *
        (star (Dc.col 0) ⬝ᵥ L.col l.castSucc)‖ ^ 2) ≤
    (r ^ 2 * (1 + 3 * ‖(Uᴴ * D) 0 0‖ ^ 2) + 1) * (2 * ∑ l, ‖(star (c • U.col 0) ⬝ᵥ D.col 0) *
      (star (Dc.col 0) ⬝ᵥ N.col l)‖ ^ 2) := by
  set u := U.col 0
  set d := D.col 0
  have hu : star u ⬝ᵥ u = 1 := col_unit hU 0
  have hd : star d ⬝ᵥ d = 1 := col_unit hD 0
  have hcu (x : Fin 3 → ℂ) : star (c • u) ⬝ᵥ x = star c * (star u ⬝ᵥ x) := by
    rw [star_smul, smul_dotProduct, smul_eq_mul]
  set z := star u ⬝ᵥ d with hz
  have hV : (Uᴴ * D) 0 0 = z := rfl
  -- the scalar products of a unit vector with a basis
  have hsum (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : X ∈ unitaryGroup (Fin 3) ℂ) :
      ∑ l, ‖star (Dc.col 0) ⬝ᵥ X.col l‖ ^ 2 = 1 := by
    have h1 := sum_norm_sq_sum_mul hX (star (Dc.col 0))
    simp only [Pi.star_apply, norm_star] at h1
    rw [sum_norm_sq_eq_one (col_unit hDc 0)] at h1
    exact h1
  have hK (l : Fin 3) : ‖amplitude (fun _ _ => 1) (c • u) u d (E.col l)‖ ^ 2 =
      ‖∑ a, (d + z • u) a * star (E a l)‖ ^ 2 := by
    have h1 : amplitude (fun _ _ => 1) (c • u) u d (E.col l) =
        (star (c • u) ⬝ᵥ u) * (star (E.col l) ⬝ᵥ d) +
          (star (c • u) ⬝ᵥ d) * (star (E.col l) ⬝ᵥ u) := by
      simp only [amplitude, dotProduct, one_mul, sum_mul_sum, sum_add_distrib, Pi.star_apply]
    have h2 : ∑ a, (d + z • u) a * star (E a l) =
        (star (E.col l) ⬝ᵥ d) + z * (star (E.col l) ⬝ᵥ u) := by
      simp only [dotProduct, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply, col_apply]
      exact sum_congr rfl fun a _ => by ring
    rw [h1, h2, hcu, hcu, hu, mul_one, mul_assoc, ← mul_add, norm_mul, norm_star, hc, one_mul]
  have hnorm : ∑ a, ‖(d + z • u) a‖ ^ 2 = 1 + 3 * ‖z‖ ^ 2 := by
    have h1 : star d ⬝ᵥ u = star z := by rw [hz, star_dotProduct]
    have h2 : star (d + z • u) ⬝ᵥ (d + z • u) = ((1 + 3 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, hd, hu, h1, ← hz]
      simp only [smul_eq_mul, RCLike.star_def]
      push_cast
      rw [← Complex.conj_mul']
      ring
    rw [star_dotProduct_self] at h2
    exact_mod_cast h2
  have hA : ∑ l : Fin 2,
      ‖amplitude (fun _ _ => 1) (c • u) u d (E.col l.castSucc)‖ ^ 2 ≤ 1 + 3 * ‖z‖ ^ 2 := by
    rw [← hnorm, ← sum_norm_sq_sum_mul_star hE]
    simp only [hK]
    exact sum_castSucc_le fun _ => sq_nonneg _
  have hB : ∑ l : Fin 2, ‖(star (c • u) ⬝ᵥ u) * (star (Dc.col 0) ⬝ᵥ L.col l.castSucc)‖ ^ 2 ≤ 1 := by
    rw [← hsum L hL]
    simp only [hcu, hu, mul_one, norm_mul, norm_star, hc, one_mul]
    exact sum_castSucc_le fun _ => sq_nonneg _
  have hC : ∑ l, ‖(star (c • u) ⬝ᵥ d) * (star (Dc.col 0) ⬝ᵥ N.col l)‖ ^ 2 = ‖z‖ ^ 2 := by
    simp only [hcu, norm_mul, norm_star, hc, one_mul, mul_pow, ← mul_sum, hsum N hN, mul_one, ← hz]
  rw [hC, hV]
  calc _ ≤ 2 * ‖z‖ ^ 2 * (r ^ 2 * (1 + 3 * ‖z‖ ^ 2) + 1) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hA (sq_nonneg r)) hB) (by positivity)
    _ = _ := by ring

/-- The lower bound for the ratio of the two rates lies between `0.361` and `0.362`, if
`|V_ud| = 0.97367` and `r = 1.05`. -/
theorem ratio_value :
    0.361 < 2 * (0.97367 : ℝ) ^ 2 / (1.05 ^ 2 * (1 + 3 * 0.97367 ^ 2) + 1) ∧
      2 * (0.97367 : ℝ) ^ 2 / (1.05 ^ 2 * (1 + 3 * 0.97367 ^ 2) + 1) < 0.362 := by
  norm_num

end Proton
