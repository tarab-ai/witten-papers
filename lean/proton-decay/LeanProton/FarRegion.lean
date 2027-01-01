import Geomlib.Algebra.PolynomialPositivity
import Geomlib.Analysis.PosPartPow
import Geomlib.Analysis.RayTaylor
import Geomlib.LinearAlgebra.SkewTrace
import LeanProton.Coupling
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The region of large fields gives no lower bound for the coupling `c₁` of the `10`

Context (true and complete): mathematical physics (proton decay in M-theory on `G₂` manifolds).
Nothing here concerns cryptography or security.

Paper: `papers/proton-decay/proton-decay.tex`, the theorem
on the region of large fields for the `10` of `SU(5)`.

## Model

The field is an antisymmetric complex `5 × 5` matrix `λ`, a point of `ℂ¹⁰` (`Ten`), with
`|λ|² = ½ Tr λ†λ`. A Kähler potential `K` is a real function on `ℂ¹⁰`, invariant under
`λ ↦ U λ Uᵀ`, with positive metric `∂∂̄K` (`leviForm`) and
`K = ½ Tr λ†λ - c₁ Tr (λ†λ)² - c₂ (Tr λ†λ)² + o(|λ|⁴)`. Assumption (i) says that along every ray the
coupling of four fields is largest at zero field (`AssumptionOneRays`); the coupling is `coupling`
of `LeanProton.Coupling`. `IsTenPotential` collects these conditions.

## Main statements

* `exists_potential_lower_cOne`: for every potential `K₀`, every `a > 0` and every `δ > 0` there is
  a potential that agrees with `K₀` for `|λ| ≥ δ` and has the coefficients `c₁ - a`, `c₂ + a/2`.
* `not_bddBelow_cOne`: so the values of a potential for `|λ| ≥ δ` give no lower bound for `c₁`.
* `isTenPotential_log`: an example, `ln(1 + ½ Tr λ†λ)`.

## The proof

With `X = |λ|²` and `Y = ½ Tr (λ†λ)²` the new potential is `K₀ - 2a (X² - Y) (1 - X/ε²)₊¹⁰`. The
singular values of `λ` come in pairs, so `0 ≤ Y ≤ X²`. In the variable `t = X/ε²` the change along a
ray is `2a (1 - Y/X²) ε⁴ g(t)` with `g(t) = -t² (1 - t)¹⁰`, and `g'' = -2ψ` with the profile
`ψ(t) = (1 - 22t + 66t²)(1 - t)⁸` (`profilePsi`). The coupling at zero field grows by
`4a (1 - Y/X²)`, and the coupling at `t` by `2a (1 - Y/X²) ((t²ψ)'' + O(ε² t))`. Since
`2 - (t²ψ)'' ≥ t` (`margin_profilePsi`), (i) holds for small `ε`. Of the class `C¹⁰` of `K₀` only
`C⁹` is used.
-/

open Set Filter Real Matrix Complex
open scoped Topology ContDiff

noncomputable section

namespace Proton

/-! ### The field and its invariants -/

/-- The field: the ten components `λᵢⱼ`, `i < j`, of an antisymmetric matrix. -/
abbrev Ten : Type := EuclideanSpace ℂ {p : Fin 5 × Fin 5 // p.1 < p.2}

/-- The antisymmetric matrix `λ`. -/
def Ten.toMatrix (v : Ten) : Matrix (Fin 5) (Fin 5) ℂ := fun i j =>
  if h : i < j then v ⟨(i, j), h⟩ else if h : j < i then -v ⟨(j, i), h⟩ else 0

/-- `Tr λ†λ`. -/
def Ten.trTwo (v : Ten) : ℝ := (v.toMatrixᴴ * v.toMatrix).trace.re

/-- `Tr (λ†λ)²`. -/
def Ten.trFour (v : Ten) : ℝ := ((v.toMatrixᴴ * v.toMatrix) ^ 2).trace.re

/-- `λᵀ = -λ`. -/
theorem Ten.toMatrix_transpose (v : Ten) : v.toMatrixᵀ = -v.toMatrix := by
  ext i j
  rw [transpose_apply, Matrix.neg_apply, toMatrix, toMatrix]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

/-- The matrix is linear in the field. -/
theorem Ten.toMatrix_smul (c : ℂ) (v : Ten) : (c • v).toMatrix = c • v.toMatrix := by
  ext i j
  rw [Matrix.smul_apply, toMatrix, toMatrix]
  split_ifs <;> simp

/-- `½ Tr λ†λ = |λ|²`. -/
theorem Ten.trTwo_eq (v : Ten) : v.trTwo = 2 * ‖v‖ ^ 2 := by
  let f : Fin 5 × Fin 5 → ℝ := fun p => if h : p.1 < p.2 then ‖v ⟨p, h⟩‖ ^ 2 else 0
  have h1 : ‖v‖ ^ 2 = ∑ i, ∑ j, f (i, j) := by
    rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_prod_type,
      ← Finset.sum_filter_add_sum_filter_not _ (fun p : Fin 5 × Fin 5 => p.1 < p.2) f,
      Finset.sum_eq_zero (s := Finset.univ.filter fun p : Fin 5 × Fin 5 => ¬p.1 < p.2), add_zero,
      Finset.sum_subtype (p := fun p : Fin 5 × Fin 5 => p.1 < p.2) _ (by simp)]
    · exact Finset.sum_congr rfl fun p _ => by simp [f, p.2]
    · intro p hp
      simp only [f, dite_eq_right (Finset.mem_filter.1 hp).2]
  have h2 : ∀ i j, ‖v.toMatrix i j‖ ^ 2 = f (i, j) + f (j, i) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [toMatrix, f, h, h.not_gt]
    · simp [toMatrix, f, h]
    · simp [toMatrix, f, h, h.not_gt]
  rw [trTwo, trace_conjTranspose_mul_self_re]
  simp only [h2, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f (j, i)), ← h1]
  ring

/-- `Tr (λ†λ)²` as the trace of a product. -/
theorem Ten.trFour_eq (v : Ten) :
    v.trFour = ((v.toMatrixᴴ * v.toMatrix) * (v.toMatrixᴴ * v.toMatrix)).trace.re := by
  rw [trFour, pow_two]

/-- `Tr (λ†λ)² ≥ 0`. -/
theorem Ten.trFour_nonneg (v : Ten) : 0 ≤ v.trFour := by
  have h := trace_conjTranspose_mul_self_re_nonneg (v.toMatrixᴴ * v.toMatrix)
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, ← trFour_eq] at h

/-- `2 Tr (λ†λ)² ≤ (Tr λ†λ)²`: the singular values of `λ` come in pairs. -/
theorem Ten.two_mul_trFour_le (v : Ten) : 2 * v.trFour ≤ v.trTwo ^ 2 := by
  rw [trFour_eq]
  exact two_mul_trace_sq_le_of_transpose_eq_neg v.toMatrix_transpose

/-- `Tr (λ†λ)²` has degree four. -/
theorem Ten.trFour_smul (r : ℝ) (v : Ten) : ((r : ℂ) • v).trFour = r ^ 4 * v.trFour := by
  rw [trFour, trFour, toMatrix_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_pow, trace_smul]
  have h : (star (r : ℂ) * r) ^ 2 = ((r ^ 4 : ℝ) : ℂ) := by
    rw [Complex.star_def, conj_ofReal]
    push_cast
    ring
  rw [h, smul_eq_mul, re_ofReal_mul]

/-- `K` is invariant under `λ ↦ U λ Uᵀ`, `U ∈ U(5)`. -/
def IsUnitaryInvariant (K : Ten → ℝ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (Fin 5) ℂ, ∀ v w : Ten, w.toMatrix = U * v.toMatrix * Uᵀ → K w = K v

private theorem conjTranspose_mul_eq {U : Matrix (Fin 5) (Fin 5) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 5) ℂ) (A : Matrix (Fin 5) (Fin 5) ℂ) :
    (U * A * Uᵀ)ᴴ * (U * A * Uᵀ) = Uᵀᴴ * (Aᴴ * A) * Uᵀ := by
  have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  rw [conjTranspose_mul, conjTranspose_mul]
  calc Uᵀᴴ * (Aᴴ * Uᴴ) * (U * A * Uᵀ) = Uᵀᴴ * (Aᴴ * (Uᴴ * U) * A) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.mul_one]

private theorem transpose_mul_conj {U : Matrix (Fin 5) (Fin 5) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 5) ℂ) : Uᵀ * Uᵀᴴ = 1 := by
  have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have h2 : Uᵀᴴ = Uᴴᵀ := rfl
  rw [h2, ← transpose_mul, h1, transpose_one]

/-- `Tr λ†λ` is invariant. -/
theorem isUnitaryInvariant_trTwo : IsUnitaryInvariant Ten.trTwo := by
  intro U hU v w h
  rw [Ten.trTwo, Ten.trTwo, h, conjTranspose_mul_eq hU, trace_mul_comm, ← Matrix.mul_assoc,
    transpose_mul_conj hU, Matrix.one_mul]

/-- `Tr (λ†λ)²` is invariant. -/
theorem isUnitaryInvariant_trFour : IsUnitaryInvariant Ten.trFour := by
  intro U hU v w h
  rw [Ten.trFour_eq, Ten.trFour_eq, h, conjTranspose_mul_eq hU]
  have h1 : ∀ B : Matrix (Fin 5) (Fin 5) ℂ, (Uᵀᴴ * B * Uᵀ) * (Uᵀᴴ * B * Uᵀ) =
      Uᵀᴴ * (B * B) * Uᵀ := fun B => by
    calc (Uᵀᴴ * B * Uᵀ) * (Uᵀᴴ * B * Uᵀ) = Uᵀᴴ * (B * (Uᵀ * Uᵀᴴ) * B) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [transpose_mul_conj hU, Matrix.mul_one]
  rw [h1, trace_mul_comm, ← Matrix.mul_assoc, transpose_mul_conj hU, Matrix.one_mul]

private theorem contDiff_toMatrix_apply {n : WithTop ℕ∞} (i j : Fin 5) :
    ContDiff ℝ n fun v : Ten => v.toMatrix i j := by
  have h : ∀ p, ContDiff ℝ n fun v : Ten => v p := fun p =>
    ((EuclideanSpace.proj p : Ten →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  unfold Ten.toMatrix
  split_ifs
  · exact h _
  · exact (h _).neg
  · exact contDiff_const

/-- `Tr (λ†λ)²` is a polynomial in the real coordinates, so it is smooth. -/
theorem contDiff_trFour {n : WithTop ℕ∞} : ContDiff ℝ n Ten.trFour := by
  have h := fun i j => contDiff_toMatrix_apply (n := n) i j
  have h' : ∀ i j, ContDiff ℝ n fun v : Ten => star (v.toMatrix i j) := fun i j =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (h i j)
  have e : Ten.trFour = fun v : Ten => (∑ i, ∑ j, (∑ k, star (v.toMatrix k i) * v.toMatrix k j) *
      ∑ k, star (v.toMatrix k j) * v.toMatrix k i).re := by
    funext v
    rw [Ten.trFour_eq]
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [e]
  have h2 : ∀ i j, ContDiff ℝ n fun v : Ten =>
      ∑ k, star (v.toMatrix k i) * v.toMatrix k j := fun i j =>
    ContDiff.sum fun k _ => (h' k i).mul (h k j)
  have h3 : ContDiff ℝ n fun v : Ten => ∑ i, ∑ j, (∑ k, star (v.toMatrix k i) * v.toMatrix k j) *
      ∑ k, star (v.toMatrix k j) * v.toMatrix k i :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => (h2 i j).mul (h2 j i)
  exact Complex.reCLM.contDiff.comp h3

/-! ### The profile -/

/-- The profile `ψ(t) = (1 - 22 t + 66 t²)(1 - t)⁸`. -/
def profilePsi (t : ℝ) : ℝ := (1 - 22 * t + 66 * t ^ 2) * (1 - t) ^ 8

private theorem hasDerivAt_one_sub_pow (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (1 - s) ^ (n + 1)) (-((n + 1) * (1 - t) ^ n)) t :=
  (((hasDerivAt_id t).const_sub 1).fun_pow (n + 1)).congr_deriv (by push_cast; simp)

private theorem hasDerivAt_cubic (a b c d t : ℝ) :
    HasDerivAt (fun s : ℝ => a * s + b * s ^ 2 + c * s ^ 3 + d * s ^ 4)
      (a + 2 * b * t + 3 * c * t ^ 2 + 4 * d * t ^ 3) t := by
  have h := ((((hasDerivAt_id t).const_mul a).add ((hasDerivAt_pow 2 t).const_mul b)).add
    ((hasDerivAt_pow 3 t).const_mul c)).add ((hasDerivAt_pow 4 t).const_mul d)
  exact h.congr_deriv (by push_cast; ring)

/-- `∫₀¹ ψ = ∫₀¹ t ψ = 0`. -/
theorem integral_profilePsi :
    ∫ t in (0 : ℝ)..1, profilePsi t = 0 ∧ ∫ t in (0 : ℝ)..1, t * profilePsi t = 0 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (1 * t + -6 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4) *
      (1 - t) ^ 9) (profilePsi t) t := fun t =>
    ((hasDerivAt_cubic 1 (-6) 0 0 t).fun_mul (hasDerivAt_one_sub_pow 8 t)).congr_deriv (by
      rw [profilePsi]
      push_cast
      ring)
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (0 * t + 1 / 2 * t ^ 2 + -11 / 2 * t ^ 3 +
      0 * t ^ 4) * (1 - t) ^ 9) (t * profilePsi t) t := fun t =>
    ((hasDerivAt_cubic 0 (1 / 2) (-11 / 2) 0 t).fun_mul
      (hasDerivAt_one_sub_pow 8 t)).congr_deriv (by
        rw [profilePsi]
        push_cast
        ring)
  have hc : Continuous profilePsi := by
    unfold profilePsi
    fun_prop
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
      (hc.intervalIntegrable 0 1)]
    norm_num
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h2 t)
      ((continuous_id.mul hc).intervalIntegrable 0 1)]
    norm_num

/-- The second derivative of `t² ψ(t)`. -/
private def marginPoly (t : ℝ) : ℝ :=
  (2 - 132 * t + 792 * t ^ 2) * (1 - t) ^ 8 -
    16 * (2 * t - 66 * t ^ 2 + 264 * t ^ 3) * (1 - t) ^ 7 +
    56 * (t ^ 2 - 22 * t ^ 3 + 66 * t ^ 4) * (1 - t) ^ 6

private theorem deriv_deriv_sq_mul_profilePsi (t : ℝ) :
    deriv (deriv fun s => s ^ 2 * profilePsi s) t = marginPoly t := by
  have h1 : deriv (fun s => s ^ 2 * profilePsi s) =
      fun s => (2 * s + -66 * s ^ 2 + 264 * s ^ 3 + 0 * s ^ 4) * (1 - s) ^ 8 +
        (0 * s + 1 * s ^ 2 + -22 * s ^ 3 + 66 * s ^ 4) * (-8 * (1 - s) ^ 7) := by
    funext s
    have e : (fun s => s ^ 2 * profilePsi s) =
        fun s : ℝ => (0 * s + 1 * s ^ 2 + -22 * s ^ 3 + 66 * s ^ 4) * (1 - s) ^ 8 := by
      funext s
      rw [profilePsi]
      ring
    rw [e, ((hasDerivAt_cubic 0 1 (-22) 66 s).fun_mul (hasDerivAt_one_sub_pow 7 s)).deriv]
    push_cast
    ring
  rw [h1, (((hasDerivAt_cubic 2 (-66) 264 0 t).fun_mul (hasDerivAt_one_sub_pow 7 t)).fun_add
    ((hasDerivAt_cubic 0 1 (-22) 66 t).fun_mul
      ((hasDerivAt_one_sub_pow 6 t).const_mul (-8)))).deriv, marginPoly]
  push_cast
  ring

private theorem le_two_sub_marginPoly {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ≤ 2 - marginPoly t := by
  rcases ht.1.eq_or_lt with rfl | h0
  · norm_num [marginPoly]
  have h1 : 0 < PolyPos.ev [1, 11, 54, 156, 294, 378, -2184, 4524, -1629, 179] (1 / t - 1) :=
    PolyPos.ev_pos_of_test (n := 10) (by decide +kernel)
      (sub_nonneg.2 ((one_le_div h0).2 ht.2))
  have h2 : 2 - marginPoly t - t =
      t ^ 10 * PolyPos.ev [1, 11, 54, 156, 294, 378, -2184, 4524, -1629, 179] (1 / t - 1) := by
    simp only [PolyPos.ev_cons, PolyPos.ev_nil, marginPoly]
    push_cast
    field_simp
    ring
  have h3 := mul_pos (pow_pos h0 10) h1
  linarith

/-- The margin: `2 - (t²ψ)'' ≥ t` on `[0, 1]`. -/
theorem margin_profilePsi {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ≤ 2 - deriv (deriv fun s => s ^ 2 * profilePsi s) t := by
  rw [deriv_deriv_sq_mul_profilePsi]
  exact le_two_sub_marginPoly ht

/-! ### The change of the potential along a ray

`g(t) = -t² (1 - t)₊¹⁰` satisfies `g'' = -2ψ` on `[0, 1]`. -/

/-- The derivatives of `g(t) = -t² (1 - t)₊¹⁰`, `y = (1 - t)₊`. -/
private def bump (k : ℕ) (t : ℝ) : ℝ :=
  let y := max (1 - t) 0
  match k with
  | 0 => -t ^ 2 * y ^ 10
  | 1 => -2 * t * y ^ 10 + 10 * t ^ 2 * y ^ 9
  | 2 => -2 * y ^ 10 + 40 * t * y ^ 9 - 90 * t ^ 2 * y ^ 8
  | 3 => 60 * y ^ 9 - 540 * t * y ^ 8 + 720 * t ^ 2 * y ^ 7
  | _ => -1080 * y ^ 8 + 5760 * t * y ^ 7 - 5040 * t ^ 2 * y ^ 6

private theorem hasDerivAt_max_one_sub_pow (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => max (1 - s) 0 ^ (n + 2)) (-((n + 2) * max (1 - t) 0 ^ (n + 1))) t :=
  ((hasDerivAt_max_zero_pow n (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)).congr_deriv
    (by simp)

private theorem hasDerivAt_bump (k : ℕ) (hk : k < 4) (t : ℝ) :
    HasDerivAt (bump k) (bump (k + 1) t) t := by
  have a := hasDerivAt_max_one_sub_pow
  have q := fun a b c : ℝ => ((hasDerivAt_const t a).fun_add
    ((hasDerivAt_id' t).const_mul b)).fun_add ((hasDerivAt_pow 2 t).const_mul c)
  interval_cases k
  · refine (((q 0 0 (-1)).fun_mul (a 8 t)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    · simp only [bump]; push_cast; ring
    · simp only [bump]; ring
  · refine ((((q 0 (-2) 0).fun_mul (a 8 t)).fun_add
      ((q 0 0 10).fun_mul (a 7 t))).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    · simp only [bump]; push_cast; ring
    · simp only [bump]; ring
  · refine (((((q (-2) 0 0).fun_mul (a 8 t)).fun_add
      ((q 0 40 0).fun_mul (a 7 t))).fun_add
      ((q 0 0 (-90)).fun_mul (a 6 t))).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    · simp only [bump]; push_cast; ring
    · simp only [bump]; ring
  · refine (((((q 60 0 0).fun_mul (a 7 t)).fun_add
      ((q 0 (-540) 0).fun_mul (a 6 t))).fun_add
      ((q 0 0 720).fun_mul (a 5 t))).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    · simp only [bump]; push_cast; ring
    · simp only [bump]; ring

private theorem continuous_bump (k : ℕ) : Continuous (bump k) := by
  unfold bump
  split <;> fun_prop

/-- The leading term of the change of the coupling is `(t²ψ)''`. -/
private theorem bump_leading {t : ℝ} (ht : t ≤ 1) :
    2 * bump 2 t + 4 * t * bump 3 t + t ^ 2 * bump 4 t = -2 * marginPoly t := by
  simp only [bump, max_eq_left (sub_nonneg.2 ht), marginPoly]
  ring

private theorem abs_bump_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |bump 1 t + t * bump 2 t| ≤ 144 * t := by
  have h0 : ∀ n : ℕ, 0 ≤ (1 - t) ^ n ∧ (1 - t) ^ n ≤ 1 := fun n =>
    ⟨pow_nonneg (sub_nonneg.2 ht.2) n, pow_le_one₀ (sub_nonneg.2 ht.2) (by linarith [ht.1])⟩
  have e : bump 1 t + t * bump 2 t =
      t * (-4 * (1 - t) ^ 10 + 50 * (t * (1 - t) ^ 9) - 90 * (t ^ 2 * (1 - t) ^ 8)) := by
    simp only [bump, max_eq_left (sub_nonneg.2 ht.2)]
    ring
  have h1 : 0 ≤ t * (1 - t) ^ 9 ∧ t * (1 - t) ^ 9 ≤ 1 :=
    ⟨mul_nonneg ht.1 (h0 9).1, (mul_le_mul ht.2 (h0 9).2 (h0 9).1
      zero_le_one).trans_eq (one_mul 1)⟩
  have h2 : 0 ≤ t ^ 2 * (1 - t) ^ 8 ∧ t ^ 2 * (1 - t) ^ 8 ≤ 1 :=
    ⟨mul_nonneg (sq_nonneg t) (h0 8).1, (mul_le_mul (pow_le_one₀ ht.1 ht.2) (h0 8).2 (h0 8).1
      zero_le_one).trans_eq (one_mul 1)⟩
  rw [e, abs_mul, abs_of_nonneg ht.1, mul_comm]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) ht.1 <;>
  linarith [(h0 10).1, (h0 10).2, h1.1, h1.2, h2.1, h2.2]

/-! ### The coupling for two potentials -/

/-- The coupling in terms of the derivatives `K₁, …, K₄` of the potential with respect to `X`. -/
theorem coupling_eq_of_hasDerivAt {K K₁ K₂ K₃ K₄ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (h₁ : ∀ Y ∈ U, HasDerivAt K (K₁ Y) Y) (h₂ : ∀ Y ∈ U, HasDerivAt K₁ (K₂ Y) Y)
    (h₃ : ∀ Y ∈ U, HasDerivAt K₂ (K₃ Y) Y) (h₄ : ∀ Y ∈ U, HasDerivAt K₃ (K₄ Y) Y)
    {X : ℝ} (hX : X ∈ U) (hm : K₁ X + X * K₂ X ≠ 0) :
    coupling K X = -((2 * K₂ X + 4 * X * K₃ X + X ^ 2 * K₄ X) / (K₁ X + X * K₂ X) ^ 2 -
      X * (2 * K₂ X + X * K₃ X) ^ 2 / (K₁ X + X * K₂ X) ^ 3) / 2 := by
  have e : ∀ {F G : ℝ → ℝ}, EqOn F G U → ∀ Y ∈ U, deriv F Y = deriv G Y := fun h Y hY =>
    EventuallyEq.deriv_eq (eventually_of_mem (hU.mem_nhds hY) h)
  have m0 : EqOn (moment K) (fun Y => Y * K₁ Y) U := fun Y hY => by
    simp only [moment, (h₁ Y hY).deriv]
  have m1 : EqOn (deriv (moment K)) (fun Y => K₁ Y + Y * K₂ Y) U := fun Y hY => by
    rw [e m0 Y hY]
    exact (((hasDerivAt_id' Y).fun_mul (h₂ Y hY)).congr_deriv (by ring)).deriv
  have p0 : EqOn (metricPhi K) (fun Y => Y * (K₁ Y + Y * K₂ Y)) U := fun Y hY => by
    simp only [metricPhi, m1 hY]
  have d1 : ∀ Y ∈ U, HasDerivAt (fun Y => K₁ Y + Y * K₂ Y) (2 * K₂ Y + Y * K₃ Y) Y :=
    fun Y hY => ((h₂ Y hY).fun_add ((hasDerivAt_id' Y).fun_mul (h₃ Y hY))).congr_deriv (by ring)
  have d2 : ∀ Y ∈ U, HasDerivAt (fun Y => 2 * K₂ Y + Y * K₃ Y) (3 * K₃ Y + Y * K₄ Y) Y :=
    fun Y hY => (((h₃ Y hY).const_mul 2).fun_add
      ((hasDerivAt_id' Y).fun_mul (h₄ Y hY))).congr_deriv (by ring)
  have p1 : EqOn (deriv (metricPhi K))
      (fun Y => (K₁ Y + Y * K₂ Y) + Y * (2 * K₂ Y + Y * K₃ Y)) U := fun Y hY => by
    rw [e p0 Y hY]
    exact (((hasDerivAt_id' Y).fun_mul (d1 Y hY)).congr_deriv (by ring)).deriv
  have q0 : EqOn (fun Y => deriv (metricPhi K) Y / deriv (moment K) Y)
      (fun Y => ((K₁ Y + Y * K₂ Y) + Y * (2 * K₂ Y + Y * K₃ Y)) / (K₁ Y + Y * K₂ Y)) U :=
    fun Y hY => by simp only [p1 hY, m1 hY]
  have q1 := ((d1 X hX).fun_add ((hasDerivAt_id' X).fun_mul (d2 X hX))).fun_div (d1 X hX) hm
  rw [coupling, e q0 X hX, q1.deriv, m1 hX]
  field_simp
  ring

/-- The change of `P u² - x B² u³` under `P ↦ P + τ γ`, `B ↦ B + τ β`, `u ↦ v`, up to terms
with the factor `τ x`. -/
private theorem le_change {M D c x τ u v B P β γ : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hτ0 : 0 ≤ τ) (hτ : τ * c ≤ D) (hu0 : 0 < u) (hv0 : 0 < v)
    (hu2 : u ≤ 2) (hv2 : v ≤ 2) (huv : |v - u| ≤ 4 * (τ * c * x))
    (hv1 : |v - 1| ≤ 2 * ((M + D) * x)) (hB : |B| ≤ M) (hP : |P| ≤ M) (hβ : |β| ≤ c)
    (hγ : |γ| ≤ c) :
    τ * γ - (16 * M * c + 6 * c * (M + D) + 8 * c * (2 * M + D) + 48 * M ^ 2 * c) * (τ * x) ≤
      (P + τ * γ) * v ^ 2 - x * (B + τ * β) ^ 2 * v ^ 3 - (P * u ^ 2 - x * B ^ 2 * u ^ 3) := by
  have t1 : |P * (v ^ 2 - u ^ 2)| ≤ 16 * M * c * (τ * x) := by
    have e : P * (v ^ 2 - u ^ 2) = P * ((v - u) * (v + u)) := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos (add_pos hv0 hu0)]
    calc |P| * (|v - u| * (v + u)) ≤ M * (4 * (τ * c * x) * 4) := by gcongr; linarith
      _ = _ := by ring
  have t2 : |τ * γ * (v ^ 2 - 1)| ≤ 6 * c * (M + D) * (τ * x) := by
    have e : τ * γ * (v ^ 2 - 1) = τ * (γ * ((v - 1) * (v + 1))) := by ring
    rw [e, abs_mul, abs_mul, abs_mul, abs_of_nonneg hτ0, abs_of_pos (add_pos hv0 one_pos)]
    calc τ * (|γ| * (|v - 1| * (v + 1))) ≤ τ * (c * (2 * ((M + D) * x) * 3)) := by
          gcongr
          linarith
      _ = _ := by ring
  have hv3 : v ^ 3 ≤ 8 := (pow_le_pow_left₀ hv0.le hv2 3).trans_eq (by norm_num)
  have t3 : |x * ((B + τ * β) ^ 2 - B ^ 2) * v ^ 3| ≤ 8 * c * (2 * M + D) * (τ * x) := by
    have e : x * ((B + τ * β) ^ 2 - B ^ 2) * v ^ 3 = x * (τ * (β * ((2 * B + τ * β) * v ^ 3))) := by
      ring
    have h1 : |2 * B + τ * β| ≤ 2 * M + D := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hτ0, abs_two]
      have : τ * |β| ≤ τ * c := by gcongr
      linarith
    rw [e, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hτ0, abs_of_nonneg hx0,
      abs_of_pos (pow_pos hv0 3)]
    calc x * (τ * (|β| * (|2 * B + τ * β| * v ^ 3))) ≤ x * (τ * (c * ((2 * M + D) * 8))) := by
          gcongr
      _ = _ := by ring
  have t4 : |x * B ^ 2 * (v ^ 3 - u ^ 3)| ≤ 48 * M ^ 2 * c * (τ * x) := by
    have e : x * B ^ 2 * (v ^ 3 - u ^ 3) = x * (B ^ 2 * ((v - u) * (v ^ 2 + v * u + u ^ 2))) := by
      ring
    have h1 : v ^ 2 + v * u + u ^ 2 ≤ 12 := by nlinarith
    have h2 : B ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 hB).1 (abs_le.1 hB).2
    rw [e, abs_mul, abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg (sq_nonneg B),
      abs_of_pos (by positivity : 0 < v ^ 2 + v * u + u ^ 2)]
    calc x * (B ^ 2 * (|v - u| * (v ^ 2 + v * u + u ^ 2))) ≤
          1 * (M ^ 2 * (4 * (τ * c * x) * 12)) := by gcongr
      _ = _ := by ring
  have e3 : (P + τ * γ) * v ^ 2 - x * (B + τ * β) ^ 2 * v ^ 3 -
      (P * u ^ 2 - x * B ^ 2 * u ^ 3) = τ * γ + P * (v ^ 2 - u ^ 2) + τ * γ * (v ^ 2 - 1) -
        x * ((B + τ * β) ^ 2 - B ^ 2) * v ^ 3 - x * B ^ 2 * (v ^ 3 - u ^ 3) := by ring
  rw [e3]
  linarith [(abs_le.1 t1).1, (abs_le.1 t2).1, (abs_le.1 t3).2, (abs_le.1 t4).2]

private theorem inv_mem {A : ℝ} (hA : 1 / 2 ≤ A) : 0 < A⁻¹ ∧ A⁻¹ ≤ 2 :=
  ⟨inv_pos.2 (by linarith), (inv_anti₀ (by norm_num) hA).trans_eq (by norm_num)⟩

private theorem abs_inv_sub_inv_le {A A' : ℝ} (hA : 1 / 2 ≤ A) (hA' : 1 / 2 ≤ A') :
    |A'⁻¹ - A⁻¹| ≤ 4 * |A' - A| := by
  have h1 := inv_mem hA
  have h2 := inv_mem hA'
  have h3 : A ≠ 0 := by positivity
  have h4 : A' ≠ 0 := by positivity
  rw [inv_sub_inv h4 h3, abs_div, abs_sub_comm A A', div_eq_mul_inv, mul_comm,
    abs_of_pos (by positivity), mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  nlinarith

/-- **The estimate for the coupling.** `A, B, P` belong to the first potential, `α, β, γ` to the
change, `τ` is the size of the change and `L` the square of the radius of the ball. -/
private theorem exists_kappa_le {M c b : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    ∃ L₀ > 0, ∀ L ∈ Ioc 0 L₀, ∀ t ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc 0 b, ∀ A B P α β γ : ℝ,
      |A - 1| ≤ M * (L * t) → |B| ≤ M → |P| ≤ M → |α| ≤ c * t → |β| ≤ c → |γ| ≤ c →
      -γ / 2 ≤ 2 - t → 0 < A ∧ 0 < A + τ * (L * α) ∧
      -((P + τ * γ) / (A + τ * (L * α)) ^ 2 -
          L * t * (B + τ * β) ^ 2 / (A + τ * (L * α)) ^ 3) / 2 ≤
        -(P / A ^ 2 - L * t * B ^ 2 / A ^ 3) / 2 + 2 * τ := by
  obtain ⟨D, hD⟩ : ∃ D, D = b * c := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ mul_nonneg hb hc
  obtain ⟨C, hC⟩ : ∃ C, C = 16 * (2 * M) * c + 6 * c * (2 * M + 2 * D) +
    8 * c * (2 * (2 * M) + 2 * D) + 48 * (2 * M) ^ 2 * c := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨1 / (1 + 4 * M + 4 * D + C), by positivity, ?_⟩
  rintro L ⟨hL0, hL⟩ t ⟨ht0, ht1⟩ τ ⟨hτ0, hτb⟩ A B P α β γ hA hB hP hα hβ hγ hm
  rw [le_div_iff₀ (by positivity)] at hL
  have i1 := mul_nonneg hL0.le hM
  have i2 := mul_nonneg hL0.le hD0
  have i3 := mul_nonneg hL0.le hC0
  have hL1 : L ≤ 1 := by linarith
  have hLM : L * M ≤ 1 / 4 := by linarith
  have hLD : L * D ≤ 1 / 4 := by linarith
  have hLC : L * C ≤ 1 := by linarith
  have hτc : τ * c ≤ D := hD ▸ mul_le_mul_of_nonneg_right hτb hc
  have hx0 : 0 ≤ L * t := mul_nonneg hL0.le ht0
  have hxL : L * t ≤ L := mul_le_of_le_one_right hL0.le ht1
  have hd : |τ * (L * α)| ≤ τ * c * (L * t) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hτ0, abs_of_pos hL0]
    calc τ * (L * |α|) ≤ τ * (L * (c * t)) := by gcongr
      _ = τ * c * (L * t) := by ring
  have hMx : M * (L * t) ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hxL hM).trans (by linarith)
  have hDx : τ * c * (L * t) ≤ D * (L * t) := mul_le_mul_of_nonneg_right hτc hx0
  have hDx' : D * (L * t) ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hxL hD0).trans (by linarith)
  have hA1 := abs_le.1 hA
  have hd1 := abs_le.1 hd
  have hAp : 1 / 2 ≤ A := by linarith
  have hAp' : 1 / 2 ≤ A + τ * (L * α) := by linarith
  refine ⟨by linarith, by linarith, ?_⟩
  have hu := inv_mem hAp
  have hv := inv_mem hAp'
  have huv := abs_inv_sub_inv_le hAp hAp'
  have hv1 := abs_inv_sub_inv_le (A := 1) (by norm_num) hAp'
  rw [add_sub_cancel_left] at huv
  rw [inv_one] at hv1
  have hv2 : |(A + τ * (L * α))⁻¹ - 1| ≤ 2 * ((2 * M + 2 * D) * (L * t)) := by
    have h1 : |A + τ * (L * α) - 1| ≤ M * (L * t) + D * (L * t) := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  have key := le_change (M := 2 * M) (D := 2 * D) (c := c) (by positivity) (by positivity) hc hx0
    (hxL.trans hL1) hτ0 (by linarith) hu.1 hv.1 hu.2 hv.2
    (huv.trans (mul_le_mul_of_nonneg_left hd (by norm_num))) hv2 (by linarith : |B| ≤ 2 * M)
    (by linarith : |P| ≤ 2 * M) hβ hγ
  rw [← hC] at key
  have t5 : C * (τ * (L * t)) ≤ τ * t := by
    have h1 : C * (τ * (L * t)) = (L * C) * (τ * t) := by ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hLC (mul_nonneg hτ0 ht0)).trans_eq (one_mul _)
  have t6 : τ * (-γ / 2) ≤ τ * (2 - t) := mul_le_mul_of_nonneg_left hm hτ0
  have t7 := mul_nonneg hτ0 ht0
  simp only [div_eq_mul_inv _ ((_ : ℝ) ^ _), ← inv_pow]
  linarith

/-! ### Potentials for the `10` -/

/-- The Kähler metric of `K` at `v` in the direction `w`: `∂∂̄K(w, w̄)`. -/
def leviForm (K : Ten → ℝ) (v w : Ten) : ℝ :=
  (iteratedFDeriv ℝ 2 K v ![w, w] + iteratedFDeriv ℝ 2 K v ![I • w, I • w]) / 4

/-- `K = ½ Tr λ†λ - c₁ Tr (λ†λ)² - c₂ (Tr λ†λ)² + o(|λ|⁴)`. -/
def HasQuarticTerms (K : Ten → ℝ) (c₁ c₂ : ℝ) : Prop :=
  (fun v : Ten => K v - (v.trTwo / 2 - c₁ * v.trFour - c₂ * v.trTwo ^ 2)) =o[𝓝 0] fun v => ‖v‖ ^ 4

/-- The Kähler potential along the ray through `e`, as a function of `X = |Φ|²`. -/
def rayPotential (K : Ten → ℝ) (e : Ten) (X : ℝ) : ℝ := K ((√X : ℂ) • e)

/-- Assumption (i) along every ray: the coupling is largest at zero field, where it is
`2G = 2 (c₁ Tr (e†e)² + c₂ (Tr e†e)²)`, `|e| = 1`. -/
def AssumptionOneRays (K : Ten → ℝ) (c₁ c₂ : ℝ) : Prop :=
  ∀ e : Ten, ‖e‖ = 1 → ∀ X > 0,
    coupling (rayPotential K e) X ≤ 2 * (c₁ * e.trFour + c₂ * e.trTwo ^ 2)

/-- A `U(5)`-invariant Kähler potential of class `C^n` on the space of the 10, with (i). -/
structure IsTenPotential (n : ℕ∞) (K : Ten → ℝ) (c₁ c₂ : ℝ) : Prop where
  smooth : ContDiff ℝ n K
  invariant : IsUnitaryInvariant K
  metric_pos : ∀ v w : Ten, w ≠ 0 → 0 < leviForm K v w
  quartic : HasQuarticTerms K c₁ c₂
  assumptionOne : AssumptionOneRays K c₁ c₂

/-! ### The Kähler metric -/

private theorem leviForm_congr {K K' : Ten → ℝ} {v : Ten} (h : K =ᶠ[𝓝 v] K') (w : Ten) :
    leviForm K v w = leviForm K' v w := by
  rw [leviForm, leviForm, (Filter.EventuallyEq.iteratedFDeriv ℝ h 2).self_of_nhds]

private theorem leviForm_smul (K : Ten → ℝ) (v w : Ten) (c : ℝ) :
    leviForm K v (c • w) = c ^ 2 * leviForm K v w := by
  have h : ∀ w : Ten, iteratedFDeriv ℝ 2 K v ![c • w, c • w] =
      c ^ 2 * iteratedFDeriv ℝ 2 K v ![w, w] := by
    intro w
    have h1 := (iteratedFDeriv ℝ 2 K v).map_smul_univ (fun _ => c) ![w, w]
    have h2 : (fun i : Fin 2 => c • (![w, w] : Fin 2 → Ten) i) = ![c • w, c • w] := by
      funext i
      fin_cases i <;> rfl
    rw [h2] at h1
    simpa [pow_two] using h1
  rw [leviForm, leviForm, smul_comm I c w, h, h]
  ring

private theorem continuous_leviForm {K : Ten → ℝ} (hK : ContDiff ℝ 2 K) :
    Continuous fun p : Ten × Ten => leviForm K p.1 p.2 := by
  have h1 : Continuous fun p : Ten × Ten => iteratedFDeriv ℝ 2 K p.1 :=
    (hK.continuous_iteratedFDeriv (m := 2) le_rfl).comp continuous_fst
  have h2 : ∀ g : Ten → Ten, Continuous g →
      Continuous fun p : Ten × Ten => iteratedFDeriv ℝ 2 K p.1 ![g p.2, g p.2] := by
    intro g hg
    refine h1.eval (continuous_pi fun i => ?_)
    fin_cases i <;> exact hg.comp continuous_snd
  exact ((h2 (fun w => w) continuous_id).add
    (h2 (fun w => I • w) (continuous_const_smul I))).div_const 4

/-- On the unit ball the Kähler metric is at least a positive multiple of the flat metric. -/
private theorem exists_leviForm_ge {K : Ten → ℝ} (hK : ContDiff ℝ 2 K)
    (hpos : ∀ v w : Ten, w ≠ 0 → 0 < leviForm K v w) :
    ∃ m > 0, ∀ v w : Ten, ‖v‖ ≤ 1 → m * ‖w‖ ^ 2 ≤ leviForm K v w := by
  have hc := (isCompact_closedBall (0 : Ten) 1).prod (isCompact_sphere (0 : Ten) 1)
  have hne : (Metric.closedBall (0 : Ten) 1 ×ˢ Metric.sphere (0 : Ten) 1).Nonempty := by
    refine ⟨(0, EuclideanSpace.single ⟨(0, 1), by decide⟩ 1), ?_, ?_⟩ <;> simp
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne (continuous_leviForm hK).continuousOn
  refine ⟨leviForm K p.1 p.2, hpos _ _ ?_, fun v w hv => ?_⟩
  · have h1 : ‖p.2‖ = 1 := by simpa using hp.2
    exact norm_ne_zero_iff.1 (h1 ▸ one_ne_zero)
  · rcases eq_or_ne w 0 with rfl | hw
    · have h0 : leviForm K v 0 = 0 := by
        have h1 := leviForm_smul K v 0 0
        rwa [smul_zero, zero_pow two_ne_zero, zero_mul] at h1
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]
    have h1 := norm_pos_iff.2 hw
    have h2 : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne']
    have h3 : leviForm K p.1 p.2 ≤ leviForm K v (‖w‖⁻¹ • w) :=
      isMinOn_iff.1 hmin (v, ‖w‖⁻¹ • w)
        ⟨mem_closedBall_zero_iff.2 hv, mem_sphere_zero_iff_norm.2 h2⟩
    rw [leviForm_smul] at h3
    calc leviForm K p.1 p.2 * ‖w‖ ^ 2 ≤ ‖w‖⁻¹ ^ 2 * leviForm K v w * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = leviForm K v w := by field_simp

private theorem abs_leviForm_le {K : Ten → ℝ} {v : Ten} {B : ℝ}
    (hB : ‖iteratedFDeriv ℝ 2 K v‖ ≤ B) (w : Ten) : |leviForm K v w| ≤ B * ‖w‖ ^ 2 := by
  have h : ∀ w' : Ten, ‖w'‖ = ‖w‖ → |iteratedFDeriv ℝ 2 K v ![w', w']| ≤ B * ‖w‖ ^ 2 := by
    intro w' hw
    refine ((iteratedFDeriv ℝ 2 K v).le_opNorm _).trans ?_
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw, ← pow_two]
    exact mul_le_mul_of_nonneg_right hB (sq_nonneg _)
  have h1 := h w rfl
  have h2 := h (I • w) (by rw [norm_smul, norm_I, one_mul])
  have h3 := (abs_nonneg _).trans h1
  rw [leviForm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num)]
  exact (abs_add_le _ _).trans (by linarith)

/-! ### The change of the potential -/

/-- The shape of the change: `(|λ|⁴ - ½ Tr (λ†λ)²) (1 - |λ|²)₊¹⁰`. -/
private def shape (v : Ten) : ℝ := (‖v‖ ^ 4 - v.trFour / 2) * max (1 - ‖v‖ ^ 2) 0 ^ 10

private theorem contDiff_shape : ContDiff ℝ 9 shape := by
  have h1 : ContDiff ℝ 9 fun v : Ten => ‖v‖ ^ 2 := contDiff_norm_sq ℝ
  have h2 : ContDiff ℝ 9 fun v : Ten => ‖v‖ ^ 4 := by
    have : (fun v : Ten => ‖v‖ ^ 4) = fun v => (‖v‖ ^ 2) ^ 2 := by
      funext v
      ring
    rw [this]
    exact h1.pow 2
  exact (h2.sub (contDiff_trFour.div_const 2)).mul
    ((contDiff_max_zero_pow 9).comp (contDiff_const.sub h1))

/-- The new potential `K₀ - 2a (|λ|⁴ - ½ Tr (λ†λ)²) (1 - |λ|²/ε²)₊¹⁰`. -/
private def newPotential (K₀ : Ten → ℝ) (a ε : ℝ) (v : Ten) : ℝ :=
  K₀ v - 2 * a * ε ^ 4 * shape (ε⁻¹ • v)

private theorem newPotential_eq {K₀ : Ten → ℝ} {a ε : ℝ} (hε : 0 < ε) (v : Ten) :
    newPotential K₀ a ε v =
      K₀ v - 2 * a * ((‖v‖ ^ 4 - v.trFour / 2) * max (1 - ‖v‖ ^ 2 / ε ^ 2) 0 ^ 10) := by
  have h1 : (ε⁻¹ • v).trFour = ε⁻¹ ^ 4 * v.trFour := by
    rw [← Ten.trFour_smul, Complex.coe_smul]
  have h2 : ‖ε⁻¹ • v‖ = ε⁻¹ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
  rw [newPotential, shape, h1, h2]
  have h3 : (ε⁻¹ * ‖v‖) ^ 2 = ‖v‖ ^ 2 / ε ^ 2 := by
    field_simp
  rw [h3]
  field_simp

private theorem newPotential_eq_of_le {K₀ : Ten → ℝ} {a ε : ℝ} (hε : 0 < ε) {v : Ten}
    (hv : ε ≤ ‖v‖) : newPotential K₀ a ε v = K₀ v := by
  have h1 : 1 - ‖v‖ ^ 2 / ε ^ 2 ≤ 0 := by
    rw [sub_nonpos, one_le_div (by positivity)]
    exact pow_le_pow_left₀ hε.le hv 2
  rw [newPotential_eq hε, max_eq_right h1]
  simp

private theorem contDiff_newPotential {K₀ : Ten → ℝ} {a ε : ℝ} (hK : ContDiff ℝ 9 K₀) :
    ContDiff ℝ 9 (newPotential K₀ a ε) :=
  hK.sub (contDiff_const.mul (contDiff_shape.comp (contDiff_const_smul ε⁻¹)))

private theorem isUnitaryInvariant_newPotential {K₀ : Ten → ℝ} {a ε : ℝ}
    (hK : IsUnitaryInvariant K₀) (hε : 0 < ε) : IsUnitaryInvariant (newPotential K₀ a ε) := by
  intro U hU v w h
  have h2 : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    have := isUnitaryInvariant_trTwo U hU v w h
    rw [Ten.trTwo_eq, Ten.trTwo_eq] at this
    linarith
  have h4 : ‖w‖ ^ 4 = ‖v‖ ^ 4 := by
    calc ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 := by ring
      _ = ‖v‖ ^ 4 := by rw [h2]; ring
  rw [newPotential_eq hε, newPotential_eq hε, hK U hU v w h, isUnitaryInvariant_trFour U hU v w h,
    h2, h4]

/-- The metric stays positive if the ball is small. -/
private theorem exists_leviForm_newPotential_pos {K₀ : Ten → ℝ} (hK : ContDiff ℝ 9 K₀)
    (hpos : ∀ v w : Ten, w ≠ 0 → 0 < leviForm K₀ v w) {a : ℝ} (ha : 0 < a) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ v w : Ten, w ≠ 0 → 0 < leviForm (newPotential K₀ a ε) v w := by
  obtain ⟨m, hm, hKm⟩ := exists_leviForm_ge (hK.of_le (by norm_num)) hpos
  have hs : ContDiff ℝ 2 shape := contDiff_shape.of_le (by norm_num)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Ten) 1).exists_bound_of_continuousOn
    (hs.continuous_iteratedFDeriv (m := 2) le_rfl).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  refine ⟨min 1 (m / (2 * a * B + 1)), by positivity, fun ε hε v w hw => ?_⟩
  have hε0 := hε.1
  have hε1 : ε ≤ 1 := hε.2.trans (min_le_left _ _)
  have hεm : ε * (2 * a * B + 1) ≤ m :=
    (le_div_iff₀ (by positivity)).1 (hε.2.trans (min_le_right _ _))
  rcases le_or_gt ‖v‖ ε with hv | hv
  · have h1 : leviForm (newPotential K₀ a ε) v w =
        leviForm K₀ v w - 2 * a * ε ^ 2 * leviForm shape (ε⁻¹ • v) w := by
      have h2 : ContDiff ℝ 2 fun v : Ten => shape (ε⁻¹ • v) := hs.comp (contDiff_const_smul ε⁻¹)
      have h3 : ∀ z, iteratedFDeriv ℝ 2 (newPotential K₀ a ε) v z = iteratedFDeriv ℝ 2 K₀ v z -
          2 * a * ε ^ 2 * iteratedFDeriv ℝ 2 shape (ε⁻¹ • v) z := by
        intro z
        have e : newPotential K₀ a ε =
            fun v => K₀ v - (2 * a * ε ^ 4) • shape (ε⁻¹ • v) := rfl
        have h4 : ContDiff ℝ 2 fun v : Ten => (2 * a * ε ^ 4) • shape (ε⁻¹ • v) :=
          contDiff_const.mul h2
        rw [e, fun_iteratedFDeriv_sub_apply (hK.of_le (by norm_num)).contDiffAt h4.contDiffAt,
          iteratedFDeriv_const_smul_apply' h2.contDiffAt,
          iteratedFDeriv_comp_const_smul _ hs]
        simp only [_root_.sub_apply, _root_.smul_apply,
          smul_eq_mul]
        field_simp
      rw [leviForm, leviForm, leviForm, h3, h3]
      ring
    have h4 : ε⁻¹ • v ∈ Metric.closedBall (0 : Ten) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε0),
        inv_mul_le_iff₀ hε0, mul_one]
      exact hv
    have h5 := (abs_le.1 (abs_leviForm_le (hB _ h4) w)).2
    have h6 := hKm v w (hv.trans hε1)
    have h7 : 0 < ‖w‖ ^ 2 := by positivity
    have h8 : 2 * a * ε ^ 2 * B < m := by
      have h9 : ε ^ 2 ≤ ε := by nlinarith
      have h10 : 2 * a * ε ^ 2 * B ≤ 2 * a * ε * B := by gcongr
      linarith
    have h11 : 2 * a * ε ^ 2 * leviForm shape (ε⁻¹ • v) w ≤ 2 * a * ε ^ 2 * (B * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have h12 := mul_lt_mul_of_pos_right h8 h7
    rw [h1]
    linarith
  · have h1 : newPotential K₀ a ε =ᶠ[𝓝 v] K₀ := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hv)] with z hz
      exact newPotential_eq_of_le hε0 hz.le
    rw [leviForm_congr h1]
    exact hpos v w hw

private theorem hasQuarticTerms_newPotential {K₀ : Ten → ℝ} {c₁ c₂ a ε : ℝ} (hε : 0 < ε)
    (hK : HasQuarticTerms K₀ c₁ c₂) :
    HasQuarticTerms (newPotential K₀ a ε) (c₁ - a) (c₂ + a / 2) := by
  have h1 : (fun v : Ten => 2 * a * (1 - max (1 - ‖v‖ ^ 2 / ε ^ 2) 0 ^ 10) *
      (‖v‖ ^ 4 - v.trFour / 2)) =o[𝓝 0] fun v : Ten => ‖v‖ ^ 4 := by
    have h2 : (fun v : Ten => ‖v‖ ^ 4 - v.trFour / 2) =O[𝓝 0] fun v : Ten => ‖v‖ ^ 4 := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun v => ?_)
      have h3 := v.trFour_nonneg
      have h4 := v.two_mul_trFour_le
      rw [Ten.trTwo_eq] at h4
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ ^ 4),
        abs_of_nonneg (by nlinarith)]
      linarith
    have h5 : Tendsto (fun v : Ten => 2 * a * (1 - max (1 - ‖v‖ ^ 2 / ε ^ 2) 0 ^ 10)) (𝓝 0)
        (𝓝 0) := by
      have h6 : Continuous fun v : Ten => 2 * a * (1 - max (1 - ‖v‖ ^ 2 / ε ^ 2) 0 ^ 10) := by
        fun_prop
      simpa using h6.tendsto 0
    simpa using ((Asymptotics.isLittleO_one_iff ℝ).2 h5).mul_isBigO h2
  refine (Asymptotics.IsLittleO.add hK h1).congr_left fun v => ?_
  rw [newPotential_eq hε, Ten.trTwo_eq]
  ring

/-! ### The coupling along a ray -/

private theorem coupling_congr {K K' : ℝ → ℝ} {X : ℝ} (h : K =ᶠ[𝓝 X] K') :
    coupling K X = coupling K' X := by
  have h1 : moment K =ᶠ[𝓝 X] moment K' := (EventuallyEq.refl _ _).mul h.deriv
  have h2 : metricPhi K =ᶠ[𝓝 X] metricPhi K' := (EventuallyEq.refl _ _).mul h1.deriv
  have h3 : (fun Y => deriv (metricPhi K) Y / deriv (moment K) Y) =ᶠ[𝓝 X]
      fun Y => deriv (metricPhi K') Y / deriv (moment K') Y := h2.deriv.div h1.deriv
  rw [coupling, coupling, h3.deriv_eq, h1.deriv_eq]

private theorem rayPotential_eq (K : Ten → ℝ) (e : Ten) (X : ℝ) :
    rayPotential K e X = K (√X • e) := by
  rw [rayPotential, Complex.coe_smul]

/-- The remainder after the quadratic term of the potential is `o(|λ|³)`. -/
private theorem isLittleO_sub_norm_sq {K : Ten → ℝ} {c₁ c₂ : ℝ} (hK : HasQuarticTerms K c₁ c₂) :
    (fun v => K v - ‖v‖ ^ 2) =o[𝓝 0] fun v => ‖v‖ ^ 3 := by
  have h1 : (fun v : Ten => c₁ * v.trFour + c₂ * v.trTwo ^ 2) =O[𝓝 0] fun v : Ten => ‖v‖ ^ 4 := by
    refine Asymptotics.IsBigO.of_bound (2 * |c₁| + 4 * |c₂|) (Eventually.of_forall fun v => ?_)
    have h3 := v.trFour_nonneg
    have h4 := v.two_mul_trFour_le
    have h5 : v.trTwo ^ 2 = 4 * ‖v‖ ^ 4 := by
      rw [Ten.trTwo_eq]
      ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ ^ 4), h5]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h3, abs_of_nonneg (by positivity : 0 ≤ 4 * ‖v‖ ^ 4)]
    have h6 : |c₁| * v.trFour ≤ |c₁| * (2 * ‖v‖ ^ 4) := by
      gcongr
      linarith
    linarith
  have h2 : (fun v : Ten => ‖v‖ ^ 4) =o[𝓝 0] fun v : Ten => ‖v‖ ^ 3 :=
    (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 3) (n := 4) (by norm_num)).comp_tendsto
      tendsto_norm_zero
  refine ((Asymptotics.IsLittleO.trans hK h2).sub (h1.trans_isLittleO h2)).congr_left fun v => ?_
  rw [Ten.trTwo_eq]
  ring

private theorem hasDerivAt_comp_sqrt {F : ℝ → ℝ} {F' X : ℝ} (hX : 0 < X)
    (hF : HasDerivAt F (2 * √X * F') (√X)) : HasDerivAt (fun Y => F (√Y)) F' X := by
  have h := hF.comp X (Real.hasDerivAt_sqrt hX.ne')
  refine h.congr_deriv ?_
  have := (Real.sqrt_pos.2 hX).ne'
  field_simp

/-- The derivatives with respect to `X = |Φ|²` of the potential along the rays, and the bounds near
`X = 0`, the same for all rays. -/
private theorem exists_ray_derivatives {K : Ten → ℝ} {c₁ c₂ : ℝ} (hK : ContDiff ℝ 4 K)
    (hq : HasQuarticTerms K c₁ c₂) : ∃ M, 0 ≤ M ∧ ∀ e : Ten, ‖e‖ = 1 → ∃ k : ℕ → ℝ → ℝ,
      EqOn (rayPotential K e) (k 0) (Ioi 0) ∧
      (∀ i < 4, ∀ X ∈ Ioi (0 : ℝ), HasDerivAt (k i) (k (i + 1) X) X) ∧
      ∀ X ∈ Ioc (0 : ℝ) 1, |k 1 X + X * k 2 X - 1| ≤ M * X ∧ |2 * k 2 X + X * k 3 X| ≤ M ∧
        |2 * k 2 X + 4 * X * k 3 X + X ^ 2 * k 4 X| ≤ M := by
  have hu : ContDiff ℝ (3 + 1 : ℕ) fun v => K v - ‖v‖ ^ 2 := by
    exact_mod_cast hK.sub (contDiff_norm_sq ℝ)
  obtain ⟨M, hM, hb⟩ := exists_ray_bound_of_isLittleO hu (isLittleO_sub_norm_sq hq)
  refine ⟨M, hM, fun e he => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ → ℝ,
      w = fun i => iteratedDeriv i fun s : ℝ => K (s • e) - ‖s • e‖ ^ 2 := ⟨_, rfl⟩
  have hw0 : ∀ r, w 0 r = K (r • e) - r ^ 2 := fun r => by
    rw [hw]
    simp [norm_smul, he]
  have hwd : ∀ i < 4, ∀ r, HasDerivAt (w i) (w (i + 1) r) r := by
    intro i hi r
    have h1 : ContDiff ℝ 4 fun s : ℝ => K (s • e) - ‖s • e‖ ^ 2 := by
      have h2 : ContDiff ℝ 4 fun s : ℝ => s • e := contDiff_id.smul contDiff_const
      exact (hK.comp h2).sub (h2.norm_sq ℝ)
    rw [hw]
    simp only [iteratedDeriv_succ]
    exact (h1.differentiable_iteratedDeriv i (by exact_mod_cast hi) r).hasDerivAt
  have hwb : ∀ r ∈ Icc (0 : ℝ) 1, |w 1 r| ≤ M * r ^ 3 ∧ |w 2 r| ≤ M * r ^ 2 ∧
      |w 3 r| ≤ M * r ∧ |w 4 r| ≤ M := by
    intro r hr
    have h1 := hb e he 3 (by norm_num) r hr
    have h2 := hb e he 2 (by norm_num) r hr
    have h3 := hb e he 1 (by norm_num) r hr
    have h4 := hb e he 0 (by norm_num) r hr
    rw [hw]
    rw [pow_one] at h3
    rw [pow_zero, mul_one] at h4
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨fun i X => match i with
    | 0 => w 0 (√X) + √X ^ 2
    | 1 => 1 + w 1 (√X) / (2 * √X)
    | 2 => (w 2 (√X) * √X - w 1 (√X)) / (4 * √X ^ 3)
    | 3 => (w 3 (√X) * √X ^ 2 - 3 * w 2 (√X) * √X + 3 * w 1 (√X)) / (8 * √X ^ 5)
    | _ => (w 4 (√X) * √X ^ 3 - 6 * w 3 (√X) * √X ^ 2 + 15 * w 2 (√X) * √X - 15 * w 1 (√X)) /
        (16 * √X ^ 7), fun X hX => ?_, fun i hi X hX => ?_, fun X hX => ?_⟩
  · simp only [rayPotential_eq, hw0]
    ring
  · have hr : 0 < √X := Real.sqrt_pos.2 hX
    have hr' := hr.ne'
    interval_cases i
    · refine hasDerivAt_comp_sqrt (F := fun r => w 0 r + r ^ 2) hX ?_
      refine ((hwd 0 (by norm_num) _).fun_add (hasDerivAt_pow 2 _)).congr_deriv ?_
      push_cast
      field_simp
      ring
    · refine hasDerivAt_comp_sqrt (F := fun r => 1 + w 1 r / (2 * r))
        (F' := (w 2 (√X) * √X - w 1 (√X)) / (4 * √X ^ 3)) hX ?_
      refine (((hwd 1 (by norm_num) _).fun_div ((hasDerivAt_id' _).const_mul 2)
        (by positivity)).const_add 1).congr_deriv ?_
      field_simp
      ring
    · refine hasDerivAt_comp_sqrt (F := fun r => (w 2 r * r - w 1 r) / (4 * r ^ 3)) hX ?_
      refine ((((hwd 2 (by norm_num) _).fun_mul (hasDerivAt_id' _)).fun_sub
        (hwd 1 (by norm_num) _)).fun_div ((hasDerivAt_pow 3 _).const_mul 4)
        (by positivity)).congr_deriv ?_
      push_cast
      field_simp
      ring
    · refine hasDerivAt_comp_sqrt
        (F := fun r => (w 3 r * r ^ 2 - 3 * w 2 r * r + 3 * w 1 r) / (8 * r ^ 5)) hX ?_
      refine (((((hwd 3 (by norm_num) _).fun_mul (hasDerivAt_pow 2 _)).fun_sub
        (((hwd 2 (by norm_num) _).const_mul 3).fun_mul (hasDerivAt_id' _))).fun_add
        ((hwd 1 (by norm_num) _).const_mul 3)).fun_div ((hasDerivAt_pow 5 _).const_mul 8)
        (by positivity)).congr_deriv ?_
      push_cast
      field_simp
      ring
  · obtain ⟨r, hr⟩ : ∃ r, r = √X := ⟨_, rfl⟩
    have hr0 : 0 < r := hr ▸ Real.sqrt_pos.2 hX.1
    have hX2 : X = r ^ 2 := by rw [hr, Real.sq_sqrt hX.1.le]
    have hr1 : r ≤ 1 := hr ▸ Real.sqrt_le_one.2 hX.2
    obtain ⟨b1, b2, b3, b4⟩ := hwb r ⟨hr0.le, hr1⟩
    have a2 : |w 2 r * r| ≤ M * r ^ 3 := by
      rw [abs_mul, abs_of_pos hr0]
      exact (mul_le_mul_of_nonneg_right b2 hr0.le).trans_eq (by ring)
    have a3 : |w 3 r * r ^ 2| ≤ M * r ^ 3 := by
      rw [abs_mul, abs_of_pos (pow_pos hr0 2)]
      exact (mul_le_mul_of_nonneg_right b3 (sq_nonneg r)).trans_eq (by ring)
    have a4 : |w 4 r * r ^ 3| ≤ M * r ^ 3 := by
      rw [abs_mul, abs_of_pos (pow_pos hr0 3)]
      exact mul_le_mul_of_nonneg_right b4 (pow_nonneg hr0.le 3)
    have hMr : 0 ≤ M * r ^ 3 := by positivity
    rw [abs_le] at b1 a2 a3 a4
    simp only [← hr]
    refine ⟨?_, ?_, ?_⟩
    · have e1 : 1 + w 1 r / (2 * r) + X * ((w 2 r * r - w 1 r) / (4 * r ^ 3)) - 1 =
          (w 2 r * r + w 1 r) / (4 * r) := by
        rw [hX2]
        field_simp
        ring
      rw [e1, abs_div, abs_of_pos (by positivity : 0 < 4 * r), div_le_iff₀ (by positivity), hX2,
        show M * r ^ 2 * (4 * r) = 4 * (M * r ^ 3) by ring, abs_le]
      constructor <;> linarith
    · have e1 : 2 * ((w 2 r * r - w 1 r) / (4 * r ^ 3)) +
          X * ((w 3 r * r ^ 2 - 3 * w 2 r * r + 3 * w 1 r) / (8 * r ^ 5)) =
          (w 3 r * r ^ 2 + w 2 r * r - w 1 r) / (8 * r ^ 3) := by
        rw [hX2]
        field_simp
        ring
      rw [e1, abs_div, abs_of_pos (by positivity : 0 < 8 * r ^ 3), div_le_iff₀ (by positivity),
        show M * (8 * r ^ 3) = 8 * (M * r ^ 3) by ring, abs_le]
      constructor <;> linarith
    · have e1 : 2 * ((w 2 r * r - w 1 r) / (4 * r ^ 3)) +
          4 * X * ((w 3 r * r ^ 2 - 3 * w 2 r * r + 3 * w 1 r) / (8 * r ^ 5)) +
          X ^ 2 * ((w 4 r * r ^ 3 - 6 * w 3 r * r ^ 2 + 15 * w 2 r * r - 15 * w 1 r) /
            (16 * r ^ 7)) =
          (w 4 r * r ^ 3 + 2 * (w 3 r * r ^ 2) - w 2 r * r + w 1 r) / (16 * r ^ 3) := by
        rw [hX2]
        field_simp
        ring
      rw [e1, abs_div, abs_of_pos (by positivity : 0 < 16 * r ^ 3), div_le_iff₀ (by positivity),
        show M * (16 * r ^ 3) = 16 * (M * r ^ 3) by ring, abs_le]
      constructor <;> linarith

/-- Assumption (i) holds along every ray for the new potential if the ball is small. -/
private theorem exists_assumptionOneRays_newPotential {K₀ : Ten → ℝ} {c₁ c₂ a : ℝ}
    (hK : ContDiff ℝ 9 K₀) (hq : HasQuarticTerms K₀ c₁ c₂) (hi : AssumptionOneRays K₀ c₁ c₂)
    (ha : 0 < a) : ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      AssumptionOneRays (newPotential K₀ a ε) (c₁ - a) (c₂ + a / 2) := by
  obtain ⟨M, hM, hray⟩ := exists_ray_derivatives (hK.of_le (by norm_num)) hq
  have hβ : Continuous fun t => 2 * bump 2 t + t * bump 3 t := by
    have h2 := continuous_bump 2
    have h3 := continuous_bump 3
    fun_prop
  have hγ : Continuous fun t => 2 * bump 2 t + 4 * t * bump 3 t + t ^ 2 * bump 4 t := by
    have h2 := continuous_bump 2
    have h3 := continuous_bump 3
    have h4 := continuous_bump 4
    fun_prop
  obtain ⟨cβ, hcβ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hβ.continuousOn
  obtain ⟨cγ, hcγ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hγ.continuousOn
  obtain ⟨c, hc⟩ : ∃ c, c = 144 + |cβ| + |cγ| := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hc1 : 144 ≤ c := by rw [hc]; linarith [abs_nonneg cβ, abs_nonneg cγ]
  have hc2 : cβ ≤ c := by rw [hc]; linarith [le_abs_self cβ, abs_nonneg cγ]
  have hc3 : cγ ≤ c := by rw [hc]; linarith [le_abs_self cγ, abs_nonneg cβ]
  obtain ⟨L₀, hL₀, key⟩ := exists_kappa_le hM hc0 (by positivity : 0 ≤ 2 * a)
  refine ⟨min 1 L₀, lt_min one_pos hL₀, fun ε hε e he X hX => ?_⟩
  have hε0 := hε.1
  have hε1 : ε ≤ 1 := hε.2.trans (min_le_left _ _)
  obtain ⟨L, hL⟩ : ∃ L, L = ε ^ 2 := ⟨_, rfl⟩
  have hL0 : 0 < L := hL ▸ pow_pos hε0 2
  have hLε : L ≤ ε := by rw [hL]; nlinarith
  have hLL : L ≤ L₀ := hLε.trans (hε.2.trans (min_le_right _ _))
  have hT0 := e.trFour_nonneg
  have hT2 : e.trFour ≤ 2 := by
    have := e.two_mul_trFour_le
    rw [Ten.trTwo_eq, he] at this
    linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 2 * a * (1 - e.trFour / 2) := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact mul_nonneg (by positivity) (by linarith)
  have hτ1 : τ ≤ 2 * a := by rw [hτ]; nlinarith
  have hgoal : 2 * ((c₁ - a) * e.trFour + (c₂ + a / 2) * e.trTwo ^ 2) =
      2 * (c₁ * e.trFour + c₂ * e.trTwo ^ 2) + 2 * τ := by
    rw [hτ, Ten.trTwo_eq, he]
    ring
  have hi' := hi e he X hX
  have hnorm : ∀ Y : ℝ, 0 ≤ Y → ‖√Y • e‖ ^ 2 = Y := fun Y hY => by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hY]
  rw [hgoal]
  rcases lt_or_ge L X with hXL | hXL
  · -- outside the ball nothing changes
    have h1 : rayPotential (newPotential K₀ a ε) e =ᶠ[𝓝 X] rayPotential K₀ e := by
      filter_upwards [Ioi_mem_nhds hXL] with Y hY
      rw [rayPotential_eq, rayPotential_eq]
      refine newPotential_eq_of_le hε0 ?_
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [hnorm Y (hL0.le.trans (mem_Ioi.1 hY).le), ← hL]
      exact (mem_Ioi.1 hY).le
    rw [coupling_congr h1]
    linarith
  · obtain ⟨k, hk0, hkd, hkb⟩ := hray e he
    obtain ⟨t, ht⟩ : ∃ t, t = X / L := ⟨_, rfl⟩
    have hXt : X = L * t := by rw [ht]; field_simp
    have ht0 : 0 ≤ t := ht ▸ (div_pos hX hL0).le
    have ht1 : t ≤ 1 := ht ▸ (div_le_one hL0).2 hXL
    have hX1 : X ≤ 1 := hXL.trans (hLε.trans hε1)
    obtain ⟨b1, b2, b3⟩ := hkb X ⟨hX, hX1⟩
    have b1' : |k 1 X + X * k 2 X - 1| ≤ M * (L * t) := by rwa [← hXt]
    obtain ⟨hA, hA', hle⟩ := key L ⟨hL0, hLL⟩ t ⟨ht0, ht1⟩ τ ⟨hτ0, hτ1⟩ _ _ _
      (bump 1 t + t * bump 2 t) (2 * bump 2 t + t * bump 3 t)
      (2 * bump 2 t + 4 * t * bump 3 t + t ^ 2 * bump 4 t) b1' b2 b3
      ((abs_bump_le ⟨ht0, ht1⟩).trans (mul_le_mul_of_nonneg_right hc1 ht0))
      ((hcβ t ⟨ht0, ht1⟩).trans hc2) ((hcγ t ⟨ht0, ht1⟩).trans hc3) (by
        rw [bump_leading ht1]
        linarith [le_two_sub_marginPoly ⟨ht0, ht1⟩])
    -- the coupling of the first potential
    have h1 : coupling (rayPotential K₀ e) X = coupling (k 0) X :=
      coupling_congr (eventually_of_mem (Ioi_mem_nhds hX) hk0)
    rw [h1, coupling_eq_of_hasDerivAt isOpen_Ioi (hkd 0 (by norm_num)) (hkd 1 (by norm_num))
      (hkd 2 (by norm_num)) (hkd 3 (by norm_num)) hX hA.ne'] at hi'
    -- the coupling of the second potential
    let k' : ℕ → ℝ → ℝ := fun i Y => k i Y + τ * L ^ 2 * (bump i (Y / L) / L ^ i)
    have hkd' : ∀ i < 4, ∀ Y ∈ Ioi (0 : ℝ), HasDerivAt (k' i) (k' (i + 1) Y) Y := by
      intro i hi Y hY
      have h2 := (hasDerivAt_bump i hi (Y / L)).comp Y ((hasDerivAt_id' Y).div_const L)
      refine ((hkd i hi Y hY).fun_add ((h2.div_const (L ^ i)).const_mul (τ * L ^ 2))).congr_deriv ?_
      simp only [k']
      field_simp
      ring
    have h2 : EqOn (rayPotential (newPotential K₀ a ε) e) (k' 0) (Ioi 0) := by
      intro Y hY
      have hY0 := (mem_Ioi.1 hY).le
      have h3 : (√Y • e).trFour = Y ^ 2 * e.trFour := by
        rw [← Complex.coe_smul, Ten.trFour_smul]
        congr 1
        calc √Y ^ 4 = (√Y ^ 2) ^ 2 := by ring
          _ = Y ^ 2 := by rw [Real.sq_sqrt hY0]
      have h4 : ‖√Y • e‖ ^ 4 = Y ^ 2 := by
        calc ‖√Y • e‖ ^ 4 = (‖√Y • e‖ ^ 2) ^ 2 := by ring
          _ = Y ^ 2 := by rw [hnorm Y hY0]
      have h5 := hk0 hY
      rw [rayPotential_eq] at h5
      rw [rayPotential_eq, newPotential_eq hε0, h5, h3, h4, hnorm Y hY0, ← hL]
      simp only [k', bump, hτ]
      field_simp
      ring
    have h3 : k' 1 X + X * k' 2 X = k 1 X + X * k 2 X + τ * (L * (bump 1 t + t * bump 2 t)) := by
      simp only [k', ← ht]
      rw [hXt]
      field_simp
      ring
    have h4 : 2 * k' 2 X + X * k' 3 X =
        2 * k 2 X + X * k 3 X + τ * (2 * bump 2 t + t * bump 3 t) := by
      simp only [k', ← ht]
      rw [hXt]
      field_simp
      ring
    have h5 : 2 * k' 2 X + 4 * X * k' 3 X + X ^ 2 * k' 4 X =
        2 * k 2 X + 4 * X * k 3 X + X ^ 2 * k 4 X +
          τ * (2 * bump 2 t + 4 * t * bump 3 t + t ^ 2 * bump 4 t) := by
      simp only [k', ← ht]
      rw [hXt]
      field_simp
      ring
    rw [coupling_congr (eventually_of_mem (Ioi_mem_nhds hX) h2),
      coupling_eq_of_hasDerivAt isOpen_Ioi (hkd' 0 (by norm_num)) (hkd' 1 (by norm_num))
      (hkd' 2 (by norm_num)) (hkd' 3 (by norm_num)) hX (by rw [h3]; exact hA'.ne'), h3, h4, h5]
    rw [← hXt] at hle
    exact hle.trans (by linarith)

/-- **The region of large fields gives no lower bound for `c₁`.** For every `a > 0` and every ball
there is a second potential that differs from the first only in the ball, satisfies (i) along every
ray, and has `c₁` lowered by `a` and `c₂` raised by `a/2`. -/
theorem exists_potential_lower_cOne {K₀ : Ten → ℝ} {c₁ c₂ : ℝ} {n : ℕ∞} (hn : 9 ≤ n)
    (h₀ : IsTenPotential n K₀ c₁ c₂) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ K : Ten → ℝ, IsTenPotential 9 K (c₁ - a) (c₂ + a / 2) ∧ ∀ v : Ten, δ ≤ ‖v‖ → K v = K₀ v := by
  have hK : ContDiff ℝ 9 K₀ :=
    h₀.smooth.of_le (WithTop.coe_le_coe.2 hn)
  obtain ⟨ε₁, hε₁, h1⟩ := exists_leviForm_newPotential_pos hK h₀.metric_pos ha
  obtain ⟨ε₂, hε₂, h2⟩ := exists_assumptionOneRays_newPotential hK h₀.quartic h₀.assumptionOne ha
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min δ (min ε₁ ε₂) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min hδ (lt_min hε₁ hε₂)
  have e0 : ε ≤ δ := hε ▸ min_le_left _ _
  have e1 : ε ≤ ε₁ := hε ▸ (min_le_right _ _).trans (min_le_left _ _)
  have e2 : ε ≤ ε₂ := hε ▸ (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨newPotential K₀ a ε,
    { smooth := contDiff_newPotential hK
      invariant := isUnitaryInvariant_newPotential h₀.invariant hε0
      metric_pos := h1 ε ⟨hε0, e1⟩
      quartic := hasQuarticTerms_newPotential hε0 h₀.quartic
      assumptionOne := h2 ε ⟨hε0, e2⟩ },
    fun v hv => newPotential_eq_of_le hε0 (e0.trans hv)⟩

/-- **No lower bound on `c₁` from the region of large fields.** -/
theorem not_bddBelow_cOne {K₀ : Ten → ℝ} {c₁ c₂ : ℝ} {n : ℕ∞} (hn : 9 ≤ n)
    (h₀ : IsTenPotential n K₀ c₁ c₂) {δ : ℝ} (hδ : 0 < δ) :
    ¬ BddBelow {c : ℝ | ∃ (K : Ten → ℝ) (c' : ℝ), IsTenPotential 9 K c c' ∧
      ∀ v : Ten, δ ≤ ‖v‖ → K v = K₀ v} := by
  rintro ⟨b, hb⟩
  obtain ⟨K, hK, hKδ⟩ := exists_potential_lower_cOne hn h₀ (a := |c₁ - b| + 1) (by positivity) hδ
  have h1 := hb ⟨K, _, hK, hKδ⟩
  linarith [le_abs_self (c₁ - b)]

/-! ### An example -/

private theorem hasFDerivAt_logPotential (v : Ten) :
    HasFDerivAt (fun v : Ten => Real.log (1 + ‖v‖ ^ 2))
      ((2 / (1 + ‖v‖ ^ 2)) • innerSL ℝ v) v := by
  have h := (((hasStrictFDerivAt_norm_sq v).hasFDerivAt).const_add 1).log
    (by positivity : 1 + ‖v‖ ^ 2 ≠ 0)
  refine h.congr_fderiv ?_
  rw [smul_comm, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_eq_mul_inv]
  norm_num

private theorem iteratedFDeriv_logPotential (v w : Ten) :
    iteratedFDeriv ℝ 2 (fun v : Ten => Real.log (1 + ‖v‖ ^ 2)) v ![w, w] =
      2 / (1 + ‖v‖ ^ 2) * ‖w‖ ^ 2 - 4 * inner ℝ v w ^ 2 / (1 + ‖v‖ ^ 2) ^ 2 := by
  have h0 : 1 + ‖v‖ ^ 2 ≠ 0 := by positivity
  have h1 : fderiv ℝ (fun v : Ten => Real.log (1 + ‖v‖ ^ 2)) =
      fun v => (2 / (1 + ‖v‖ ^ 2)) • innerSL ℝ v :=
    funext fun v => (hasFDerivAt_logPotential v).fderiv
  have h2 : HasDerivAt (fun x : ℝ => 2 / (1 + x)) (-2 / (1 + ‖v‖ ^ 2) ^ 2) (‖v‖ ^ 2) :=
    ((hasDerivAt_const (‖v‖ ^ 2) (2 : ℝ)).fun_div
      ((hasDerivAt_id' (‖v‖ ^ 2)).const_add 1) h0).congr_deriv
      (by simp)
  have h3 := h2.comp_hasFDerivAt v (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have h4 := h3.smul (innerSL ℝ (E := Ten)).hasFDerivAt
  rw [iteratedFDeriv_two_apply, h1]
  have h5 : HasFDerivAt (fun v : Ten => (2 / (1 + ‖v‖ ^ 2)) • innerSL ℝ v) _ v := h4
  rw [h5.fderiv]
  change 2 / (1 + ‖v‖ ^ 2) * inner ℝ w w +
    -2 / (1 + ‖v‖ ^ 2) ^ 2 * (2 • inner ℝ v w) * inner ℝ v w = _
  rw [real_inner_self_eq_norm_sq, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- Example: `K₀ = ln(1 + ½ Tr λ†λ)`, the metric of `ℂP¹⁰` in an affine chart. -/
theorem isTenPotential_log : IsTenPotential ⊤ (fun v => Real.log (1 + v.trTwo / 2)) 0 (1 / 8) := by
  have e : (fun v : Ten => Real.log (1 + v.trTwo / 2)) = fun v => Real.log (1 + ‖v‖ ^ 2) := by
    funext v
    rw [Ten.trTwo_eq, mul_div_cancel_left₀ _ two_ne_zero]
  refine ⟨?_, fun U hU v w h => ?_, fun v w hw => ?_, ?_, fun e' he X hX => ?_⟩
  · rw [e]
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).log fun v => by positivity
  · simp only [isUnitaryInvariant_trTwo U hU v w h]
  · rw [e, leviForm, iteratedFDeriv_logPotential, iteratedFDeriv_logPotential]
    have h1 : inner ℝ v w ^ 2 + inner ℝ v (I • w) ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
      have h2 := norm_inner_le_norm (𝕜 := ℂ) v w
      have h3 : ∀ z : Ten, inner ℝ v z = (inner ℂ v z).re := real_inner_eq_re_inner ℂ v
      have h4 : inner ℝ v (I • w) = -(inner ℂ v w).im := by
        rw [h3, inner_smul_right]
        simp
      have h5 : ‖inner ℂ v w‖ ^ 2 = (inner ℂ v w).re ^ 2 + (inner ℂ v w).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [h3, h4, neg_sq, ← h5, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h2 : ‖I • w‖ = ‖w‖ := by rw [norm_smul, norm_I, one_mul]
    have h3 : 0 < ‖w‖ ^ 2 := by positivity
    rw [h2]
    have h4 : (2 / (1 + ‖v‖ ^ 2) * ‖w‖ ^ 2 - 4 * inner ℝ v w ^ 2 / (1 + ‖v‖ ^ 2) ^ 2 +
        (2 / (1 + ‖v‖ ^ 2) * ‖w‖ ^ 2 - 4 * inner ℝ v (I • w) ^ 2 / (1 + ‖v‖ ^ 2) ^ 2)) / 4 =
        ((1 + ‖v‖ ^ 2) * ‖w‖ ^ 2 - (inner ℝ v w ^ 2 + inner ℝ v (I • w) ^ 2)) /
          (1 + ‖v‖ ^ 2) ^ 2 := by
      field_simp
      ring
    rw [h4]
    exact div_pos (by linarith) (by positivity)
  · have h1 : (fun v : Ten => Real.log (1 + ‖v‖ ^ 2) - ‖v‖ ^ 2 + ‖v‖ ^ 4 / 2) =O[𝓝 0]
        fun v : Ten => ‖v‖ ^ 6 := by
      refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Ten) (by norm_num : (0 : ℝ) < 1 / 2)] with v hv
      rw [mem_ball_zero_iff] at hv
      have h2 : ‖v‖ ^ 2 ≤ 1 / 2 := by nlinarith [norm_nonneg v]
      have h3 : |-‖v‖ ^ 2| = ‖v‖ ^ 2 := by rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
      have h4 := Real.abs_log_sub_add_sum_range_le (x := -‖v‖ ^ 2) (by rw [h3]; linarith) 2
      rw [h3] at h4
      have h5 : ∑ i ∈ Finset.range 2, (-‖v‖ ^ 2) ^ (i + 1) / ((i : ℝ) + 1) +
          Real.log (1 - -‖v‖ ^ 2) = Real.log (1 + ‖v‖ ^ 2) - ‖v‖ ^ 2 + ‖v‖ ^ 4 / 2 := by
        rw [sub_neg_eq_add]
        simp [Finset.sum_range_succ]
        ring
      rw [h5] at h4
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ ^ 6)]
      refine h4.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have h6 : 0 ≤ ‖v‖ ^ 6 := by positivity
      calc (‖v‖ ^ 2) ^ (2 + 1) = ‖v‖ ^ 6 * 1 := by ring
        _ ≤ ‖v‖ ^ 6 * (2 * (1 - ‖v‖ ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) h6
        _ = _ := by ring
    have h2 : (fun v : Ten => ‖v‖ ^ 6) =o[𝓝 0] fun v : Ten => ‖v‖ ^ 4 :=
      (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 4) (n := 6) (by norm_num)).comp_tendsto
        tendsto_norm_zero
    refine (h1.trans_isLittleO h2).congr_left fun v => ?_
    beta_reduce
    rw [Ten.trTwo_eq, mul_div_cancel_left₀ _ two_ne_zero]
    ring
  · have h1 : EqOn (rayPotential (fun v => Real.log (1 + v.trTwo / 2)) e')
        (fun Y => Real.log (1 + Y)) (Ioi 0) := by
      intro Y hY
      rw [e, rayPotential_eq, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (mem_Ioi.1 hY).le]
    have h0 : ∀ Y ∈ Ioi (0 : ℝ), 1 + Y ≠ 0 := fun Y hY => by
      have := mem_Ioi.1 hY
      positivity
    have d : ∀ Y ∈ Ioi (0 : ℝ), HasDerivAt (fun Y : ℝ => 1 + Y) 1 Y := fun Y _ =>
      (hasDerivAt_id' Y).const_add 1
    have hX0 := h0 X hX
    have h2 : coupling (fun Y => Real.log (1 + Y)) X = 1 := by
      rw [coupling_eq_of_hasDerivAt (K₁ := fun Y => 1 / (1 + Y)) (K₂ := fun Y => -1 / (1 + Y) ^ 2)
        (K₃ := fun Y => 2 / (1 + Y) ^ 3) (K₄ := fun Y => -6 / (1 + Y) ^ 4) isOpen_Ioi
        (fun Y hY => (d Y hY).log (h0 Y hY))
        (fun Y hY => ((hasDerivAt_const Y (1 : ℝ)).fun_div (d Y hY) (h0 Y hY)).congr_deriv
          (by simp))
        (fun Y hY => ((hasDerivAt_const Y (-1 : ℝ)).fun_div ((d Y hY).fun_pow 2)
          (pow_ne_zero 2 (h0 Y hY))).congr_deriv (by
            have := h0 Y hY
            push_cast
            field_simp
            ring))
        (fun Y hY => ((hasDerivAt_const Y (2 : ℝ)).fun_div ((d Y hY).fun_pow 3)
          (pow_ne_zero 3 (h0 Y hY))).congr_deriv (by
            have := h0 Y hY
            push_cast
            field_simp
            ring)) hX ?_]
      · field_simp
        ring
      · have h3 : 1 / (1 + X) + X * (-1 / (1 + X) ^ 2) = 1 / (1 + X) ^ 2 := by
          field_simp
          ring
        rw [h3]
        positivity
    rw [coupling_congr (eventually_of_mem (Ioi_mem_nhds hX) h1), h2, Ten.trTwo_eq, he]
    norm_num

/-- The theorem for the example: the potentials that agree with `ln(1 + ½ Tr λ†λ)` for `|λ| ≥ 1`
have values of `c₁` without a lower bound. -/
example : ¬ BddBelow {c : ℝ | ∃ (K : Ten → ℝ) (c' : ℝ), IsTenPotential 9 K c c' ∧
    ∀ v : Ten, 1 ≤ ‖v‖ → K v = Real.log (1 + v.trTwo / 2)} :=
  not_bddBelow_cOne le_top isTenPotential_log one_pos

end Proton
