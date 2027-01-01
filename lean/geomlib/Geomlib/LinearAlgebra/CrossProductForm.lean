/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The maps that preserve the `3`-form of a cross product in dimension 7

Let `φ(u, v, w) = ∑ cᵢⱼₖ uᵢ vⱼ wₖ` be an alternating `3`-form on `ℝⁿ`, and let `u × v` be the
product with `⟪u × v, w⟫ = φ(u, v, w)`. It is a cross product, if
`|u × v|² = |u|² |v|² - ⟪u, v⟫²`. For `n = 7` every linear map that preserves `φ` is an isometry.
So the group of these maps is compact; it is the compact group of type `G₂`. (For `n = 3` the form
is the determinant, and the statement is false.)

Proof. For a vector `u` let `M(u)` be the matrix of `v ↦ u × v`. It is antisymmetric, `M(u) u = 0`
and `M(u)² = u uᵀ - |u|²`. If `a` preserves `φ`, then `aᵀ M(a u) a = M(u)`. With `w = (aᵀ)⁻¹ u` the
determinants of `aᵀ (M(a u) + w wᵀ) a` and of `M(u) + u uᵀ` give `det(a)⁴ |a u|⁸ = |u|⁸`. So `aᵀ a`
is a multiple of `1`, and its determinant shows that it is `1`.

## Main statements

* `IsCrossProductForm`: the coefficients of a cross product.
* `IsCrossProductForm.mul_self`: `u × (u × v) = ⟪u, v⟫ u - |u|² v`.
* `IsCrossProductForm.transpose_mul_self_eq_one`: in dimension `7` a matrix that preserves the form
  is orthogonal.
* `isCrossProductForm_three`, `crossMatrix_three_mulVec`: in dimension `3` the determinant gives the
  cross product of Mathlib.
* `isCrossProductForm_seven`: the form with `e_i × e_{i+1} = e_{i+3}`, indices modulo `7`.
* `crossDual`: the `4`-form of a cross product, `⟪u × v, w × z⟫ - ⟪u, w⟫ ⟪v, z⟫ + ⟪u, z⟫ ⟪v, w⟫`.
* `IsCrossProductForm.mul_eq_of_mem_lie`: an element `B` of the Lie algebra of the group of the
  cross product satisfies `(n - 3) B = -2 B ⌟ ψ` with the `4`-form `ψ`.
* `IsCrossProductForm.sum_eq_zero`: a curvature tensor with values in this Lie algebra has the Ricci
  tensor `0`, if the dimension is not `3`. By the first identity of Bianchi the sum of `R ⌟ ψ` over
  the cyclic permutations is `0`, and `ψ` is antisymmetric in all places.
-/

open Matrix Finset

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ι → ι → ι → ℝ} {a : Matrix ι ι ℝ}

/-- The coefficients of an alternating `3`-form `φ` with `|u × v|² = |u|² |v|² - ⟪u, v⟫²`, where
`⟪u × v, w⟫ = φ(u, v, w)`. The last condition is this identity, symmetrized in `u` (indices `i`,
`k`) and in `v` (indices `j`, `l`). -/
structure IsCrossProductForm (c : ι → ι → ι → ℝ) : Prop where
  swap_left : ∀ i j k, c j i k = -c i j k
  swap_right : ∀ i j k, c i k j = -c i j k
  cross : ∀ i j k l, ∑ m, (c i j m * c k l m + c i l m * c k j m) =
    2 * (if i = k then 1 else 0) * (if j = l then 1 else 0)
      - (if i = j then 1 else 0) * (if k = l then 1 else 0)
      - (if i = l then 1 else 0) * (if k = j then 1 else 0)

/-- The matrix of `v ↦ u × v`. -/
def crossMatrix (c : ι → ι → ι → ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  of fun i j => ∑ k, u k * c k j i

omit [DecidableEq ι] in
/-- The form is `⟪u × v, w⟫`. -/
theorem sum_eq_crossMatrix (u v w : ι → ℝ) :
    ∑ i, ∑ j, ∑ k, c i j k * (u i * v j * w k) = w ⬝ᵥ (crossMatrix c u *ᵥ v) := by
  simp only [crossMatrix, dotProduct, mulVec, of_apply, sum_mul, mul_sum]
  calc ∑ i, ∑ j, ∑ k, c i j k * (u i * v j * w k)
      = ∑ i, ∑ k, ∑ j, c i j k * (u i * v j * w k) := sum_congr rfl fun i _ => sum_comm
    _ = ∑ k, ∑ i, ∑ j, c i j k * (u i * v j * w k) := sum_comm
    _ = ∑ k, ∑ j, ∑ i, c i j k * (u i * v j * w k) := sum_congr rfl fun k _ => sum_comm
    _ = _ := sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

namespace IsCrossProductForm

theorem transpose_crossMatrix (h : IsCrossProductForm c) (u : ι → ℝ) :
    (crossMatrix c u)ᵀ = -crossMatrix c u := by
  ext i j
  change ∑ k, u k * c k i j = -∑ k, u k * c k j i
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by rw [h.swap_right k j i]; ring

/-- `u × u = 0`. -/
theorem mulVec_self (h : IsCrossProductForm c) (u : ι → ℝ) : crossMatrix c u *ᵥ u = 0 := by
  ext i
  have h1 : (crossMatrix c u *ᵥ u) i = ∑ j, ∑ k, u k * c k j i * u j := by
    simp only [mulVec, dotProduct, crossMatrix, of_apply, sum_mul]
  have h2 : ∑ j, ∑ k, u k * c k j i * u j = -∑ j, ∑ k, u k * c k j i * u j := by
    nth_rewrite 1 [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [h.swap_left k j i]; ring
  rw [h1, Pi.zero_apply]
  linarith

/-- `u × (u × v) = ⟪u, v⟫ u - |u|² v`. -/
theorem mul_self (h : IsCrossProductForm c) (u : ι → ℝ) :
    crossMatrix c u * crossMatrix c u = vecMulVec u u - (u ⬝ᵥ u) • (1 : Matrix ι ι ℝ) := by
  ext i j
  let S (k l : ι) : ℝ := ∑ m, c k i m * c l j m
  have h1 : (crossMatrix c u * crossMatrix c u) i j = -∑ k, ∑ l, u k * u l * S k l := by
    have e1 : (crossMatrix c u * crossMatrix c u) i j =
        ∑ m, ∑ k, ∑ l, (u k * c k m i) * (u l * c l j m) := by
      simp only [Matrix.mul_apply, crossMatrix, of_apply, sum_mul_sum]
    rw [e1, sum_comm]
    simp only [← sum_neg_distrib, S, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by rw [h.swap_right k i m]; ring
  have h2 (k l : ι) : S k l + S l k = 2 * (if k = l then 1 else 0) * (if i = j then 1 else 0) -
      (if k = i then 1 else 0) * (if l = j then 1 else 0) -
        (if k = j then 1 else 0) * (if l = i then 1 else 0) := by
    rw [← h.cross k i l j, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by ring
  have h4 : 2 * ∑ k, ∑ l, u k * u l * S k l = ∑ k, ∑ l, u k * u l * (S k l + S l k) := by
    have e2 : ∑ k, ∑ l, u k * u l * S l k = ∑ k, ∑ l, u k * u l * S k l := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    simp only [mul_add, sum_add_distrib]
    rw [e2]
    ring
  have h5 : ∑ k, ∑ l, u k * u l * (S k l + S l k) =
      2 * ((if i = j then 1 else 0) * ∑ k, u k * u k) - 2 * (u i * u j) := by
    simp only [h2, mul_sub, sum_sub_distrib]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, sum_ite_eq',
      mem_univ, ite_true]
    split_ifs with h6
    · simp only [mul_comm (2 : ℝ)]
      simp [mul_two, sum_add_distrib]
      ring
    · simp
      ring
  have h6 : (vecMulVec u u - (u ⬝ᵥ u) • (1 : Matrix ι ι ℝ)) i j =
      u i * u j - (if i = j then 1 else 0) * ∑ k, u k * u k := by
    rw [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.one_apply, smul_eq_mul,
      mul_comm (u ⬝ᵥ u)]
    rfl
  rw [h1, h6]
  linarith

end IsCrossProductForm

/-! ### Determinants -/

private theorem det_smul_one_add (s : ℝ) (hs : s ≠ 0) (u v : ι → ℝ) :
    det (s • (1 : Matrix ι ι ℝ) + vecMulVec u v) =
      s ^ Fintype.card ι * (1 + (v ⬝ᵥ u) / s) := by
  have h1 : s • (1 : Matrix ι ι ℝ) + vecMulVec u v =
      s • (1 + replicateCol Unit (s⁻¹ • u) * replicateRow Unit v) := by
    rw [smul_add, ← vecMulVec_eq, smul_vecMulVec, smul_smul, mul_inv_cancel₀ hs, one_smul]
  rw [h1, det_smul, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
  congr 2
  ring

namespace IsCrossProductForm

variable (h : IsCrossProductForm c) (hι : Fintype.card ι = 7)
include h

/-- `uᵀ M(u) = 0`. -/
theorem vecMul_self (u : ι → ℝ) : u ᵥ* crossMatrix c u = 0 := by
  rw [← mulVec_transpose, h.transpose_crossMatrix, neg_mulVec, h.mulVec_self, neg_zero]

include hι in
/-- `det (M(u) + t u uᵀ)² = t² |u|¹⁶`. -/
theorem det_add_smul_sq (u : ι → ℝ) (hu : u ⬝ᵥ u ≠ 0) (t : ℝ) :
    det (crossMatrix c u + t • vecMulVec u u) ^ 2 = t ^ 2 * (u ⬝ᵥ u) ^ 8 := by
  set s := u ⬝ᵥ u with hs
  have h1 : (crossMatrix c u + t • vecMulVec u u) * (crossMatrix c u + t • vecMulVec u u) =
      (-s) • (1 : Matrix ι ι ℝ) + vecMulVec ((1 + t ^ 2 * s) • u) u := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.mul_self, Matrix.mul_smul, mul_vecMulVec,
      h.mulVec_self, Matrix.smul_mul, vecMulVec_mul, h.vecMul_self, Matrix.smul_mul,
      Matrix.mul_smul, vecMulVec_mul_vecMulVec, ← hs, zero_vecMulVec, vecMulVec_zero,
      smul_vecMulVec, vecMulVec_smul, smul_zero, neg_smul]
    module
  rw [sq, ← det_mul, h1, det_smul_one_add _ (neg_ne_zero.2 hu), hι, dotProduct_smul, ← hs,
    smul_eq_mul]
  field_simp
  ring

include hι in
/-- `det (M(u) + w wᵀ)² = |u|⁸ ⟪u, w⟫⁴`. -/
theorem det_add_vecMulVec_sq (u w : ι → ℝ) (hu : u ⬝ᵥ u ≠ 0) (huw : u ⬝ᵥ w ≠ 0) :
    det (crossMatrix c u + vecMulVec w w) ^ 2 = (u ⬝ᵥ u) ^ 4 * (u ⬝ᵥ w) ^ 4 := by
  set s := u ⬝ᵥ u with hs
  set q := u ⬝ᵥ w with hq
  -- a matrix `P` of determinant `1` with `Pᵀ M(u) P = M(u)` and `Pᵀ w = (q / s) u`
  let y : ι → ℝ := q⁻¹ • ((q / s) • u - w)
  let P : Matrix ι ι ℝ := 1 + vecMulVec u y
  have hy : y ⬝ᵥ u = 0 := by
    simp only [y, smul_dotProduct, sub_dotProduct, dotProduct_comm w u, ← hs, ← hq, smul_eq_mul]
    field_simp
    ring
  have hP : det P = 1 := by
    have h1 := det_smul_one_add (ι := ι) 1 one_ne_zero u y
    rw [one_smul, one_pow, one_mul, hy, zero_div, add_zero] at h1
    exact h1
  have hPT : Pᵀ = 1 + vecMulVec y u := by
    rw [transpose_add, transpose_one, transpose_vecMulVec]
  have h1 : Pᵀ * crossMatrix c u * P = crossMatrix c u := by
    rw [hPT, Matrix.add_mul, Matrix.one_mul, vecMulVec_mul, h.vecMul_self, vecMulVec_zero, add_zero,
      Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, h.mulVec_self, zero_vecMulVec, add_zero]
  have h2 : Pᵀ *ᵥ w = (q / s) • u := by
    rw [hPT, add_mulVec, one_mulVec, vecMulVec_mulVec, ← hq]
    ext i
    simp only [y, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, op_smul_eq_smul]
    field_simp
    ring
  have h3 : Pᵀ * vecMulVec w w * P = (q / s) ^ 2 • vecMulVec u u := by
    rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, h2, smul_vecMulVec, vecMulVec_smul,
      smul_smul, sq]
  have h4 : Pᵀ * (crossMatrix c u + vecMulVec w w) * P =
      crossMatrix c u + (q / s) ^ 2 • vecMulVec u u := by
    rw [Matrix.mul_add Pᵀ, Matrix.add_mul _ _ P, h1, h3]
  have h5 := congrArg det h4
  rw [det_mul, det_mul, det_transpose, hP, one_mul, mul_one] at h5
  rw [h5, h.det_add_smul_sq hι u hu, ← hs]
  field_simp

include hι in
/-- `M(v) = 0` only for `v = 0`. -/
theorem eq_zero_of_crossMatrix_eq_zero {v : ι → ℝ} (hv : crossMatrix c v = 0) : v = 0 := by
  have h1 := congrArg trace (h.mul_self v)
  rw [hv, Matrix.mul_zero, trace_zero, trace_sub, trace_vecMulVec, trace_smul, trace_one, hι,
    smul_eq_mul] at h1
  push_cast at h1
  exact dotProduct_self_eq_zero.1 (by linarith)

include hι in
/-- **A matrix that preserves the `3`-form of a cross product in dimension `7` is orthogonal.** -/
theorem transpose_mul_self_eq_one
    (ha : ∀ u v w, (a *ᵥ w) ⬝ᵥ (crossMatrix c (a *ᵥ u) *ᵥ (a *ᵥ v)) =
      w ⬝ᵥ (crossMatrix c u *ᵥ v)) : aᵀ * a = 1 := by
  -- the matrices
  have h1 (u : ι → ℝ) : aᵀ * crossMatrix c (a *ᵥ u) * a = crossMatrix c u := by
    ext i j
    have h2 := ha u (Pi.single j 1) (Pi.single i 1)
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      single_one_dotProduct, single_one_dotProduct, mulVec_single_one, mulVec_single_one] at h2
    exact h2
  -- the determinant is not zero
  have hd : det a ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
    refine hv0 (h.eq_zero_of_crossMatrix_eq_zero hι ?_)
    have h2 : crossMatrix c (0 : ι → ℝ) = 0 := by
      ext i j
      simp [crossMatrix]
    rw [← h1 v, hv, h2, Matrix.mul_zero, Matrix.zero_mul]
  have hd0 : 0 < |det a| := abs_pos.2 hd
  -- the lengths
  have h2 (u : ι → ℝ) : (a *ᵥ u) ⬝ᵥ (a *ᵥ u) = |det a|⁻¹ * (u ⬝ᵥ u) := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have hu0 : 0 < u ⬝ᵥ u :=
      lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (u i))
        fun h3 => hu (dotProduct_self_eq_zero.1 h3.symm)
    have hau0 : 0 < (a *ᵥ u) ⬝ᵥ (a *ᵥ u) := by
      refine lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg ((a *ᵥ u) i)) fun h3 => hd ?_
      exact exists_mulVec_eq_zero_iff.1 ⟨u, hu, dotProduct_self_eq_zero.1 h3.symm⟩
    let w := (aᵀ)⁻¹ *ᵥ u
    have hw : aᵀ *ᵥ w = u := by
      rw [mulVec_mulVec, mul_nonsing_inv _ (by rw [det_transpose]; exact hd.isUnit), one_mulVec]
    have huw : (a *ᵥ u) ⬝ᵥ w = u ⬝ᵥ u := by
      rw [← vecMul_transpose, ← dotProduct_mulVec, hw]
    have h3 : aᵀ * (crossMatrix c (a *ᵥ u) + vecMulVec w w) * a =
        crossMatrix c u + (1 : ℝ) • vecMulVec u u := by
      rw [Matrix.mul_add, Matrix.add_mul, h1, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hw,
        one_smul]
    have h4 := congrArg (fun m => det m ^ 2) h3
    simp only [det_mul, det_transpose, mul_pow] at h4
    rw [h.det_add_vecMulVec_sq hι _ _ hau0.ne' (by rw [huw]; exact hu0.ne'), huw,
      h.det_add_smul_sq hι u hu0.ne'] at h4
    have h5 : (|det a| * ((a *ᵥ u) ⬝ᵥ (a *ᵥ u))) ^ 4 = (u ⬝ᵥ u) ^ 4 := by
      refine mul_right_cancel₀ (pow_ne_zero 4 hu0.ne') ?_
      have h6 : |det a| ^ 4 = det a ^ 4 := (by decide : Even 4).pow_abs _
      rw [mul_pow, h6]
      linear_combination h4
    have h6 := (pow_left_inj₀ (by positivity) hu0.le (by norm_num)).1 h5
    rw [← h6, inv_mul_cancel_left₀ hd0.ne']
  -- the matrix is a multiple of an orthogonal one
  have h3 (u v : ι → ℝ) : (a *ᵥ u) ⬝ᵥ (a *ᵥ v) = |det a|⁻¹ * (u ⬝ᵥ v) := by
    have h4 := h2 (u + v)
    simp only [mulVec_add, add_dotProduct, dotProduct_add] at h4
    rw [h2 u, h2 v, dotProduct_comm v u, dotProduct_comm (a *ᵥ v)] at h4
    linarith
  have h4 : aᵀ * a = |det a|⁻¹ • (1 : Matrix ι ι ℝ) := by
    ext i j
    have h5 := h3 (Pi.single i 1) (Pi.single j 1)
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, single_one_dotProduct,
      single_one_dotProduct, mulVec_single_one] at h5
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ← Pi.single_apply j (1 : ℝ) i]
    exact h5
  have h5 := congrArg det h4
  rw [det_mul, det_transpose, det_smul, det_one, mul_one, hι, ← abs_mul_abs_self] at h5
  have h6 : |det a| ^ 9 = 1 := by
    field_simp at h5
    linear_combination h5
  rw [h4, (pow_eq_one_iff_of_nonneg hd0.le (by norm_num)).1 h6, inv_one, one_smul]

end IsCrossProductForm

/-! ### The Lie algebra of the group of a cross product, and curvature tensors -/

/-- The `4`-form `∑ₘ φᵢⱼₘ φₖₗₘ - δᵢₖ δⱼₗ + δᵢₗ δⱼₖ` of a cross product. -/
def crossDual (c : ι → ι → ι → ℝ) (i j k l : ι) : ℝ :=
  ∑ m, c i j m * c k l m - (if i = k then 1 else 0) * (if j = l then 1 else 0) +
    (if i = l then 1 else 0) * (if j = k then 1 else 0)

namespace IsCrossProductForm

/-- The `4`-form is antisymmetric in the first two places. -/
theorem crossDual_swap_left (h : IsCrossProductForm c) (i j k l : ι) :
    crossDual c j i k l = -crossDual c i j k l := by
  simp only [crossDual, h.swap_left i j, neg_mul, sum_neg_distrib]
  ring

/-- The `4`-form is antisymmetric in the last two places. -/
theorem crossDual_swap_right (h : IsCrossProductForm c) (i j k l : ι) :
    crossDual c i j l k = -crossDual c i j k l := by
  simp only [crossDual, h.swap_left k l, mul_neg, sum_neg_distrib]
  ring

/-- The `4`-form is antisymmetric in the second and the fourth place, by the identity of the cross
product. So it is antisymmetric in all places. -/
theorem crossDual_swap (h : IsCrossProductForm c) (i j k l : ι) :
    crossDual c i l k j = -crossDual c i j k l := by
  have h1 := h.cross i j k l
  rw [sum_add_distrib] at h1
  simp only [crossDual, @eq_comm _ l k, @eq_comm _ l j, @eq_comm _ j k] at h1 ⊢
  linarith

/-- D1a. The cyclic symmetry of the `4`-form. -/
theorem crossDual_cyclic (h : IsCrossProductForm c) (a d k m : ι) :
    crossDual c k d m a = crossDual c a k m d := by
  rw [h.crossDual_swap k a m d, h.crossDual_swap_left a k m d, neg_neg]

/-- D1b. `∑ᵇ φ_dbc φ_abm` in terms of the `4`-form. -/
theorem sum_mul (h : IsCrossProductForm c) (a k d m : ι) :
    ∑ b, c d b k * c a b m = (if k = m then 1 else 0) * (if d = a then 1 else 0) -
      (if k = a then 1 else 0) * (if d = m then 1 else 0) + crossDual c k d m a := by
  have h1 : ∀ b, c d b k * c a b m = c k d b * c m a b := fun b => by
    rw [h.swap_right d k b, h.swap_left k d b, h.swap_right a m b, h.swap_left m a b]
    ring
  simp only [crossDual, h1]
  ring

/-- `∑ₐᵦ φₐᵦₖ φₐᵦₗ = (n - 1) δₖₗ`. -/
theorem sum_sum_mul (h : IsCrossProductForm c) (k m : ι) :
    ∑ a, ∑ b, c a b k * c a b m = (Fintype.card ι - 1) * if k = m then 1 else 0 := by
  have h1 : ∀ a, ∑ b, c a b k * c a b m =
      (if k = m then 1 else 0) - (if k = a then 1 else 0) * (if a = m then 1 else 0) := fun a => by
    have h2 := h.cross a k a m
    rw [sum_add_distrib] at h2
    have h3 : ∀ b, c a b k * c a b m = c a k b * c a m b := fun b => by
      rw [h.swap_right a k b, h.swap_right a m b]
      ring
    have h4 : ∑ b, c a m b * c a k b = ∑ b, c a k b * c a m b :=
      sum_congr rfl fun b _ => mul_comm _ _
    simp only [h3]
    simp only [h4, ite_true, @eq_comm _ a k] at h2
    linarith
  simp only [h1, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  ring

/-- D1c. An element `B` of the Lie algebra of the group of the cross product satisfies
`(n - 3) B = - 2 B ⌟ ψ`. -/
theorem mul_eq_of_mem_lie (h : IsCrossProductForm c) {B : ι → ι → ℝ} (h1 : ∀ i j, B j i = -B i j)
    (hB : ∀ i j k, ∑ d, (B i d * c d j k + B j d * c i d k + B k d * c i j d) = 0) (k m : ι) :
    (Fintype.card ι - 3) * B k m = -(2 * ∑ a, ∑ d, B a d * crossDual c k d m a) := by
  have h0 : ∀ a, B a a = 0 := fun a => by linarith [h1 a a]
  have e1 : ∑ a, ∑ b, c a b m * ∑ d, (B a d * c d b k + B b d * c a d k + B k d * c a b d) = 0 :=
    sum_eq_zero fun a _ => sum_eq_zero fun b _ => by rw [hB, mul_zero]
  -- the three terms
  have t1 : ∑ a, ∑ b, c a b m * ∑ d, B a d * c d b k =
      -B k m + ∑ a, ∑ d, B a d * crossDual c k d m a := by
    calc _ = ∑ a, ∑ d, B a d * ∑ b, c d b k * c a b m := by
          refine sum_congr rfl fun a _ => ?_
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun d _ => sum_congr rfl fun b _ => by ring
      _ = ∑ a, ∑ d, (B a d * ((if k = m then 1 else 0) * (if d = a then 1 else 0)) -
            B a d * ((if k = a then 1 else 0) * (if d = m then 1 else 0)) +
              B a d * crossDual c k d m a) :=
          sum_congr rfl fun a _ => sum_congr rfl fun d _ => by rw [h.sum_mul]; ring
      _ = _ := by
          simp only [sum_add_distrib, sum_sub_distrib]
          have f1 : ∑ a, ∑ d, B a d * ((if k = m then 1 else 0) * (if d = a then (1 : ℝ) else 0)) =
              0 := by simp [h0]
          have f2 : ∑ a, ∑ d, B a d * ((if k = a then (1 : ℝ) else 0) * (if d = m then 1 else 0)) =
              B k m := by
            rw [sum_eq_single k, sum_eq_single m] <;> simp +contextual [eq_comm]
          rw [f1, f2]
          ring
  have t2 : ∑ a, ∑ b, c a b m * ∑ d, B b d * c a d k =
      ∑ a, ∑ b, c a b m * ∑ d, B a d * c d b k := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [h.swap_left a b m, mul_sum, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [h.swap_left d b k]
    ring
  have t3 : ∑ a, ∑ b, c a b m * ∑ d, B k d * c a b d = (Fintype.card ι - 1) * B k m := by
    calc _ = ∑ d, B k d * ∑ a, ∑ b, c a b d * c a b m := by
          simp only [mul_sum]
          rw [show (∑ d, ∑ a, ∑ b, B k d * (c a b d * c a b m)) =
            ∑ a, ∑ d, ∑ b, B k d * (c a b d * c a b m) from sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun d _ => sum_congr rfl fun b _ => by ring
      _ = _ := by
          simp only [h.sum_sum_mul]
          simp [mul_comm]
  simp only [sum_add_distrib, mul_add] at e1
  rw [t2, t1, t3] at e1
  linarith

end IsCrossProductForm

omit [DecidableEq ι] in
/-- A sum over a cyclic function times a function whose cyclic sums vanish. -/
theorem sum_mul_eq_zero_of_cyclic {f T : ι → ι → ι → ℝ}
    (hf : ∀ a d k, f a d k + f d k a + f k a d = 0) (hT : ∀ a d k, T a d k = T d k a) :
    ∑ a, ∑ d, ∑ k, f a d k * T a d k = 0 := by
  have h (g : ι → ι → ι → ℝ) :
      ∑ a, ∑ d, ∑ k, g d k a = ∑ a, ∑ d, ∑ k, g a d k := by
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_comm
  have h1 := h fun a d k => f a d k * T a d k
  have h2 := h fun a d k => f d k a * T d k a
  have h3 : ∑ a, ∑ d, ∑ k, (f a d k * T a d k + f d k a * T d k a + f k a d * T k a d) = 0 :=
    sum_eq_zero fun a _ => sum_eq_zero fun d _ => sum_eq_zero fun k _ => by
      rw [← hT a d k, hT k a d, ← add_mul, ← add_mul, hf, zero_mul]
  simp only [sum_add_distrib] at h3
  linarith

/-- **A curvature tensor with values in the Lie algebra of the group of a cross product is
Ricci-flat**, except in dimension `3`. In dimension `7` the group is `G₂`. -/
theorem IsCrossProductForm.sum_eq_zero (h : IsCrossProductForm c) (hn : Fintype.card ι ≠ 3)
    {R : ι → ι → ι → ι → ℝ} (h1 : ∀ i j k l, R j i k l = -R i j k l)
    (h2 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (h3 : ∀ k l a b e, ∑ d, (R a d k l * c d b e + R b d k l * c a d e +
      R e d k l * c a b d) = 0) (m l : ι) : ∑ k, R k m k l = 0 := by
  have e1 : (Fintype.card ι - 3 : ℝ) * ∑ k, R k m k l =
      -(2 * ∑ k, ∑ a, ∑ d, R a d k l * crossDual c k d m a) := by
    rw [mul_sum, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun k _ => h.mul_eq_of_mem_lie (fun i j => h1 i j k l) (h3 k l) k m
  have e2 : ∑ k, ∑ a, ∑ d, R a d k l * crossDual c k d m a =
      ∑ a, ∑ d, ∑ k, R a d k l * crossDual c k d m a := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  rw [e2, sum_mul_eq_zero_of_cyclic (f := fun a d k => R a d k l)
    (T := fun a d k => crossDual c k d m a) (fun a d k => h2 a d k l)
    fun a d k => h.crossDual_cyclic a d k m, mul_zero, neg_zero] at e1
  exact (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 (by exact_mod_cast hn))

/-! ### Examples -/

/-- The coefficients of the determinant in dimension `3`. -/
def threeCoeff (i j k : Fin 3) : ℤ :=
  if j = i + 1 ∧ k = i + 2 then 1 else if j = i + 2 ∧ k = i + 1 then -1 else 0

theorem isCrossProductForm_three : IsCrossProductForm fun i j k => (threeCoeff i j k : ℝ) where
  swap_left i j k := by
    have h : ∀ i j k, threeCoeff j i k = -threeCoeff i j k := by decide
    exact_mod_cast h i j k
  swap_right i j k := by
    have h : ∀ i j k, threeCoeff i k j = -threeCoeff i j k := by decide
    exact_mod_cast h i j k
  cross i j k l := by
    have h : ∀ i j k l, ∑ m, (threeCoeff i j m * threeCoeff k l m +
        threeCoeff i l m * threeCoeff k j m) =
          2 * (if i = k then 1 else 0) * (if j = l then 1 else 0)
            - (if i = j then 1 else 0) * (if k = l then 1 else 0)
            - (if i = l then 1 else 0) * (if k = j then 1 else 0) := by decide +kernel
    have h1 := congrArg (Int.cast : ℤ → ℝ) (h i j k l)
    push_cast at h1
    exact h1

/-- In dimension `3` the product is the cross product of Mathlib. -/
theorem crossMatrix_three_mulVec (u v : Fin 3 → ℝ) :
    crossMatrix (fun i j k => (threeCoeff i j k : ℝ)) u *ᵥ v = u ⨯₃ v := by
  ext i
  fin_cases i <;> simp [crossMatrix, mulVec, dotProduct, Fin.sum_univ_three, threeCoeff,
    cross_apply] <;> ring

/-- The coefficients of the `3`-form with `e_i × e_{i+1} = e_{i+3}`, indices modulo `7`. -/
def sevenCoeff (i j k : Fin 7) : ℤ :=
  if (j - i, k - i) ∈ [((1 : Fin 7), (3 : Fin 7)), (2, 6), (4, 5)] then 1
  else if (j - i, k - i) ∈ [((3 : Fin 7), (1 : Fin 7)), (6, 2), (5, 4)] then -1 else 0

theorem isCrossProductForm_seven : IsCrossProductForm fun i j k => (sevenCoeff i j k : ℝ) where
  swap_left i j k := by
    have h : ∀ i j k, sevenCoeff j i k = -sevenCoeff i j k := by decide +kernel
    exact_mod_cast h i j k
  swap_right i j k := by
    have h : ∀ i j k, sevenCoeff i k j = -sevenCoeff i j k := by decide +kernel
    exact_mod_cast h i j k
  cross i j k l := by
    have h : ∀ i j k l, ∑ m, (sevenCoeff i j m * sevenCoeff k l m +
        sevenCoeff i l m * sevenCoeff k j m) =
          2 * (if i = k then 1 else 0) * (if j = l then 1 else 0)
            - (if i = j then 1 else 0) * (if k = l then 1 else 0)
            - (if i = l then 1 else 0) * (if k = j then 1 else 0) := by decide +kernel
    have h1 := congrArg (Int.cast : ℤ → ℝ) (h i j k l)
    push_cast at h1
    exact h1

/-- The cyclic permutation of the coordinates preserves the form in dimension `7`. -/
example : ((Equiv.Perm.permMatrix ℝ (Equiv.addRight (1 : Fin 7)))ᵀ *
    Equiv.Perm.permMatrix ℝ (Equiv.addRight (1 : Fin 7)) : Matrix (Fin 7) (Fin 7) ℝ) = 1 := by
  refine isCrossProductForm_seven.transpose_mul_self_eq_one (Fintype.card_fin 7) fun u v w => ?_
  have h1 (x : Fin 7 → ℝ) (i : Fin 7) :
      (Equiv.Perm.permMatrix ℝ (Equiv.addRight (1 : Fin 7)) *ᵥ x) i = x (i + 1) := by
    rw [permMatrix_mulVec]
    rfl
  have h2 (i j k : Fin 7) : sevenCoeff (i + 1) (j + 1) (k + 1) = sevenCoeff i j k := by
    simp [sevenCoeff]
  have h3 (f : Fin 7 → ℝ) : ∑ i, f (i + 1) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 7)) f
  rw [← sum_eq_crossMatrix, ← sum_eq_crossMatrix]
  let G (i j k : Fin 7) : ℝ := sevenCoeff i j k * (u i * v j * w k)
  calc _ = ∑ i, ∑ j, ∑ k, G (i + 1) (j + 1) (k + 1) := by simp only [G, h1, h2]
    _ = ∑ i, ∑ j, ∑ k, G i (j + 1) (k + 1) := h3 fun i => ∑ j, ∑ k, G i (j + 1) (k + 1)
    _ = ∑ i, ∑ j, ∑ k, G i j (k + 1) := sum_congr rfl fun i _ => h3 fun j => ∑ k, G i j (k + 1)
    _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ => h3 fun k => G i j k

/-- The coefficients of the form `x_a y_b - x_b y_a`. -/
def planeForm (a b i j : Fin 7) : ℤ :=
  (if a = i ∧ b = j then 1 else 0) - (if a = j ∧ b = i then 1 else 0)

/-- An element of the Lie algebra of the group of `sevenCoeff`. -/
def sevenLie₁ (i j : Fin 7) : ℤ := planeForm 2 4 i j - planeForm 5 6 i j

/-- A second element of the Lie algebra of the group of `sevenCoeff`. -/
def sevenLie₂ (i j : Fin 7) : ℤ := planeForm 2 5 i j + planeForm 4 6 i j

/-- A curvature tensor with values in the Lie algebra of the group of `sevenCoeff`. -/
def sevenCurvature (i j k l : Fin 7) : ℤ :=
  sevenLie₁ i j * sevenLie₁ k l - sevenLie₂ i j * sevenLie₂ k l

/-- The tensor `sevenCurvature` is not `0` and satisfies the hypotheses of
`IsCrossProductForm.sum_eq_zero`. -/
example : sevenCurvature 2 4 2 4 = 1 ∧
    ∀ m l, ∑ k, (sevenCurvature k m k l : ℝ) = 0 := by
  refine ⟨by decide +kernel, isCrossProductForm_seven.sum_eq_zero (by simp)
    (R := fun i j k l => (sevenCurvature i j k l : ℝ)) (fun i j k l => ?_) (fun i j k l => ?_)
    fun k l a b e => ?_⟩
  · have h : ∀ i j k l, sevenCurvature j i k l = -sevenCurvature i j k l := by decide +kernel
    exact_mod_cast h i j k l
  · have h : ∀ i j k l, sevenCurvature i j k l + sevenCurvature j k i l +
        sevenCurvature k i j l = 0 := by decide +kernel
    exact_mod_cast h i j k l
  · have h₁ : ∀ a b e, ∑ d, (sevenLie₁ a d * sevenCoeff d b e + sevenLie₁ b d * sevenCoeff a d e +
        sevenLie₁ e d * sevenCoeff a b d) = 0 := by decide +kernel
    have h₂ : ∀ a b e, ∑ d, (sevenLie₂ a d * sevenCoeff d b e + sevenLie₂ b d * sevenCoeff a d e +
        sevenLie₂ e d * sevenCoeff a b d) = 0 := by decide +kernel
    have h : ∑ d, (sevenCurvature a d k l * sevenCoeff d b e +
        sevenCurvature b d k l * sevenCoeff a d e + sevenCurvature e d k l * sevenCoeff a b d) =
          0 := by
      calc _ = sevenLie₁ k l * ∑ d, (sevenLie₁ a d * sevenCoeff d b e +
              sevenLie₁ b d * sevenCoeff a d e + sevenLie₁ e d * sevenCoeff a b d) -
            sevenLie₂ k l * ∑ d, (sevenLie₂ a d * sevenCoeff d b e +
              sevenLie₂ b d * sevenCoeff a d e + sevenLie₂ e d * sevenCoeff a b d) := by
            rw [mul_sum, mul_sum, ← sum_sub_distrib]
            exact sum_congr rfl fun d _ => by simp only [sevenCurvature]; ring
        _ = 0 := by rw [h₁, h₂, mul_zero, mul_zero, sub_zero]
    exact_mod_cast h

end
