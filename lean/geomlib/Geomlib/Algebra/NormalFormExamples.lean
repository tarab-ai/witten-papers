/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.NormalForm

/-!
# The normal form for a sum of two representations of `sl₂`

For the `2 × 2` matrices with the weights `-1, 1`, see `LefschetzGrading.matrixTwo`, all elements
are sums of elements of the weights `-2, 0, 2`. Here we take the `3 × 3` matrices with the weights
`-1, 1, 0`, the endomorphisms of the sum of the representation of dimension two and the trivial one.
Then there are also elements of the weights `±1`. The element `e + E₃₁` has a component of weight
`1`, so it is not normal; its normal form is `e`, by the unit `1 + E₃₂`.

## Main results

* `LefschetzGrading.matrixThree`: the Lefschetz grading.
* `LefschetzGrading.not_isNormal_matrixThree`: `e + E₃₁` is not normal.
* `LefschetzGrading.isNormal_conj_matrixThree_iff`: the only unit `u`, with `u - 1` of negative
  weights, that brings `e + E₃₁` into normal form is `1 + E₃₂`.
* `LefschetzGrading.conj_matrixThree`: the normal form is `e`.
-/

open Finset

namespace LefschetzGrading

private theorem vec_zero : (![0, 0, 0] : Fin 3 → ℚ) = 0 := by decide

private theorem matrix_zero : (Matrix.of ![0, 0, 0] : Matrix (Fin 3) (Fin 3) ℚ) = 0 := by decide

attribute [local simp] vec_zero matrix_zero

/-- The Lefschetz grading of the `3 × 3` matrices over `ℚ` in which the three basis vectors have the
weights `-1, 1, 0`, and `e` maps the first one to the second one. -/
def matrixThree : LefschetzGrading (Matrix (Fin 3) (Fin 3) ℚ) where
  π i := if i = -1 then !![1, 0, 0; 0, 0, 0; 0, 0, 0] else
    if i = 1 then !![0, 0, 0; 0, 1, 0; 0, 0, 0] else
    if i = 0 then !![0, 0, 0; 0, 0, 0; 0, 0, 1] else 0
  d := 1
  e := !![0, 0, 0; 1, 0, 0; 0, 0, 0]
  g m := if m = 0 then !![0, 0, 0; 0, 0, 0; 0, 0, 1] else
    if m = 1 then !![0, 1, 0; 0, 0, 0; 0, 0, 0] else 0
  π_mul_self i := by split_ifs <;> simp
  π_mul_of_ne {i j} hij := by split_ifs <;> first | omega | simp
  sum_π := by
    have : Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
    rw [this]
    simp [Matrix.one_fin_three]
  e_mul_π i := by split_ifs <;> first | omega | simp
  g_mul_pow m := by
    match m with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [ite_eq_right (by lia), ite_eq_right (by lia), ite_eq_right (by lia),
        ite_eq_right (by lia), ite_eq_right (by lia), zero_mul]
  pow_mul_g m := by
    match m with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [ite_eq_right (by lia), ite_eq_right (by lia), ite_eq_right (by lia),
        ite_eq_right (by lia), ite_eq_right (by lia), mul_zero]
  π_mul_g m := by
    match m with
    | 0 => simp
    | 1 => simp
    | m + 2 => simp
  g_mul_π m := by
    match m with
    | 0 => simp
    | 1 => simp
    | m + 2 => simp

theorem f_matrixThree : matrixThree.f = !![0, 1, 0; 0, 0, 0; 0, 0, 0] := by
  simp [f, matrixThree, sum_range_succ]

theorem wt_matrixThree (w : ℤ) (a : Matrix (Fin 3) (Fin 3) ℚ) :
    matrixThree.wt w a = matrixThree.π (-1 + w) * a * matrixThree.π (-1) +
      matrixThree.π w * a * matrixThree.π 0 + matrixThree.π (1 + w) * a * matrixThree.π 1 := by
  have : Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [wt_apply, show matrixThree.d = 1 from rfl, this]
  simp [add_assoc]

theorem isPerturbation_matrixThree :
    matrixThree.IsPerturbation !![0, 0, 0; 1, 0, 0; 1, 0, 0] := by
  refine ⟨?_, fun w hw => matrixThree.wt_eq_zero (lt_abs.2 (Or.inl hw)) _⟩
  rw [wt_matrixThree]
  simp [matrixThree]

/-- The element `e + E₃₁` is not normal. -/
theorem not_isNormal_matrixThree : ¬ matrixThree.IsNormal !![0, 0, 0; 1, 0, 0; 1, 0, 0] := by
  rw [isNormal_iff_commute isPerturbation_matrixThree, f_matrixThree]
  intro h
  have := congrFun (congrFun h.eq 2) 1
  simp [matrixThree] at this

theorem isNormal_e_matrixThree : matrixThree.IsNormal matrixThree.e := by
  rw [isNormal_iff_commute isPerturbation_e, sub_self]
  exact Commute.zero_right _

/-- The unit `1 + E₃₂`. -/
private def unitThree : (Matrix (Fin 3) (Fin 3) ℚ)ˣ where
  val := !![1, 0, 0; 0, 1, 0; 0, 1, 1]
  inv := !![1, 0, 0; 0, 1, 0; 0, -1, 1]
  val_inv := by simp [Matrix.one_fin_three]
  inv_val := by simp [Matrix.one_fin_three]

/-- The normal form of `e + E₃₁` is `e`: this is `u⁻¹ (e + E₃₁) u = e` for `u = 1 + E₃₂`. -/
theorem conj_matrixThree : (!![1, 0, 0; 0, 1, 0; 0, -1, 1] * !![0, 0, 0; 1, 0, 0; 1, 0, 0] *
    !![1, 0, 0; 0, 1, 0; 0, 1, 1] : Matrix (Fin 3) (Fin 3) ℚ) = matrixThree.e := by
  simp [matrixThree]

/-- The unit that brings `e + E₃₁` into normal form is `1 + E₃₂`. -/
theorem isNormal_conj_matrixThree_iff (u : (Matrix (Fin 3) (Fin 3) ℚ)ˣ) :
    (matrixThree.WeightsLE (-1) (u - 1 : Matrix (Fin 3) (Fin 3) ℚ) ∧
      matrixThree.IsNormal (u⁻¹.val * !![0, 0, 0; 1, 0, 0; 1, 0, 0] * u.val)) ↔
    (u : Matrix (Fin 3) (Fin 3) ℚ) = !![1, 0, 0; 0, 1, 0; 0, 1, 1] := by
  have h1 : matrixThree.WeightsLE (-1) ((unitThree : Matrix (Fin 3) (Fin 3) ℚ) - 1) := by
    have h : (unitThree : Matrix (Fin 3) (Fin 3) ℚ) - 1 = !![0, 0, 0; 0, 0, 0; 0, 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [unitThree]
    rw [h]
    refine HasWeight.weightsLE ((matrixThree.hasWeight_iff).2 ?_)
    rw [wt_matrixThree]
    simp [matrixThree]
  have h2 : unitThree⁻¹.val * !![0, 0, 0; 1, 0, 0; 1, 0, 0] * unitThree.val = matrixThree.e :=
    conj_matrixThree
  have h3 : matrixThree.WeightsLE (-1) ((unitThree : Matrix (Fin 3) (Fin 3) ℚ) - 1) ∧
      matrixThree.IsNormal (unitThree⁻¹.val * !![0, 0, 0; 1, 0, 0; 1, 0, 0] * unitThree.val) :=
    ⟨h1, h2 ▸ isNormal_e_matrixThree⟩
  constructor
  · exact fun hu => congrArg Units.val
      ((existsUnique_isNormal isPerturbation_matrixThree).unique hu h3)
  · intro hu
    obtain rfl : u = unitThree := Units.ext hu
    exact h3

end LefschetzGrading
