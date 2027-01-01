/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lie.BergerSpace

/-!
# The Casimir operator of the irreducible `so(3)` on `so(5)`

The Casimir operators are written with commutators and the Frobenius norm: `∑ₐ |[Lₐ, X]|²` is the
value of the quadratic form of the Casimir operator at the skew matrix `X`.

## Main statements

* `Matrix.symSqDeriv_explicit`: the matrices of the irreducible representation of `so(3)`.
* `Matrix.sum_norm_commutator_symSqDeriv`: on the skew `5 × 5` matrices the sum over the three
  standard generators `L_a` is `12 |X|² - ∑ₐ tr(L_aᵀ X)²`.
* `Matrix.sum_norm_commutator_skewUnit`: the sum over the matrices `E_ij - E_ji` is `12 |X|²`.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace Matrix

/-- The matrices of the irreducible representation of `so(3)`. -/
theorem symSqDeriv_explicit (a b c : ℝ) :
    symSqDeriv !![0, -c, b; c, 0, -a; -b, a, 0] =
      !![0, 0, -(2 * c), b, a; 0, 0, 0, √3 * b, -(√3 * a); 2 * c, 0, 0, -a, b;
        -b, -(√3 * b), a, 0, -c; -a, √3 * a, -b, c, 0] := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have n2 : √2 ≠ (0 : ℝ) := by positivity
  have n3 : √3 ≠ (0 : ℝ) := by positivity
  have e2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have e3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hT : (!![0, -c, b; c, 0, -a; -b, a, 0])ᵀ = !![0, c, -b; -c, 0, a; b, -a, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  ext i j
  simp only [symSqDeriv_apply, hT, symBasis, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    trace_smul, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [symBasisInt, symNorm, Matrix.trace_fin_three, h6] <;>
    field_simp <;> rw [e2] <;> (try rw [e3]) <;> ring

/-- A skew `5 × 5` matrix by its entries. -/
theorem exists_eq_of_skew {X : Matrix (Fin 5) (Fin 5) ℝ} (hX : Xᵀ = -X) :
    ∃ p q r s t u v w x y : ℝ, X = !![0, p, q, r, s; -p, 0, t, u, v; -q, -t, 0, w, x;
      -r, -u, -w, 0, y; -s, -v, -x, -y, 0] := by
  have h1 : ∀ i j, X j i = -X i j := fun i j => congrFun (congrFun hX i) j
  have h2 : ∀ i, X i i = 0 := fun i => by linarith [h1 i i]
  refine ⟨X 0 1, X 0 2, X 0 3, X 0 4, X 1 2, X 1 3, X 1 4, X 2 3, X 2 4, X 3 4, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact h2 _ | rfl | exact h1 _ _

/-- **The Casimir operator of the irreducible `so(3)` on `so(5)`.** -/
theorem sum_norm_commutator_symSqDeriv {X : Matrix (Fin 5) (Fin 5) ℝ} (hX : Xᵀ = -X) :
    (let L : Fin 3 → Matrix (Fin 5) (Fin 5) ℝ := ![symSqDeriv !![0, 0, 0; 0, 0, -1; 0, 1, 0],
        symSqDeriv !![0, 0, 1; 0, 0, 0; -1, 0, 0], symSqDeriv !![0, -1, 0; 1, 0, 0; 0, 0, 0]]
      ∑ a, ‖L a * X - X * L a‖ ^ 2 = 12 * ‖X‖ ^ 2 - ∑ a, ((L a)ᵀ * X).trace ^ 2) := by
  have e1 := symSqDeriv_explicit 1 0 0
  have e2 := symSqDeriv_explicit 0 1 0
  have e3 := symSqDeriv_explicit 0 0 1
  simp only [neg_zero, mul_zero, mul_one] at e1 e2 e3
  obtain ⟨p, q, r, s, t, u, v, w, x, y, rfl⟩ := exists_eq_of_skew hX
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h4 : √3 ^ 4 = (9 : ℝ) := by rw [show 4 = 2 * 2 from rfl, pow_mul, h3]; norm_num
  simp only [e1, e2, e3, Fin.sum_univ_three, norm_sq_eq_sum, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  simp [Fin.sum_univ_succ, Matrix.mul_apply, Matrix.trace]
  ring_nf
  simp only [h3]
  ring

/-- The matrix `E_ij - E_ji`. -/
def skewUnit (i j : Fin 5) : Matrix (Fin 5) (Fin 5) ℝ := single i j 1 - single j i 1

/-- The square of the norm of a commutator with `E_ij - E_ji`. -/
theorem sum_norm_commutator_skewUnit {X : Matrix (Fin 5) (Fin 5) ℝ} (hX : Xᵀ = -X) :
    ∑ i, ∑ j, ‖skewUnit i j * X - X * skewUnit i j‖ ^ 2 = 12 * ‖X‖ ^ 2 := by
  obtain ⟨p, q, r, s, t, u, v, w, x, y, rfl⟩ := exists_eq_of_skew hX
  simp only [norm_sq_eq_sum, skewUnit, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply]
  simp [Fin.sum_univ_five, Matrix.single_apply, Matrix.mul_apply]
  ring

end Matrix
