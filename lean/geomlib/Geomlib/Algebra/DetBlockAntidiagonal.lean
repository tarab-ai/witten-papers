/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The determinant of an antidiagonal block matrix

* `Matrix.det_fromBlocks_zero_one_one_zero`: the determinant of the exchange of two spaces of the
  dimension `n` is `(-1) ^ n`.
* `Matrix.det_fromBlocks_zero₁₁_zero₂₂`: the determinant of the matrix with the blocks `0, P, Q, 0`
  of size `n` is `(-1) ^ n * det (P * Q)`.
-/

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The determinant of the matrix that exchanges two spaces of the same dimension. -/
theorem det_fromBlocks_zero_one_one_zero :
    (fromBlocks 0 1 1 0 : Matrix (n ⊕ n) (n ⊕ n) R).det = (-1) ^ Fintype.card n := by
  have h1 : (fromBlocks 1 1 0 1 : Matrix (n ⊕ n) (n ⊕ n) R) *
      (fromBlocks 0 1 1 0 : Matrix (n ⊕ n) (n ⊕ n) R) = fromBlocks 1 1 1 0 := by
    rw [fromBlocks_multiply]; simp
  have h2 := congrArg det h1
  rwa [det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, one_mul, det_fromBlocks_one₁₁,
    Matrix.one_mul, zero_sub, det_neg, det_one, mul_one] at h2

/-- The determinant of an antidiagonal block matrix. -/
theorem det_fromBlocks_zero₁₁_zero₂₂ (P Q : Matrix n n R) :
    (fromBlocks 0 P Q 0).det = (-1) ^ Fintype.card n * (P * Q).det := by
  have h1 : fromBlocks 0 P Q 0 =
      fromBlocks P 0 0 Q * (fromBlocks 0 1 1 0 : Matrix (n ⊕ n) (n ⊕ n) R) := by
    rw [fromBlocks_multiply]; simp
  rw [h1, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero_one_one_zero, det_mul, mul_comm]

/-- An example: the matrix with the rows `(0, 2)` and `(3, 0)` has the determinant `-6`. -/
example : (fromBlocks 0 !![2] !![3] 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ).det = -6 := by
  rw [det_fromBlocks_zero₁₁_zero₂₂]; decide

end Matrix
