/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.LinearCombination

/-!
# The Cayley transform of a skew-symmetric matrix

The Cayley transform of a square matrix `A` is `(1 + A) (1 - A)⁻¹`. If `A` is skew-symmetric and
`1 - A` is invertible, it is an orthogonal matrix of determinant 1. So, over an
infinite field with `2 ≠ 0`, a skew-symmetric matrix `≠ 0` that commutes with a set of matrices
gives infinitely many orthogonal matrices that commute with it.

## Main definitions

* `Matrix.cayley A`.

## Main statements

* `Matrix.cayley_mem_specialOrthogonalGroup`.
* `Matrix.commute_cayley`: what commutes with `A` commutes with its Cayley transform.
* `Matrix.injOn_cayley`: `A` is determined by its Cayley transform.
* `Matrix.finite_setOf_det_one_add_smul_eq_zero`: `1 + t A` is invertible for all but finitely many
  numbers `t`.
-/

open Polynomial

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- `1 + t A` is invertible for all but finitely many `t`. -/
theorem finite_setOf_det_one_add_smul_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix n n R) : {t : R | (1 + t • A).det = 0}.Finite := by
  let p : R[X] := (1 + (X : R[X]) • A.map C).det
  have hp : ∀ t, p.eval t = (1 + t • A).det := fun t => by
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij, mul_comm t]
  have h0 : p ≠ 0 := fun h => by
    have := hp 0
    rw [h, zero_smul, add_zero, det_one, eval_zero] at this
    exact zero_ne_one this
  exact (finite_setOfPred_isRoot h0).subset fun t ht => (hp t).trans ht

/-- The Cayley transform `(1 + A) (1 - A)⁻¹`. -/
noncomputable def cayley (A : Matrix n n K) : Matrix n n K := (1 + A) * (1 - A)⁻¹

@[simp] theorem cayley_zero : cayley (0 : Matrix n n K) = 1 := by simp [cayley]

theorem cayley_mul {A : Matrix n n K} (h : (1 - A).det ≠ 0) : cayley A * (1 - A) = 1 + A := by
  rw [cayley, mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), mul_one]

theorem det_cayley {A : Matrix n n K} (hA : Aᵀ = -A) (h : (1 - A).det ≠ 0) :
    (cayley A).det = 1 := by
  have h1 : (1 + A).det = (1 - A).det := by
    rw [← det_transpose, transpose_add, hA, transpose_one, sub_eq_add_neg]
  have h2 := congrArg det (cayley_mul h)
  rw [det_mul, h1] at h2
  exact mul_eq_right₀ h |>.mp h2

theorem transpose_cayley_mul_cayley {A : Matrix n n K} (hA : Aᵀ = -A) (h : (1 - A).det ≠ 0) :
    (cayley A)ᵀ * cayley A = 1 := by
  have hu := isUnit_iff_ne_zero.mpr h
  have ht : (1 - A)ᵀ = 1 + A := by rw [transpose_sub, hA, transpose_one, sub_neg_eq_add]
  have ht' : (1 + A)ᵀ = 1 - A := by rw [← ht, transpose_transpose]
  have h1 : (1 + A) * (cayley A)ᵀ = 1 - A := by
    have h2 := congrArg transpose (cayley_mul h)
    rwa [transpose_mul, ht, ht'] at h2
  have hu' : IsUnit (1 + A).det := by rw [← ht, det_transpose]; exact hu
  have h3 : (1 + A) * ((cayley A)ᵀ * cayley A) * (1 - A) = (1 + A) * 1 * (1 - A) := by
    rw [← mul_assoc, h1, mul_assoc, cayley_mul h, mul_one]
    noncomm_ring
  exact ((isUnit_iff_isUnit_det _).mpr hu').mul_left_cancel
    (((isUnit_iff_isUnit_det _).mpr hu).mul_right_cancel h3)

/-- The Cayley transform of a skew-symmetric matrix is a rotation. -/
theorem cayley_mem_specialOrthogonalGroup {A : Matrix n n K} (hA : Aᵀ = -A)
    (h : (1 - A).det ≠ 0) : cayley A ∈ specialOrthogonalGroup n K :=
  mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff' n K).mpr (transpose_cayley_mul_cayley hA h), det_cayley hA h⟩

/-- What commutes with `A` commutes with its Cayley transform. -/
theorem commute_cayley {A M : Matrix n n K} (hA : Commute A M) (h : (1 - A).det ≠ 0) :
    Commute (cayley A) M := by
  have hv := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  refine hv.mul_right_cancel ?_
  have h1 : M * (1 - A) = (1 - A) * M := by rw [mul_sub, sub_mul, mul_one, one_mul, hA.eq]
  rw [mul_assoc, h1, ← mul_assoc, cayley_mul h, mul_assoc, cayley_mul h, add_mul, mul_add,
    one_mul, mul_one, hA.eq]

/-- A matrix is determined by its Cayley transform. -/
theorem injOn_cayley [NeZero (2 : K)] : Set.InjOn cayley {A : Matrix n n K | (1 - A).det ≠ 0} := by
  intro A hA B hB hAB
  have h1 : ∀ {M : Matrix n n K}, (1 - M).det ≠ 0 → (cayley M + 1) * M = cayley M - 1 :=
    fun {M} hM => by
      have h2 := cayley_mul hM
      rw [mul_sub, mul_one] at h2
      rw [add_mul, one_mul]
      linear_combination (norm := abel) -h2
  have h2 : (cayley A + 1) * (1 - A) = (2 : K) • 1 := by
    rw [mul_sub, mul_one, h1 hA, two_smul]; abel
  have hu : IsUnit (cayley A + 1) := by
    refine (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h0 => ?_)
    have h3 := congrArg det h2
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at h3
    exact pow_ne_zero _ two_ne_zero h3.symm
  refine hu.mul_left_cancel ?_
  rw [h1 hA, hAB, h1 hB]

/-- The rotation with `cos = (1 - t²) / (1 + t²)` and `sin = 2 t / (1 + t²)`. -/
example (t : ℚ) : cayley !![0, -t; t, 0] =
    !![(1 - t ^ 2) / (1 + t ^ 2), -(2 * t) / (1 + t ^ 2);
      2 * t / (1 + t ^ 2), (1 - t ^ 2) / (1 + t ^ 2)] := by
  have h : (1 + t ^ 2) ≠ 0 := by positivity
  have hd : (1 - !![0, -t; t, 0] : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by
    rw [det_fin_two]; simpa [pow_two] using h
  refine ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)).mul_right_cancel ?_
  rw [cayley_mul hd, one_fin_two, ← sub_eq_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

end Matrix
