/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Traces that vanish by symmetry

* `trace_comp_of_symm_of_skew`: the trace of the product of a symmetric and a skew map of a real
  Euclidean space is `0`.
* `trace_of_skew`: the trace of a skew map is `0`.
* `LinearMap.trace_comp_eq_zero_of_anticomm`: if a map `B` with `B² = -1` anticommutes with `J` and
  commutes with `A`, then the trace of `J A` is `0`.
-/

open Finset
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

/-- The trace of a product of a symmetric and a skew map is `0`. -/
theorem trace_comp_of_symm_of_skew {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P A : E →L[ℝ] E} (hP : adjoint P = P) (hA : adjoint A = -A) :
    LinearMap.trace ℝ E (P.toLinearMap ∘ₗ A.toLinearMap) = 0 := by
  set e := stdOrthonormalBasis ℝ E
  have h1 : LinearMap.trace ℝ E (P.toLinearMap ∘ₗ A.toLinearMap) =
      -LinearMap.trace ℝ E (A.toLinearMap ∘ₗ P.toLinearMap) := by
    rw [LinearMap.trace_eq_sum_inner _ e, LinearMap.trace_eq_sum_inner _ e, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    change ⟪e i, P (A (e i))⟫_ℝ = -⟪e i, A (P (e i))⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_left, hP, ← ContinuousLinearMap.adjoint_inner_left, hA,
      neg_apply, inner_neg_left, real_inner_comm]
  rw [LinearMap.trace_comp_comm' P.toLinearMap] at h1
  linarith

/-- The trace of a skew map is `0`. -/
theorem trace_of_skew {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hA : adjoint A = -A) :
    LinearMap.trace ℝ E A.toLinearMap = 0 := by
  have h := trace_comp_of_symm_of_skew (P := ContinuousLinearMap.id ℝ E)
    ContinuousLinearMap.adjoint_id hA
  exact h

/-- If a map `B` with `B² = -1` anticommutes with `J` and commutes with `A`, then the trace of `J A`
is `0`. -/
theorem LinearMap.trace_comp_eq_zero_of_anticomm {R V : Type*} [CommRing R] [NoZeroDivisors R]
    [CharZero R] [AddCommGroup V] [Module R V] {A B J : V →ₗ[R] V} (hB : B ∘ₗ B = -LinearMap.id)
    (hBJ : B ∘ₗ J = -(J ∘ₗ B)) (hBA : B ∘ₗ A = A ∘ₗ B) : LinearMap.trace R V (J ∘ₗ A) = 0 := by
  have h1 : LinearMap.trace R V (B ∘ₗ (J ∘ₗ A ∘ₗ B)) = LinearMap.trace R V (J ∘ₗ A) := by
    rw [← LinearMap.comp_assoc, hBJ, LinearMap.neg_comp, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc B, hBA, LinearMap.comp_assoc, hB]
    simp
  have h2 : LinearMap.trace R V (B ∘ₗ (J ∘ₗ A ∘ₗ B)) = -LinearMap.trace R V (J ∘ₗ A) := by
    rw [← Module.End.mul_eq_comp, LinearMap.trace_mul_comm, Module.End.mul_eq_comp,
      LinearMap.comp_assoc, LinearMap.comp_assoc, hB]
    simp
  exact self_eq_neg.1 (h1.symm.trans h2)

/-! ### Examples -/

/-- A map and its adjoint have the same trace. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E) :
    LinearMap.trace ℝ E (adjoint B).toLinearMap = LinearMap.trace ℝ E B.toLinearMap := by
  have h := trace_of_skew (A := adjoint B - B) (by simp)
  rwa [ContinuousLinearMap.toLinearMap_sub, map_sub, sub_eq_zero] at h

/-- The rotation of the plane by a right angle anticommutes with the reflection `diag(1, -1)`, whose
trace is therefore `0`. -/
example : LinearMap.trace ℝ (Fin 2 → ℝ) (Matrix.mulVecLin !![1, 0; 0, -1]) = 0 := by
  refine LinearMap.trace_comp_eq_zero_of_anticomm (R := ℝ) (A := LinearMap.id)
    (B := Matrix.mulVecLin !![0, -1; 1, 0]) (J := Matrix.mulVecLin !![1, 0; 0, -1]) ?_ ?_ rfl
  all_goals
    refine LinearMap.ext fun v => ?_
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
