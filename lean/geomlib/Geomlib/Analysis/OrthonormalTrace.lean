/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The trace of a bilinear map

* `OrthonormalBasis.sum_apply_apply_eq`: for a bilinear map `T` on a real inner product space, the
  sum `∑ i, T (b i) (b i)` over an orthonormal basis `b` does not depend on `b`.
* `OrthonormalBasis.sum_smul_eq_of_forall_inner`: if `ℓ = ⟪v, ·⟫`, then `v = ∑ i, ℓ (b i) • b i`.
-/

open Finset

namespace OrthonormalBasis

variable {ι ι' V W : Type*} [Fintype ι] [Fintype ι'] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **The trace of a bilinear map** is the same for all orthonormal bases. -/
theorem sum_apply_apply_eq (b : OrthonormalBasis ι ℝ V) (b' : OrthonormalBasis ι' ℝ V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] W) : ∑ i, T (b i) (b i) = ∑ j, T (b' j) (b' j) := by
  classical
  have h : ∀ i, T (b i) (b i) =
      ∑ j, ∑ k, (inner ℝ (b' j) (b i) * inner ℝ (b i) (b' k)) • T (b' j) (b' k) := by
    intro i
    conv_lhs => rw [← b'.sum_repr (b i)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_sum, smul_smul,
      b'.repr_apply_apply]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [real_inner_comm (b i) (b' k), mul_comm]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [← sum_smul, b.sum_inner_mul_inner]
  simp [orthonormal_iff_ite.1 b'.orthonormal]

/-- The vector that represents a linear form, in an orthonormal basis. -/
theorem sum_smul_eq_of_forall_inner (b : OrthonormalBasis ι ℝ V) {ℓ : V → ℝ} {v : V}
    (h : ∀ w, ℓ w = inner ℝ v w) : ∑ i, ℓ (b i) • b i = v := by
  conv_rhs => rw [← b.sum_repr v]
  refine sum_congr rfl fun i _ => ?_
  rw [h, b.repr_apply_apply, real_inner_comm]

end OrthonormalBasis
