/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Pairs of unit vectors

Two pairs of unit vectors with the same inner product are carried to each other by an isometry.
-/

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Two pairs of unit vectors with the same inner product are congruent.** The isometry is the
product of two reflections; there is no condition on the dimension. -/
theorem exists_linearIsometryEquiv_pair {a b a' b' : E} (ha : ‖a‖ = ‖a'‖) (hb : ‖b‖ = ‖b'‖)
    (h : ⟪a, b⟫ = ⟪a', b'⟫) : ∃ e : E ≃ₗᵢ[ℝ] E, e a = a' ∧ e b = b' := by
  set R := (ℝ ∙ (a - a'))ᗮ.reflection
  have h1 : R a = a' := Submodule.reflection_sub ha
  have h2 : ⟪a', R b⟫ = ⟪a', b'⟫ := by rw [← h, ← R.inner_map_map a b, h1]
  set S := (ℝ ∙ (R b - b'))ᗮ.reflection
  have h3 : S (R b) = b' := Submodule.reflection_sub ((R.norm_map b).trans hb)
  have h4 : S a' = a' := by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, h2, sub_self]
  exact ⟨R.trans S, by rw [LinearIsometryEquiv.trans_apply, h1, h4],
    by rw [LinearIsometryEquiv.trans_apply, h3]⟩
