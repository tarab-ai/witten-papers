/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The inverse function theorem with a smooth inverse on an open set

Mathlib's `ContDiffAt.toOpenPartialHomeomorph` gives a local inverse that is smooth at one point.
Here the local inverse is smooth on its whole domain.

## Main statement

* `ContDiffOn.exists_openPartialHomeomorph`: a smooth map with an invertible derivative at `a` is a
  diffeomorphism from a neighbourhood of `a` to an open set.
-/

open Set Filter
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The inverse function theorem** with a smooth inverse on the whole target. -/
theorem ContDiffOn.exists_openPartialHomeomorph [CompleteSpace E] {f : E → F} {U : Set E}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) {a : E} (ha : a ∈ U)
    (h : (fderiv ℝ f a).IsInvertible) : ∃ Φ : OpenPartialHomeomorph E F, a ∈ Φ.source ∧
      Φ.source ⊆ U ∧ (∀ x, Φ x = f x) ∧ ContDiffOn ℝ ∞ Φ Φ.source ∧
        ContDiffOn ℝ ∞ Φ.symm Φ.target := by
  have hfa : ∀ x ∈ U, ContDiffAt ℝ ∞ f x := fun x hx => hf.contDiffAt (hU.mem_nhds hx)
  obtain ⟨L, hL⟩ := h
  have hd : HasFDerivAt f (L : E →L[ℝ] F) a := by
    rw [hL]
    exact ((hfa a ha).differentiableAt (by simp)).hasFDerivAt
  let e := (hfa a ha).toOpenPartialHomeomorph f hd (by simp)
  -- the open set of the points with an invertible derivative
  let V : Set E := {x | x ∈ U ∧ (fderiv ℝ f x).IsInvertible}
  have hV : IsOpen V := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have h1 : ContinuousAt (fderiv ℝ f) x := (hfa x hx.1).continuousAt_fderiv (by simp)
    filter_upwards [hU.mem_nhds hx.1, h1.eventually hx.2.eventually_nhds] with y hy hy'
      using ⟨hy, hy'⟩
  let Φ := e.restrOpen V hV
  have hΦs : Φ.source = e.source ∩ V := e.restrOpen_source V hV
  have hΦ : ∀ x, Φ x = f x := fun x => rfl
  refine ⟨Φ, ?_, ?_, hΦ, ?_, fun y hy => ?_⟩
  · rw [hΦs]
    exact ⟨(hfa a ha).mem_toOpenPartialHomeomorph_source hd (by simp), ha, L, hL⟩
  · rw [hΦs]
    exact fun x hx => hx.2.1
  · rw [hΦs]
    exact fun x hx => (hfa x hx.2.1).contDiffWithinAt
  · have h1 := Φ.map_target hy
    rw [hΦs] at h1
    obtain ⟨L', hL'⟩ := h1.2.2
    refine (Φ.contDiffAt_symm (f₀' := L') hy ?_ (hfa _ h1.2.1)).contDiffWithinAt
    rw [hL']
    exact ((hfa _ h1.2.1).differentiableAt (by simp)).hasFDerivAt
