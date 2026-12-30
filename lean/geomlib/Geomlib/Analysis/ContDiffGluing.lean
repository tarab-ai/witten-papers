/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing of local extensions of class `C^n`

A function on a subset `s` of a finite-dimensional space that has an extension of class `C^n` near
every point of `s` has an extension of class `C^n` to a neighbourhood of `s`.

## Main statement

* `exists_contDiffOn_eqOn_of_local`
-/

open Set Filter Topology Manifold
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local extensions of class `C^n` can be glued to one extension, by a partition of unity. The set
`s` need not be closed. -/
theorem exists_contDiffOn_eqOn_of_local {n : ℕ∞} {s : Set E} {f : E → F}
    (h : ∀ x ∈ s, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ g : E → F, ContDiffOn ℝ n g U ∧ EqOn f g (U ∩ s)) :
    ∃ W, IsOpen W ∧ s ⊆ W ∧ ∃ g : E → F, ContDiffOn ℝ n g W ∧ EqOn f g s := by
  classical
  choose! U hU hxU g hg hfg using h
  let W : TopologicalSpace.Opens E := ⟨⋃ x ∈ s, U x, isOpen_biUnion hU⟩
  have hsW : s ⊆ W := fun x hx => mem_biUnion hx (hxU x hx)
  let t : W → Set F := fun y => if (y : E) ∈ s then {f y} else univ
  have ht : ∀ y, Convex ℝ (t y) := fun y => by
    simp only [t]
    split_ifs
    · exact convex_singleton _
    · exact convex_univ
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  have : SigmaCompactSpace W := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := n) 𝓘(ℝ, E) ht fun y => by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 y.property
    refine ⟨(↑) ⁻¹' U x, ((hU x hx).preimage continuous_subtypeVal).mem_nhds hy, fun z => g x z,
      fun z hz => ?_, fun z hz => ?_⟩
    · have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n (g x) (z : E) :=
        ((hg x hx).contDiffAt ((hU x hx).mem_nhds hz)).contMDiffAt
      exact (contMDiffAt_subtype_iff.2 h1).contMDiffWithinAt
    · simp only [t]
      split_ifs with h1
      · exact (hfg x hx ⟨hz, h1⟩).symm
      · trivial
  let g : E → F := fun y => if hy : y ∈ W then G ⟨y, hy⟩ else 0
  have hgG (z : W) : g z = G z := dite_eq_left z.property
  refine ⟨W, W.isOpen, hsW, g, fun y hy => ?_, fun y hy => ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n (fun z : W => g z) ⟨y, hy⟩ :=
      (G.contMDiff ⟨y, hy⟩).congr_of_eventuallyEq (Eventually.of_forall hgG)
    exact ((contMDiffAt_subtype_iff (f := g) (x := (⟨y, hy⟩ : W))).1 h1).contDiffAt.contDiffWithinAt
  · have h1 := hG ⟨y, hsW hy⟩
    simp only [t] at h1
    rw [ite_eq_left hy] at h1
    exact h1.symm.trans (hgG ⟨y, hsW hy⟩).symm

/-- An example: `1 / |x|` on the set of the numbers `x ≠ 0`, with a different local formula on each
side of `0`. -/
example : ∃ W, IsOpen W ∧ {x : ℝ | x ≠ 0} ⊆ W ∧ ∃ g : ℝ → ℝ, ContDiffOn ℝ 2 g W ∧
    EqOn (fun x => |x|⁻¹) g {x | x ≠ 0} := by
  refine exists_contDiffOn_eqOn_of_local (n := 2) fun x hx => ?_
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨Iio 0, isOpen_Iio, h, fun x => (-x)⁻¹, ?_, fun y hy => ?_⟩
    · exact contDiffOn_id.neg.inv fun y hy => neg_ne_zero.2 (ne_of_lt hy)
    · simp only [abs_of_neg (show y < 0 from hy.1)]
  · refine ⟨Ioi 0, isOpen_Ioi, h, fun x => x⁻¹, ?_, fun y hy => ?_⟩
    · exact contDiffOn_id.inv fun y hy => ne_of_gt hy
    · simp only [abs_of_pos (show 0 < y from hy.1)]
