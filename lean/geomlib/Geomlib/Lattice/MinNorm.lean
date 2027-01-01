/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lattice.Dual
import Geomlib.Spectral.FirstEigenvalue

/-!
# The shortest vectors and the density of a lattice

## Definitions

* `minNorm L`: the length of the shortest non-zero vectors of a lattice.
* `latticeDensity L`: the density of the packing of balls with radius `minNorm L / 2` whose centres
  are the points of `L`.

## Main statements

* `isLeast_minNorm`, `isLeast_minNorm_sq`: the minimum is attained.
-/

open Module MeasureTheory Set MetricMeasure

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The length of the shortest non-zero vectors of `L`. -/
def minNorm (L : Submodule ℤ E) : ℝ := sInf (norm '' ((L : Set E) \ {0}))

/-- The density of the packing of balls with radius `minNorm L / 2` and centres in `L`. -/
def latticeDensity {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  omega n * (minNorm L / 2) ^ n / ZLattice.covolume L volume

variable [FiniteDimensional ℝ E] [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L]
  [IsZLattice ℝ L]

/-- There are shortest non-zero vectors. -/
theorem isLeast_minNorm : IsLeast (norm '' ((L : Set E) \ {0})) (minNorm L) := by
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ L, v ≠ 0 := by
    by_contra! h
    have h1 : (L : Set E) ⊆ {0} := fun v hv => h v hv
    have h2 := (IsZLattice.span_top (K := ℝ) (L := L)).symm.le.trans (Submodule.span_mono h1)
    rw [Submodule.span_zero_singleton, top_le_iff] at h2
    exact bot_ne_top h2
  have h1 : ({w ∈ (L : Set E) | ‖w‖ ≤ ‖v‖} \ {0}).Finite :=
    (FlatOrbifold.finite_norm_le L ‖v‖).sdiff
  obtain ⟨w, ⟨⟨hw, h2⟩, h3⟩, h4⟩ := h1.exists_minimalFor norm _ ⟨v, ⟨hv, le_rfl⟩, hv0⟩
  have h5 : IsLeast (norm '' ((L : Set E) \ {0})) ‖w‖ := by
    refine ⟨⟨w, ⟨hw, h3⟩, rfl⟩, ?_⟩
    rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
    rcases le_total ‖u‖ ‖w‖ with h | h
    · exact h4 ⟨⟨hu, h.trans h2⟩, hu0⟩ h
    · exact h
  rw [minNorm, h5.csInf_eq]
  exact h5

theorem minNorm_pos : 0 < minNorm L := by
  obtain ⟨⟨v, ⟨-, hv⟩, h⟩, -⟩ := isLeast_minNorm L
  rw [← h]
  exact norm_pos_iff.2 hv

theorem isLeast_minNorm_sq :
    IsLeast {r : ℝ | ∃ ξ ∈ L, ξ ≠ 0 ∧ ‖ξ‖ ^ 2 = r} (minNorm L ^ 2) := by
  obtain ⟨⟨v, ⟨hv, hv0⟩, h⟩, h1⟩ := isLeast_minNorm L
  refine ⟨⟨v, hv, hv0, by rw [h]⟩, ?_⟩
  rintro _ ⟨u, hu, hu0, rfl⟩
  have h2 := h1 ⟨u, ⟨hu, hu0⟩, rfl⟩
  have := minNorm_pos L
  gcongr

/-- The length of the shortest vectors is at most the length of a non-zero vector. -/
theorem minNorm_le {v : E} (hv : v ∈ L) (h0 : v ≠ 0) : minNorm L ≤ ‖v‖ :=
  (isLeast_minNorm L).2 ⟨v, ⟨hv, h0⟩, rfl⟩

end
