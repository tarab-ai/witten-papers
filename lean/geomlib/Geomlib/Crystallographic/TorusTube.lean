/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.TorusFibre
import Geomlib.Manifold.Riemannian.FermiVolume

/-!
# Tubes round the fibres of a flat torus

The fibres of `ξ · x` on a flat torus are minimal hypersurfaces, and two of them bound a slab. So
they satisfy all hypotheses of the inequality of Heintze and Karcher for the volume of tubes.

## Main statements

* `vol_tube_torusFibre_le`: the tube round one fibre.
* `vol_torusSlab_inter_tube_le`: the part of the tube round two fibres that is in the slab.
-/

open MeasureTheory Metric Module MetricMeasure Manifold Set
open scoped ENNReal

namespace FlatOrbifold

open Orbifold

variable {d : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin (d + 1)))) [DiscreteTopology L]
  [IsZLattice ℝ L] {ξ : EuclideanSpace ℝ (Fin (d + 1))}

/-- The points of the flat torus whose distance to a fibre `Σ` of `ξ · x` is in `(r, s]` have at
most the volume `2 |Σ| (s - r)`, where `|Σ| = |ξ| vol(ℝⁿ / L)`. -/
theorem vol_tube_torusFibre_le (hξ : ξ ∈ dual L) (h1 : ∃ v ∈ L, inner ℝ ξ v = (1 : ℝ)) (t : ℝ)
    {r s : ℝ} (hr : 0 ≤ r) :
    vol (d + 1) (Orbifold (translations L))
        {x | r < infDist x (torusFibre L ξ t) ∧ infDist x (torusFibre L ξ t) ≤ s} ≤
      2 * ENNReal.ofReal (‖ξ‖ * ZLattice.covolume L volume) * ENNReal.ofReal (s - r) := by
  have h0 : ξ ≠ 0 := by
    rintro rfl
    simp at h1
  obtain ⟨_, _, _, _, _, hRic, h⟩ := exists_riemannian_torus L
  obtain ⟨hS, -, hmin, -⟩ := h ξ hξ h1 (t - 1 / 2) t (by linarith) (by linarith)
  have h2 := hS.vol_tube_le hmin (fun x v => (hRic x v v).ge) hr (s := s)
  rwa [← vol_torusFibre d.succ_pos hξ h0 t]

/-- Two fibres of `ξ · x` bound a slab. The points of the slab whose distance to the two fibres `Σ`
is in `(r, s]` have at most the volume `|Σ| (s - r)`, and so have the points outside the slab. -/
theorem vol_torusSlab_inter_tube_le (hξ : ξ ∈ dual L) (h1 : ∃ v ∈ L, inner ℝ ξ v = (1 : ℝ))
    {a b : ℝ} (hab : a < b) (hba : b < a + 1) {r s : ℝ} (hr : 0 ≤ r) :
    vol (d + 1) (Orbifold (translations L)) (torusSlab L ξ a b ∩
        {x | r < infDist x (torusFibre L ξ a ∪ torusFibre L ξ b) ∧
          infDist x (torusFibre L ξ a ∪ torusFibre L ξ b) ≤ s}) ≤
        vol d (Orbifold (translations L)) (torusFibre L ξ a ∪ torusFibre L ξ b) *
          ENNReal.ofReal (s - r) ∧
      vol (d + 1) (Orbifold (translations L)) ((torusSlab L ξ a b)ᶜ ∩
        {x | r < infDist x (torusFibre L ξ a ∪ torusFibre L ξ b) ∧
          infDist x (torusFibre L ξ a ∪ torusFibre L ξ b) ≤ s}) ≤
        vol d (Orbifold (translations L)) (torusFibre L ξ a ∪ torusFibre L ξ b) *
          ENNReal.ofReal (s - r) := by
  obtain ⟨_, _, _, _, _, hRic, h⟩ := exists_riemannian_torus L
  obtain ⟨-, -, -, -, hmin, hD⟩ := h ξ hξ h1 a b hab hba
  exact hD.vol_inter_tube_le hmin (fun x v => (hRic x v v).ge) hr

end FlatOrbifold
