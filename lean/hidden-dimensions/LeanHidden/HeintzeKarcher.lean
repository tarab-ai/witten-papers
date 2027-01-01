import Geomlib.Manifold.Riemannian.FermiVolume
import LeanHidden.Common

/-!
# The inequality of Heintze and Karcher

Context: pure mathematics (Riemannian geometry). `HeintzeKarcher n` in `Common.lean` is the
inequality of Heintze and Karcher for minimal hypersurfaces of closed manifolds with `Ric ≥ 0`, the
geometric input of Theorem 4.2 of the paper "One limit for the hidden dimensions". Here it is
proved for every `n`, from the theorems on the volume of tubes in
`Geomlib/Manifold/Riemannian/FermiVolume.lean`.
-/

open Manifold MetricMeasure Metric Set
open scoped ContDiff

universe w

/-- **The inequality of Heintze and Karcher** for minimal hypersurfaces and `Ric ≥ 0`. -/
theorem heintzeKarcher (n : ℕ) : HeintzeKarcher.{w} n := by
  intro M _ _ _ _ _ _ _ _ _ _ hRic S hS hmin
  obtain _ | d := n
  · -- in dimension `0` the hypersurface is empty, and `infDist x ∅ = 0`
    obtain rfl := hS.eq_empty
    have h (r s : ℝ) (hr : 0 ≤ r) : {x : M | r < infDist x ∅ ∧ infDist x ∅ ≤ s} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hr.not_gt (infDist_empty (x := x) ▸ hx.1)
    refine ⟨fun r s hr _ => ?_, fun D _ r s hr _ => ⟨?_, ?_⟩⟩ <;> rw [h r s hr] <;> simp
  · exact ⟨fun r s hr _ => hS.vol_tube_le hmin hRic hr,
      fun D hD r s hr _ => hD.vol_inter_tube_le hmin hRic hr⟩
