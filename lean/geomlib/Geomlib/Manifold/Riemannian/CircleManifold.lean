/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Manifold
import Geomlib.Spectral.Circle

/-!
# The circle as a closed manifold

* `isClosedRicciNonneg_addCircle`: the circle `ℝ / Lℤ` is a closed manifold with `Ric ≥ 0`.
-/

open Set Filter Module Bundle Metric
open scoped Manifold Topology ContDiff

variable {L : ℝ} [hL : Fact (0 < L)]

/-- **The circle** `ℝ / Lℤ` is a closed manifold with `Ric ≥ 0`. -/
theorem isClosedRicciNonneg_addCircle : IsClosedRicciNonneg 1 (AddCircle L) := by
  refine (AddCircle.isLocalHomeomorph_coe L).isClosedRicciNonneg (I := 𝓘(ℝ, ℝ))
    QuotientAddGroup.mk_surjective ?_ (finrank_self ℝ) ?_ ?_ (ricciNonneg_vectorSpace ℝ)
  · intro x y hxy
    refine ⟨fun z => z + (y - x), by ring, ?_, ?_, fun u v => ?_⟩
    · exact (contDiff_id.add contDiff_const).contMDiff x
    · refine .of_forall fun z => ?_
      change ((z + (y - x) : ℝ) : AddCircle L) = z
      rw [AddCircle.coe_add, AddCircle.coe_sub, hxy, sub_self, add_zero]
    · have h : HasFDerivAt (fun z : ℝ => z + (y - x)) (ContinuousLinearMap.id ℝ ℝ) x :=
        (hasFDerivAt_id x).add_const _
      rw [mfderiv_eq_fderiv, h.fderiv]
      rfl
  · intro x y
    have := (AddCircle.lipschitzWith_coe L) x y
    rwa [ENNReal.coe_one, one_mul] at this
  · intro x y c hc
    obtain ⟨z, hz, h⟩ := AddCircle.exists_coe_dist_eq x (y : AddCircle L)
    refine ⟨x, z, rfl, hz, ?_⟩
    rw [edist_comm, edist_dist, h, ← edist_dist, edist_comm]
    exact hc.le
