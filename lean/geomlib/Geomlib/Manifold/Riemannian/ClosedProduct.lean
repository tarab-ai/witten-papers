/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.CircleManifold
import Geomlib.Manifold.Riemannian.Descent
import Geomlib.Manifold.Riemannian.HausdorffVolume
import Geomlib.Manifold.Riemannian.ProductCurvature
import Geomlib.Manifold.Riemannian.ProductDistance
import Geomlib.Metric.NearlyIsometricCharts

/-!
# Products of closed manifolds with `Ric ≥ 0`

* `IsClosedRicciNonneg.prod`: if `X` and `Y` are closed manifolds with `Ric ≥ 0` of dimensions `k`
  and `l`, then `X × Y` with the distance `√(d₁² + d₂²)`, which is `WithLp 2 (X × Y)`, is a closed
  manifold with `Ric ≥ 0` of dimension `k + l`.
-/

open Set Filter Module Bundle
open scoped Manifold Topology ContDiff

/-- **The product of two closed manifolds with `Ric ≥ 0`.** -/
theorem IsClosedRicciNonneg.prod {k l : ℕ} {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : IsClosedRicciNonneg k X) (hY : IsClosedRicciNonneg l Y) :
    IsClosedRicciNonneg (k + l) (WithLp 2 (X × Y)) := by
  obtain ⟨_, _, _, _, _, _, _, h1⟩ := hX
  obtain ⟨_, _, _, _, _, _, _, h2⟩ := hY
  have : IsManifold (𝓡 k) 1 X := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 l) 1 Y := .of_le (n := ∞) (by simp)
  obtain ⟨i1, hg, -⟩ := exists_isProdMetric (𝓡 k) X (𝓡 l) Y
  have := hg.isContMDiffRiemannianBundle
  let e := WithLp.homeomorphProd 2 X Y
  -- the distance `√(d₁² + d₂²)` on `X × Y`, with the same topology
  let d : PseudoMetricSpace (X × Y) :=
    (PseudoMetricSpace.induced (WithLp.toLp 2 : X × Y → WithLp 2 (X × Y))
      inferInstance).replaceTopology e.symm.isInducing.eq_induced
  let d' : PseudoEMetricSpace (X × Y) := d.toPseudoEMetricSpace
  have hd : IsRiemannianManifold ((𝓡 k).prod (𝓡 l)) (X × Y) := ⟨fun z w => by
    refine Eq.trans ?_ (hg.riemannianEDist_eq z w).symm
    refine (@edist_dist _ d z w).trans (congrArg ENNReal.ofReal ?_)
    exact WithLp.dist_eq_sqrt (WithLp.toLp 2 z) (WithLp.toLp 2 w)⟩
  have : CompactSpace (WithLp 2 (X × Y)) := e.symm.compactSpace
  have : ConnectedSpace (WithLp 2 (X × Y)) := e.symm.surjective.connectedSpace e.symm.continuous
  have h3 : HasIsometricTransitions ((𝓡 k).prod (𝓡 l))
      (WithLp.toLp 2 : X × Y → WithLp 2 (X × Y)) := by
    intro x y hxy
    obtain rfl := e.symm.injective hxy
    refine ⟨id, rfl, contMDiffAt_id, .rfl, fun u v => ?_⟩
    rw [mfderiv_id]
    rfl
  exact e.symm.isLocalHomeomorph.isClosedRicciNonneg e.symm.surjective h3 (by simp)
    (fun x y => le_rfl) (fun x y c hc => ⟨x, y, rfl, rfl, hc.le⟩) (hg.ricciNonneg h1 h2)

/-- The product of two circles is a closed manifold with `Ric ≥ 0`. -/
example {a b : ℝ} [Fact (0 < a)] [Fact (0 < b)] :
    IsClosedRicciNonneg 2 (WithLp 2 (AddCircle a × AddCircle b)) :=
  isClosedRicciNonneg_addCircle.prod isClosedRicciNonneg_addCircle
