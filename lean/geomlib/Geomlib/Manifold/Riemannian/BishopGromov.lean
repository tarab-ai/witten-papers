/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.GeodesicPolar
import Geomlib.Manifold.Riemannian.PointedLimit
import Geomlib.Spectral.BallRatio

/-!
# The theorem of Bishop and Gromov on complete manifolds

## Main statements

* `IsRiemannianManifold.properSpace`: a complete Riemannian manifold is a proper space (Hopf and
  Rinow).
* `RicciNonneg.isBishopGromovAt`: the inequality of Bishop and Gromov on a complete
  manifold with `Ric ≥ 0`.
* `RicciNonneg.antitoneOn_ballRatio`, `RicciNonneg.ballRatio_le_one`: the
  quotient of the volumes of a ball and of the Euclidean ball does not increase, and it is at most
  `1`.
-/

open Set Filter Metric Bundle Manifold MeasureTheory MetricMeasure
open scoped Topology Manifold ContDiff ENNReal

noncomputable section

universe w

section proper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [MetricSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [LocallyCompactSpace H]

include I in
/-- **Hopf and Rinow**: a complete Riemannian manifold is a proper space. -/
theorem IsRiemannianManifold.properSpace : ProperSpace M :=
  have := ChartedSpace.locallyCompactSpace H M
  (IsRiemannianManifold.hasIntermediatePoints I M).properSpace

end proper

variable {n : ℕ} {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M]

omit [ConnectedSpace M] in
/-- The balls of a complete manifold have finite volume. -/
theorem vol_closedBall_ne_top (p : M) (r : ℝ) : vol n M (closedBall p r) ≠ ⊤ := by
  have := IsRiemannianManifold.properSpace (𝓡 n) M
  have := isLocallyFiniteMeasure_vol n M
  exact measure_closedBall_lt_top.ne

/-- **The inequality of Bishop and Gromov** on a complete manifold with `Ric ≥ 0`. -/
theorem RicciNonneg.isBishopGromovAt (hRic : RicciNonneg (𝓡 n) M) (hn : 0 < n) (p : M) :
    IsBishopGromovAt n (vol n M) p := by
  obtain ⟨e, he, hc, hR⟩ := geodesicPolarCoordinates n M p
  exact hc.isBishopGromovAt he hn hR hRic

/-- **The quotient of the volumes does not increase.** -/
theorem RicciNonneg.antitoneOn_ballRatio (hRic : RicciNonneg (𝓡 n) M) (hn : 0 < n) (p : M) :
    AntitoneOn (ballRatio n (vol n M) p) (Ioi 0) :=
  (hRic.isBishopGromovAt hn p).antitoneOn_ballRatio hn
    ((nullSingletonClass_vol hn M).measure_singleton p) (vol_closedBall_ne_top p)

/-- **A ball has at most the volume of a Euclidean ball.** -/
theorem RicciNonneg.ballRatio_le_one (hRic : RicciNonneg (𝓡 n) M) (hn : 0 < n) (p : M) {r : ℝ}
    (hr : 0 < r) : ballRatio n (vol n M) p r ≤ 1 :=
  ballRatio_le_of_hasDensityAt (hRic.antitoneOn_ballRatio hn p) (hasDensityAt_vol n p) hr

/-! ### Complete Ricci-flat manifolds -/

namespace IsCompleteRicciFlat

variable {n : ℕ} {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

theorem vol_closedBall_ne_top (hM : IsCompleteRicciFlat n M) (p : M) (r : ℝ) :
    vol n M (closedBall p r) ≠ ⊤ := by
  obtain ⟨_, _, _, _, _, _, _, -⟩ := hM
  exact _root_.vol_closedBall_ne_top p r

theorem antitoneOn_ballRatio (hM : IsCompleteRicciFlat n M) (hn : 0 < n) (p : M) :
    AntitoneOn (ballRatio n (vol n M) p) (Ioi 0) := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := hM
  exact RicciNonneg.antitoneOn_ballRatio (fun x v => (h x v v).ge) hn p

theorem ballRatio_le_one (hM : IsCompleteRicciFlat n M) (hn : 0 < n) (p : M) {r : ℝ} (hr : 0 < r) :
    ballRatio n (vol n M) p r ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := hM
  exact RicciNonneg.ballRatio_le_one (fun x v => (h x v v).ge) hn p hr

/-- The volume of a ball as an extended number. -/
theorem vol_closedBall_eq (hM : IsCompleteRicciFlat n M) (p : M) {r : ℝ} (hr : 0 < r) :
    vol n M (closedBall p r) =
      ENNReal.ofReal (ballRatio n (vol n M) p r * (omega n * r ^ n)) := by
  rw [ballRatio_mul n _ p hr, ofReal_measureReal (hM.vol_closedBall_ne_top p r)]

/-- Balls round near points have nearly the same volume. -/
theorem ballRatio_mul_le (hM : IsCompleteRicciFlat n M) {p q : M} {r s : ℝ} (hr : 0 < r)
    (hrs : r + dist p q ≤ s) :
    ballRatio n (vol n M) p r * (r / s) ^ n ≤ ballRatio n (vol n M) q s := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hrs
  have hω := omega_pos n
  have h1 : (vol n M).real (closedBall p r) ≤ (vol n M).real (closedBall q s) :=
    measureReal_mono (closedBall_subset_closedBall' hrs) (hM.vol_closedBall_ne_top q s)
  rw [ballRatio, ballRatio, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity)
    (by positivity)]
  calc _ = (vol n M).real (closedBall p r) * (omega n * r ^ n * s ^ n) := by ring
    _ ≤ (vol n M).real (closedBall q s) * (omega n * r ^ n * s ^ n) := by gcongr
    _ = _ := by ring

end IsCompleteRicciFlat

end
