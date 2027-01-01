/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.ConeVolume
import Geomlib.Manifold.Riemannian.NearlyKaehler

/-!
# The volume of a cone, in terms of the ratio of volumes of its link

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 7.1 (ii): the densities in the table are
quotients `vol(Z) / vol(S^m)`.
-/

open Set Metric MeasureTheory MetricMeasure

noncomputable section

/-- **The quotient of volumes of `ℝᵏ × C(Z)` is `vol(Z) / vol(S^m)`**, for a closed Riemannian
manifold `Z` of dimension `m`. -/
theorem IsConeParam.ballRatio_eq {k m n : ℕ} (hn : k + m + 1 = n) (hm : 1 ≤ m) {Z : Type}
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] {Y : Type} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (hZ : HasRiemannianStructure m Z True)
    {φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y} {y : Y} (h : IsConeParam k Z φ y) {r : ℝ}
    (hr : 0 < r) : ballRatio n (vol n Y) y r = linkRatio m Z :=
  IsConeParam.ballRatio_eq_div hn hm hZ h hr

end
