/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Metric.Orbifold
import LeanHidden.Density

/-!
# Corollary 2.2, spaces of type (c): closed orbifolds

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Corollary 2.2, spaces of type (c), here closed
orbifolds with `Ric ≥ 0` and without a stratum of codimension `1`. The definition is in
`Geomlib.Metric.Orbifold`, with three theorems that show which spaces it contains: closed manifolds
(`IsClosedRicciNonneg.isClosedOrbifoldRicciNonneg`), the quotients `M / G`
(`IsMetricQuotient.isClosedOrbifoldRicciNonneg`), and an example with a point of density `1/2`
(`exists_isClosedOrbifoldRicciNonneg_density`). The paper has stratified spaces; these are not
defined in Lean.

Quoted, as hypotheses: `OrbifoldRCD`, `BishopGromovRCD`, `VolumeBallRCD`.

## Main statements

* `corollary_2_2_c`: **Corollary 2.2** for closed orbifolds.
-/

open MeasureTheory Set MetricMeasure

universe w

/-- Quoted: Bertrand, Ketterer, Mondello and Richard, *Stratified spaces and synthetic Ricci
curvature bounds*, Theorem A with Remark 1.2 and the example "Orbifolds" of Section 3, for closed
orbifolds of dimension `n ≥ 2`: such an orbifold with its Hausdorff measure is an `RCD(0, n)`
space. -/
def OrbifoldRCD (n : ℕ) : Prop :=
  2 ≤ n → ∀ (X : Type w) [MetricSpace X] [MeasurableSpace X] [BorelSpace X],
    IsClosedOrbifoldRicciNonneg n X → IsNoncollapsedRCDZero n X

/-- **Corollary 2.2, type (c), closed orbifolds.** -/
theorem corollary_2_2_c {n : ℕ} (hn : 2 ≤ n) (orbifold : OrbifoldRCD.{w} n)
    (bishop_gromov : BishopGromovRCD.{w} n) (volume_ball : VolumeBallRCD.{w} n) {X : Type w}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (hX : IsClosedOrbifoldRicciNonneg n X)
    (p : X) : ∃ d ∈ Ioc (0 : ℝ) 1, HasDensityAt n (vol n X) p d ∧
      massNumber n X ≤ massBound n * d ^ (1 / n : ℝ) :=
  corollary_2_2_b (by omega) bishop_gromov volume_ball (orbifold hn X hX) p
