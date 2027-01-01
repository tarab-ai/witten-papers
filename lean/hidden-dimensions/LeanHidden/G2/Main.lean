/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Geodesics
import LeanHidden.G2.Limits
import LeanHidden.RicciFlat.LocalEstimate

/-!
# Theorem 7.1 and Corollary 7.2

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 7.1, first part, and the second sentence
of Corollary 7.2 in a weaker form. `LeanHidden/G2/Limits.lean` contains both with the local estimate
of Corollary 6.13 as a hypothesis; `LeanHidden/RicciFlat/LocalEstimate.lean` proves it.

## What is quoted

* `ColdingVolumePointed`, `CheegerColdingEigenvalue`, `AndersonRegular`,
  `AndersonSmooth`, `JoyceFundamentalGroup`.

## Main statements

* `theorem_7_1`: **Theorem 7.1**, first part.
* `sSup_mem_g2MassNumbers`: a supremum of `m` above `m*₇ (1 - 2.9·10⁻⁷)^{1/7}` is attained.
-/

open MeasureTheory Set Filter MetricMeasure
open scoped Topology

universe w

/-- **Theorem 7.1, first part**: a sequence of closed manifolds with holonomy group `G₂`, volume `1`
and `m(M_i) → m > 0` has a subsequence that converges to a compact space `X` with `m(X) = m`. Either
`X` is a closed manifold with holonomy group `G₂` and is diffeomorphic to almost all manifolds of
the subsequence, or `X` has a singular point, and `m ≤ m*₇ d^{1/7}` with the density
`d ≤ 1 - 2.9·10⁻⁷` of every singular point. -/
theorem theorem_7_1
    (colding : ColdingVolumePointed.{w, 0} 7) (cheeger_colding : CheegerColdingEigenvalue.{w, 0} 7)
    (regular : AndersonRegular.{w, 0} 7) (smooth : AndersonSmooth.{w, 0} 7)
    (joyce : JoyceFundamentalGroup.{w})
    (joyce' : JoyceFundamentalGroup.{0}) {M : ℕ → Type w} [∀ i, MetricSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] (hM : ∀ i, IsClosedG2 (M i))
    (hV : ∀ i, vol 7 (M i) univ = 1) {m : ℝ} (hm : 0 < m)
    (hlim : Tendsto (fun i => massNumber 7 (M i)) atTop (𝓝 m)) :
    ∃ (φ : ℕ → ℕ) (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (f : ∀ i, M (φ i) → X) (ε : ℕ → ℝ), StrictMono φ ∧ CompactSpace X ∧
      Tendsto ε atTop (𝓝 0) ∧ (∀ i, IsApproxIsometry (ε i) (f i)) ∧ massNumber 7 X = m ∧
      -- (i)
      ((IsClosedG2 X ∧ ∀ᶠ i in atTop, AreDiffeomorphic 7 X (M (φ i))) ∨
      -- (ii)
        (∃ x : X, ¬ IsRegularPoint 7 x) ∧ ∀ x : X, ¬ IsRegularPoint 7 x →
          ∃ d, HasDensityAt 7 (vol 7 X) x d ∧ d ≤ 1 - gap ∧ m ≤ massBound 7 * d ^ (1 / 7 : ℝ)) :=
  theorem_7_1_of_local localCurvatureEstimate colding cheeger_colding regular smooth
    joyce joyce' hM hV hm hlim

/-- **Corollary 7.2, second sentence, weaker form**: if the supremum of `m` over the closed
manifolds with holonomy group `G₂` is larger than `m*₇ (1 - 2.9·10⁻⁷)^{1/7}`, it is attained. -/
theorem sSup_mem_g2MassNumbers
    (colding : ColdingVolumePointed.{0, 0} 7) (cheeger_colding : CheegerColdingEigenvalue.{0, 0} 7)
    (regular : AndersonRegular.{0, 0} 7) (smooth : AndersonSmooth.{0, 0} 7)
    (joyce : JoyceFundamentalGroup.{0})
    (h : massBound 7 * (1 - gap) ^ (1 / 7 : ℝ) < sSup g2MassNumbers) :
    sSup g2MassNumbers ∈ g2MassNumbers :=
  sSup_mem_g2MassNumbers_of_local localCurvatureEstimate colding cheeger_colding
    regular smooth joyce h
