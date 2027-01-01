/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.ConeMetric
import Geomlib.Manifold.Riemannian.EinsteinCurvature
import Geomlib.Manifold.Riemannian.NearbyMetrics
import Geomlib.Metric.MetricCone
import Geomlib.Metric.TangentCone
import LeanHidden.G2.Quoted

/-!
# The quoted theorems on cones that are limits of Ricci-flat manifolds

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 7.1 (ii), its last sentence, and the row
"singular limits" of Section 8.2.

## What is quoted

* `CheegerNaber`: Cheeger and Naber, the singular set has codimension at least `4`.
* `TangentConeIsCone`: Cheeger and Colding; De Philippis and Gigli: tangent cones are metric cones.
* `AndersonCone`, `AndersonFlat`: Anderson, smooth convergence outside the singular set, for limits
  that are cones and for flat limits.

## Main definitions

* `IsNoncollapsedPointedLimit`: non-collapsed pointed limits of complete Ricci-flat manifolds.
* `IsG2Limit`: non-collapsed pointed limits of closed manifolds with holonomy group `G₂`.
* `IsFlatOutsideSingular`: every regular point has a Euclidean ball.
* `IsSingularG2Limit`: compact limits with a singular point, of closed manifolds with holonomy group
  `G₂` and volume `1`.
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure Module
open scoped ENNReal Topology Manifold ContDiff

noncomputable section

universe w w'

/-- `(X, x)` is a **non-collapsed pointed limit** of the complete Ricci-flat manifolds
`(M i, p i)`, with the maps `f i : X → M i`; the unit balls round `p i` have at least the volume
`v`. -/
structure IsNoncollapsedPointedLimit (n : ℕ) (M : ℕ → Type w) [∀ i, MetricSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] (p : ∀ i, M i) {X : Type w'}
    [MetricSpace X] (x : X) (f : ∀ i, X → M i) (v : ℝ≥0∞) : Prop where
  ricciFlat : ∀ i, IsCompleteRicciFlat n (M i)
  isPointedLimit : IsPointedLimit M p x f
  pos : 0 < v
  le_vol : ∀ i, v ≤ vol n (M i) (ball (p i) 1)

/-- Quoted: Cheeger and Naber, *Regularity of Einstein manifolds and the codimension 4 conjecture*,
Theorem 1.4, here for Ricci-flat manifolds: the singular set of a non-collapsed limit has at most
the Hausdorff dimension `n - 4`. -/
def CheegerNaber (n : ℕ) : Prop :=
  ∀ (M : ℕ → Type w) [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] (p : ∀ i, M i) (X : Type w') [MetricSpace X] (x : X)
    (f : ∀ i, X → M i) (v : ℝ≥0∞), IsNoncollapsedPointedLimit n M p x f v →
    dimH {y : X | ¬ IsRegularPoint n y} ≤ ((n - 4 : ℕ) : ℝ≥0∞)

/-- Quoted: Cheeger and Colding, *On the structure of spaces with Ricci curvature bounded below. I*
(as cited by Cheeger and Naber, Section 2.1, (2.3)); De Philippis and Gigli, *Non-collapsed spaces
with Ricci curvature bounded from below*, Proposition 2.8: every tangent cone of a non-collapsed
limit is a metric cone. For `n = 0` the tangent cone is a point, which is not of this form. -/
def TangentConeIsCone (n : ℕ) : Prop :=
  1 ≤ n → ∀ (M : ℕ → Type w) [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] (p : ∀ i, M i) (X : Type w') [MetricSpace X] (x : X)
    (f : ∀ i, X → M i) (v : ℝ≥0∞), IsNoncollapsedPointedLimit n M p x f v →
    ∀ (y : X) (T : Type w') [MetricSpace T] (t : T), IsTangentCone y t →
      ∃ (Z : Type w') (_ : MetricSpace Z), IsConeProduct 0 Z t

/-- Quoted: Anderson, *Convergence and rigidity of manifolds under Ricci curvature bounds*, for
balls of almost Euclidean volume, together with Colding, *Ricci curvature and volume convergence*,
and Cheeger and Colding, *On the structure of spaces with Ricci curvature bounded below. I*, Section
7; see also Cheeger and Naber, Theorem 2.11: the convergence is smooth on the regular part of the
limit. Here the limit is `ℝᵏ × C(Z)`, `Z` of dimension `m = n - k - 1`, and all points outside `ℝᵏ ×
{o}` are regular. Then

* `Z` is a closed manifold with `Ric = m - 1`;
* for a compact set `K` of points `(a, t, z)`, finitely many smooth vector fields and `δ > 0` there
  is, for large `i`, a map `Φ` into `M i`, smooth near `K`, that is `δ`-near to `f i` and to an
  isometry, with the first derivatives, and that carries the norm of the curvature of `M i` to that
  of the cone up to `δ`. At `(a, t, z)` the latter is `e⁻²ᵗ |W|(z)`, where `W` is the difference of
  the curvature tensor of `Z` and that of the unit sphere.

The metric of the cone is the one of `IsConeMetric`. -/
def AndersonCone (n : ℕ) : Prop :=
  ∀ (M : ℕ → Type w) [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] (p : ∀ i, M i) (Y : Type w') [MetricSpace Y] (y : Y)
    (f : ∀ i, Y → M i) (v : ℝ≥0∞) (k m : ℕ) (Z : Type w') [MetricSpace Z]
    (φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y), k + m + 1 = n → 1 ≤ m →
    IsNoncollapsedPointedLimit n M p y f v → IsConeParam k Z φ y →
    (∀ a r z, 0 < r → IsRegularPoint n (φ (a, r, z))) →
    IsClosedEinstein m (m - 1) Z ∧
    ∀ [ChartedSpace (EuclideanSpace ℝ (Fin m)) Z] [IsManifold (𝓡 m) ∞ Z]
      [RiemannianBundle fun x : Z => TangentSpace (𝓡 m) x]
      [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
        fun x : Z => TangentSpace (𝓡 m) x] [IsRiemannianManifold (𝓡 m) Z]
      [RiemannianBundle fun q : EuclideanSpace ℝ (Fin k) × ℝ × Z =>
        TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) q], IsConeMetric (Z := Z) (𝓡 m) k →
    ∀ (K : Set (EuclideanSpace ℝ (Fin k) × ℝ × Z)), IsCompact K →
    ∀ s : Finset (∀ q : EuclideanSpace ℝ (Fin k) × ℝ × Z,
        TangentSpace ((𝓡 k).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) q),
      (∀ U ∈ s, ContMDiff ((𝓡 k).prod (𝓘(ℝ, ℝ).prod (𝓡 m)))
        ((𝓡 k).prod (𝓘(ℝ, ℝ).prod (𝓡 m))).tangent ∞ fun q => (⟨q, U q⟩ : TangentBundle
          ((𝓡 k).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) (EuclideanSpace ℝ (Fin k) × ℝ × Z))) →
    ∀ δ > 0, ∀ᶠ i in atTop,
      ∀ [ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [IsManifold (𝓡 n) ∞ (M i)]
        [RiemannianBundle fun x : M i => TangentSpace (𝓡 n) x]
        [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          fun x : M i => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) (M i)],
      ∃ (Φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → M i)
        (O : Set (EuclideanSpace ℝ (Fin k) × ℝ × Z)), IsOpen O ∧ K ⊆ O ∧
        ContMDiffOn ((𝓡 k).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) (𝓡 n) ∞ Φ O ∧
        (∀ q ∈ K, dist (Φ q) (f i (φ (q.1, Real.exp q.2.1, q.2.2))) < δ) ∧
        (∀ q ∈ K, |riemannNorm (𝓡 n) (Φ q) -
          Real.exp (-2 * q.2.1) * √(traceFreeNormSq (𝓡 m) 1 q.2.2)| < δ) ∧
        ∀ U ∈ s, ∀ V ∈ s,
          (∀ q ∈ K, |pullbackError (I := (𝓡 k).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) (I' := 𝓡 n)
            Φ U V q| < δ) ∧
          ∀ W ∈ s, ∀ q ∈ K, |mvfderiv ((𝓡 k).prod (𝓘(ℝ, ℝ).prod (𝓡 m)))
            (pullbackError (I := (𝓡 k).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) (I' := 𝓡 n) Φ U V) q (W q)| < δ

/-- Quoted: the same sources as for `AndersonCone`: flat balls and small curvature. (a) If the
points of a closed ball of the limit have Euclidean balls, the curvature of `M i` tends to `0` on
the corresponding balls. (b) If the curvature tends to `0` on a ball round `f i y`, then `y` has a
Euclidean ball. -/
def AndersonFlat (n : ℕ) : Prop :=
  ∀ (M : ℕ → Type w) [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] (p : ∀ i, M i) (X : Type w') [MetricSpace X] (x : X)
    (f : ∀ i, X → M i) (v : ℝ≥0∞), IsNoncollapsedPointedLimit n M p x f v →
    ∀ (y : X) (r : ℝ), 0 < r →
    ((∀ c ∈ closedBall y r, ∃ s > 0, IsEuclideanBall n c s) →
      ∀ ε > 0, ∀ᶠ i in atTop, IsCompleteRicciFlatWithBound n (M i) (ball (f i y) r) ε) ∧
    ((∀ ε > 0, ∀ᶠ i in atTop, IsCompleteRicciFlatWithBound n (M i) (ball (f i y) r) ε) →
      ∃ s > 0, IsEuclideanBall n y s)

/-! ### Limits of closed manifolds with holonomy `G₂` -/

/-- `(X, x)` is a non-collapsed pointed limit of closed manifolds with holonomy group `G₂`. -/
def IsG2Limit (X : Type) [MetricSpace X] (x : X) : Prop :=
  ∃ (M : ℕ → Type) (_ : ∀ i, MetricSpace (M i)) (_ : ∀ i, MeasurableSpace (M i))
    (_ : ∀ i, BorelSpace (M i)) (p : ∀ i, M i) (f : ∀ i, X → M i) (v : ℝ≥0∞),
    (∀ i, IsClosedG2 (M i)) ∧ IsNoncollapsedPointedLimit 7 M p x f v

/-- `X` is flat outside its singular set. -/
def IsFlatOutsideSingular (n : ℕ) (X : Type w) [MetricSpace X] : Prop :=
  ∀ x : X, IsRegularPoint n x → ∃ r > 0, IsEuclideanBall n x r

/-- `X` is a singular limit of closed manifolds with holonomy `G₂` and volume `1`: the spaces of the
row "singular limits" of Section 8.2. -/
def IsSingularG2Limit (X : Type) [MetricSpace X] : Prop :=
  CompactSpace X ∧ (∃ x : X, ¬ IsRegularPoint 7 x) ∧
    ∃ (M : ℕ → Type) (_ : ∀ i, MetricSpace (M i)) (_ : ∀ i, MeasurableSpace (M i))
      (_ : ∀ i, BorelSpace (M i)) (f : ∀ i, M i → X) (ε : ℕ → ℝ), (∀ i, IsClosedG2 (M i)) ∧
      (∀ i, vol 7 (M i) univ = 1) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ i, IsApproxIsometry (ε i) (f i)

end
