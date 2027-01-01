/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.PointedLimit
import LeanHidden.Holonomy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The quoted theorems on limits of Ricci-flat manifolds

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Corollary 6.13, Theorem 7.1 and Corollary 7.2.

## What is quoted

* `ColdingVolumePointed`: Colding; Cheeger and Colding.
* `AndersonRegular`, `AndersonSmooth`: Anderson.
* `JoyceFundamentalGroup`: Joyce.

`AndersonSmooth` gives the diffeomorphisms for every Riemannian structure of the manifolds `M i`
that belongs to the distance of `M i`. By a theorem of Palais there is only one such structure. The
form avoids the use of this theorem, and `AndersonSmooth.exists_structure` gives the form with the
existence of a structure.
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure
open scoped ENNReal Topology Manifold ContDiff

noncomputable section

universe w w'

/-- Quoted: Colding, *Ricci curvature and volume convergence*; Cheeger and Colding, *On the
structure of spaces with Ricci curvature bounded below. I*, Theorem 5.9: volume convergence for
pointed limits, here for complete Ricci-flat manifolds. -/
def ColdingVolumePointed (n : ℕ) : Prop :=
  ∀ (M : ℕ → Type w) [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] (p : ∀ i, M i) (X : Type w') [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x : X) (f : ∀ i, X → M i) (v : ℝ≥0∞),
    (∀ i, IsCompleteRicciFlat n (M i)) → IsPointedLimit M p x f → 0 < v →
    (∀ i, v ≤ vol n (M i) (ball (p i) 1)) → ∀ y : X, ∀ r > 0,
      Tendsto (fun i => vol n (M i) (closedBall (f i y) r)) atTop (𝓝 (vol n X (closedBall y r)))

/-- Quoted: Anderson, *Convergence and rigidity of manifolds under Ricci curvature bounds*: if
`|Rm|` is bounded on balls of a fixed radius round points that converge to `y`, then `y` is a
regular point of the non-collapsed limit. -/
def AndersonRegular (n : ℕ) : Prop :=
  ∀ (M : ℕ → Type w) [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] (p : ∀ i, M i) (X : Type w') [MetricSpace X] (x : X)
    (f : ∀ i, X → M i) (v : ℝ≥0∞) (y : X) (r C : ℝ),
    (∀ i, IsCompleteRicciFlatWithBound n (M i) (ball (f i y) r) C) → IsPointedLimit M p x f →
    0 < v → (∀ i, v ≤ vol n (M i) (ball (p i) 1)) → 0 < r → IsRegularPoint n y

/-- Quoted: Anderson, same paper, for balls of almost Euclidean volume, together with Colding,
*Ricci curvature and volume convergence*, and Cheeger and Colding, *On the structure of spaces with
Ricci curvature bounded below. I*, Section 7, which give such balls at the regular points; see also
Cheeger and Naber, *Regularity of Einstein manifolds and the codimension 4 conjecture*,
Theorem 2.11: if a compact non-collapsed limit of closed Ricci-flat manifolds has only regular
points, it is a closed Ricci-flat manifold, and the convergence is smooth. We need:
for finitely many smooth vector fields and `δ > 0`, for large `i` there is a diffeomorphism
`Φ : X → Mᵢ` such that `⟪dΦ U, dΦ V⟫` is `δ`-near to `⟪U, V⟫`, with the first derivatives. -/
def AndersonSmooth (n : ℕ) : Prop :=
  ∀ (M : ℕ → Type w) [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] (X : Type w') [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    (f : ∀ i, M i → X) (ε : ℕ → ℝ) (v : ℝ≥0∞), (∀ i, IsClosedRicciFlat n (M i)) →
    Tendsto ε atTop (𝓝 0) → (∀ i, IsApproxIsometry (ε i) (f i)) → 0 < v →
    (∀ i, v ≤ vol n (M i) univ) → (∀ x : X, IsRegularPoint.{w'} n x) →
    HasRiemannianStructure n X (RicciFlat (𝓡 n) X ∧
      ∀ s : Finset (∀ x : X, TangentSpace (𝓡 n) x), (∀ U ∈ s, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
        fun x => (⟨x, U x⟩ : TangentBundle (𝓡 n) X)) → ∀ δ > 0, ∀ᶠ i in atTop,
      ∀ [ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [IsManifold (𝓡 n) ∞ (M i)]
        [RiemannianBundle fun x : M i => TangentSpace (𝓡 n) x]
        [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          fun x : M i => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) (M i)],
      ∃ Φ : X ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M i,
        ∀ U ∈ s, ∀ V ∈ s, (∀ x, |(inner ℝ (mfderiv (𝓡 n) (𝓡 n) Φ x (U x))
            (mfderiv (𝓡 n) (𝓡 n) Φ x (V x)) : ℝ) - inner ℝ (U x) (V x)| < δ) ∧
          ∀ W ∈ s, ∀ x, |mvfderiv (𝓡 n) (fun y => (inner ℝ (mfderiv (𝓡 n) (𝓡 n) Φ y (U y))
            (mfderiv (𝓡 n) (𝓡 n) Φ y (V y)) : ℝ) - inner ℝ (U y) (V y)) x (W x)| < δ)

/-- Quoted: Joyce, *Compact Riemannian 7-manifolds with holonomy `G₂`. II*, Proposition 1.1.1: a
closed manifold with a torsion-free `G₂`-structure has the holonomy group `G₂` if and only if its
fundamental group is finite. -/
def JoyceFundamentalGroup : Prop :=
  ∀ (M : Type w) [MetricSpace M], IsClosedTorsionFreeG2 M →
    (IsClosedG2 M ↔ ∀ x : M, Finite (FundamentalGroup M x))

/-- The conclusion of `AndersonSmooth` for one of the Riemannian structures of `M i`. -/
theorem AndersonSmooth.exists_structure {n : ℕ} (h : AndersonSmooth.{w, w'} n)
    {M : ℕ → Type w} [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] {X : Type w'} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    {f : ∀ i, M i → X} {ε : ℕ → ℝ} {v : ℝ≥0∞} (hM : ∀ i, IsClosedRicciFlat n (M i))
    (hε : Tendsto ε atTop (𝓝 0)) (hf : ∀ i, IsApproxIsometry (ε i) (f i)) (hv : 0 < v)
    (hV : ∀ i, v ≤ vol n (M i) univ) (hX : ∀ x : X, IsRegularPoint.{w'} n x) :
    HasRiemannianStructure n X (RicciFlat (𝓡 n) X ∧
      ∀ s : Finset (∀ x : X, TangentSpace (𝓡 n) x), (∀ U ∈ s, ContMDiff (𝓡 n) (𝓡 n).tangent ∞
        fun x => (⟨x, U x⟩ : TangentBundle (𝓡 n) X)) → ∀ δ > 0, ∀ᶠ i in atTop,
      HasRiemannianStructure n (M i) (∃ Φ : X ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M i,
        ∀ U ∈ s, ∀ V ∈ s, (∀ x, |(inner ℝ (mfderiv (𝓡 n) (𝓡 n) Φ x (U x))
            (mfderiv (𝓡 n) (𝓡 n) Φ x (V x)) : ℝ) - inner ℝ (U x) (V x)| < δ) ∧
          ∀ W ∈ s, ∀ x, |mvfderiv (𝓡 n) (fun y => (inner ℝ (mfderiv (𝓡 n) (𝓡 n) Φ y (U y))
            (mfderiv (𝓡 n) (𝓡 n) Φ y (V y)) : ℝ) - inner ℝ (U y) (V y)) x (W x)| < δ)) := by
  obtain ⟨i1, i2, i3, i4, i5, h1, h2⟩ := h M X f ε v hM hε hf hv hV hX
  refine ⟨i1, i2, i3, i4, i5, h1, fun s hs δ hδ => ?_⟩
  filter_upwards [h2 s hs δ hδ] with i hi
  obtain ⟨-, -, j1, j2, j3, j4, j5, -⟩ := hM i
  exact ⟨j1, j2, j3, j4, j5, hi⟩

end
