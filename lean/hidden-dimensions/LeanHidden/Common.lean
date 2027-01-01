import Geomlib.Analysis.BesselZero
import Geomlib.Manifold.Riemannian.Hypersurface
import Geomlib.Spectral.LimitSpaces
import Geomlib.Spectral.RadialProfile

/-!
# The number `m`, its bound, and the quoted theorems

Every quoted theorem is a definition of type `Prop` with its source. A theorem that uses it has it
as a named hypothesis.
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure
open scoped ENNReal NNReal Topology Manifold ContDiff

noncomputable section

universe w w'

/-- **The number `m = √λ₁ · V^{1/n}`** of formula (1.1). -/
def massNumber (n : ℕ) (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] : ℝ :=
  √(firstEigenvalue (vol n X)) * (vol n X).real univ ^ (1 / n : ℝ)

/-- **The bound `m*_n = j_n ω_n^{1/n}`** of formula (1.3). -/
def massBound (n : ℕ) : ℝ := besselZero n * omega n ^ (1 / n : ℝ)

/-- The inequality of Bishop and Gromov, proved in `LeanHidden/Geodesics.lean`. -/
def BishopGromov (n : ℕ) : Prop :=
  ∀ (M : Type w) [MetricSpace M] [MeasurableSpace M] [BorelSpace M],
    IsClosedRicciNonneg n M → ∀ p : M, IsBishopGromovAt n (vol n M) p

/-- Quoted: the equality case of Bishop and Gromov, for closed manifolds and for their non-collapsed
limits (De Philippis and Gigli, Corollary 1.7). A closed manifold is the limit of the constant
sequence; for closed manifolds it is proved in `LeanHidden/Manifold.lean`. -/
def VolumeRigidity (n : ℕ) : Prop :=
  ∀ (X : Type w') [MetricSpace X] [MeasurableSpace X] [BorelSpace X],
    IsNoncollapsedLimit.{w, w'} n X → ∀ (p : X) (r : ℝ), 0 < r →
      (vol n X).real (ball p r) = omega n * r ^ n → IsEuclideanBall n p (r / 2)

/-- Quoted: Bishop and Gromov for `RCD(0, n)` spaces: K.-T. Sturm, *On the geometry of metric
measure spaces. II*, Acta Math. 196 (2006), Theorem 2.3, for the measures of spheres; the inequality
for annuli follows by integration. -/
def BishopGromovRCD (n : ℕ) : Prop :=
  ∀ (X : Type w) [MetricSpace X] [MeasurableSpace X] [BorelSpace X],
    IsNoncollapsedRCDZero n X → ∀ p : X, IsBishopGromovAt n (vol n X) p

/-- The inequality of Heintze and Karcher for minimal hypersurfaces and `Ric ≥ 0`, proved in
`LeanHidden/HeintzeKarcher.lean`. -/
def HeintzeKarcher (n : ℕ) : Prop :=
  ∀ (M : Type w) [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M],
    RicciNonneg (𝓡 n) M → ∀ S : Set M, IsHypersurface (𝓡 n) S → IsMinimal (𝓡 n) S →
      (∀ r s, 0 ≤ r → r ≤ s → vol n M {x | r < infDist x S ∧ infDist x S ≤ s} ≤
        2 * vol (n - 1) M S * ENNReal.ofReal (s - r)) ∧
      ∀ D, IsDomainWithBoundary (𝓡 n) D S → ∀ r s, 0 ≤ r → r ≤ s →
        vol n M (D ∩ {x | r < infDist x S ∧ infDist x S ≤ s}) ≤
          vol (n - 1) M S * ENNReal.ofReal (s - r) ∧
        vol n M (Dᶜ ∩ {x | r < infDist x S ∧ infDist x S ≤ s}) ≤
          vol (n - 1) M S * ENNReal.ofReal (s - r)

/-- Quoted: Colding's theorem on the convergence of volumes: T. H. Colding, *Ricci curvature and
volume convergence*, Ann. of Math. 145 (1997); Cheeger and Colding, *On the structure of spaces with
Ricci curvature bounded below. I*, Theorem 5.9; De Philippis and Gigli, *Non-collapsed spaces with
Ricci curvature bounded from below*, Theorems 1.2 and 1.3. -/
def ColdingVolume (n : ℕ) : Prop :=
  ∀ (M : ℕ → Type w) [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] (X : Type w') [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (f : ∀ i, M i → X) (ε : ℕ → ℝ) (v : ℝ≥0∞),
    (∀ i, IsClosedRicciNonneg n (M i)) → Tendsto ε atTop (𝓝 0) →
    (∀ i, IsApproxIsometry (ε i) (f i)) → 0 < v → (∀ i, v ≤ vol n (M i) univ) →
    ∀ (x : ∀ i, M i) (y : X), Tendsto (fun i => f i (x i)) atTop (𝓝 y) → ∀ r > 0,
      Tendsto (fun i => vol n (M i) (closedBall (x i) r)) atTop (𝓝 (vol n X (closedBall y r)))
