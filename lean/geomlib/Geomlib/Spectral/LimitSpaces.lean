/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.HausdorffVolume
import Geomlib.Metric.GromovCompactness
import Geomlib.Spectral.BishopGromovLimit
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Limits of closed manifolds with `Ric ≥ 0`, and `RCD(0, n)` spaces

Definitions: approximations in the sense of Gromov and Hausdorff, non-collapsed limits of closed
manifolds with `Ric ≥ 0`, non-collapsed `RCD(0, n)` spaces, Euclidean balls.

## Main statement

* `exists_subseq_isNoncollapsedLimit`: closed manifolds with `Ric ≥ 0`, bounded diameter and volume
  at least `v > 0` have a subsequence with a non-collapsed limit. The inequality of Bishop and
  Gromov is a hypothesis.
-/

open MeasureTheory Set Filter Metric MetricMeasure
open scoped ENNReal NNReal Topology Manifold

noncomputable section

universe w w'

/-- `f` is an `ε`-approximation in the sense of Gromov and Hausdorff. -/
structure IsApproxIsometry {A B : Type*} [MetricSpace A] [MetricSpace B] (ε : ℝ) (f : A → B) :
    Prop where
  abs_dist_sub_le : ∀ a a', |dist (f a) (f a') - dist a a'| ≤ ε
  exists_dist_le : ∀ b, ∃ a, dist (f a) b ≤ ε

/-- **Type (a)**: `X` is a non-collapsed Gromov-Hausdorff limit of closed `n`-manifolds with
`Ric ≥ 0`. -/
def IsNoncollapsedLimit (n : ℕ) (X : Type w') [MetricSpace X] : Prop :=
  CompactSpace X ∧ Nonempty X ∧ ∃ (M : ℕ → Type w) (_ : ∀ i, MetricSpace (M i))
    (_ : ∀ i, MeasurableSpace (M i)) (_ : ∀ i, BorelSpace (M i)) (f : ∀ i, M i → X) (ε : ℕ → ℝ)
    (v : ℝ≥0∞), (∀ i, IsClosedRicciNonneg n (M i)) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ i, IsApproxIsometry (ε i) (f i)) ∧ 0 < v ∧ ∀ i, v ≤ vol n (M i) univ

section rcd

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The functional `∫ ρ^{1 - 1/N} dμ` for `ρ = dν/dμ`: minus the Rényi entropy. -/
def renyi (N : ℝ) (μ ν : Measure X) : ℝ≥0∞ := ∫⁻ x, ν.rnDeriv μ x ^ (1 - 1 / N) ∂μ

/-- **The curvature-dimension condition `CD(0, n)`** of Sturm (and Lott and Villani) for a compact
space: any two absolutely continuous probability measures are joined by a geodesic of the
Wasserstein space, here a measure `Q` on the geodesics `γ : [0, 1] → X`, along which the entropies
`-∫ ρ^{1 - 1/N} dμ`, `N ≥ n`, are convex. -/
def IsCDZero (n : ℕ) (μ : Measure X) : Prop :=
  ∀ ν₀ ν₁ : Measure X, IsProbabilityMeasure ν₀ → IsProbabilityMeasure ν₁ → ν₀ ≪ μ → ν₁ ≪ μ →
    ∃ Q : Measure (unitInterval → X), IsProbabilityMeasure Q ∧
      Q.map (fun γ => γ 0) = ν₀ ∧ Q.map (fun γ => γ 1) = ν₁ ∧
      (∀ s t : unitInterval, ∀ᵐ γ ∂Q,
        dist (γ s) (γ t) = |(s : ℝ) - t| * dist (γ 0) (γ 1)) ∧
      -- `Q` is optimal
      (∀ q : Measure (X × X), q.map Prod.fst = ν₀ → q.map Prod.snd = ν₁ →
        ∫⁻ γ, edist (γ 0) (γ 1) ^ 2 ∂Q ≤ ∫⁻ z, edist z.1 z.2 ^ 2 ∂q) ∧
      ∀ t : unitInterval, Q.map (fun γ => γ t) ≪ μ ∧ ∀ N : ℝ, n ≤ N → 1 ≤ N →
        ENNReal.ofReal (1 - t) * renyi N μ ν₀ + ENNReal.ofReal t * renyi N μ ν₁ ≤
          renyi N μ (Q.map fun γ => γ t)

/-- Cheeger's energy of a function in `L²`: the relaxation of `∫ lip(u)² dμ`. -/
def cheegerEnergy (μ : Measure X) (f : Lp ℝ 2 μ) : ℝ≥0∞ :=
  ⨅ (u : ℕ → X → ℝ) (_ : ∀ k, ∃ K, LipschitzWith K (u k))
    (_ : Tendsto (fun k => eLpNorm (fun x => u k x - f x) 2 μ) atTop (𝓝 0)),
    liminf (fun k => ∫⁻ x, lipAt (u k) x ^ 2 ∂μ) atTop

/-- **Type (b)**: `X` with its Hausdorff measure is a compact non-collapsed `RCD(0, n)` space:
`CD(0, n)`, and Cheeger's energy is a quadratic form. -/
def IsNoncollapsedRCDZero (n : ℕ) (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    Prop :=
  CompactSpace X ∧ Nonempty X ∧ vol n X univ ≠ ⊤ ∧ (∀ (x : X), ∀ r > 0, vol n X (ball x r) ≠ 0) ∧
    IsCDZero n (vol n X) ∧
    ∀ f g : Lp ℝ 2 (vol n X), cheegerEnergy _ (f + g) + cheegerEnergy _ (f - g) =
      2 * cheegerEnergy _ f + 2 * cheegerEnergy _ g

end rcd

/-- The open ball of radius `ρ` round `p` is isometric to the open ball of `ℝⁿ`, for the distance
of `X`. -/
def IsEuclideanBall (n : ℕ) {X : Type*} [MetricSpace X] (p : X) (ρ : ℝ) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin n) → X, φ 0 = p ∧ φ '' ball 0 ρ = ball p ρ ∧
    ∀ x ∈ ball 0 ρ, ∀ y ∈ ball 0 ρ, dist (φ x) (φ y) = dist x y

/-! ### Compactness -/

/-- **Compactness of the closed manifolds with `Ric ≥ 0`**, volume at least `v > 0` and bounded
diameter: a subsequence converges to a non-collapsed limit, which is again a length space. The
inequality of Bishop and Gromov for the manifolds is the hypothesis `hBG`. -/
theorem exists_subseq_isNoncollapsedLimit {n : ℕ} (hn : 0 < n) (M : ℕ → Type w)
    [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    (hM : ∀ i, IsClosedRicciNonneg n (M i)) (hBG : ∀ i p, IsBishopGromovAt n (vol n (M i)) p)
    {D v : ℝ} (hD : ∀ i, ∀ x y : M i, dist x y ≤ D) (hv : 0 < v)
    (hV : ∀ i, v ≤ (vol n (M i)).real univ) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X) (_ : CompactSpace X)
      (φ : ℕ → ℕ) (ε : ℕ → ℝ) (f : ∀ i, M (φ i) → X), StrictMono φ ∧
      IsNoncollapsedLimit.{w, 0} n X ∧ HasIntermediatePoints X ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ i, IsApproxIsometry (ε i) (f i) := by
  have hc : ∀ i, CompactSpace (M i) := fun i => (hM i).1
  have hconn : ∀ i, ConnectedSpace (M i) := fun i => (hM i).2.1
  have hfin := fun i => (hM i).isFiniteMeasure_vol
  obtain ⟨X, hX1, hX2, hX3, φ, ε, f, hφ, hε, hf⟩ := exists_subseq_approx_of_card_le M hD
    (N := fun ε => ⌊(3 * max D ε / ε) ^ n⌋₊) fun ε hε i s hs =>
      Nat.le_floor (card_le_of_isBishopGromovAt hn (hBG i)
        (fun p => (nullSingletonClass_vol hn (M i)).measure_singleton p) (hv.trans_le (hV i))
        (fun x y => (hD i x y).trans (le_max_left _ _)) hε (le_max_right _ _) s hs)
  let : MeasurableSpace X := borel X
  have hB : BorelSpace X := ⟨rfl⟩
  have hf' : ∀ i, IsApproxIsometry (ε i) (f i) := fun i => ⟨(hf i).1, (hf i).2⟩
  have hlen : ∀ i, HasIntermediatePoints (M (φ i)) := fun i => by
    obtain ⟨-, -, _, _, _, _, _, -⟩ := hM (φ i)
    exact IsRiemannianManifold.hasIntermediatePoints (𝓡 n) (M (φ i))
  refine ⟨X, hX1, _, hB, hX2, φ, ε, f, hφ, ⟨hX2, hX3, fun i => M (φ i), fun _ => inferInstance,
    fun _ => inferInstance, fun _ => inferInstance, f, ε, ENNReal.ofReal v, fun i => hM (φ i), hε,
    hf', ENNReal.ofReal_pos.2 hv, fun i => ?_⟩,
    .of_approx hε f (fun i => (hf i).1) (fun i => (hf i).2) hlen, hε, hf'⟩
  exact ENNReal.ofReal_le_of_le_toReal (hV (φ i))
