/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Density
import Mathlib.Topology.Separation.Connected

/-!
# The number `m` under non-collapsed convergence

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, used in Remark 3.7 and in Proposition 7.4. If
closed manifolds with `Ric ≥ 0` converge without collapse to a compact space, then the volumes
converge (Colding), the limit has finite volume by the inequality of Bishop and Gromov, the lowest
eigenvalues converge (Cheeger and Colding), and so the numbers `m` converge.

## What is quoted

* `ColdingVolume` (in `LeanHidden/Common.lean`) and `CheegerColdingEigenvalue`.

## Main statements

* `vol_univ_ne_top`: the limit has finite volume.
* `tendsto_massNumber`.
-/

open MeasureTheory Filter Set Metric MetricMeasure
open scoped Topology ENNReal

universe w w'

/-- Quoted: J. Cheeger, T. H. Colding, *On the structure of spaces with Ricci curvature bounded
below. III*, J. Differential Geom. 54 (2000), Section 7: the eigenvalues converge under a
non-collapsed limit of closed manifolds with `Ric ≥ 0`. -/
def CheegerColdingEigenvalue (n : ℕ) : Prop :=
  ∀ (M : ℕ → Type w) [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] (X : Type w') [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (f : ∀ i, M i → X) (ε : ℕ → ℝ) (v : ℝ≥0∞),
    (∀ i, IsClosedRicciNonneg n (M i)) → Tendsto ε atTop (𝓝 0) →
    (∀ i, IsApproxIsometry (ε i) (f i)) → 0 < v → (∀ i, v ≤ vol n (M i) univ) →
      Tendsto (fun i => firstEigenvalue (vol n (M i))) atTop (𝓝 (firstEigenvalue (vol n X)))

section limit

variable {n : ℕ} {M : ℕ → Type w} [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {X : Type w'} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {f : ∀ i, M i → X} {ε : ℕ → ℝ} {v : ℝ≥0∞}

/-- The total volumes converge. -/
theorem tendsto_vol_univ (colding : ColdingVolume.{w, w'} n)
    (hM : ∀ i, IsClosedRicciNonneg n (M i)) (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ i, IsApproxIsometry (ε i) (f i)) (hv : 0 < v) (hvol : ∀ i, v ≤ vol n (M i) univ) :
    Tendsto (fun i => vol n (M i) univ) atTop (𝓝 (vol n X univ)) := by
  have hne (i : ℕ) : Nonempty (M i) := (hM i).2.1.toNonempty
  have y : X := f 0 (hne 0).some
  choose x hx using fun i => (hf i).exists_dist_le y
  have h1 : Tendsto (fun i => f i (x i)) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) hx hε)
  set R := diam (univ : Set X) + 1 with hR
  have hb : Bornology.IsBounded (univ : Set X) := isCompact_univ.isBounded
  have h2 := colding M X f ε v hM hε hf hv hvol x y h1 R (by positivity)
  have h3 : closedBall y R = univ := eq_univ_of_forall fun z =>
    (dist_le_diam_of_mem hb (mem_univ z) (mem_univ y)).trans (by linarith)
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [hε.eventually_le_const one_pos] with i hi
  congr 1
  refine eq_univ_of_forall fun a => ?_
  have h4 := (abs_le.1 ((hf i).abs_dist_sub_le a (x i))).1
  have h5 := dist_le_diam_of_mem hb (mem_univ (f i a)) (mem_univ (f i (x i)))
  rw [mem_closedBall]
  linarith

/-- A closed manifold of dimension `0` is a point. -/
private theorem vol_univ_le_one {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (hM : IsClosedRicciNonneg 0 M) : vol 0 M univ ≤ 1 := by
  obtain ⟨-, h1, h2, -⟩ := hM
  have h3 : DiscreteTopology M := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) M
  have h4 : Subsingleton M := PreconnectedSpace.trivial_of_discrete
  obtain ⟨x⟩ := h1.toNonempty
  have h5 : (univ : Set M) = {x} := (subsingleton_univ).eq_singleton_of_mem (mem_univ x)
  rw [h5, vol, Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton]

/-- The limit has finite volume, by the inequality of Bishop and Gromov for the manifolds. -/
theorem vol_univ_ne_top (colding : ColdingVolume.{w, w'} n)
    (hM : ∀ i, IsClosedRicciNonneg n (M i)) (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ i, IsApproxIsometry (ε i) (f i)) (hv : 0 < v) (hvol : ∀ i, v ≤ vol n (M i) univ) :
    vol n X univ ≠ ∞ := by
  have h1 := tendsto_vol_univ colding hM hε hf hv hvol
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ((le_of_tendsto' h1 fun i => vol_univ_le_one (hM i)).trans_lt ENNReal.one_lt_top).ne
  have hb : Bornology.IsBounded (univ : Set X) := isCompact_univ.isBounded
  set R := diam (univ : Set X) + 1 with hR
  have hR0 : 0 < R := by positivity
  refine ((le_of_tendsto h1 ?_).trans_lt
    (ENNReal.ofReal_lt_top (r := omega n * R ^ n))).ne
  filter_upwards [hε.eventually_le_const one_pos] with i hi
  obtain ⟨x⟩ := (hM i).2.1.toNonempty
  have h2 : closedBall x R = univ := eq_univ_of_forall fun a => by
    have h3 := (abs_le.1 ((hf i).abs_dist_sub_le a x)).1
    have h4 := dist_le_diam_of_mem hb (mem_univ (f i a)) (mem_univ (f i x))
    rw [mem_closedBall]
    linarith
  rw [← h2]
  exact (hM i).vol_closedBall_le hn x hR0

/-- **The numbers `m` converge** under non-collapsed convergence of closed manifolds with `Ric ≥ 0`
to a compact space. -/
theorem tendsto_massNumber (colding : ColdingVolume.{w, w'} n)
    (cheeger_colding : CheegerColdingEigenvalue.{w, w'} n)
    (hM : ∀ i, IsClosedRicciNonneg n (M i)) (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ i, IsApproxIsometry (ε i) (f i)) (hv : 0 < v) (hvol : ∀ i, v ≤ vol n (M i) univ) :
    Tendsto (fun i => massNumber n (M i)) atTop (𝓝 (massNumber n X)) := by
  have h1 := cheeger_colding M X f ε v hM hε hf hv hvol
  have hX := vol_univ_ne_top colding hM hε hf hv hvol
  have h2 := (ENNReal.tendsto_toReal hX).comp (tendsto_vol_univ colding hM hε hf hv hvol)
  exact ((Real.continuous_sqrt.tendsto _).comp h1).mul
    (h2.rpow_const (Or.inr (by positivity)))

end limit
