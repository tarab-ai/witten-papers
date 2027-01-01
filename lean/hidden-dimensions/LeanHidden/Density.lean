import LeanHidden.Geodesics
import Geomlib.Manifold.Riemannian.HausdorffVolume
import Geomlib.Spectral.BishopGromovLimit
import LeanHidden.OnePoint

/-!
# Corollary 2.2: the bound with the density of a point

Context: pure mathematics (spectral geometry). Corollary 2.2 of the paper "One limit for the hidden
dimensions": first the general form, where the only facts about the space are the inequality of
Bishop and Gromov for annuli round one point and the density of this point; then the spaces of
type (a), non-collapsed limits of closed manifolds with `Ric ≥ 0`, and of type (b), non-collapsed
`RCD(0, n)` spaces. In both cases the existence of the density in `(0, 1]` is a part of the theorem.

The spaces of type (c) are in other files. Closed orbifolds with `Ric ≥ 0` are defined in
`Geomlib/Metric/Orbifold.lean`, and the corollary for them is `corollary_2_2_c` in
`LeanHidden/Orbifold.lean`. For the flat orbifolds `ℝⁿ / Γ` the statement is
`FlatOrbifold.corollary_2_2_flat` in `LeanHidden/Flat/Density.lean`; nothing is assumed there.
Stratified spaces that are not orbifolds are not defined in Lean. For every space with the
inequality of Bishop and Gromov at the point `p` there is the general form
`massNumber_le_of_isBishopGromovAt`.

Quoted theorems, as named hypotheses: `ColdingVolume` for type (a); `BishopGromovRCD` and
`VolumeBallRCD` for type (b).
-/

open MeasureTheory Set Filter Metric MetricMeasure
open scoped ENNReal Topology

universe w w'

/-- **Corollary 2.2, the general form.** The only facts about the space `X` are the inequality of
Bishop and Gromov for annuli round `p`, and the density `d` of `p`. -/
theorem massNumber_le_of_isBishopGromovAt {n : ℕ} (hn : 0 < n) {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : X} {d : ℝ}
    (h : IsBishopGromovAt n (vol n X) p) (hd : HasDensityAt n (vol n X) p d) :
    massNumber n X ≤ massBound n * d ^ (1 / n : ℝ) := by
  have hd0 := hd.nonneg
  have h1 : massNumber n X ≤ besselZero n * (d * omega n) ^ (1 / n : ℝ) :=
    massNumber_le_of_firstEigenvalue_le hn (besselZero_pos hn).le
      (mul_nonneg hd0 (omega_pos n).le) fun h2 _ => by
        exact firstEigenvalue_le_of_isBishopGromovAt hn h hd h2
  rw [Real.mul_rpow hd0 (omega_pos n).le] at h1
  rw [massBound]
  linarith

/-- In a closed manifold with `Ric ≥ 0` a ball has at most the volume of a Euclidean ball. -/
theorem IsClosedRicciNonneg.vol_closedBall_le {n : ℕ} (hn : 0 < n)
    {M : Type w} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (hM : IsClosedRicciNonneg n M) (x : M) {r : ℝ} (hr : 0 < r) :
    vol n M (closedBall x r) ≤ ENNReal.ofReal (omega n * r ^ n) := by
  have h1 := hM.isFiniteMeasure_vol
  have h2 := (bishopGromov _ M hM x).measureReal_closedBall_le hn (hM.hasDensityAt x) hr
  rw [one_mul, measureReal_def] at h2
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (mul_nonneg (omega_pos n).le (pow_nonneg hr.le _))).2 h2

/-- Quoted: G. De Philippis, N. Gigli, *Non-collapsed spaces with Ricci curvature bounded from
below*, arXiv 1708.02060, Corollary 1.7, inequality (1.3): in a non-collapsed `RCD(0, n)` space a
ball of radius `r` has at most the volume `ω r^n`. (By Bishop and Gromov this is the same as
Corollary 2.14 there for `K = 0`: every point has a density, and it is at most `1`.) -/
def VolumeBallRCD (n : ℕ) : Prop :=
  ∀ (X : Type w) [MetricSpace X] [MeasurableSpace X] [BorelSpace X],
    IsNoncollapsedRCDZero n X → ∀ (p : X) (r : ℝ), 0 < r →
      vol n X (ball p r) ≤ ENNReal.ofReal (omega n * r ^ n)

section singular

variable {n : ℕ} {X : Type w'} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- For a non-collapsed limit of closed manifolds with `Ric ≥ 0`: the volume is finite and positive,
the inequality of Bishop and Gromov holds at every point, and every point has a density in
`(0, 1]`. -/
theorem IsNoncollapsedLimit.isBishopGromovAt (hn : 0 < n)
    (colding : ColdingVolume.{w, w'} n) (hX : IsNoncollapsedLimit.{w, w'} n X) (p : X) :
    IsFiniteMeasure (vol n X) ∧ 0 < (vol n X).real univ ∧ IsBishopGromovAt n (vol n X) p ∧
      ∃ d ∈ Ioc (0 : ℝ) 1, HasDensityAt n (vol n X) p d := by
  obtain ⟨hc, -, M, _, _, _, f, ε, v, hM, hε, hf, hv, hV⟩ := hX
  have hω := omega_pos n
  have hfin := fun i => (hM i).isFiniteMeasure_vol
  -- a bound for the diameters
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 < D ∧ ∀ a b : X, dist a b ≤ D := by
    obtain ⟨D, hD⟩ := isBounded_iff.1 (isCompact_univ (X := X)).isBounded
    exact ⟨max D 1, lt_max_of_lt_right one_pos, fun a b =>
      (hD (mem_univ a) (mem_univ b)).trans (le_max_left _ _)⟩
  have hD1 : 0 < D + 1 := by linarith
  have hball : closedBall p (D + 1) = univ := eq_univ_of_forall fun a =>
    mem_closedBall.2 ((hD a p).trans (by linarith))
  choose x hx using fun i => (hf i).exists_dist_le p
  have hball' : ∀ᶠ i in atTop, closedBall (x i) (D + 1) = univ := by
    filter_upwards [hε.eventually (gt_mem_nhds one_pos)] with i hi
    refine eq_univ_of_forall fun a => mem_closedBall.2 ?_
    have h1 := (abs_le.1 ((hf i).abs_dist_sub_le a (x i))).1
    linarith [hD (f i a) (f i (x i))]
  -- convergence of the volumes of balls
  have hxp : Tendsto (fun i => f i (x i)) atTop (𝓝 p) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun i => dist_nonneg) hx hε)
  have hcol := colding M X f ε v hM hε hf hv hV x p hxp
  have hle : ∀ r, 0 < r → vol n X (closedBall p r) ≤ ENNReal.ofReal (omega n * r ^ n) := fun r hr =>
    le_of_tendsto' (hcol r hr) fun i => (hM i).vol_closedBall_le hn (x i) hr
  have hXfin : IsFiniteMeasure (vol n X) := ⟨by
    rw [← hball]
    exact (hle _ hD1).trans_lt ENNReal.ofReal_lt_top⟩
  have hXpos : 0 < (vol n X).real univ := by
    refine ENNReal.toReal_pos (hv.trans_le ?_).ne' (measure_ne_top _ _)
    rw [← hball]
    refine ge_of_tendsto (hcol _ hD1) ?_
    filter_upwards [hball'] with i hi
    rw [hi]
    exact hV i
  have h0 : vol n X {p} = 0 := (nullSingletonClass_vol hn X).measure_singleton p
  have hBG : IsBishopGromovAt n (vol n X) p :=
    IsBishopGromovAt.of_tendsto (l := atTop) (y := x) h0
      (fun i => (nullSingletonClass_vol hn (M i)).measure_singleton (x i))
      (fun i => bishopGromov _ _ (hM i) (x i)) fun r hr =>
        (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (hcol r hr)
  obtain ⟨d, hd1, hd, hdle⟩ := hBG.exists_hasDensityAt hn h0 (C := 1) fun r hr => by
    rw [one_mul]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hle r hr)
  refine ⟨hXfin, hXpos, hBG, d, ⟨?_, hd1⟩, hd⟩
  refine lt_of_lt_of_le ?_ (hdle _ hD1)
  rw [hball]
  positivity

/-- **Corollary 2.2**, spaces of type (a). -/
theorem corollary_2_2_a (hn : 0 < n)
    (colding : ColdingVolume.{w, w'} n) (hX : IsNoncollapsedLimit.{w, w'} n X) (p : X) :
    ∃ d ∈ Ioc (0 : ℝ) 1, HasDensityAt n (vol n X) p d ∧
      massNumber n X ≤ massBound n * d ^ (1 / n : ℝ) := by
  obtain ⟨-, -, h, d, hd, hd'⟩ := hX.isBishopGromovAt hn colding p
  exact ⟨d, hd, hd', massNumber_le_of_isBishopGromovAt hn h hd'⟩

/-- In a non-collapsed `RCD(0, n)` space every point has a density in `(0, 1]`. -/
theorem IsNoncollapsedRCDZero.exists_hasDensityAt (hn : 0 < n)
    (bishop_gromov : BishopGromovRCD.{w'} n) (volume_ball : VolumeBallRCD.{w'} n)
    (hX : IsNoncollapsedRCDZero n X) (p : X) :
    ∃ d ∈ Ioc (0 : ℝ) 1, HasDensityAt n (vol n X) p d := by
  have hω := omega_pos n
  have hfin : IsFiniteMeasure (vol n X) := ⟨hX.2.2.1.lt_top⟩
  have h0 : vol n X {p} = 0 := (nullSingletonClass_vol hn X).measure_singleton p
  -- closed balls
  have hle (r : ℝ) (hr : 0 < r) : (vol n X).real (closedBall p r) ≤ 1 * (omega n * r ^ n) := by
    rw [one_mul]
    have h1 : Tendsto (fun s : ℝ => omega n * s ^ n) (𝓝[>] r) (𝓝 (omega n * r ^ n)) :=
      (by fun_prop : Continuous fun s : ℝ => omega n * s ^ n).continuousWithinAt
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 < s := hr.trans hs
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono (closedBall_subset_ball hs)).trans (volume_ball X hX p s hs0))
  obtain ⟨d, hd1, hd, hdle⟩ := (bishop_gromov X hX p).exists_hasDensityAt hn h0 hle
  refine ⟨d, ⟨lt_of_lt_of_le ?_ (hdle 1 one_pos), hd1⟩, hd⟩
  have h2 : 0 < (vol n X).real (closedBall p 1) := ENNReal.toReal_pos
    (fun h => hX.2.2.2.1 p 1 one_pos (measure_mono_null ball_subset_closedBall h))
    (measure_ne_top _ _)
  positivity

/-- **Corollary 2.2**, spaces of type (b). -/
theorem corollary_2_2_b (hn : 0 < n) (bishop_gromov : BishopGromovRCD.{w'} n)
    (volume_ball : VolumeBallRCD.{w'} n) (hX : IsNoncollapsedRCDZero n X) (p : X) :
    ∃ d ∈ Ioc (0 : ℝ) 1, HasDensityAt n (vol n X) p d ∧
      massNumber n X ≤ massBound n * d ^ (1 / n : ℝ) := by
  obtain ⟨d, hd, hd'⟩ := hX.exists_hasDensityAt hn bishop_gromov volume_ball p
  exact ⟨d, hd, hd', massNumber_le_of_isBishopGromovAt hn (bishop_gromov X hX p) hd'⟩

end singular

/-- A closed manifold with `Ric ≥ 0` is a non-collapsed limit, of the constant sequence. So
Corollary 2.2 (a) contains the inequality of Theorem 2.1. -/
theorem IsClosedRicciNonneg.isNoncollapsedLimit {n : ℕ} {M : Type w} [MetricSpace M]
    (hM : IsClosedRicciNonneg n M) : IsNoncollapsedLimit.{w, w} n M := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h2 := hM.isOpenPosMeasure_vol
  have h3 : ConnectedSpace M := hM.2.1
  exact ⟨hM.1, inferInstance, fun _ => M, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => id, fun _ => 0, vol n M univ, fun _ => hM, tendsto_const_nhds,
    fun _ => ⟨fun a b => by simp, fun b => ⟨b, by simp⟩⟩,
    isOpen_univ.measure_pos _ univ_nonempty, fun _ => le_rfl⟩
