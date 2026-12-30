/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sobolev.WeakFDeriv

/-!
# Approximation of a map of class `C¹` by smooth maps

A map `u` of class `C¹` on a finite dimensional space is the limit of smooth maps, together with its
derivative, uniformly on compact sets. The smooth maps are mollifications of `u`, so they have the
periods of `u`.

## Main statements

* `ContDiffBump.tendstoLocallyUniformly_mollify`: the mollifications of a continuous function
  converge locally uniformly.
* `ContDiff.fderiv_mollify`: the derivative of the mollification of a map of class `C¹` is the
  mollification of the derivative.
* `ContDiff.exists_seq_tendstoLocallyUniformly`: the approximation.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

section mollify

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → G}

/-- The mollifications of a continuous function converge locally uniformly. -/
theorem ContDiffBump.tendstoLocallyUniformly_mollify {ι : Type*} {l : Filter ι}
    {β : ι → ContDiffBump (0 : E)} (hβ : Tendsto (fun i => (β i).rOut) l (𝓝 0))
    (hu : Continuous u) : TendstoLocallyUniformly (fun i => (β i).mollify μ u) u l := by
  refine Metric.tendstoLocallyUniformly_iff.2 fun ε hε x => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hu x (ε / 4) (by positivity)
  refine ⟨ball x (δ / 2), ball_mem_nhds x (half_pos hδ), ?_⟩
  filter_upwards [hβ.eventually_lt_const (half_pos hδ)] with i hi y hy
  have h1 : dist (u y) (u x) < ε / 4 := h y (hy.trans (half_lt_self hδ))
  rw [dist_comm]
  refine (ContDiffBump.dist_normed_convolution_le hu.aestronglyMeasurable (ε := ε / 2)
    fun z hz => ?_).trans_lt (half_lt_self hε)
  have h2 : dist (u z) (u x) < ε / 4 :=
    h z ((dist_triangle z y x).trans_lt (by linarith [mem_ball.1 hz, mem_ball.1 hy]))
  linarith [dist_triangle_right (u z) (u y) (u x)]

/-- The derivative of the mollification of a map of class `C¹` is the mollification of the
derivative. -/
theorem ContDiff.fderiv_mollify (hu : ContDiff ℝ 1 u) (β : ContDiffBump (0 : E)) :
    fderiv ℝ (β.mollify μ u) = β.mollify μ (fderiv ℝ u) :=
  (HasWeakFDeriv.of_contDiffOn isOpen_univ hu.contDiffOn).fderiv_mollify β

end mollify

/-- **Approximation of a map of class `C¹` by smooth maps**, together with its derivative, uniformly
on compact sets. The approximations have the periods of the map. -/
theorem ContDiff.exists_seq_tendstoLocallyUniformly {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {u : E → G} (hu : ContDiff ℝ 1 u) :
    ∃ v : ℕ → E → G, (∀ n, ContDiff ℝ ∞ (v n)) ∧ TendstoLocallyUniformly v u atTop ∧
      TendstoLocallyUniformly (fun n => fderiv ℝ (v n)) (fderiv ℝ u) atTop ∧
      ∀ l, (∀ x, u (x + l) = u x) → ∀ n x, v n (x + l) = v n x := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let β : ℕ → ContDiffBump (0 : E) := fun k =>
    ⟨1 / (k + 1 : ℝ) / 2, 1 / (k + 1 : ℝ), by positivity, half_lt_self (by positivity)⟩
  have hβ : Tendsto (fun k => (β k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun k => (β k).mollify Measure.addHaar u,
    fun k => (β k).contDiff_mollify hu.continuous.locallyIntegrable,
    ContDiffBump.tendstoLocallyUniformly_mollify hβ hu.continuous, ?_, fun l hl k x => ?_⟩
  · simp only [hu.fderiv_mollify]
    exact ContDiffBump.tendstoLocallyUniformly_mollify hβ (hu.continuous_fderiv one_ne_zero)
  · simp only [ContDiffBump.mollify_apply]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [show x + l - t = x - t + l by abel, hl]

/-- The function `x |x|` is of class `C¹` and not of class `C²`. Its derivative `2 |x|` is a locally
uniform limit of derivatives of smooth functions. -/
example : ∃ v : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (v n)) ∧
    TendstoLocallyUniformly v (fun x => x * |x|) atTop ∧
    ∀ x, Tendsto (fun n => deriv (v n) x) atTop (𝓝 (2 * |x|)) := by
  have h (x : ℝ) : HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x := by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hasDerivAt_iff_tendsto_slope]
      refine Tendsto.congr' (f₁ := fun x : ℝ => |x|) ?_
        ((continuous_abs.tendsto' 0 (2 * |0|) (by simp)).mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy : y ≠ 0 := hy
      simp [slope, hy]
    · refine ((hasDerivAt_id x).mul (hasDerivAt_abs hx)).congr_deriv ?_
      rw [id, one_mul, two_mul, mul_comm x, sign_mul_self]
  have h1 : ContDiff ℝ 1 fun x : ℝ => x * |x| :=
    contDiff_one_iff_deriv.2 ⟨fun x => (h x).differentiableAt, by
      rw [show deriv (fun x : ℝ => x * |x|) = fun x => 2 * |x| from funext fun x => (h x).deriv]
      fun_prop⟩
  obtain ⟨v, h2, h3, h4, -⟩ := h1.exists_seq_tendstoLocallyUniformly
  refine ⟨v, h2, h3, fun x => ?_⟩
  have h5 := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto _).comp
    ((tendstoLocallyUniformlyOn_univ.2 h4).tendsto_at (mem_univ x))
  simpa [(h x).hasFDerivAt.fderiv, Function.comp_def] using h5
