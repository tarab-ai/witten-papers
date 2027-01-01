/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SpecialFunctions.RadialBessel
import Geomlib.MeasureTheory.SpherePolar
import Geomlib.Spectral.FirstEigenvalue

/-!
# Means over spheres, and radial functions on a ball

`sphereMean w r` is the mean of `w` over the sphere of radius `r` round `0`. For a Lipschitz
function `w` it is Lipschitz, and the square of its derivative is at most the mean of `lip(w)²`.
With the inequality of Poincaré for radial functions this gives: every function on the ball of
radius `L` that depends only on `|y|` is near a constant, with an error that is measured by the
energy of a Lipschitz function near it.

## Main statements

* `lipschitzWith_sphereMean`, `enorm_deriv_sphereMean_le`: the Lipschitz constant and the derivative
  of the mean.
* `lintegral_deriv_sphereMean_le`: the energy of the mean is at most the energy of `w`.
* `lintegral_sphereMean_sub_le`, `exists_lintegral_sphereMean_sub_le`: the distance in `L²` of the
  ball from the mean to a radial function and to a constant.
-/

open MeasureTheory Set Filter Metric Module
open scoped ENNReal NNReal Topology

noncomputable section

namespace MetricMeasure

variable {n : ℕ}

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-- The surface measure of the unit sphere of `ℝⁿ`. -/
abbrev sphereMeasure (n : ℕ) : Measure (sphere (0 : 𝔼 n) 1) := (volume : Measure (𝔼 n)).toSphere

/-- The mean of `w` over the sphere of radius `r` round `0`. -/
def sphereMean (w : 𝔼 n → ℝ) (r : ℝ) : ℝ :=
  ⨍ v : sphere (0 : 𝔼 n) 1, w (r • (v : 𝔼 n)) ∂sphereMeasure n

variable {w : 𝔼 n → ℝ} {K : ℝ≥0} {r : ℝ}

theorem neZero_toSphere (hn : 0 < n) : NeZero (sphereMeasure n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨Measure.toSphere_ne_zero _⟩

theorem integrable_sphere (hw : Continuous w) (r : ℝ) :
    Integrable (fun v : sphere (0 : 𝔼 n) 1 => w (r • (v : 𝔼 n))) (sphereMeasure n) := by
  have : Continuous fun v : sphere (0 : 𝔼 n) 1 => w (r • (v : 𝔼 n)) := by fun_prop
  exact this.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem dist_smul_sphere (r s : ℝ) (v : sphere (0 : 𝔼 n) 1) :
    dist (r • (v : 𝔼 n)) (s • (v : 𝔼 n)) = dist r s := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_of_mem_sphere, mul_one, ← dist_eq_norm]

theorem sphereMean_sub (hw : Continuous w) (r s : ℝ) : sphereMean w r - sphereMean w s =
    ⨍ v : sphere (0 : 𝔼 n) 1, (w (r • (v : 𝔼 n)) - w (s • (v : 𝔼 n))) ∂sphereMeasure n := by
  simp only [sphereMean, average_eq]
  rw [integral_sub (integrable_sphere hw r) (integrable_sphere hw s), smul_sub]

/-- The norm of a mean is at most the mean of the norms. -/
theorem enorm_average_le (f : sphere (0 : 𝔼 n) 1 → ℝ) :
    ‖⨍ v, f v ∂sphereMeasure n‖ₑ ≤ (sphereMeasure n univ)⁻¹ * ∫⁻ v, ‖f v‖ₑ ∂sphereMeasure n := by
  rw [average_eq, eNorm_smul, measureReal_def, ← ENNReal.toReal_inv, Real.eNorm_of_nonneg
    ENNReal.toReal_nonneg]
  gcongr
  · exact ENNReal.ofReal_toReal_le
  · exact eNorm_integral_le_lintegral_eNorm _

theorem inv_toSphere_mul_self (hn : 0 < n) :
    (sphereMeasure n univ)⁻¹ * sphereMeasure n univ = 1 := by
  have := neZero_toSphere hn
  exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.2 this.out) (measure_ne_top _ _)

/-- The mean over spheres of a Lipschitz function is Lipschitz. -/
theorem lipschitzWith_sphereMean (hn : 0 < n) (hw : LipschitzWith K w) :
    LipschitzWith K (sphereMean w) := by
  intro r s
  rw [eDist_eq_eNorm_sub, sphereMean_sub hw.continuous]
  refine (enorm_average_le _).trans ?_
  calc (sphereMeasure n univ)⁻¹ *
        ∫⁻ v : sphere (0 : 𝔼 n) 1, ‖w (r • (v : 𝔼 n)) - w (s • (v : 𝔼 n))‖ₑ ∂sphereMeasure n
      ≤ (sphereMeasure n univ)⁻¹ * ∫⁻ _ : sphere (0 : 𝔼 n) 1, K * edist r s ∂sphereMeasure n := by
        gcongr with v
        rw [← eDist_eq_eNorm_sub]
        refine (hw _ _).trans_eq ?_
        rw [edist_dist, dist_smul_sphere, ← edist_dist]
    _ = K * edist r s := by
        rw [lintegral_const, mul_left_comm, inv_toSphere_mul_self hn, mul_one]

/-- The derivative of the mean is at most the mean of the local Lipschitz constant. -/
theorem enorm_deriv_sphereMean_le (hw : LipschitzWith K w) (r : ℝ) :
    ‖deriv (sphereMean w) r‖ₑ ≤
      (sphereMeasure n univ)⁻¹ *
        ∫⁻ v : sphere (0 : 𝔼 n) 1, lipAt w (r • (v : 𝔼 n)) ∂sphereMeasure n := by
  by_cases hd : DifferentiableAt ℝ (sphereMean w) r
  swap
  · simp [deriv_zero_of_not_differentiableAt hd]
  -- the difference quotients along a sequence
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝[≠] r) ∧ ∀ k, s k ≠ r := by
    have h1 : Tendsto (fun k : ℕ => r + 1 / ((k : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    have h2 : ∀ k : ℕ, r + 1 / ((k : ℝ) + 1) ≠ r := fun k => by
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    exact ⟨_, tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall h2⟩, h2⟩
  set q : ℕ → sphere (0 : 𝔼 n) 1 → ℝ≥0∞ := fun k v =>
    ‖w (s k • (v : 𝔼 n)) - w (r • (v : 𝔼 n))‖ₑ / edist (s k) r
  have hq : ∀ k v, q k v ≤ K := fun k v => by
    refine ENNReal.div_le_of_le_mul ?_
    rw [← eDist_eq_eNorm_sub]
    refine (hw _ _).trans_eq ?_
    rw [edist_dist, dist_smul_sphere, ← edist_dist]
  have hqm : ∀ k, Measurable (q k) := fun k => by
    have := hw.continuous
    exact (by fun_prop : Measurable fun v : sphere (0 : 𝔼 n) 1 =>
      ‖w (s k • (v : 𝔼 n)) - w (r • (v : 𝔼 n))‖ₑ).div_const _
  have h1 : Tendsto (fun k => ‖slope (sphereMean w) r (s k)‖ₑ) atTop
      (𝓝 ‖deriv (sphereMean w) r‖ₑ) :=
    ((hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).comp hs).eNorm
  have h2 : ∀ k, ‖slope (sphereMean w) r (s k)‖ₑ ≤
      (sphereMeasure n univ)⁻¹ * ∫⁻ v, q k v ∂sphereMeasure n := fun k => by
    have h3 : ‖slope (sphereMean w) r (s k)‖ₑ =
        ‖sphereMean w (s k) - sphereMean w r‖ₑ / edist (s k) r := by
      rw [slope_def_field, div_eq_mul_inv, eNorm_mul, eNorm_inv (sub_ne_zero.2 (hs' k)),
        ← div_eq_mul_inv, eDist_eq_eNorm_sub]
    have h4 : ∫⁻ v, q k v ∂sphereMeasure n = (∫⁻ v : sphere (0 : 𝔼 n) 1,
        ‖w (s k • (v : 𝔼 n)) - w (r • (v : 𝔼 n))‖ₑ ∂sphereMeasure n) / edist (s k) r := by
      simp only [q, div_eq_mul_inv]
      refine lintegral_mul_const _ ?_
      have := hw.continuous
      fun_prop
    rw [h3, h4, ← mul_div_assoc, sphereMean_sub hw.continuous]
    gcongr
    exact enorm_average_le _
  have h5 : limsup (fun k => ∫⁻ v, q k v ∂sphereMeasure n) atTop ≤
      ∫⁻ v : sphere (0 : 𝔼 n) 1, lipAt w (r • (v : 𝔼 n)) ∂sphereMeasure n := by
    refine (limsup_lintegral_le (g := fun _ => (K : ℝ≥0∞)) hqm
      (fun k => .of_forall (hq k)) ?_).trans (lintegral_mono fun v => ?_)
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    · have h6 : Tendsto (fun k => s k • (v : 𝔼 n)) atTop (𝓝[≠] (r • (v : 𝔼 n))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k h => hs' k ?_⟩
        · exact (tendsto_nhds_of_tendsto_nhdsWithin hs).smul_const _
        · have := dist_smul_sphere (s k) r v
          rw [mem_singleton_iff.1 h, dist_self] at this
          exact dist_eq_zero.1 this.symm
      refine le_trans (le_of_eq ?_) (h6.limsup_comp_le_limsup
        (u := fun y => ‖w y - w (r • (v : 𝔼 n))‖ₑ / edist y (r • (v : 𝔼 n))))
      refine congrArg (fun f : ℕ → ℝ≥0∞ => limsup f atTop) (funext fun k => ?_)
      simp only [q, Function.comp_apply]
      rw [edist_dist (s k • (v : 𝔼 n)), dist_smul_sphere, ← edist_dist]
  calc ‖deriv (sphereMean w) r‖ₑ = limsup (fun k => ‖slope (sphereMean w) r (s k)‖ₑ) atTop :=
        h1.limsup_eq.symm
    _ ≤ limsup (fun k => (sphereMeasure n univ)⁻¹ * ∫⁻ v, q k v ∂sphereMeasure n) atTop :=
        limsup_le_limsup (.of_forall h2)
    _ = (sphereMeasure n univ)⁻¹ * limsup (fun k => ∫⁻ v, q k v ∂sphereMeasure n) atTop := by
        by_cases h0 : sphereMeasure n univ = 0
        · have : ∀ k, ∫⁻ v, q k v ∂sphereMeasure n = 0 := fun k => by
            rw [Measure.measure_univ_eq_zero.1 h0, lintegral_zero_measure]
          simp [this]
        · exact ENNReal.limsup_const_mul_of_ne_top (ENNReal.inv_ne_top.2 h0)
    _ ≤ _ := by gcongr

/-! ### Polar coordinates on a ball -/

theorem lintegral_closedBall_eq (hn : 0 < n) {L : ℝ} {F : 𝔼 n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in closedBall 0 L, F y = ∫⁻ r in Ioc 0 L,
      ENNReal.ofReal (r ^ (n - 1)) *
        ∫⁻ v : sphere (0 : 𝔼 n) 1, F (r • (v : 𝔼 n)) ∂sphereMeasure n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hF' := hF.indicator (measurableSet_closedBall (x := (0 : 𝔼 n)) (ε := L))
  have h3 : Measurable fun z : sphere (0 : 𝔼 n) 1 × ℝ => ENNReal.ofReal (z.2 ^ (n - 1)) *
      (closedBall 0 L).indicator F (z.2 • (z.1 : 𝔼 n)) :=
    Measurable.mul (by fun_prop) (hF'.comp (by fun_prop))
  rw [← lintegral_indicator measurableSet_closedBall, lintegral_eq_lintegral_sphere_prod volume hF',
    finrank_euclideanSpace_fin, lintegral_prod_symm _ h3.aemeasurable,
    ← Ioi_inter_Iic, inter_comm, ← Measure.restrict_restrict measurableSet_Iic,
    ← lintegral_indicator measurableSet_Iic]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have h4 : ∀ v : sphere (0 : 𝔼 n) 1, r • (v : 𝔼 n) ∈ closedBall 0 L ↔ r ≤ L := fun v => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (le_of_lt hr)]
  by_cases h : r ≤ L
  · simp only [indicator_of_mem ((h4 _).2 h), indicator_of_mem (mem_Iic.2 h)]
    exact lintegral_const_mul _ (hF.comp (by fun_prop))
  · simp [indicator_of_notMem (fun h5 => h ((h4 _).1 h5)), h]

theorem lintegral_closedBall_norm (hn : 0 < n) {L : ℝ} {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in closedBall (0 : 𝔼 n) L, F ‖y‖ = sphereMeasure n univ *
      ∫⁻ r in Ioc 0 L, ENNReal.ofReal (r ^ (n - 1)) * F r := by
  rw [lintegral_closedBall_eq hn (F := fun y => F ‖y‖) (hF.comp measurable_norm),
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  have h4 : ∀ v : sphere (0 : 𝔼 n) 1, ‖r • (v : 𝔼 n)‖ = r := fun v => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.1.le]
  simp only [h4, lintegral_const]
  ring

/-- The square of a mean is at most the mean of the squares. -/
theorem sq_lintegral_sphere_le (hn : 0 < n) {f : sphere (0 : 𝔼 n) 1 → ℝ≥0∞} (hf : Measurable f) :
    sphereMeasure n univ * ((sphereMeasure n univ)⁻¹ * ∫⁻ v, f v ∂sphereMeasure n) ^ 2 ≤
      ∫⁻ v, f v ^ 2 ∂sphereMeasure n := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (sphereMeasure n) (.two_two)
    hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, lintegral_const, ENNReal.rpow_ofNat] at h1
  have h2 : (∫⁻ v, f v ∂sphereMeasure n) ^ 2 ≤
      (∫⁻ v, f v ^ 2 ∂sphereMeasure n) * sphereMeasure n univ := by
    refine (pow_le_pow_left₀ zero_le h1 2).trans_eq ?_
    rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast]
    norm_num
  have h3 := inv_toSphere_mul_self hn
  calc sphereMeasure n univ * ((sphereMeasure n univ)⁻¹ * ∫⁻ v, f v ∂sphereMeasure n) ^ 2
      = ((sphereMeasure n univ)⁻¹ * sphereMeasure n univ) * (sphereMeasure n univ)⁻¹ *
          (∫⁻ v, f v ∂sphereMeasure n) ^ 2 := by ring
    _ ≤ ((sphereMeasure n univ)⁻¹ * sphereMeasure n univ) * (sphereMeasure n univ)⁻¹ *
          ((∫⁻ v, f v ^ 2 ∂sphereMeasure n) * sphereMeasure n univ) := by gcongr
    _ = ((sphereMeasure n univ)⁻¹ * sphereMeasure n univ) *
          ((sphereMeasure n univ)⁻¹ * sphereMeasure n univ) *
            (∫⁻ v, f v ^ 2 ∂sphereMeasure n) := by ring
    _ = _ := by rw [h3, one_mul, one_mul]

/-- The energy of the mean is at most the energy of the function. -/
theorem lintegral_deriv_sphereMean_le (hn : 0 < n) (hw : LipschitzWith K w) (L : ℝ) :
    ∫⁻ y in closedBall (0 : 𝔼 n) L, ‖deriv (sphereMean w) ‖y‖‖ₑ ^ 2 ≤
      ∫⁻ y in closedBall (0 : 𝔼 n) L, lipAt w y ^ 2 := by
  have h1 : Measurable (lipAt w) := measurable_lipAt hw.continuous
  rw [lintegral_closedBall_norm hn (F := fun r => ‖deriv (sphereMean w) r‖ₑ ^ 2)
    ((measurable_deriv _).eNorm.pow_const 2), lintegral_closedBall_eq hn (h1.pow_const 2),
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun r => ?_
  rw [mul_left_comm]
  gcongr
  refine le_trans ?_ (sq_lintegral_sphere_le hn (h1.comp (by fun_prop)))
  gcongr
  exact enorm_deriv_sphereMean_le hw r

/-- **The inequality of Poincaré** for the mean over spheres. -/
theorem exists_lintegral_sphereMean_sub_le (hn : 0 < n) (hw : LipschitzWith K w) {L : ℝ}
    (hL : 0 < L) : ∃ a : ℝ, ENNReal.ofReal ((besselZero n / L) ^ 2) *
      ∫⁻ y in closedBall (0 : 𝔼 n) L, ‖sphereMean w ‖y‖ - a‖ₑ ^ 2 ≤
        ∫⁻ y in closedBall (0 : 𝔼 n) L, lipAt w y ^ 2 := by
  have hm := lipschitzWith_sphereMean hn hw
  have hmc := hm.continuous
  -- the constant
  set a : ℝ := (∫ s in (0 : ℝ)..L, sphereMean w s * s ^ (n - 1)) / (L ^ n / n)
  refine ⟨a, le_trans ?_ (lintegral_deriv_sphereMean_le hn hw L)⟩
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hI : ∫ s in (0 : ℝ)..L, s ^ (n - 1) = L ^ n / n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [integral_pow]
  have hh : LipschitzWith K fun s => sphereMean w s - a := fun x y => by
    simpa [edist_sub_right] using hm x y
  have h0 : ∫ s in (0 : ℝ)..L, (sphereMean w s - a) * s ^ (n - 1) = 0 := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, hI,
      div_mul_cancel₀ _ (by positivity), sub_self]
  have h1 := radial_poincare hn hL (hh.lipschitzOnWith (s := Icc 0 L)) h0
  have hd : ∀ s, deriv (fun s => sphereMean w s - a) s = deriv (sphereMean w) s := fun s =>
    deriv_sub_const _
  simp only [hd] at h1
  have key : ∀ f : ℝ → ℝ, Measurable f → (∃ C : ℝ, ∀ s ∈ Ioc 0 L, |f s| ≤ C) →
      ∫⁻ r in Ioc 0 L, ENNReal.ofReal (r ^ (n - 1)) * ‖f r‖ₑ ^ 2 =
        ENNReal.ofReal (∫ s in (0 : ℝ)..L, f s ^ 2 * s ^ (n - 1)) := fun f hf ⟨C, hC⟩ => by
    rw [intervalIntegral.integral_of_le hL.le, ofReal_integral_eq_lintegral_ofReal]
    · refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [mul_comm (f s ^ 2), ENNReal.ofReal_mul (pow_nonneg hs.1.le _), ← eNorm_pow,
        Real.eNorm_of_nonneg (sq_nonneg _)]
    · refine Measure.integrableOn_of_bounded (M := C ^ 2 * L ^ (n - 1)) (by simp)
        (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h2 : 0 ≤ s := hs.1.le
      rw [Real.norm_of_nonneg (by positivity), ← sq_abs (f s)]
      gcongr
      · exact hC s hs
      · exact hs.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h2 : 0 ≤ s := hs.1.le
      positivity
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hh.continuous.continuousOn
  rw [lintegral_closedBall_norm hn (F := fun r => ‖sphereMean w r - a‖ₑ ^ 2) (by fun_prop),
    lintegral_closedBall_norm hn (F := fun r => ‖deriv (sphereMean w) r‖ₑ ^ 2)
      ((measurable_deriv _).eNorm.pow_const 2), mul_left_comm,
    key _ (by fun_prop) ⟨C, fun s hs => hC s (Ioc_subset_Icc_self hs)⟩,
    key _ (measurable_deriv _) ⟨K, fun s _ => norm_deriv_le_of_lipschitz hm⟩,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  gcongr

/-- **The mean over spheres is a projection to the radial functions**: for a function `g` that
depends only on `|y|`, the mean of `w` is not farther from `g` than `w`. -/
theorem lintegral_sphereMean_sub_le (hn : 0 < n) (hw : LipschitzWith K w) {L : ℝ} {g : 𝔼 n → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (closedBall 0 L))) {H : ℝ → ℝ}
    (hH : ∀ᵐ y ∂volume.restrict (closedBall 0 L), g y = H ‖y‖) :
    ∫⁻ y in closedBall (0 : 𝔼 n) L, ‖sphereMean w ‖y‖ - g y‖ₑ ^ 2 ≤
      ∫⁻ y in closedBall (0 : 𝔼 n) L, ‖w y - g y‖ₑ ^ 2 := by
  have hm := (lipschitzWith_sphereMean hn hw).continuous
  have hwc := hw.continuous
  -- a measurable representative
  set g' := hg.mk g
  have hg' : Measurable g' := hg.stronglyMeasurable_mk.measurable
  have hgg' := hg.ae_eq_mk
  have e1 : ∫⁻ y in closedBall (0 : 𝔼 n) L, ‖sphereMean w ‖y‖ - g y‖ₑ ^ 2 =
      ∫⁻ y in closedBall (0 : 𝔼 n) L, ‖sphereMean w ‖y‖ - g' y‖ₑ ^ 2 :=
    lintegral_congr_ae (hgg'.mono fun y hy => by simp only [hy, g'])
  have e2 : ∫⁻ y in closedBall (0 : 𝔼 n) L, ‖w y - g y‖ₑ ^ 2 =
      ∫⁻ y in closedBall (0 : 𝔼 n) L, ‖w y - g' y‖ₑ ^ 2 :=
    lintegral_congr_ae (hgg'.mono fun y hy => by simp only [hy, g'])
  -- on almost all spheres it is constant almost everywhere
  have h1 : ∀ᵐ y ∂volume.restrict (closedBall (0 : 𝔼 n) L), g' y = H ‖y‖ := by
    filter_upwards [hgg', hH] with y h2 h3
    rw [← h3, h2]
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null h1
  have h2 : ∀ᵐ r ∂volume.restrict (Ioc 0 L), ∀ᵐ v : sphere (0 : 𝔼 n) 1 ∂sphereMeasure n,
      g' (r • (v : 𝔼 n)) = H r := by
    have h3 := lintegral_closedBall_eq hn (L := L) (measurable_one.indicator hTm)
    rw [lintegral_indicator_one hTm, hT0, eq_comm, lintegral_eq_zero_iff ?_] at h3
    · filter_upwards [h3, ae_restrict_mem measurableSet_Ioc] with r hr hr0
      have h4 : ENNReal.ofReal (r ^ (n - 1)) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (pow_pos hr0.1 _)).ne'
      have h5 := (mul_eq_zero.1 hr).resolve_left h4
      have h9 : Measurable fun v : sphere (0 : 𝔼 n) 1 =>
          T.indicator (1 : 𝔼 n → ℝ≥0∞) (r • (v : 𝔼 n)) :=
        (measurable_one.indicator hTm).comp (by fun_prop)
      rw [lintegral_eq_zero_iff h9] at h5
      filter_upwards [h5] with v hv
      by_contra h6
      have h7 : r • (v : 𝔼 n) ∈ T := hT fun h8 => h6 (h8.trans (by
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr0.1.le]))
      simp [h7] at hv
    · refine Measurable.mul (by fun_prop) ?_
      exact Measurable.lintegral_prod_right' (f := fun z : ℝ × sphere (0 : 𝔼 n) 1 =>
        T.indicator (1 : 𝔼 n → ℝ≥0∞) (z.1 • (z.2 : 𝔼 n)))
          ((measurable_one.indicator hTm).comp (by fun_prop))
  have m1 : Measurable fun y : 𝔼 n => ‖sphereMean w ‖y‖ - g' y‖ₑ ^ 2 :=
    (((hm.comp continuous_norm).measurable.sub hg').eNorm.pow_const 2)
  have m2 : Measurable fun y : 𝔼 n => ‖w y - g' y‖ₑ ^ 2 :=
    ((hwc.measurable.sub hg').eNorm.pow_const 2)
  rw [e1, e2, lintegral_closedBall_eq hn m1, lintegral_closedBall_eq hn m2]
  refine lintegral_mono_ae ?_
  filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with r hr hr0
  gcongr ENNReal.ofReal (r ^ (n - 1)) * ?_
  have h4 : ∀ v : sphere (0 : 𝔼 n) 1, ‖r • (v : 𝔼 n)‖ = r := fun v => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr0.1.le]
  have h5 : ∫⁻ v : sphere (0 : 𝔼 n) 1, ‖w (r • (v : 𝔼 n)) - g' (r • (v : 𝔼 n))‖ₑ ^ 2
      ∂sphereMeasure n = ∫⁻ v : sphere (0 : 𝔼 n) 1, ‖w (r • (v : 𝔼 n)) - H r‖ₑ ^ 2
        ∂sphereMeasure n := lintegral_congr_ae (hr.mono fun v hv => by simp only [hv])
  have h6 : ∫⁻ v : sphere (0 : 𝔼 n) 1, ‖sphereMean w ‖r • (v : 𝔼 n)‖ - g' (r • (v : 𝔼 n))‖ₑ ^ 2
      ∂sphereMeasure n = sphereMeasure n univ * ‖sphereMean w r - H r‖ₑ ^ 2 := by
    rw [mul_comm, ← lintegral_const]
    exact lintegral_congr_ae (hr.mono fun v hv => by simp only [hv, h4])
  rw [h5, h6]
  have m3 : Continuous fun v : sphere (0 : 𝔼 n) 1 => w (r • (v : 𝔼 n)) - H r := by fun_prop
  refine le_trans ?_ (sq_lintegral_sphere_le hn m3.measurable.eNorm)
  gcongr
  have := neZero_toSphere hn
  have h7 : sphereMean w r - H r = ⨍ v : sphere (0 : 𝔼 n) 1, (w (r • (v : 𝔼 n)) - H r)
      ∂sphereMeasure n := by
    rw [average_eq, integral_sub (integrable_sphere hwc r) (integrable_const _), smul_sub,
      sphereMean, average_eq, integral_const, smul_smul, inv_mul_cancel₀, one_smul]
    exact (measureReal_univ_pos).ne'
  rw [h7]
  exact enorm_average_le _

end MetricMeasure
