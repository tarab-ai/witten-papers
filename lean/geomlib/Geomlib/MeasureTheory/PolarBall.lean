/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.SphericalMean
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Polar coordinates on the unit ball

`radialMeasure n` is the measure `rⁿ⁻¹ dr` on `(0, 1]`. The map `(v, r) ↦ r v` carries the product
of the area of the unit sphere and of this measure to the volume of the closed unit ball.

## Main statements

* `measurePreserving_polar`: the statement above.
* `integral_radialMeasure`: `∫ f = ∫₀¹ rⁿ⁻¹ f(r) dr`.
* `ae_differentiableAt_polar`, `hasDerivAt_ray`: a Lipschitz function is differentiable at almost
  every point `r v`; the derivative along the ray.
-/

open MeasureTheory Set Filter Metric Module
open scoped ENNReal NNReal Topology

noncomputable section

namespace MetricMeasure

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The measure `rⁿ⁻¹ dr` on `(0, 1]`. -/
def radialMeasure (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioc 0 1)).withDensity fun r => ENNReal.ofReal (r ^ (n - 1))

/-- The integral of a non-negative function for the radial measure. -/
theorem lintegral_radialMeasure (F : ℝ → ℝ≥0∞) : ∫⁻ r, F r ∂radialMeasure n =
    ∫⁻ r in Ioc 0 1, ENNReal.ofReal (r ^ (n - 1)) * F r := by
  rw [radialMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (.of_forall fun r => ENNReal.ofReal_lt_top)]
  rfl

/-- The radial measure is finite. -/
instance : IsFiniteMeasure (radialMeasure n) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_radialMeasure]
  refine (setLIntegral_mono (g := fun _ => 1) (by fun_prop) fun r hr => ?_).trans_lt (by simp)
  rw [mul_one, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hr.1.le hr.2)

/-- The radial measure lives on `(0, 1]`. -/
theorem ae_radialMeasure : ∀ᵐ r ∂radialMeasure n, r ∈ Ioc (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

/-- The integral for the radial measure is `∫₀¹ rⁿ⁻¹ f(r) dr`. -/
theorem integral_radialMeasure (f : ℝ → ℝ) :
    ∫ r, f r ∂radialMeasure n = ∫ r in (0 : ℝ)..1, r ^ (n - 1) * f r := by
  have h1 : radialMeasure n =
      (volume.restrict (Ioc 0 1)).withDensity fun r => ((r ^ (n - 1)).toNNReal : ℝ≥0∞) := rfl
  rw [h1, integral_withDensity_eq_integral_smul (by fun_prop),
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  change ((r ^ (n - 1)).toNNReal : ℝ) * f r = _
  rw [Real.coe_toNNReal _ (pow_nonneg hr.1.le _)]

/-- **Polar coordinates on the unit ball.** -/
theorem measurePreserving_polar (hn : 0 < n) :
    MeasurePreserving (fun z : sphere (0 : 𝔼 n) 1 × ℝ => z.2 • (z.1 : 𝔼 n))
      ((sphereMeasure n).prod (radialMeasure n)) (volume.restrict (closedBall 0 1)) := by
  have hm : Measurable fun z : sphere (0 : 𝔼 n) 1 × ℝ => z.2 • (z.1 : 𝔼 n) := by fun_prop
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  have h1 : Measurable (A.indicator (1 : 𝔼 n → ℝ≥0∞)) := measurable_one.indicator hA
  have h2 : Measurable fun z : sphere (0 : 𝔼 n) 1 × ℝ =>
      A.indicator (1 : 𝔼 n → ℝ≥0∞) (z.2 • (z.1 : 𝔼 n)) := h1.comp hm
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA, lintegral_map h1 hm,
    lintegral_closedBall_eq hn h1, lintegral_prod_symm _ h2.aemeasurable,
    lintegral_radialMeasure]

/-- A Lipschitz function is differentiable at `r v` for almost all `v` and `r`. -/
theorem ae_differentiableAt_polar (hn : 0 < n) {w : 𝔼 n → ℝ} {K : ℝ≥0} (hw : LipschitzWith K w) :
    ∀ᵐ z ∂(sphereMeasure n).prod (radialMeasure n), DifferentiableAt ℝ w (z.2 • (z.1 : 𝔼 n)) :=
  (measurePreserving_polar hn).quasiMeasurePreserving.ae
    (ae_restrict_of_ae hw.ae_differentiableAt)

/-- The derivative along a ray. -/
theorem hasDerivAt_ray {w : 𝔼 n → ℝ} {v : 𝔼 n} {r : ℝ} (h : DifferentiableAt ℝ w (r • v)) :
    HasDerivAt (fun r : ℝ => w (r • v)) (fderiv ℝ w (r • v) v) r := by
  have h1 : HasDerivAt (fun r : ℝ => r • v) v r := by
    simpa using (hasDerivAt_id r).smul_const v
  exact h.hasFDerivAt.comp_hasDerivAt r h1

/-- The derivative along the rays is measurable. -/
theorem measurable_fderiv_ray (w : 𝔼 n → ℝ) :
    Measurable fun z : sphere (0 : 𝔼 n) 1 × ℝ =>
      fderiv ℝ w (z.2 • (z.1 : 𝔼 n)) (z.1 : 𝔼 n) := by
  have h1 : Measurable fun z : sphere (0 : 𝔼 n) 1 × ℝ => fderiv ℝ w (z.2 • (z.1 : 𝔼 n)) :=
    (measurable_fderiv ℝ w).comp (by fun_prop)
  exact isBoundedBilinearMap_apply.continuous.measurable.comp
    (h1.prodMk (measurable_subtypeVal.comp measurable_fst))

/-- The radial derivative is measurable on each sphere. -/
theorem measurable_fderiv_sphere (w : 𝔼 n → ℝ) (r : ℝ) :
    Measurable fun v : sphere (0 : 𝔼 n) 1 => fderiv ℝ w (r • (v : 𝔼 n)) (v : 𝔼 n) := by
  have h1 : Measurable fun v : sphere (0 : 𝔼 n) 1 => fderiv ℝ w (r • (v : 𝔼 n)) :=
    (measurable_fderiv ℝ w).comp (by fun_prop)
  exact isBoundedBilinearMap_apply.continuous.measurable.comp (h1.prodMk measurable_subtypeVal)

/-- The function along a ray is Lipschitz. -/
theorem lipschitzWith_ray {w : 𝔼 n → ℝ} {K : ℝ≥0} (hw : LipschitzWith K w)
    (v : sphere (0 : 𝔼 n) 1) : LipschitzWith K fun r : ℝ => w (r • (v : 𝔼 n)) :=
  LipschitzWith.of_dist_le_mul fun r s => by
    simpa [dist_smul_sphere] using hw.dist_le_mul (r • (v : 𝔼 n)) (s • (v : 𝔼 n))

end MetricMeasure
