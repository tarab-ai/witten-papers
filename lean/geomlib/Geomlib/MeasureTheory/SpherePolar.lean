/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration in polar coordinates, for functions that are not radial

Mathlib has the homeomorphism of `E ∖ {0}` with the product of the unit sphere and `(0, ∞)`, and
integrals of radial functions. Here is the formula for all measurable functions:
`∫ F(x) dx = ∫ t^{d-1} F(t v) dt dv`, for the product of the measure of the unit sphere and the
Lebesgue measure of `(0, ∞)`, where `d` is the dimension.
-/

open Set Metric Module
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Integration in polar coordinates.** -/
theorem lintegral_eq_lintegral_sphere_prod {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂μ = ∫⁻ z : sphere (0 : E) 1 × ℝ, ENNReal.ofReal (z.2 ^ (finrank ℝ E - 1)) *
      F (z.2 • (z.1 : E)) ∂μ.toSphere.prod (volume.restrict (Ioi 0)) := by
  have hF' : Measurable fun z : sphere (0 : E) 1 × ℝ =>
      ENNReal.ofReal (z.2 ^ (finrank ℝ E - 1)) * F (z.2 • (z.1 : E)) := by
    have h1 : Continuous fun z : sphere (0 : E) 1 × ℝ => z.2 • (z.1 : E) := by fun_prop
    exact (by fun_prop : Measurable fun z : sphere (0 : E) 1 × ℝ =>
      ENNReal.ofReal (z.2 ^ (finrank ℝ E - 1))).mul (hF.comp h1.measurable)
  have h1 : ∫⁻ x, F x ∂μ = ∫⁻ z : sphere (0 : E) 1 × Ioi (0 : ℝ), F ((z.2 : ℝ) • (z.1 : E))
      ∂μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1)) := by
    have h2 := μ.measurePreserving_homeomorphUnitSphereProd.symm
      (homeomorphUnitSphereProd E).toMeasurableEquiv
    have h3 := h2.lintegral_comp (f := fun x : ({0}ᶜ : Set E) => F x)
      (hF.comp measurable_subtypeVal)
    rw [lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl F,
      restrict_compl_singleton] at h3
    rw [← h3]
    rfl
  rw [h1, lintegral_prod, lintegral_prod _ hF'.aemeasurable]
  · refine lintegral_congr fun v => ?_
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀]
    · exact lintegral_subtype_comap measurableSet_Ioi fun t : ℝ =>
        ENNReal.ofReal (t ^ (finrank ℝ E - 1)) * F (t • (v : E))
    · fun_prop
    · have h4 : Continuous fun t : Ioi (0 : ℝ) => (t : ℝ) • (v : E) := by fun_prop
      exact (hF.comp h4.measurable).aemeasurable
  · have h4 : Continuous fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) => (z.2 : ℝ) • (z.1 : E) := by
      fun_prop
    exact (hF.comp h4.measurable).aemeasurable

end MeasureTheory
