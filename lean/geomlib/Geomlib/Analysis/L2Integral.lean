/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The `L²` norm as an integral

Formulas between the norm in `L²` and integrals, for functions and for elements of `Lp`.

## Main statements

* `MeasureTheory.eLpNorm_two_sq`: the square of the `L²` norm as a lower integral.
* `MeasureTheory.MemLp.integral_norm_sq_eq`, `MeasureTheory.Lp.integral_norm_sq_eq`: the square of
  the norm as an integral of a real function.
* `MeasureTheory.MemLp.integral_norm_mul_norm_le`: the Cauchy-Schwarz inequality.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The square of the `L²` norm. -/
theorem eLpNorm_two_sq {G : Type*} [NormedAddCommGroup G] {f : α → G}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simpa only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] using h

/-- The inner product of two square integrable functions is integrable. -/
theorem MemLp.integrable_inner (𝕜 : Type*) {F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {f g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner 𝕜 (f x) (g x)) μ := by
  refine (L2.integrable_inner (𝕜 := 𝕜) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- The square of the `L²` norm as an integral of a real function. -/
theorem MemLp.integral_norm_sq_eq {G : Type*} [NormedAddCommGroup G] {f : α → G}
    (hf : MemLp f 2 μ) : ∫ x, ‖f x‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have hm : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2) μ := hf.aestronglyMeasurable.norm.pow 2
  rw [← ENNReal.toReal_pow, eLpNorm_two_sq hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity) hm]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The square of the norm in `L²` as an integral. -/
theorem Lp.integral_norm_sq_eq {G : Type*} [NormedAddCommGroup G] (v : Lp G 2 μ) :
    ∫ x, ‖v x‖ ^ 2 ∂μ = ‖v‖ ^ 2 := by
  rw [(Lp.memLp v).integral_norm_sq_eq, Lp.norm_def]

theorem Lp.integrable_norm_sq {G : Type*} [NormedAddCommGroup G] (v : Lp G 2 μ) :
    Integrable (fun x => ‖v x‖ ^ 2) μ :=
  (Lp.memLp v).integrable_norm_pow two_ne_zero

/-- The Cauchy-Schwarz inequality, for functions with values in different spaces. -/
theorem MemLp.integral_norm_mul_norm_le {G H : Type*} [NormedAddCommGroup G]
    [NormedAddCommGroup H] {f : α → G} {g : α → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h1 := real_inner_le_norm (hf.norm.toLp _) (hg.norm.toLp _)
  rw [L2.inner_def, Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ hf.aestronglyMeasurable,
    eLpNorm_norm _ hg.aestronglyMeasurable] at h1
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h1
  filter_upwards [hf.norm.coeFn_toLp, hg.norm.coeFn_toLp] with x h2 h3
  rw [h2, h3, real_inner_comm]
  rfl

/-- If `c ∫ |f|² ≤ 2 ∫ |f| |g|` then `c ‖f‖ ≤ 2 ‖g‖` in `L²`. -/
theorem MemLp.ofReal_mul_eLpNorm_le {G H : Type*} [NormedAddCommGroup G]
    [NormedAddCommGroup H] {f : α → G} {g : α → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {c : ℝ}
    (h : c * ∫ x, ‖f x‖ ^ 2 ∂μ ≤ 2 * ∫ x, ‖f x‖ * ‖g x‖ ∂μ) :
    ENNReal.ofReal c * eLpNorm f 2 μ ≤ 2 * eLpNorm g 2 μ := by
  rcases le_or_gt c 0 with hc | hc
  · rw [ENNReal.ofReal_of_nonpos hc, zero_mul]
    exact zero_le
  have h1 := h.trans (mul_le_mul_of_nonneg_left (hf.integral_norm_mul_norm_le hg) zero_le_two)
  rw [hf.integral_norm_sq_eq] at h1
  set a := (eLpNorm f 2 μ).toReal with ha
  set b := (eLpNorm g 2 μ).toReal with hb
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have h2 : c * a ≤ 2 * b := by
    rcases ha0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      positivity
    · refine le_of_mul_le_mul_right ?_ h0
      linarith
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hg.eLpNorm_ne_top,
    ← ENNReal.ofReal_mul hc.le, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal h2

/-- If `|f| ≤ c |v|` on `s` and `f = 0` outside of `s`, then `‖f‖ ≤ c ‖v‖_s`. -/
theorem Lp.norm_le_mul_eLpNorm_restrict {F F' : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup F'] {s : Set α} (hs : MeasurableSet s)
    {f : Lp F' 2 μ} {v : Lp F 2 μ} {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖v x‖) (h2 : ∀ᵐ x ∂μ, x ∉ s → f x = 0) :
    ‖f‖ ≤ c * (eLpNorm v 2 (μ.restrict s)).toReal := by
  have e1 : eLpNorm f 2 μ = eLpNorm f 2 (μ.restrict s) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
    refine eLpNorm_congr_ae (h2.mono fun x hx => ?_)
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs]
    · rw [indicator_of_notMem hxs, hx hxs]
  have e2 : eLpNorm v 2 (μ.restrict s) ≠ ⊤ := ((Lp.memLp v).restrict s).eLpNorm_ne_top
  rw [Lp.norm_def, e1]
  have h3 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable f).restrict
    (ae_restrict_of_ae (s := s) h1) 2
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top e2) h3).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

end MeasureTheory
