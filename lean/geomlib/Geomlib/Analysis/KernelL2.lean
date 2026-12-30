/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.L2Integral
import Geomlib.Analysis.Mollify

/-!
# Kernels in `L²`

Young's inequality for the convolution of a function in `L²` with an integrable kernel, in the form
of a bound for functions which are dominated by such a convolution, and the first moment of the
gradient of bump functions. Together they bound the commutator of a mollification and a differential
operator of first order.

## Main statements

* `MeasureTheory.eLpNorm_two_le_of_eNorm_le_lintegral`: `‖F‖₂ ≤ ‖k‖₁ ‖g‖₂` if
  `‖F x‖ ≤ ∫ k t ‖g (x - t)‖ dt`.
* `ContDiffBump.exists_lintegral_mul_fderiv_normed_le`: `∫ ‖t‖ ‖∇β t‖ dt` is bounded for all normed
  bump functions whose outer radius is twice the inner radius.
-/

open MeasureTheory Set Filter Metric Module
open scoped Topology ENNReal NNReal

variable {E G G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup G]
  [NormedAddCommGroup G']

/-- **Young's inequality** for `L¹` and `L²`: if `‖F x‖ ≤ ∫ k t ‖g (x - t)‖ dt` with a kernel `k`,
then `‖F‖₂ ≤ ‖k‖₁ ‖g‖₂`. -/
theorem MeasureTheory.eLpNorm_two_le_of_eNorm_le_lintegral {k : E → ℝ≥0∞} (hk : Measurable k)
    {g : E → G} (hg : AEStronglyMeasurable g μ) {F : E → G'} (hF : AEStronglyMeasurable F μ)
    (h : ∀ x, ‖F x‖ₑ ≤ ∫⁻ t, k t * ‖g (x - t)‖ₑ ∂μ) :
    eLpNorm F 2 μ ≤ (∫⁻ t, k t ∂μ) * eLpNorm g 2 μ := by
  have hgx (x : E) : AEStronglyMeasurable (fun t => g (x - t)) μ :=
    hg.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
  have hsq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := by
    rw [← ENNReal.rpow_mul]; norm_num
  -- the Cauchy-Schwarz inequality for the measure with the density `k`
  have h1 (x : E) : ‖F x‖ₑ ^ 2 ≤ (∫⁻ t, k t ∂μ) * ∫⁻ t, k t * ‖g (x - t)‖ₑ ^ 2 ∂μ := by
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (f := fun t => k t ^ (1 / 2 : ℝ)) (g := fun t => k t ^ (1 / 2 : ℝ) * ‖g (x - t)‖ₑ)
      (hk.pow_const _).aemeasurable ((hk.pow_const _).aemeasurable.mul (hgx x).eNorm)
    have h3 (t : E) : ((fun t => k t ^ (1 / 2 : ℝ)) * fun t => k t ^ (1 / 2 : ℝ) * ‖g (x - t)‖ₑ) t =
        k t * ‖g (x - t)‖ₑ := by
      rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    simp only [h3, hsq, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two] at h2
    have h4 := pow_le_pow_left ((h x).trans h2) 2
    have h5 (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by rw [← ENNReal.rpow_two, hsq]
    simpa only [mul_pow, h5, ENNReal.rpow_two] using h4
  have hm : AEMeasurable (fun q : E × E => k q.2 * ‖g (q.1 - q.2)‖ₑ ^ 2) (μ.prod μ) :=
    (hk.comp measurable_snd).aemeasurable.mul
      ((hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).eNorm.pow_const _)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, eLpNorm_two_sq hF]
  calc ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ x, (∫⁻ t, k t ∂μ) * ∫⁻ t, k t * ‖g (x - t)‖ₑ ^ 2 ∂μ ∂μ := lintegral_mono h1
    _ = (∫⁻ t, k t ∂μ) * ∫⁻ x, ∫⁻ t, k t * ‖g (x - t)‖ₑ ^ 2 ∂μ ∂μ :=
        lintegral_const_mul'' _ hm.lintegral_prod_right'
    _ = (∫⁻ t, k t ∂μ) * ∫⁻ t, k t * eLpNorm g 2 μ ^ 2 ∂μ := by
        rw [lintegral_lintegral_swap hm]
        congr 1
        refine lintegral_congr fun t => ?_
        have h2 : AEStronglyMeasurable (fun x => g (x - t)) μ := hg.comp_quasiMeasurePreserving
          (measurePreserving_sub_right μ t).quasiMeasurePreserving
        rw [lintegral_const_mul'' _ (h2.eNorm.pow_const _),
          lintegral_sub_right_eq_self (fun x => ‖g x‖ₑ ^ 2) t, eLpNorm_two_sq hg]
    _ = (∫⁻ t, k t ∂μ) ^ 2 * eLpNorm g 2 μ ^ 2 := by
        rw [lintegral_mul_const _ hk, sq (∫⁻ t, k t ∂μ), mul_assoc]

/-- The first moment of the gradient of a normed bump function does not change under scaling: it is
bounded for all bump functions whose outer radius is twice the inner radius. -/
theorem ContDiffBump.exists_lintegral_mul_fderiv_normed_le (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ β : ContDiffBump (0 : E), β.rOut = 2 * β.rIn →
      ∫⁻ t, ‖t‖ₑ * ‖fderiv ℝ (β.normed μ) t‖ₑ ∂μ ≤ C := by
  let β₁ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let H : E → ℝ := fun s => ‖s‖ * ‖fderiv ℝ (β₁.normed μ) s‖
  refine ⟨(∫ s, H s ∂μ).toNNReal, fun β hβ => ?_⟩
  set ε := β.rIn with hε
  have hε0 : 0 < ε := β.rIn_pos
  have hc : (0 : ℝ) < ε ^ finrank ℝ E := by positivity
  have h1 (x : E) : β x = β₁ (ε⁻¹ • x) := by
    rw [ContDiffBump.apply, ContDiffBump.apply, hβ, ← hε, mul_div_cancel_right₀ _ hε0.ne']
    simp [β₁]
  have h2 : β.normed μ = fun x => (ε ^ finrank ℝ E)⁻¹ • β₁.normed μ (ε⁻¹ • x) := by
    funext x
    have h3 : ∫ x, β x ∂μ = ε ^ finrank ℝ E * ∫ x, β₁ x ∂μ := by
      simp only [h1]
      rw [Measure.integral_comp_inv_smul_of_nonneg μ (fun x => β₁ x) hε0.le, smul_eq_mul]
    rw [ContDiffBump.normed_def, ContDiffBump.normed_def, h3, h1, smul_eq_mul, div_mul_eq_div_div,
      inv_mul_eq_div, div_right_comm]
  have hd (t : E) : ‖t‖ * ‖fderiv ℝ (β.normed μ) t‖ = (ε ^ finrank ℝ E)⁻¹ • H (ε⁻¹ • t) := by
    have h3 : DifferentiableAt ℝ (fun x => β₁.normed μ (ε⁻¹ • x)) t :=
      ((β₁.contDiff_normed (n := 1)).differentiable one_ne_zero).comp
        (differentiable_id.const_smul ε⁻¹) t
    rw [h2, fderiv_fun_const_smul h3, fderiv_comp_smul, norm_smul, norm_smul]
    simp only [H, norm_smul, smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc),
      abs_of_pos (inv_pos.2 hε0)]
    ring
  have h4 (t : E) : ‖t‖ₑ * ‖fderiv ℝ (β.normed μ) t‖ₑ =
      ENNReal.ofReal (‖t‖ * ‖fderiv ℝ (β.normed μ) t‖) := by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  have hcont : Continuous fun t => ‖t‖ * ‖fderiv ℝ (β.normed μ) t‖ :=
    continuous_norm.mul ((β.contDiff_normed (n := 1)).continuous_fderiv one_ne_zero).norm
  simp only [h4]
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrable_of_hasCompactSupport
    (β.hasCompactSupport_normed.fderiv ℝ).norm.mul_left)
    (Eventually.of_forall fun t => by positivity)]
  simp only [hd]
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg μ H hε0.le, smul_smul,
    inv_mul_cancel₀ hc.ne', one_smul]
  exact le_rfl
