/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Fourier.Inversion

/-!
# Fourier transforms that are not negative outside of a ball

Context (true and complete): pure mathematics, Fourier analysis. Nothing here concerns cryptography
or security.

Let `f` be integrable and continuous at `0`. If its Fourier transform is real and not negative
outside of a bounded set, then the Fourier transform is integrable. For the proof, the integrals of
`e^{-|w|²/c} 𝓕 f(w)` converge to `f(0)` for `c → ∞`; so they are bounded, and then the integrals of
`|𝓕 f|` over all balls are bounded.

## Main statements

* `MeasureTheory.Integrable.integrable_fourier_of_nonneg`.
-/

open MeasureTheory Filter Set Metric Real Module
open scoped Topology FourierTransform RealInnerProductSpace ComplexOrder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V] {f : V → ℂ}

/-- The means of the Fourier transform with the weight `e^{-|w|²/c}` converge to `f 0`. -/
theorem MeasureTheory.Integrable.tendsto_integral_gaussian_mul_fourier (hf : Integrable f)
    (h0 : ContinuousAt f 0) :
    Tendsto (fun c : ℝ => ∫ w : V, Complex.exp (-c⁻¹ * ‖w‖ ^ 2) * 𝓕 f w) atTop (𝓝 (f 0)) := by
  refine (tendsto_integral_gaussian_smul' hf h0).congr' ?_
  filter_upwards [Ioi_mem_atTop 0] with c hc
  have hc' : 0 < c := hc
  have hb : 0 < ((c⁻¹ : ℝ) : ℂ).re := by simpa using hc'
  have J : Integrable (fun w : V => Complex.exp (-c⁻¹ * ‖w‖ ^ 2)) := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : V)
  have h1 : ∫ w : V, 𝓕 (fun w : V => Complex.exp (-c⁻¹ * ‖w‖ ^ 2)) w • f w =
      ∫ w : V, Complex.exp (-c⁻¹ * ‖w‖ ^ 2) • 𝓕 f w := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
      Real.continuous_fourierChar continuous_inner J hf
  simp only [smul_eq_mul] at h1 ⊢
  rw [← h1]
  congr 1
  funext w
  have h2 := fourier_gaussian_innerProductSpace hb w
  rw [h2, Complex.ofReal_inv, zero_sub, norm_neg, div_inv_eq_mul, div_inv_eq_mul]
  congr 3
  ring

/-- **A Fourier transform that is real and not negative outside of a bounded set is integrable**,
if the function is continuous at `0`. -/
theorem MeasureTheory.Integrable.integrable_fourier_of_nonneg (hf : Integrable f)
    (h0 : ContinuousAt f 0) {r : ℝ} (h : ∀ ξ : V, r < ‖ξ‖ → 0 ≤ 𝓕 f ξ) : Integrable (𝓕 f) := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner hf
  have hb (w : V) : ‖𝓕 f w‖ ≤ ∫ v, ‖f v‖ := VectorFourier.norm_fourierIntegral_le_integral_norm ..
  -- the weight `e^{-|w|²/c}`
  let g (c : ℝ) (w : V) : ℝ := Real.exp (-c⁻¹ * ‖w‖ ^ 2)
  have hg (c : ℝ) (w : V) : Complex.exp (-c⁻¹ * ‖w‖ ^ 2) = (g c w : ℂ) := by
    simp [g]
  have hg1 {c : ℝ} (hc : 0 < c) (w : V) : g c w ≤ 1 := by
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ c⁻¹ * ‖w‖ ^ 2 := by positivity
    linarith
  have hg0 (c : ℝ) (w : V) : 0 < g c w := Real.exp_pos _
  have hgi {c : ℝ} (hc : 0 < c) : Integrable (g c) := by
    have h1 : Integrable fun w : V => Complex.exp (-(c⁻¹ : ℝ) * ‖w‖ ^ 2) := by
      simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (b := ((c⁻¹ : ℝ) : ℂ)) (by simpa using hc) 0 (0 : V)
    have h2 := h1.re
    refine h2.congr (.of_forall fun w => ?_)
    simp only [hg c w]
    exact Complex.ofReal_re _
  have hgc (c : ℝ) : Continuous (g c) := by fun_prop
  set A := ∫ w in closedBall (0 : V) r, ‖𝓕 f w‖ with hA
  have hball (s : ℝ) : IntegrableOn (𝓕 f) (closedBall (0 : V) s) :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 s)
  -- the integrals with the weight are bounded
  have key {c : ℝ} (hc' : 0 < c) : ∫ w, g c w * ‖𝓕 f w‖ ≤
      ‖∫ w : V, Complex.exp (-c⁻¹ * ‖w‖ ^ 2) * 𝓕 f w‖ + 2 * A := by
    have i1 : Integrable fun w => (g c w : ℂ) * 𝓕 f w :=
      (hgi hc').ofReal.mul_bdd hc.aestronglyMeasurable (.of_forall hb)
    have i2 : Integrable fun w => g c w * ‖𝓕 f w‖ :=
      (hgi hc').mul_bdd hc.norm.aestronglyMeasurable (.of_forall fun w => by
        rw [norm_norm]
        exact hb w)
    have i3 : Integrable ((closedBall (0 : V) r).indicator fun w => ‖𝓕 f w‖) :=
      (integrable_indicator_iff measurableSet_closedBall).2 (hball r).norm
    have i4 : Integrable fun w => ((g c w : ℂ) * 𝓕 f w).re := i1.re
    have h1 (w : V) : g c w * ‖𝓕 f w‖ ≤ ((g c w : ℂ) * 𝓕 f w).re +
        2 * (closedBall (0 : V) r).indicator (fun w => ‖𝓕 f w‖) w := by
      rw [Complex.re_ofReal_mul]
      by_cases hw : w ∈ closedBall (0 : V) r
      · rw [indicator_of_mem hw]
        have h2 := neg_abs_le (𝓕 f w).re
        have h3 := Complex.abs_re_le_norm (𝓕 f w)
        have h4 := hg1 hc' w
        have h5 := (hg0 c w).le
        nlinarith [norm_nonneg (𝓕 f w), mul_nonneg h5 (by linarith : 0 ≤ (𝓕 f w).re + ‖𝓕 f w‖),
          mul_nonneg (sub_nonneg.2 h4) (norm_nonneg (𝓕 f w))]
      · rw [indicator_of_notMem hw, mul_zero, add_zero]
        rw [mem_closedBall_zero_iff, not_le] at hw
        have h2 := Complex.eq_coe_norm_of_nonneg (h w hw)
        have h3 : (𝓕 f w).re = ‖𝓕 f w‖ := by
          conv_lhs => rw [h2]
          exact Complex.ofReal_re _
        rw [h3]
    calc ∫ w, g c w * ‖𝓕 f w‖ ≤ ∫ w, (((g c w : ℂ) * 𝓕 f w).re +
          2 * (closedBall (0 : V) r).indicator (fun w => ‖𝓕 f w‖) w) :=
          integral_mono i2 (i4.add (i3.const_mul 2)) h1
      _ = (∫ w, (g c w : ℂ) * 𝓕 f w).re + 2 * A := by
          rw [integral_add i4 (i3.const_mul 2), integral_const_mul,
            integral_indicator measurableSet_closedBall, hA]
          congr 1
          exact integral_re i1
      _ ≤ _ := by
          simp only [hg]
          gcongr
          exact Complex.re_le_norm _
  -- the integrals over the balls are bounded
  have hcov : AECover (volume : Measure V) atTop fun k : ℕ => closedBall (0 : V) k :=
    aecover_closedBall tendsto_natCast_atTop_atTop
  refine hcov.integrable_of_integral_norm_bounded (Real.exp 1 * (‖f 0‖ + 1 + 2 * A))
    (fun k => hball k) ?_
  have hlim : Tendsto (fun k : ℕ => ((k : ℝ) ^ 2 + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have h1 := ((hf.tendsto_integral_gaussian_mul_fourier h0).comp hlim).norm
  filter_upwards [h1.eventually_le_const (lt_add_one ‖f 0‖)] with k hk
  have hk0 : (0 : ℝ) < (k : ℝ) ^ 2 + 1 := by positivity
  have h2 := (key hk0).trans (add_le_add_left hk (2 * A))
  have i2 : Integrable fun w => g ((k : ℝ) ^ 2 + 1) w * ‖𝓕 f w‖ :=
    (hgi hk0).mul_bdd hc.norm.aestronglyMeasurable (.of_forall fun w => by
      rw [norm_norm]
      exact hb w)
  calc ∫ w in closedBall (0 : V) k, ‖𝓕 f w‖
      ≤ ∫ w in closedBall (0 : V) k, Real.exp 1 * (g ((k : ℝ) ^ 2 + 1) w * ‖𝓕 f w‖) := by
        refine setIntegral_mono_on (hball k).norm (i2.const_mul _).integrableOn
          measurableSet_closedBall fun w hw => ?_
        rw [← mul_assoc]
        refine le_mul_of_one_le_left (norm_nonneg _) ?_
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have h3 : ‖w‖ ^ 2 ≤ (k : ℝ) ^ 2 + 1 := by
          have := pow_le_pow_left₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 hw) 2
          linarith
        have h4 : ((k : ℝ) ^ 2 + 1)⁻¹ * ‖w‖ ^ 2 ≤ 1 := by
          rw [inv_mul_le_iff₀ hk0, mul_one]
          exact h3
        linarith
    _ ≤ ∫ w, Real.exp 1 * (g ((k : ℝ) ^ 2 + 1) w * ‖𝓕 f w‖) :=
        setIntegral_le_integral (i2.const_mul _) (.of_forall fun w => by
          have := (hg0 ((k : ℝ) ^ 2 + 1) w).le
          positivity)
    _ ≤ _ := by
        rw [integral_const_mul]
        gcongr
