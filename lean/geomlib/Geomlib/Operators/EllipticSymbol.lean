/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.DiracType
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Ellipticity and the principal symbol

An operator `D` of first order with constant symbol `σ` is elliptic, in the sense of an estimate
`‖φ'‖ ≤ K ‖σ(φ')‖` in `L²`, if the linear map `σ ξ` is injective for every covector `ξ ≠ 0`. The
proof uses Plancherel's theorem. The functions have values in real vector spaces, so we use the real
and the imaginary part of the Fourier transform, the transforms with the cosine and the sine.

## Main statements

* `FirstOrder.exists_isElliptic_of_injective`: injective symbols are elliptic.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff FourierTransform SchwartzMap Real

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup G]

/-! ### The transforms with cosine and sine -/

private noncomputable def cosT [NormedSpace ℝ G] (h : E → G) (ξ : E) : G :=
  ∫ x, Real.cos (2 * π * ⟪x, ξ⟫_ℝ) • h x

private noncomputable def sinT [NormedSpace ℝ G] (h : E → G) (ξ : E) : G :=
  ∫ x, Real.sin (2 * π * ⟪x, ξ⟫_ℝ) • h x

private theorem integrable_cosT [NormedSpace ℝ G] {h : E → G} (hh : Continuous h)
    (hc : HasCompactSupport h) (ξ : E) :
    Integrable (fun x => Real.cos (2 * π * ⟪x, ξ⟫_ℝ) • h x) volume :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.smul_left

private theorem integrable_sinT [NormedSpace ℝ G] {h : E → G} (hh : Continuous h)
    (hc : HasCompactSupport h) (ξ : E) :
    Integrable (fun x => Real.sin (2 * π * ⟪x, ξ⟫_ℝ) • h x) volume :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.smul_left

private theorem cosT_clm [NormedSpace ℝ G] [CompleteSpace G] {G' : Type*} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] [CompleteSpace G'] {h : E → G} (hh : Continuous h) (hc : HasCompactSupport h)
    (T : G →L[ℝ] G') (ξ : E) : cosT (fun x => T (h x)) ξ = T (cosT h ξ) := by
  rw [cosT, cosT, ← T.integral_comp_comm (integrable_cosT hh hc ξ)]
  simp only [map_smul]

private theorem sinT_clm [NormedSpace ℝ G] [CompleteSpace G] {G' : Type*} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] [CompleteSpace G'] {h : E → G} (hh : Continuous h) (hc : HasCompactSupport h)
    (T : G →L[ℝ] G') (ξ : E) : sinT (fun x => T (h x)) ξ = T (sinT h ξ) := by
  rw [sinT, sinT, ← T.integral_comp_comm (integrable_sinT hh hc ξ)]
  simp only [map_smul]

/-- The Fourier transform of a real function. -/
private theorem fourier_ofReal {h : E → ℝ} (hh : Continuous h) (hc : HasCompactSupport h) (ξ : E) :
    𝓕 (fun x => (h x : ℂ)) ξ = cosT h ξ - sinT h ξ * Complex.I := by
  have i1 : Integrable (fun x => ((Real.cos (2 * π * ⟪x, ξ⟫_ℝ) • h x : ℝ) : ℂ)) volume :=
    (integrable_cosT hh hc ξ).ofReal
  have i2 : Integrable (fun x => ((Real.sin (2 * π * ⟪x, ξ⟫_ℝ) • h x : ℝ) : ℂ) * Complex.I)
      volume := (integrable_sinT hh hc ξ).ofReal.mul_const _
  have e1 : ((cosT h ξ : ℝ) : ℂ) = ∫ x, ((Real.cos (2 * π * ⟪x, ξ⟫_ℝ) • h x : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  have e2 : ((sinT h ξ : ℝ) : ℂ) = ∫ x, ((Real.sin (2 * π * ⟪x, ξ⟫_ℝ) • h x : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [Real.fourier_eq', e1, e2, ← integral_mul_const, ← integral_sub i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_mul, neg_mul, Real.cos_neg,
    Real.sin_neg]
  push_cast [smul_eq_mul]
  ring

/-- Plancherel's theorem for real functions. -/
private theorem lintegral_sq_real {h : E → ℝ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ∫⁻ x, ‖h x‖ₑ ^ 2 = ∫⁻ ξ, (‖cosT h ξ‖ₑ ^ 2 + ‖sinT h ξ‖ₑ ^ 2) ∧
      AEMeasurable fun ξ => ‖cosT h ξ‖ₑ ^ 2 + ‖sinT h ξ‖ₑ ^ 2 := by
  have hc' : HasCompactSupport fun x => (h x : ℂ) := hc.comp_left Complex.ofReal_zero
  let f : 𝓢(E, ℂ) := hc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hh)
  have h1 (ξ : E) : ‖cosT h ξ‖ₑ ^ 2 + ‖sinT h ξ‖ₑ ^ 2 = ‖𝓕 f ξ‖ₑ ^ 2 := by
    have h2 : 𝓕 f ξ = cosT h ξ - sinT h ξ * Complex.I := fourier_ofReal hh.continuous hc ξ
    have h3 : ‖𝓕 f ξ‖ ^ 2 = ‖cosT h ξ‖ ^ 2 + ‖sinT h ξ‖ ^ 2 := by
      rw [h2, Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _), h3,
      ENNReal.ofReal_add (by positivity) (by positivity)]
  have key (g : 𝓢(E, ℂ)) : ∫⁻ x, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      ((g.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero)
      (Eventually.of_forall fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  simp only [h1]
  refine ⟨?_, (𝓕 f).continuous.aestronglyMeasurable.eNorm.pow_const 2⟩
  rw [key, SchwartzMap.integral_norm_sq_fourier, ← key]
  refine lintegral_congr fun x => ?_
  change _ = ‖(h x : ℂ)‖ₑ ^ 2
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

/-- Plancherel's theorem for functions with values in a real inner product space. -/
private theorem lintegral_sq_eq [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] {h : E → G}
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    ∫⁻ x, ‖h x‖ₑ ^ 2 = ∫⁻ ξ, (‖cosT h ξ‖ₑ ^ 2 + ‖sinT h ξ‖ₑ ^ 2) ∧
      AEMeasurable fun ξ => ‖cosT h ξ‖ₑ ^ 2 + ‖sinT h ξ‖ₑ ^ 2 := by
  let b := stdOrthonormalBasis ℝ G
  have h1 (v : G) : ‖v‖ₑ ^ 2 = ∑ k, ‖innerSL ℝ (b k) v‖ₑ ^ 2 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← b.sum_sq_norm_inner_right v,
      ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), innerSL_apply_apply]
  have hh' (k) : ContDiff ℝ ∞ fun x => innerSL ℝ (b k) (h x) := (innerSL ℝ (b k)).contDiff.comp hh
  have hc' (k) : HasCompactSupport fun x => innerSL ℝ (b k) (h x) := hc.comp_left (map_zero _)
  have h2 (ξ : E) : ‖cosT h ξ‖ₑ ^ 2 + ‖sinT h ξ‖ₑ ^ 2 =
      ∑ k, (‖cosT (fun x => innerSL ℝ (b k) (h x)) ξ‖ₑ ^ 2 +
        ‖sinT (fun x => innerSL ℝ (b k) (h x)) ξ‖ₑ ^ 2) := by
    rw [h1, h1 (sinT h ξ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cosT_clm hh.continuous hc, sinT_clm hh.continuous hc]
  simp only [h1 (h _), h2]
  refine ⟨?_, Finset.aemeasurable_fun_sum _ fun k _ => (lintegral_sq_real (hh' k) (hc' k)).2⟩
  rw [lintegral_finsetSum' _ fun k _ => (lintegral_sq_real (hh' k) (hc' k)).2,
    lintegral_finsetSum' _ fun k _ => (hh' k).continuous.aestronglyMeasurable.eNorm.pow_const 2]
  exact Finset.sum_congr rfl fun k _ => (lintegral_sq_real (hh' k) (hc' k)).1

/-- The transforms of the derivative. -/
private theorem cosT_fderiv [NormedSpace ℝ G] {h : E → G} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (ξ : E) :
    cosT (fderiv ℝ h) ξ = (2 * π) • (innerSL ℝ ξ).smulRight (sinT h ξ) ∧
      sinT (fderiv ℝ h) ξ = -((2 * π) • (innerSL ℝ ξ).smulRight (cosT h ξ)) := by
  have hd (x : E) : HasFDerivAt (fun x : E => 2 * π * ⟪x, ξ⟫_ℝ) ((2 * π) • innerSL ℝ ξ) x := by
    have h1 := ((innerSL ℝ ξ).hasFDerivAt (x := x)).const_mul (2 * π)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [real_inner_comm]
  have hsm : ContDiff ℝ 1 fun x : E => 2 * π * ⟪x, ξ⟫_ℝ :=
    contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by simp)
  have hf : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  have hfc := hc.fderiv ℝ
  refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun v => ?_⟩
  · have h1 := (HasWeakFDeriv.of_contDiff (μ := volume)
      (Real.contDiff_cos.comp hsm)).integral_bilin_fderiv (ContinuousLinearMap.lsmul ℝ ℝ) hh1 hc
        (subset_univ _) v
    have h2 (x : E) : fderiv ℝ (Real.cos ∘ fun x : E => 2 * π * ⟪x, ξ⟫_ℝ) x v =
        -(2 * π * ⟪ξ, v⟫_ℝ) * Real.sin (2 * π * ⟪x, ξ⟫_ℝ) := by
      rw [((Real.hasDerivAt_cos _).comp_hasFDerivAt x (hd x)).fderiv]
      simp
      ring
    rw [cosT, ContinuousLinearMap.integral_apply (integrable_cosT hf hfc ξ)]
    refine h1.trans ?_
    simp only [h2, ContinuousLinearMap.lsmul_apply, mul_smul]
    simp only [neg_smul, integral_neg, neg_neg, mul_smul, integral_smul]
    simp [sinT]
  · have h1 := (HasWeakFDeriv.of_contDiff (μ := volume)
      (Real.contDiff_sin.comp hsm)).integral_bilin_fderiv (ContinuousLinearMap.lsmul ℝ ℝ) hh1 hc
        (subset_univ _) v
    have h2 (x : E) : fderiv ℝ (Real.sin ∘ fun x : E => 2 * π * ⟪x, ξ⟫_ℝ) x v =
        (2 * π * ⟪ξ, v⟫_ℝ) * Real.cos (2 * π * ⟪x, ξ⟫_ℝ) := by
      rw [((Real.hasDerivAt_sin _).comp_hasFDerivAt x (hd x)).fderiv]
      simp
      ring
    rw [sinT, ContinuousLinearMap.integral_apply (integrable_sinT hf hfc ξ)]
    refine h1.trans ?_
    simp only [h2, ContinuousLinearMap.lsmul_apply, mul_smul]
    simp only [integral_smul]
    simp [cosT]

namespace FirstOrder

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F] {D : FirstOrder ℝ E F F'}

omit [MeasurableSpace E] [BorelSpace E] in
/-- An injective symbol is bounded below. -/
theorem exists_le_norm_symbolAt_of_injective
    (h : ∀ ξ : E, ξ ≠ 0 → Function.Injective (D.symbolAt (innerSL ℝ ξ))) :
    ∃ c > 0, ∀ (ξ : E) (v : F), c * (‖ξ‖ * ‖v‖) ≤ ‖D.symbolAt (innerSL ℝ ξ) v‖ := by
  have := FiniteDimensional.proper_real E
  have := FiniteDimensional.proper_real F
  have hcont : Continuous fun p : E × F => ‖D.symbolAt (innerSL ℝ p.1) p.2‖ := by
    simp only [symbolAt_apply]
    exact (D.symbol.continuous.comp (((StrongDual.smulRightL ℝ E F).continuous.comp
      ((innerSL ℝ).continuous.comp continuous_fst)).clm_apply continuous_snd)).norm
  obtain ⟨c, hc, h1⟩ : ∃ c > 0, ∀ p ∈ sphere (0 : E) 1 ×ˢ sphere (0 : F) 1,
      c ≤ ‖D.symbolAt (innerSL ℝ p.1) p.2‖ := by
    rcases (sphere (0 : E) 1 ×ˢ sphere (0 : F) 1).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun p hp => (h0 ▸ hp : p ∈ (∅ : Set (E × F))).elim⟩
    · obtain ⟨p, hp, hmin⟩ := ((isCompact_sphere (0 : E) 1).prod
        (isCompact_sphere (0 : F) 1)).exists_isMinOn h0 hcont.continuousOn
      refine ⟨_, norm_pos_iff.2 fun h2 => ?_, fun q hq => hmin hq⟩
      have h3 : p.2 = 0 :=
        h p.1 (ne_zero_of_mem_unit_sphere ⟨p.1, hp.1⟩) (h2.trans (map_zero _).symm)
      exact ne_zero_of_mem_unit_sphere ⟨p.2, hp.2⟩ h3
  refine ⟨c, hc, fun ξ v => ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h2 := h1 (‖ξ‖⁻¹ • ξ, ‖v‖⁻¹ • v) ⟨by simp [norm_smul, hξ], by simp [norm_smul, hv]⟩
  have h3 : D.symbolAt (innerSL ℝ (‖ξ‖⁻¹ • ξ)) (‖v‖⁻¹ • v) =
      (‖ξ‖⁻¹ * ‖v‖⁻¹) • D.symbolAt (innerSL ℝ ξ) v := by
    rw [map_smul, map_smul, symbolAt_smul, smul_apply, smul_smul, mul_comm]
    rfl
  rw [h3, norm_smul, norm_mul, norm_inv, norm_inv, norm_norm, norm_norm, ← mul_inv,
    le_inv_mul_iff₀ (by positivity)] at h2
  rwa [mul_comm c]

/-- **Injective symbols are elliptic**: if the linear map `σ ξ` is injective for every `ξ ≠ 0`, then
`‖φ'‖ ≤ K ‖σ(φ')‖` in `L²` for all smooth functions `φ` with compact support, with some `K`. -/
theorem exists_isElliptic_of_injective [FiniteDimensional ℝ F']
    (h : ∀ ξ : E, ξ ≠ 0 → Function.Injective (D.symbolAt (innerSL ℝ ξ))) (μ : Measure E)
    [μ.IsAddHaarMeasure] : ∃ K, D.IsElliptic K μ := by
  obtain ⟨c, hc, hD⟩ := exists_le_norm_symbolAt_of_injective h
  let b := stdOrthonormalBasis ℝ E
  refine ⟨c⁻¹.toNNReal, IsElliptic.of_isAddHaarMeasure (μ := volume)
    (fun φ hφ hφc => ?_) μ⟩
  have hf : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hfc := hφc.fderiv ℝ
  have hS : ContDiff ℝ ∞ fun x => D.symbol (fderiv ℝ φ x) := D.symbol.contDiff.comp hf
  have hSc : HasCompactSupport fun x => D.symbol (fderiv ℝ φ x) := hfc.comp_left (map_zero _)
  -- the transforms of the derivatives and of the values of the operator
  have k1 (T : E →L[ℝ] F) (ξ : E) (v : F) (r : ℝ) (hT : T = r • (innerSL ℝ ξ).smulRight v) :
      ENNReal.ofReal (c ^ 2) * ∑ i, ‖T (b i)‖ₑ ^ 2 ≤ ‖D.symbol T‖ₑ ^ 2 := by
    have h1 : ∑ i, ‖T (b i)‖ₑ ^ 2 = ENNReal.ofReal ((r * (‖ξ‖ * ‖v‖)) ^ 2) := by
      have h2 (i) : ‖T (b i)‖ₑ ^ 2 = ENNReal.ofReal (‖T (b i)‖ ^ 2) := by
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      simp only [h2]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
      congr 1
      simp only [hT, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        norm_smul, mul_pow]
      rw [← Finset.mul_sum, ← Finset.sum_mul, b.sum_sq_norm_inner_left, Real.norm_eq_abs, sq_abs]
    rw [h1, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hT, map_smul, ← symbolAt_apply, norm_smul, mul_pow _ (‖_‖), Real.norm_eq_abs, sq_abs,
      ← mul_pow, mul_left_comm, mul_pow]
    gcongr
    exact hD ξ v
  have k2 : ENNReal.ofReal (c ^ 2) * ∑ i, ∫⁻ x, ‖fderiv ℝ φ x (b i)‖ₑ ^ 2 ≤
      ∫⁻ x, ‖D.symbol (fderiv ℝ φ x)‖ₑ ^ 2 := by
    have e1 (i) := lintegral_sq_eq (h := fun x => fderiv ℝ φ x (b i))
      (hf.clm_apply contDiff_const) (hφc.fderiv_apply (𝕜 := ℝ) (b i))
    have e2 (i) (ξ : E) : cosT (fun x => fderiv ℝ φ x (b i)) ξ = cosT (fderiv ℝ φ) ξ (b i) :=
      cosT_clm hf.continuous hfc (ContinuousLinearMap.apply ℝ F (b i)) ξ
    have e3 (i) (ξ : E) : sinT (fun x => fderiv ℝ φ x (b i)) ξ = sinT (fderiv ℝ φ) ξ (b i) :=
      sinT_clm hf.continuous hfc (ContinuousLinearMap.apply ℝ F (b i)) ξ
    rw [Finset.sum_congr rfl fun i _ => (e1 i).1, ← lintegral_finsetSum' _ fun i _ => (e1 i).2,
      (lintegral_sq_eq hS hSc).1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    dsimp only
    rw [cosT_clm hf.continuous hfc, sinT_clm hf.continuous hfc, Finset.sum_add_distrib, mul_add]
    obtain ⟨e4, e5⟩ := cosT_fderiv hφ hφc ξ
    refine add_le_add ?_ ?_
    · simp only [e2]
      exact k1 _ ξ _ _ e4
    · simp only [e3]
      exact k1 _ ξ (cosT φ ξ) (-(2 * π)) (by rw [e5, neg_smul])
  -- the operator norm is at most the norm given by the basis
  have k3 : ENNReal.ofReal (c ^ 2) * ∫⁻ x, ‖fderiv ℝ φ x‖ₑ ^ 2 ≤
      ∫⁻ x, ‖D.symbol (fderiv ℝ φ x)‖ₑ ^ 2 := by
    refine le_trans ?_ k2
    rw [← lintegral_finsetSum' _ fun i _ =>
      (hf.clm_apply contDiff_const).continuous.aestronglyMeasurable.eNorm.pow_const 2]
    gcongr with x
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    exact ENNReal.ofReal_le_ofReal (norm_sq_le_sum_norm_sq b _)
  rw [← eLpNorm_two_sq hf.continuous.aestronglyMeasurable,
    ← eLpNorm_two_sq hS.continuous.aestronglyMeasurable, ENNReal.ofReal_pow hc.le, ← mul_pow] at k3
  have k4 := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 k3
  have k5 : ((c⁻¹.toNNReal : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hc]
    rfl
  rw [k5]
  exact (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1 k4

end FirstOrder
