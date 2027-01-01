/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Schwartz functions with a positive Fourier transform from finite measures

Let `μ` be a finite measure with bounded support on a Euclidean space `V` and `T : W → V` a linear
map from another Euclidean space, for example the inclusion of a subspace. The function
`charInt μ T w = ∫ e^{-2πi⟨v, T w⟩} dμ(v)` on `W` is smooth and its derivatives are bounded. It is
the Fourier transform of the image of `μ` under the adjoint of `T`. If `g` is a Schwartz function on
`W` with `𝓕 g ≥ 0`, the product `charInt μ T · g` is a Schwartz function, and its Fourier transform
is the convolution of `𝓕 g` with a positive measure, so it is `≥ 0`.

## Main statements

* `PositiveDefinite.charInt`, `PositiveDefinite.hasTemperateGrowth_charInt`.
* `PositiveDefinite.mulCharInt`: the product as a Schwartz function.
* `PositiveDefinite.fourier_mulCharInt`: its Fourier transform `x ↦ ∫ 𝓕 g (x + T* v) dμ(v)`.
* `PositiveDefinite.fourier_mulCharInt_nonneg`.
-/

open MeasureTheory Module Filter
open scoped RealInnerProductSpace SchwartzMap FourierTransform ComplexOrder

noncomputable section

namespace PositiveDefinite

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The bilinear form `(v, w) ↦ ⟨v, T w⟩`. -/
def form (T : W →L[ℝ] V) : V →L[ℝ] W →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ W V ℝ).flip T ∘L innerSL ℝ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The values of the bilinear form. -/
theorem form_apply (T : W →L[ℝ] V) (v : V) (w : W) : form T v w = ⟪v, T w⟫ := rfl

/-- The function `w ↦ ∫ e^{-2πi⟨v, T w⟩} dμ(v)`. -/
def charInt (μ : Measure V) (T : W →L[ℝ] V) (w : W) : ℂ :=
  ∫ v, (Real.fourierChar (-⟪v, T w⟫) : ℂ) ∂μ

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- `charInt` as a Fourier integral in the sense of Mathlib. -/
theorem charInt_eq (μ : Measure V) (T : W →L[ℝ] V) : charInt μ T =
    VectorFourier.fourierIntegral 𝐞 μ (form T).toLinearMap₁₂ (fun _ => (1 : ℂ)) := by
  ext w
  simp only [charInt, VectorFourier.fourierIntegral, Circle.smul_def, smul_eq_mul, mul_one]
  rfl

variable {μ : Measure V} [IsFiniteMeasure μ] {R : ℝ}

/-- **All derivatives of `charInt μ T` are bounded**, if the support of `μ` is bounded. -/
theorem hasTemperateGrowth_charInt (hμ : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (T : W →L[ℝ] V) :
    (charInt μ T).HasTemperateGrowth := by
  have h1 (n : ℕ) : Integrable (fun v => ‖v‖ ^ n * ‖(1 : ℂ)‖) μ := by
    refine Integrable.of_bound (C := R ^ n) (by fun_prop) ?_
    filter_upwards [hμ] with v hv
    rw [norm_one, mul_one, norm_pow, norm_norm]
    gcongr
  rw [charInt_eq]
  refine ⟨VectorFourier.contDiff_fourierIntegral (form T) fun n _ => h1 n, fun n => ?_⟩
  refine ⟨0, (2 * Real.pi * ‖form T‖) ^ n * R ^ n * μ.real Set.univ, fun w => ?_⟩
  rw [VectorFourier.iteratedFDeriv_fourierIntegral (N := ⊤) (form T) (fun n _ => h1 n)
    aestronglyMeasurable_const le_top, pow_zero, mul_one]
  refine (norm_integral_le_of_norm_le_const (C := (2 * Real.pi * ‖form T‖) ^ n * R ^ n) ?_)
  filter_upwards [hμ] with v hv
  rw [Circle.norm_smul]
  refine (VectorFourier.norm_fourierPowSMulRight_le (form T) _ v n).trans ?_
  rw [norm_one, mul_one]
  gcongr

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- The product `charInt μ T · g`, a Schwartz function. -/
def mulCharInt (μ : Measure V) (T : W →L[ℝ] V) (g : 𝓢(W, ℂ)) : 𝓢(W, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (charInt μ T) g

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
/-- The values of the product. -/
theorem mulCharInt_apply (hμ : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (T : W →L[ℝ] V) (g : 𝓢(W, ℂ))
    (w : W) : mulCharInt μ T g w = charInt μ T w * g w := by
  rw [mulCharInt, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_charInt hμ T),
    smul_eq_mul]

/-- **The Fourier transform of the product** is the convolution of `𝓕 g` with the image of `μ`. -/
theorem fourier_mulCharInt (hμ : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (T : W →L[ℝ] V) (g : 𝓢(W, ℂ))
    (x : W) : 𝓕 (mulCharInt μ T g) x = ∫ v, 𝓕 g (x + T.adjoint v) ∂μ := by
  have hg : Integrable (fun w => Real.fourierChar (-⟪w, x⟫) • g w) volume := by
    refine g.integrable.norm.mono' ?_ (.of_forall fun w => (Circle.norm_smul _ _).le)
    exact (Continuous.smul (Real.continuous_fourierChar.comp (by fun_prop))
      g.continuous).aestronglyMeasurable
  have h1 := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := μ) (ν := volume)
    (L := (form T).toLinearMap₁₂) (f := fun _ => (1 : ℂ)) Real.continuous_fourierChar
    (form T).continuous₂ (integrable_const _) hg
  rw [← charInt_eq] at h1
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  calc ∫ w, Real.fourierChar (-⟪w, x⟫) • mulCharInt μ T g w
      = ∫ w, charInt μ T w • Real.fourierChar (-⟪w, x⟫) • g w := by
        refine integral_congr_ae (.of_forall fun w => ?_)
        simp only [mulCharInt_apply hμ, Circle.smul_def, smul_eq_mul]
        ring
    _ = _ := h1
    _ = _ := by
        refine integral_congr_ae (.of_forall fun v => ?_)
        simp only [one_smul]
        rw [SchwartzMap.fourier_coe, Real.fourier_eq, VectorFourier.fourierIntegral]
        refine integral_congr_ae (.of_forall fun w => ?_)
        simp only [Circle.smul_def, smul_eq_mul]
        rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
        congr 3
        change -⟪v, T w⟫ + -⟪w, x⟫ = -⟪w, x + T.adjoint v⟫
        rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, real_inner_comm v]
        ring

/-- **The Fourier transform of the product is `≥ 0`**, if that of `g` is `≥ 0`. -/
theorem fourier_mulCharInt_nonneg (hμ : ∀ᵐ v ∂μ, ‖v‖ ≤ R) (T : W →L[ℝ] V)
    {g : 𝓢(W, ℂ)} (hg : ∀ x, 0 ≤ 𝓕 g x) (x : W) : 0 ≤ 𝓕 (mulCharInt μ T g) x := by
  rw [fourier_mulCharInt hμ]
  exact integral_nonneg fun v => hg _

end PositiveDefinite

end
