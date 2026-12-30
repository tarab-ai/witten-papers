/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# A function of two variables as a function with values in `L²`

Let `φ` be a function on `E × Y` with compact support. Then `x ↦ φ (x, ·)` is a function on `E` with
values in `L²(Y)`. It is continuous if `φ` is continuous, and of class `C¹` if `φ` is.

## Main definitions

* `MeasureTheory.slice`: the function `x ↦ φ (x, ·)` with values in `L²`.

## Main statements

* `MeasureTheory.continuous_slice`, `MeasureTheory.contDiff_slice`.
* `MeasureTheory.coeFn_fderiv_slice`: the derivative.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal

namespace MeasureTheory

section slice

variable {E Y : Type*} [NormedAddCommGroup E] [NormedAddCommGroup Y] [MeasurableSpace Y]
  [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]

theorem memLp_slice {G : Type*} [NormedAddCommGroup G] {φ : E × Y → G} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (x : E) : MemLp (fun y => φ (x, y)) 2 ν := by
  refine (hφ.comp (Continuous.prodMk_right x)).memLp_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (hc.image continuous_snd) fun y hy => ?_
  by_contra h
  exact hy ⟨(x, y), subset_tsupport φ h, rfl⟩

open Classical in
variable (ν) in
/-- The function `x ↦ φ (x, ·)` with values in `L²`. -/
noncomputable def slice {G : Type*} [NormedAddCommGroup G] (φ : E × Y → G) (x : E) : Lp G 2 ν :=
  if h : MemLp (fun y => φ (x, y)) 2 ν then h.toLp _ else 0

theorem coeFn_slice {G : Type*} [NormedAddCommGroup G] {φ : E × Y → G} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (x : E) : slice ν φ x =ᵐ[ν] fun y => φ (x, y) := by
  rw [slice, dite_eq_left (memLp_slice hφ hc x)]
  exact MemLp.coeFn_toLp _

/-- The norm in `L²` of a bounded function which vanishes outside a compact set. -/
private theorem norm_le_of_forall {G : Type*} [NormedAddCommGroup G] {K : Set Y} (hK : IsCompact K)
    {f : Lp G 2 ν} {g : Y → G} (h : f =ᵐ[ν] g) {C : ℝ} (hC : 0 ≤ C) (h1 : ∀ y, ‖g y‖ ≤ C)
    (h2 : ∀ y ∉ K, g y = 0) : ‖f‖ ≤ C * ν.real K ^ (1 / (2 : ℝ≥0∞).toReal) := by
  have h3 : ‖f‖ ≤ ‖indicatorConstLp 2 hK.measurableSet (hK.measure_lt_top (μ := ν)).ne C‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    have h4 : (indicatorConstLp 2 hK.measurableSet (hK.measure_lt_top (μ := ν)).ne C : Y → ℝ) =ᵐ[ν]
      K.indicator fun _ => C := indicatorConstLp_coeFn
    filter_upwards [h, h4] with y e1 e2
    rw [e1, e2]
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, Real.norm_of_nonneg hC]
      exact h1 y
    · rw [h2 y hy, norm_zero]
      exact norm_nonneg _
  refine h3.trans_eq ?_
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Real.norm_of_nonneg hC]

theorem continuous_slice {G : Type*} [NormedAddCommGroup G] {φ : E × Y → G} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : Continuous (slice ν φ) := by
  have hu := hc.uniformContinuous_of_continuous hφ
  set K := Prod.snd '' tsupport φ
  have hK : IsCompact K := hc.image continuous_snd
  set m := ν.real K ^ (1 / (2 : ℝ≥0∞).toReal)
  have hm : 0 ≤ m := by positivity
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu (ε / (m + 1)) (by positivity)
  refine ⟨δ, hδ, fun x' hx' => ?_⟩
  rw [dist_eq_norm]
  have h1 : (slice ν φ x' - slice ν φ x : Lp G 2 ν) =ᵐ[ν] fun y => φ (x', y) - φ (x, y) := by
    filter_upwards [coeFn_slice (ν := ν) hφ hc x, coeFn_slice (ν := ν) hφ hc x',
      Lp.coeFn_sub (slice ν φ x') (slice ν φ x)] with y e1 e2 e3
    rw [e3, Pi.sub_apply, e1, e2]
  have h0 (z : E) (y : Y) (hy : y ∉ K) : φ (z, y) = 0 := by
    by_contra h2
    exact hy ⟨(z, y), subset_tsupport φ h2, rfl⟩
  have h2 := norm_le_of_forall hK h1 (C := ε / (m + 1)) (by positivity) (fun y => by
    rw [← dist_eq_norm]
    refine (h ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hx') (fun y hy => by rw [h0 _ y hy, h0 _ y hy, sub_zero])
  refine h2.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

theorem hasCompactSupport_slice {G : Type*} [NormedAddCommGroup G] {φ : E × Y → G}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) : HasCompactSupport (slice ν φ) := by
  refine HasCompactSupport.intro (hc.image continuous_fst) fun x hx => ?_
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ((coeFn_slice hφ hc x).mono fun y hy => ?_)
  rw [hy]
  by_contra h
  exact hx ⟨(x, y), subset_tsupport φ h, rfl⟩

end slice

section deriv

variable {E Y F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {φ : E × Y → F}

theorem hasFDerivAt_section (hφ : ContDiff ℝ 1 φ) (x : E) (y : Y) :
    HasFDerivAt (fun x => φ (x, y)) (fderiv ℝ φ (x, y) ∘L ContinuousLinearMap.inl ℝ E Y) x :=
  ((hφ.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)

theorem hasFDerivAt_section_right (hφ : ContDiff ℝ 1 φ) (x : E) (y : Y) :
    HasFDerivAt (fun y => φ (x, y)) (fderiv ℝ φ (x, y) ∘L ContinuousLinearMap.inr ℝ E Y) y :=
  ((hφ.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)

private theorem continuous_fderiv_inl (hφ : ContDiff ℝ 1 φ) :
    Continuous fun p => fderiv ℝ φ p ∘L ContinuousLinearMap.inl ℝ E Y :=
  (hφ.continuous_fderiv one_ne_zero).clm_comp continuous_const

private theorem hasCompactSupport_fderiv_inl (hc : HasCompactSupport φ) :
    HasCompactSupport fun p => fderiv ℝ φ p ∘L ContinuousLinearMap.inl ℝ E Y :=
  (hc.fderiv ℝ).comp_left (g := fun T : E × Y →L[ℝ] F => T ∘L ContinuousLinearMap.inl ℝ E Y)
    (ContinuousLinearMap.zero_comp _)

variable [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]

variable (E F ν) in
/-- An `L²` function with values in the linear maps as a linear map with values in `L²`. -/
private noncomputable def swapL2 : Lp (E →L[ℝ] F) 2 ν →L[ℝ] E →L[ℝ] Lp F 2 ν :=
  ((ContinuousLinearMap.apply ℝ F : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F).compLpL₂ 2 ν).flip

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [BorelSpace Y] [IsFiniteMeasureOnCompacts ν] in
private theorem coeFn_swapL2 (f : Lp (E →L[ℝ] F) 2 ν) (h : E) :
    swapL2 E F ν f h =ᵐ[ν] fun y => f y h :=
  ((ContinuousLinearMap.apply ℝ F : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F) h).coeFn_compLp f

private theorem hasFDerivAt_slice_aux (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (x : E) :
    HasFDerivAt (slice ν φ)
      (swapL2 E F ν (slice ν (fun p => fderiv ℝ φ p ∘L ContinuousLinearMap.inl ℝ E Y) x)) x := by
  set g := fun p => fderiv ℝ φ p ∘L ContinuousLinearMap.inl ℝ E Y
  have hg : Continuous g := continuous_fderiv_inl hφ
  have hgc : HasCompactSupport g := hasCompactSupport_fderiv_inl hc
  have hu := hgc.uniformContinuous_of_continuous hg
  set K := Prod.snd '' tsupport φ
  have hK : IsCompact K := hc.image continuous_snd
  set m := ν.real K ^ (1 / (2 : ℝ≥0∞).toReal)
  have hm : 0 ≤ m := by positivity
  have h0 (z : E) (y : Y) (hy : y ∉ K) : φ (z, y) = 0 := by
    by_contra h2
    exact hy ⟨(z, y), subset_tsupport φ h2, rfl⟩
  have h0' (z : E) (y : Y) (hy : y ∉ K) : g (z, y) = 0 := by
    have h2 : fderiv ℝ φ (z, y) = 0 := image_eq_zero_of_notMem_tsupport
      fun h3 => hy ⟨(z, y), tsupport_fderiv_subset ℝ h3, rfl⟩
    simp only [g, h2, ContinuousLinearMap.zero_comp]
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc0
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu (c / (m + 1)) (by positivity)
  filter_upwards [Metric.ball_mem_nhds x hδ] with x' hx'
  have h1 : (slice ν φ x' - slice ν φ x - swapL2 E F ν (slice ν g x) (x' - x) : Lp F 2 ν) =ᵐ[ν]
      fun y => φ (x', y) - φ (x, y) - g (x, y) (x' - x) := by
    filter_upwards [coeFn_slice (ν := ν) hφ.continuous hc x,
      coeFn_slice (ν := ν) hφ.continuous hc x', coeFn_slice (ν := ν) hg hgc x,
      coeFn_swapL2 (slice ν g x) (x' - x), Lp.coeFn_sub (slice ν φ x') (slice ν φ x),
      Lp.coeFn_sub (slice ν φ x' - slice ν φ x) (swapL2 E F ν (slice ν g x) (x' - x))]
      with y e1 e2 e3 e4 e5 e6
    rw [e6, Pi.sub_apply, e5, Pi.sub_apply, e1, e2, e4, e3]
  have h2 := norm_le_of_forall hK h1 (C := c / (m + 1) * ‖x' - x‖) (by positivity) (fun y => by
    refine (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun x => φ (x, y))
      (fun z _ => (hasFDerivAt_section hφ z y).hasFDerivWithinAt) (fun z hz => ?_)
        (mem_ball_self hδ) hx'
    rw [← dist_eq_norm]
    refine (h (a := (z, y)) (b := (x, y)) ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hz) (fun y hy => by rw [h0 _ y hy, h0 _ y hy, h0' _ y hy, zero_apply]; simp)
  refine h2.trans ?_
  rw [mul_right_comm]
  gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- The function `x ↦ φ (x, ·)` with values in `L²` is of class `C¹` if `φ` is of class `C¹` with
compact support. -/
theorem contDiff_slice (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ 1 (slice ν φ) :=
  contDiff_one_iff_hasFDerivAt.2 ⟨_, (swapL2 E F ν).continuous.comp
    (continuous_slice (continuous_fderiv_inl hφ) (hasCompactSupport_fderiv_inl hc)),
      hasFDerivAt_slice_aux hφ hc⟩

/-- The derivative of `x ↦ φ (x, ·)` is the partial derivative of `φ`. -/
theorem coeFn_fderiv_slice (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (x h : E) :
    fderiv ℝ (slice ν φ) x h =ᵐ[ν] fun y => fderiv ℝ φ (x, y) (h, 0) := by
  rw [(hasFDerivAt_slice_aux hφ hc x).fderiv]
  filter_upwards [coeFn_swapL2 (slice ν (fun p => fderiv ℝ φ p ∘L ContinuousLinearMap.inl ℝ E Y) x)
    h, coeFn_slice (ν := ν) (continuous_fderiv_inl hφ) (hasCompactSupport_fderiv_inl hc) x]
    with y e1 e2
  rw [e1, e2]
  rfl

end deriv

end MeasureTheory
