/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.QuotientBallVolume
import Geomlib.Fourier.PositiveDefinite
import Geomlib.MeasureTheory.BallSlab

/-!
# The Fourier transform of a ball in an odd dimension

For the ball `B` of radius `R` in `ℝ^{2k+1}` one has
`∫_B e^{-2πi⟨v, u⟩} dv = ω_{2k} ∫_{-R}^{R} (R² - s²)^k cos (2π|u| s) ds`: the slices of the ball
orthogonal to `u` are balls of dimension `2k`.

## Main statements

* `BallTransform.integral_closedBall_fourierChar`.
* `BallTransform.charInt_closedBall`: the function `charInt` for the measure of the ball and an
  isometric embedding.
* `BallTransform.integral_weight_one`, `BallTransform.integral_weight_five`: the integral over the
  slices in closed form for `k = 1` and `k = 5`.
-/

open MeasureTheory Set Metric MetricMeasure
open scoped RealInnerProductSpace FourierTransform

noncomputable section

namespace BallTransform

variable {m : ℕ}

/-- There is a rotation or reflection which maps `u` to a multiple of the first basis vector. -/
private theorem exists_isometry (u : EuclideanSpace ℝ (Fin (m + 1))) :
    ∃ g : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      g (‖u‖ • EuclideanSpace.single 0 1) = u :=
  ⟨(ℝ ∙ (‖u‖ • EuclideanSpace.single 0 1 - u))ᗮ.reflection, Submodule.reflection_sub (by
    simp [norm_smul])⟩

/-- **The Fourier transform of a ball** in `ℝ^{2k+1}`. -/
theorem integral_closedBall_fourierChar (k : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (u : EuclideanSpace ℝ (Fin (2 * k + 1))) :
    ∫ v in closedBall 0 R, (Real.fourierChar (-⟪v, u⟫) : ℂ) =
      ((omega (2 * k) * ∫ s in -R..R, (R ^ 2 - s ^ 2) ^ k * Real.cos (2 * Real.pi * ‖u‖ * s) : ℝ)
        : ℂ) := by
  -- the direction of `u` is the first coordinate
  obtain ⟨g, hg⟩ := exists_isometry u
  have h1 : ∫ v in closedBall 0 R, (Real.fourierChar (-⟪v, u⟫) : ℂ) =
      ∫ v in closedBall (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) R,
        (Real.fourierChar (-(‖u‖ * v 0)) : ℂ) := by
    rw [← g.measurePreserving.setIntegral_preimage_emb g.toHomeomorph.measurableEmbedding]
    have h2 : g ⁻¹' closedBall 0 R = closedBall 0 R := by
      rw [g.preimage_closedBall, map_zero]
    rw [h2]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only
    nth_rewrite 1 [← hg]
    rw [g.inner_map_map, inner_smul_right, EuclideanSpace.inner_single_right]
    simp
  rw [h1]
  -- Fubini
  let S : Set (ℝ × EuclideanSpace ℝ (Fin (2 * k))) := {p | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
  let F : ℝ × EuclideanSpace ℝ (Fin (2 * k)) → ℂ :=
    S.indicator fun p => (Real.fourierChar (-(‖u‖ * p.1)) : ℂ)
  have hc : Continuous fun s : ℝ => (Real.fourierChar (-(‖u‖ * s)) : ℂ) := by
    exact continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))
  have hF : AEStronglyMeasurable F (volume.prod volume) :=
    ((hc.comp continuous_fst).aestronglyMeasurable).indicator hS
  have hφ := EuclideanSpace.measurePreserving_fst_tail (m := 2 * k)
  have h3 (v : EuclideanSpace ℝ (Fin (2 * k + 1))) :
      F (v 0, WithLp.toLp 2 fun i => v i.succ) = (closedBall 0 R).indicator
        (fun v => (Real.fourierChar (-(‖u‖ * v 0)) : ℂ)) v := by
    have h4 : (v 0, WithLp.toLp 2 fun i => v i.succ) ∈ S ↔ v ∈ closedBall 0 R := by
      rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) hR, EuclideanSpace.norm_sq_eq v,
        Fin.sum_univ_succ]
      change v 0 ^ 2 + ‖(WithLp.toLp 2 fun i => v i.succ : EuclideanSpace ℝ (Fin (2 * k)))‖ ^ 2 ≤
        R ^ 2 ↔ _
      rw [EuclideanSpace.norm_sq_eq]
      simp
    by_cases h5 : v ∈ closedBall 0 R
    · rw [indicator_of_mem h5]
      exact indicator_of_mem (h4.2 h5) _
    · rw [indicator_of_notMem h5]
      exact indicator_of_notMem (mt h4.1 h5) _
  have hint : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← hφ.map_eq] at hF ⊢
    refine (integrable_map_measure hF hφ.aemeasurable).2 ?_
    have h4 : (F ∘ fun v : EuclideanSpace ℝ (Fin (2 * k + 1)) =>
        (v 0, WithLp.toLp 2 fun i => v i.succ)) = (closedBall 0 R).indicator
          (fun v => (Real.fourierChar (-(‖u‖ * v 0)) : ℂ)) := funext h3
    rw [h4, integrable_indicator_iff measurableSet_closedBall]
    exact (hc.comp (by fun_prop)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h4 : ∫ v in closedBall (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) R,
      (Real.fourierChar (-(‖u‖ * v 0)) : ℂ) = ∫ p, F p ∂(volume.prod volume) := by
    rw [← integral_indicator measurableSet_closedBall, ← Measure.volume_eq_prod, ← hφ.map_eq,
      integral_map hφ.aemeasurable (by
        rw [hφ.map_eq, Measure.volume_eq_prod]
        exact hF)]
    exact integral_congr_ae (.of_forall fun v => (h3 v).symm)
  -- the slices
  have h5 (s : ℝ) : ∫ z, F (s, z) = (Icc (-R) R).indicator (fun s =>
      ((omega (2 * k) * (R ^ 2 - s ^ 2) ^ k : ℝ) : ℂ) * (Real.fourierChar (-(‖u‖ * s)) : ℂ)) s := by
    by_cases hs : s ∈ Icc (-R) R
    · have h6 : s ^ 2 ≤ R ^ 2 := sq_le_sq' hs.1 hs.2
      have h7 : (fun z => F (s, z)) = (closedBall 0 √(R ^ 2 - s ^ 2)).indicator
          fun _ => (Real.fourierChar (-(‖u‖ * s)) : ℂ) := by
        ext z
        have h8 : (s, z) ∈ S ↔ z ∈ closedBall 0 √(R ^ 2 - s ^ 2) := by
          rw [mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) (by linarith)]
          exact ⟨fun h => le_sub_iff_add_le'.2 h, fun h => le_sub_iff_add_le'.1 h⟩
        by_cases h9 : z ∈ closedBall 0 √(R ^ 2 - s ^ 2)
        · rw [indicator_of_mem h9]
          exact indicator_of_mem (h8.2 h9) _
        · rw [indicator_of_notMem h9]
          exact indicator_of_notMem (mt h8.1 h9) _
      rw [h7, integral_indicator measurableSet_closedBall, setIntegral_const, indicator_of_mem hs,
        Complex.real_smul]
      congr 2
      have h10 := volume_closedBall_eq_omega (0 : EuclideanSpace ℝ (Fin (2 * k)))
        (Real.sqrt_nonneg (R ^ 2 - s ^ 2))
      rw [measureReal_def, h10, finrank_euclideanSpace_fin,
        ENNReal.toReal_ofReal (mul_nonneg (omega_pos _).le (by positivity)),
        pow_mul, Real.sq_sqrt (by linarith)]
    · have h7 : (fun z => F (s, z)) = fun _ => 0 := by
        ext z
        refine indicator_of_notMem (fun h => hs ?_) _
        have h8 : s ^ 2 + ‖z‖ ^ 2 ≤ R ^ 2 := h
        exact abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖z‖]) hR)
      rw [h7, integral_zero, indicator_of_notMem hs]
  rw [h4, integral_prod F hint]
  simp only [h5]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  -- the imaginary part is odd
  have h6 (s : ℝ) : (Real.fourierChar (-(‖u‖ * s)) : ℂ) = (Real.cos (2 * Real.pi * ‖u‖ * s) : ℂ) -
      (Real.sin (2 * Real.pi * ‖u‖ * s) : ℂ) * Complex.I := by
    rw [Real.fourierChar_apply, show ((2 * Real.pi * -(‖u‖ * s) : ℝ) : ℂ) * Complex.I =
      ((-(2 * Real.pi * ‖u‖ * s) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have h7 : ∫ s in -R..R, (R ^ 2 - s ^ 2) ^ k * Real.sin (2 * Real.pi * ‖u‖ * s) = 0 := by
    have h8 := intervalIntegral.integral_comp_neg (a := -R) (b := R)
      fun s => (R ^ 2 - s ^ 2) ^ k * Real.sin (2 * Real.pi * ‖u‖ * s)
    simp only [neg_sq, mul_neg, Real.sin_neg, neg_neg, intervalIntegral.integral_neg] at h8
    linarith
  have h8 (s : ℝ) : ((omega (2 * k) * (R ^ 2 - s ^ 2) ^ k : ℝ) : ℂ) *
      (Real.fourierChar (-(‖u‖ * s)) : ℂ) =
      ((omega (2 * k) * ((R ^ 2 - s ^ 2) ^ k * Real.cos (2 * Real.pi * ‖u‖ * s)) : ℝ) : ℂ) -
        ((omega (2 * k) * ((R ^ 2 - s ^ 2) ^ k * Real.sin (2 * Real.pi * ‖u‖ * s)) : ℝ) : ℂ) *
          Complex.I := by
    rw [h6]
    push_cast
    ring
  simp only [h8]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h7]
  simp

/-- The function `charInt` for the ball in `ℝ^{2k+1}` and an isometric embedding. -/
theorem charInt_closedBall {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (k : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (T : W →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * k + 1))) (w : W) :
    PositiveDefinite.charInt (volume.restrict (closedBall 0 R)) T.toContinuousLinearMap w =
      ((omega (2 * k) * ∫ s in -R..R, (R ^ 2 - s ^ 2) ^ k * Real.cos (2 * Real.pi * ‖w‖ * s) : ℝ)
        : ℂ) := by
  rw [PositiveDefinite.charInt]
  have h := integral_closedBall_fourierChar k R hR (T w)
  rw [T.norm_map] at h
  exact h

/-! ### The integral over the slices -/

/-- The integral over the slices depends only on the product of the radius and the frequency. -/
theorem integral_weight_scale (k : ℕ) (R : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    ∫ s in -R..R, (R ^ 2 - s ^ 2) ^ k * Real.cos (κ * s) =
      (κ ^ (2 * k + 1))⁻¹ * ∫ x in -(κ * R)..κ * R, ((κ * R) ^ 2 - x ^ 2) ^ k * Real.cos x := by
  have h1 := intervalIntegral.integral_comp_mul_left (a := -R) (b := R)
    (fun x => ((κ * R) ^ 2 - x ^ 2) ^ k * Real.cos x) hκ
  have h2 (s : ℝ) : ((κ * R) ^ 2 - (κ * s) ^ 2) ^ k * Real.cos (κ * s) =
      κ ^ (2 * k) * ((R ^ 2 - s ^ 2) ^ k * Real.cos (κ * s)) := by
    rw [show (κ * R) ^ 2 - (κ * s) ^ 2 = κ ^ 2 * (R ^ 2 - s ^ 2) by ring, mul_pow, ← pow_mul]
    ring
  simp only [h2] at h1
  rw [intervalIntegral.integral_const_mul, smul_eq_mul, mul_neg] at h1
  rw [pow_succ κ, mul_inv, mul_assoc, ← h1, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hκ),
    one_mul]

/-- The case `k = 1`, the ball in dimension 3. -/
theorem integral_weight_one (t : ℝ) : ∫ x in -t..t, (t ^ 2 - x ^ 2) ^ 1 * Real.cos x =
    4 * Real.sin t - 4 * t * Real.cos t := by
  have h (x : ℝ) : HasDerivAt (fun x => (t ^ 2 - x ^ 2 + 2) * Real.sin x - 2 * x * Real.cos x)
      ((t ^ 2 - x ^ 2) ^ 1 * Real.cos x) x := by
    have h1 : HasDerivAt (fun x => t ^ 2 - x ^ 2 + 2) (-(2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_sub (t ^ 2)).add_const 2
    have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    refine ((h1.mul (Real.hasDerivAt_sin x)).sub (h2.mul (Real.hasDerivAt_cos x))).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (Continuous.intervalIntegrable (by fun_prop) _ _), Real.sin_neg, Real.cos_neg]
  ring

open Polynomial in
/-- The case `k = 5`, the ball in dimension 11. -/
theorem integral_weight_five (t : ℝ) : ∫ x in -t..t, (t ^ 2 - x ^ 2) ^ 5 * Real.cos x =
    115200 * (t ^ 4 - 28 * t ^ 2 + 63) * Real.sin t -
      7680 * t * (t ^ 4 - 105 * t ^ 2 + 945) * Real.cos t := by
  let A : ℝ[X] := C (t ^ 10 + 10 * t ^ 8 + 240 * t ^ 6 + 7200 * t ^ 4 + 201600 * t ^ 2 + 3628800) +
    C (-5 * t ^ 8 - 120 * t ^ 6 - 3600 * t ^ 4 - 100800 * t ^ 2 - 1814400) * X ^ 2 +
    C (10 * t ^ 6 + 300 * t ^ 4 + 8400 * t ^ 2 + 151200) * X ^ 4 +
    C (-10 * t ^ 4 - 280 * t ^ 2 - 5040) * X ^ 6 + C (5 * t ^ 2 + 90) * X ^ 8 - X ^ 10
  have h (x : ℝ) : HasDerivAt (fun x => A.eval x * Real.sin x +
      (derivative A).eval x * Real.cos x) ((t ^ 2 - x ^ 2) ^ 5 * Real.cos x) x := by
    refine (((A.hasDerivAt x).mul (Real.hasDerivAt_sin x)).add
      (((derivative A).hasDerivAt x).mul (Real.hasDerivAt_cos x))).congr_deriv ?_
    simp [A, derivative_pow]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (Continuous.intervalIntegrable (by fun_prop) _ _), Real.sin_neg, Real.cos_neg]
  simp [A, derivative_pow]
  ring

end BallTransform

end
