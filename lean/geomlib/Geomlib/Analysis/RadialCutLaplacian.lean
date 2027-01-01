/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SpecialFunctions.RadialCut
import Geomlib.Fourier.BallBessel
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The equation of the radial eigenfunction, cut off at the first critical point

Context (true and complete): pure mathematics, analysis on `ℝⁿ`. Nothing here concerns cryptography
or security.

Let `F = radialBessel n`, `j = besselZero n`, `k = j / R`, and let `ψ` be the function
`F(k|x|) - F(j)` for `|x| ≤ R`, and `0` for `|x| > R`, on `ℝⁿ`. Since `F'(j) = 0`, the function `ψ`
is of class `C¹`, and in the sense of distributions

  `(-Δ - k²) ψ = k² F(j) 1_{B_R}`, `Δ = ∑ ∂ᵢ²`.

This is `integral_radialCut_mul_laplacian`. The test function `φ` is only of class `C²`, and it may
have any support, because `ψ` has compact support; plane waves are allowed.

Proof: two partial integrations with Lipschitz functions of compact support, the first with `ψ` and
the field `∇φ`, the second with `χ(|x|) = ψ'(|x|)/|x|` and the field `φ(x) x`.

## Main statements

* `trace_fderiv_gradient`: `div ∇φ = Δφ`.
* `integral_radialCut_mul_laplacian`: the equation.
-/

open MeasureTheory Set Metric Filter Module
open scoped RealInnerProductSpace Topology NNReal Gradient InnerProductSpace Laplacian

noncomputable section

/-- **`div ∇φ = Δφ`** for a function of class `C²`. -/
theorem trace_fderiv_gradient {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) (x : V) :
    LinearMap.trace ℝ V (fderiv ℝ (∇ φ) x) = Δ φ x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  let b := stdOrthonormalBasis ℝ V
  have h2 (i) : HasFDerivAt (fun y => fderiv ℝ φ y (b i))
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp x h1.hasFDerivAt
  have h3 : ∇ φ = fun y => ∑ i, fderiv ℝ φ y (b i) • b i := by
    funext y
    rw [← b.sum_repr (∇ φ y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [b.repr_apply_apply, real_inner_comm, ← toDual_gradient]
    rfl
  have h4 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (h2 i).smul_const (b i)
  rw [h3, h4.fderiv, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply]
  have h5 : ((∑ i, ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp
      (fderiv ℝ (fderiv ℝ φ) x)).smulRight (b i) : V →L[ℝ] V) : V →ₗ[ℝ] V) =
        ∑ i, (((ContinuousLinearMap.apply ℝ ℝ (b i)).comp
          (fderiv ℝ (fderiv ℝ φ) x) : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ).smulRight (b i) := by
    ext v
    simp
  rw [h5, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_smulRight]
  rfl

namespace MetricMeasure

variable {n : ℕ} {R : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The derivative of the norm. -/
private theorem hasFDerivAt_norm {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun x : E => ‖x‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  have h2 : (fun x : E => √(‖x‖ ^ 2)) = fun x => ‖x‖ := by
    funext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [h2, Real.sqrt_sq (norm_nonneg x)] at h1
  refine h1.congr_fderiv ?_
  ext v
  simp
  field_simp

/-- The function `χ(r) = ψ'(r)/r = -(k²/n) F_{n+2}(k r)` for `r ≤ R`, and `0` beyond. -/
private def slope (n : ℕ) (R r : ℝ) : ℝ :=
  if r ≤ R then -((besselZero n / R) ^ 2 / n) * radialBessel (n + 2) (besselZero n / R * r) else 0

private theorem radialCutDeriv_eq (hn : 0 < n) (r : ℝ) :
    radialCutDeriv n R r = slope n R r * r := by
  unfold radialCutDeriv slope
  split_ifs
  · rw [deriv_radialBessel_eq hn]
    ring
  · rw [zero_mul]

private theorem slope_of_ge (hn : 0 < n) (hR : 0 < R) {r : ℝ} (hr : R ≤ r) : slope n R r = 0 := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [slope, ite_eq_left le_rfl, besselZero_div_mul_self hR, radialBessel_add_two_besselZero hn,
      mul_zero]
  · rw [slope, ite_eq_right (not_le.2 hr)]

/-- A function of `|x|` that is a smooth function up to `R` and `0` beyond is Lipschitz. -/
private theorem exists_lipschitzWith {h g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (h1 : ∀ r ≤ R, h r = g r) (h2 : ∀ r, R ≤ r → h r = 0) :
    HasCompactSupport (fun x : E => h ‖x‖) ∧ ∃ C, LipschitzWith C fun x : E => h ‖x‖ := by
  have hc : HasCompactSupport (fun x : E => h ‖x‖) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact h2 _ hx.le
  refine ⟨hc, ?_⟩
  have h3 : (fun x : E => h ‖x‖) = g ∘ fun x : E => min ‖x‖ R := by
    funext x
    simp only [Function.comp_apply]
    rcases le_total ‖x‖ R with h4 | h4
    · rw [min_eq_left h4, h1 _ h4]
    · rw [min_eq_right h4, h2 _ h4, ← h1 R le_rfl, h2 R le_rfl]
  have h4 : LocallyLipschitz fun x : E => h ‖x‖ := by
    rw [h3]
    exact hg.locallyLipschitz.comp
      (lipschitzWith_one_norm.locallyLipschitz.min (LocallyLipschitz.const R))
  exact exists_lipschitzWith_of_tsupport_subset isOpen_univ h4.locallyLipschitzOn hc
    (subset_univ _)

private theorem contDiff_scaled (m : ℕ) (k : ℝ) : ContDiff ℝ 1 fun r => radialBessel m (k * r) :=
  ((contDiff_radialBessel m).of_le (by simp)).comp (contDiff_const.mul contDiff_id)

private theorem lipschitz_cut (hR : 0 < R) :
    HasCompactSupport (fun x : E => radialCut n R ‖x‖) ∧
      ∃ C, LipschitzWith C fun x : E => radialCut n R ‖x‖ :=
  exists_lipschitzWith ((contDiff_scaled n (besselZero n / R)).sub contDiff_const)
    (fun _ hr => by rw [radialCut, ite_eq_left hr]) fun _ hr => radialCut_of_ge hR hr

/-- `ψ` has compact support. -/
theorem hasCompactSupport_radialCut_norm (hR : 0 < R) :
    HasCompactSupport fun x : EuclideanSpace ℝ (Fin n) => radialCut n R ‖x‖ :=
  (lipschitz_cut hR).1

/-- `ψ` is continuous. -/
theorem continuous_radialCut_norm (hR : 0 < R) :
    Continuous fun x : EuclideanSpace ℝ (Fin n) => radialCut n R ‖x‖ :=
  (lipschitz_cut hR).2.choose_spec.continuous

private theorem lipschitz_slope (hn : 0 < n) (hR : 0 < R) :
    HasCompactSupport (fun x : E => slope n R ‖x‖) ∧
      ∃ C, LipschitzWith C fun x : E => slope n R ‖x‖ :=
  exists_lipschitzWith (contDiff_const.mul (contDiff_scaled (n + 2) (besselZero n / R)))
    (fun _ hr => by rw [slope, ite_eq_left hr]) fun _ hr => slope_of_ge hn hR hr

/-- The gradient of `ψ` is `χ(|x|) x`. -/
private theorem fderiv_cut (hn : 0 < n) (hR : 0 < R) {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ (fun x : E => radialCut n R ‖x‖) x v = slope n R ‖x‖ * ⟪x, v⟫ := by
  have h1 := (hasDerivAt_radialCut hn hR ‖x‖).comp_hasFDerivAt x (hasFDerivAt_norm hx)
  have h2 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [show (fun x : E => radialCut n R ‖x‖) = radialCut n R ∘ fun x : E => ‖x‖ from rfl, h1.fderiv,
    radialCutDeriv_eq hn]
  simp
  field_simp

/-- `n χ(r) + r χ'(r) = -k² F_n(k r)`, in the form with the derivative of `χ(|x|)` in the direction
`x`. -/
private theorem fderiv_slope (hn : 0 < n) {x : E} (hx : x ≠ 0) (hx' : ‖x‖ ≠ R) (c : ℝ) :
    n * slope n R ‖x‖ * c + fderiv ℝ (fun x : E => slope n R ‖x‖) x (c • x) =
      (ball (0 : E) R).indicator (fun x => -((besselZero n / R) ^ 2 *
        radialBessel n (besselZero n / R * ‖x‖))) x * c := by
  set k := besselZero n / R with hk
  have h2 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rcases lt_or_gt_of_ne hx' with h | h
  · have h3 : (fun x : E => slope n R ‖x‖) =ᶠ[𝓝 x]
        (fun r => -(k ^ 2 / n) * radialBessel (n + 2) (k * r)) ∘ fun x => ‖x‖ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h)] with y hy
      rw [slope, ite_eq_left (mem_ball_zero_iff.1 hy).le]
      rfl
    have h4 : HasDerivAt (fun r => -(k ^ 2 / n) * radialBessel (n + 2) (k * r))
        (-(k ^ 2 / n) * (k * deriv (radialBessel (n + 2)) (k * ‖x‖))) ‖x‖ :=
      (hasDerivAt_scaled (by lia) k ‖x‖).const_mul _
    rw [h3.fderiv_eq, (h4.comp_hasFDerivAt x (hasFDerivAt_norm hx)).fderiv,
      indicator_of_mem (mem_ball_zero_iff.2 h), slope, ite_eq_left h.le, ← hk,
      deriv_radialBessel_eq (by lia), radialBessel_eq_sub hn]
    simp
    field_simp
    ring
  · have h3 : (fun x : E => slope n R ‖x‖) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_closedBall (x := (0 : E)) (ε := R)).isOpen_compl.mem_nhds
        (by simpa using h)] with y hy
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
      rw [slope, ite_eq_right (not_le.2 hy)]
    rw [h3.fderiv_eq, slope, ite_eq_right (not_le.2 h), indicator_of_notMem (by simpa using h.le)]
    simp

/-- **The equation of the radial eigenfunction, cut off at the first critical point.** Let
`k = j / R` and `ψ(x) = radialCut n R ‖x‖`, that is `F(k|x|) - F(j)` on the ball of radius `R` and
`0` outside. For every function `φ` of class `C²`

  `∫ ψ (Δφ + k² φ) = -k² F(j) ∫_{B_R} φ`.

So `(-Δ - k²) ψ = k² F(j) 1_{B_R}` in the sense of distributions, with `Δ = ∑ ∂ᵢ²`. -/
theorem integral_radialCut_mul_laplacian (hn : 0 < n) (hR : 0 < R)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ∫ x : E, radialCut n R ‖x‖ * (Δ φ x + (besselZero n / R) ^ 2 * φ x) =
      -((besselZero n / R) ^ 2 * radialBessel n (besselZero n)) * ∫ x in ball (0 : E) R, φ x := by
  have : Nontrivial E := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  set k := besselZero n / R with hk
  obtain ⟨c1, C1, L1⟩ := lipschitz_cut (n := n) hR
  obtain ⟨c2, C2, L2⟩ := lipschitz_slope hn hR
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hgrad : ContDiff ℝ 1 (∇ φ) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp h1
  have hlap : Continuous (Δ φ) := by
    have h1 : Δ φ = fun x => LinearMap.trace ℝ E (fderiv ℝ (∇ φ) x) :=
      funext fun x => (trace_fderiv_gradient hφ x).symm
    rw [h1]
    exact ((LinearMap.trace ℝ E).comp
      (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional.comp
        (hgrad.continuous_fderiv (by norm_num))
  have h0 : ∀ᵐ x : E, x ≠ 0 ∧ ‖x‖ ≠ R := by
    have h1 : ∀ᵐ x : E, x ∉ sphere (0 : E) R :=
      measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere_of_ne_zero _ _ hR.ne')
    have h2 : ∀ᵐ x : E, x ∉ ({0} : Set E) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
    filter_upwards [h1, h2] with x h3 h4
    exact ⟨h4, fun h => h3 (mem_sphere_zero_iff_norm.2 h)⟩
  have hd : Continuous fun x : E => fderiv ℝ φ x x :=
    (hφ1.continuous_fderiv (by norm_num)).clm_apply continuous_id
  -- the first partial integration
  have e1 : ∫ x : E, slope n R ‖x‖ * fderiv ℝ φ x x = -∫ x : E, radialCut n R ‖x‖ * Δ φ x := by
    have h1 := L1.integral_fderiv_apply_eq volume c1 isOpen_univ (subset_univ _)
      hgrad.contDiffOn
    rw [setIntegral_univ, setIntegral_univ] at h1
    simp only [trace_fderiv_gradient hφ] at h1
    rw [← h1]
    refine integral_congr_ae (h0.mono fun x hx => ?_)
    simp only
    rw [fderiv_cut hn hR hx.1, real_inner_comm, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      toDual_gradient]
  -- the second partial integration
  have hv : ContDiff ℝ 1 fun x : E => φ x • x := hφ1.smul contDiff_id
  have e2 := L2.integral_fderiv_apply_eq volume c2 isOpen_univ (subset_univ _) hv.contDiffOn
  rw [setIntegral_univ, setIntegral_univ] at e2
  have h2 (x : E) : LinearMap.trace ℝ E (fderiv ℝ (fun x : E => φ x • x) x) =
      n * φ x + fderiv ℝ φ x x := by
    rw [(hφ1.differentiable (by norm_num) x).hasFDerivAt.trace_fderiv_smul_self,
      finrank_euclideanSpace_fin]
  simp only [h2] at e2
  -- the integrals over the ball
  have hF : Continuous fun x : E => radialBessel n (k * ‖x‖) :=
    (contDiff_radialBessel n).continuous.comp (by fun_prop)
  have hball {f : E → ℝ} (hf : Continuous f) : IntegrableOn f (ball 0 R) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)).mono_set
      ball_subset_closedBall
  have i1 : Integrable fun x : E => slope n R ‖x‖ * φ x :=
    (L2.continuous.mul hφ.continuous).integrable_of_hasCompactSupport c2.mul_right
  have i2 : Integrable fun x : E => slope n R ‖x‖ * fderiv ℝ φ x x :=
    (L2.continuous.mul hd).integrable_of_hasCompactSupport c2.mul_right
  have i3 : Integrable fun x : E => radialCut n R ‖x‖ * Δ φ x :=
    (L1.continuous.mul hlap).integrable_of_hasCompactSupport c1.mul_right
  have i4 : Integrable fun x : E => radialCut n R ‖x‖ * φ x :=
    (L1.continuous.mul hφ.continuous).integrable_of_hasCompactSupport c1.mul_right
  have i5 : IntegrableOn (fun x : E => radialBessel n (k * ‖x‖) * φ x) (ball 0 R) :=
    hball (hF.mul hφ.continuous)
  have e3 : (fun x : E => fderiv ℝ (fun x : E => slope n R ‖x‖) x (φ x • x)) =ᵐ[volume]
      fun x => (ball (0 : E) R).indicator (fun x => -k ^ 2 * (radialBessel n (k * ‖x‖) * φ x)) x -
        n * (slope n R ‖x‖ * φ x) := by
    filter_upwards [h0] with x hx
    have h3 := fderiv_slope hn hx.1 hx.2 (φ x)
    rw [← hk] at h3
    by_cases h4 : x ∈ ball (0 : E) R
    · rw [indicator_of_mem h4] at h3 ⊢
      linarith
    · rw [indicator_of_notMem h4] at h3 ⊢
      linarith
  have e4 : ∫ x : E, slope n R ‖x‖ * (n * φ x + fderiv ℝ φ x x) =
      n * (∫ x : E, slope n R ‖x‖ * φ x) + ∫ x : E, slope n R ‖x‖ * fderiv ℝ φ x x := by
    rw [← integral_const_mul, ← integral_add (i1.const_mul _) i2]
    congr 1
    funext x
    ring
  rw [integral_congr_ae e3, integral_sub ((integrable_indicator_iff measurableSet_ball).2
    (i5.const_mul _)) (i1.const_mul _), integral_indicator measurableSet_ball, integral_const_mul,
    integral_const_mul, e4, e1] at e2
  have e5 : ∫ x : E, radialCut n R ‖x‖ * φ x = (∫ x in ball (0 : E) R,
      radialBessel n (k * ‖x‖) * φ x) -
        radialBessel n (besselZero n) * ∫ x in ball (0 : E) R, φ x := by
    rw [← integral_const_mul, ← integral_sub i5 ((hball hφ.continuous).const_mul _),
      ← integral_indicator measurableSet_ball]
    congr 1
    funext x
    by_cases h4 : x ∈ ball (0 : E) R
    · rw [indicator_of_mem h4, radialCut, ite_eq_left (mem_ball_zero_iff.1 h4).le]
      ring
    · rw [indicator_of_notMem h4, radialCut_of_ge hR (by simpa using h4), zero_mul]
  have e6 : ∫ x : E, radialCut n R ‖x‖ * (Δ φ x + k ^ 2 * φ x) =
      (∫ x : E, radialCut n R ‖x‖ * Δ φ x) + k ^ 2 * ∫ x : E, radialCut n R ‖x‖ * φ x := by
    rw [← integral_const_mul, ← integral_add i3 (i4.const_mul _)]
    congr 1
    funext x
    ring
  rw [e6, e5]
  linarith

end MetricMeasure
