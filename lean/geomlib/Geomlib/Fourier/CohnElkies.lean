/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.RadialCutLaplacian
import Geomlib.Fourier.IntegrableOfNonneg
import Mathlib.Analysis.Fourier.Convolution

/-!
# The auxiliary function of Cohn and Elkies and the radial eigenfunction of a ball

Context (true and complete): pure mathematics, Fourier analysis and sphere packings. Nothing here
concerns cryptography or security.

H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Ann. of Math. 157 (2003), use in
Proposition 6.1 the function

  `f(x) = J_{n/2}(j |x|)² / ((1 - |x|²) |x|ⁿ)`, with the first positive zero `j` of `J_{n/2}`.

Let `R = j / 2π`, and let `ψ` be the radial eigenfunction `F` of the ball `B_R` of the lowest
positive Neumann eigenvalue `(2π)²` among the radial functions, minus its boundary value `F(j)`,
and `0` outside of the ball (`ψ(x) = radialCut n R ‖x‖`). Then the Fourier transform of `f` is a
multiple of the convolution `ψ * 1_{B_R}`.

Proof: `(-Δ - k²) ψ = k² F(j) 1_{B_R}` in the sense of distributions (`k = j / R`), with plane waves
as test functions, is the equation `(4π²|ξ|² - k²) 𝓕ψ = k² F(j) 𝓕1_{B_R}`. For `k = 2π` this gives
`𝓕(ψ * 1_{B_R}) = -F(j) (𝓕1_{B_R})² / (1 - |ξ|²)`, and `𝓕1_{B_R}` is a multiple of
`|ξ|^{-n/2} J_{n/2}(2πR|ξ|)`. This Fourier transform is not positive for `|ξ| > 1`, so it is
integrable, and the theorem is the Fourier inversion.

## Main definitions

* `cohnElkies n`: the function `f`. In Lean it has the value `0` at `x = 0` and at the points with
  `|x| = 1`, and not the limit; these points are a null set.
* `cutConvolution n R`: the convolution `ψ * 1_{B_R}`.

## Main statements

* `fourier_radialCut`: the Fourier transform of `ψ`, for every radius `R`.
* `radialBessel_besselZero_neg`: `F(j) < 0`.
* `fourier_cutConvolution`: the Fourier transform of `ψ * 1_{B_R}`.
* `besselJ_eq_radialBessel`: `J_{n/2}(r) = (r/2)^{n/2} F_{n+2}(r) / Γ(n/2 + 1)`.
* `fourier_cohnElkies`: **the Fourier transform of `f` is `(-F(j) Rⁿ)⁻¹ (ψ * 1_{B_R})`**.
-/

open MeasureTheory Set Metric Filter Module
open scoped RealInnerProductSpace Topology FourierTransform Convolution ComplexOrder Gradient
  InnerProductSpace Laplacian

noncomputable section

namespace MetricMeasure

variable {n : ℕ} {R : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The plane wave `cos (s⟪x, ξ⟫)` is an eigenfunction of the Laplacian. -/
theorem laplacian_cos_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (s : ℝ) (ξ x : V) :
    Δ (fun x : V => Real.cos (s * ⟪x, ξ⟫)) x = -((s * ‖ξ‖) ^ 2 * Real.cos (s * ⟪x, ξ⟫)) := by
  have h0 (x : V) : HasFDerivAt (fun x : V => s * ⟪x, ξ⟫) (s • innerSL ℝ ξ) x := by
    have h1 : (fun x : V => s * ⟪x, ξ⟫) = fun x => (s • innerSL ℝ ξ) x := by
      funext y
      simp [real_inner_comm]
    rw [h1]
    exact (s • innerSL ℝ ξ).hasFDerivAt
  have h1 : ContDiff ℝ 2 fun x : V => Real.cos (s * ⟪x, ξ⟫) :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))
  have h2 : ∇ (fun x : V => Real.cos (s * ⟪x, ξ⟫)) =
      fun x => (-Real.sin (s * ⟪x, ξ⟫) * s) • ξ := by
    refine gradient_eq fun x => ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h0 x).cos.congr_fderiv ?_
    ext v
    simp
    ring
  have h3 : HasFDerivAt (fun x : V => -Real.sin (s * ⟪x, ξ⟫) * s)
      (s • -(Real.cos (s * ⟪x, ξ⟫) • s • innerSL ℝ ξ)) x := (h0 x).sin.neg.mul_const s
  rw [← trace_fderiv_gradient h1, h2, h3.trace_fderiv_smul_const]
  simp
  ring

/-- `ψ` is integrable. -/
theorem integrable_radialCut_norm (hR : 0 < R) :
    Integrable fun x : EuclideanSpace ℝ (Fin n) => radialCut n R ‖x‖ :=
  (continuous_radialCut_norm hR).integrable_of_hasCompactSupport
    (hasCompactSupport_radialCut_norm hR)

/-- **The Fourier transform of the radial eigenfunction, cut off at the first critical point**: with
`k = j / R` one has `(k² - 4π²|ξ|²) 𝓕ψ(ξ) = -k² F(j) 𝓕1_{B_R}(ξ)`. -/
theorem fourier_radialCut (hn : 0 < n) (hR : 0 < R) (ξ : EuclideanSpace ℝ (Fin n)) :
    (((besselZero n / R) ^ 2 - (2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) *
        𝓕 (fun x : E => (radialCut n R ‖x‖ : ℂ)) ξ =
      ((-((besselZero n / R) ^ 2 * radialBessel n (besselZero n)) : ℝ) : ℂ) *
        𝓕 ((ball (0 : E) R).indicator fun _ => (1 : ℂ)) ξ := by
  have h1 : ContDiff ℝ 2 fun x : E => Real.cos (2 * Real.pi * ⟪x, ξ⟫) :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))
  have h2 := integral_radialCut_mul_laplacian hn hR h1
  have h3 := BallBessel.integral_ball_cos ((2 * Real.pi) • ξ) hR
  simp only [real_inner_smul_right] at h3
  rw [h3] at h2
  rw [BallBessel.fourier_ofReal_of_even (integrable_radialCut_norm hR) (fun x => by rw [norm_neg]),
    BallBessel.fourier_indicator_ball hR, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [← integral_const_mul]
  simp only [laplacian_cos_inner] at h2
  rw [norm_smul, Real.norm_of_nonneg (by positivity), show R * (2 * Real.pi * ‖ξ‖) =
    2 * Real.pi * R * ‖ξ‖ by ring] at h2
  rw [← h2]
  congr 1
  funext x
  ring

/-- `J_{n/2}(r) = (r/2)^{n/2} F_{n+2}(r) / Γ(n/2 + 1)`. -/
theorem besselJ_eq_radialBessel (hn : 0 < n) {r : ℝ} (hr : 0 < r) : Complex.besselJ (n / 2) r =
    (((r / 2) ^ (n / 2 : ℝ) * radialBessel (n + 2) r / Real.Gamma (n / 2 + 1) : ℝ) : ℂ) := by
  have h1 := deriv_radialBessel hn hr
  have hn' : (0 : ℝ) < n / 2 := by positivity
  have h2 : 0 < Real.Gamma (n / 2) := Real.Gamma_pos_of_pos hn'
  have h3 : 0 < (r / 2) ^ (1 - n / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have h4 : (((Real.Gamma (n / 2) * (r / 2 : ℝ) ^ (1 - n / 2 : ℝ) : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos h2 h3).ne'
  refine mul_left_cancel₀ (neg_ne_zero.2 h4) (h1.symm.trans ?_)
  rw [deriv_radialBessel_eq hn, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
  congr 1
  have h5 : (r / 2) ^ (1 - n / 2 : ℝ) * (r / 2) ^ (n / 2 : ℝ) = r / 2 := by
    rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
  rw [Real.Gamma_add_one hn'.ne']
  have hn2 : (n : ℝ) ≠ 0 := by positivity
  generalize (r / 2) ^ (1 - n / 2 : ℝ) = p at h5 ⊢
  generalize (r / 2) ^ (n / 2 : ℝ) = q at h5 ⊢
  field_simp
  linear_combination (2 * radialBessel (n + 2) r) * h5

/-- **The function of Cohn and Elkies** `J_{n/2}(j |x|)² / ((1 - |x|²) |x|ⁿ)`, where `j` is the
first positive zero of `J_{n/2}`. The values at `x = 0` and for `|x| = 1` are `0` by the convention
of Lean for the division by zero. -/
def cohnElkies (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.besselJ (n / 2) ((besselZero n * ‖x‖ : ℝ) : ℂ) ^ 2 /
    (((1 - ‖x‖ ^ 2) * ‖x‖ ^ n : ℝ) : ℂ)

/-- The function of Cohn and Elkies in terms of `F_{n+2}`. -/
theorem cohnElkies_eq (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : cohnElkies n x =
    (((besselZero n / 2) ^ n / Real.Gamma (n / 2 + 1) ^ 2 *
      (radialBessel (n + 2) (besselZero n * ‖x‖) ^ 2 / (1 - ‖x‖ ^ 2)) : ℝ) : ℂ) := by
  have h1 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hj := besselZero_pos hn
  rw [cohnElkies, besselJ_eq_radialBessel hn (mul_pos hj h1), ← Complex.ofReal_pow,
    ← Complex.ofReal_div]
  congr 1
  have h2 : ((besselZero n * ‖x‖ / 2) ^ (n / 2 : ℝ)) ^ 2 = (besselZero n / 2) ^ n * ‖x‖ ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← mul_pow, ← Real.rpow_natCast]
    push_cast
    rw [div_mul_cancel₀ _ two_ne_zero]
    congr 1
    ring
  rw [div_pow, mul_pow, h2]
  have h3 : ‖x‖ ^ n ≠ 0 := by positivity
  rcases eq_or_ne (1 - ‖x‖ ^ 2) 0 with h4 | h4
  · simp [h4]
  · have h5 : Real.Gamma (n / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp

/-- The convolution `ψ * 1_{B_R}`. -/
def cutConvolution (n : ℕ) (R : ℝ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  (fun x => (radialCut n R ‖x‖ : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
    (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator fun _ => (1 : ℂ)

/-- The convolution as an integral: `(ψ * 1_{B_R})(x) = ∫_{B_R(x)} ψ`. -/
theorem cutConvolution_apply (x : EuclideanSpace ℝ (Fin n)) :
    cutConvolution n R x = ((∫ y in ball x R, radialCut n R ‖y‖ : ℝ) : ℂ) := by
  rw [cutConvolution, convolution_def, ← integral_indicator measurableSet_ball,
    ← integral_complex_ofReal]
  congr 1
  funext y
  have h1 : x - y ∈ ball (0 : E) R ↔ y ∈ ball x R := by
    rw [mem_ball_zero_iff, mem_ball, dist_comm, dist_eq_norm]
  by_cases h : y ∈ ball x R
  · rw [indicator_of_mem h, ContinuousLinearMap.mul_apply', indicator_of_mem (h1.2 h), mul_one]
  · rw [indicator_of_notMem h, ContinuousLinearMap.mul_apply',
      indicator_of_notMem fun h2 => h (h1.1 h2), mul_zero, Complex.ofReal_zero]

private theorem integrable_cut (hR : 0 < R) : Integrable fun x : E => (radialCut n R ‖x‖ : ℂ) :=
  (integrable_radialCut_norm hR).ofReal

private theorem integrable_ball (n : ℕ) (R : ℝ) :
    Integrable ((ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator fun _ => (1 : ℂ)) :=
  (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)

/-- **The Fourier transform of `ψ * 1_{B_R}`** for `2πR = j`. -/
theorem fourier_cutConvolution (hn : 0 < n) (hR : 2 * Real.pi * R = besselZero n)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ ≠ 1) : 𝓕 (cutConvolution n R) ξ =
      ((-radialBessel n (besselZero n) * ((omega n * R ^ n *
        radialBessel (n + 2) (besselZero n * ‖ξ‖)) ^ 2 / (1 - ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
  have hR0 : 0 < R := pos_of_mul_pos_right (hR ▸ besselZero_pos hn) (by positivity)
  have h1 := fourier_radialCut hn hR0 ξ
  rw [cutConvolution, Real.fourier_mul_convolution_eq (integrable_cut hR0) (integrable_ball n R)]
  rw [BallBessel.fourier_indicator_ball hR0, hR] at h1 ⊢
  have h2 : besselZero n / R = 2 * Real.pi := by
    rw [← hR]
    field_simp
  rw [h2] at h1
  have h3 : 1 - ‖ξ‖ ^ 2 ≠ 0 := fun h => hξ (by
    have : ‖ξ‖ ^ 2 = 1 ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 this)
  have h4 : ((2 * Real.pi) ^ 2 - (2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) ≠ 0 := by
    have : (2 * Real.pi) ^ 2 - (2 * Real.pi * ‖ξ‖) ^ 2 = (2 * Real.pi) ^ 2 * (1 - ‖ξ‖ ^ 2) := by
      ring
    rw [this]
    have := Real.pi_pos
    positivity
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h4) ?_
  rw [← mul_assoc, h1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  field_simp

/-- The constant `-F(j)` is positive. -/
theorem radialBessel_besselZero_neg (hn : 0 < n) : radialBessel n (besselZero n) < 0 := by
  have h1 := integral_radialCut_mul_laplacian (φ := fun _ => 1) hn one_pos contDiff_const
  have h2 (x : E) : Δ (fun _ : E => (1 : ℝ)) x = 0 := by
    rw [← trace_fderiv_gradient contDiff_const, show ∇ (fun _ : E => (1 : ℝ)) = fun _ => 0 from
      gradient_fun_const' 1]
    simp
  simp only [h2, zero_add, mul_one, div_one] at h1
  rw [integral_mul_const, integral_const, smul_eq_mul, mul_one] at h1
  have h3 : 0 < ∫ x : E, radialCut n 1 ‖x‖ := by
    refine (continuous_radialCut_norm one_pos).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hasCompactSupport_radialCut_norm one_pos)
      (fun x => radialCut_nonneg hn one_pos (norm_nonneg x)) (x := 0) ?_
    rw [norm_zero]
    exact (radialCut_pos hn ⟨le_rfl, one_pos⟩).ne'
  have h4 : 0 ≤ (volume.restrict (ball (0 : E) 1)).real univ := measureReal_nonneg
  have h5 : 0 < besselZero n ^ 2 := pow_pos (besselZero_pos hn) 2
  by_contra h6
  nlinarith [mul_pos h3 h5, mul_nonneg (mul_nonneg h5.le (not_lt.1 h6)) h4]

/-- `ψ * 1_{B_R}` is continuous. -/
theorem continuous_cutConvolution (hR : 0 < R) : Continuous (cutConvolution n R) := by
  refine HasCompactSupport.continuous_convolution_left _ ?_ ?_
    (integrable_ball n R).locallyIntegrable
  · exact (hasCompactSupport_radialCut_norm hR).comp_left Complex.ofReal_zero
  · exact Complex.continuous_ofReal.comp (continuous_radialCut_norm hR)

/-- `ψ * 1_{B_R}` is integrable. -/
theorem integrable_cutConvolution (hR : 0 < R) : Integrable (cutConvolution n R) :=
  (integrable_cut hR).integrable_convolution _ (integrable_ball n R)

/-- The Fourier transform of `ψ * 1_{B_R}` is integrable for `2πR = j`, because it is not positive
outside of the unit ball. -/
theorem integrable_fourier_cutConvolution (hn : 0 < n) (hR : 2 * Real.pi * R = besselZero n) :
    Integrable (𝓕 (cutConvolution n R)) := by
  have hR0 : 0 < R := pos_of_mul_pos_right (hR ▸ besselZero_pos hn) (by positivity)
  have h1 (ξ : E) : 𝓕 (-cutConvolution n R) ξ = -𝓕 (cutConvolution n R) ξ := by
    simp only [Real.fourier_eq, Pi.neg_apply, smul_neg, integral_neg]
  have h2 : Integrable (𝓕 (-cutConvolution n R)) := by
    refine (integrable_cutConvolution hR0).neg.integrable_fourier_of_nonneg
      (continuous_cutConvolution hR0).neg.continuousAt (r := 1) fun ξ hξ => ?_
    rw [h1, fourier_cutConvolution hn hR hξ.ne', ← Complex.ofReal_neg, Complex.zero_le_real]
    have h3 := radialBessel_besselZero_neg hn
    have h4 : 1 - ‖ξ‖ ^ 2 ≤ 0 := by nlinarith
    rw [neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h4)
  refine h2.neg.congr (.of_forall fun ξ => ?_)
  rw [Pi.neg_apply, h1, neg_neg]

/-- The function of Cohn and Elkies is a multiple of the Fourier transform of `ψ * 1_{B_R}`, for
`|x| ≠ 1` and `x ≠ 0`. -/
theorem cohnElkies_eq_fourier (hn : 0 < n) (hR : 2 * Real.pi * R = besselZero n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hx' : ‖x‖ ≠ 1) : cohnElkies n x =
      (((-radialBessel n (besselZero n) * R ^ n)⁻¹ : ℝ) : ℂ) * 𝓕 (cutConvolution n R) x := by
  have hR0 : 0 < R := pos_of_mul_pos_right (hR ▸ besselZero_pos hn) (by positivity)
  rw [cohnElkies_eq hn hx, fourier_cutConvolution hn hR hx', ← Complex.ofReal_mul]
  congr 1
  have h1 := (radialBessel_besselZero_neg hn).ne
  have h2 : Real.Gamma (n / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h3 : (besselZero n / 2) ^ n = Real.pi ^ n * R ^ n := by
    rw [← hR, ← mul_pow]
    congr 1
    ring
  have h4 : omega n ^ 2 * Real.Gamma (n / 2 + 1) ^ 2 = Real.pi ^ n := by
    rw [omega_eq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h2), ← Real.rpow_natCast,
      ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h5 : 1 - ‖x‖ ^ 2 ≠ 0 := fun h => hx' (by
    have : ‖x‖ ^ 2 = 1 ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 this)
  rw [h3, ← h4]
  field_simp

private theorem cohnElkies_ae_eq (hn : 0 < n) (hR : 2 * Real.pi * R = besselZero n) :
    cohnElkies n =ᵐ[volume] fun x => (((-radialBessel n (besselZero n) * R ^ n)⁻¹ : ℝ) : ℂ) •
      𝓕 (cutConvolution n R) x := by
  have : Nontrivial E := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  have h1 : ∀ᵐ x : E, x ∉ sphere (0 : E) 1 :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere_of_ne_zero _ _ one_ne_zero)
  have h2 : ∀ᵐ x : E, x ∉ ({0} : Set E) := measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
  filter_upwards [h1, h2] with x h3 h4
  exact cohnElkies_eq_fourier hn hR h4 fun h => h3 (mem_sphere_zero_iff_norm.2 h)

/-- The function of Cohn and Elkies is integrable. -/
theorem integrable_cohnElkies (hn : 0 < n) : Integrable (cohnElkies n) := by
  have hR : 2 * Real.pi * (besselZero n / (2 * Real.pi)) = besselZero n := by field_simp
  have h1 := cohnElkies_ae_eq hn hR
  have h2 := integrable_fourier_cutConvolution hn hR
  generalize (((-radialBessel n (besselZero n) * (besselZero n / (2 * Real.pi)) ^ n)⁻¹ : ℝ) : ℂ) = c
    at h1
  generalize 𝓕 (cutConvolution n (besselZero n / (2 * Real.pi))) = g at h1 h2
  exact (h2.smul c).congr h1.symm

/-- **The Fourier transform of the function of Cohn and Elkies is a multiple of `ψ * 1_{B_R}`**,
with `2πR = j`: the factor is `(-F(j) Rⁿ)⁻¹`, and it is positive (`radialBessel_besselZero_neg`). -/
theorem fourier_cohnElkies (hn : 0 < n) (hR : 2 * Real.pi * R = besselZero n) :
    𝓕 (cohnElkies n) = fun x =>
      (((-radialBessel n (besselZero n) * R ^ n)⁻¹ : ℝ) : ℂ) * cutConvolution n R x := by
  have hR0 : 0 < R := pos_of_mul_pos_right (hR ▸ besselZero_pos hn) (by positivity)
  have h1 : 𝓕 (cohnElkies n) = 𝓕⁻ (cohnElkies n) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    have h2 : (fun x => cohnElkies n (-x)) = cohnElkies n := by
      funext x
      simp only [cohnElkies, norm_neg]
    rw [h2]
  have h2 := (continuous_cutConvolution hR0).fourierInv_fourier_eq
    (integrable_cutConvolution hR0) (integrable_fourier_cutConvolution hn hR)
  have h3 := cohnElkies_ae_eq hn hR
  rw [h1]
  generalize (((-radialBessel n (besselZero n) * R ^ n)⁻¹ : ℝ) : ℂ) = c at h3 ⊢
  generalize 𝓕 (cutConvolution n R) = g at h2 h3
  funext x
  rw [← h2, Real.fourierInv_eq, Real.fourierInv_eq, ← smul_eq_mul, ← integral_smul]
  refine integral_congr_ae (h3.mono fun v hv => ?_)
  simp only [hv]
  rw [smul_comm]

end MetricMeasure
