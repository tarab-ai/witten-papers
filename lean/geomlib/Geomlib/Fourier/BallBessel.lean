/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.DivergenceLipschitz
import Geomlib.Analysis.SpecialFunctions.RadialBessel
import Geomlib.Spectral.FirstEigenvalue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransform

/-!
# The Fourier transform of a ball in every dimension

Context (true and complete): pure mathematics, Fourier analysis. Nothing here concerns cryptography
or security.

Let `B_R` be the ball of radius `R` in `ℝⁿ`, `n ≥ 1`. Its Fourier transform is
`ω Rⁿ F_{n+2}(2πR|ξ|) = (R/|ξ|)^{n/2} J_{n/2}(2πR|ξ|)`, with the radial function
`F_{n+2} = radialBessel (n + 2)`. (For an odd dimension, `Geomlib.Fourier.BallTransform` has the
integral over the slices.)

The proof uses no integral over a sphere. Let `|η| = k` and
`H₀(s) = ∫_{B₁} cos (s⟪x, η⟫)`, `H₁(s) = ∫_{B₁} (1 - |x|²) cos (s⟪x, η⟫)`. Partial integration with
the Lipschitz function `(1 - |x|²)₊` gives `2 H₀' = -s k² H₁` and `s H₁' + (n + 2) H₁ = 2 H₀`. The
functions `ω F_{n+2}(ks)` and `2ω/(n+2) F_{n+4}(ks)` satisfy the same equations. For the differences
`D₀`, `D₁` of the two pairs, `D₀² + (k²/4) s² D₁²` has the derivative `-(k²/2)(n+1) s D₁² ≤ 0` and
the value `0` at `s = 0`, so it is `0` for `s ≥ 0`.

## Main statements

* `BallBessel.integral_ball_cos`: `∫_{B_R} cos ⟪x, η⟫ dx = ω Rⁿ F_{n+2}(R|η|)`.
* `BallBessel.fourier_ofReal_of_even`: the Fourier transform of an even function.
* `BallBessel.fourier_indicator_ball`: the Fourier transform of the ball.
-/

open MeasureTheory Set Metric Filter Module MetricMeasure
open scoped RealInnerProductSpace FourierTransform Topology NNReal

noncomputable section

/-! ### The divergence of two fields -/

section divergence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : V → ℝ}
  {L : V →L[ℝ] ℝ} {x : V}

/-- The divergence of the field `f w` with a constant vector `w` is `df(w)`. -/
theorem HasFDerivAt.trace_fderiv_smul_const (h : HasFDerivAt f L x) (w : V) :
    LinearMap.trace ℝ V (fderiv ℝ (fun x => f x • w) x) = L w := by
  rw [(h.smul_const w).fderiv]
  exact LinearMap.trace_smulRight _ _

/-- The divergence of the field `f(x) x` is `n f(x) + df(x)`. -/
theorem HasFDerivAt.trace_fderiv_smul_self (h : HasFDerivAt f L x) :
    LinearMap.trace ℝ V (fderiv ℝ (fun x => f x • x) x) = finrank ℝ V * f x + L x := by
  have h1 : HasFDerivAt (fun x => f x • x) (f x • ContinuousLinearMap.id ℝ V + L.smulRight x) x :=
    h.smul (hasFDerivAt_id x)
  rw [h1.fderiv]
  have h2 : ((f x • ContinuousLinearMap.id ℝ V + L.smulRight x : V →L[ℝ] V) : V →ₗ[ℝ] V) =
      f x • LinearMap.id + (L : V →ₗ[ℝ] ℝ).smulRight x := rfl
  rw [h2, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight, smul_eq_mul, mul_comm]
  rfl

end divergence

namespace BallBessel

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### The function `(1 - |x|²)₊` -/

/-- The function `(1 - |x|²)₊`. -/
private def bump (x : E) : ℝ := max (1 - ‖x‖ ^ 2) 0

private theorem bump_of_lt {x : E} (hx : ‖x‖ < 1) : bump x = 1 - ‖x‖ ^ 2 :=
  max_eq_left (by nlinarith [norm_nonneg x])

private theorem bump_of_ge {x : E} (hx : 1 ≤ ‖x‖) : bump x = 0 :=
  max_eq_right (by nlinarith [norm_nonneg x])

private theorem hasCompactSupport_bump : HasCompactSupport (bump (n := n)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun x hx => ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  exact bump_of_ge hx.le

private theorem exists_lipschitzWith_bump : ∃ C, LipschitzWith C (bump (n := n)) := by
  have h1 : LocallyLipschitz fun x : E => 1 - ‖x‖ ^ 2 :=
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).of_le le_top : ContDiff ℝ 1 _).locallyLipschitz
  have h2 : LocallyLipschitz (bump (n := n)) := h1.max (LocallyLipschitz.const 0)
  exact exists_lipschitzWith_of_tsupport_subset isOpen_univ h2.locallyLipschitzOn
    hasCompactSupport_bump (subset_univ _)

/-- The derivative of `(1 - |x|²)₊`, in the ball and outside. -/
private theorem fderiv_bump (v : E → E) : (fun x => fderiv ℝ bump x (v x)) =ᵐ[volume]
    (ball (0 : E) 1).indicator fun x => -2 * ⟪x, v x⟫ := by
  have h0 : ∀ᵐ x : E, x ∉ sphere (0 : E) 1 :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere_of_ne_zero _ _ one_ne_zero)
  filter_upwards [h0] with x hx
  rw [mem_sphere_zero_iff_norm] at hx
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : bump =ᶠ[𝓝 x] fun x : E => 1 - ‖x‖ ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h)] with y hy
      exact bump_of_lt (mem_ball_zero_iff.1 hy)
    rw [h1.fderiv_eq, indicator_of_mem (mem_ball_zero_iff.2 h),
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1).fderiv]
    simp
  · have h1 : bump =ᶠ[𝓝 x] fun _ : E => 0 := by
      filter_upwards [(isClosed_closedBall (x := (0 : E)) (ε := 1)).isOpen_compl.mem_nhds
        (by simpa using h)] with y hy
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
      exact bump_of_ge hy.le
    rw [h1.fderiv_eq, indicator_of_notMem (by simpa using h.le)]
    simp

/-- Partial integration with `(1 - |x|²)₊`. -/
private theorem integral_ball_inner {v : E → E} (hv : ContDiff ℝ 1 v) :
    ∫ x in ball (0 : E) 1, -2 * ⟪x, v x⟫ =
      -∫ x in ball (0 : E) 1, (1 - ‖x‖ ^ 2) * LinearMap.trace ℝ E (fderiv ℝ v x) := by
  obtain ⟨C, hC⟩ := exists_lipschitzWith_bump (n := n)
  have h1 := hC.integral_fderiv_apply_eq volume hasCompactSupport_bump isOpen_univ
    (subset_univ _) hv.contDiffOn
  rw [setIntegral_univ, setIntegral_univ, integral_congr_ae (fderiv_bump v),
    integral_indicator measurableSet_ball] at h1
  rw [h1, ← integral_indicator measurableSet_ball]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : ‖x‖ < 1
  · simp only
    rw [indicator_of_mem (mem_ball_zero_iff.2 hx), bump_of_lt hx]
  · simp only
    rw [indicator_of_notMem (by simpa using hx), bump_of_ge (not_lt.1 hx), zero_mul]

/-! ### The two integrals -/

section integrals

variable (η : EuclideanSpace ℝ (Fin n))

private def H₀ (s : ℝ) : ℝ := ∫ x in ball (0 : E) 1, Real.cos (s * ⟪x, η⟫)

private def H₁ (s : ℝ) : ℝ := ∫ x in ball (0 : E) 1, (1 - ‖x‖ ^ 2) * Real.cos (s * ⟪x, η⟫)

private theorem integrableOn_ball {f : E → ℝ} (hf : Continuous f) : IntegrableOn f (ball 0 1) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1)).mono_set
    ball_subset_closedBall

/-- The derivative under the integral. -/
private theorem hasDerivAt_integral_cos {w : E → ℝ} (hw : Continuous w) (s : ℝ) :
    HasDerivAt (fun s => ∫ x in ball (0 : E) 1, w x * Real.cos (s * ⟪x, η⟫))
      (∫ x in ball (0 : E) 1, w x * (-Real.sin (s * ⟪x, η⟫) * ⟪x, η⟫)) s := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (bound := fun x => |w x| * |⟪x, η⟫|)
    (F' := fun s x => w x * (-Real.sin (s * ⟪x, η⟫) * ⟪x, η⟫)) univ_mem
    (.of_forall fun s => Continuous.aestronglyMeasurable (by fun_prop))
    (integrableOn_ball (by fun_prop)) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun x s _ => ?_) (integrableOn_ball (by fun_prop))
    (.of_forall fun x s _ => ?_)).2
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  · have h1 : HasDerivAt (fun s : ℝ => s * ⟪x, η⟫) ⟪x, η⟫ s := by
      simpa using (hasDerivAt_id s).mul_const ⟪x, η⟫
    exact (h1.cos).const_mul (w x)

private theorem contDiff_phase (s : ℝ) : ContDiff ℝ 1 fun x : E => s * ⟪x, η⟫ :=
  contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)

private theorem hasFDerivAt_phase (s : ℝ) (x : E) :
    HasFDerivAt (fun x : E => s * ⟪x, η⟫) (s • innerSL ℝ η) x := by
  have h1 : (fun x : E => s * ⟪x, η⟫) = fun x => (s • innerSL ℝ η) x := by
    funext y
    simp [real_inner_comm]
  rw [h1]
  exact (s • innerSL ℝ η).hasFDerivAt

/-- `2 H₀' = -s |η|² H₁`. -/
private theorem two_mul_deriv (s : ℝ) :
    2 * ∫ x in ball (0 : E) 1, 1 * (-Real.sin (s * ⟪x, η⟫) * ⟪x, η⟫) = -(s * ‖η‖ ^ 2 * H₁ η s) := by
  have hv : ContDiff ℝ 1 fun x : E => Real.sin (s * ⟪x, η⟫) • η :=
    (Real.contDiff_sin.comp (contDiff_phase η s)).smul contDiff_const
  have h1 := integral_ball_inner hv
  have h2 (x : E) : LinearMap.trace ℝ E (fderiv ℝ (fun x : E => Real.sin (s * ⟪x, η⟫) • η) x) =
      s * ‖η‖ ^ 2 * Real.cos (s * ⟪x, η⟫) := by
    rw [(hasFDerivAt_phase η s x).sin.trace_fderiv_smul_const]
    simp
    ring
  simp only [h2, real_inner_smul_right] at h1
  rw [H₁, ← integral_const_mul, ← integral_const_mul, ← integral_neg]
  rw [← integral_neg] at h1
  calc _ = ∫ x in ball (0 : E) 1, -2 * (Real.sin (s * ⟪x, η⟫) * ⟪x, η⟫) := by
        congr 1
        funext x
        ring
    _ = _ := by
        rw [h1]
        congr 1
        funext x
        ring

/-- `s H₁' + (n + 2) H₁ = 2 H₀`. -/
private theorem mul_deriv (s : ℝ) :
    s * ∫ x in ball (0 : E) 1, (1 - ‖x‖ ^ 2) * (-Real.sin (s * ⟪x, η⟫) * ⟪x, η⟫) =
      2 * H₀ η s - (n + 2) * H₁ η s := by
  have hv : ContDiff ℝ 1 fun x : E => Real.cos (s * ⟪x, η⟫) • x :=
    (Real.contDiff_cos.comp (contDiff_phase η s)).smul contDiff_id
  have h1 := integral_ball_inner hv
  have h2 (x : E) : LinearMap.trace ℝ E (fderiv ℝ (fun x : E => Real.cos (s * ⟪x, η⟫) • x) x) =
      n * Real.cos (s * ⟪x, η⟫) + s * (-Real.sin (s * ⟪x, η⟫) * ⟪x, η⟫) := by
    rw [(hasFDerivAt_phase η s x).cos.trace_fderiv_smul_self, finrank_euclideanSpace_fin]
    simp [real_inner_comm]
    ring
  simp only [h2, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have i0 : IntegrableOn (fun x : E => Real.cos (s * ⟪x, η⟫)) (ball 0 1) :=
    integrableOn_ball (by fun_prop)
  have i1 : IntegrableOn (fun x : E => (1 - ‖x‖ ^ 2) * Real.cos (s * ⟪x, η⟫)) (ball 0 1) :=
    integrableOn_ball (by fun_prop)
  have i2 : IntegrableOn (fun x : E => (1 - ‖x‖ ^ 2) * (-Real.sin (s * ⟪x, η⟫) * ⟪x, η⟫))
      (ball 0 1) := integrableOn_ball (by fun_prop)
  have h3 : ∫ x in ball (0 : E) 1, -2 * (Real.cos (s * ⟪x, η⟫) * ‖x‖ ^ 2) =
      -2 * H₀ η s + 2 * H₁ η s := by
    rw [H₀, H₁, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i0.const_mul _) (i1.const_mul _)]
    congr 1
    funext x
    ring
  have h4 : ∫ x in ball (0 : E) 1, (1 - ‖x‖ ^ 2) * (n * Real.cos (s * ⟪x, η⟫) +
      s * (-Real.sin (s * ⟪x, η⟫) * ⟪x, η⟫)) = n * H₁ η s +
        s * ∫ x in ball (0 : E) 1, (1 - ‖x‖ ^ 2) * (-Real.sin (s * ⟪x, η⟫) * ⟪x, η⟫) := by
    rw [H₁, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _)]
    congr 1
    funext x
    ring
  rw [h3, h4] at h1
  linarith

/-- The derivative of `F_{m}(k s)`. -/
private theorem hasDerivAt_radialBessel_mul {m : ℕ} (hm : 0 < m) (k s : ℝ) :
    HasDerivAt (fun s => radialBessel m (k * s))
      (-(k * s / m) * radialBessel (m + 2) (k * s) * k) s :=
  (hasDerivAt_radialBessel hm (k * s)).comp s (by simpa using (hasDerivAt_id s).const_mul k)

/-- **The integral of a plane wave over the unit ball.** -/
private theorem H₀_eq {s : ℝ} (hs : 0 ≤ s) : H₀ η s = omega n * radialBessel (n + 2) (‖η‖ * s) := by
  set k := ‖η‖
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  set D₀ : ℝ → ℝ := fun s => H₀ η s - omega n * radialBessel (n + 2) (k * s) with hD₀
  set D₁ : ℝ → ℝ := fun s =>
    H₁ η s - 2 * omega n / (n + 2) * radialBessel (n + 4) (k * s) with hD₁
  have d0 (s : ℝ) : HasDerivAt D₀ (-(s * k ^ 2 / 2 * D₁ s)) s := by
    have h1 := hasDerivAt_integral_cos η (w := fun _ => 1) continuous_const s
    simp only [one_mul] at h1
    have h2 := two_mul_deriv η s
    simp only [one_mul] at h2
    refine (h1.sub ((hasDerivAt_radialBessel_mul (m := n + 2) (by lia) k s).const_mul
      (omega n))).congr_deriv ?_
    have h3 : ∫ x in ball (0 : E) 1, -Real.sin (s * ⟪x, η⟫) * ⟪x, η⟫ =
        -(s * k ^ 2 * H₁ η s) / 2 := by linarith
    rw [h3, hD₁]
    push_cast
    field_simp
    ring
  have d1 (s : ℝ) : ∃ d, HasDerivAt D₁ d s ∧ s * d = 2 * D₀ s - (n + 2) * D₁ s := by
    have h1 := hasDerivAt_integral_cos η (w := fun x => 1 - ‖x‖ ^ 2) (by fun_prop) s
    have h2 := mul_deriv η s
    have h3 := radialBessel_eq_sub (n := n + 2) (by lia) (k * s)
    refine ⟨_, h1.sub ((hasDerivAt_radialBessel_mul (m := n + 4) (by lia) k s).const_mul
      (2 * omega n / (n + 2))), ?_⟩
    rw [mul_sub, h2, hD₀, hD₁]
    simp only
    rw [h3]
    push_cast
    field_simp
    ring
  -- the energy
  set e : ℝ → ℝ := fun s => D₀ s ^ 2 + k ^ 2 / 4 * (s ^ 2 * D₁ s ^ 2) with he
  have de (s : ℝ) : HasDerivAt e (-(k ^ 2 / 2 * (n + 1) * s * D₁ s ^ 2)) s := by
    obtain ⟨d, h1, h2⟩ := d1 s
    refine (((d0 s).pow 2).add ((((hasDerivAt_pow 2 s).mul (h1.pow 2))).const_mul
      (k ^ 2 / 4))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    linear_combination (k ^ 2 / 2 * s * D₁ s) * h2
  have h1 : AntitoneOn e (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (de s).continuousAt.continuousWithinAt)
      (fun s _ => (de s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(de s).deriv, neg_nonpos]
    have := mem_Ioi.1 hs
    positivity
  have h0 : D₀ 0 = 0 := by
    simp [hD₀, H₀, omega, radialBessel_zero, measureReal_def]
  have h2 := h1 self_mem_Ici hs hs
  have h3 : D₀ s ^ 2 ≤ 0 := by
    have : e 0 = 0 := by simp [he, h0]
    rw [this] at h2
    have : 0 ≤ k ^ 2 / 4 * (s ^ 2 * D₁ s ^ 2) := by positivity
    simp only [he] at h2
    linarith
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))

end integrals

/-! ### The Fourier transform -/

/-- **The integral of a plane wave over a ball** of radius `R` in `ℝⁿ`. -/
theorem integral_ball_cos (η : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ∫ x in ball (0 : E) R, Real.cos ⟪x, η⟫ =
      omega n * R ^ n * radialBessel (n + 2) (R * ‖η‖) := by
  have h1 : ball (0 : E) 1 = (fun x => R • x) ⁻¹' ball 0 R := by
    ext x
    simp [norm_smul, abs_of_pos hR, mul_lt_iff_lt_one_right hR]
  have h2 := Measure.setIntegral_comp_smul_of_pos volume (fun x : E => Real.cos ⟪x, η⟫)
    (ball (0 : E) 1) hR
  have h3 := H₀_eq η hR.le
  rw [H₀] at h3
  simp only [real_inner_smul_left] at h2
  rw [h3, smul_unitBall hR.ne', finrank_euclideanSpace_fin, Real.norm_of_nonneg hR.le,
    smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (by positivity)] at h2
  rw [← h2, mul_comm ‖η‖ R]
  ring

/-- The Fourier transform of a real even function is an integral with the cosine. -/
theorem fourier_ofReal_of_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f : V → ℝ} (hf : Integrable f)
    (he : ∀ x, f (-x) = f x) (ξ : V) :
    𝓕 (fun x => (f x : ℂ)) ξ = ((∫ x, f x * Real.cos (2 * Real.pi * ⟪x, ξ⟫) : ℝ) : ℂ) := by
  have h1 : Integrable fun x => f x * Real.cos (2 * Real.pi * ⟪x, ξ⟫) :=
    hf.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun x => Real.abs_cos_le_one _)
  have h2 : Integrable fun x => f x * Real.sin (2 * Real.pi * ⟪x, ξ⟫) :=
    hf.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun x => Real.abs_sin_le_one _)
  have h3 : ∫ x, f x * Real.sin (2 * Real.pi * ⟪x, ξ⟫) = 0 := by
    have h4 := integral_neg_eq_self (fun x => f x * Real.sin (2 * Real.pi * ⟪x, ξ⟫)) volume
    simp only [he, inner_neg_left, mul_neg, Real.sin_neg, integral_neg] at h4
    linarith
  have h4 (x : V) : (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * (f x : ℂ) =
      ((f x * Real.cos (2 * Real.pi * ⟪x, ξ⟫) : ℝ) : ℂ) -
        ((f x * Real.sin (2 * Real.pi * ⟪x, ξ⟫) : ℝ) : ℂ) * Complex.I := by
    rw [Real.fourierChar_apply, mul_neg, Complex.ofReal_neg, ← Complex.cos_sub_sin_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have h5 : Integrable fun x => ((f x * Real.cos (2 * Real.pi * ⟪x, ξ⟫) : ℝ) : ℂ) := h1.ofReal
  have h6 : Integrable fun x => ((f x * Real.sin (2 * Real.pi * ⟪x, ξ⟫) : ℝ) : ℂ) * Complex.I :=
    Integrable.mul_const (f := fun x => ((f x * Real.sin (2 * Real.pi * ⟪x, ξ⟫) : ℝ) : ℂ))
      h2.ofReal _
  calc 𝓕 (fun x => (f x : ℂ)) ξ = ∫ x, (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * (f x : ℂ) :=
        Real.fourier_eq _ _
    _ = ∫ x, (((f x * Real.cos (2 * Real.pi * ⟪x, ξ⟫) : ℝ) : ℂ) -
        ((f x * Real.sin (2 * Real.pi * ⟪x, ξ⟫) : ℝ) : ℂ) * Complex.I) :=
        integral_congr_ae (.of_forall h4)
    _ = _ := by
        rw [integral_sub h5 h6, integral_mul_const, integral_complex_ofReal,
          integral_complex_ofReal, h3, Complex.ofReal_zero, zero_mul, sub_zero]

/-- **The Fourier transform of the ball** of radius `R` in `ℝⁿ`: it is
`ω Rⁿ F_{n+2}(2πR|ξ|)`. -/
theorem fourier_indicator_ball {R : ℝ} (hR : 0 < R) (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 ((ball (0 : E) R).indicator fun _ => (1 : ℂ)) ξ =
      ((omega n * R ^ n * radialBessel (n + 2) (2 * Real.pi * R * ‖ξ‖) : ℝ) : ℂ) := by
  have h1 : (ball (0 : E) R).indicator (fun _ => (1 : ℂ)) =
      fun x => (((ball (0 : E) R).indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) := by
    funext x
    by_cases h : x ∈ ball (0 : E) R <;> simp [h]
  have h2 : Integrable ((ball (0 : E) R).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  rw [h1, fourier_ofReal_of_even h2 fun x => by simp [indicator]]
  have h3 : (fun x : E => (ball (0 : E) R).indicator (fun _ => (1 : ℝ)) x *
      Real.cos (2 * Real.pi * ⟪x, ξ⟫)) =
        (ball (0 : E) R).indicator fun x => Real.cos ⟪x, (2 * Real.pi) • ξ⟫ := by
    funext x
    by_cases h : x ∈ ball (0 : E) R <;> simp [h, real_inner_smul_right]
  rw [h3, integral_indicator measurableSet_ball, integral_ball_cos _ hR, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  congr 3
  ring

end BallBessel
