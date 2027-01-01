/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The heat kernel of a Euclidean space

The heat kernel of `ℝⁿ` is `E_s(r) = (4πs)^{-n/2} exp (-r² / 4s)`, as a function of the time `s` and
of the distance `r` of the two points.

## Main definitions

* `euclideanHeatKernel n s r`: the function `E_s(r)`.
* `euclideanHeatKernelDeriv n s r`: its derivative in the time `s`.

## Main statements

* `euclideanHeatKernel_one_eq_gaussianPDFReal`: for `n = 1` it is the density of the normal
  distribution with the variance `2s`.
* `hasDerivAt_euclideanHeatKernel`, `hasDerivAt_euclideanHeatKernel_radius`: the derivatives.
* `hasDerivAt_euclideanHeatKernel_radius_radius`: the heat equation
  `∂ₛ E = ∂ᵣ² E + (n - 1) / r ∂ᵣ E` for functions of the distance.
* `integral_euclideanHeatKernel_norm`: the integral over the space is `1`.
* `exists_lipschitzWith_euclideanHeatKernel`: it is a Lipschitz function of the distance.
* `exists_euclideanHeatKernel_taylor`: the Taylor formula in the time, uniform for bounded
  distances.
* `tendsto_euclideanHeatKernel_nhdsGT_zero`: away from `r = 0` it tends to `0` for `s → 0`.
-/

open MeasureTheory Set Filter Real
open scoped Topology NNReal

noncomputable section

/-- **The heat kernel of `ℝⁿ`** as a function of the time `s` and of the distance `r`:
`E_s(r) = (4πs)^{-n/2} exp (-r² / 4s)`. -/
def euclideanHeatKernel (n : ℕ) (s r : ℝ) : ℝ :=
  (4 * π * s) ^ (-(n / 2 : ℝ)) * exp (-(r ^ 2 / (4 * s)))

/-! ### Size, continuity, monotonicity -/

/-- The heat kernel is positive. -/
theorem euclideanHeatKernel_pos (n : ℕ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    0 < euclideanHeatKernel n s r := by
  unfold euclideanHeatKernel
  positivity

/-- The heat kernel is not negative. -/
theorem euclideanHeatKernel_nonneg (n : ℕ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    0 ≤ euclideanHeatKernel n s r := (euclideanHeatKernel_pos n hs r).le

/-- The value at `r = 0`. -/
theorem euclideanHeatKernel_zero_right (n : ℕ) (s : ℝ) :
    euclideanHeatKernel n s 0 = (4 * π * s) ^ (-(n / 2 : ℝ)) := by
  simp [euclideanHeatKernel]

/-- The largest value is that at `r = 0`. -/
theorem euclideanHeatKernel_le (n : ℕ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    euclideanHeatKernel n s r ≤ (4 * π * s) ^ (-(n / 2 : ℝ)) := by
  refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 ?_)
  have : 0 ≤ r ^ 2 / (4 * s) := by positivity
  linarith

/-- The heat kernel does not increase with the distance. -/
theorem euclideanHeatKernel_le_of_le (n : ℕ) {s : ℝ} (hs : 0 < s) {r t : ℝ} (hr : 0 ≤ r)
    (h : r ≤ t) : euclideanHeatKernel n s t ≤ euclideanHeatKernel n s r := by
  unfold euclideanHeatKernel
  gcongr

/-- The heat kernel is a continuous function of the distance. -/
theorem continuous_euclideanHeatKernel (n : ℕ) (s : ℝ) : Continuous (euclideanHeatKernel n s) := by
  unfold euclideanHeatKernel
  fun_prop

/-- The heat kernel is a measurable function of the distance. -/
theorem measurable_euclideanHeatKernel (n : ℕ) (s : ℝ) : Measurable (euclideanHeatKernel n s) :=
  (continuous_euclideanHeatKernel n s).measurable

/-- **On the line** the heat kernel is the density of the normal distribution with the variance
`2s`. -/
theorem euclideanHeatKernel_one_eq_gaussianPDFReal (s : ℝ≥0) (x y : ℝ) :
    euclideanHeatKernel 1 s (y - x) = ProbabilityTheory.gaussianPDFReal x (2 * s) y := by
  rw [euclideanHeatKernel, ProbabilityTheory.gaussianPDFReal, NNReal.coe_mul, NNReal.coe_ofNat,
    rpow_neg (by positivity), Nat.cast_one, ← sqrt_eq_rpow]
  congr 2
  · congr 1
    ring
  · ring_nf

/-! ### The derivatives -/

/-- The derivative of `euclideanHeatKernel n s r` in the time `s`. -/
def euclideanHeatKernelDeriv (n : ℕ) (s r : ℝ) : ℝ :=
  (r ^ 2 / (4 * s ^ 2) - n / (2 * s)) * euclideanHeatKernel n s r

/-- The derivative in the time is a continuous function of the distance. -/
theorem continuous_euclideanHeatKernelDeriv (n : ℕ) (s : ℝ) :
    Continuous (euclideanHeatKernelDeriv n s) := by
  have := continuous_euclideanHeatKernel n s
  unfold euclideanHeatKernelDeriv
  fun_prop

/-- **The derivative in the time.** -/
theorem hasDerivAt_euclideanHeatKernel (n : ℕ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    HasDerivAt (fun s => euclideanHeatKernel n s r) (euclideanHeatKernelDeriv n s r) s := by
  have h1 : HasDerivAt (fun s : ℝ => 4 * π * s) (4 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (4 * π)
  have h2 := h1.rpow_const (p := -(n / 2 : ℝ)) (.inl (by positivity))
  have h3 : HasDerivAt (fun s : ℝ => exp (-(r ^ 2 / (4 * s))))
      (exp (-(r ^ 2 / (4 * s))) * (r ^ 2 / (4 * s ^ 2))) s := by
    refine HasDerivAt.exp ?_
    have h4 := ((hasDerivAt_inv hs.ne').const_mul (r ^ 2 / 4)).neg
    refine (h4.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
    · field_simp
    · simp only [Pi.neg_apply]
      field_simp
  refine (h2.mul h3).congr_deriv ?_
  rw [euclideanHeatKernelDeriv, euclideanHeatKernel, rpow_sub_one (by positivity)]
  field_simp
  ring

/-- **The derivative in the distance.** -/
theorem hasDerivAt_euclideanHeatKernel_radius (n : ℕ) (s r : ℝ) :
    HasDerivAt (euclideanHeatKernel n s) (-(r / (2 * s)) * euclideanHeatKernel n s r) r := by
  have h1 : HasDerivAt (fun r : ℝ => -(r ^ 2 / (4 * s))) (-(2 * r / (4 * s))) r := by
    simpa using ((hasDerivAt_pow 2 r).div_const (4 * s)).fun_neg
  refine (h1.exp.const_mul ((4 * π * s) ^ (-(n / 2 : ℝ)))).congr_deriv ?_
  rw [euclideanHeatKernel, show 2 * r / (4 * s) = r / (2 * s) by
    rw [show 4 * s = 2 * (2 * s) by ring, mul_div_mul_left _ _ two_ne_zero]]
  ring

/-- **The heat equation** `∂ₛ E = ∂ᵣ² E + (n - 1) / r ∂ᵣ E`, as a formula for the second derivative
in the distance. -/
theorem hasDerivAt_euclideanHeatKernel_radius_radius (n : ℕ) {s : ℝ} (hs : 0 < s) {r : ℝ}
    (hr : r ≠ 0) :
    HasDerivAt (fun r => -(r / (2 * s)) * euclideanHeatKernel n s r)
      (euclideanHeatKernelDeriv n s r -
        (n - 1) / r * (-(r / (2 * s)) * euclideanHeatKernel n s r)) r := by
  have h1 : HasDerivAt (fun r : ℝ => -(r / (2 * s))) (-(1 / (2 * s))) r :=
    ((hasDerivAt_id r).div_const (2 * s)).neg
  refine (h1.mul (hasDerivAt_euclideanHeatKernel_radius n s r)).congr_deriv ?_
  rw [euclideanHeatKernelDeriv]
  field_simp
  ring

/-- The heat kernel is a Lipschitz function of the distance. -/
theorem exists_lipschitzWith_euclideanHeatKernel (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ K, LipschitzWith K (euclideanHeatKernel n s) := by
  set A : ℝ := (4 * π * s) ^ (-(n / 2 : ℝ)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hC : 0 ≤ (1 + 4 * s) / (2 * s) * A := by positivity
  refine ⟨((1 + 4 * s) / (2 * s) * A).toNNReal, lipschitzWith_of_nnNorm_deriv_le
    (fun r => (hasDerivAt_euclideanHeatKernel_radius n s r).differentiableAt) fun r => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC,
    (hasDerivAt_euclideanHeatKernel_radius n s r).deriv, norm_mul, norm_neg, norm_div,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * s),
    Real.norm_of_nonneg (euclideanHeatKernel_nonneg n hs r), euclideanHeatKernel, ← hA]
  -- `|r| exp (-y) ≤ (1 + 4 s y) exp (-y) ≤ 1 + 4 s` with `y = r² / 4s`
  set y : ℝ := r ^ 2 / (4 * s) with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : ‖r‖ ≤ 1 + 4 * s * y := by
    rw [hy, mul_div_cancel₀ _ (by positivity), Real.norm_eq_abs, ← sq_abs r]
    nlinarith [sq_nonneg (|r| - 1), abs_nonneg r]
  have h2 : ‖r‖ * exp (-y) ≤ 1 + 4 * s := by
    have h3 := add_one_le_exp y
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos y)]
    have h4 : 1 + 4 * s * y ≤ (1 + 4 * s) * (y + 1) := by nlinarith [mul_nonneg hs.le hy0]
    exact h1.trans (h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
  calc ‖r‖ / (2 * s) * (A * exp (-y)) = ‖r‖ * exp (-y) / (2 * s) * A := by ring
    _ ≤ (1 + 4 * s) / (2 * s) * A := by gcongr

/-! ### The Taylor formula in the time -/

/-- The second derivative in the time is bounded for bounded distances. -/
private theorem exists_hasDerivAt_deriv_le (n : ℕ) {s₀ s₁ : ℝ} (h0 : 0 < s₀) (D : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc s₀ s₁, ∀ r ∈ Icc 0 D, ∃ c,
      HasDerivAt (fun s => euclideanHeatKernelDeriv n s r) c s ∧ ‖c‖ ≤ C := by
  set F : ℝ × ℝ → ℝ := fun z =>
    (-(z.2 ^ 2 / (2 * z.1 ^ 3)) + n / (2 * z.1 ^ 2)) * euclideanHeatKernel n z.1 z.2 +
      (z.2 ^ 2 / (4 * z.1 ^ 2) - n / (2 * z.1)) * euclideanHeatKernelDeriv n z.1 z.2 with hF
  have hc : ContinuousOn F (Icc s₀ s₁ ×ˢ Icc 0 D) := by
    intro z hz
    have hz0 : 0 < z.1 := h0.trans_le hz.1.1
    have h1 : z.1 ≠ 0 := hz0.ne'
    have h2 : 4 * π * z.1 ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    have h3 : ContinuousAt (fun z : ℝ × ℝ => euclideanHeatKernel n z.1 z.2) z := by
      unfold euclideanHeatKernel
      refine ContinuousAt.mul (ContinuousAt.rpow_const (by fun_prop) (.inl h2)) ?_
      refine continuous_exp.continuousAt.comp ?_
      have h4 : ContinuousAt (fun z : ℝ × ℝ => z.2 ^ 2) z := by fun_prop
      exact (h4.div (by fun_prop) (by positivity)).neg
    have h4 (k : ℕ) (a : ℝ) (ha : a ≠ 0) (f : ℝ × ℝ → ℝ) (hf : ContinuousAt f z) :
        ContinuousAt (fun z : ℝ × ℝ => f z / (a * z.1 ^ k)) z :=
      hf.div (by fun_prop) (by positivity)
    have h5 : ContinuousAt (fun z : ℝ × ℝ => z.2 ^ 2) z := by fun_prop
    have h6 : ContinuousAt (fun z : ℝ × ℝ => z.2 ^ 2 / (4 * z.1 ^ 2) - n / (2 * z.1)) z :=
      (h4 2 4 four_ne_zero _ h5).sub
        (by simpa using h4 1 2 two_ne_zero (fun _ => (n : ℝ)) (by fun_prop))
    refine ContinuousAt.add (ContinuousAt.mul (ContinuousAt.add ?_ ?_) h3) (h6.mul (h6.mul h3))
    · exact (h4 3 2 two_ne_zero _ h5).neg
    · exact h4 2 2 two_ne_zero (fun _ => (n : ℝ)) (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun s hs r hr =>
    ⟨F (s, r), ?_, (hC (s, r) ⟨hs, hr⟩).trans (le_max_left _ _)⟩⟩
  have hs0 : 0 < s := h0.trans_le hs.1
  refine HasDerivAt.fun_mul (c := fun s : ℝ => r ^ 2 / (4 * s ^ 2) - n / (2 * s)) ?_
    (hasDerivAt_euclideanHeatKernel n hs0 r)
  have h1 : HasDerivAt (fun s : ℝ => r ^ 2 / (4 * s ^ 2)) (-(r ^ 2 / (2 * s ^ 3))) s := by
    refine ((hasDerivAt_const s (r ^ 2)).div ((hasDerivAt_pow 2 s).const_mul 4)
      (by positivity)).congr_deriv ?_
    field_simp
    norm_num
    ring
  have h2 : HasDerivAt (fun s : ℝ => n / (2 * s)) (-(n / (2 * s ^ 2))) s := by
    refine ((hasDerivAt_const s (n : ℝ)).div ((hasDerivAt_id s).const_mul 2)
      (by simpa using hs0.ne')).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  exact (h1.fun_sub h2).congr_deriv (by ring)

/-- **The Taylor formula for the heat kernel in the time**, uniform for bounded distances. -/
theorem exists_euclideanHeatKernel_taylor (n : ℕ) {s₀ s₁ : ℝ} (h0 : 0 < s₀) (D : ℝ) :
    ∃ C, ∀ s ∈ Icc s₀ s₁, ∀ s' ∈ Icc s₀ s₁, ∀ r ∈ Icc 0 D,
      |euclideanHeatKernel n s r - euclideanHeatKernel n s' r -
        (s - s') * euclideanHeatKernelDeriv n s r| ≤ C * (s - s') ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_hasDerivAt_deriv_le n (s₁ := s₁) h0 D
  refine ⟨C, fun s hs s' hs' r hr => ?_⟩
  have hsub : uIcc s s' ⊆ Icc s₀ s₁ := uIcc_subset_Icc hs hs'
  -- the first derivative changes by at most `C |t - s|`
  have h1 : ∀ t ∈ uIcc s s', ‖euclideanHeatKernelDeriv n t r - euclideanHeatKernelDeriv n s r‖ ≤
      C * |s - s'| := fun t ht => by
    choose c hc1 hc2 using fun x hx => hC x (hsub hx) r hr
    have h2 := (convex_uIcc s s').norm_image_sub_le_of_norm_deriv_le
      (f := fun t => euclideanHeatKernelDeriv n t r) (C := C)
      (fun x hx => (hc1 x hx).differentiableAt) (fun x hx => (hc1 x hx).deriv ▸ hc2 x hx)
      left_mem_uIcc ht
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [Real.norm_eq_abs, abs_sub_comm s s']
    exact abs_sub_left_of_mem_uIcc ht
  have h2 : ∀ t ∈ uIcc s s', HasDerivAt
      (fun t => euclideanHeatKernel n t r - t * euclideanHeatKernelDeriv n s r)
      (euclideanHeatKernelDeriv n t r - euclideanHeatKernelDeriv n s r) t := fun t ht => by
    simpa using (hasDerivAt_euclideanHeatKernel n (h0.trans_le (hsub ht).1) r).fun_sub
      ((hasDerivAt_id t).mul_const (euclideanHeatKernelDeriv n s r))
  have h3 := (convex_uIcc s s').norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (h2 x hx).differentiableAt) (fun x hx => (h2 x hx).deriv ▸ h1 x hx)
    right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self, ← sq] at h3
  refine (le_of_eq ?_).trans h3
  congr 1
  ring

/-! ### The integral, and the limit for small times -/

section integral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The integral of the heat kernel over the space is `1`.** -/
theorem integral_euclideanHeatKernel_norm {n : ℕ} (hn : Module.finrank ℝ V = n) {s : ℝ}
    (hs : 0 < s) : ∫ x : V, euclideanHeatKernel n s ‖x‖ = 1 := by
  have h1 : (fun x : V => euclideanHeatKernel n s ‖x‖) =
      fun x : V => (4 * π * s) ^ (-(n / 2 : ℝ)) * exp (-(4 * s)⁻¹ * ‖x‖ ^ 2) := by
    funext x
    rw [euclideanHeatKernel]
    congr 2
    rw [div_eq_inv_mul, neg_mul]
  rw [h1, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), hn,
    div_inv_eq_mul, show π * (4 * s) = 4 * π * s by ring, ← rpow_add (by positivity),
    neg_add_cancel, rpow_zero]

/-- The heat kernel is integrable. -/
theorem integrable_euclideanHeatKernel_norm {n : ℕ} (hn : Module.finrank ℝ V = n) {s : ℝ}
    (hs : 0 < s) : Integrable fun x : V => euclideanHeatKernel n s ‖x‖ :=
  .of_integral_ne_zero (by rw [integral_euclideanHeatKernel_norm hn hs]; exact one_ne_zero)

end integral

/-- **Away from `r = 0` the heat kernel tends to `0`** for small times. -/
theorem tendsto_euclideanHeatKernel_nhdsGT_zero (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun s => euclideanHeatKernel n s r) (𝓝[>] 0) (𝓝 0) := by
  have hb : 0 < r ^ 2 / 4 := by positivity
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n / 2 : ℝ) _ hb).comp
    tendsto_inv_nhdsGT_zero
  have h2 := h1.const_mul ((4 * π) ^ (-(n / 2 : ℝ)))
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  rw [euclideanHeatKernel, Function.comp_apply, mul_rpow (by positivity) hs0.le, inv_rpow hs0.le,
    rpow_neg hs0.le, mul_assoc]
  congr 4
  field_simp

end
