/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Three.Ball
import LeanHidden.Three.Variance
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-!
# Three points: rule (R5) for the law, and the end of the proof

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns cryptography
or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 5.3, Theorem 5.6 (iv), and the statement
of Theorem 5.6.

The comparison of the Gaussian kernel with the radial Neumann heat kernel of the unit ball has two
steps. The heat semigroup is positive, because `exp (-σβ²)` is the limit of `sinc (β √(6σ/n))^n`,
that is of random walks with the kernel `K ≥ 0`. Duhamel's formula writes the difference of the two
kernels as an integral of this semigroup, applied to the flux of the Gaussian kernel through the
unit sphere, and this flux points outwards.

## Main statements

* `ThreePoints.gaussian_le_heatSeries`: the comparison of the two kernels.
* `ThreePoints.spectral_law`: Theorem 5.6 (iv), the measure of (R5) lives on `{0, β_1², β_2², …}`.
* `ThreePoints.satisfiesRules_law`: Theorem 5.6, the law satisfies the rules with `j²` in the place
  of `λ₁`.
* `ThreePoints.rules_do_not_improve`: no bound below `j²` follows from the rules.
-/

open MeasureTheory Filter Set Real MetricMeasure
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace ThreePoints

/-! ### Convergence of the heat series -/

theorem summable_exp_mul {σ : ℝ} (hσ : 0 < σ) :
    Summable fun m : ℕ => exp (-(σ * tanRoot m ^ 2)) * (1 + tanRoot m ^ 2) := by
  have h1 : Summable fun m : ℕ => (1 + 2 / σ) * exp (-(σ / 2) * m) := by
    refine Summable.mul_left _ ?_
    simp_rw [mul_comm (-(σ / 2))]
    exact Real.summable_exp_nat_mul_iff.2 (by linarith)
  refine h1.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  set x := tanRoot m ^ 2
  have hx : 0 ≤ x := sq_nonneg _
  have h2 : (m : ℝ) ≤ x := by
    have h3 := le_tanRoot m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hx
    · have h4 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      simp only [x]
      nlinarith
  have h3 : 1 + x ≤ (1 + 2 / σ) * exp (σ / 2 * x) := by
    have h4 := add_one_le_exp (σ / 2 * x)
    have h5 : 1 ≤ exp (σ / 2 * x) := one_le_exp (by positivity)
    have h6 : x ≤ 2 / σ * exp (σ / 2 * x) := by
      calc x = 2 / σ * (σ / 2 * x) := by field_simp
        _ ≤ 2 / σ * exp (σ / 2 * x) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  calc exp (-(σ * x)) * (1 + x) ≤ exp (-(σ * x)) * ((1 + 2 / σ) * exp (σ / 2 * x)) := by gcongr
    _ = (1 + 2 / σ) * exp (-(σ / 2) * x) := by
        rw [mul_left_comm, ← exp_add]
        congr 2
        ring
    _ ≤ (1 + 2 / σ) * exp (-(σ / 2) * m) := by
        have : 0 ≤ 1 + 2 / σ := by positivity
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) this
        nlinarith

/-- The terms of the heat series are dominated, uniformly in the point. -/
theorem abs_heat_term_le {σ : ℝ} {a : ℕ → ℝ} {C : ℝ} (ha : ∀ m, |a m| ≤ C) (m : ℕ) (r : ℝ) :
    ‖exp (-(σ * tanRoot m ^ 2)) * (a m * F m r / N m)‖ ≤
      C * (exp (-(σ * tanRoot m ^ 2)) * (1 + tanRoot m ^ 2)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (ha 0)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div, abs_mul, abs_of_pos (N_pos m)]
  calc exp (-(σ * tanRoot m ^ 2)) * (|a m| * |F m r| / N m)
      ≤ exp (-(σ * tanRoot m ^ 2)) * (C * 1 * (1 + tanRoot m ^ 2)) := by
        rw [div_eq_mul_one_div]
        have h1 := N_pos m
        have h2 := one_div_N_le m
        have h3 := ha m
        have h4 := abs_F_le_one m r
        gcongr
    _ = _ := by ring

theorem summable_heat {σ : ℝ} (hσ : 0 < σ) {a : ℕ → ℝ} {C : ℝ} (ha : ∀ m, |a m| ≤ C) (r : ℝ) :
    Summable fun m => exp (-(σ * tanRoot m ^ 2)) * (a m * F m r / N m) :=
  Summable.of_norm_bounded ((summable_exp_mul hσ).mul_left C) fun m => abs_heat_term_le ha m r

theorem continuous_heat {σ : ℝ} (hσ : 0 < σ) {a : ℕ → ℝ} {C : ℝ} (ha : ∀ m, |a m| ≤ C) :
    Continuous fun r => ∑' m, exp (-(σ * tanRoot m ^ 2)) * (a m * F m r / N m) :=
  continuous_tsum (fun m => by fun_prop) ((summable_exp_mul hσ).mul_left C)
    fun m r => abs_heat_term_le ha m r

theorem abs_coeff_le {g : ℝ → ℝ} {C : ℝ} (hC : ∀ r ∈ Ioo (0 : ℝ) 1, |g r| ≤ C) (m : ℕ) :
    |coeff g m| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (1 / 2) (by norm_num))
  have h1 : ∀ᵐ r ∂radial, ‖g r * F m r‖ ≤ C := by
    filter_upwards [ae_mem_radial] with r hr
    rw [norm_mul]
    exact (mul_le_mul (hC r hr) (abs_F_le_one m r) (abs_nonneg _) hC0).trans_eq (mul_one C)
  simpa [coeff] using norm_integral_le_of_norm_le_const h1

/-- The integral of the heat series against a bounded function. -/
theorem integral_mul_heat {σ : ℝ} (hσ : 0 < σ) {a : ℕ → ℝ} {C : ℝ} (ha : ∀ m, |a m| ≤ C)
    {h : ℝ → ℝ} (hh : MemLp h 2 radial) :
    HasSum (fun m => exp (-(σ * tanRoot m ^ 2)) * (a m * coeff h m / N m))
      (∫ r, h r * ∑' m, exp (-(σ * tanRoot m ^ 2)) * (a m * F m r / N m) ∂radial) := by
  have hi : Integrable h radial := hh.integrable (by norm_num)
  have h1 (m : ℕ) : Integrable
      (fun r => h r * (exp (-(σ * tanRoot m ^ 2)) * (a m * F m r / N m))) radial :=
    integrable_mul_radial hh (memLp_radial_of_continuous (by fun_prop) 2)
  have h2 : Summable fun m => ∫ r, ‖h r * (exp (-(σ * tanRoot m ^ 2)) * (a m * F m r / N m))‖
      ∂radial := by
    refine ((summable_exp_mul hσ).mul_left (C * ∫ r, ‖h r‖ ∂radial)).of_nonneg_of_le
      (fun m => by positivity) fun m => ?_
    rw [mul_right_comm, ← integral_const_mul]
    refine integral_mono (h1 m).norm (hi.norm.const_mul _) fun r => ?_
    simp only [norm_mul (h r)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_heat_term_le ha m r) (norm_nonneg _)
  have h3 := hasSum_integral_of_summable_integral_norm h1 h2
  simp_rw [tsum_mul_left] at h3
  refine h3.congr_fun fun m => ?_
  rw [coeff, mul_div_right_comm, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun r => ?_)
  ring

/-! ### Positivity -/

/-- One step of the random walk with the step `s`. -/
private noncomputable def step (s : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ r, g r * kernel s t r ∂radial

private theorem step_props {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (h0 : ∀ r, 0 ≤ g r) (hC : ∀ r, g r ≤ C) :
    Measurable (step s g) ∧ (∀ t, 0 ≤ step s g t) ∧ (∀ t, step s g t ≤ C) ∧
      ∀ m, coeff (step s g) m = F m s * coeff g m := by
  have hC0 : 0 ≤ C := (h0 0).trans (hC 0)
  have hm : Measurable fun z : ℝ × ℝ => g z.2 * kernel s z.1 z.2 := by fun_prop
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,
    fun t => integral_nonneg fun r => mul_nonneg (h0 r) (kernel_nonneg _ _ _), fun t => ?_,
    fun m => ?_⟩
  · by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · have h1 : ∫ r, kernel s t r ∂radial = 1 := by
        rw [integral_radial]
        exact integral_kernel' (Ioo_subset_Ioc_self hs) ht
      calc step s g t ≤ ∫ r, C * kernel s t r ∂radial := by
            refine integral_mono_of_nonneg (.of_forall fun r => mul_nonneg (h0 r)
              (kernel_nonneg _ _ _)) ((integrable_kernel (Ioo_subset_Ioc_self hs) ht).const_mul C)
              (.of_forall fun r => mul_le_mul_of_nonneg_right (hC r) (kernel_nonneg _ _ _))
        _ = C := by rw [integral_const_mul, h1, mul_one]
    · have h1 (r : ℝ) : kernel s t r = 0 := by
        by_contra h
        exact ht (mem_of_kernel_ne_zero h).2.1
      simp [step, h1, hC0]
  · have hb : ∀ t ∈ Ioc (0 : ℝ) 1, |g t| ≤ C := fun t _ => by
      rw [abs_of_nonneg (h0 t)]
      exact hC t
    rw [← integral_F_mul_mul_kernel hs hg hb m]
    refine Eq.trans ?_ (integral_prod _ (integrable_mul_mul_kernel hs (continuous_F m).measurable hg
      (fun t _ => abs_F_le_one m t) hb)).symm
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [step]
    rw [mul_comm, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only
    rw [show kernel t r s = kernel s t r by rw [← kernel_swap_right, kernel_swap_left]]
    ring

private theorem iterate_step_props {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (h0 : ∀ r, 0 ≤ g r) (hC : ∀ r, g r ≤ C) (n : ℕ) :
    Measurable ((step s)^[n] g) ∧ (∀ t, 0 ≤ (step s)^[n] g t) ∧ (∀ t, (step s)^[n] g t ≤ C) ∧
      ∀ m, coeff ((step s)^[n] g) m = F m s ^ n * coeff g m := by
  induction n with
  | zero => exact ⟨hg, h0, hC, fun m => by simp⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨h5, h6, h7, h8⟩ := step_props hs h1 h2 h3
    refine ⟨h5, h6, h7, fun m => ?_⟩
    rw [h8, h4]
    ring

/-- `sinc (b √(6σ/n))^n → exp (-b² σ)`. -/
private theorem tendsto_sinc_pow (b : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n : ℕ => sinc (b * √(6 * σ / n)) ^ n) atTop (𝓝 (exp (-(σ * b ^ 2)))) := by
  set x := fun n : ℕ => b * √(6 * σ / n)
  have hx : Tendsto x atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 6 * σ / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := (h1.sqrt).const_mul b
    rwa [sqrt_zero, mul_zero] at h2
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (sinc (x n) - 1)) atTop (𝓝 (-(σ * b ^ 2))) := by
    have h2 : Tendsto (fun n => σ * b ^ 2 * |x n|) atTop (𝓝 0) := by
      simpa using hx.abs.const_mul (σ * b ^ 2)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun n => norm_nonneg _)
      ?_ h2)
    have h3 : ∀ᶠ n in atTop, |x n| ≤ 1 :=
      (hx.abs.eventually (Iio_mem_nhds (by simp : |(0 : ℝ)| < 1))).mono fun n hn => le_of_lt hn
    filter_upwards [h3, eventually_gt_atTop 0] with n h4 h5
    have hn : (0 : ℝ) < n := by exact_mod_cast h5
    have h6 : (n : ℝ) * x n ^ 2 = 6 * (σ * b ^ 2) := by
      simp only [x]
      rw [mul_pow, sq_sqrt (by positivity)]
      field_simp
    have h7 : |sinc (x n) - 1 + x n ^ 2 / 6| ≤ |x n| ^ 3 * (5 / 96) := by
      rcases eq_or_ne (x n) 0 with h8 | h8
      · simp [h8]
      · have h9 := sin_bound h4
        rw [sinc_of_ne_zero h8]
        have h10 : sin (x n) / x n - 1 + x n ^ 2 / 6 = (sin (x n) - (x n - x n ^ 3 / 6)) / x n := by
          field_simp
          ring
        rw [h10, abs_div, div_le_iff₀ (abs_pos.2 h8)]
        have h11 : |x n| ^ 5 ≤ |x n| ^ 4 := pow_le_pow_of_le_one (abs_nonneg _) h4 (by norm_num)
        have h12 : 0 ≤ |x n| ^ 4 := by positivity
        linarith [show |x n| ^ 4 * (5 / 96) = |x n| ^ 3 * (5 / 96) * |x n| by ring]
    have h8 : (n : ℝ) * (sinc (x n) - 1) - -(σ * b ^ 2) =
        n * (sinc (x n) - 1 + x n ^ 2 / 6) := by linear_combination (-1 / 6) * h6
    rw [h8, Real.norm_eq_abs, abs_mul, abs_of_pos hn]
    calc (n : ℝ) * |sinc (x n) - 1 + x n ^ 2 / 6| ≤ n * (|x n| ^ 3 * (5 / 96)) := by gcongr
      _ = n * x n ^ 2 * |x n| * (5 / 96) := by
          rw [← sq_abs (x n)]
          ring
      _ = σ * b ^ 2 * |x n| * (30 / 96) := by
          rw [h6]
          ring
      _ ≤ σ * b ^ 2 * |x n| * 1 := by gcongr; norm_num
      _ = _ := mul_one _
  exact (Real.tendsto_one_add_pow_exp_of_tendsto h1).congr fun n => by
    rw [add_sub_cancel]

/-- A continuous function is nonnegative on `[0, 1]` if its integrals over all sets are. -/
theorem nonneg_of_integral_indicator {P : ℝ → ℝ} (hP : Continuous P)
    (h : ∀ S : Set ℝ, MeasurableSet S → 0 ≤ ∫ r, S.indicator (fun _ => 1) r * P r ∂radial) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ P r := by
  have h1 : 0 ≤ᵐ[radial] P := by
    refine ae_nonneg_of_forall_setIntegral_nonneg
      ((memLp_radial_of_continuous hP 1).integrable le_rfl) fun S hS _ => ?_
    refine (h S hS).trans_eq ?_
    rw [← integral_indicator hS]
    refine integral_congr_ae (.of_forall fun r => ?_)
    by_cases hrS : r ∈ S <;> simp [hrS]
  have h2 : (fun r => min (P r) 0) =ᵐ[volume.restrict (Icc 0 1)] fun _ => 0 := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    refine (ae_restrict_iff' measurableSet_Ioo).2 ((ae_radial_iff.1 h1).mono fun r h3 h4 => ?_)
    exact min_eq_right (h3 h4)
  have h3 := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one h2 (by fun_prop) (by fun_prop) hr
  exact min_eq_right_iff.1 h3

/-- **The heat semigroup is positive.** The proof writes `exp (-σβ²)` as the limit of
`sinc (β √(6σ/n))^n`, that is as the limit of random walks with the kernel `K`. -/
theorem heat_nonneg {σ : ℝ} (hσ : 0 < σ) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (h0 : ∀ r, 0 ≤ g r) (hC : ∀ r, g r ≤ C) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ ∑' m, exp (-(σ * tanRoot m ^ 2)) * (coeff g m * F m r / N m) := by
  have hb : ∀ t, |g t| ≤ C := fun t => by
    rw [abs_of_nonneg (h0 t)]
    exact hC t
  have hg2 : MemLp g 2 radial := memLp_radial hg.aestronglyMeasurable (fun t _ => hb t) 2
  have hc := fun m => abs_coeff_le (fun t _ => hb t) m
  set P := fun r => ∑' m, exp (-(σ * tanRoot m ^ 2)) * (coeff g m * F m r / N m)
  have hP : Continuous P := continuous_heat hσ hc
  -- the weak form
  have h1 (h : ℝ → ℝ) (hh : MemLp h 2 radial) (hh0 : ∀ r, 0 ≤ h r) :
      0 ≤ ∫ r, h r * P r ∂radial := by
    have h2 := integral_mul_heat hσ hc hh
    rw [← h2.tsum_eq]
    have h3 : Tendsto (fun n : ℕ => ∑' m, F m (√(6 * σ / n)) ^ n * (coeff g m * coeff h m / N m))
        atTop (𝓝 (∑' m, exp (-(σ * tanRoot m ^ 2)) * (coeff g m * coeff h m / N m))) := by
      refine tendsto_tsum_of_dominated_convergence (hasSum_coeff hg2 hh).summable.norm
        (fun m => (tendsto_sinc_pow (tanRoot m) hσ).mul_const _) (.of_forall fun n m => ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (abs_F_le_one _ _))
    refine ge_of_tendsto h3 ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (6 * σ)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have h4 : 6 * σ < n := hn₀.trans_le (by exact_mod_cast hn)
    have h6 : (0 : ℝ) < n := by linarith
    have h5 : 0 < 6 * σ / n := by positivity
    have hs : √(6 * σ / n) ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨sqrt_pos.2 h5, ?_⟩
      rw [sqrt_lt' one_pos, one_pow, div_lt_one h6]
      exact h4
    obtain ⟨k1, k2, k3, k4⟩ := iterate_step_props hs hg h0 hC n
    have k5 := hasSum_coeff (memLp_radial k1.aestronglyMeasurable (C := C) (fun t _ => by
      rw [abs_of_nonneg (k2 t)]
      exact k3 t) 2) hh
    have k6 : ∑' m, F m (√(6 * σ / n)) ^ n * (coeff g m * coeff h m / N m) =
        ∫ r, (step (√(6 * σ / n)))^[n] g r * h r ∂radial := by
      rw [← k5.tsum_eq]
      refine tsum_congr fun m => ?_
      rw [k4]
      ring
    rw [k6]
    exact integral_nonneg fun r => mul_nonneg (k2 r) (hh0 r)
  refine nonneg_of_integral_indicator hP (fun S hS => h1 _ ?_ fun r => ?_) hr
  · exact memLp_radial (C := 1) (Measurable.indicator measurable_const hS).aestronglyMeasurable
      (fun t _ => by by_cases ht : t ∈ S <;> simp [ht]) 2
  · by_cases ht : r ∈ S <;> simp [ht]

section

/-! ### The Gaussian kernel in the ball -/

theorem omega_mul_gaussian {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    omega 3 * gaussian 3 τ r = π / (6 * √(π * τ) ^ 3) * exp (-(r ^ 2 / (4 * τ))) := by
  have h1 : 0 < π * τ := by positivity
  have h2 : (4 * π * τ) ^ (-((3 : ℕ) / 2 : ℝ)) = 1 / (8 * √(π * τ) ^ 3) := by
    rw [rpow_neg (by positivity), show 4 * π * τ = (2 * √(π * τ)) ^ 2 by
      rw [mul_pow, sq_sqrt h1.le]
      ring, ← rpow_natCast (2 * √(π * τ)) 2, ← rpow_mul (by positivity)]
    norm_num
    ring
  rw [omega_three, gaussian, euclideanHeatKernel, h2]
  field_simp
  ring

/-- `∫₀¹ exp (-b r²) cos (β r) dr`. -/
private noncomputable def cosInt (β b : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, exp (-(b * r ^ 2)) * cos (β * r)

private theorem hasDerivAt_gauss (b r : ℝ) :
    HasDerivAt (fun r => exp (-(b * r ^ 2))) (-(2 * b * r) * exp (-(b * r ^ 2))) r := by
  refine (((hasDerivAt_pow 2 r).const_mul b).neg.exp).congr_deriv ?_
  simp
  ring

private theorem hasDerivAt_cosInt (β : ℝ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (cosInt β) (-∫ r in (0 : ℝ)..1, r ^ 2 * (exp (-(b * r ^ 2)) * cos (β * r))) b := by
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 1) (bound := fun _ => 1) (x₀ := b) (s := Ioi 0)
    (F := fun b r => exp (-(b * r ^ 2)) * cos (β * r))
    (F' := fun b r => -(r ^ 2 * (exp (-(b * r ^ 2)) * cos (β * r)))) (Ioi_mem_nhds hb)
    (.of_forall fun x => (Continuous.aestronglyMeasurable (by fun_prop)))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun r hr x hx => ?_)
    (by simp) (.of_forall fun r _ x _ => ?_)
  · have h2 := h.2
    rw [intervalIntegral.integral_neg] at h2
    exact h2
  · rw [uIoc_of_le zero_le_one] at hr
    have hx : 0 < x := hx
    rw [norm_neg, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg r), abs_of_pos (exp_pos _)]
    have h1 : r ^ 2 ≤ 1 := pow_le_one₀ hr.1.le hr.2
    have h2 : exp (-(x * r ^ 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg r])
    have h3 := abs_cos_le_one (β * r)
    calc r ^ 2 * (exp (-(x * r ^ 2)) * |cos (β * r)|) ≤ 1 * (1 * 1) := by gcongr
      _ = 1 := by norm_num
  · refine ((((hasDerivAt_id x).mul_const (r ^ 2)).neg.exp).mul_const (cos (β * r))).congr_deriv ?_
    simp only [id, Pi.neg_apply]
    ring

variable (k : ℕ)

/-- Partial integration: the equation behind the heat equation. -/
private theorem sq_mul_integral (b : ℝ) :
    4 * b ^ 2 * ∫ r in (0 : ℝ)..1, r ^ 2 * (exp (-(b * r ^ 2)) * cos (tanRoot k * r)) =
      (2 * b - tanRoot k ^ 2) * (cosInt (tanRoot k) b - exp (-b) * F k 1) := by
  set β := tanRoot k
  have h1 (r : ℝ) : HasDerivAt
      (fun r => exp (-(b * r ^ 2)) * (-(2 * b * r) * cos (β * r) + β * sin (β * r)))
      (4 * b ^ 2 * (r ^ 2 * (exp (-(b * r ^ 2)) * cos (β * r))) -
        (2 * b - β ^ 2) * (exp (-(b * r ^ 2)) * cos (β * r))) r := by
    have e1 : HasDerivAt (fun r => cos (β * r)) (-sin (β * r) * β) r := by
      simpa using ((hasDerivAt_id r).const_mul β).cos
    have e2 : HasDerivAt (fun r => sin (β * r)) (cos (β * r) * β) r := by
      simpa using ((hasDerivAt_id r).const_mul β).sin
    refine ((hasDerivAt_gauss b r).mul ((((hasDerivAt_id r).const_mul (2 * b)).neg.mul e1).add
      (e2.const_mul β))).congr_deriv ?_
    simp only [id, Pi.neg_apply, Pi.add_apply, Pi.mul_apply]
    ring
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun r _ => h1 r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h2
  have h3 : F k 1 = cos (β * 1) := by
    rw [← sineFun_tanRoot_one, ← mul_F, one_mul]
  have h4 : β * F k 1 = sin (β * 1) := by
    rw [← mul_sineFun, ← mul_F, one_mul]
  rw [← h4, ← h3] at h2
  simp only [cosInt]
  simp only [mul_zero, zero_mul, neg_zero, sin_zero, add_zero, sub_zero, one_pow, mul_one] at h2
  linear_combination h2

/-- The coefficient of the Gaussian kernel. -/
private noncomputable def gaussCoeff (τ : ℝ) : ℝ :=
  (√(π * τ))⁻¹ * (cosInt (tanRoot k) (1 / (4 * τ)) - exp (-(1 / (4 * τ))) * F k 1)

private theorem coeff_gaussian {τ : ℝ} (hτ : 0 < τ) :
    coeff (fun r => omega 3 * gaussian 3 τ r) k = gaussCoeff k τ := by
  set β := tanRoot k
  set b := 1 / (4 * τ)
  have hb : 0 < b := by positivity
  have h1 (r : ℝ) : HasDerivAt (fun r => exp (-(b * r ^ 2)) * sineFun β r)
      (exp (-(b * r ^ 2)) * cos (β * r) - 2 * b * (exp (-(b * r ^ 2)) * (r * sineFun β r))) r := by
    refine ((hasDerivAt_gauss b r).mul (hasDerivAt_sineFun β r)).congr_deriv ?_
    ring
  have hS : Continuous (sineFun β) := continuous_sineFun β
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun r _ => h1 r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    ← mul_F, ← mul_F, zero_mul, mul_zero, sub_zero, one_mul, one_pow, mul_one] at h2
  have h3 : √(π * τ) ^ 2 = π * τ := sq_sqrt (by positivity)
  have h4 : 0 < √(π * τ) := sqrt_pos.2 (by positivity)
  have h5 : coeff (fun r => omega 3 * gaussian 3 τ r) k =
      (√(π * τ))⁻¹ * (2 * b * ∫ r in (0 : ℝ)..1, exp (-(b * r ^ 2)) * (r * sineFun β r)) := by
    rw [coeff, integral_radial, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [omega_mul_gaussian hτ, ← mul_F, show r ^ 2 / (4 * τ) = b * r ^ 2 by simp only [b]; ring]
    have h6 : π / (6 * √(π * τ) ^ 3) * 3 = (√(π * τ))⁻¹ * (2 * b) := by
      simp only [b]
      rw [show √(π * τ) ^ 3 = √(π * τ) ^ 2 * √(π * τ) by ring, h3]
      field_simp
      ring
    linear_combination (exp (-(b * r ^ 2)) * F k r * r ^ 2) * h6
  rw [h5, gaussCoeff, cosInt, ← h2]
  ring

/-- The flux of the Gaussian kernel through the unit sphere. -/
noncomputable def gaussFlux (τ : ℝ) : ℝ := 1 / (4 * τ ^ 2) * ((√(π * τ))⁻¹ * exp (-(1 / (4 * τ))))

private theorem hasDerivAt_gaussCoeff {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (gaussCoeff k) (-(tanRoot k ^ 2 * gaussCoeff k τ) - gaussFlux τ * F k 1) τ := by
  set b := 1 / (4 * τ)
  have hb : 0 < b := by positivity
  have h1 : HasDerivAt (fun τ : ℝ => 1 / (4 * τ)) (-(1 / (4 * τ ^ 2))) τ := by
    have := ((hasDerivAt_id τ).const_mul 4).inv (by simp only [id]; positivity)
    simp only [id, ← one_div] at this
    refine (this.congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_deriv ?_
    · simp
    · field_simp
  have h2 : HasDerivAt (fun τ => (√(π * τ))⁻¹) (-(1 / (2 * τ)) * (√(π * τ))⁻¹) τ := by
    have h3 : 0 < π * τ := by positivity
    refine ((((hasDerivAt_id τ).const_mul π).sqrt h3.ne').inv (sqrt_pos.2 h3).ne').congr_deriv ?_
    have h4 : √(π * τ) ^ 2 = π * τ := sq_sqrt h3.le
    have h5 := (sqrt_pos.2 h3).ne'
    simp only [id]
    field_simp
    rw [h4]
  have h3 := h2.mul (((hasDerivAt_cosInt (tanRoot k) hb).comp τ h1).sub
    (h1.neg.exp.mul_const (F k 1)))
  refine h3.congr_deriv ?_
  have h4 := sq_mul_integral k b
  have h5 : 4 * b ^ 2 = 1 / (4 * τ ^ 2) := by
    simp only [b]
    field_simp
  have h6 : 2 * b = 1 / (2 * τ) := by
    simp only [b]
    field_simp
    norm_num
  rw [h5, h6] at h4
  simp only [gaussCoeff, gaussFlux]
  change _ * (cosInt (tanRoot k) b - exp (-b) * F k 1) + _ = -(tanRoot k ^ 2 * ((√(π * τ))⁻¹ *
    (cosInt (tanRoot k) b - exp (-b) * F k 1))) -
      1 / (4 * τ ^ 2) * ((√(π * τ))⁻¹ * exp (-b)) * F k 1
  linear_combination (√(π * τ))⁻¹ * h4

theorem gaussFlux_nonneg (τ : ℝ) : 0 ≤ gaussFlux τ := by
  unfold gaussFlux
  positivity

theorem measurable_gaussFlux : Measurable gaussFlux := by
  unfold gaussFlux
  fun_prop

theorem gaussFlux_le {τ : ℝ} (hτ : 0 < τ) : gaussFlux τ ≤ 56 := by
  set x := 1 / (4 * τ)
  have hx : 0 < x := by positivity
  have h1 : (√(π * τ))⁻¹ ≤ 1 + 2 * x := by
    have h2 : 0 < π * τ := by positivity
    have h3 : 0 < √(π * τ) := sqrt_pos.2 h2
    have h4 : (√(π * τ))⁻¹ ≤ 1 + (√(π * τ))⁻¹ ^ 2 := by
      nlinarith [sq_nonneg ((√(π * τ))⁻¹ - 1), sq_nonneg (√(π * τ))⁻¹, inv_pos.2 h3]
    have h5 : (√(π * τ))⁻¹ ^ 2 ≤ 2 * x := by
      rw [inv_pow, sq_sqrt h2.le]
      simp only [x]
      rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ h2 (by positivity)]
      nlinarith [pi_gt_three]
    linarith
  have h2 : 1 / (4 * τ ^ 2) = 4 * x ^ 2 := by
    simp only [x]
    field_simp
  have h3 := pow_div_factorial_le_exp x hx.le 2
  have h4 := pow_div_factorial_le_exp x hx.le 3
  norm_num [Nat.factorial] at h3 h4
  have h5 : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  unfold gaussFlux
  rw [h2]
  calc 4 * x ^ 2 * ((√(π * τ))⁻¹ * exp (-x)) ≤ 4 * x ^ 2 * ((1 + 2 * x) * exp (-x)) := by gcongr
    _ = (4 * x ^ 2 + 8 * x ^ 3) * exp (-x) := by ring
    _ ≤ (56 * exp x) * exp (-x) := by
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        linarith
    _ = 56 := by rw [mul_assoc, h5, mul_one]

private theorem tendsto_cosInt (β : ℝ) :
    Tendsto (fun x : ℝ => 2 / √π * (x⁻¹ * cosInt β (1 / x ^ 2))) (𝓝[>] 0) (𝓝 1) := by
  set f := fun x u : ℝ => (Ioc 0 (1 / x)).indicator (fun u => exp (-u ^ 2) * cos (β * x * u)) u
  have h1 : ∀ x ∈ Ioi (0 : ℝ), x⁻¹ * cosInt β (1 / x ^ 2) = ∫ u, f x u := by
    intro x hx
    have hx : 0 < x := hx
    simp only [f]
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
    have h2 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1 / x)
      (f := fun r => exp (-(1 / x ^ 2 * r ^ 2)) * cos (β * r)) (c := x)
    rw [mul_zero, mul_one_div_cancel hx.ne'] at h2
    rw [cosInt, ← h2, inv_mul_cancel_left₀ hx.ne']
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [show 1 / x ^ 2 * (x * u) ^ 2 = u ^ 2 by field_simp, mul_assoc β]
  have h2 : Tendsto (fun x => ∫ u, f x u) (𝓝[>] 0)
      (𝓝 (∫ u, (Ioi (0 : ℝ)).indicator (fun u => exp (-u ^ 2)) u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => exp (-1 * u ^ 2))
      (.of_forall fun x => ?_) (.of_forall fun x => .of_forall fun u => ?_)
      (integrable_exp_neg_mul_sq one_pos) (.of_forall fun u => ?_)
    · exact (Measurable.indicator (by fun_prop) measurableSet_Ioc).aestronglyMeasurable
    · simp only [f, neg_one_mul]
      by_cases hu : u ∈ Ioc 0 (1 / x)
      · rw [indicator_of_mem hu, norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
      · rw [indicator_of_notMem hu, norm_zero]
        exact (exp_pos _).le
    · rcases le_or_gt u 0 with hu | hu
      · have h3 (x : ℝ) : f x u = 0 :=
          indicator_of_notMem (s := Ioc 0 (1 / x)) (fun h => absurd h.1 (not_lt.2 hu)) _
        simp only [h3]
        rw [indicator_of_notMem (not_lt.2 hu)]
        exact tendsto_const_nhds
      · rw [indicator_of_mem (mem_Ioi.2 hu)]
        have h3 : Tendsto (fun x : ℝ => exp (-u ^ 2) * cos (β * x * u)) (𝓝[>] 0)
            (𝓝 (exp (-u ^ 2))) := by
          have h4 : Continuous fun x : ℝ => exp (-u ^ 2) * cos (β * x * u) := by fun_prop
          have h5 := (h4.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
          simpa using h5
        refine h3.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / u by positivity)] with x hx
        have h4 : u ≤ 1 / x := by
          rw [le_div_iff₀ hx.1, mul_comm]
          exact ((lt_div_iff₀ hu).1 hx.2).le
        have h5 : u ∈ Ioc 0 (1 / x) := ⟨hu, h4⟩
        simp only [f]
        rw [indicator_of_mem h5]
  have h3 : ∫ u, (Ioi (0 : ℝ)).indicator (fun u => exp (-u ^ 2)) u = √π / 2 := by
    rw [integral_indicator measurableSet_Ioi]
    simpa using integral_gaussian_Ioi 1
  rw [h3] at h2
  have h4 := (h2.congr' (eventually_mem_nhdsWithin.mono fun x hx => (h1 x hx).symm)).const_mul
    (2 / √π)
  have h5 : 2 / √π * (√π / 2) = 1 := by
    have := (sqrt_pos.2 pi_pos).ne'
    field_simp
  rwa [h5] at h4

private theorem tendsto_gaussCoeff : Tendsto (gaussCoeff k) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun τ : ℝ => 2 * √τ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Continuous fun τ : ℝ => 2 * √τ := by fun_prop
      have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h3
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      have := sqrt_pos.2 (mem_Ioi.1 hτ)
      exact mem_Ioi.2 (by positivity)
  have h2 : Tendsto (fun τ => 4 * τ ^ 2 * gaussFlux τ * F k 1) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun τ : ℝ => 224 * τ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h4 : Continuous fun τ : ℝ => 224 * τ ^ 2 := by fun_prop
      have h5 := (h4.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h5
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have h4 := gaussFlux_le (mem_Ioi.1 hτ)
    have h5 := gaussFlux_nonneg τ
    have h6 := abs_F_le_one k 1
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h5,
      abs_of_nonneg (by positivity)]
    calc 4 * τ ^ 2 * gaussFlux τ * |F k 1| ≤ 4 * τ ^ 2 * 56 * 1 := by gcongr
      _ = 224 * τ ^ 2 := by ring
  have h3 := ((tendsto_cosInt (tanRoot k)).comp h1).sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ : 0 < τ := hτ
  have h4 : 2 / √π * (2 * √τ)⁻¹ = (√(π * τ))⁻¹ := by
    rw [sqrt_mul pi_pos.le]
    have := (sqrt_pos.2 pi_pos).ne'
    have := (sqrt_pos.2 hτ).ne'
    field_simp
  have h5 : 1 / (2 * √τ) ^ 2 = 1 / (4 * τ) := by
    rw [mul_pow, sq_sqrt hτ.le]
    norm_num
  have h6 : 4 * τ ^ 2 * gaussFlux τ = (√(π * τ))⁻¹ * exp (-(1 / (4 * τ))) := by
    rw [gaussFlux]
    field_simp
  simp only [Function.comp_apply]
  rw [h6, h5, ← mul_assoc, h4, gaussCoeff]
  ring

/-- **Duhamel's formula** for the coefficients of the Gaussian kernel in the ball. -/
theorem exp_sub_coeff_gaussian {τ : ℝ} (hτ : 0 < τ) :
    exp (-(τ * tanRoot k ^ 2)) - coeff (fun r => omega 3 * gaussian 3 τ r) k =
      F k 1 * ∫ s in (0 : ℝ)..τ, gaussFlux s * exp (-((τ - s) * tanRoot k ^ 2)) := by
  set β := tanRoot k
  have h1 : ∀ s ∈ Ioo 0 τ, HasDerivAt (fun s => gaussCoeff k s * exp (s * β ^ 2))
      (-(F k 1) * (gaussFlux s * exp (s * β ^ 2))) s := by
    intro s hs
    have e1 : HasDerivAt (fun s => exp (s * β ^ 2)) (exp (s * β ^ 2) * β ^ 2) s := by
      simpa using ((hasDerivAt_id s).mul_const (β ^ 2)).exp
    refine ((hasDerivAt_gaussCoeff k hs.1).mul e1).congr_deriv ?_
    ring
  have h2 : IntervalIntegrable (fun s => gaussFlux s * exp (s * β ^ 2)) volume 0 τ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le]
    refine Measure.integrableOn_of_bounded (M := 56 * exp (τ * β ^ 2)) (by simp)
      (measurable_gaussFlux.mul (by fun_prop)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => ?_))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gaussFlux_nonneg s),
      abs_of_pos (exp_pos _)]
    have h3 := gaussFlux_le hs.1
    have h4 : s * β ^ 2 ≤ τ * β ^ 2 := mul_le_mul_of_nonneg_right hs.2 (sq_nonneg _)
    gcongr
  have h3 : Tendsto (fun s => gaussCoeff k s * exp (s * β ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have h4 : Continuous fun s => exp (s * β ^ 2) := by fun_prop
    have h5 := (h4.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using (tendsto_gaussCoeff k).mul h5
  have h4 : Tendsto (fun s => gaussCoeff k s * exp (s * β ^ 2)) (𝓝[<] τ)
      (𝓝 (gaussCoeff k τ * exp (τ * β ^ 2))) := by
    have h5 : Continuous fun s => exp (s * β ^ 2) := by fun_prop
    exact ((hasDerivAt_gaussCoeff k hτ).continuousAt.mul h5.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hτ h1 (h2.const_mul _) h3 h4
  rw [intervalIntegral.integral_const_mul] at h5
  have h6 : ∫ s in (0 : ℝ)..τ, gaussFlux s * exp (-((τ - s) * β ^ 2)) =
      exp (-(τ * β ^ 2)) * ∫ s in (0 : ℝ)..τ, gaussFlux s * exp (s * β ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  have h7 : exp (-(τ * β ^ 2)) * exp (τ * β ^ 2) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  rw [coeff_gaussian k hτ, h6]
  linear_combination exp (-(τ * β ^ 2)) * h5 + gaussCoeff k τ * h7

end

/-- The radial Neumann heat kernel of the unit ball from the centre, times `ω`. -/
noncomputable def heatSeries (τ r : ℝ) : ℝ := ∑' k, exp (-(τ * tanRoot k ^ 2)) * F k r / N k

theorem heatSeries_eq (τ r : ℝ) :
    heatSeries τ r = ∑' k, exp (-(τ * tanRoot k ^ 2)) * (1 * F k r / N k) := by
  rw [heatSeries]
  exact tsum_congr fun k => by ring

theorem continuous_heatSeries {τ : ℝ} (hτ : 0 < τ) : Continuous (heatSeries τ) := by
  rw [funext (heatSeries_eq τ)]
  exact continuous_heat hτ (a := fun _ => 1) (C := 1) (by simp)

/-- `|ĝ_k F_k(1)| / (N_k (1 + β_k²))` is summable. -/
private theorem summable_coeff_div {g : ℝ → ℝ} (hg : MemLp g 2 radial) :
    Summable fun k => |coeff g k * F k 1| / N k / (1 + tanRoot k ^ 2) := by
  have h1 := (hasSum_coeff hg hg).summable
  have h2 : Summable fun k : ℕ => 1 / ((k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 one_lt_two
  have h3 : Summable fun k : ℕ => coeff g k * coeff g k / N k + 1 / ((k : ℝ) ^ 2) +
      if k = 0 then 1 else 0 :=
    (h1.add h2).add (hasSum_ite_eq 0 1).summable
  refine h3.of_nonneg_of_le (fun k => ?_) fun k => ?_
  · have := N_pos k
    positivity
  · -- `2 |x y| ≤ x² + y²` with `x² = ĝ² / N` and `y² = F(1)² / (N (1 + β²)²) ≤ 1 / β⁴`
    have hN := N_pos k
    set x := |coeff g k|
    set b := 1 + tanRoot k ^ 2
    have hb : 1 ≤ b := by
      simp only [b]
      linarith [sq_nonneg (tanRoot k)]
    have hF : b * F k 1 ^ 2 = 1 := one_add_sq_mul_F_one_sq k
    have hNb : 1 / N k ≤ b := one_div_N_le k
    have h4 : |coeff g k * F k 1| / N k / b ≤ x ^ 2 / N k + 1 / b := by
      rw [abs_mul, ← sq_abs (F k 1)] at *
      set y := |F k 1|
      have h5 : x * y / N k / b = (x * y / b) / N k := by ring
      have h6 : x * y / b ≤ x ^ 2 + (y / b) ^ 2 := by
        have : x * y / b = x * (y / b) := by ring
        rw [this]
        nlinarith [sq_nonneg (x - y / b), sq_nonneg x, sq_nonneg (y / b)]
      have h7 : (y / b) ^ 2 / N k ≤ 1 / b := by
        have h8 : (y / b) ^ 2 = 1 / b ^ 3 := by
          field_simp
          linarith
        rw [h8, div_eq_mul_one_div]
        calc 1 / b ^ 3 * (1 / N k) ≤ 1 / b ^ 3 * b := by gcongr
          _ = 1 / b ^ 2 := by field_simp
          _ ≤ 1 / b := by
              gcongr
              nlinarith
      rw [h5]
      calc x * y / b / N k ≤ (x ^ 2 + (y / b) ^ 2) / N k := by gcongr
        _ = x ^ 2 / N k + (y / b) ^ 2 / N k := add_div _ _ _
        _ ≤ _ := by gcongr
    refine h4.trans ?_
    rw [sq_abs, pow_two, add_assoc]
    gcongr
    rcases eq_or_ne k 0 with rfl | hk
    · simp [b, tanRoot_zero]
    · rw [ite_eq_right hk, add_zero]
      have h5 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have h6 := le_tanRoot k
      have h7 : (k : ℝ) ^ 2 ≤ b := by
        simp only [b]
        nlinarith
      gcongr

/-- `∫₀^τ exp (-(τ - s) β²) ds ≤ (1 + τ) / (1 + β²)`. -/
private theorem integral_exp_le {τ : ℝ} (hτ : 0 < τ) (b : ℝ) (hb : 0 ≤ b) :
    ∫ s in (0 : ℝ)..τ, exp (-((τ - s) * b)) ≤ (1 + τ) / (1 + b) := by
  have h1 : ∫ s in (0 : ℝ)..τ, exp (-((τ - s) * b)) ≤ τ := by
    have h2 : ∫ s in (0 : ℝ)..τ, exp (-((τ - s) * b)) ≤ ∫ s in (0 : ℝ)..τ, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hτ.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (by simp) fun s hs => exp_le_one_iff.2 ?_
      nlinarith [hs.2]
    simpa using h2
  have h3 : b * ∫ s in (0 : ℝ)..τ, exp (-((τ - s) * b)) = 1 - exp (-(τ * b)) := by
    rw [← intervalIntegral.integral_const_mul]
    have h4 (s : ℝ) : HasDerivAt (fun s => exp (-((τ - s) * b))) (b * exp (-((τ - s) * b))) s := by
      refine ((((hasDerivAt_id s).const_sub τ).mul_const b).neg.exp).congr_deriv ?_
      simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h4 s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  rw [le_div_iff₀ (by linarith)]
  nlinarith [exp_pos (-(τ * b))]

/-- The mean of the difference of the two kernels against a nonnegative function. -/
private theorem integral_heat_sub_gaussian_nonneg {τ : ℝ} (hτ : 0 < τ) {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (h0 : ∀ r, 0 ≤ g r) (hC : ∀ r, g r ≤ C) :
    0 ≤ ∫ r, g r * (heatSeries τ r - omega 3 * gaussian 3 τ r) ∂radial := by
  have hb : ∀ t, |g t| ≤ C := fun t => by
    rw [abs_of_nonneg (h0 t)]
    exact hC t
  have hg2 : MemLp g 2 radial := memLp_radial hg.aestronglyMeasurable (fun t _ => hb t) 2
  have hc := fun m => abs_coeff_le (fun t _ => hb t) m
  have he : Continuous fun r => omega 3 * gaussian 3 τ r := by
    simp_rw [omega_mul_gaussian hτ]
    fun_prop
  have he2 := memLp_radial_of_continuous he 2
  have hs2 := memLp_radial_of_continuous (continuous_heatSeries hτ) 2
  simp_rw [mul_sub]
  rw [integral_sub (integrable_mul_radial hg2 hs2) (integrable_mul_radial hg2 he2)]
  have h1 := integral_mul_heat hτ (a := fun _ => 1) (C := 1) (by simp) hg2
  simp_rw [← heatSeries_eq] at h1
  have h2 := h1.sub (hasSum_coeff hg2 he2)
  rw [← h2.tsum_eq]
  -- Duhamel's formula in each term
  set f := fun (m : ℕ) (s : ℝ) =>
    gaussFlux s * (exp (-((τ - s) * tanRoot m ^ 2)) * (coeff g m * F m 1 / N m))
  have h3 (m : ℕ) : exp (-(τ * tanRoot m ^ 2)) * (1 * coeff g m / N m) -
      coeff g m * coeff (fun r => omega 3 * gaussian 3 τ r) m / N m =
        ∫ s in Ioc 0 τ, f m s := by
    have h4 : ∫ s in Ioc 0 τ, f m s = coeff g m / N m *
        (F m 1 * ∫ s in (0 : ℝ)..τ, gaussFlux s * exp (-((τ - s) * tanRoot m ^ 2))) := by
      rw [← intervalIntegral.integral_of_le hτ.le, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [f]
      ring
    rw [h4, ← exp_sub_coeff_gaussian m hτ]
    ring
  simp_rw [h3]
  have hfb (m : ℕ) {s : ℝ} (hs : s ∈ Ioc 0 τ) : ‖f m s‖ ≤
      56 * (|coeff g m * F m 1| / N m) * exp (-((τ - s) * tanRoot m ^ 2)) := by
    simp only [f]
    rw [norm_mul, norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (gaussFlux_nonneg s), abs_of_pos (exp_pos _),
      abs_of_pos (N_pos m)]
    have h4 := gaussFlux_le hs.1
    have h5 := N_pos m
    calc gaussFlux s * (exp (-((τ - s) * tanRoot m ^ 2)) * (|coeff g m * F m 1| / N m))
        ≤ 56 * (exp (-((τ - s) * tanRoot m ^ 2)) * (|coeff g m * F m 1| / N m)) := by gcongr
      _ = _ := by ring
  have hfi (m : ℕ) : IntegrableOn (fun s : ℝ => 56 * (|coeff g m * F m 1| / N m) *
      exp (-((τ - s) * tanRoot m ^ 2))) (Ioc 0 τ) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have hfm (m : ℕ) : Measurable (f m) := measurable_gaussFlux.mul (by fun_prop)
  have i1 (m : ℕ) : IntegrableOn (f m) (Ioc 0 τ) :=
    (hfi m).mono' (hfm m).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => hfb m hs))
  have h4 : Summable fun m => ∫ s in Ioc 0 τ, ‖f m s‖ := by
    refine ((summable_coeff_div hg2).mul_left (56 * (1 + τ))).of_nonneg_of_le
      (fun m => integral_nonneg fun s => norm_nonneg _) fun m => ?_
    have h5 := N_pos m
    calc ∫ s in Ioc 0 τ, ‖f m s‖ ≤ ∫ s in Ioc 0 τ, 56 * (|coeff g m * F m 1| / N m) *
          exp (-((τ - s) * tanRoot m ^ 2)) :=
          setIntegral_mono_on (i1 m).norm (hfi m) measurableSet_Ioc fun s hs => hfb m hs
      _ = 56 * (|coeff g m * F m 1| / N m) *
          ∫ s in (0 : ℝ)..τ, exp (-((τ - s) * tanRoot m ^ 2)) := by
          rw [← intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_const_mul]
      _ ≤ 56 * (|coeff g m * F m 1| / N m) * ((1 + τ) / (1 + tanRoot m ^ 2)) := by
          gcongr
          exact integral_exp_le hτ _ (sq_nonneg _)
      _ = _ := by ring
  have h5 := hasSum_integral_of_summable_integral_norm i1 h4
  rw [h5.tsum_eq]
  refine integral_nonneg_of_ae ?_
  have h6 : ∀ᵐ s : ℝ ∂volume.restrict (Ioc 0 τ), s ∈ Ioo 0 τ := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [h6] with s hs
  simp only [f, tsum_mul_left]
  exact mul_nonneg (gaussFlux_nonneg s) (heat_nonneg (sub_pos.2 hs.2) hg h0 hC (by simp))

/-- **Theorem 5.6 (iv)**, the inequality for the heat kernels. -/
theorem gaussian_le_heatSeries {τ r : ℝ} (hτ : 0 < τ) (hr : r ∈ Icc (0 : ℝ) 1) :
    omega 3 * gaussian 3 τ r ≤ heatSeries τ r := by
  have he : Continuous fun r => omega 3 * gaussian 3 τ r := by
    simp_rw [omega_mul_gaussian hτ]
    fun_prop
  have h1 := nonneg_of_integral_indicator ((continuous_heatSeries hτ).sub he) (fun S hS => ?_) hr
  · simp only [Pi.sub_apply] at h1
    linarith
  · refine integral_heat_sub_gaussian_nonneg hτ (Measurable.indicator measurable_const hS)
      (C := 1) (fun r => ?_) fun r => ?_
    all_goals by_cases ht : r ∈ S <;> simp [ht]

/-! ### The spectral identities -/

/-- The mean of `a(s) b(t) w(r)`, first for given `r`, and first for given `s` and `t`. -/
private theorem integral_law_mul_mul {a b w : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hw : Continuous w) :
    (Integrable (fun q : ℝ × ℝ × ℝ × ℝ => a q.1 * b q.2.1 * w q.2.2.1) law ∧
      ∫ q, a q.1 * b q.2.1 * w q.2.2.1 ∂law = ∫ r, w r *
        ∫ z, a z.1 * b z.2 * kernel z.1 z.2 r ∂radial.prod radial ∂radial) ∧
    ∫ q, a q.1 * b q.2.1 * w q.2.2.1 ∂law = ∫ z, a z.1 * b z.2 *
      ∫ r, w r * kernel z.1 z.2 r ∂radial ∂radial.prod radial := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ha.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hb.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hw.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  have h1 : Integrable (fun q : ℝ × ℝ × ℝ => a q.1 * b q.2.1 * w q.2.2) distLaw := by
    refine integrable_distLaw_of_bound (C := A * B * D) (by fun_prop) fun q h1 h2 h3 => ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hA _ h1) (hB _ h2) (abs_nonneg _) hA0) (hD _ h3) (abs_nonneg _)
      (by positivity)
  have h2 := integral_law_dist h1.aestronglyMeasurable
  refine ⟨⟨integrable_law_dist h1, ?_⟩, ?_⟩
  · rw [h2, integral_distLaw_eq h1]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    ring
  · have h3 := integrable_distLaw_iff.1 h1
    have h4 := measurePreserving_prodAssoc radial radial radial
    rw [h2, integral_distLaw, ← h4.integral_comp'
      (g := fun q : ℝ × ℝ × ℝ => a q.1 * b q.2.1 * w q.2.2 * kernel q.1 q.2.1 q.2.2)]
    have h5 := (h4.integrable_comp h3.aestronglyMeasurable).2 h3
    refine (integral_prod _ h5).trans ?_
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only [Function.comp_apply, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk,
      Equiv.prodAssoc_apply]
    ring

/-- The mean of `a(s) b(t) F_m(r)`. -/
theorem integral_law_mul_mul_F {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (m : ℕ) :
    ∫ q, a q.1 * b q.2.1 * F m q.2.2.1 ∂law = coeff a m * coeff b m := by
  rw [(integral_law_mul_mul ha hb (continuous_F m)).2, coeff, coeff,
    ← integral_prod_mul (fun s => a s * F m s) fun t => b t * F m t]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_radial_prod] with z hz
  rw [integral_radial, integral_F_mul_kernel m hz.1 hz.2]
  ring

/-- The mean of `a(s) b(t)` against the heat series. -/
theorem hasSum_law_heatSeries {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) {τ : ℝ}
    (hτ : 0 < τ) : HasSum (fun m => exp (-(τ * tanRoot m ^ 2)) * (coeff a m * coeff b m / N m))
      (∫ q, a q.1 * b q.2.1 * heatSeries τ q.2.2.1 ∂law) := by
  set M := fun r => ∫ z, a z.1 * b z.2 * kernel z.1 z.2 r ∂radial.prod radial
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ha.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hb.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
  have hMm : Measurable M := by
    have h1 : Measurable fun q : ℝ × (ℝ × ℝ) => a q.2.1 * b q.2.2 * kernel q.2.1 q.2.2 q.1 := by
      fun_prop
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  have hM : MemLp M 2 radial := by
    refine memLp_radial (C := A * B) hMm.aestronglyMeasurable (fun r hr => ?_) 2
    have h1 : ∀ᵐ z ∂radial.prod radial, ‖a z.1 * b z.2 * kernel z.1 z.2 r‖ ≤
        A * B * kernel z.1 z.2 r := by
      filter_upwards [ae_mem_radial_prod] with z hz
      rw [norm_mul, norm_mul, Real.norm_eq_abs (kernel _ _ _), abs_of_nonneg (kernel_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hA _ (Ioo_subset_Icc_self hz.1))
        (hB _ (Ioo_subset_Icc_self hz.2)) (norm_nonneg _) hA0) (kernel_nonneg _ _ _)
    have h2 := (integral_marginals hr (u := fun _ => 1) measurable_const (A := 1) (by simp)).1
    simp only [one_mul] at h2
    refine (norm_integral_le_of_norm_le (h2.1.const_mul (A * B)) h1).trans_eq ?_
    rw [integral_const_mul, h2.2]
    simp
  have h1 := integral_mul_heat hτ (a := fun _ => 1) (C := 1) (by simp) hM
  simp_rw [← heatSeries_eq] at h1
  have h2 : ∫ r, M r * heatSeries τ r ∂radial =
      ∫ q, a q.1 * b q.2.1 * heatSeries τ q.2.2.1 ∂law := by
    rw [(integral_law_mul_mul ha hb (continuous_heatSeries hτ)).1.2]
    simp_rw [mul_comm (M _)]
    rfl
  rw [h2] at h1
  refine h1.congr_fun fun m => ?_
  have h3 : coeff M m = coeff a m * coeff b m := by
    rw [← integral_law_mul_mul_F ha hb m, (integral_law_mul_mul ha hb (continuous_F m)).1.2, coeff]
    simp_rw [mul_comm (M _)]
    rfl
  rw [h3, one_mul]

/-- **Theorem 5.6 (iv)**: the measure of (R5) lives on `{0} ∪ {β₁², β₂², …}`. -/
theorem spectral_law (l : ℕ) (a : Fin l → ℝ → ℝ) (ha : ∀ i, ∃ K, LipschitzWith K (a i))
    (i k : Fin l) :
    let c := fun (i : Fin l) (m : ℕ) => ∫ r in (0 : ℝ)..1, a i r * F m r * (3 * r ^ 2)
    c i 0 * c k 0 = ∫ q, a i q.1 * a k q.2.1 ∂law ∧
    HasSum (fun m => c i m * c k m / N m) (∫ q, a i q.1 * a k q.1 ∂law) ∧
    HasSum (fun m => tanRoot m ^ 2 * (c i m * c k m / N m))
      (∫ q, deriv (a i) q.1 * deriv (a k) q.1 ∂law) ∧
    ∀ τ > 0, HasSum (fun m => exp (-(τ * tanRoot m ^ 2)) * (c i m * c k m / N m))
      (∫ q, a i q.1 * a k q.2.1 * heatSeries τ q.2.2.1 ∂law) := by
  have hc (i : Fin l) (m : ℕ) : ∫ r in (0 : ℝ)..1, a i r * F m r * (3 * r ^ 2) = coeff (a i) m := by
    rw [coeff, integral_radial]
  simp only [hc]
  have ha' (i : Fin l) : Continuous (a i) := (ha i).choose_spec.continuous
  refine ⟨?_, ?_, ?_, fun τ hτ => hasSum_law_heatSeries (ha' i) (ha' k) hτ⟩
  · rw [← integral_law_mul_mul_F (ha' i) (ha' k) 0]
    simp [F_zero_left]
  · rw [integral_law_fst (f := fun s => a i s * a k s)
      (((ha' i).mul (ha' k)).aestronglyMeasurable)]
    exact hasSum_coeff (memLp_of_lipschitz (ha i) 2) (memLp_of_lipschitz (ha k) 2)
  · rw [integral_law_fst (f := fun s => deriv (a i) s * deriv (a k) s)
      ((measurable_deriv _).mul (measurable_deriv _)).aestronglyMeasurable]
    exact hasSum_energy (ha i) (ha k)

/-! ### Rule (R5) -/

/-- The measure on `{0, β₁², β₂², …}` with the weights `exp (-β_m²)`. -/
private noncomputable def specMeasure : Measure ℝ :=
  (Measure.count.withDensity fun m : ℕ => ENNReal.ofReal (exp (-tanRoot m ^ 2))).map
    fun m => tanRoot m ^ 2

private theorem measurableEmbedding_sq : MeasurableEmbedding fun m : ℕ => tanRoot m ^ 2 := by
  refine Measurable.measurableEmbedding (measurable_of_countable _) fun m n h => ?_
  exact strictMono_tanRoot.injective
    ((pow_left_inj₀ (tanRoot_nonneg m) (tanRoot_nonneg n) two_ne_zero).1 h)

private theorem integral_specMeasure {G : ℝ → ℝ} {S : ℝ}
    (h : HasSum (fun m => exp (-tanRoot m ^ 2) * G (tanRoot m ^ 2)) S) :
    Integrable G specMeasure ∧ ∫ x, G x ∂specMeasure = S := by
  have hm : Measurable fun m : ℕ => ENNReal.ofReal (exp (-tanRoot m ^ 2)) :=
    measurable_of_countable _
  have ht : ∀ᵐ m : ℕ ∂Measure.count, ENNReal.ofReal (exp (-tanRoot m ^ 2)) < ∞ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have h1 : Integrable (fun m : ℕ => exp (-tanRoot m ^ 2) * G (tanRoot m ^ 2)) Measure.count :=
    integrable_count_iff.2 h.summable.norm
  constructor
  · rw [specMeasure, measurableEmbedding_sq.integrable_map_iff,
      integrable_withDensity_iff_integrable_smul' hm ht]
    refine h1.congr (.of_forall fun m => ?_)
    simp [ENNReal.toReal_ofReal (exp_pos _).le]
  · rw [specMeasure, measurableEmbedding_sq.integral_map,
      integral_withDensity_eq_integral_toReal_smul hm ht]
    simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]
    rw [integral_countable h1]
    simpa [Measure.real] using h.tsum_eq

private instance : IsFiniteMeasure specMeasure := by
  have h1 : Summable fun m : ℕ => exp (-tanRoot m ^ 2) * (1 : ℝ) := by
    refine (summable_exp_mul one_pos).of_nonneg_of_le (fun m => by positivity) fun m => ?_
    rw [one_mul]
    gcongr
    linarith [sq_nonneg (tanRoot m)]
  have h2 := (integral_specMeasure (G := fun _ => 1) h1.hasSum).1
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 h2

/-- Rule (R5) for `law`, with `β₁² = j²`. -/
theorem spectralRule_law : SpectralRule 3 (besselZero 3 ^ 2) law := by
  intro l a ha ha0
  -- the density, by formulas that do not mention the index `m`
  set c := fun (i : Fin l) (x : ℝ) => ∫ r, a i r * sinc (√x * r) ∂radial
  set n := fun x : ℝ => ∫ r, sinc (√x * r) ^ 2 ∂radial
  set A := fun x : ℝ => (exp x / n x) • Matrix.vecMulVec (fun i => c i x) (star fun i => c i x)
  have hA (x : ℝ) (i k : Fin l) : A x i k = exp x / n x * (c i x * c k x) := by
    simp [A, Matrix.vecMulVec_apply]
  have hs (m : ℕ) : √(tanRoot m ^ 2) = tanRoot m := sqrt_sq (tanRoot_nonneg m)
  have hAm (m : ℕ) (i k : Fin l) : exp (-tanRoot m ^ 2) * A (tanRoot m ^ 2) i k =
      coeff (a i) m * coeff (a k) m / N m := by
    have h1 : n (tanRoot m ^ 2) = N m := by
      simp only [n, hs]
      rw [integral_radial]
      rfl
    have h2 (i : Fin l) : c i (tanRoot m ^ 2) = coeff (a i) m := by
      simp only [c, hs]
      rfl
    rw [hA, h1, h2, h2, ← mul_assoc, ← mul_div_assoc, ← exp_add, neg_add_cancel, exp_zero]
    ring
  have hcoeff (i : Fin l) (m : ℕ) :
      ∫ r in (0 : ℝ)..1, a i r * F m r * (3 * r ^ 2) = coeff (a i) m := by
    rw [coeff, integral_radial]
  refine ⟨specMeasure, A, inferInstance, ?_, fun i k => ?_⟩
  · rw [specMeasure, measurableEmbedding_sq.ae_map_iff]
    refine .of_forall fun m => ⟨?_, ?_⟩
    · rcases eq_or_ne m 0 with rfl | hm
      · left
        simp [tanRoot_zero]
      · right
        rw [← tanRoot_one]
        exact pow_le_pow_left₀ (tanRoot_nonneg 1)
          (strictMono_tanRoot.monotone (Nat.one_le_iff_ne_zero.2 hm)) 2
    · refine (Matrix.posSemidef_vecMulVec_self_star _).smul (div_nonneg (exp_pos _).le ?_)
      exact integral_nonneg fun r => sq_nonneg _
  · have ha' (i : Fin l) : Continuous (a i) := (ha i).choose_spec.continuous
    obtain ⟨h1, h2, h3, h4⟩ := spectral_law l a ha i k
    simp only [hcoeff] at h1 h2 h3 h4
    have k2 := integral_specMeasure (G := fun x => A x i k) (h2.congr_fun fun m => hAm m i k)
    have k3 := integral_specMeasure (G := fun x => x * A x i k) (h3.congr_fun fun m => by
      rw [mul_left_comm, hAm])
    have k1 := integral_specMeasure (G := ({0} : Set ℝ).indicator fun x => A x i k)
      (S := coeff (a i) 0 * coeff (a k) 0) (by
        have e1 := hasSum_ite_eq (0 : ℕ) (coeff (a i) 0 * coeff (a k) 0)
        refine e1.congr_fun fun m => ?_
        rcases eq_or_ne m 0 with rfl | hm
        · have e2 := hAm 0 i k
          rw [N_zero, div_one] at e2
          rw [ite_eq_left rfl, ← e2, indicator_of_mem (by simp [tanRoot_zero])]
        · have e2 : tanRoot m ^ 2 ∉ ({0} : Set ℝ) := by
            simpa using (tanRoot_pos hm).ne'
          rw [indicator_of_notMem e2, mul_zero, ite_eq_right hm])
    refine ⟨k2.1, k3.1, ?_, k2.2, k3.2, fun τ hτ => ?_⟩
    · rw [← h1, ← k1.2, integral_indicator (measurableSet_singleton 0)]
    · have k4 := integral_specMeasure (G := fun x => exp (-(τ * x)) * A x i k)
        ((h4 τ hτ).congr_fun fun m => by rw [mul_left_comm, hAm])
      rw [k4.2]
      have he : Continuous fun r => omega 3 * gaussian 3 τ r := by
        simp_rw [omega_mul_gaussian hτ]
        fun_prop
      have i1 := (integral_law_mul_mul (ha' i) (ha' k) he).1.1
      have i2 := (integral_law_mul_mul (ha' i) (ha' k) (continuous_heatSeries hτ)).1.1
      rw [← integral_const_mul]
      refine (integral_congr_ae (.of_forall fun q => ?_)).trans_le (integral_mono_ae i1 i2 ?_)
      · ring
      · filter_upwards [ae_law] with q hq
        exact mul_le_mul_of_nonneg_left (gaussian_le_heatSeries hτ (Ioo_subset_Icc_self hq.1.2.2))
          (mul_nonneg (ha0 i _ hq.1.1.1.le) (ha0 k _ hq.1.2.1.1.le))

/-- **Theorem 5.6.** The law satisfies the rules with `j²` in the place of `λ₁`. -/
theorem satisfiesRules_law : SatisfiesRules 3 (besselZero 3 ^ 2) law where
  isProbabilityMeasure := inferInstance
  symm_left := symm_left_law
  symm_right := symm_right_law
  triangle := ae_law.mono fun _ hq => hq.2
  profile := by
    refine ⟨fun r => if r < 1 then 1 else 0, ?_, ?_, map_fst_law⟩
    · intro x _ y _ hxy
      simp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hxy.trans_lt h1) h2
      · exact zero_le_one
      · exact le_rfl
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
      rw [ite_eq_left hx.2]
  laplacian_left := by
    simp only [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]
    exact laplacian_left_law
  laplacian_right := by
    simp only [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]
    exact laplacian_right_law
  positive := positive_law
  spectral := spectralRule_law

/-- **What Theorem 5.6 means**: no bound below `j²` follows from the rules. -/
theorem rules_do_not_improve {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∀ (lam : ℝ) (P : Measure (ℝ × ℝ × ℝ × ℝ)), SatisfiesRules 3 lam P →
      lam ≤ besselZero 3 ^ 2 - δ := fun h => by
  linarith [h _ _ satisfiesRules_law]

end ThreePoints
