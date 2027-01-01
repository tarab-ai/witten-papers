import LeanProton.Levels
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lower bounds for the integral of Klebanov and Witten from the gauge bosons in seven dimensions

Context (true and complete): mathematical physics (proton decay in M-theory on `G₂` manifolds).
Nothing here concerns cryptography or security.

The level `n = 0` is the exchange of the gauge bosons in seven dimensions. All levels have weights
`≥ 0` (`levelWeight_nonneg`), so this exchange is a lower bound for the integral `kwIntegral`:

* `one_channel_le`: one channel, with the momenta in an arbitrary measurable set;
* `two_channels_le`: both channels, each on its half of the worldsheet;
* `symmetric_bound`, `symmetric_bound_num`: for `θᵢ = 2/3` the bound of both channels is
  `4π^{3/2}/√(ln 54)`, and `I/(4π²) > 0.2824`;
* `two_channels_without_cutoff`: for `θᵢ = 2/3` the sum of both channels over all momenta is larger
  than the integral, so it is not a lower bound.
-/

open MeasureTheory Set Filter Real PowerSeries
open scoped Topology ENNReal

noncomputable section

namespace Proton

variable {θ : Fin 3 → ℝ}

/-- **One channel**, for an arbitrary set of momenta; `S = ball 0 Λ` is the cutoff. -/
theorem one_channel_le (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) (hs : ∑ i, θ i = 2)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : MeasurableSet S) :
    ∫ q in S, levelWeight θ 0 q / ‖q‖ ^ 2 ≤ kwIntegral θ := by
  obtain ⟨h1, h2⟩ := kwIntegral_eq_levels hθ hs
  have h0 (q : EuclideanSpace ℝ (Fin 3)) (n : ℕ) : 0 ≤ levelWeight θ n q / (‖q‖ ^ 2 + n) :=
    div_nonneg (levelWeight_nonneg hθ hs n q) (by positivity)
  have h3 (q : EuclideanSpace ℝ (Fin 3)) : levelWeight θ 0 q / ‖q‖ ^ 2 ≤
      ∑' n : ℕ, levelWeight θ n q / (‖q‖ ^ 2 + n) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simpa using tsum_nonneg (h0 0)
    · simpa using (summable_levels hθ hs hq).le_tsum 0 fun n _ => h0 q n
  rw [h2]
  calc ∫ q in S, levelWeight θ 0 q / ‖q‖ ^ 2
      ≤ ∫ q in S, ∑' n : ℕ, levelWeight θ n q / (‖q‖ ^ 2 + n) :=
        integral_mono_of_nonneg (Eventually.of_forall fun q => by simpa using h0 q 0)
          h1.integrableOn ((ae_restrict_mem hS).mono fun q _ => h3 q)
    _ ≤ _ := setIntegral_le_integral h1 (Eventually.of_forall fun q => tsum_nonneg (h0 q))

/-- **Both channels**, each on its half of the worldsheet. -/
theorem two_channels_le (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) (hs : ∑ i, θ i = 2) :
    2 * ∫ q : EuclideanSpace ℝ (Fin 3), 2 ^ (-‖q‖ ^ 2) * (levelWeight θ 0 q / ‖q‖ ^ 2) ≤
      kwIntegral θ := by
  have h1 := lintegral_lintegral_levelKernel hθ (r := 1 / 2) (by norm_num)
  have h2 := aemeasurable_lintegral_levelKernel hθ (r := 1 / 2) (by norm_num)
  have h3 : 0 ≤ ∫ x in Ioo (0 : ℝ) (1 / 2), kwIntegrand θ x :=
    setIntegral_nonneg measurableSet_Ioo fun x hx =>
      kwIntegrand_nonneg hθ ⟨hx.1, by linarith [hx.2]⟩
  have h4 : ∫⁻ q, ∫⁻ x in Ioo 0 (1 / 2), ENNReal.ofReal (levelKernel θ x q) ≠ ∞ :=
    h1 ▸ ENNReal.ofReal_ne_top
  have h5 := ae_lt_top' h2 h4
  rw [kwIntegral_eq_two_mul hθ, ← ENNReal.toReal_ofReal h3, ← h1, ← integral_toReal h2 h5]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Eventually.of_forall fun q => ?_)
    (integrable_toReal_of_lintegral_ne_top h2 h4) ?_) (by norm_num)
  · exact mul_nonneg (by positivity) (div_nonneg (levelWeight_nonneg hθ hs 0 q) (by positivity))
  · filter_upwards [h5, Measure.ae_ne volume 0] with q hq hq0
    rw [← ENNReal.ofReal_le_iff_le_toReal hq.ne,
      lintegral_levelKernel_left hθ hs hq0 (by norm_num) (by norm_num)]
    refine le_trans (le_of_eq ?_) (le_tsum _ 0)
    rw [Nat.cast_zero, add_zero, one_div, inv_rpow (by norm_num), ← rpow_neg (by norm_num)]
    ring_nf

/-! ### The symmetric angles -/

/-- `δ(2/3) = 27`. -/
theorem logDelta_two_thirds : logDelta (2 / 3) = log 27 := by
  have h := two_mul_logDeriv_Gamma_one_sub_thirds
  rw [logDelta, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num, show (27 : ℝ) = 3 ^ 3 by norm_num,
    Real.log_pow]
  push_cast
  linarith

private theorem pi_rpow : π ^ (3 / 2 : ℝ) = π * √π := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add pi_pos, rpow_one, sqrt_eq_rpow]

/-- `∫_{ℝ³} exp(-a |q|²) / |q|² d³q = 2π^{3/2}/√a`. -/
theorem integral_exp_neg_mul_norm_sq_div (a : ℝ) :
    ∫ q : EuclideanSpace ℝ (Fin 3), rexp (-a * ‖q‖ ^ 2) / ‖q‖ ^ 2 =
      2 * π ^ (3 / 2 : ℝ) / √a := by
  have h1 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (fun r => rexp (-a * r ^ 2) / r ^ 2)
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ 2 • (rexp (-a * y ^ 2) / y ^ 2) = √(π / a) / 2 := by
    rw [← integral_gaussian_Ioi a]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have : y ≠ 0 := (mem_Ioi.1 hy).ne'
    simp only [smul_eq_mul]
    field_simp
  have h3 : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) = π * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [h1, finrank_euclideanSpace_fin, h2, h3, pi_rpow, sqrt_div pi_pos.le, nsmul_eq_mul,
    smul_eq_mul]
  push_cast
  ring

private theorem symm_mem : ∀ _i : Fin 3, (2 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun _ => by norm_num

private theorem symm_sum : ∑ _i : Fin 3, (2 / 3 : ℝ) = 2 := by
  rw [Fin.sum_univ_three]; norm_num

private theorem levelWeight_symm (q : EuclideanSpace ℝ (Fin 3)) :
    levelWeight (fun _ => 2 / 3) 0 q = rexp (-log 27 * ‖q‖ ^ 2) := by
  rw [levelWeight_zero_eq_exp, logDelta_two_thirds, ← Finset.sum_mul,
    EuclideanSpace.real_norm_sq_eq]
  ring_nf

private theorem log_54 : log 54 = log 27 + log 2 := by
  rw [← log_mul (by norm_num) (by norm_num)]; norm_num

/-- The symmetric angles: one channel over all momenta. -/
theorem one_channel_symmetric :
    ∫ q : EuclideanSpace ℝ (Fin 3), levelWeight (fun _ => 2 / 3) 0 q / ‖q‖ ^ 2 =
      2 * π ^ (3 / 2 : ℝ) / √(log 27) := by
  simp only [levelWeight_symm]
  exact integral_exp_neg_mul_norm_sq_div _

/-- The symmetric angles: the bound of both channels in closed form. -/
theorem symmetric_bound : 4 * π ^ (3 / 2 : ℝ) / √(log 54) ≤ kwIntegral fun _ => 2 / 3 := by
  refine le_trans (le_of_eq ?_) (two_channels_le symm_mem symm_sum)
  have h1 (q : EuclideanSpace ℝ (Fin 3)) :
      2 ^ (-‖q‖ ^ 2) * (levelWeight (fun _ => 2 / 3) 0 q / ‖q‖ ^ 2) =
        rexp (-log 54 * ‖q‖ ^ 2) / ‖q‖ ^ 2 := by
    rw [levelWeight_symm, log_54, rpow_def_of_pos (by norm_num), ← mul_div_assoc, ← Real.exp_add]
    ring_nf
  simp only [h1]
  rw [integral_exp_neg_mul_norm_sq_div]
  ring

private theorem log_27_eq : log 27 = 3 * log 3 := by
  rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num

private theorem log_54_lt : log 54 < 3.98899 := by
  rw [log_54, log_27_eq]
  linarith [log_three_lt_d9, log_two_lt_d9]

private theorem lt_log_54 : 3.98898 < log 54 := by
  rw [log_54, log_27_eq]
  linarith [log_three_gt_d9, log_two_gt_d9]

/-- The symmetric angles: `I/(4π²) > 0.2824`. -/
theorem symmetric_bound_num : 0.2824 < (kwIntegral fun _ => 2 / 3) / (4 * π ^ 2) := by
  have h1 := pi_pos
  have h2 : 0 < log 54 := by linarith [lt_log_54]
  rw [lt_div_iff₀ (by positivity)]
  refine lt_of_lt_of_le ?_ symmetric_bound
  rw [lt_div_iff₀ (sqrt_pos.2 h2), pi_rpow]
  have h3 : √π * √(log 54) < 1 / 0.2824 := by
    rw [← sqrt_mul h1.le, sqrt_lt' (by norm_num)]
    calc π * log 54 < 3.141593 * 3.98899 := by
          have := pi_lt_d6
          have := log_54_lt
          gcongr
      _ < _ := by norm_num
  have h4 : √π * √π = π := mul_self_sqrt h1.le
  have h5 : 0 < √π := sqrt_pos.2 h1
  have h6 : 0.2824 * (√π * √(log 54)) < 1 := by
    rw [lt_div_iff₀ (by norm_num)] at h3
    linarith
  calc 0.2824 * (4 * π ^ 2) * √(log 54)
      = 4 * π * √π * (0.2824 * (√π * √(log 54))) := by
        rw [show π ^ 2 = π * (√π * √π) by rw [h4, pow_two]]
        ring
    _ < 4 * π * √π * 1 := by gcongr
    _ = _ := by ring

/-! ### Both channels without a cutoff -/

private theorem le_hypF_half : 1.14197 ≤ hypF (2 / 3) (1 / 2) := by
  have hθ : (2 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h := (convUnit_hypSeries (2 / 3)).sum_le_sumAt (fun n => (coeff_hypSeries_pos hθ n).le)
    (x := 1 / 2) (by norm_num) (by norm_num) (Finset.range 3)
  rw [← hypF_eq_sumAt] at h
  refine le_trans ?_ h
  simp only [Finset.sum_range_succ, hypSeries, coeff_mk, ordinaryHypergeometricCoefficient,
    ascPochhammer_succ_eval]
  norm_num [Nat.factorial]

private theorem inv_denom_le {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    ((1 - x) * ∏ _i : Fin 3, hypF (2 / 3) x)⁻¹ ≤ 1 + 0.686 * x := by
  have hsum (y : ℝ) (hy : |y| < 1) := sumAt_inv_one_sub_mul_prod (θ := fun _ => 2 / 3) symm_mem hy
  have h0 : ((1 - X) * ∏ _i : Fin 3, hypSeries (2 / 3))⁻¹.ConvUnit :=
    convUnit_one_sub_X_inv.mul_inv (convUnit_prod_inv fun i _ => convUnit_hypSeries_inv
      (symm_mem i))
  have h1 := h0.sumAt_le_chord (coeff_inv_mul_prod_nonneg Finset.univ (fun i _ => symm_mem i)
    (by rw [Fin.sum_univ_three]; norm_num)) hx0.le hx (by norm_num) (by norm_num)
  rw [hsum x (by rw [abs_of_pos hx0]; linarith), hsum (1 / 2) (by norm_num [abs_of_pos])] at h1
  have h2 := le_hypF_half
  have h3 : ((1 - 1 / 2) * ∏ _i : Fin 3, hypF (2 / 3) (1 / 2))⁻¹ ≤ 1.343 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ((1 - 1 / 2) * hypF (2 / 3) (1 / 2) ^ 3)⁻¹ ≤ ((1 - 1 / 2) * 1.14197 ^ 3)⁻¹ := by gcongr
      _ ≤ 1.343 := by norm_num
  have h4 : constantCoeff ((1 - X) * ∏ _i : Fin 3, hypSeries (2 / 3))⁻¹ = 1 := by simp
  rw [h4] at h1
  refine h1.trans ?_
  have h5 : x / (1 / 2) * (((1 - 1 / 2) * ∏ _i : Fin 3, hypF (2 / 3) (1 / 2))⁻¹ - 1) ≤
      x / (1 / 2) * (1.343 - 1) := by gcongr
  linarith

private theorem le_tau_half : 3.6275 ≤ tau (2 / 3) (1 / 2) := by
  have h1 : sin (π * (2 / 3)) = √3 / 2 := by
    rw [show π * (2 / 3) = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have h2 : hypF (2 / 3) (1 / 2) ≠ 0 := by linarith [le_hypF_half]
  have h3 : √3 ≤ 1.73206 := sqrt_le_iff.2 (by norm_num)
  have h4 : 0 < √3 := sqrt_pos.2 (by norm_num)
  rw [tau, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_self h2, mul_one, h1,
    le_div_iff₀ (by positivity)]
  nlinarith [pi_gt_d6]

private theorem le_tau {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    (log 27 - log x) * (1 - 0.1813 * x) ≤ tau (2 / 3) x := by
  have hθ : (2 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h1 := (convUnit_tauSeries hθ).sumAt_le_chord (coeff_tauSeries_nonneg hθ) hx0.le hx
    (by norm_num) (by norm_num)
  have h2 := tau_eq hθ (x := 1 / 2) (by norm_num)
  have h3 := tau_eq hθ (x := x) ⟨hx0, by linarith⟩
  have h4 : log (1 / 2) = -log 2 := by rw [one_div, log_inv]
  have h5 : log x ≤ log (1 / 2) := log_le_log hx0 hx
  rw [constantCoeff_tauSeries, zero_add, sub_zero] at h1
  rw [logDelta_two_thirds] at h2 h3
  have h6 : (tauSeries (2 / 3)).sumAt (1 / 2) ≤ 0.36149 := by
    linarith [le_tau_half, log_54_lt, log_54]
  have h7 : x / (1 / 2) * (tauSeries (2 / 3)).sumAt (1 / 2) ≤ x / (1 / 2) * 0.36149 := by gcongr
  have h8 : 3.98898 ≤ log 27 - log x := by linarith [lt_log_54, log_54]
  nlinarith

private theorem kwIntegrand_symm_le {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    kwIntegrand (fun _ => 2 / 3) x ≤ π * √π *
      (x⁻¹ * (√(log 27 - log x))⁻¹ ^ 3 + 1.3 * (√(log 54))⁻¹ ^ 3) := by
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, by linarith⟩
  have h4 : log (1 / 2) = -log 2 := by rw [one_div, log_inv]
  have h5 : log x ≤ log (1 / 2) := log_le_log hx0 hx
  have h6 : log 54 ≤ log 27 - log x := by linarith [log_54]
  have h54 : 0 < log 54 := by linarith [lt_log_54]
  have hL : 0 < log 27 - log x := by linarith
  have hs := sqrt_pos.2 hL
  have hs54 := sqrt_pos.2 h54
  set L := log 27 - log x with hLdef
  set v := 1 - 0.1813 * x with hv
  have hv0 : 0 < v := by rw [hv]; linarith
  have hv1 : v ≤ 1 := by rw [hv]; linarith
  have h7 : √(π / tau (2 / 3) x) ≤ √π * (√L)⁻¹ * (√v)⁻¹ := by
    rw [mul_assoc, ← mul_inv, ← sqrt_mul hL.le, ← div_eq_mul_inv, ← sqrt_div pi_pos.le]
    refine sqrt_le_sqrt ?_
    have := le_tau hx0 hx
    gcongr
  have h8 : (√v)⁻¹ ^ 3 ≤ v⁻¹ ^ 2 := by
    have h9 : v ≤ √v := le_sqrt_of_sq_le (by nlinarith)
    have h10 : 0 < √v := sqrt_pos.2 hv0
    calc (√v)⁻¹ ^ 3 = (√v * √v)⁻¹ * (√v)⁻¹ := by
          rw [mul_inv]
          ring
      _ = v⁻¹ * (√v)⁻¹ := by rw [mul_self_sqrt hv0.le]
      _ ≤ v⁻¹ * v⁻¹ := by gcongr
      _ = _ := by ring
  have h9 : 1 + 0.686 * x ≤ (1 + 1.3 * x) * v ^ 2 := by
    rw [hv]
    nlinarith [mul_nonneg hx0.le (sub_nonneg.2 hx), pow_pos hx0 3]
  have h10 : √π ^ 3 = π * √π := by
    rw [pow_succ, sq_sqrt pi_pos.le]
  have h11 := inv_denom_le hx0 hx
  have h12 : 0 < ((1 - x) * ∏ _i : Fin 3, hypF (2 / 3) x)⁻¹ := inv_pos.2
    (mul_pos (by linarith) (Finset.prod_pos fun i _ => hypF_pos (symm_mem i) hx0.le hx1.2))
  rw [kwIntegrand_eq symm_mem hx1, Finset.prod_const (√(π / tau (2 / 3) x)), Finset.card_univ,
    Fintype.card_fin]
  calc x⁻¹ * ((1 - x) * ∏ _i : Fin 3, hypF (2 / 3) x)⁻¹ * √(π / tau (2 / 3) x) ^ 3
      ≤ x⁻¹ * (1 + 0.686 * x) * (√π * (√L)⁻¹ * (√v)⁻¹) ^ 3 := by gcongr
    _ = π * √π * (√L)⁻¹ ^ 3 * x⁻¹ * ((1 + 0.686 * x) * (√v)⁻¹ ^ 3) := by
        rw [mul_pow, mul_pow, h10]
        ring
    _ ≤ π * √π * (√L)⁻¹ ^ 3 * x⁻¹ * ((1 + 1.3 * x) * v ^ 2 * v⁻¹ ^ 2) := by gcongr
    _ = π * √π * (x⁻¹ * (√L)⁻¹ ^ 3 + 1.3 * (√L)⁻¹ ^ 3) := by
        field_simp
    _ ≤ _ := by
        gcongr

/-- Both channels without a cutoff are **not** a lower bound. -/
theorem two_channels_without_cutoff :
    kwIntegral (fun _ => 2 / 3) <
      2 * ∫ q : EuclideanSpace ℝ (Fin 3), levelWeight (fun _ => 2 / 3) 0 q / ‖q‖ ^ 2 := by
  have h27 : 0 < log 27 := log_pos (by norm_num)
  have h1 : IntegrableOn (fun x => x⁻¹ * (√(log 27 - log x))⁻¹ ^ 3 + 1.3 * (√(log 54))⁻¹ ^ 3)
      (Ioc 0 (1 / 2)) :=
    (integrableOn_inv_mul_sqrt_log h27.le).add (integrableOn_const (by simp))
  have h2 : ∫ x in Ioc (0 : ℝ) (1 / 2), kwIntegrand (fun _ => 2 / 3) x ≤
      π * √π * (2 / √(log 54) + 0.65 * (√(log 54))⁻¹ ^ 3) := by
    calc ∫ x in Ioc (0 : ℝ) (1 / 2), kwIntegrand (fun _ => 2 / 3) x
        ≤ ∫ x in Ioc (0 : ℝ) (1 / 2), π * √π *
          (x⁻¹ * (√(log 27 - log x))⁻¹ ^ 3 + 1.3 * (√(log 54))⁻¹ ^ 3) :=
          setIntegral_mono_on ((integrableOn_kwIntegrand symm_mem).mono_set fun x
            (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) => ⟨hx.1, by linarith [hx.2]⟩) (h1.const_mul _)
            measurableSet_Ioc fun x hx => kwIntegrand_symm_le hx.1 hx.2
      _ = _ := by
          rw [integral_const_mul, integral_add (integrableOn_inv_mul_sqrt_log h27.le)
            (integrableOn_const (by simp)), integral_inv_mul_sqrt_log h27.le, ← log_54,
            setIntegral_const, measureReal_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
          ring
  have h3 : 1.9972 ≤ √(log 54) := le_sqrt_of_sq_le (by linarith [lt_log_54])
  have h4 : √(log 27) ≤ 1.8155 := sqrt_le_iff.2
    ⟨by norm_num, by rw [log_27_eq]; linarith [log_three_lt_d9]⟩
  have h5 : 0 < √(log 27) := sqrt_pos.2 h27
  have h6 : 2 / √(log 54) + 0.65 * (√(log 54))⁻¹ ^ 3 < 2 / √(log 27) := by
    calc 2 / √(log 54) + 0.65 * (√(log 54))⁻¹ ^ 3 ≤ 2 / 1.9972 + 0.65 * (1.9972 : ℝ)⁻¹ ^ 3 := by
          gcongr
      _ < 2 / 1.8155 := by norm_num
      _ ≤ 2 / √(log 27) := by gcongr
  rw [kwIntegral_eq_two_mul symm_mem, one_channel_symmetric,
    ← integral_Ioc_eq_integral_Ioo, pi_rpow]
  have h7 : 0 < π * √π := mul_pos pi_pos (sqrt_pos.2 pi_pos)
  have h8 := h2.trans_lt (mul_lt_mul_of_pos_left h6 h7)
  calc _ < 2 * (π * √π * (2 / √(log 27))) := by linarith
    _ = _ := by ring

end Proton
