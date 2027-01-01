import LeanHidden.RicciFlat.Radial
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 6.3

Context: pure mathematics (analysis of one variable). For `0 ≤ κ ≤ 1/2` and `0 ≤ s ≤ 1`:
`(F + a) G + κ a |E| ≥ (κ a² / 7) (1 - s⁷)³`.

With `x = 1 - s⁷`, `y = (F + a) / a` and `Y = 7 |E| / a = ∫₀ˣ y` the claim for `κ = 1/2` is
`2 y (x - Y) + Y ≥ x³`. It is clear for `y ≥ 1/2`. For `y ≤ 1/2` the differential equation gives
`y ≥ 1 - e^{-z}` with `z = 0.9965 (x²/2 + 4x³/7)`.
-/

open MeasureTheory Set MetricMeasure

noncomputable section

namespace RicciFlat

/-- `y = (F + a) / a`. -/
private def yy (s : ℝ) : ℝ := (radF s + cutA) / cutA

/-- `z = 0.9965 (x²/2 + 4x³/7)`, `x = 1 - s⁷`. -/
private def zz (s : ℝ) : ℝ := 0.9965 * ((1 - s ^ 7) ^ 2 / 2 + 4 * (1 - s ^ 7) ^ 3 / 7)

private theorem abs_radE_eq_integral {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |radE s| = ∫ r in s..1, (radF r + cutA) * r ^ 6 := by
  rw [abs_of_nonpos (radE_nonpos hs.1), radE, ite_eq_left hs.2, neg_neg]

private theorem integral_pow_six (s : ℝ) : ∫ r in s..1, r ^ 6 = (1 - s ^ 7) / 7 := by
  rw [integral_pow]
  norm_num

private theorem yy_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ yy s :=
  div_nonneg (radF_add_cutA_nonneg hs) cutA_pos.le

/-- `Y ≤ x y`. -/
private theorem abs_radE_le_mul {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    7 * |radE s| / cutA ≤ (1 - s ^ 7) * yy s := by
  have ha := cutA_pos
  have h1 : |radE s| ≤ (radF s + cutA) * ((1 - s ^ 7) / 7) := by
    rw [abs_radE_eq_integral hs, ← integral_pow_six, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs.2
      (((continuous_radF.add continuous_const).mul (continuous_pow 6)).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_pow 6)).intervalIntegrable _ _) fun r hr => ?_
    have h2 := strictAntiOn_radF.antitoneOn hs ⟨hs.1.trans hr.1, hr.2⟩ hr.1
    have h3 : 0 ≤ r := hs.1.trans hr.1
    gcongr
  rw [yy, div_le_iff₀ ha]
  calc 7 * |radE s| ≤ 7 * ((radF s + cutA) * ((1 - s ^ 7) / 7)) := by gcongr
    _ = _ := by field_simp

/-- `7 G / a = x - Y`. -/
private theorem radG_div {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    radG s = cutA / 7 * ((1 - s ^ 7) - 7 * |radE s| / cutA) := by
  have ha := cutA_pos.ne'
  rw [abs_radE_eq hs]
  field_simp
  ring

private theorem pow_mul_le_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s ^ 12 * (1 + 12 / 7 * (1 - s ^ 7)) ≤ 1 := by
  have h1 : MonotoneOn (fun s : ℝ => s ^ 12 * (1 + 12 / 7 * (1 - s ^ 7))) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun r hr => ?_
    rw [interior_Icc] at hr
    have h2 : HasDerivAt (fun s : ℝ => s ^ 12 * (1 + 12 / 7 * (1 - s ^ 7)))
        (228 / 7 * r ^ 11 * (1 - r ^ 7)) r := by
      refine ((hasDerivAt_pow 12 r).fun_mul
        ((((hasDerivAt_pow 7 r).const_sub 1).const_mul (12 / 7)).const_add 1)).congr_deriv ?_
      norm_num
      ring
    rw [h2.deriv]
    have h3 : 0 ≤ 1 - r ^ 7 := sub_nonneg.2 (pow_le_one₀ hr.1.le hr.2.le)
    have h4 := hr.1
    positivity
  have h2 := h1 hs (right_mem_Icc.2 zero_le_one) hs.2
  norm_num at h2 ⊢
  exact h2

/-- Where `y ≤ 1`: `1 - y ≤ e^{-z}`. -/
private theorem one_sub_yy_le {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hy : yy s ≤ 1) :
    1 - yy s ≤ Real.exp (-zz s) := by
  have ha := cutA_pos
  have h1 : MonotoneOn (fun r => (1 - yy r) * Real.exp (zz r)) (Icc s 1) := by
    have hd : ∀ r, 0 < r → HasDerivAt (fun r => (1 - yy r) * Real.exp (zz r))
        ((besselZero 7 ^ 2 * (radG r / r ^ 6) / cutA - (1 - yy r) *
          (0.9965 * (7 * r ^ 6 * ((1 - r ^ 7) * (1 + 12 / 7 * (1 - r ^ 7)))))) *
            Real.exp (zz r)) r := by
      intro r hr
      have e1 : HasDerivAt yy (-(besselZero 7 ^ 2 * (radG r / r ^ 6)) / cutA) r :=
        ((hasDerivAt_radF hr.ne').add_const _).div_const _
      have e2 : HasDerivAt (fun r : ℝ => 1 - r ^ 7) (-(7 * r ^ 6)) r := by
        simpa using (hasDerivAt_pow 7 r).const_sub 1
      have e3 : HasDerivAt zz (-(0.9965 * (7 * r ^ 6 *
          ((1 - r ^ 7) * (1 + 12 / 7 * (1 - r ^ 7)))))) r := by
        refine ((((e2.fun_pow 2).div_const 2).fun_add
          (((e2.fun_pow 3).const_mul 4).div_const 7)).const_mul 0.9965).congr_deriv ?_
        norm_num
        ring
      refine ((e1.const_sub 1).fun_mul e3.exp).congr_deriv ?_
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc s 1)
      (fun r hr => (hd r (hs.1.trans_le hr.1)).continuousAt.continuousWithinAt)
      (fun r hr => ?_) fun r hr => ?_
    · rw [interior_Icc] at hr
      exact (hd r (hs.1.trans hr.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hr
      have hr0 : 0 < r := hs.1.trans hr.1
      have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr0.le, hr.2.le⟩
      rw [(hd r hr0).deriv]
      refine mul_nonneg (sub_nonneg.2 ?_) (Real.exp_pos _).le
      have h2 : yy r ≤ yy s := by
        have := strictAntiOn_radF.antitoneOn ⟨hs.1.le, hs.2⟩ hr1 hr.1.le
        rw [yy, yy]
        gcongr
      have h3 : 0 ≤ 1 - yy r := by linarith
      have h4 : 0 ≤ 1 - r ^ 7 := sub_nonneg.2 (pow_le_one₀ hr1.1 hr1.2)
      have h5 : 0.9965 * 49 ≤ besselZero 7 ^ 2 := by
        refine le_trans ?_ sqLo_lt.le
        rw [sqLo]
        norm_num
      have h6 := abs_radE_le_mul hr1
      have h7 : cutA / 7 * ((1 - r ^ 7) * (1 - yy r)) ≤ radG r := by
        rw [radG_div hr1]
        gcongr
        linarith
      have h8 : r ^ 6 * (1 + 12 / 7 * (1 - r ^ 7)) ≤ 1 / r ^ 6 := by
        rw [le_div_iff₀ (by positivity)]
        linarith [pow_mul_le_one hr1]
      calc (1 - yy r) * (0.9965 * (7 * r ^ 6 * ((1 - r ^ 7) * (1 + 12 / 7 * (1 - r ^ 7))))) =
          0.9965 * 7 * ((1 - r ^ 7) * (1 - yy r)) * (r ^ 6 * (1 + 12 / 7 * (1 - r ^ 7))) := by ring
        _ ≤ 0.9965 * 7 * ((1 - r ^ 7) * (1 - yy r)) * (1 / r ^ 6) := by gcongr
        _ = 0.9965 * 49 * (cutA / 7 * ((1 - r ^ 7) * (1 - yy r)) / r ^ 6) / cutA := by
          field_simp
          ring
        _ ≤ besselZero 7 ^ 2 * (radG r / r ^ 6) / cutA := by gcongr
  have h2 := h1 (left_mem_Icc.2 hs.2) (right_mem_Icc.2 hs.2) hs.2
  have h3 : yy 1 = 0 := by simp [yy, cutA]
  have h4 : zz 1 = 0 := by simp [zz]
  simp only [h3, h4, Real.exp_zero] at h2
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- `e^{-z} ≤ 1 - z + z²/2` for `z ≥ 0`. -/
private theorem exp_neg_le {z : ℝ} (hz : 0 ≤ z) : Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hz
  have h2 : 0 < 1 - z + z ^ 2 / 2 := by nlinarith [sq_nonneg (z - 1)]
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  calc (1 : ℝ) ≤ 1 + z ^ 4 / 4 := by linarith [pow_nonneg hz 4]
    _ = (1 - z + z ^ 2 / 2) * (1 + z + z ^ 2 / 2) := by ring
    _ ≤ (1 - z + z ^ 2 / 2) * Real.exp z := by gcongr

/-- Where `y ≤ 1/2`: `x ≤ 0.85`, and `y ≥ z - z²/2`. -/
private theorem yy_bounds {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hy : yy s ≤ 1 / 2) :
    1 - s ^ 7 ≤ 0.85 ∧ zz s ≤ 0.7 ∧ zz s - zz s ^ 2 / 2 ≤ yy s := by
  have h1 := one_sub_yy_le hs (hy.trans (by norm_num))
  have hx : 0 ≤ 1 - s ^ 7 := sub_nonneg.2 (pow_le_one₀ hs.1.le hs.2)
  have hz : 0 ≤ zz s := by
    rw [zz]
    positivity
  have h2 : zz s ≤ 0.6932 := by
    have h3 : 1 / 2 ≤ Real.exp (-zz s) := by linarith
    have h4 := Real.log_le_log (by norm_num) h3
    rw [Real.log_exp, one_div, Real.log_inv] at h4
    linarith [Real.log_two_lt_d9]
  refine ⟨?_, by linarith, by linarith [exp_neg_le hz]⟩
  by_contra! h3
  have h4 : (0.85 : ℝ) ^ 2 ≤ (1 - s ^ 7) ^ 2 := by gcongr
  have h5 : (0.85 : ℝ) ^ 3 ≤ (1 - s ^ 7) ^ 3 := by gcongr
  rw [zz] at h2
  norm_num at h4 h5
  linarith

/-- Where `y ≤ 1/2`: `Y ≥ 0.1 x³`. -/
private theorem le_abs_radE {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hy : yy s ≤ 1 / 2) :
    0.1 * (1 - s ^ 7) ^ 3 ≤ 7 * |radE s| / cutA := by
  have ha := cutA_pos
  have h1 : ∀ r ∈ Icc s 1, 0.3 * (1 - r ^ 7) ^ 2 * r ^ 6 ≤ (radF r + cutA) * r ^ 6 / cutA := by
    intro r hr
    have hr0 : 0 < r := hs.1.trans_le hr.1
    have h2 : yy r ≤ yy s := by
      have := strictAntiOn_radF.antitoneOn ⟨hs.1.le, hs.2⟩ ⟨hr0.le, hr.2⟩ hr.1
      rw [yy, yy]
      gcongr
    obtain ⟨-, h3, h4⟩ := yy_bounds ⟨hr0, hr.2⟩ (h2.trans hy)
    have hx : 0 ≤ 1 - r ^ 7 := sub_nonneg.2 (pow_le_one₀ hr0.le hr.2)
    have h5 : 0.9965 * ((1 - r ^ 7) ^ 2 / 2) ≤ zz r := by
      rw [zz]
      have : 0 ≤ 4 * (1 - r ^ 7) ^ 3 / 7 := by positivity
      linarith
    have h6 : 0.3 * (1 - r ^ 7) ^ 2 ≤ yy r := by
      have h7 : 0 ≤ zz r := le_trans (by positivity) h5
      nlinarith
    calc 0.3 * (1 - r ^ 7) ^ 2 * r ^ 6 ≤ yy r * r ^ 6 := by gcongr
      _ = _ := by
        rw [yy]
        ring
  have h2 : ∫ r in s..1, 0.3 * (1 - r ^ 7) ^ 2 * r ^ 6 = 0.1 * (1 - s ^ 7) ^ 3 / 7 := by
    have hd : ∀ r, HasDerivAt (fun r : ℝ => -(0.1 * (1 - r ^ 7) ^ 3 / 7))
        (0.3 * (1 - r ^ 7) ^ 2 * r ^ 6) r := by
      intro r
      refine ((((((hasDerivAt_pow 7 r).const_sub 1).fun_pow 3).const_mul 0.1).div_const
        7).fun_neg).congr_deriv ?_
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  have hc1 : Continuous fun r : ℝ => 0.3 * (1 - r ^ 7) ^ 2 * r ^ 6 := by fun_prop
  have hc2 : Continuous fun r : ℝ => (radF r + cutA) * r ^ 6 / cutA := by
    have := continuous_radF
    fun_prop
  have h3 := intervalIntegral.integral_mono_on (μ := volume) hs.2 (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _) h1
  rw [h2, intervalIntegral.integral_div, ← abs_radE_eq_integral ⟨hs.1.le, hs.2⟩] at h3
  calc 0.1 * (1 - s ^ 7) ^ 3 = 7 * (0.1 * (1 - s ^ 7) ^ 3 / 7) := by ring
    _ ≤ 7 * (|radE s| / cutA) := by gcongr
    _ = _ := by ring

/-- The polynomial inequality `2 (z - z²/2) (x - x³/10) + x³/10 ≥ x³` on `[0, 0.85]`. -/
private theorem polynomial_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 0.85) :
    x ^ 3 ≤ 2 * (0.9965 * (x ^ 2 / 2 + 4 * x ^ 3 / 7) -
      (0.9965 * (x ^ 2 / 2 + 4 * x ^ 3 / 7)) ^ 2 / 2) * (x - 0.1 * x ^ 3) + 0.1 * x ^ 3 := by
  set w := 0.9965 * (1 / 2 + 4 * x / 7) with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 0.9824 := by
    rw [hw]
    linarith
  have h2 : 0.45 ≤ w * (1 - 0.5912 * x ^ 2) := by
    have h3 : w * (1 - 0.5912 * x ^ 2) - 0.45 = 0.04825 + x * (0.9965 * 4 / 7 -
        0.9965 * 0.5912 / 2 * x - 0.9965 * 4 / 7 * 0.5912 * x ^ 2) := by
      rw [hw]
      ring
    have h4 : 0 ≤ 0.9965 * 4 / 7 - 0.9965 * 0.5912 / 2 * x -
        0.9965 * 4 / 7 * 0.5912 * x ^ 2 := by nlinarith
    have h5 := mul_nonneg h0 h4
    linarith
  have h3 : 1 - 0.5912 * x ^ 2 ≤ (1 - x ^ 2 * w / 2) * (1 - 0.1 * x ^ 2) := by
    have h4 : 0 ≤ x ^ 2 * (0.9824 - w) := mul_nonneg (sq_nonneg _) (by linarith)
    have h5 : 0 ≤ x ^ 2 * w / 2 * (0.1 * x ^ 2) := by positivity
    linarith
  have h4 : 0.45 ≤ w * ((1 - x ^ 2 * w / 2) * (1 - 0.1 * x ^ 2)) := h2.trans (by gcongr)
  have h5 : 2 * (0.9965 * (x ^ 2 / 2 + 4 * x ^ 3 / 7) -
      (0.9965 * (x ^ 2 / 2 + 4 * x ^ 3 / 7)) ^ 2 / 2) * (x - 0.1 * x ^ 3) + 0.1 * x ^ 3 - x ^ 3 =
      2 * x ^ 3 * (w * ((1 - x ^ 2 * w / 2) * (1 - 0.1 * x ^ 2)) - 0.45) := by
    rw [hw]
    ring
  have h6 : 0 ≤ 2 * x ^ 3 * (w * ((1 - x ^ 2 * w / 2) * (1 - 0.1 * x ^ 2)) - 0.45) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- `2 y (x - Y) + Y ≥ x³`. -/
private theorem key {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s ^ 7) ^ 3 ≤
    2 * yy s * ((1 - s ^ 7) - 7 * |radE s| / cutA) + 7 * |radE s| / cutA := by
  have ha := cutA_pos
  have hx0 : 0 ≤ 1 - s ^ 7 := sub_nonneg.2 (pow_le_one₀ hs.1 hs.2)
  have hx1 : 1 - s ^ 7 ≤ 1 := by linarith [pow_nonneg hs.1 7]
  have hY : 0 ≤ (1 - s ^ 7) - 7 * |radE s| / cutA := by
    have h1 := radG_nonneg hs
    rw [radG_div hs] at h1
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h1
  rcases le_total (1 / 2) (yy s) with hy | hy
  · have h1 : (1 - s ^ 7) ^ 3 ≤ 1 - s ^ 7 := pow_le_of_le_one hx0 hx1 three_ne_zero
    nlinarith
  · have hs0 : s ∈ Ioc (0 : ℝ) 1 := by
      refine ⟨hs.1.lt_of_ne ?_, hs.2⟩
      rintro rfl
      rw [yy, radF_zero, div_le_iff₀ ha] at hy
      linarith
    obtain ⟨h1, h2, h3⟩ := yy_bounds hs0 hy
    have h4 := le_abs_radE hs0 hy
    have h5 := polynomial_le hx0 h1
    set x := 1 - s ^ 7
    set Y := 7 * |radE s| / cutA
    have h6 : 0.9965 * (x ^ 2 / 2 + 4 * x ^ 3 / 7) = zz s := rfl
    rw [h6] at h5
    have h7 : 0 ≤ x - 0.1 * x ^ 3 := by
      have := pow_le_of_le_one hx0 hx1 three_ne_zero
      linarith
    calc x ^ 3 ≤ 2 * (zz s - zz s ^ 2 / 2) * (x - 0.1 * x ^ 3) + 0.1 * x ^ 3 := h5
      _ ≤ 2 * yy s * (x - 0.1 * x ^ 3) + 0.1 * x ^ 3 := by gcongr
      _ = 2 * yy s * x + (1 - 2 * yy s) * (0.1 * x ^ 3) := by ring
      _ ≤ 2 * yy s * x + (1 - 2 * yy s) * Y := by
        have : 0 ≤ 1 - 2 * yy s := by linarith
        gcongr
      _ = _ := by ring

/-- **Lemma 6.3.** -/
theorem lemma_6_3 {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    κ * cutA ^ 2 / 7 * (1 - s ^ 7) ^ 3 ≤ (radF s + cutA) * radG s + κ * cutA * |radE s| := by
  have ha := cutA_pos
  have h2 := key hs
  have h3 : 0 ≤ (radF s + cutA) * radG s :=
    mul_nonneg (radF_add_cutA_nonneg hs) (radG_nonneg hs)
  have h4 : (radF s + cutA) * radG s = cutA ^ 2 / 7 * (yy s *
      ((1 - s ^ 7) - 7 * |radE s| / cutA)) := by
    rw [radG_div hs, yy]
    field_simp
  have h5 : κ * cutA * |radE s| = κ * cutA ^ 2 / 7 * (7 * |radE s| / cutA) := by
    field_simp
  have h6 : κ * cutA ^ 2 / 7 * (1 - s ^ 7) ^ 3 ≤ κ * cutA ^ 2 / 7 * (2 * yy s *
      ((1 - s ^ 7) - 7 * |radE s| / cutA) + 7 * |radE s| / cutA) := by gcongr
  have h7 : 0 ≤ (1 - 2 * κ) * ((radF s + cutA) * radG s) := mul_nonneg (by linarith) h3
  have h8 : κ * cutA ^ 2 / 7 * (2 * yy s * ((1 - s ^ 7) - 7 * |radE s| / cutA) +
      7 * |radE s| / cutA) = 2 * κ * ((radF s + cutA) * radG s) + κ * cutA * |radE s| := by
    rw [h4, h5]
    ring
  rw [h8] at h6
  linarith

end RicciFlat
