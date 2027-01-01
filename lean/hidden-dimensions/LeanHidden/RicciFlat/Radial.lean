import LeanHidden.RicciFlat.Numbers
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The radial functions of Section 6

Context: pure mathematics (spectral geometry). `F(s) = ₀F₁(; 7/2; -j² s²/4)` is the radial
eigenfunction of the unit ball of `ℝ⁷`, `G(s) = ∫₀ˢ F r⁶ dr = -s⁶ F'(s) / j²`, `a = -F(1)`, and
`E(s) = -∫_s^1 (F + a) r⁶ dr` for `s ≤ 1`.
-/

open MeasureTheory Set MetricMeasure

noncomputable section

namespace RicciFlat

/-- The eigenfunction `F` of (2.3) for `n = 7`, `R = 1`: `F(s) = ₀F₁(; 7/2; -j² s²/4)`. -/
def radF (s : ℝ) : ℝ := hyp (7 / 2) ((besselZero 7 * s) ^ 2)

/-- `G(s) = ∫₀ˢ F r⁶ dr`. -/
def radG (s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, radF r * r ^ 6

/-- `a = -F(1)`. -/
def cutA : ℝ := -radF 1

/-- `E(s) = -∫_s^1 (F + a) r⁶ dr` for `s ≤ 1`, and `0` beyond. -/
def radE (s : ℝ) : ℝ := if s ≤ 1 then -∫ r in s..1, (radF r + cutA) * r ^ 6 else 0

theorem besselZero_seven_pos : 0 < besselZero 7 := besselZero_pos (by norm_num)

theorem hasDerivAt_radF' (s : ℝ) :
    HasDerivAt radF (-(besselZero 7 ^ 2 * (s / 7 * hyp (9 / 2) ((besselZero 7 * s) ^ 2)))) s := by
  have h1 : HasDerivAt (fun s => (besselZero 7 * s) ^ 2) (2 * besselZero 7 ^ 2 * s) s := by
    refine ((((hasDerivAt_id s).const_mul (besselZero 7)).fun_pow 2)).congr_deriv ?_
    norm_num
    ring
  refine ((hasDerivAt_hyp (c := 7 / 2) (by norm_num) _).comp s h1).congr_deriv ?_
  norm_num
  ring

theorem continuous_radF : Continuous radF :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_radF' s).continuousAt

theorem hasDerivAt_radG (s : ℝ) : HasDerivAt radG (radF s * s ^ 6) s :=
  ((continuous_radF.mul (continuous_pow 6)).integral_hasStrictDerivAt 0 s).hasDerivAt

theorem continuous_radG : Continuous radG :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_radG s).continuousAt

/-- `G(s) = s⁷/7 · ₀F₁(; 9/2; -j² s²/4)`. -/
theorem radG_eq (s : ℝ) : radG s = s ^ 7 / 7 * hyp (9 / 2) ((besselZero 7 * s) ^ 2) := by
  have h1 : ∀ s, HasDerivAt (fun s => s ^ 7 / 7 * hyp (9 / 2) ((besselZero 7 * s) ^ 2))
      (radF s * s ^ 6) s := by
    intro s
    have h2 : HasDerivAt (fun s => (besselZero 7 * s) ^ 2) (2 * besselZero 7 ^ 2 * s) s := by
      refine ((((hasDerivAt_id s).const_mul (besselZero 7)).fun_pow 2)).congr_deriv ?_
      norm_num
      ring
    have h3 := (hasDerivAt_hyp (c := 9 / 2) (by norm_num) ((besselZero 7 * s) ^ 2)).comp s h2
    refine (((hasDerivAt_pow 7 s).div_const 7).fun_mul h3).congr_deriv ?_
    have h4 := hyp_eq_sub (c := 7 / 2) (by norm_num) ((besselZero 7 * s) ^ 2)
    norm_num at h4 ⊢
    rw [radF, h4]
    ring
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun s _ => h1 s) ((continuous_radF.mul (continuous_pow 6)).intervalIntegrable _ _)
  rw [radG, h2]
  norm_num

@[simp]
theorem radF_zero : radF 0 = 1 := by simp [radF]

@[simp]
theorem radG_zero : radG 0 = 0 := by simp [radG]

@[simp]
theorem radG_one : radG 1 = 0 := by
  rw [radG_eq, mul_one, hyp_nine_besselZero, mul_zero]

/-- `s⁶ F'(s) = -j² G(s)`. -/
theorem hasDerivAt_radF {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt radF (-(besselZero 7 ^ 2 * (radG s / s ^ 6))) s := by
  refine (hasDerivAt_radF' s).congr_deriv ?_
  rw [radG_eq]
  field_simp

/-- `F'(1) = 0`. -/
theorem hasDerivAt_radF_one : HasDerivAt radF 0 1 := by
  simpa using hasDerivAt_radF one_ne_zero

theorem sq_mul_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (besselZero 7 * s) ^ 2 ∈ Icc 0 (besselZero 7 ^ 2) := by
  have h1 := besselZero_seven_pos
  refine ⟨by positivity, ?_⟩
  have h2 : besselZero 7 * s ≤ besselZero 7 := mul_le_of_le_one_right h1.le hs.2
  exact pow_le_pow_left₀ (mul_nonneg h1.le hs.1) h2 2

/-- `F` falls on `[0, 1]`. -/
theorem strictAntiOn_radF : StrictAntiOn radF (Icc 0 1) := by
  intro r hr s hs hrs
  have h1 := besselZero_seven_pos
  refine strictAntiOn_hyp_seven (sq_mul_mem hr) (sq_mul_mem hs) ?_
  exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hrs h1) (mul_nonneg h1.le hr.1) two_ne_zero

/-- `F + a ≥ 0` on `[0, 1]`. -/
theorem radF_add_cutA_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ radF s + cutA := by
  have := strictAntiOn_radF.antitoneOn hs (right_mem_Icc.2 zero_le_one) hs.2
  rw [cutA]
  linarith

theorem radF_add_cutA_pos {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : 0 < radF s + cutA := by
  have := strictAntiOn_radF ⟨hs.1, hs.2.le⟩ (right_mem_Icc.2 zero_le_one) hs.2
  rw [cutA]
  linarith

/-- `G > 0` on `(0, 1)`. -/
theorem radG_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < radG s := by
  have h1 := besselZero_seven_pos
  have h2 : (besselZero 7 * s) ^ 2 < besselZero 7 ^ 2 :=
    pow_lt_pow_left₀ (mul_lt_of_lt_one_right h1 hs.2) (mul_nonneg h1.le hs.1.le) two_ne_zero
  have h3 := hyp_nine_pos (sq_nonneg _) h2
  have h4 := hs.1
  rw [radG_eq]
  positivity

theorem radG_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ radG s := by
  rcases hs.1.eq_or_lt with rfl | h0
  · simp
  rcases hs.2.eq_or_lt with rfl | h1
  · simp
  · exact (radG_pos ⟨h0, h1⟩).le

/-- `a = j²/63 · ₀F₁(; 11/2; -j²/4)`. -/
theorem cutA_eq : cutA = besselZero 7 ^ 2 / 63 * hyp (11 / 2) (besselZero 7 ^ 2) := by
  have h := hyp_eq_sub (c := 7 / 2) (by norm_num) (besselZero 7 ^ 2)
  norm_num at h
  rw [hyp_nine_besselZero] at h
  rw [cutA, radF, mul_one, h]
  ring

theorem cutA_pos : 0 < cutA := by
  have h1 := besselZero_seven_pos
  have h2 := hyp_pos (k := 0) (by norm_num) (u := besselZero 7 ^ 2) ⟨by positivity, sq_lt_49.le⟩
  norm_num at h2
  rw [cutA_eq]
  positivity

/-- `E(s) = G(s) - a (1 - s⁷) / 7` for `s ≤ 1`. -/
theorem radE_eq {s : ℝ} (hs : s ≤ 1) : radE s = radG s - cutA * (1 - s ^ 7) / 7 := by
  have h1 : ∫ r in s..1, (radF r + cutA) * r ^ 6 =
      (radG 1 + cutA * 1 ^ 7 / 7) - (radG s + cutA * s ^ 7 / 7) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => radG r + cutA * r ^ 7 / 7) (fun r _ => ?_)
      (((continuous_radF.add continuous_const).mul (continuous_pow 6)).intervalIntegrable _ _)
    refine ((hasDerivAt_radG r).fun_add
      (((hasDerivAt_pow 7 r).const_mul cutA).div_const 7)).congr_deriv ?_
    norm_num
    ring
  rw [radE, ite_eq_left hs, h1, radG_one]
  ring

theorem radE_of_one_le {s : ℝ} (hs : 1 ≤ s) : radE s = 0 := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [radE_eq le_rfl]
    simp
  · rw [radE, ite_eq_right (not_le.2 hs)]

theorem radE_nonpos {s : ℝ} (hs : 0 ≤ s) : radE s ≤ 0 := by
  rcases le_total s 1 with h | h
  · rw [radE, ite_eq_left h, neg_nonpos]
    refine intervalIntegral.integral_nonneg h fun r hr => ?_
    have h1 := radF_add_cutA_nonneg ⟨hs.trans hr.1, hr.2⟩
    have h2 := hs.trans hr.1
    positivity
  · rw [radE_of_one_le h]

theorem abs_radE_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |radE s| = cutA / 7 * (1 - s ^ 7) - radG s := by
  rw [abs_of_nonpos (radE_nonpos hs.1), radE_eq hs.2]
  ring

/-- **Formula (6.2).** -/
theorem abs_radE_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : |radE s| ≤ cutA / 7 * (1 - s ^ 7) := by
  rw [abs_radE_eq hs]
  linarith [radG_nonneg hs]

theorem continuous_radE : Continuous radE := by
  have h1 : Continuous fun s : ℝ => radG s - cutA * (1 - s ^ 7) / 7 := by
    have := continuous_radG
    fun_prop
  have h2 : radE = fun s => if s ≤ 1 then radG s - cutA * (1 - s ^ 7) / 7 else 0 := by
    funext s
    split_ifs with h
    · exact radE_eq h
    · exact radE_of_one_le (not_le.1 h).le
  rw [h2]
  refine h1.if_le continuous_const continuous_id continuous_const fun s hs => ?_
  rw [hs]
  simp

end RicciFlat
