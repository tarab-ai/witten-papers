import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lemma 6.11: lower bounds for the function `Φ`

`Φ = defectBound g₀` is the function of (6.8). It falls in `D` and increases in `ρ`
(`defectBound_mono`). The three evaluations of Lemma 6.11 use one polynomial on one interval: for
rational `A' ≤ A`, `B' ≥ B`, `C' ≥ C`, `ρ' ≤ ρ`, `w = τ (1 - τ/ρ')` and `p = A' τ - B' τ²` the
integrand is at least `w p² - 2 C' p + 4 C'² / ρ'` where `w p ≥ C'`.
-/

open MeasureTheory Set intervalIntegral

noncomputable section

namespace RicciFlat

/-- `g₀ = (3/2)·19/√420 + (3/2)·√(5/3)`. -/
def g₀ : ℝ := 3 / 2 * (19 / √420) + 3 / 2 * √(5 / 3)

/-- The integrand of `Φ`. -/
def defectIntegrand (A B C ρ τ : ℝ) : ℝ :=
  τ * (1 - τ / ρ) * (max (A * τ - B * τ ^ 2 - C / (τ * (1 - τ / ρ))) 0) ^ 2

/-- The function `Φ(D, ρ)` of (6.8), with `g₀` replaced by a parameter `g`. -/
def defectBound (g ζ D ρ : ℝ) : ℝ :=
  (1 - ζ) * ∫ τ in (0 : ℝ)..ρ, defectIntegrand (1 / 3 * √(1 / 42 - D / (5 * ζ)))
    (1 / 4 * √(3 / 20) * √(g / (1 - ζ))) (√(-Real.log (1 - ζ) * D / (1 - ζ))) ρ τ

theorem defectIntegrand_nonneg {A B C ρ τ : ℝ} (hρ : 0 < ρ) (h0 : 0 ≤ τ) (h1 : τ ≤ ρ) :
    0 ≤ defectIntegrand A B C ρ τ := by
  have : 0 ≤ 1 - τ / ρ := sub_nonneg.2 ((div_le_one hρ).2 h1)
  unfold defectIntegrand
  positivity

theorem defectIntegrand_le {A B C ρ τ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (h0 : 0 ≤ τ) (h1 : τ ≤ ρ) : defectIntegrand A B C ρ τ ≤ ρ * (A * ρ) ^ 2 := by
  have h2 : 0 ≤ 1 - τ / ρ := sub_nonneg.2 ((div_le_one hρ).2 h1)
  have h3 : 1 - τ / ρ ≤ 1 := sub_le_self _ (by positivity)
  have h4 : max (A * τ - B * τ ^ 2 - C / (τ * (1 - τ / ρ))) 0 ≤ A * ρ := by
    refine max_le ?_ (by positivity)
    have : 0 ≤ B * τ ^ 2 := by positivity
    have : 0 ≤ C / (τ * (1 - τ / ρ)) := by positivity
    have : A * τ ≤ A * ρ := by gcongr
    linarith
  unfold defectIntegrand
  have h5 : τ * (1 - τ / ρ) ≤ ρ := by nlinarith
  have h6 : 0 ≤ τ * (1 - τ / ρ) := by positivity
  gcongr

theorem intervalIntegrable_defectIntegrand {A B C ρ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hρ : 0 < ρ) : IntervalIntegrable (defectIntegrand A B C ρ) volume 0 ρ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.le]
  refine Measure.integrableOn_of_bounded (M := ρ * (A * ρ) ^ 2) (by simp) ?_ ?_
  · unfold defectIntegrand
    apply Measurable.aestronglyMeasurable
    fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun τ hτ => ?_)
    rw [Real.norm_of_nonneg (defectIntegrand_nonneg hρ hτ.1.le hτ.2)]
    exact defectIntegrand_le hA hB hC hρ hτ.1.le hτ.2

/-- `Φ` falls in `D` and increases in `ρ`. -/
theorem defectBound_mono {g ζ D d ρ ρ₀ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1) (hd : D ≤ d) (hρ₀ : 0 < ρ₀)
    (hρ : ρ₀ ≤ ρ) : defectBound g ζ d ρ₀ ≤ defectBound g ζ D ρ := by
  have h1 : 0 < 1 - ζ := sub_pos.2 hζ.2
  have hζ0 := hζ.1
  have hρ0 := hρ₀.trans_le hρ
  have hlog : 0 ≤ -Real.log (1 - ζ) := neg_nonneg.2 (Real.log_nonpos h1.le (by linarith))
  have hB : 0 ≤ 1 / 4 * √(3 / 20) * √(g / (1 - ζ)) := by positivity
  have hA : 1 / 3 * √(1 / 42 - d / (5 * ζ)) ≤ 1 / 3 * √(1 / 42 - D / (5 * ζ)) := by gcongr
  have hC : √(-Real.log (1 - ζ) * D / (1 - ζ)) ≤ √(-Real.log (1 - ζ) * d / (1 - ζ)) := by gcongr
  have hi1 := intervalIntegrable_defectIntegrand (A := 1 / 3 * √(1 / 42 - d / (5 * ζ)))
    (by positivity) hB (Real.sqrt_nonneg (-Real.log (1 - ζ) * d / (1 - ζ))) hρ₀
  have hi2 := intervalIntegrable_defectIntegrand (A := 1 / 3 * √(1 / 42 - D / (5 * ζ)))
    (by positivity) hB (Real.sqrt_nonneg (-Real.log (1 - ζ) * D / (1 - ζ))) hρ0
  unfold defectBound
  refine mul_le_mul_of_nonneg_left (le_trans (integral_mono_on_of_le_Ioo hρ₀.le hi1
    (hi2.mono_set ?_) fun τ hτ => ?_) (integral_mono_interval le_rfl hρ₀.le hρ ?_ hi2)) h1.le
  · rw [uIcc_of_le hρ₀.le, uIcc_of_le hρ0.le]
    exact Icc_subset_Icc_right hρ
  · have h2 : 0 < 1 - τ / ρ₀ := sub_pos.2 ((div_lt_one hρ₀).2 hτ.2)
    have h3 : 1 - τ / ρ₀ ≤ 1 - τ / ρ := by
      have := hτ.1.le
      gcongr
    have h4 := hτ.1
    have h5 : 0 < 1 - τ / ρ := h2.trans_le h3
    unfold defectIntegrand
    gcongr
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun τ hτ =>
      defectIntegrand_nonneg hρ0 hτ.1.le hτ.2)

/-- If `Φ(d, ρ₀) > d` and `Φ(D, ρ) ≤ D` with `ρ ≥ ρ₀`, then `D > d`. -/
theorem lt_of_defectBound_le {g ζ D d ρ ρ₀ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ) (hd : d < defectBound g ζ d ρ₀)
    (h : defectBound g ζ D ρ ≤ D) : d < D := by
  by_contra! h1
  linarith [defectBound_mono (g := g) hζ h1 hρ₀ hρ]

/-- Lower bound by the integral of a polynomial: `A' ≤ A`, `B ≤ B'`, `C ≤ C'`, `ρ' ≤ ρ`. -/
theorem le_integral_defectIntegrand {A B C ρ A' B' C' ρ' α β : ℝ} (hA' : 0 ≤ A') (hA : A' ≤ A)
    (hB0 : 0 ≤ B) (hB : B ≤ B') (hC0 : 0 ≤ C) (hC : C ≤ C') (hρ' : 0 < ρ') (hρ : ρ' ≤ ρ)
    (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < ρ')
    (hpos : ∀ τ ∈ Icc α β, C' ≤ τ * (1 - τ / ρ') * (A' * τ - B' * τ ^ 2)) :
    ∫ τ in α..β, (τ * (1 - τ / ρ') * (A' * τ - B' * τ ^ 2) ^ 2 - 2 * C' * (A' * τ - B' * τ ^ 2)
      + C' ^ 2 * (4 / ρ')) ≤ ∫ τ in (0 : ℝ)..ρ, defectIntegrand A B C ρ τ := by
  have hρ0 : 0 < ρ := hρ'.trans_le hρ
  have hint := intervalIntegrable_defectIntegrand (hA'.trans hA) hB0 hC0 hρ0
  have hsub : ∫ τ in α..β, defectIntegrand A B C ρ τ ≤
      ∫ τ in (0 : ℝ)..ρ, defectIntegrand A B C ρ τ := by
    refine integral_mono_interval hα.le hαβ (hβ.le.trans hρ) ?_ hint
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun τ hτ => ?_)
    exact defectIntegrand_nonneg hρ0 hτ.1.le hτ.2
  refine le_trans ?_ hsub
  refine integral_mono_on hαβ ?_ (hint.mono_set ?_) fun τ hτ => ?_
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · rw [uIcc_of_le hαβ, uIcc_of_le hρ0.le]
    exact Icc_subset_Icc hα.le (hβ.le.trans hρ)
  · have hτ0 : 0 < τ := hα.trans_le hτ.1
    have hτ1 : τ < ρ' := hτ.2.trans_lt hβ
    have h1 : 0 < 1 - τ / ρ' := sub_pos.2 ((div_lt_one hρ').2 hτ1)
    have h2 : 1 - τ / ρ' ≤ 1 - τ / ρ := by gcongr
    set w' := τ * (1 - τ / ρ') with hw'
    set w := τ * (1 - τ / ρ) with hw
    have hw'0 : 0 < w' := by positivity
    have hww : w' ≤ w := by
      rw [hw, hw']
      gcongr
    have hw4 : w' ≤ ρ' / 4 := by
      have : w' = ρ' / 4 - (τ - ρ' / 2) ^ 2 / ρ' := by
        rw [hw']
        field_simp
        ring
      have h3 : 0 ≤ (τ - ρ' / 2) ^ 2 / ρ' := by positivity
      linarith
    set p' := A' * τ - B' * τ ^ 2 with hp'
    have hpp : p' ≤ A * τ - B * τ ^ 2 := by
      rw [hp']
      gcongr
    have hC'0 : 0 ≤ C' := hC0.trans hC
    have hw0 : 0 < w := hw'0.trans_le hww
    have hCw : C / w ≤ C' / w' := by gcongr
    have hy : 0 ≤ p' - C' / w' := by
      rw [sub_nonneg, div_le_iff₀ hw'0]
      linarith [hpos τ hτ, mul_comm w' p']
    have h3 : p' - C' / w' ≤ max (A * τ - B * τ ^ 2 - C / w) 0 :=
      le_max_of_le_left (by linarith)
    calc w' * p' ^ 2 - 2 * C' * p' + C' ^ 2 * (4 / ρ')
        ≤ w' * p' ^ 2 - 2 * C' * p' + C' ^ 2 * (1 / w') := by
          have : 4 / ρ' ≤ 1 / w' := by
            rw [div_le_div_iff₀ hρ' hw'0]
            linarith
          gcongr
      _ = w' * (p' - C' / w') ^ 2 := by
          field_simp
          ring
      _ ≤ w * (max (A * τ - B * τ ^ 2 - C / w) 0) ^ 2 := by gcongr

theorem g₀_lt : g₀ < 3.327150 := by
  have h1 : 20.4939 < √420 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √(5 / 3) < 1.2909945 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 : 19 / √420 < 19 / 20.4939 := by gcongr
  unfold g₀
  have : (19 : ℝ) / 20.4939 < 0.9271052 := by norm_num
  linarith

theorem g₀_pos : 0 < g₀ := by
  unfold g₀
  positivity

/-- The general numerical step. -/
theorem defectBound_gt {D ρ A' C' ρ' : ℝ} (hD : 0 < D) (hA' : 0 ≤ A')
    (hA : (3 * A') ^ 2 ≤ 1 / 42 - D / (5 * 5e-4)) (hC' : 0 < C')
    (hC : 5e-4 * D / (1 - 5e-4) ^ 2 ≤ C' ^ 2) (hρ' : 0.5 ≤ ρ') (hρ : ρ' ≤ ρ)
    (hpos : ∀ τ ∈ Icc (0.024 : ℝ) 0.289, C' ≤ τ * (1 - τ / ρ') * (A' * τ - 0.1766569 * τ ^ 2))
    (hval : D < (1 - 5e-4) * ∫ τ in (0.024 : ℝ)..0.289, (τ * (1 - τ / ρ') *
      (A' * τ - 0.1766569 * τ ^ 2) ^ 2 - 2 * C' * (A' * τ - 0.1766569 * τ ^ 2)
      + C' ^ 2 * (4 / ρ'))) : D < defectBound g₀ 5e-4 D ρ := by
  refine hval.trans_le ?_
  unfold defectBound
  have hB : 1 / 4 * √(3 / 20) * √(g₀ / (1 - 5e-4)) ≤ 0.1766569 := by
    have h1 : √(3 / 20) ≤ 0.38729834 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have h2 : √(g₀ / (1 - 5e-4)) ≤ 1.8245041 := by
      refine (Real.sqrt_le_left (by norm_num)).2 ?_
      rw [div_le_iff₀ (by norm_num)]
      linarith [g₀_lt]
    calc 1 / 4 * √(3 / 20) * √(g₀ / (1 - 5e-4)) ≤ 1 / 4 * 0.38729834 * 1.8245041 := by gcongr
      _ ≤ 0.1766569 := by norm_num
  have hlog : -Real.log (1 - 5e-4) ≤ 5e-4 / (1 - 5e-4) := by
    have := Real.one_sub_inv_le_log_of_pos (x := 1 - 5e-4) (by norm_num)
    have h : (1 : ℝ) - (1 - 5e-4)⁻¹ = -(5e-4 / (1 - 5e-4)) := by norm_num
    linarith
  have hCle : √(-Real.log (1 - 5e-4) * D / (1 - 5e-4)) ≤ C' := by
    refine (Real.sqrt_le_left hC'.le).2 (le_trans ?_ hC)
    calc -Real.log (1 - 5e-4) * D / (1 - 5e-4) ≤ 5e-4 / (1 - 5e-4) * D / (1 - 5e-4) := by
          have : (0 : ℝ) < 1 - 5e-4 := by norm_num
          gcongr
      _ = _ := by field_simp
  have hAle : A' ≤ 1 / 3 * √(1 / 42 - D / (5 * 5e-4)) := by
    have := Real.le_sqrt_of_sq_le hA
    linarith
  have := le_integral_defectIntegrand (α := 0.024) (β := 0.289) hA' hAle (by positivity) hB
    (Real.sqrt_nonneg _) hCle (by linarith) hρ (by norm_num) (by norm_num) (by linarith) hpos
  have h9 : (0 : ℝ) ≤ 1 - 5e-4 := by norm_num
  gcongr

/-- The integral of the polynomial, with `q = 1 / ρ'`. -/
theorem integral_certificate (A B C q α β : ℝ) :
    ∫ τ in α..β, (τ * (1 - τ * q) * (A * τ - B * τ ^ 2) ^ 2 - 2 * C * (A * τ - B * τ ^ 2)
      + C ^ 2 * (4 * q)) =
    C ^ 2 * (4 * q) * (β - α) - 2 * C * (A * (β ^ 2 - α ^ 2) / 2 - B * (β ^ 3 - α ^ 3) / 3)
      + A ^ 2 * (β ^ 4 - α ^ 4) / 4 - (2 * A * B + A ^ 2 * q) * (β ^ 5 - α ^ 5) / 5
      + (B ^ 2 + 2 * A * B * q) * (β ^ 6 - α ^ 6) / 6 - B ^ 2 * q * (β ^ 7 - α ^ 7) / 7 := by
  have h : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => C ^ 2 * (4 * q) * τ
      - 2 * C * (A * τ ^ 2 / 2 - B * τ ^ 3 / 3)
      + A ^ 2 * τ ^ 4 / 4 - (2 * A * B + A ^ 2 * q) * τ ^ 5 / 5
      + (B ^ 2 + 2 * A * B * q) * τ ^ 6 / 6 - B ^ 2 * q * τ ^ 7 / 7)
      (τ * (1 - τ * q) * (A * τ - B * τ ^ 2) ^ 2 - 2 * C * (A * τ - B * τ ^ 2)
      + C ^ 2 * (4 * q)) τ := fun τ => by
    have hp (n : ℕ) := hasDerivAt_pow n τ
    convert ((((((hasDerivAt_id τ).const_mul (C ^ 2 * (4 * q))).sub
      ((((hp 2).const_mul A).div_const 2 |>.sub (((hp 3).const_mul B).div_const 3)).const_mul
        (2 * C))).add (((hp 4).const_mul (A ^ 2)).div_const 4)).sub
      (((hp 5).const_mul (2 * A * B + A ^ 2 * q)).div_const 5)).add
      (((hp 6).const_mul (B ^ 2 + 2 * A * B * q)).div_const 6)).sub
      (((hp 7).const_mul (B ^ 2 * q)).div_const 7) using 1
    · ext x
      simp
    · norm_num
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => h τ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The condition `w p ≥ C'` on `[0.024, 0.289]`. -/
theorem pos_aux {A' C' ρ' q : ℝ} (hρ : 0 < ρ') (hq : ρ'⁻¹ = q)
    (h : ∀ τ ∈ Icc (0.024 : ℝ) 0.289, C' ≤ (1 - 0.289 * q) * (τ * (A' * τ - 0.1766569 * τ ^ 2)))
    (hA : 0.1766569 * 0.289 ≤ A') :
    ∀ τ ∈ Icc (0.024 : ℝ) 0.289, C' ≤ τ * (1 - τ / ρ') * (A' * τ - 0.1766569 * τ ^ 2) := by
  rintro τ hτ
  refine (h τ hτ).trans ?_
  have hq0 : 0 < q := hq ▸ inv_pos.2 hρ
  have h0 : 0 < τ := lt_of_lt_of_le (by norm_num) hτ.1
  have h1 : 0 ≤ A' * τ - 0.1766569 * τ ^ 2 := by nlinarith [hτ.2]
  have h2 : 1 - 0.289 * q ≤ 1 - τ / ρ' := by
    have := hτ.2
    rw [div_eq_mul_inv, hq]
    gcongr
  calc _ = τ * (1 - 0.289 * q) * (A' * τ - 0.1766569 * τ ^ 2) := by ring
    _ ≤ _ := by gcongr

theorem cubic_aux {A' c : ℝ} (h0 : c ≤ 0.024 ^ 2 * (A' - 0.1766569 * 0.024))
    (h1 : c ≤ 0.289 ^ 2 * (A' - 0.1766569 * 0.289)) (hA : A' ≤ 0.0595) {τ : ℝ}
    (hτ : τ ∈ Icc (0.024 : ℝ) 0.289) : c ≤ τ * (A' * τ - 0.1766569 * τ ^ 2) := by
  obtain ⟨h2, h3⟩ := hτ
  -- the difference of the cubic and its chord
  have key : τ * (A' * τ - 0.1766569 * τ ^ 2) =
      (0.289 - τ) / 0.265 * (0.024 ^ 2 * (A' - 0.1766569 * 0.024)) +
      (τ - 0.024) / 0.265 * (0.289 ^ 2 * (A' - 0.1766569 * 0.289)) +
      (τ - 0.024) * (0.289 - τ) * (0.1766569 * (τ + 0.313) - A') := by
    ring
  have h4 : 0 ≤ (0.289 - τ) / 0.265 := by apply div_nonneg <;> linarith
  have h5 : 0 ≤ (τ - 0.024) / 0.265 := by apply div_nonneg <;> linarith
  have h6 : 0 ≤ (τ - 0.024) * (0.289 - τ) := mul_nonneg (by linarith) (by linarith)
  have h7 := mul_le_mul_of_nonneg_left h0 h4
  have h8 := mul_le_mul_of_nonneg_left h1 h5
  have h9 : (0.289 - τ) / 0.265 * c + (τ - 0.024) / 0.265 * c = c := by ring
  have h10 : 0 ≤ (τ - 0.024) * (0.289 - τ) * (0.1766569 * (τ + 0.313) - A') :=
    mul_nonneg h6 (by linarith)
  linarith

/-- **Lemma 6.11**, first line. -/
theorem lemma_6_11_a : 2.2e-7 < defectBound g₀ 5e-4 2.2e-7 (0.795 * √0.7) := by
  have h7 : 0.6651 ≤ 0.795 * √0.7 := by
    have : 0.83666 ≤ √0.7 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  refine defectBound_gt (A' := 0.0513393) (C' := 1.04934e-5) (ρ' := 0.6651) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h7
    (pos_aux (by norm_num) rfl (fun τ hτ => ?_) (by norm_num)) ?_
  · have := cubic_aux (A' := 0.0513393) (c := 2.36e-5) (by norm_num) (by norm_num) (by norm_num) hτ
    norm_num at this ⊢
    linarith
  · simp only [div_eq_mul_inv _ (0.6651 : ℝ)]
    rw [integral_certificate]
    norm_num

/-- **Lemma 6.11**, second line. -/
theorem lemma_6_11_b : 1.956e-7 < defectBound g₀ 5e-4 1.956e-7 (0.6 * √0.7) := by
  have h7 : 0.5019 ≤ 0.6 * √0.7 := by
    have : 0.8366 ≤ √0.7 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  refine defectBound_gt (A' := 0.0513498) (C' := 9.8944e-6) (ρ' := 0.5019) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h7
    (pos_aux (by norm_num) rfl (fun τ hτ => ?_) (by norm_num)) ?_
  · have := cubic_aux (A' := 0.0513498) (c := 2.36e-5) (by norm_num) (by norm_num) (by norm_num) hτ
    norm_num at this ⊢
    nlinarith
  · simp only [div_eq_mul_inv _ (0.5019 : ℝ)]
    rw [integral_certificate]
    norm_num

/-- **Lemma 6.11**, third line. -/
theorem lemma_6_11_c : 2.94e-7 < defectBound g₀ 5e-4 2.94e-7 (10 ^ 4) := by
  refine defectBound_gt (A' := 0.0513072) (C' := 1.21305e-5) (ρ' := 10 ^ 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (pos_aux (by norm_num) rfl (fun τ hτ => ?_) (by norm_num)) ?_
  · have := cubic_aux (A' := 0.0513072) (c := 2.1e-5) (by norm_num) (by norm_num) (by norm_num) hτ
    norm_num at this ⊢
    linarith
  · simp only [div_eq_mul_inv _ ((10 : ℝ) ^ 4)]
    rw [integral_certificate]
    norm_num

end RicciFlat
