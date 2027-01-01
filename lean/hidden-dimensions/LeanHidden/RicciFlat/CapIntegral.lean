import LeanHidden.RicciFlat.CapSum

/-!
# The numbers of (6.11) and of the proof of Corollary 6.12

Context: pure mathematics (Riemannian geometry), a paper on the first eigenvalue of the Laplace
operator and the volume of closed spaces.

* `integral_deriv_radH_le`: `∫_{[0,1]} H dν ≥ ∫_ρ^1 (-H'(s)) ν([0, s]) ds` for `0.94 ≤ ρ ≤ 1`, the
  first inequality of (6.11).
* `le_integral_deriv_radH`: `∫_ρ^1 (-H'(s)) cap(s) ds ≥ 8.8·10⁻⁸`, the last one.
* `le_integral_pow`: `∫_ρ^1 7 s⁶ cap(s) ds ≥ 1.35·10⁻⁵`, for Corollary 6.12.
-/

open MeasureTheory Set Filter MetricMeasure
open scoped Topology

noncomputable section

namespace RicciFlat

/-- `H'` on `(0, 1)`. -/
def derivH (s : ℝ) : ℝ := 2 / (cutA ^ 2 * (1 + 0.02 / 7)) *
  (s ^ 6 * ((radF s + cutA) * (radF s - 0.99 * cutA)) - besselZero 7 ^ 2 * radG s ^ 2 / s ^ 6)

/-- The derivative of `H` on `(0, 1)`. -/
theorem hasDerivAt_radH {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : HasDerivAt radH (derivH s) s := by
  have h1 : HasDerivAt radPsi (s ^ 6 * ((radF s + cutA) * (radF s - 0.99 * cutA)) -
      besselZero 7 ^ 2 * radG s ^ 2 / s ^ 6) s := by
    have hs0 := hs.1.ne'
    refine (((hasDerivAt_radG s).fun_mul ((hasDerivAt_radF hs0).add_const _)).fun_add
      ((((hasDerivAt_pow 7 s).const_sub 1).const_mul (0.99 * cutA ^ 2)).div_const 7)).congr_deriv ?_
    norm_num
    field_simp
    ring
  refine (h1.const_mul (2 / (cutA ^ 2 * (1 + 0.02 / 7)))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  exact radH_eq ⟨hr.1.le, hr.2.le⟩

/-- `H' ≤ 0` on `(0.79, 1)`, by Lemma 6.7. -/
theorem deriv_radH_nonpos {s : ℝ} (hs : s ∈ Ioo (0.79 : ℝ) 1) : deriv radH s ≤ 0 := by
  obtain ⟨-, -, h1, -⟩ := lemma_6_7
  have h2 := h1.derivWithin_nonpos (x := s)
  rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)] at h2

/-- `-H'` is integrable on `[ρ, 1]`. -/
theorem intervalIntegrable_deriv_radH {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) :
    IntervalIntegrable (fun s => -deriv radH s) volume ρ 1 := by
  have h2 : ContinuousOn (fun s => -derivH s) (uIcc ρ 1) := by
    have h3 := continuous_radF
    have h4 := continuous_radG
    have h5 : Continuous fun s => s ^ 6 * ((radF s + cutA) * (radF s - 0.99 * cutA)) := by fun_prop
    have h6 : Continuous fun s => besselZero 7 ^ 2 * radG s ^ 2 := by fun_prop
    have h7 : ∀ s ∈ Icc ρ 1, s ^ 6 ≠ 0 := fun s hs => pow_ne_zero 6 (h0.trans_le hs.1).ne'
    rw [uIcc_of_le h1]
    exact (continuousOn_const.mul (h5.continuousOn.sub
      (h6.continuousOn.div (continuous_pow 6).continuousOn h7))).neg
  refine h2.intervalIntegrable.congr_ae ?_
  rw [uIoc_of_le h1]
  have h3 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h3] with s hs hs1
  rw [(hasDerivAt_radH ⟨h0.trans hs.1, hs.2.lt_of_ne hs1⟩).deriv]

/-- `H(1) = 0`. -/
theorem radH_one : radH 1 = 0 := by
  rw [radH, radG_one, radE_of_one_le le_rfl]
  simp

private theorem check_first : upF 0.94 + 0.01 * upA ≤ 0 := by decide +kernel

/-- `H ≥ H(ρ)` on `[0, ρ]` for `ρ ≥ 0.94`. -/
theorem radH_le_of_le {ρ s : ℝ} (h0 : 0.94 ≤ ρ) (h1 : ρ ≤ 1) (hs : s ∈ Icc (0 : ℝ) ρ) :
    radH ρ ≤ radH s := by
  obtain ⟨-, h2, h3, -⟩ := lemma_6_7
  rcases le_total s 0.799 with h | h
  · refine (h3 ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1⟩ h0).trans (le_trans ?_ (h2 s ⟨hs.1, h⟩))
    have ha := cutA_pos
    have h3 := (radF_mem (s := 0.94) (by norm_num) (by norm_num) (by
      rw [sqHi, sqLo]
      norm_num)).2
    have h4 : (upF 0.94 : ℝ) + 0.01 * upA ≤ 0 := by
      have : ((upF 0.94 + 0.01 * upA : ℚ) : ℝ) ≤ 0 := by exact_mod_cast check_first
      push_cast at this
      exact this
    have h5 := cutA_mem.2
    have h6 := radG_nonneg (s := 0.94) ⟨by norm_num, by norm_num⟩
    push_cast at h3
    rw [radH_eq ⟨by norm_num, by norm_num⟩, radH_eq ⟨le_rfl, zero_le_one⟩]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h7 : radG 0.94 * (radF 0.94 + 0.01 * cutA) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h6 (by linarith)
    have h8 : 0 ≤ 0.99 * cutA ^ 2 * 0.94 ^ 7 / 7 := by positivity
    rw [radPsi, radPsi, radG_zero]
    linarith
  · exact h3 ⟨by linarith, hs.2.trans h1⟩ ⟨by linarith, h1⟩ hs.2

/-- `H` is continuous. -/
theorem continuous_radH : Continuous radH := by
  have h1 := continuous_radF
  have h2 := continuous_radG
  have h3 := continuous_radE
  unfold radH
  fun_prop

section law

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {ρ : ℝ}

/-- **The first inequality of (6.11).** -/
theorem integral_deriv_radH_le (hν : ν (Iic 0) = 0) (h0 : 0.94 ≤ ρ) (h1 : ρ ≤ 1) :
    ∫ s in ρ..1, -deriv radH s * ν.real (Iic s) ≤ ∫ s in Icc 0 1, radH s ∂ν := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) h0
  rw [integral_mul_real_Iic (g := radH) (w := fun s => -deriv radH s) h1
    continuous_radH.continuousOn (fun s hs => ?_) (intervalIntegrable_deriv_radH hρ h1)]
  · rw [← integral_indicator measurableSet_Icc]
    have hpos : ∀ᵐ x ∂ν, 0 < x := by
      rw [ae_iff]
      simp only [not_lt]
      exact hν
    have hm : Continuous fun x => radH (max x ρ) - radH 1 :=
      (continuous_radH.comp (continuous_id.max continuous_const)).sub continuous_const
    refine integral_mono_ae ?_ (continuous_radH.continuousOn.integrableOn_Icc.integrable_indicator
      measurableSet_Icc) ?_
    · rw [integrable_indicator_iff measurableSet_Iic]
      have h2 : IntegrableOn (fun x => radH (max x ρ) - radH 1) (Icc 0 1) ν :=
        hm.continuousOn.integrableOn_Icc
      refine h2.congr_set_ae ?_
      filter_upwards [hpos] with x hx
      exact ⟨fun h => ⟨hx.le, h⟩, fun h => h.2⟩
    · filter_upwards [hpos] with x hx
      by_cases h : x ≤ 1
      · rw [indicator_of_mem (mem_Iic.2 h), indicator_of_mem (mem_Icc.2 ⟨hx.le, h⟩), radH_one,
          sub_zero]
        rcases le_total x ρ with h2 | h2
        · rw [max_eq_right h2]
          exact radH_le_of_le h0 h1 ⟨hx.le, h2⟩
        · rw [max_eq_left h2]
      · rw [indicator_of_notMem (by simpa using h),
          indicator_of_notMem fun h2 => h (mem_Icc.1 h2).2]
  · rw [neg_neg]
    exact (hasDerivAt_radH ⟨hρ.trans hs.1, hs.2⟩).differentiableAt.hasDerivAt

end law

/-- Summation by parts. -/
private theorem sum_by_parts (H : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (capInt i : ℝ) * (H i - H (i + 1)) + capInt n * H (n + 1) =
      ∑ i ∈ Finset.range (n + 1), (capStep i : ℝ) * H i := by
  induction n with
  | zero => simp [capStep]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (n + 1), ← ih, capStep]
    push_cast
    ring

/-- The rational lower bound for `H` at a node. -/
theorem radInt_le {i : ℕ} (hi : i < 575) : (radInt i : ℝ) / 10 ^ 16 ≤ radH (capNode i) := by
  obtain ⟨h1, h1'⟩ := capNode_mem hi.le
  have h2 : (radInt i : ℝ) / 10 ^ 16 ≤ lowH (capNode i) := by
    have h4 : ((radInt i : ℤ) : ℚ) ≤ 10 ^ 16 * lowH (capNode i) := Int.floor_le _
    have h5 : (radInt i : ℝ) ≤ 10 ^ 16 * lowH (capNode i) := by exact_mod_cast h4
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine h2.trans ?_
  have h0 : (0 : ℝ) ≤ capNode i := le_trans (by norm_num) h1
  rcases le_total (lowH (capNode i)) 0 with h3 | h3
  · have : (lowH (capNode i) : ℝ) ≤ 0 := by exact_mod_cast h3
    exact this.trans (lemma_6_7.2.2.2 _ ⟨h0, h1'⟩)
  have h0' : 0 ≤ capNode i := by exact_mod_cast h0
  have h6 : capNode i ≤ 0.9999 := by
    have := capNode_strictMono.monotone (Nat.le_of_lt_succ hi)
    have h7 : capNode i ≤ capNode 574 := by exact_mod_cast this
    refine h7.trans ?_
    rw [capNode]
    norm_num
  have h7 : sqHi * capNode i ^ 2 ≤ sqLo := by
    calc sqHi * capNode i ^ 2 ≤ sqHi * 0.9999 ^ 2 := by
          have : 0 ≤ sqHi := by rw [sqHi]; positivity
          gcongr
      _ ≤ sqLo := by
          rw [sqHi, sqLo]
          norm_num
  have h8 : capNode i ≤ 1 := h6.trans (by norm_num)
  refine lowH_le h0' h8 h7 ?_ h3 number_6_7.2.2.1
  have h9 : ((lowF (capNode i) + 0.01 * lowA : ℚ) : ℝ) ≤ 0 := by
    have a1 := (radF_mem h0' h8 h7).1
    have a2 := (radF_mem (s := 0.94) (by norm_num) (by norm_num) (by
      rw [sqHi, sqLo]
      norm_num)).2
    have a3 : radF (capNode i) ≤ radF 0.94 := strictAntiOn_radF.antitoneOn
      ⟨by norm_num, by norm_num⟩ ⟨h0, h1'⟩ (le_trans (by norm_num) h1)
    have a4 : ((upF 0.94 + 0.01 * upA : ℚ) : ℝ) ≤ 0 := by exact_mod_cast check_first
    obtain ⟨a5, a6⟩ := cutA_mem
    push_cast at a2 a4 ⊢
    linarith
  exact_mod_cast h9

/-- **The last inequality of (6.11)**: `∫_ρ^1 (-H') cap ≥ 8.8·10⁻⁸`, for every radius `ρ` of at most
`0.94246`. -/
theorem le_integral_deriv_radH {ρ : ℝ} (h0 : 0.94 ≤ ρ) (hρ : ρ ≤ shortRadius)
    (hi : IntervalIntegrable (fun s => -deriv radH s * capAreaOf ρ s) volume ρ 1) :
    8.8e-8 ≤ ∫ s in ρ..1, -deriv radH s * capAreaOf ρ s := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) h0
  have hρ1 : ρ ≤ 1 := hρ.trans (by rw [shortRadius]; norm_num)
  refine le_trans ?_ (sum_capInt_le hρ0 hρ (g := radH) (w := fun s => -deriv radH s)
    continuous_radH.continuousOn (fun s hs => ?_) (intervalIntegrable_deriv_radH hρ0 hρ1)
    (fun s hs => ?_) hi)
  · have h1 := sum_by_parts (fun i => radH (capNode i)) 574
    norm_num only at h1
    rw [capNode_last, radH_one, mul_zero, add_zero] at h1
    simp only [div_mul_eq_mul_div]
    rw [← Finset.sum_div, h1, le_div_iff₀ (by positivity)]
    have h2 : ((88 * 10 ^ 23 : ℤ) : ℝ) ≤
        ∑ i ∈ Finset.range 575, (capStep i : ℝ) * radInt i := by exact_mod_cast check_sum
    have h3 : ∑ i ∈ Finset.range 575, (capStep i : ℝ) * radInt i ≤
        ∑ i ∈ Finset.range 575, (capStep i : ℝ) * (10 ^ 16 * radH (capNode i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have h4 := radInt_le hi'
      rw [div_le_iff₀ (by positivity)] at h4
      have h5 : (0 : ℝ) ≤ capStep i := by exact_mod_cast check_step i hi'
      refine mul_le_mul_of_nonneg_left ?_ h5
      linarith
    have h4 : ∑ i ∈ Finset.range 575, (capStep i : ℝ) * (10 ^ 16 * radH (capNode i)) =
        10 ^ 16 * ∑ i ∈ Finset.range 575, (capStep i : ℝ) * radH (capNode i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h4] at h3
    push_cast at h2
    norm_num at h2 h3 ⊢
    linarith
  · rw [neg_neg]
    exact (hasDerivAt_radH ⟨hρ0.trans hs.1, hs.2⟩).differentiableAt.hasDerivAt
  · exact neg_nonneg.2 (deriv_radH_nonpos ⟨lt_of_lt_of_le (by norm_num) (h0.trans hs.1.le), hs.2⟩)

/-- **The number in the proof of Corollary 6.12**: `∫_ρ^1 7 s⁶ cap ≥ 1.35·10⁻⁵`, for every radius
`ρ` of at most `0.94246`. -/
theorem le_integral_pow {ρ : ℝ} (h0 : 0 < ρ) (hρ : ρ ≤ shortRadius)
    (hi : IntervalIntegrable (fun s => 7 * s ^ 6 * capAreaOf ρ s) volume ρ 1) :
    1.35e-5 ≤ ∫ s in ρ..1, 7 * s ^ 6 * capAreaOf ρ s := by
  refine le_trans ?_ (sum_capInt_le h0 hρ (g := fun s => 1 - s ^ 7) (w := fun s => 7 * s ^ 6)
    (by fun_prop) (fun s _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun s _ => by positivity) hi)
  · have h2 : ((135 * 10 ^ 37 : ℤ) : ℝ) ≤ ∑ i ∈ Finset.range 575,
        (capInt i : ℝ) * ((9426 + i) ^ 7 - (9425 + i) ^ 7) := by exact_mod_cast check_sum_pow
    have h3 : ∑ i ∈ Finset.range 575, (capInt i : ℝ) / 10 ^ 16 *
        (1 - (capNode i : ℝ) ^ 7 - (1 - (capNode (i + 1) : ℝ) ^ 7)) =
        (∑ i ∈ Finset.range 575,
          (capInt i : ℝ) * ((9426 + i) ^ 7 - (9425 + i) ^ 7)) / 10 ^ 44 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [capNode]
      push_cast
      ring
    rw [h3, le_div_iff₀ (by positivity)]
    push_cast at h2
    norm_num at h2 ⊢
    linarith
  · simpa using (hasDerivAt_pow 7 s).const_sub 1

end RicciFlat
