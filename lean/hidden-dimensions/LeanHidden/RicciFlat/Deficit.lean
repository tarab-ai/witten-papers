import LeanHidden.RicciFlat.Radial
import LeanHidden.RicciFlat.RadialLaw

/-!
# Lemma 6.2: the deficit

Context: pure mathematics (spectral geometry). `M` is closed with `Ric ≥ 0` and `V = ω`, and `ν` is
the law of the distance to `p`. The test function is `F(d_p)`, continued by `-a` for `d_p ≥ 1`.
-/

open MeasureTheory Set Filter Metric MetricMeasure
open scoped ENNReal NNReal Topology

noncomputable section

universe w

namespace RicciFlat

/-! ### The test function -/

/-- `F` on `[0, 1]`, and `-a` beyond. -/
private def testF (s : ℝ) : ℝ := if s ≤ 1 then radF s else -cutA

private def derivF (s : ℝ) : ℝ :=
  if s ≤ 1 then -(besselZero 7 ^ 2 * (s / 7 * hyp (9 / 2) ((besselZero 7 * s) ^ 2))) else 0

/-- `∫₀ˢ` of the test function with the weight `r⁶`. -/
private def primF (s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, testF r * r ^ 6

private theorem testF_of_one_le {s : ℝ} (hs : 1 ≤ s) : testF s = -cutA := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [testF, ite_eq_left le_rfl, cutA, neg_neg]
  · rw [testF, ite_eq_right (not_le.2 hs)]

private theorem derivF_one : derivF 1 = 0 := by
  rw [derivF, ite_eq_left le_rfl, mul_one, hyp_nine_besselZero]
  simp

private theorem hasDerivAt_testF (s : ℝ) : HasDerivAt testF (derivF s) s := by
  rcases lt_trichotomy s 1 with h | rfl | h
  · have h2 : testF =ᶠ[𝓝 s] radF := by
      filter_upwards [Iio_mem_nhds h] with r hr
      rw [testF, ite_eq_left (le_of_lt hr)]
    rw [derivF, ite_eq_left h.le]
    exact (hasDerivAt_radF' s).congr_of_eventuallyEq h2
  · rw [derivF_one]
    have h2 : HasDerivWithinAt testF 0 (Iic 1) 1 :=
      hasDerivAt_radF_one.hasDerivWithinAt.congr
        (fun s hs => by rw [testF, ite_eq_left (mem_Iic.1 hs)]) (by rw [testF, ite_eq_left le_rfl])
    have h3 : HasDerivWithinAt testF 0 (Ici 1) 1 :=
      (hasDerivWithinAt_const (1 : ℝ) _ (-cutA)).congr
        (fun s hs => testF_of_one_le (mem_Ici.1 hs)) (testF_of_one_le le_rfl)
    have h4 := h2.union h3
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h4
  · have h2 : testF =ᶠ[𝓝 s] fun _ => -cutA := by
      filter_upwards [Ioi_mem_nhds h] with r hr
      exact testF_of_one_le (le_of_lt hr)
    rw [derivF, ite_eq_right (not_le.2 h)]
    exact (hasDerivAt_const s _).congr_of_eventuallyEq h2

private theorem continuous_testF : Continuous testF :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_testF s).continuousAt

private theorem continuous_derivF : Continuous derivF := by
  have h1 : Continuous fun s : ℝ =>
      -(besselZero 7 ^ 2 * (s / 7 * hyp (9 / 2) ((besselZero 7 * s) ^ 2))) := by
    have := (contDiff_hyp (c := 9 / 2) (by norm_num)).continuous
    fun_prop
  refine h1.if_le continuous_const continuous_id continuous_const fun s hs => ?_
  rw [hs, mul_one, hyp_nine_besselZero]
  simp

private theorem hasDerivAt_primF (s : ℝ) : HasDerivAt primF (testF s * s ^ 6) s :=
  ((continuous_testF.mul (continuous_pow 6)).integral_hasStrictDerivAt 0 s).hasDerivAt

private theorem primF_of_le {s : ℝ} (hs : s ≤ 1) : primF s = radG s := by
  refine intervalIntegral.integral_congr fun r hr => ?_
  have h1 : r ≤ 1 := (mem_uIcc.1 hr).elim (fun h => h.2.trans hs) fun h => h.2.trans zero_le_one
  simp only [testF, ite_eq_left h1]

/-- `∫₀ˢ F̃ r⁶ = E(s) - a (s⁷ - 1) / 7`. -/
private theorem primF_eq (s : ℝ) : primF s = radE s - cutA * (s ^ 7 - 1) / 7 := by
  rcases le_total s 1 with h | h
  · rw [primF_of_le h, radE_eq h]
    ring
  · have h1 : ∫ r in (1 : ℝ)..s, testF r * r ^ 6 = -cutA * (s ^ 7 - 1) / 7 := by
      have h2 : ∫ r in (1 : ℝ)..s, testF r * r ^ 6 = ∫ r in (1 : ℝ)..s, -cutA * r ^ 6 :=
        intervalIntegral.integral_congr fun r hr => by
          rw [uIcc_of_le h] at hr
          simp only [testF_of_one_le hr.1]
      rw [h2, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring
    have hc : Continuous fun r => testF r * r ^ 6 := continuous_testF.mul (continuous_pow 6)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 s)
    have h3 : ∫ r in (0 : ℝ)..1, testF r * r ^ 6 = 0 := (primF_of_le le_rfl).trans radG_one
    rw [primF, ← h2, h1, h3, radE_of_one_le h]
    ring

/-- `∫₀ˢ (j² F̃² - F̃'²) r⁶ = j² F̃(s) ∫₀ˢ F̃ r⁶`. -/
private theorem integral_sq_sub_sq (s : ℝ) :
    ∫ r in (0 : ℝ)..s, (besselZero 7 ^ 2 * testF r ^ 2 - derivF r ^ 2) * r ^ 6 =
      besselZero 7 ^ 2 * (testF s * primF s) := by
  have h1 : ∀ r, HasDerivAt (fun r => besselZero 7 ^ 2 * (testF r * primF r))
      ((besselZero 7 ^ 2 * testF r ^ 2 - derivF r ^ 2) * r ^ 6) r := by
    intro r
    refine (((hasDerivAt_testF r).fun_mul (hasDerivAt_primF r)).const_mul _).congr_deriv ?_
    have h2 : besselZero 7 ^ 2 * (derivF r * primF r) = -derivF r ^ 2 * r ^ 6 := by
      rcases le_or_gt r 1 with h | h
      · rw [primF_of_le h, radG_eq, derivF, ite_eq_left h]
        ring
      · rw [derivF, ite_eq_right (not_le.2 h)]
        ring
    linear_combination h2
  have h2 : Continuous fun r => (besselZero 7 ^ 2 * testF r ^ 2 - derivF r ^ 2) * r ^ 6 := by
    have := continuous_testF
    have := continuous_derivF
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h1 r)
    (h2.intervalIntegrable _ _), primF_of_le zero_le_one, radG_zero]
  ring

/-- `∫₀¹ F² r⁶ = a² / 2`. -/
private theorem integral_radF_sq : ∫ r in (0 : ℝ)..1, radF r ^ 2 * r ^ 6 = cutA ^ 2 / 2 := by
  have h1 : ∀ s, HasDerivAt (fun s => s ^ 7 * (besselZero 7 ^ 2 * s ^ 2 / 49 *
      hyp (9 / 2) ((besselZero 7 * s) ^ 2) ^ 2 + radF s ^ 2) / 2 -
        5 / 14 * (s ^ 7 * (radF s * hyp (9 / 2) ((besselZero 7 * s) ^ 2))))
      (radF s ^ 2 * s ^ 6) s := by
    intro s
    have h2 : HasDerivAt (fun s => (besselZero 7 * s) ^ 2) (2 * besselZero 7 ^ 2 * s) s := by
      refine ((((hasDerivAt_id s).const_mul (besselZero 7)).fun_pow 2)).congr_deriv ?_
      norm_num
      ring
    have h3 := (hasDerivAt_hyp (c := 9 / 2) (by norm_num) ((besselZero 7 * s) ^ 2)).comp s h2
    have h4 := hyp_eq_sub (c := 7 / 2) (by norm_num) ((besselZero 7 * s) ^ 2)
    have h5 := hasDerivAt_radF' s
    refine ((((hasDerivAt_pow 7 s).fun_mul (((((hasDerivAt_pow 2 s).const_mul
      (besselZero 7 ^ 2)).div_const 49).fun_mul (h3.fun_pow 2)).fun_add
        (h5.fun_pow 2))).div_const 2).fun_sub (((hasDerivAt_pow 7 s).fun_mul
          (h5.fun_mul h3)).const_mul (5 / 14))).congr_deriv ?_
    norm_num at h4 ⊢
    rw [radF, h4]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
    (((continuous_radF.pow 2).mul (continuous_pow 6)).intervalIntegrable _ _)]
  rw [mul_one, hyp_nine_besselZero, cutA]
  norm_num

/-- `∫₀ˢ F̃² r⁶ ≤ a²/2 + (a²/7) (s⁷ - 1)₊`. -/
private theorem integral_testF_sq_le {s : ℝ} (hs : 0 ≤ s) :
    ∫ r in (0 : ℝ)..s, testF r ^ 2 * r ^ 6 ≤ cutA ^ 2 / 2 + cutA ^ 2 / 7 * max (s ^ 7 - 1) 0 := by
  have hc : Continuous fun r => testF r ^ 2 * r ^ 6 :=
    (continuous_testF.pow 2).mul (continuous_pow 6)
  have h1 : ∫ r in (0 : ℝ)..1, testF r ^ 2 * r ^ 6 = cutA ^ 2 / 2 := by
    rw [← integral_radF_sq]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le zero_le_one] at hr
    simp only [testF, ite_eq_left hr.2]
  rcases le_total s 1 with h | h
  · have h2 : ∫ r in (0 : ℝ)..s, testF r ^ 2 * r ^ 6 ≤ ∫ r in (0 : ℝ)..1, testF r ^ 2 * r ^ 6 :=
      intervalIntegral.integral_mono_interval le_rfl hs h (.of_forall fun r => by
        simp only [Pi.zero_apply]
        positivity) (hc.intervalIntegrable _ _)
    have h3 : 0 ≤ cutA ^ 2 / 7 * max (s ^ 7 - 1) 0 := by positivity
    linarith
  · have h2 : ∫ r in (1 : ℝ)..s, testF r ^ 2 * r ^ 6 = cutA ^ 2 / 7 * (s ^ 7 - 1) := by
      have h3 : ∫ r in (1 : ℝ)..s, testF r ^ 2 * r ^ 6 = ∫ r in (1 : ℝ)..s, cutA ^ 2 * r ^ 6 :=
        intervalIntegral.integral_congr fun r hr => by
          rw [uIcc_of_le h] at hr
          simp only [testF_of_one_le hr.1, neg_sq]
      rw [h3, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
      (hc.intervalIntegrable 1 s), h1, h2, max_eq_left (sub_nonneg.2 (one_le_pow₀ h))]

private theorem exists_bound {f : ℝ → ℝ} (hf : Continuous f) (h1 : ∀ s, 1 < s → |f s| ≤ |f 1|) :
    ∃ C : ℝ≥0, ∀ s, 0 ≤ s → |f s| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hf.continuousOn
  refine ⟨C.toNNReal, fun s hs => ?_⟩
  rcases le_or_gt s 1 with h | h
  · exact (hC s ⟨hs, h⟩).trans (Real.le_coe_toNNReal C)
  · exact (h1 s h).trans ((hC 1 (right_mem_Icc.2 zero_le_one)).trans (Real.le_coe_toNNReal C))

/-! ### The law of the distance -/

/-- `X_p = vol (M ∖ B₁(p)) / V`, for `V = ω`. -/
def outside {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) (p : X) : ℝ :=
  μ.real {x | 1 < dist x p} / omega 7

section law

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] {p : X} {ν : Measure ℝ}

theorem outside_nonneg (μ : Measure X) (p : X) : 0 ≤ outside μ p :=
  div_nonneg measureReal_nonneg (omega_pos 7).le

omit [BorelSpace X] [IsFiniteMeasure μ] in
theorem HasRadialLaw.ae_pos {n : ℕ} (hν : HasRadialLaw n μ p ν) : ∀ᵐ s ∂ν, 0 < s := by
  rw [ae_iff]
  simp only [not_lt]
  exact hν.measure_Iic

/-- `∫ s⁷ dν = 1` for `V = ω`. -/
theorem HasRadialLaw.integral_pow_seven (hν : HasRadialLaw 7 μ p ν)
    (hV : μ.real univ = omega 7) : Integrable (fun s => s ^ 7) ν ∧ ∫ s, s ^ 7 ∂ν = 1 := by
  obtain ⟨h1, h2⟩ := hν.integral_pow (by norm_num)
  exact ⟨h1, by rw [h2, hV, div_self (omega_pos 7).ne']⟩

theorem HasRadialLaw.integrable_max (hν : HasRadialLaw 7 μ p ν) (hV : μ.real univ = omega 7) :
    Integrable (fun s => max (s ^ 7 - 1) 0) ν ∧ Integrable (fun s => max (1 - s ^ 7) 0) ν := by
  have := hν.isProbabilityMeasure
  have h1 := (hν.integral_pow_seven hV).1
  exact ⟨(h1.sub (integrable_const 1)).pos_part, ((integrable_const 1).sub h1).pos_part⟩

/-- **Formula (6.1)** for `X_p`. -/
theorem HasRadialLaw.outside_eq (hν : HasRadialLaw 7 μ p ν) (hV : μ.real univ = omega 7) :
    outside μ p = ∫ s, max (s ^ 7 - 1) 0 ∂ν ∧ outside μ p = ∫ s, max (1 - s ^ 7) 0 ∂ν := by
  have := hν.isProbabilityMeasure
  have hω := omega_pos 7
  obtain ⟨h1, h2⟩ := hν.integral_pow_seven hV
  obtain ⟨h3, h4⟩ := hν.integrable_max hV
  have h5 : outside μ p = ∫ s, max (s ^ 7 - 1) 0 ∂ν := by
    obtain ⟨-, h6⟩ := hν.integral_comp_dist (by norm_num) (g := (Ioi 1).indicator fun _ => 1)
      (measurable_const.indicator measurableSet_Ioi) (C := 1) fun r _ => by
        rw [indicator]
        split_ifs <;> simp
    have h7 : ∫ x, (Ioi (1 : ℝ)).indicator (fun _ => (1 : ℝ)) (dist x p) ∂μ =
        μ.real {x | 1 < dist x p} := by
      have h8 : (fun x => (Ioi (1 : ℝ)).indicator (fun _ => (1 : ℝ)) (dist x p)) =
          {x | 1 < dist x p}.indicator fun _ => 1 := rfl
      rw [h8, integral_indicator_const _ (measurableSet_lt measurable_const (by fun_prop)),
        smul_eq_mul, mul_one]
    have h9 : ∀ s : ℝ, 0 < s → ∫ r in (0 : ℝ)..s, (Ioi (1 : ℝ)).indicator (fun _ => 1) r *
        r ^ (7 - 1) = max (s ^ 7 - 1) 0 / 7 := by
      intro s hs
      have e1 : ∀ a b : ℝ, a ≤ b → b ≤ 1 → ∫ r in a..b, (Ioi (1 : ℝ)).indicator (fun _ => 1) r *
          r ^ (7 - 1) = 0 := by
        intro a b hab hb
        rw [intervalIntegral.integral_congr (g := fun _ => 0) fun r hr => by
          rw [uIcc_of_le hab] at hr
          simp [hr.2.trans hb]]
        simp
      rcases le_total s 1 with h | h
      · rw [e1 0 s hs.le h, max_eq_right (sub_nonpos.2 (pow_le_one₀ hs.le h)), zero_div]
      · have e2 : ∫ r in (1 : ℝ)..s, (Ioi (1 : ℝ)).indicator (fun _ => 1) r * r ^ (7 - 1) =
            (s ^ 7 - 1) / 7 := by
          rw [intervalIntegral.integral_congr_ae (g := fun r => r ^ 6) (.of_forall fun r hr => by
            rw [uIoc_of_le h] at hr
            simp [hr.1]), _root_.integral_pow]
          norm_num
        have e3 : ∀ a b : ℝ, IntervalIntegrable (fun r => (Ioi (1 : ℝ)).indicator (fun _ => 1) r *
            r ^ (7 - 1)) volume a b := fun a b => by
          refine IntervalIntegrable.mul_continuousOn ?_ (by fun_prop)
          rw [intervalIntegrable_iff]
          exact (integrableOn_const (by simp)).indicator measurableSet_Ioi
        rw [← intervalIntegral.integral_add_adjacent_intervals (e3 0 1) (e3 1 s),
          e1 0 1 zero_le_one le_rfl, e2, zero_add, max_eq_left (sub_nonneg.2 (one_le_pow₀ h))]
    rw [h7] at h6
    rw [outside, h6, integral_congr_ae (hν.ae_pos.mono h9), integral_div]
    push_cast
    field_simp
  refine ⟨h5, h5.trans ?_⟩
  rw [← sub_eq_zero, ← integral_sub h3 h4]
  have h6 : ∀ s : ℝ, max (s ^ 7 - 1) 0 - max (1 - s ^ 7) 0 = s ^ 7 - 1 := by
    intro s
    rcases le_total (s ^ 7) 1 with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  simp only [h6]
  rw [integral_sub h1 (integrable_const 1), h2]
  simp

/-- `E` is integrable, and `0 ≤ e ≤ a / 7`. -/
theorem HasRadialLaw.integral_abs_radE (hν : HasRadialLaw 7 μ p ν) :
    Integrable (fun s => |radE s|) ν ∧ 0 ≤ ∫ s, |radE s| ∂ν ∧ ∫ s, |radE s| ∂ν ≤ cutA / 7 := by
  have := hν.isProbabilityMeasure
  have ha := cutA_pos
  have h1 : ∀ s, 0 < s → |radE s| ≤ cutA / 7 := by
    intro s hs
    rcases le_total s 1 with h | h
    · refine (abs_radE_le ⟨hs.le, h⟩).trans (mul_le_of_le_one_right (by positivity) ?_)
      have : 0 < s ^ 7 := by positivity
      linarith
    · rw [radE_of_one_le h, abs_zero]
      positivity
  have h2 : Integrable (fun s => |radE s|) ν :=
    Integrable.of_bound continuous_radE.abs.aestronglyMeasurable (cutA / 7)
      (hν.ae_pos.mono fun s hs => by
        rw [Real.norm_eq_abs, abs_abs]
        exact h1 s hs)
  refine ⟨h2, integral_nonneg fun _ => abs_nonneg _, ?_⟩
  refine (integral_mono_ae h2 (integrable_const (cutA / 7)) (hν.ae_pos.mono h1)).trans ?_
  simp

/-- **Lemma 6.2**, for a metric measure space with the law `ν` of the distance to `p`. -/
theorem HasRadialLaw.firstEigenvalue_le (hν : HasRadialLaw 7 μ p ν) (hV : μ.real univ = omega 7) :
    let e := ∫ s, |radE s| ∂ν
    let B := (∫ s in Icc 0 1, (radF s + cutA) * radG s ∂ν) + 7 * e * (cutA / 7 - e)
    ∃ W, 0 < W ∧ W ≤ cutA ^ 2 * (1 / 2 + outside μ p / 7) ∧
      firstEigenvalue μ ≤ besselZero 7 ^ 2 * (1 - B / W) := by
  intro e B
  have := hν.isProbabilityMeasure
  have hω := omega_pos 7
  have ha := cutA_pos
  have hj := besselZero_seven_pos
  obtain ⟨he, he0, he1⟩ := hν.integral_abs_radE
  obtain ⟨hs7, hs7'⟩ := hν.integral_pow_seven hV
  have hdist : LipschitzWith 1 fun x : X => dist x p := LipschitzWith.dist_left p
  have hdm : Measurable fun x : X => dist x p := hdist.continuous.measurable
  have hFc := continuous_testF
  have hF'c := continuous_derivF
  obtain ⟨C, hC⟩ := exists_bound hF'c fun s hs => by
    rw [derivF, ite_eq_right (not_le.2 hs), abs_zero]
    exact abs_nonneg _
  obtain ⟨D, hD⟩ := exists_bound hFc fun s hs => by
    rw [testF_of_one_le hs.le, testF_of_one_le le_rfl]
  have hD2 : ∀ s, 0 ≤ s → |testF s ^ 2| ≤ (D : ℝ) ^ 2 := fun s hs => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD s hs) 2
  have hC2 : ∀ s, 0 ≤ s → |derivF s ^ 2| ≤ (C : ℝ) ^ 2 := fun s hs => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC s hs) 2
  -- the integrals over `X`
  obtain ⟨hi1, hI1⟩ := hν.integral_comp_dist (by norm_num) hFc.measurable fun s hs => hD s hs.le
  obtain ⟨hi2, hI2⟩ := hν.integral_comp_dist (by norm_num) (hFc.pow 2).measurable
    fun s hs => hD2 s hs.le
  obtain ⟨hi3, hI3⟩ := hν.integral_comp_dist (by norm_num) (hF'c.pow 2).measurable
    fun s hs => hC2 s hs.le
  have hx1 : Integrable (fun x => testF (dist x p)) μ :=
    Integrable.of_bound (hFc.measurable.comp hdm).aestronglyMeasurable D
      (.of_forall fun x => hD _ dist_nonneg)
  have hx2 : Integrable (fun x => testF (dist x p) ^ 2) μ :=
    Integrable.of_bound ((hFc.measurable.comp hdm).pow_const 2).aestronglyMeasurable (D ^ 2)
      (.of_forall fun x => hD2 _ dist_nonneg)
  have hx3 : Integrable (fun x => derivF (dist x p) ^ 2) μ :=
    Integrable.of_bound ((hF'c.measurable.comp hdm).pow_const 2).aestronglyMeasurable (C ^ 2)
      (.of_forall fun x => hC2 _ dist_nonneg)
  have hu : LipschitzWith C fun x => testF (dist x p) := by
    have h1 : LipschitzOnWith C testF (Ici 0) :=
      (convex_Ici 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun r _ => (hasDerivAt_testF r).hasDerivWithinAt) fun r hr => hC r hr
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (h1.dist_le_mul _ (mem_Ici.2 dist_nonneg) _ (mem_Ici.2 dist_nonneg)).trans ?_
    have := hdist.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at this
    gcongr
  have hen := energy_comp_le (μ := μ) hdist (fun x => hasDerivAt_testF (dist x p)) hx3
  have hvar := variance_eq hx1 hx2
  norm_num at hi1 hi2 hi3 hI1 hI2 hI3
  -- the integrals with respect to `ν`
  set I₂ := ∫ s, (∫ r in (0 : ℝ)..s, testF r ^ 2 * r ^ 6) ∂ν with hI₂
  set I₃ := ∫ s, (∫ r in (0 : ℝ)..s, derivF r ^ 2 * r ^ 6) ∂ν with hI₃
  have hE : ∀ s, 0 < s → radE s = -|radE s| := fun s hs => by
    rw [abs_of_nonpos (radE_nonpos hs.le), neg_neg]
  have h1 : ∫ s, primF s ∂ν = -e := by
    have h2 : ∀ᵐ s ∂ν, primF s = -|radE s| - cutA / 7 * (s ^ 7 - 1) := by
      filter_upwards [hν.ae_pos] with s hs
      rw [primF_eq, ← hE s hs]
      ring
    have h3 : ∫ s, (s ^ 7 - 1) ∂ν = 0 := by
      rw [integral_sub hs7 (integrable_const 1), hs7']
      simp
    have h4 : ∫ s, (-|radE s| - cutA / 7 * (s ^ 7 - 1)) ∂ν =
        (∫ s, -|radE s| ∂ν) - ∫ s, cutA / 7 * (s ^ 7 - 1) ∂ν :=
      integral_sub he.neg ((hs7.sub (integrable_const 1)).const_mul _)
    rw [integral_congr_ae h2, h4, integral_neg, integral_const_mul, h3, mul_zero, sub_zero]
  have h2 : besselZero 7 ^ 2 * I₂ - I₃ = besselZero 7 ^ 2 * ∫ s, testF s * primF s ∂ν := by
    rw [hI₂, hI₃, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi2.const_mul _) hi3]
    refine integral_congr_ae (.of_forall fun s => ?_)
    beta_reduce
    rw [← integral_sq_sub_sq, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub]
    · exact intervalIntegral.integral_congr fun r _ => by ring
    · exact (((hFc.pow 2).mul (continuous_pow 6)).const_mul _).intervalIntegrable _ _
    · exact ((hF'c.pow 2).mul (continuous_pow 6)).intervalIntegrable _ _
  have h3 : ∫ s, testF s * primF s ∂ν =
      (∫ s in Icc 0 1, (radF s + cutA) * radG s ∂ν) + cutA * e := by
    have h4 : ∀ᵐ s ∂ν, testF s * primF s =
        (Icc 0 1).indicator (fun s => (radF s + cutA) * radG s) s - cutA * primF s := by
      filter_upwards [hν.ae_pos] with s hs
      rcases le_total s 1 with h | h
      · rw [indicator_of_mem (show s ∈ Icc (0 : ℝ) 1 from ⟨hs.le, h⟩), testF, ite_eq_left h,
          primF_of_le h]
        ring
      · have h5 : (Icc 0 1).indicator (fun s => (radF s + cutA) * radG s) s = 0 := by
          rcases h.eq_or_lt with rfl | h
          · simp
          · exact indicator_of_notMem (fun h6 : s ∈ Icc (0 : ℝ) 1 => not_le.2 h h6.2) _
        rw [h5, testF_of_one_le h]
        ring
    have h5 : Integrable ((Icc 0 1).indicator fun s => (radF s + cutA) * radG s) ν := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact ((continuous_radF.add continuous_const).mul
        continuous_radG).continuousOn.integrableOn_Icc
    have h6 : Integrable primF ν := hi1
    rw [integral_congr_ae h4, integral_sub h5 (h6.const_mul _), integral_const_mul, h1,
      integral_indicator measurableSet_Icc]
    ring
  have hB : 0 ≤ B := by
    refine add_nonneg (setIntegral_nonneg measurableSet_Icc fun s hs =>
      mul_nonneg (radF_add_cutA_nonneg hs) (radG_nonneg hs)) ?_
    have : 0 ≤ cutA / 7 - e := sub_nonneg.2 he1
    positivity
  let W := I₂ - 7 * e ^ 2
  have hW : besselZero 7 ^ 2 * W = I₃ + besselZero 7 ^ 2 * B := by
    have h4 : besselZero 7 ^ 2 * I₂ = I₃ + besselZero 7 ^ 2 * ∫ s, testF s * primF s ∂ν := by
      linarith
    simp only [W, B]
    rw [mul_sub, h4, h3]
    ring
  -- `∫ F̃'² > 0`
  have hI₃0 : 0 < I₃ := by
    rw [hI₃, integral_pos_iff_support_of_nonneg_ae (hν.ae_pos.mono fun s hs => ?_) hi3]
    · have h4 : ∀ᵐ s ∂ν, s ∈ Function.support fun s => ∫ r in (0 : ℝ)..s, derivF r ^ 2 * r ^ 6 := by
        filter_upwards [hν.ae_pos] with s hs
        have h5 : Continuous fun r => derivF r ^ 2 * r ^ 6 := (hF'c.pow 2).mul (continuous_pow 6)
        have h6 : 0 < min s 1 := lt_min hs one_pos
        refine ((intervalIntegral.intervalIntegral_pos_of_pos_on
          (h5.intervalIntegrable 0 (min s 1)) (fun r hr => ?_) h6).trans_le
            (intervalIntegral.integral_mono_interval le_rfl h6.le (min_le_left _ _)
              (.of_forall fun r => ?_) (h5.intervalIntegrable _ _))).ne'
        · have h7 := hr.1
          have h8 : r < 1 := hr.2.trans_le (min_le_right _ _)
          have h9 := radG_pos ⟨h7, h8⟩
          rw [radG_eq] at h9
          have h10 : hyp (9 / 2) ((besselZero 7 * r) ^ 2) ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at h9
            exact lt_irrefl _ h9
          have h11 : derivF r ≠ 0 := by
            rw [derivF, ite_eq_left h8.le]
            exact neg_ne_zero.2 (by positivity)
          positivity
        · simp only [Pi.zero_apply]
          positivity
      refine pos_iff_ne_zero.2 fun h0 => ?_
      obtain ⟨s, h5, h6⟩ := (h4.and (measure_eq_zero_iff_ae_notMem.1 h0)).exists
      exact h6 h5
    · exact intervalIntegral.integral_nonneg hs.le fun r hr => by positivity
  have hW0 : 0 < W := by
    have h4 : 0 < besselZero 7 ^ 2 * W := by
      rw [hW]
      positivity
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h4
  have hv : variance μ (fun x => testF (dist x p)) = 7 * omega 7 * W := by
    have h4 : ∫ s, (∫ r in (0 : ℝ)..s, testF r * r ^ 6) ∂ν = -e := h1
    rw [hvar, hI1, hI2, hV, h4]
    simp only [W]
    field_simp
  refine ⟨W, hW0, ?_, ?_⟩
  · have h4 := hν.integrable_max hV
    have h5 : I₂ ≤ ∫ s, (cutA ^ 2 / 2 + cutA ^ 2 / 7 * max (s ^ 7 - 1) 0) ∂ν :=
      integral_mono_ae hi2 ((integrable_const _).add (h4.1.const_mul _))
        (hν.ae_pos.mono fun s hs => integral_testF_sq_le hs.le)
    rw [integral_add (integrable_const _) (h4.1.const_mul _), integral_const_mul,
      ← (hν.outside_eq hV).1] at h5
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h5
    have h6 : 0 ≤ 7 * e ^ 2 := by positivity
    simp only [W]
    linarith
  · have h4 : 0 < variance μ fun x => testF (dist x p) := by
      rw [hv]
      positivity
    refine (MetricMeasure.firstEigenvalue_le hu h4).trans ?_
    rw [div_le_iff₀ h4]
    refine hen.trans (le_of_eq ?_)
    rw [hI3, hv]
    have h5 : I₃ = besselZero 7 ^ 2 * (W - B) := by linarith
    rw [h5]
    field_simp

end law

/-! ### Closed manifolds -/

variable {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Formula (6.1)** for `X_p`. -/
theorem outside_eq {p : M} {ν : Measure ℝ} (hν : HasRadialLaw 7 (vol 7 M) p ν)
    (hV : (vol 7 M).real univ = omega 7) :
    outside (vol 7 M) p = ∫ s, max (s ^ 7 - 1) 0 ∂ν ∧
      outside (vol 7 M) p = ∫ s, max (1 - s ^ 7) 0 ∂ν := by
  have : IsFiniteMeasure (vol 7 M) := by
    refine ⟨lt_top_iff_ne_top.2 fun h => (omega_pos 7).ne ?_⟩
    rw [← hV, measureReal_def, h, ENNReal.toReal_top]
  exact hν.outside_eq hV

/-- **Lemma 6.2.** -/
theorem lemma_6_2 (hM : IsClosedRicciNonneg 7 M) (hV : (vol 7 M).real univ = omega 7) {p : M}
    {ν : Measure ℝ} (hν : HasRadialLaw 7 (vol 7 M) p ν) :
    let e := ∫ s, |radE s| ∂ν
    let B := (∫ s in Icc 0 1, (radF s + cutA) * radG s ∂ν) + 7 * e * (cutA / 7 - e)
    (∃ W, 0 < W ∧ W ≤ cutA ^ 2 * (1 / 2 + outside (vol 7 M) p / 7) ∧
      firstEigenvalue (vol 7 M) ≤ besselZero 7 ^ 2 * (1 - B / W)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (radF s + cutA) * radG s) ∧ 0 ≤ e ∧ e ≤ cutA / 7 := by
  have := hM.isFiniteMeasure_vol
  exact ⟨hν.firstEigenvalue_le hV, fun s hs => mul_nonneg (radF_add_cutA_nonneg hs)
    (radG_nonneg hs), hν.integral_abs_radE.2⟩

end RicciFlat
