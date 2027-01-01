import LeanHidden.Geodesics
import Geomlib.Spectral.Cheng
import LeanHidden.OnePoint
import LeanHidden.RicciFlat.OneVariable
import LeanHidden.RicciFlat.Weight
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-!
# Proposition 6.5 (Proposition R), the inequality of Cheng in dimension 7, and Remark 6.6

Context: pure mathematics (spectral geometry). If `M⁷` is closed with `Ric ≥ 0`, `V = ω`, and a part
`κ` of the volume is outside the unit ball round some point, then `λ₁ ≤ j² (1 - η(κ))`.
-/

open MeasureTheory Set Filter Metric MetricMeasure
open scoped ENNReal NNReal Topology

noncomputable section

universe w

namespace RicciFlat

variable {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- `D₀ = 1.657857`. -/
def diamBound : ℝ := 1.657857

/-! ### The inequality of Cheng -/

private theorem dist_le_diam (hM : IsClosedRicciNonneg 7 M) (x y : M) :
    dist x y ≤ diam (univ : Set M) := by
  have : CompactSpace M := hM.1
  exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)

private theorem exists_dist_eq_diam
    (hM : IsClosedRicciNonneg 7 M) : ∃ p q : M, dist p q = diam (univ : Set M) ∧ p ≠ q := by
  have : CompactSpace M := hM.1
  have : ConnectedSpace M := hM.2.1
  obtain ⟨⟨p, q⟩, -, h1⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := M × M))
    (continuous_dist (α := M)).continuousOn
  have h2 : ∀ x y : M, dist x y ≤ dist p q := fun x y => h1 (mem_univ (x, y))
  refine ⟨p, q, le_antisymm (dist_le_diam hM p q)
    (diam_le_of_forall_dist_le dist_nonneg fun x _ y _ => h2 x y), ?_⟩
  rintro rfl
  obtain ⟨ν, hν⟩ := exists_hasRadialLaw hM p
  have h3 : ∀ᵐ x ∂vol 7 M, False := (hν.hasRadialProfile.ae_dist_ne 0).mono fun x hx =>
    hx (le_antisymm ((h2 x p).trans_eq (dist_self p)) dist_nonneg)
  have h4 := hM.vol_real_univ_pos
  rw [ae_iff] at h3
  simp only [not_false_eq_true, ofPred_true] at h3
  rw [measureReal_def, h3] at h4
  exact lt_irrefl _ h4

/-- **Cheng's inequality** in dimension 7 (proved, not quoted). -/
theorem cheng_seven (hM : IsClosedRicciNonneg 7 M) :
    firstEigenvalue (vol 7 M) ≤ (2 * besselZero 5 / diam (univ : Set M)) ^ 2 := by
  have := hM.isFiniteMeasure_vol
  obtain ⟨p, q, h1, h2⟩ := exists_dist_eq_diam hM
  obtain ⟨ν, hν⟩ := exists_hasRadialLaw hM p
  obtain ⟨ν', hν'⟩ := exists_hasRadialLaw hM q
  have h3 : vol 7 M ≠ 0 := fun h => by
    have := hM.vol_real_univ_pos
    simp [h] at this
  rw [← h1]
  exact firstEigenvalue_le_of_dist (m := 5) (by norm_num) hν.hasRadialProfile hν'.hasRadialProfile
    h3 h2

/-! ### Proposition 6.5 -/

section law

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] {p : X} {ν : Measure ℝ}

omit [BorelSpace X] in
theorem outside_le_one (hV : μ.real univ = omega 7) (p : X) : outside μ p ≤ 1 := by
  rw [outside, div_le_one (omega_pos 7), ← hV]
  exact measureReal_mono (subset_univ _)

/-- `X_p ≤ (D⁷ - 1) ν((1, ∞))`, if all distances to `p` are at most `D`. -/
theorem HasRadialLaw.outside_le (hν : HasRadialLaw 7 μ p ν) {D : ℝ} (hD : 1 ≤ D)
    (h : ∀ x, dist x p ≤ D) : outside μ p ≤ (D ^ 7 - 1) * ν.real (Ioi 1) := by
  have := hν.isProbabilityMeasure
  have hω := omega_pos 7
  have h1 : {x | 1 < dist x p} = {x | 1 < dist x p ∧ dist x p ≤ D} := by
    ext x
    simp [h x]
  have h2 : μ {x | 1 < dist x p ∧ dist x p ≤ D} ≤
      ENNReal.ofReal (omega 7 * ((D ^ 7 - 1) * ν.real (Ioi 1))) := by
    rw [hν.hasRadialProfile.measure_annulus zero_le_one]
    have hc : Continuous fun r : ℝ => (7 : ℕ) * omega 7 * r ^ (7 - 1) * ν.real (Ioi 1) := by
      fun_prop
    calc ∫⁻ r in Ioc 1 D, ENNReal.ofReal ((7 : ℕ) * omega 7 * r ^ (7 - 1) * ν.real (Ioi r)) ≤
        ∫⁻ r in Ioc 1 D, ENNReal.ofReal ((7 : ℕ) * omega 7 * r ^ (7 - 1) * ν.real (Ioi 1)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun r hr => ENNReal.ofReal_le_ofReal ?_
          have h3 : 0 ≤ r := zero_le_one.trans hr.1.le
          have h4 : ν.real (Ioi r) ≤ ν.real (Ioi 1) := measureReal_mono (Ioi_subset_Ioi hr.1.le)
          gcongr
      _ = ENNReal.ofReal (∫ r in Ioc 1 D, (7 : ℕ) * omega 7 * r ^ (7 - 1) * ν.real (Ioi 1)) := by
          refine (ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc
            ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_))).symm
          have h3 : 0 ≤ r := zero_le_one.trans hr.1.le
          simp only [Pi.zero_apply]
          positivity
      _ = _ := by
          congr 1
          rw [← intervalIntegral.integral_of_le hD, intervalIntegral.integral_mul_const,
            intervalIntegral.integral_const_mul, _root_.integral_pow]
          norm_num
          ring
  rw [outside, div_le_iff₀ hω, h1, measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal ?_ (h2.trans_eq (by ring_nf))
  have : 1 ≤ D ^ 7 := one_le_pow₀ hD
  have h3 : 0 ≤ D ^ 7 - 1 := by linarith
  positivity

/-- Lemma 6.3 and the inequality of Jensen. -/
private theorem le_deficit (hν : HasRadialLaw 7 μ p ν) (hV : μ.real univ = omega 7) {k : ℝ}
    (h0 : 0 ≤ k) (h1 : k ≤ 1 / 2)
    (h2 : k * cutA ≤ 7 * (cutA / 7 - ∫ s, |radE s| ∂ν)) :
    k * cutA ^ 2 / 7 * outside μ p ^ 3 ≤ (∫ s in Icc 0 1, (radF s + cutA) * radG s ∂ν) +
      7 * (∫ s, |radE s| ∂ν) * (cutA / 7 - ∫ s, |radE s| ∂ν) := by
  have := hν.isProbabilityMeasure
  have ha := cutA_pos
  obtain ⟨hi, he0, -⟩ := hν.integral_abs_radE
  have hX := (hν.outside_eq hV).2
  have hiX := (hν.integrable_max hV).2
  have hb : ∀ᵐ s ∂ν, max (1 - s ^ 7) 0 ∈ Icc (0 : ℝ) 1 := hν.ae_pos.mono fun s hs =>
    ⟨le_max_right _ _, max_le (by linarith [pow_pos hs 7]) zero_le_one⟩
  have hi3 : Integrable (fun s : ℝ => max (1 - s ^ 7) 0 ^ 3) ν :=
    Integrable.of_bound (by fun_prop) 1 (hb.mono fun s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1 3)]
      exact pow_le_one₀ hs.1 hs.2)
  -- Jensen
  have h3 : outside μ p ^ 3 ≤ ∫ s, max (1 - s ^ 7) 0 ^ 3 ∂ν := by
    rw [hX]
    exact (convexOn_pow 3).map_integral_le (continuous_pow 3).continuousOn isClosed_Ici
      (hb.mono fun s hs => hs.1) hiX hi3
  -- Lemma 6.3
  have hiA : IntegrableOn (fun s => (radF s + cutA) * radG s) (Icc 0 1) ν :=
    ((continuous_radF.add continuous_const).mul continuous_radG).continuousOn.integrableOn_Icc
  have h4 : ∫ s, k * cutA ^ 2 / 7 * max (1 - s ^ 7) 0 ^ 3 ∂ν ≤
      ∫ s, ((Icc (0 : ℝ) 1).indicator (fun s => (radF s + cutA) * radG s) s +
        k * cutA * |radE s|) ∂ν := by
    refine integral_mono_ae (hi3.const_mul _)
      ((hiA.integrable_indicator measurableSet_Icc).add (hi.const_mul _))
      (hν.ae_pos.mono fun s hs => ?_)
    beta_reduce
    by_cases h : s ≤ 1
    · have h5 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.le, h⟩
      rw [indicator_of_mem h5, max_eq_left (sub_nonneg.2 (pow_le_one₀ hs.le h))]
      exact lemma_6_3 h0 h1 h5
    · have h5 : s ∉ Icc (0 : ℝ) 1 := fun h5 => h h5.2
      rw [indicator_of_notMem h5, max_eq_right
        (sub_nonpos.2 (one_le_pow₀ (not_le.1 h).le)), zero_pow three_ne_zero, mul_zero, zero_add]
      positivity
  rw [integral_const_mul, integral_add (hiA.integrable_indicator measurableSet_Icc)
    (hi.const_mul _), integral_indicator measurableSet_Icc, integral_const_mul] at h4
  calc k * cutA ^ 2 / 7 * outside μ p ^ 3 ≤
      k * cutA ^ 2 / 7 * ∫ s, max (1 - s ^ 7) 0 ^ 3 ∂ν := by gcongr
    _ ≤ _ := h4
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_right h2 he0
      linarith

/-- **Proposition 6.5** for a metric measure space of diameter at most `D₀`. -/
theorem HasRadialLaw.proposition_6_5 (hν : HasRadialLaw 7 μ p ν) (hV : μ.real univ = omega 7)
    (hD : ∀ x, dist x p ≤ diamBound) {κ : ℝ} (h0 : 0 < κ) (hp : κ ≤ outside μ p) :
    firstEigenvalue μ ≤ besselZero 7 ^ 2 *
      (1 - min (κ ^ 3 / (7 + 2 * κ)) (1 / (72 * (diamBound ^ 7 - 1)))) := by
  have := hν.isProbabilityMeasure
  have ha := cutA_pos
  have hj := besselZero_seven_pos
  have hD0 : 2 < diamBound ^ 7 - 1 := by
    rw [diamBound]
    norm_num
  obtain ⟨W, hW0, hW1, hW2⟩ := hν.firstEigenvalue_le hV
  have he1 := hν.integral_abs_radE_le_outside hV
  have he2 : ∫ s, |radE s| ∂ν ≤ cutA / 7 * (1 - ν.real (Ioi 1)) := by
    have h1 : 1 - ν.real (Ioi 1) = ν.real (Iic 1) := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, sub_sub_cancel]
    rw [hν.integral_abs_radE_eq, h1]
    calc ∫ s in Icc 0 1, |radE s| ∂ν ≤ ∫ _ in Icc 0 1, cutA / 7 ∂ν := by
          refine setIntegral_mono_on continuous_radE.abs.continuousOn.integrableOn_Icc
            (integrableOn_const (by simp)) measurableSet_Icc fun s hs => ?_
          refine (abs_radE_le hs).trans ?_
          have := pow_nonneg hs.1 7
          nlinarith
      _ = ν.real (Icc 0 1) * (cutA / 7) := by simp
      _ ≤ cutA / 7 * ν.real (Iic 1) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (measureReal_mono fun s hs => hs.2) (by positivity)
  have hX1 := outside_le_one hV p
  have hX0 := h0.trans_le hp
  have hX2 := hν.outside_le (by rw [diamBound]; norm_num) hD
  set x := outside μ p
  set e := ∫ s, |radE s| ∂ν
  refine hW2.trans ?_
  set B := (∫ s in Icc 0 1, (radF s + cutA) * radG s ∂ν) + 7 * e * (cutA / 7 - e)
  gcongr
  rcases le_total x (1 / 2) with hx | hx
  · refine (min_le_left _ _).trans ?_
    have h1 : 1 / 2 * cutA ^ 2 / 7 * x ^ 3 ≤ B := le_deficit hν hV (by norm_num) le_rfl (by
      nlinarith)
    have h2 : κ ^ 3 / (7 + 2 * κ) ≤ x ^ 3 / (7 + 2 * x) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : κ ^ 2 ≤ x ^ 2 := by gcongr
      have h4 : κ ^ 3 ≤ x ^ 3 := by gcongr
      have h5 := mul_le_mul_of_nonneg_left h3 (mul_pos h0 hX0).le
      linarith
    refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) hW0]
    calc x ^ 3 * W ≤ x ^ 3 * (cutA ^ 2 * (1 / 2 + x / 7)) := by gcongr
      _ = 1 / 2 * cutA ^ 2 / 7 * x ^ 3 * (7 + 2 * x) := by ring
      _ ≤ _ := by gcongr
  · refine (min_le_right _ _).trans ?_
    set N := ν.real (Ioi 1)
    set d := diamBound ^ 7 - 1
    have hd : 0 < d := by linarith
    have h1 : 1 / (2 * d) * cutA ^ 2 / 7 * x ^ 3 ≤ B := by
      refine le_deficit hν hV (by positivity) ?_ ?_
      · exact one_div_le_one_div_of_le two_pos (by linarith)
      · have h2 : 1 / (2 * d) ≤ N := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have h3 := mul_le_mul_of_nonneg_right h2 ha.le
        linarith
    have h2 : (1 / 2) ^ 3 ≤ x ^ 3 := by gcongr
    rw [div_le_div_iff₀ (by positivity) hW0]
    calc 1 * W ≤ cutA ^ 2 * (1 / 2 + 1 / 7) := by
          rw [one_mul]
          exact hW1.trans (by gcongr)
      _ = 1 / (2 * d) * cutA ^ 2 / 7 * (1 / 2) ^ 3 * (72 * d) := by
          field_simp
          norm_num
      _ ≤ 1 / (2 * d) * cutA ^ 2 / 7 * x ^ 3 * (72 * d) := by gcongr
      _ ≤ _ := by gcongr

end law

/-- **Proposition 6.5** (Proposition R). -/
theorem proposition_6_5 (hM : IsClosedRicciNonneg 7 M)
    (hV : (vol 7 M).real univ = omega 7) {κ : ℝ} (h0 : 0 < κ) (_h1 : κ ≤ 1 / 2) {p : M}
    (hp : κ ≤ outside (vol 7 M) p) :
    firstEigenvalue (vol 7 M) ≤ besselZero 7 ^ 2 *
      (1 - min (κ ^ 3 / (7 + 2 * κ)) (1 / (72 * (diamBound ^ 7 - 1)))) := by
  have := hM.isFiniteMeasure_vol
  have hj := besselZero_seven_pos
  rcases le_total (firstEigenvalue (vol 7 M)) (besselZero 7 ^ 2 * 0.99) with h | h
  · refine h.trans ?_
    gcongr
    have h2 : 1 / (72 * (diamBound ^ 7 - 1)) ≤ 0.01 := by
      rw [diamBound]
      norm_num
    linarith [min_le_right (κ ^ 3 / (7 + 2 * κ)) (1 / (72 * (diamBound ^ 7 - 1)))]
  · obtain ⟨ν, hν⟩ := exists_hasRadialLaw hM p
    refine hν.proposition_6_5 hV (fun x => ?_) h0 hp
    obtain ⟨q, q', h2, h3⟩ := exists_dist_eq_diam hM
    have h4 : 0 < diam (univ : Set M) := h2 ▸ dist_pos.2 h3
    refine (dist_le_diam hM x p).trans ?_
    have h6 := h.trans (cheng_seven hM)
    rw [div_pow, le_div_iff₀ (by positivity)] at h6
    have h7 := h6.trans_lt besselZero_five_lt
    have h8 : diam (univ : Set M) ^ 2 < 1.657857 ^ 2 := by
      have : 0 < besselZero 7 ^ 2 * 0.99 := by positivity
      refine lt_of_mul_lt_mul_left (a := besselZero 7 ^ 2 * 0.99) ?_ this.le
      linarith
    exact (lt_of_pow_lt_pow_left₀ 2 (by norm_num) h8).le

/-- The second number in the minimum of Proposition 6.5 is `4.155… · 10⁻⁴`. -/
theorem second_number_bounds : 4.155e-4 < 1 / (72 * (diamBound ^ 7 - 1)) ∧
    1 / (72 * (diamBound ^ 7 - 1)) < 4.156e-4 := by
  rw [diamBound]
  constructor <;> norm_num

/-- The example after Proposition 6.5. -/
theorem proposition_6_5_example
    (hM : IsClosedRicciNonneg 7 M) (hV : (vol 7 M).real univ = omega 7) {p : M}
    (hp : 0.1 ≤ outside (vol 7 M) p) : massNumber 7 M ≤ 8.72286 := by
  have hj := besselZero_seven_pos
  have hω := omega_pos 7
  have h1 := proposition_6_5 hM hV (by norm_num) (by norm_num) hp
  have h2 : min ((0.1 : ℝ) ^ 3 / (7 + 2 * 0.1)) (1 / (72 * (diamBound ^ 7 - 1))) =
      (1 / 1000) / (7 + 2 / 10) := by
    rw [min_eq_left]
    · norm_num
    · rw [diamBound]
      norm_num
  rw [h2] at h1
  have h3 : (omega 7 ^ (1 / (7 : ℕ) : ℝ)) ^ 7 = omega 7 := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hω.le (by norm_num)
  have h4 : massNumber 7 M ^ 14 ≤ (8.72286 : ℝ) ^ 14 := by
    refine le_trans ?_ number_6_5.le
    have h5 : 0 ≤ besselZero 7 ^ 2 * (1 - 1 / 1000 / (7 + 2 / 10)) := by
      have : (0 : ℝ) ≤ 1 - 1 / 1000 / (7 + 2 / 10) := by norm_num
      positivity
    calc massNumber 7 M ^ 14 = (√(firstEigenvalue (vol 7 M)) ^ 2) ^ 7 *
          ((omega 7 ^ (1 / (7 : ℕ) : ℝ)) ^ 7) ^ 2 := by
          rw [massNumber, hV]
          ring
      _ ≤ (besselZero 7 ^ 2 * (1 - 1 / 1000 / (7 + 2 / 10))) ^ 7 * omega 7 ^ 2 := by
          rw [h3]
          gcongr
          exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h1) 2).trans_eq
            (Real.sq_sqrt h5)
      _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4

/-! ### Remark 6.6 -/

section balls

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] {p : X}

/-- The inequality of Bishop and Gromov for balls. -/
private theorem ball_le (h : IsBishopGromovAt 7 μ p) (h0 : ∀ᵐ x ∂μ, dist x p ≠ 0) {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R) :
    μ.real (closedBall p R) * r ^ 7 ≤ μ.real (closedBall p r) * R ^ 7 := by
  have h1 : ∀ R, μ {x | 0 < dist x p ∧ dist x p ≤ R} = μ (closedBall p R) := fun R =>
    measure_congr (Filter.eventuallyEqSet_iff.2 (h0.mono fun x hx =>
      ⟨fun h => h.2, fun h => ⟨dist_nonneg.lt_of_ne' hx, h⟩⟩))
  have h2 := h le_rfl hr (hr.trans_le hR) le_rfl hR
  simp only [h1, zero_pow (by norm_num : 7 ≠ 0), sub_zero] at h2
  have h3 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) h2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (pow_nonneg (hr.le.trans hR) 7)] at h3

/-- A ball has at most the volume of a Euclidean ball. -/
private theorem ball_le_omega (h : IsBishopGromovAt 7 μ p) (h0 : ∀ᵐ x ∂μ, dist x p ≠ 0)
    (hd : HasDensityAt 7 μ p 1) {R : ℝ} (hR : 0 < R) :
    μ.real (closedBall p R) ≤ omega 7 * R ^ 7 := by
  have hω := omega_pos 7
  have h1 : μ.real (closedBall p R) / (omega 7 * R ^ 7) ≤ 1 := by
    refine ge_of_tendsto hd ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have h2 := ball_le h h0 hr.1 hr.2.le
    have h3 := hr.1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h2 hω.le]
  rwa [div_le_one (by positivity)] at h1

private theorem ball_one_eq (hV : μ.real univ = omega 7) (p : X) :
    μ.real (closedBall p 1) = omega 7 * (1 - outside μ p) := by
  have hω := omega_pos 7
  have h1 : {x | 1 < dist x p} = (closedBall p 1)ᶜ := by
    ext x
    simp
  rw [outside, h1, measureReal_compl measurableSet_closedBall, hV]
  field_simp
  ring

/-- The first half: `D⁷ X_p ≤ D⁷ - 1`. -/
private theorem remark_a (h : IsBishopGromovAt 7 μ p) (h0 : ∀ᵐ x ∂μ, dist x p ≠ 0)
    (hd : HasDensityAt 7 μ p 1) (hV : μ.real univ = omega 7) {D : ℝ} (hD0 : 0 < D)
    (hD : ∀ x, dist x p ≤ D) : 1 ≤ (1 - outside μ p) * D ^ 7 := by
  have hω := omega_pos 7
  have h1 : closedBall p D = univ := eq_univ_of_forall hD
  have h2 := ball_le_omega h h0 hd hD0
  rw [h1, hV] at h2
  have h3 : 1 ≤ D := by
    have h4 : 1 ^ 7 ≤ D ^ 7 := by
      rw [one_pow]
      exact le_of_mul_le_mul_left ((mul_one _).trans_le h2) hω
    exact le_of_pow_le_pow_left₀ (by norm_num) hD0.le h4
  have h4 := ball_le h h0 one_pos h3
  rw [h1, hV, ball_one_eq hV, one_pow, mul_assoc] at h4
  exact le_of_mul_le_mul_left h4 hω

/-- The second half: `(D - 1)⁷ (1 - X_q) ≤ X_p`, or one of the two numbers is at least `1/2`. -/
private theorem remark_b {q : X} (h : IsBishopGromovAt 7 μ q) (h0 : ∀ᵐ x ∂μ, dist x q ≠ 0)
    (hV : μ.real univ = omega 7) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hD : 1 + t ≤ dist p q) :
    t ^ 7 * (1 - outside μ q) ≤ outside μ p := by
  have hω := omega_pos 7
  have h1 : ∀ r ∈ Ioo 0 t, r ^ 7 * (1 - outside μ q) ≤ outside μ p := by
    intro r hr
    have h2 := ball_le h h0 hr.1 (hr.2.le.trans ht1)
    have h3 : μ.real (closedBall q r) ≤ μ.real {x | 1 < dist x p} := by
      refine measureReal_mono fun x hx => ?_
      have h4 := dist_triangle_left p q x
      have h5 : dist x q ≤ r := hx
      have h6 := hr.2
      rw [mem_ofPred_eq]
      linarith
    have h4 : r ^ 7 * (1 - outside μ q) ≤ μ.real {x | 1 < dist x p} / omega 7 := by
      rw [le_div_iff₀ hω]
      rw [ball_one_eq hV, one_pow, mul_one] at h2
      linarith
    exact h4
  have h2 : Tendsto (fun r : ℝ => r ^ 7 * (1 - outside μ q)) (𝓝[<] t)
      (𝓝 (t ^ 7 * (1 - outside μ q))) :=
    (((continuous_pow 7).mul continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with r hr
  exact h1 r hr

end balls

/-- **Remark 6.6**, the two directions. -/
theorem remark_6_6 (hM : IsClosedRicciNonneg 7 M)
    (hV : (vol 7 M).real univ = omega 7) :
    (∀ κ p, κ ≤ outside (vol 7 M) p →
      (vol 7 M).real univ ≤ (1 - κ) * (omega 7 * diam (univ : Set M) ^ 7)) ∧
    ∀ c : ℝ, 2 ^ (-7 : ℤ) ≤ c → c < 1 →
      (vol 7 M).real univ ≤ c * (omega 7 * diam (univ : Set M) ^ 7) →
      let y := (c ^ (-(1 / 7) : ℝ) - 1) ^ 7
      ∃ p, y / (1 + y) ≤ outside (vol 7 M) p := by
  have := hM.isFiniteMeasure_vol
  have hω := omega_pos 7
  obtain ⟨p, q, hpq, hne⟩ := exists_dist_eq_diam hM
  have hD0 : 0 < diam (univ : Set M) := hpq ▸ dist_pos.2 hne
  have h0 : ∀ p : M, ∀ᵐ x ∂vol 7 M, dist x p ≠ 0 := fun p => by
    obtain ⟨ν, hν⟩ := exists_hasRadialLaw hM p
    exact hν.hasRadialProfile.ae_dist_ne 0
  refine ⟨fun κ p hκ => ?_, fun c hc0 hc1 hcD => ?_⟩
  · have h1 := remark_a (bishopGromov _ M hM p) (h0 p) (hM.hasDensityAt p) hV hD0
      fun x => dist_le_diam hM x p
    rw [hV]
    have h2 : 1 ≤ (1 - κ) * diam (univ : Set M) ^ 7 := h1.trans (by gcongr)
    linarith [mul_le_mul_of_nonneg_left h2 hω.le]
  · intro y
    have hc : 0 < c := lt_of_lt_of_le (by positivity) hc0
    set t := c ^ (-(1 / 7) : ℝ) with ht
    have ht7 : t ^ 7 = c⁻¹ := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_neg_one]
      norm_num
    have ht0 : 0 < t := Real.rpow_pos_of_pos hc _
    have ht1 : 1 < t := by
      refine lt_of_pow_lt_pow_left₀ 7 ht0.le ?_
      rw [ht7, one_pow]
      exact (one_lt_inv₀ hc).2 hc1
    have ht2 : t ≤ 2 := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) two_pos.le ?_
      rw [ht7]
      refine inv_le_of_inv_le₀ (by positivity) (le_trans (le_of_eq ?_) hc0)
      norm_num
    have hy : 0 < y := pow_pos (sub_pos.2 ht1) 7
    have hDt : t ≤ dist p q := by
      rw [hpq]
      refine le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) hD0.le ?_
      rw [ht7, inv_le_iff_one_le_mul₀ hc]
      rw [hV] at hcD
      refine le_of_mul_le_mul_left (a := omega 7) ?_ hω
      linarith
    by_contra! h
    have h1 := remark_b (p := p) (bishopGromov _ M hM q) (h0 q) hV (sub_pos.2 ht1) (by linarith)
      (by linarith : 1 + (t - 1) ≤ dist p q)
    have h2 := h p
    have h3 := h q
    have h4 : (t - 1) ^ 7 * (1 - y / (1 + y)) < y / (1 + y) := by
      refine lt_of_le_of_lt ?_ (h1.trans_lt h2)
      have : 0 ≤ (t - 1) ^ 7 := hy.le
      gcongr
    have h5 : (t - 1) ^ 7 * (1 - y / (1 + y)) = y / (1 + y) := by
      change y * _ = _
      field_simp
      ring
    exact h4.ne h5

end RicciFlat
