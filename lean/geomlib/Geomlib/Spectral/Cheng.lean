/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.AntitoneWeight
import Geomlib.Analysis.SpecialFunctions.RadialBessel
import Geomlib.Spectral.RadialProfile

/-!
# The inequality of Cheng

If the distances to two points `p` and `q` have densities `n ω r^{n-1} θ(r)` with functions `θ` that
do not increase, then `λ₁ ≤ (2 j / d(p, q))²`, where `j` is the first positive zero of
`J_{n/2 - 1}`. For a closed manifold with `Ric ≥ 0` and two points at the largest distance this is
the inequality of Cheng, `λ₁ ≤ (2 j / diam)²`.

The test function is the first Dirichlet eigenfunction of the Euclidean ball of radius
`d(p, q) / 2`, as a function of the distance to `p`, minus a multiple of the same function for `q`.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

noncomputable section

namespace MetricMeasure

/-! ### The function of one variable -/

section test

variable {m : ℕ} {R : ℝ}

/-- `F(k r)` for `r ≤ R`, and `0` beyond, where `k R` is the first zero of `F`. -/
private def capFun (m : ℕ) (R r : ℝ) : ℝ := radialBessel (m + 2) (besselZero m / R * min r R)

private def capDeriv (m : ℕ) (R r : ℝ) : ℝ :=
  if r < R then besselZero m / R * deriv (radialBessel (m + 2)) (besselZero m / R * r) else 0

private theorem hasDerivAt_scaled (k r : ℝ) :
    HasDerivAt (fun r => radialBessel (m + 2) (k * r)) (k * deriv (radialBessel (m + 2)) (k * r))
      r := by
  have h1 : HasDerivAt (fun r => k * r) k r := by simpa using (hasDerivAt_id r).const_mul k
  have h2 := (hasDerivAt_radialBessel (Nat.succ_pos (m + 1))
    (k * r)).differentiableAt.hasDerivAt.comp r h1
  exact h2.congr_deriv (mul_comm _ _)

private theorem continuous_radialBessel : Continuous (radialBessel (m + 2)) :=
  (contDiff_radialBessel _).continuous

private theorem continuous_deriv_radialBessel : Continuous (deriv (radialBessel (m + 2))) :=
  (contDiff_radialBessel _).continuous_deriv (by norm_num)

private theorem continuous_capFun : Continuous (capFun m R) :=
  continuous_radialBessel.comp (by fun_prop)

private theorem measurable_capDeriv : Measurable (capDeriv m R) := by
  have := (continuous_deriv_radialBessel (m := m)).measurable
  exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

private theorem capFun_of_ge (hm : 0 < m) (hR : 0 < R) {r : ℝ} (hr : R ≤ r) : capFun m R r = 0 := by
  rw [capFun, min_eq_right hr, div_mul_cancel₀ _ hR.ne', radialBessel_add_two_besselZero hm]

private theorem capFun_pos (hm : 0 < m) {r : ℝ} (hr : r ∈ Ico 0 R) : 0 < capFun m R r := by
  have hR : 0 < R := hr.1.trans_lt hr.2
  have hj := besselZero_pos hm
  rw [capFun, min_eq_left hr.2.le]
  refine radialBessel_add_two_pos hm (mul_nonneg (by positivity) hr.1) ?_
  calc besselZero m / R * r < besselZero m / R * R :=
        mul_lt_mul_of_pos_left hr.2 (by positivity)
    _ = besselZero m := div_mul_cancel₀ _ hR.ne'

private theorem capFun_nonneg (hm : 0 < m) (hR : 0 < R) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ capFun m R r := by
  rcases lt_or_ge r R with h | h
  · exact (capFun_pos hm ⟨hr, h⟩).le
  · exact (capFun_of_ge hm hR h).ge

private theorem hasDerivAt_capFun (hm : 0 < m) (hR : 0 < R) {r : ℝ} (hr : r ≠ R) :
    HasDerivAt (capFun m R) (capDeriv m R r) r := by
  rcases hr.lt_or_gt with h | h
  · have h1 : capFun m R =ᶠ[𝓝 r] fun r => radialBessel (m + 2) (besselZero m / R * r) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      rw [capFun, min_eq_left (le_of_lt hs)]
    rw [capDeriv, ite_eq_left h]
    exact (hasDerivAt_scaled _ r).congr_of_eventuallyEq h1
  · have h1 : capFun m R =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact capFun_of_ge hm hR (le_of_lt hs)
    rw [capDeriv, ite_eq_right (not_lt.2 h.le)]
    exact (hasDerivAt_const r _).congr_of_eventuallyEq h1

private theorem exists_lipschitzOnWith (hR : 0 < R) : ∃ C : ℝ≥0,
    LipschitzOnWith C (capFun m R) (Ici 0) ∧ ∀ r, 0 ≤ r → |capDeriv m R r| ≤ C := by
  have h1 : Continuous fun r =>
      besselZero m / R * deriv (radialBessel (m + 2)) (besselZero m / R * r) :=
    continuous_const.mul (continuous_deriv_radialBessel.comp (by fun_prop))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 R) h1.continuousOn
  have h2 : LipschitzOnWith C.toNNReal (fun r => radialBessel (m + 2) (besselZero m / R * r))
      (Icc 0 R) :=
    (convex_Icc 0 R).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun r _ => (hasDerivAt_scaled _ r).hasDerivWithinAt)
      fun r hr => (hC r hr).trans (Real.le_coe_toNNReal C)
  refine ⟨C.toNNReal, ?_, fun r hr => ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun r hr s hs => ?_
    have h3 : ∀ {r : ℝ}, r ∈ Ici (0 : ℝ) → min r R ∈ Icc 0 R := fun hr =>
      ⟨le_min hr hR.le, min_le_right _ _⟩
    refine (h2.dist_le_mul _ (h3 hr) _ (h3 hs)).trans ?_
    gcongr
    rw [Real.dist_eq, Real.dist_eq]
    simpa using abs_min_sub_min_le_max r R s R
  · rw [capDeriv]
    split_ifs with h
    · exact (hC r ⟨hr, h.le⟩).trans (Real.le_coe_toNNReal C)
    · rw [abs_zero]
      exact NNReal.coe_nonneg _

/-- The primitive of `(φ'² - k² φ²) r^{n-1}` is `φ φ' r^{n-1} ≤ 0`. -/
private theorem integral_key_nonpos (hm : 0 < m) (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc 0 R) :
    ∫ r in (0 : ℝ)..t,
      ((besselZero m / R * deriv (radialBessel (m + 2)) (besselZero m / R * r)) ^ 2 -
        (besselZero m / R) ^ 2 * radialBessel (m + 2) (besselZero m / R * r) ^ 2) * r ^ (m + 1) ≤
          0 := by
  have hj := besselZero_pos hm
  have hk : 0 < besselZero m / R := by positivity
  set k := besselZero m / R with hkdef
  have e4 : ∀ r, HasDerivAt (fun r => r ^ (m + 1) * deriv (radialBessel (m + 2)) (k * r))
      (-(k * (r ^ (m + 1) * radialBessel (m + 2) (k * r)))) r := by
    intro r
    have e1 : HasDerivAt (fun r => k * r) k r := by simpa using (hasDerivAt_id r).const_mul k
    have e2 := ((hasDerivAt_radialBessel_flux (Nat.succ_pos (m + 1)) (k * r)).comp r e1).const_mul
      (k ^ (m + 1))⁻¹
    have e3 : (fun r => r ^ (m + 1) * deriv (radialBessel (m + 2)) (k * r)) = fun r =>
        (k ^ (m + 1))⁻¹ * ((fun r => r ^ (m + 2 - 1) * deriv (radialBessel (m + 2)) r) ∘
          fun r => k * r) r := by
      funext r
      simp only [Function.comp_apply, mul_pow, show m + 2 - 1 = m + 1 by lia]
      field_simp
    rw [e3]
    refine e2.congr_deriv ?_
    simp only [mul_pow, show m + 2 - 1 = m + 1 by lia]
    field_simp
  have h0 : ∀ r ∈ Icc 0 R, 0 ≤ radialBessel (m + 2) (k * r) := fun r hr => by
    have := capFun_nonneg hm hR hr.1
    rwa [capFun, min_eq_left hr.2] at this
  have h1 : ∀ r, HasDerivAt (fun r => k * (r ^ (m + 1) * deriv (radialBessel (m + 2)) (k * r)) *
      radialBessel (m + 2) (k * r)) (((k * deriv (radialBessel (m + 2)) (k * r)) ^ 2 -
        k ^ 2 * radialBessel (m + 2) (k * r) ^ 2) * r ^ (m + 1)) r := by
    intro r
    refine (((e4 r).const_mul k).fun_mul (hasDerivAt_scaled k r)).congr_deriv ?_
    ring
  have h2 : Continuous fun r => ((k * deriv (radialBessel (m + 2)) (k * r)) ^ 2 -
      k ^ 2 * radialBessel (m + 2) (k * r) ^ 2) * r ^ (m + 1) := by
    have := continuous_radialBessel (m := m)
    have := continuous_deriv_radialBessel (m := m)
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h1 r) (h2.intervalIntegrable _ _)]
  rw [zero_pow (Nat.succ_ne_zero m), zero_mul, mul_zero, zero_mul, sub_zero]
  have h3 : AntitoneOn (fun r => r ^ (m + 1) * deriv (radialBessel (m + 2)) (k * r)) (Icc 0 R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 R)
      (fun r _ => (e4 r).continuousAt.continuousWithinAt)
      (fun r _ => (e4 r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [(e4 r).deriv, neg_nonpos]
    have h4 := interior_subset hr
    exact mul_nonneg hk.le (mul_nonneg (pow_nonneg h4.1 _) (h0 r h4))
  have h4 := h3 (left_mem_Icc.2 hR.le) ht ht.1
  simp only [zero_pow (Nat.succ_ne_zero m), zero_mul] at h4
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk.le h4) (h0 t ht)

end test

section bound

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] {m : ℕ} {p q : X} {θ θ' : ℝ → ℝ} {R : ℝ}

/-- The function of the distance to one point. -/
private theorem one_point (hm : 0 < m) (hR : 0 < R) (h : HasRadialProfile (m + 2) μ p θ)
    (hμ : μ ≠ 0) :
    Integrable (fun x => capFun m R (dist x p)) μ ∧
    Integrable (fun x => capFun m R (dist x p) ^ 2) μ ∧
    Integrable (fun x => capDeriv m R (dist x p) ^ 2) μ ∧
    0 < ∫ x, capFun m R (dist x p) ∂μ ∧ 0 < ∫ x, capFun m R (dist x p) ^ 2 ∂μ ∧
    ∫ x, capDeriv m R (dist x p) ^ 2 ∂μ ≤
      (besselZero m / R) ^ 2 * ∫ x, capFun m R (dist x p) ^ 2 ∂μ := by
  have hω := omega_pos (m + 2)
  have hdm : Measurable fun x : X => dist x p := (LipschitzWith.dist_left p).continuous.measurable
  have hc := continuous_capFun (m := m) (R := R)
  have hc' := measurable_capDeriv (m := m) (R := R)
  obtain ⟨C, hC1, hC2⟩ := exists_lipschitzOnWith (m := m) hR
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ r, 0 ≤ r → ‖capFun m R r‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 R) hc.continuousOn
    refine ⟨B, fun r hr => ?_⟩
    rcases le_total r R with h | h
    · exact hB r ⟨hr, h⟩
    · rw [capFun_of_ge hm hR h, norm_zero]
      exact (norm_nonneg _).trans (hB 0 (left_mem_Icc.2 hR.le))
  have hi1 : Integrable (fun x => capFun m R (dist x p)) μ :=
    Integrable.of_bound (hc.measurable.comp hdm).aestronglyMeasurable B
      (.of_forall fun x => hB _ dist_nonneg)
  have hi2 : Integrable (fun x => capFun m R (dist x p) ^ 2) μ :=
    Integrable.of_bound ((hc.measurable.comp hdm).pow_const 2).aestronglyMeasurable (B ^ 2)
      (.of_forall fun x => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB _ dist_nonneg) 2)
  have hi3 : Integrable (fun x => capDeriv m R (dist x p) ^ 2) μ :=
    Integrable.of_bound ((hc'.comp hdm).pow_const 2).aestronglyMeasurable (C ^ 2)
      (.of_forall fun x => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC2 _ dist_nonneg) 2)
  -- the integrals over `(0, R)`
  have hI : ∀ {g : ℝ → ℝ}, Measurable g → (∀ r, R < r → g r = 0) → ∫ x, g (dist x p) ∂μ =
      ∫ r in (0 : ℝ)..R, (m + 2 : ℕ) * omega (m + 2) * r ^ (m + 1) * θ r * g r := by
    intro g hg h0
    rw [h.integral_comp_dist hg, intervalIntegral.integral_of_le hR.le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun r hr => ?_
    rw [h0 r (not_le.1 fun h1 => hr.2 ⟨hr.1, h1⟩), mul_zero]
  have hW : IntervalIntegrable (fun r => (m + 2 : ℕ) * omega (m + 2) * r ^ (m + 1) * θ r)
      volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
      (h.integrableOn.mono_set Ioc_subset_Ioi_self)
  have hWnn : ∀ r ∈ Ioc 0 R, 0 ≤ (m + 2 : ℕ) * omega (m + 2) * r ^ (m + 1) * θ r := fun r hr => by
    have h1 := h.nonneg r hr.1
    have h2 := hr.1
    positivity
  obtain ⟨r₀, hr₀, hθ₀⟩ := h.exists_pos hμ
  have hm0 : 0 < min r₀ R := lt_min hr₀ hR
  have hpos : ∀ k : ℕ, 0 < ∫ r in (0 : ℝ)..R, (m + 2 : ℕ) * omega (m + 2) * r ^ (m + 1) * θ r *
      capFun m R r ^ (k + 1) := by
    intro k
    have h1 : IntervalIntegrable (fun r => (m + 2 : ℕ) * omega (m + 2) * r ^ (m + 1) * θ r *
        capFun m R r ^ (k + 1)) volume 0 R := hW.mul_continuousOn (hc.pow _).continuousOn
    refine (intervalIntegral.intervalIntegral_pos_of_pos_on (h1.mono_set ?_) (fun r hr => ?_)
      hm0).trans_le (intervalIntegral.integral_mono_interval le_rfl hm0.le (min_le_right _ _)
        ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_)) h1)
    · rw [uIcc_of_le hm0.le, uIcc_of_le hR.le]
      exact Icc_subset_Icc_right (min_le_right _ _)
    · have h2 : 0 < θ r := hθ₀.trans_le (h.antitone hr.1 hr₀ (hr.2.le.trans (min_le_left _ _)))
      have h3 : 0 < r := hr.1
      have h4 := capFun_pos (m := m) hm ⟨hr.1.le, hr.2.trans_le (min_le_right _ _)⟩
      positivity
    · exact mul_nonneg (hWnn r hr) (pow_nonneg (capFun_nonneg hm hR hr.1.le) _)
  refine ⟨hi1, hi2, hi3, ?_, ?_, ?_⟩
  · rw [hI hc.measurable fun r hr => capFun_of_ge hm hR hr.le]
    simpa using hpos 0
  · rw [hI (hc.measurable.pow_const 2) fun r hr => by rw [capFun_of_ge hm hR hr.le]; simp]
    exact hpos 1
  · rw [hI (hc.measurable.pow_const 2) fun r hr => by rw [capFun_of_ge hm hR hr.le]; simp,
      hI (hc'.pow_const 2) fun r hr => by rw [capDeriv, ite_eq_right (not_lt.2 hr.le)]; simp]
    set k := besselZero m / R with hkdef
    let g : ℝ → ℝ := fun r => ((k * deriv (radialBessel (m + 2)) (k * r)) ^ 2 -
      k ^ 2 * radialBessel (m + 2) (k * r) ^ 2) * r ^ (m + 1)
    have hg : Continuous g := by
      have := continuous_radialBessel (m := m)
      have := continuous_deriv_radialBessel (m := m)
      fun_prop
    have hj2 : IntervalIntegrable (fun r => (m + 2 : ℕ) * omega (m + 2) * r ^ (m + 1) * θ r *
        capFun m R r ^ 2) volume 0 R := hW.mul_continuousOn (hc.pow 2).continuousOn
    have hj3 : IntervalIntegrable (fun r => (m + 2 : ℕ) * omega (m + 2) * r ^ (m + 1) * θ r *
        capDeriv m R r ^ 2) volume 0 R := by
      rw [intervalIntegrable_iff] at hW ⊢
      refine hW.mul_bdd (c := C ^ 2) (hc'.pow_const 2).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun r hr => ?_))
      rw [uIoc_of_le hR.le] at hr
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC2 _ hr.1.le) 2
    have h1 : ∀ r ∈ Ioo 0 R, g r * θ r = ((m + 2 : ℕ) * omega (m + 2))⁻¹ *
        ((m + 2 : ℕ) * omega (m + 2) * r ^ (m + 1) * θ r * capDeriv m R r ^ 2 -
          k ^ 2 * ((m + 2 : ℕ) * omega (m + 2) * r ^ (m + 1) * θ r * capFun m R r ^ 2)) := by
      intro r hr
      simp only [g]
      rw [capFun, min_eq_left hr.2.le, capDeriv, ite_eq_left hr.2, ← hkdef]
      field_simp
    have h2 : IntervalIntegrable (fun r => g r * θ r) volume 0 R := by
      refine ((hj3.sub (hj2.const_mul (k ^ 2))).const_mul
        ((m + 2 : ℕ) * omega (m + 2))⁻¹).congr_uIoo fun r hr => ?_
      rw [uIoo_of_le hR.le] at hr
      exact (h1 r hr).symm
    have h3 := intervalIntegral_mul_antitoneOn_nonpos hR.le (hg.intervalIntegrable _ _)
      (fun t ht => integral_key_nonpos hm hR ht) (h.antitone.mono Ioo_subset_Ioi_self)
      (fun r hr => h.nonneg r hr.1) h2
    have h4 : ∫ r in (0 : ℝ)..R, g r * θ r = ((m + 2 : ℕ) * omega (m + 2))⁻¹ *
        ((∫ r in (0 : ℝ)..R, (m + 2 : ℕ) * omega (m + 2) * r ^ (m + 1) * θ r *
          capDeriv m R r ^ 2) - k ^ 2 * ∫ r in (0 : ℝ)..R,
            (m + 2 : ℕ) * omega (m + 2) * r ^ (m + 1) * θ r * capFun m R r ^ 2) := by
      rw [← intervalIntegral.integral_const_mul (k ^ 2), ← intervalIntegral.integral_sub hj3
        (hj2.const_mul _), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_uIoo fun r hr => ?_
      rw [uIoo_of_le hR.le] at hr
      exact h1 r hr
    rw [h4] at h3
    have h5 := (mul_nonpos_iff_pos_imp_nonpos.1 h3).1 (by positivity)
    linarith

omit [MeasurableSpace X] [BorelSpace X] in
private theorem lipAt_congr {u v : X → ℝ} {x : X} (h : u =ᶠ[𝓝 x] v) : lipAt u x = lipAt v x := by
  refine limsup_congr ?_
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with y hy
  rw [hy, h.eq_of_nhds]

omit [IsFiniteMeasure μ] in
/-- The spheres round `p` are null sets. -/
theorem HasRadialProfile.ae_dist_ne {n : ℕ} (h : HasRadialProfile n μ p θ) (R : ℝ) :
    ∀ᵐ x ∂μ, dist x p ≠ R := by
  have hdm : Measurable fun x : X => dist x p := (LipschitzWith.dist_left p).continuous.measurable
  have h1 : μ.map (fun x => dist x p) {R} = 0 := by
    rw [h.map_dist]
    exact ((withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)) (measure_singleton R)
  rw [Measure.map_apply hdm (measurableSet_singleton R)] at h1
  exact measure_eq_zero_iff_ae_notMem.1 h1

/-- **The inequality of Cheng**: if the distances to `p` and to `q` have densities
`n ω r^{n-1} θ(r)`, `n = m + 2`, with functions `θ` that do not increase, then
`λ₁ ≤ (2 j / d(p, q))²`, where `j` is the first positive zero of `J_{m/2}`. -/
theorem firstEigenvalue_le_of_dist (hm : 0 < m) (hp : HasRadialProfile (m + 2) μ p θ)
    (hq : HasRadialProfile (m + 2) μ q θ') (hμ : μ ≠ 0) (hpq : p ≠ q) :
    firstEigenvalue μ ≤ (2 * besselZero m / dist p q) ^ 2 := by
  have hd : 0 < dist p q := dist_pos.2 hpq
  set R := dist p q / 2 with hRdef
  have hR : 0 < R := by positivity
  have hk : 2 * besselZero m / dist p q = besselZero m / R := by
    rw [hRdef]
    field_simp
  rw [hk]
  obtain ⟨hu1, hu2, hu3, hu4, hu5, hu6⟩ := one_point hm hR hp hμ
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩ := one_point hm hR hq hμ
  obtain ⟨C, hC, -⟩ := exists_lipschitzOnWith (m := m) hR
  have hL : ∀ p : X, LipschitzWith C fun x => capFun m R (dist x p) := fun p => by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (hC.dist_le_mul _ (mem_Ici.2 dist_nonneg) _ (mem_Ici.2 dist_nonneg)).trans ?_
    have := (LipschitzWith.dist_left p).dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at this
    gcongr
  have hdc : ∀ p : X, Continuous fun x : X => dist x p := fun p =>
    (LipschitzWith.dist_left p).continuous
  -- the two balls are disjoint
  have hdis : ∀ x, dist x p < R → R < dist x q := fun x hx => by
    have := dist_triangle_left p q x
    linarith
  have h0 : ∀ x, dist x p < R → capFun m R (dist x q) = 0 := fun x hx =>
    capFun_of_ge hm hR (hdis x hx).le
  have h0' : ∀ x, dist x q < R → capFun m R (dist x p) = 0 := fun x hx =>
    capFun_of_ge hm hR (not_lt.1 fun h => lt_asymm hx (hdis x h))
  set c := (∫ x, capFun m R (dist x p) ∂μ) / ∫ x, capFun m R (dist x q) ∂μ with hc
  let f : X → ℝ := fun x => capFun m R (dist x p) - c * capFun m R (dist x q)
  have hf : LipschitzWith (C + ‖c‖₊ * C) f := (hL p).sub ((lipschitzWith_smul c).comp (hL q))
  have hsq : ∀ x, f x ^ 2 = capFun m R (dist x p) ^ 2 + c ^ 2 * capFun m R (dist x q) ^ 2 := by
    intro x
    have h1 : capFun m R (dist x p) * capFun m R (dist x q) = 0 := by
      rcases lt_or_ge (dist x p) R with h | h
      · rw [h0 x h, mul_zero]
      · rw [capFun_of_ge hm hR h, zero_mul]
    simp only [f]
    linear_combination (-2 * c) * h1
  -- the variance
  have hi1 : Integrable f μ := hu1.sub (hv1.const_mul c)
  have hi2 : Integrable (fun x => f x ^ 2) μ := by
    simp only [hsq]
    exact hu2.add (hv2.const_mul _)
  have hvar : variance μ f = (∫ x, capFun m R (dist x p) ^ 2 ∂μ) +
      c ^ 2 * ∫ x, capFun m R (dist x q) ^ 2 ∂μ := by
    have h1 : ∫ x, f x ∂μ = 0 := by
      have h2 : ∫ x, f x ∂μ = (∫ x, capFun m R (dist x p) ∂μ) -
          ∫ x, c * capFun m R (dist x q) ∂μ := integral_sub hu1 (hv1.const_mul c)
      rw [h2, integral_const_mul, hc, div_mul_cancel₀ _ hv4.ne', sub_self]
    rw [variance_eq hi1 hi2, h1]
    simp only [hsq]
    rw [integral_add hu2 (hv2.const_mul _), integral_const_mul]
    simp
  have hvar0 : 0 < variance μ f := by
    rw [hvar]
    positivity
  -- the energy
  have hsqe : ∀ a : ℝ, ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := fun a => by
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
  have hen : energy μ f ≤ ∫ x, (capDeriv m R (dist x p) ^ 2 +
      c ^ 2 * capDeriv m R (dist x q) ^ 2) ∂μ := by
    have h1 : ∫⁻ x, lipAt f x ^ 2 ∂μ ≤ ∫⁻ x, ENNReal.ofReal (capDeriv m R (dist x p) ^ 2 +
        c ^ 2 * capDeriv m R (dist x q) ^ 2) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hp.ae_dist_ne R, hq.ae_dist_ne R] with x hx1 hx2
      rcases hx1.lt_or_gt with h | h
      · have h2 : f =ᶠ[𝓝 x] fun x => capFun m R (dist x p) := by
          filter_upwards [(isOpen_lt (hdc p) continuous_const).mem_nhds h] with y hy
          simp only [f]
          rw [h0 y hy, mul_zero, sub_zero]
        rw [lipAt_congr h2]
        calc lipAt (fun x => capFun m R (dist x p)) x ^ 2 ≤ ‖capDeriv m R (dist x p)‖ₑ ^ 2 := by
              gcongr
              exact lipAt_comp_le (LipschitzWith.dist_left p) (hasDerivAt_capFun hm hR hx1)
          _ ≤ _ := by
              rw [hsqe]
              exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
      · have h2 : f =ᶠ[𝓝 x] fun x => -(c * capFun m R (dist x q)) := by
          filter_upwards [(isOpen_lt continuous_const (hdc p)).mem_nhds h] with y hy
          simp only [f]
          rw [capFun_of_ge hm hR (le_of_lt hy), zero_sub]
        rw [lipAt_congr h2]
        calc lipAt (fun x => -(c * capFun m R (dist x q))) x ^ 2 ≤
            ‖-(c * capDeriv m R (dist x q))‖ₑ ^ 2 := by
              gcongr
              exact lipAt_comp_le (ψ := fun r => -(c * capFun m R r)) (LipschitzWith.dist_left q)
                ((hasDerivAt_capFun hm hR hx2).const_mul c).fun_neg
          _ ≤ _ := by
              rw [hsqe, neg_sq, mul_pow]
              exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))
    have h2 : Integrable (fun x => capDeriv m R (dist x p) ^ 2 +
        c ^ 2 * capDeriv m R (dist x q) ^ 2) μ := hu3.add (hv3.const_mul _)
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => by positivity)
      h2.aestronglyMeasurable]
    exact ENNReal.toReal_mono h2.lintegral_lt_top.ne h1
  rw [integral_add hu3 (hv3.const_mul _), integral_const_mul] at hen
  refine (firstEigenvalue_le hf hvar0).trans ?_
  rw [div_le_iff₀ hvar0, hvar]
  have h2 : c ^ 2 * ∫ x, capDeriv m R (dist x q) ^ 2 ∂μ ≤
      c ^ 2 * ((besselZero m / R) ^ 2 * ∫ x, capFun m R (dist x q) ^ 2 ∂μ) := by gcongr
  linarith

end bound

/-! ### An example

The measure with the density `n ω x^{n-1} (1 - x)^{n-1}` on `[0, 1]`, seen from `0` and from `1`. -/

private def twoPoint (n : ℕ) (r : ℝ) : ℝ := if r ≤ 1 then (1 - r) ^ (n - 1) else 0

private def twoPointMeasure (n : ℕ) : Measure ℝ := (volume.restrict (Ioi 0)).withDensity
  fun r => ENNReal.ofReal (n * omega n * r ^ (n - 1) * twoPoint n r)

private theorem measurable_twoPoint (n : ℕ) : Measurable (twoPoint n) :=
  Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

private theorem twoPoint_nonneg (n : ℕ) (r : ℝ) : 0 ≤ twoPoint n r := by
  rw [twoPoint]
  split_ifs with h
  · exact pow_nonneg (sub_nonneg.2 h) _
  · exact le_rfl

private theorem antitoneOn_twoPoint (n : ℕ) : AntitoneOn (twoPoint n) (Ioi 0) := by
  intro r _ s _ hrs
  by_cases h : s ≤ 1
  · rw [twoPoint, twoPoint, ite_eq_left h, ite_eq_left (hrs.trans h)]
    exact pow_le_pow_left₀ (sub_nonneg.2 h) (by linarith) _
  · rw [twoPoint, ite_eq_right h]
    exact twoPoint_nonneg n r

private theorem twoPointMeasure_eq {n : ℕ} (hn : 1 < n) :
    twoPointMeasure n = volume.withDensity ((Icc 0 1).indicator
      fun r => ENNReal.ofReal (n * omega n * (r * (1 - r)) ^ (n - 1))) := by
  have hn' : n - 1 ≠ 0 := by lia
  rw [twoPointMeasure, ← withDensity_indicator measurableSet_Ioi]
  congr 1
  funext r
  by_cases h0 : r ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem h0, twoPoint]
    by_cases h1 : r ≤ 1
    · have h2 : r ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt h0, h1⟩
      rw [ite_eq_left h1, indicator_of_mem h2, mul_pow]
      ring_nf
    · have h2 : r ∉ Icc (0 : ℝ) 1 := fun h => h1 h.2
      rw [ite_eq_right h1, indicator_of_notMem h2, mul_zero, ENNReal.ofReal_zero]
  · rw [indicator_of_notMem h0]
    by_cases h1 : r ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem h1, le_antisymm (not_lt.1 h0) h1.1, zero_mul, zero_pow hn', mul_zero,
        ENNReal.ofReal_zero]
    · rw [indicator_of_notMem h1]

private theorem ae_mem_Icc {n : ℕ} (hn : 1 < n) : ∀ᵐ x ∂twoPointMeasure n, x ∈ Icc (0 : ℝ) 1 := by
  rw [twoPointMeasure_eq hn, withDensity_indicator measurableSet_Icc]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)

private theorem hasRadialProfile_zero {n : ℕ} (hn : 1 < n) :
    HasRadialProfile n (twoPointMeasure n) 0 (twoPoint n) := by
  refine ⟨antitoneOn_twoPoint n, fun r _ => twoPoint_nonneg n r, ?_⟩
  have h1 : (fun x : ℝ => dist x 0) =ᵐ[twoPointMeasure n] id := by
    filter_upwards [ae_mem_Icc hn] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1, id]
  rw [Measure.map_congr h1, Measure.map_id, twoPointMeasure]

private theorem hasRadialProfile_one {n : ℕ} (hn : 1 < n) :
    HasRadialProfile n (twoPointMeasure n) 1 (twoPoint n) := by
  refine ⟨antitoneOn_twoPoint n, fun r _ => twoPoint_nonneg n r, ?_⟩
  have h1 : (fun x : ℝ => dist x 1) =ᵐ[twoPointMeasure n] fun x => 1 - x := by
    filter_upwards [ae_mem_Icc hn] with x hx
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx.2)]
  have h2 : MeasurePreserving (fun x : ℝ => 1 - x) := volume.measurePreserving_sub_left 1
  rw [Measure.map_congr h1]
  change _ = twoPointMeasure n
  rw [twoPointMeasure_eq hn]
  refine Measure.ext fun s hs => ?_
  have hm : Measurable ((Icc (0 : ℝ) 1).indicator
      fun r => ENNReal.ofReal (n * omega n * (r * (1 - r)) ^ (n - 1))) :=
    Measurable.indicator (by fun_prop) measurableSet_Icc
  rw [Measure.map_apply h2.measurable hs, withDensity_apply _ (h2.measurable hs),
    withDensity_apply _ hs, ← h2.setLIntegral_comp_preimage hs hm]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ Icc (0 : ℝ) 1
  · have h3 : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [indicator_of_mem h, indicator_of_mem h3]
    ring_nf
  · have h3 : 1 - x ∉ Icc (0 : ℝ) 1 := fun h1 => h ⟨by linarith [h1.2], by linarith [h1.1]⟩
    rw [indicator_of_notMem h, indicator_of_notMem h3]

private theorem isFiniteMeasure_twoPointMeasure {n : ℕ} (hn : 1 < n) :
    IsFiniteMeasure (twoPointMeasure n) := by
  rw [twoPointMeasure_eq hn, withDensity_indicator measurableSet_Icc]
  have h1 : Continuous fun r : ℝ => n * omega n * (r * (1 - r)) ^ (n - 1) := by fun_prop
  exact isFiniteMeasure_withDensity_ofReal h1.continuousOn.integrableOn_Icc.2

private theorem twoPointMeasure_ne_zero {n : ℕ} (hn : 1 < n) : twoPointMeasure n ≠ 0 := by
  have hω := omega_pos n
  intro h
  rw [twoPointMeasure, withDensity_eq_zero_iff (by
    have := measurable_twoPoint n
    fun_prop)] at h
  have h1 : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self h,
      ae_restrict_mem measurableSet_Ioo] with r hr hr1
    have h2 : 0 < n * omega n * r ^ (n - 1) * twoPoint n r := by
      have h3 : 0 < 1 - r := sub_pos.2 hr1.2
      have h4 := hr1.1
      rw [twoPoint, ite_eq_left hr1.2.le]
      positivity
    exact (ENNReal.ofReal_pos.2 h2).ne' hr
  rw [ae_iff] at h1
  simp at h1

example : firstEigenvalue (twoPointMeasure 7) ≤ (2 * besselZero 5) ^ 2 := by
  have h7 : 1 < 7 := by norm_num
  have := isFiniteMeasure_twoPointMeasure h7
  simpa using firstEigenvalue_le_of_dist (m := 5) (by norm_num) (hasRadialProfile_zero h7)
    (hasRadialProfile_one h7) (twoPointMeasure_ne_zero h7) zero_ne_one

end MetricMeasure
