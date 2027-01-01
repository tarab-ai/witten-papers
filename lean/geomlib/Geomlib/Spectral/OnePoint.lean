/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.AntitoneWeight
import Geomlib.Analysis.SpecialFunctions.RadialCut
import Geomlib.Spectral.RadialProfile

/-!
# An upper bound for the lowest eigenvalue from the volume of balls round one point

Let the distance to `p` have the density `n ω r^{n-1} θ(r)` with `θ ≤ d`, where `θ` does not
increase. Then `λ₁ ≤ j² (d ω / V)^{2/n}`, where `j` is the first positive zero of `J_{n/2}` and `V`
is the volume. The test function is the radial eigenfunction of the ball of volume `V` in the space
of density `d`, as a function of the distance to `p`. If there is equality, then `θ = d` up to the
radius of this ball.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

noncomputable section

namespace MetricMeasure

/-! ### The test function -/

section test

variable {n : ℕ} {R : ℝ}

/-- The flux `r^{n-1} F'(k r)`. -/
private theorem hasDerivAt_flux (hn : 0 < n) {k : ℝ} (hk : 0 < k) (r : ℝ) :
    HasDerivAt (fun r => r ^ (n - 1) * deriv (radialBessel n) (k * r))
      (-(k * (r ^ (n - 1) * radialBessel n (k * r)))) r := by
  have h1 : HasDerivAt (fun r => k * r) k r := by simpa using (hasDerivAt_id r).const_mul k
  have h2 := ((hasDerivAt_radialBessel_flux hn (k * r)).comp r h1).const_mul (k ^ (n - 1))⁻¹
  have hk' : k ^ (n - 1) ≠ 0 := by positivity
  have h3 : (fun r => r ^ (n - 1) * deriv (radialBessel n) (k * r)) = fun r =>
      (k ^ (n - 1))⁻¹ * ((fun r => r ^ (n - 1) * deriv (radialBessel n) r) ∘ fun r => k * r) r := by
    funext r
    simp only [Function.comp_apply, mul_pow]
    field_simp
  rw [h3]
  refine h2.congr_deriv ?_
  rw [mul_pow]
  field_simp

private theorem deriv_radialBessel_zero (hn : 0 < n) : deriv (radialBessel n) 0 = 0 := by
  rw [deriv_radialBessel_eq hn]
  simp

/-- `n ω ∫₀^R ψ r^{n-1} dr = -F(j) ω Rⁿ`. -/
private theorem integral_radialCut (hn : 0 < n) (hR : 0 < R) (c : ℝ) :
    ∫ r in (0 : ℝ)..R, n * c * r ^ (n - 1) * radialCut n R r =
      -radialBessel n (besselZero n) * (c * R ^ n) := by
  have hk : 0 < besselZero n / R := div_pos (besselZero_pos hn) hR
  set k := besselZero n / R with hkdef
  have h1 : ∀ r ∈ uIcc 0 R, HasDerivAt (fun r => -(n * c / k) *
      (r ^ (n - 1) * deriv (radialBessel n) (k * r)) - radialBessel n (besselZero n) * (c * r ^ n))
      (n * c * r ^ (n - 1) * radialCut n R r) r := by
    intro r hr
    rw [uIcc_of_le hR.le] at hr
    refine (((hasDerivAt_flux hn hk r).const_mul _).fun_sub
      (((hasDerivAt_pow n r).const_mul c).const_mul _)).congr_deriv ?_
    rw [radialCut, ite_eq_left hr.2, ← hkdef]
    field_simp
  have h2 : Continuous fun r => n * c * r ^ (n - 1) * radialCut n R r := by
    have := continuous_radialCut hn hR
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (h2.intervalIntegrable _ _), hkdef,
    besselZero_div_mul_self hR, deriv_radialBessel_besselZero hn, mul_zero (besselZero n / R),
    deriv_radialBessel_zero hn, zero_pow hn.ne']
  ring

/-- The primitive of `(ψ'² - k² ψ (ψ + F(j))) r^{n-1}` is `ψ ψ' r^{n-1} ≤ 0`. -/
private theorem integral_key_nonpos (hn : 0 < n) (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc 0 R) :
    ∫ r in (0 : ℝ)..t, (radialCutDeriv n R r ^ 2 - (besselZero n / R) ^ 2 *
      (radialCut n R r ^ 2 + radialBessel n (besselZero n) * radialCut n R r)) *
        r ^ (n - 1) ≤ 0 := by
  have hk : 0 < besselZero n / R := div_pos (besselZero_pos hn) hR
  set k := besselZero n / R with hkdef
  have h1 : ∀ r ∈ uIcc 0 t, HasDerivAt (fun r => radialCut n R r *
      (k * (r ^ (n - 1) * deriv (radialBessel n) (k * r))))
      ((radialCutDeriv n R r ^ 2 - k ^ 2 * (radialCut n R r ^ 2 +
        radialBessel n (besselZero n) * radialCut n R r)) * r ^ (n - 1)) r := by
    intro r hr
    rw [uIcc_of_le ht.1] at hr
    have hrR : r ≤ R := hr.2.trans ht.2
    refine ((hasDerivAt_radialCut hn hR r).fun_mul
      ((hasDerivAt_flux hn hk r).const_mul k)).congr_deriv ?_
    rw [radialCut, ite_eq_left hrR, radialCutDeriv, ite_eq_left hrR, ← hkdef]
    ring
  have h2 : IntervalIntegrable (fun r => (radialCutDeriv n R r ^ 2 - k ^ 2 * (radialCut n R r ^ 2 +
      radialBessel n (besselZero n) * radialCut n R r)) * r ^ (n - 1)) volume 0 t := by
    have h3 : Continuous fun r => ((k * deriv (radialBessel n) (k * r)) ^ 2 - k ^ 2 *
        (radialCut n R r ^ 2 + radialBessel n (besselZero n) * radialCut n R r)) * r ^ (n - 1) := by
      have := continuous_radialCut hn hR
      have := continuous_deriv_radialBessel n
      fun_prop
    refine (h3.intervalIntegrable 0 t).congr fun r hr => ?_
    rw [uIoc_of_le ht.1] at hr
    simp only [radialCutDeriv, ite_eq_left (hr.2.trans ht.2), ← hkdef]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 h2, mul_zero k,
    deriv_radialBessel_zero hn, mul_zero, mul_zero, mul_zero, sub_zero]
  refine mul_nonpos_of_nonneg_of_nonpos (radialCut_nonneg hn hR ht.1) ?_
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [mul_zero k, deriv_radialBessel_zero hn, mul_zero, mul_zero]
  have h4 : k * deriv (radialBessel n) (k * t) ≤ 0 := by
    rcases ht.2.eq_or_lt with rfl | h5
    · rw [hkdef, besselZero_div_mul_self hR, deriv_radialBessel_besselZero hn, mul_zero]
    · have := radialCutDeriv_neg hn ⟨h0, h5⟩
      rw [radialCutDeriv, ite_eq_left h5.le] at this
      exact this.le
  have h5 : 0 ≤ t ^ (n - 1) := pow_nonneg ht.1 _
  calc k * (t ^ (n - 1) * deriv (radialBessel n) (k * t)) =
      t ^ (n - 1) * (k * deriv (radialBessel n) (k * t)) := by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h5 h4

end test

/-! ### The bound -/

section bound

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] {n : ℕ} {p : X} {θ : ℝ → ℝ} {d : ℝ}

private theorem intervalIntegral_pos {g : ℝ → ℝ} {R a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ R) (hg : IntervalIntegrable g volume 0 R) (h0 : ∀ r ∈ Ioc 0 R, 0 ≤ g r)
    (h1 : ∀ r ∈ Ioo a b, 0 < g r) : 0 < ∫ r in (0 : ℝ)..R, g r := by
  have h2 : IntervalIntegrable g volume a b := by
    refine hg.mono_set ?_
    rw [uIcc_of_le hab.le, uIcc_of_le (ha.trans (hab.le.trans hb))]
    exact Icc_subset_Icc ha hb
  refine (intervalIntegral.intervalIntegral_pos_of_pos_on h2 h1 hab).trans_le ?_
  exact intervalIntegral.integral_mono_interval ha hab.le hb
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall h0)) hg

omit [IsFiniteMeasure μ] in
private theorem HasRadialProfile.integral_eq (h : HasRadialProfile n μ p θ) {R : ℝ} (hR : 0 < R)
    {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ r, R < r → g r = 0) :
    ∫ x, g (dist x p) ∂μ = ∫ r in (0 : ℝ)..R, n * omega n * r ^ (n - 1) * θ r * g r := by
  rw [h.integral_comp_dist hg, intervalIntegral.integral_of_le hR.le]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun r hr => ?_
  rw [h0 r (not_le.1 fun h1 => hr.2 ⟨hr.1, h1⟩), mul_zero]

private theorem firstEigenvalue_core (hn : 0 < n) (h : HasRadialProfile n μ p θ)
    (hd : ∀ r, 0 < r → θ r ≤ d) (hμ : μ ≠ 0) {R : ℝ} (hR : 0 < R)
    (hV : d * omega n * R ^ n = μ.real univ) :
    firstEigenvalue μ ≤ (besselZero n / R) ^ 2 ∧
      ((∃ r ∈ Ioo 0 R, θ r < d) → firstEigenvalue μ < (besselZero n / R) ^ 2) ∧
      ∀ B η : ℝ, 0 ≤ η → (∀ r, 0 ≤ r → radialCut n R r ≤ B) →
        (1 - η) * (besselZero n / R) ^ 2 ≤ firstEigenvalue μ →
        ∫ r in (0 : ℝ)..R, n * omega n * r ^ (n - 1) * radialCut n R r * (d - θ r) ≤
          η * B * μ.real univ := by
  have hω := omega_pos n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hV0 : 0 < μ.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (by simpa using hμ) (measure_ne_top _ _)
  have hk : 0 < besselZero n / R := div_pos (besselZero_pos hn) hR
  have hdist : LipschitzWith 1 fun x : X => dist x p := LipschitzWith.dist_left p
  have hdm : Measurable fun x : X => dist x p := hdist.continuous.measurable
  have hψc := continuous_radialCut hn hR
  have hψ'm := measurable_radialCutDeriv n R
  obtain ⟨C, hC⟩ := exists_bound_radialCutDeriv n R
  obtain ⟨B, hB⟩ := exists_bound_radialCut hn hR
  -- the integrals over `X`
  have hi1 : Integrable (fun x => radialCut n R (dist x p)) μ :=
    Integrable.of_bound (hψc.measurable.comp hdm).aestronglyMeasurable B
      (.of_forall fun x => hB _ dist_nonneg)
  have hi2 : Integrable (fun x => radialCut n R (dist x p) ^ 2) μ :=
    Integrable.of_bound ((hψc.measurable.comp hdm).pow_const 2).aestronglyMeasurable (B ^ 2)
      (.of_forall fun x => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB _ dist_nonneg) 2)
  have hi3 : Integrable (fun x => radialCutDeriv n R (dist x p) ^ 2) μ :=
    Integrable.of_bound ((hψ'm.comp hdm).pow_const 2).aestronglyMeasurable (C ^ 2)
      (.of_forall fun x => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC _ dist_nonneg) 2)
  have hu : LipschitzWith C fun x => radialCut n R (dist x p) := by
    have h1 : LipschitzOnWith C (radialCut n R) (Ici 0) :=
      (convex_Ici 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun r _ => (hasDerivAt_radialCut hn hR r).hasDerivWithinAt) fun r hr => hC r hr
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (h1.dist_le_mul _ (mem_Ici.2 dist_nonneg) _ (mem_Ici.2 dist_nonneg)).trans ?_
    have := hdist.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at this
    gcongr
  have hen := energy_comp_le (μ := μ) hdist
    (fun x => hasDerivAt_radialCut (n := n) hn hR (dist x p)) hi3
  have hvar := variance_eq hi1 hi2
  -- the integrals over `(0, R)`
  have hW : IntervalIntegrable (fun r => n * omega n * r ^ (n - 1) * θ r) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
      (h.integrableOn.mono_set Ioc_subset_Ioi_self)
  have hW0 : ∀ r, 0 < r → 0 ≤ n * omega n * r ^ (n - 1) := fun r hr => by positivity
  have hj1 : IntervalIntegrable (fun r => n * omega n * r ^ (n - 1) * θ r * radialCut n R r)
      volume 0 R := hW.mul_continuousOn hψc.continuousOn
  have hj2 : IntervalIntegrable (fun r => n * omega n * r ^ (n - 1) * θ r * radialCut n R r ^ 2)
      volume 0 R := hW.mul_continuousOn (hψc.pow 2).continuousOn
  have hj3 : IntervalIntegrable
      (fun r => n * omega n * r ^ (n - 1) * θ r * radialCutDeriv n R r ^ 2)
      volume 0 R := by
    rw [intervalIntegrable_iff] at hW ⊢
    refine hW.mul_bdd (c := C ^ 2) (hψ'm.pow_const 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun r hr => ?_))
    rw [uIoc_of_le hR.le] at hr
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC _ hr.1.le) 2
  have hI1 := h.integral_eq hR hψc.measurable fun r hr => radialCut_of_ge hR hr.le
  have hI2 := h.integral_eq hR (hψc.measurable.pow_const 2) fun r hr => by
    rw [radialCut_of_ge hR hr.le, zero_pow two_ne_zero]
  have hI3 := h.integral_eq hR (hψ'm.pow_const 2) fun r hr => by
    rw [radialCutDeriv_of_gt hr, zero_pow two_ne_zero]
  -- the key estimate `∫ ψ'² ≤ k² ∫ ψ (ψ + F(j))`
  have hK1 : IntervalIntegrable (fun r => radialCutDeriv n R r ^ 2) volume 0 R := by
    refine (intervalIntegrable_const (c := (C : ℝ) ^ 2)).mono_fun'
      (hψ'm.pow_const 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun r hr => ?_))
    rw [uIoc_of_le hR.le] at hr
    beta_reduce
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC _ hr.1.le) 2
  have hK2 : IntervalIntegrable (fun r => (radialCutDeriv n R r ^ 2 - (besselZero n / R) ^ 2 *
      (radialCut n R r ^ 2 + radialBessel n (besselZero n) * radialCut n R r)) * r ^ (n - 1))
      volume 0 R := by
    refine (hK1.sub ?_).mul_continuousOn (continuous_pow _).continuousOn
    exact (by fun_prop : Continuous fun r => (besselZero n / R) ^ 2 * (radialCut n R r ^ 2 +
      radialBessel n (besselZero n) * radialCut n R r)).intervalIntegrable _ _
  have hK3 := (hj3.sub ((hj2.add (hj1.const_mul (radialBessel n (besselZero n)))).const_mul
    ((besselZero n / R) ^ 2)))
  have hK4 : ∀ r, (radialCutDeriv n R r ^ 2 - (besselZero n / R) ^ 2 * (radialCut n R r ^ 2 +
      radialBessel n (besselZero n) * radialCut n R r)) * r ^ (n - 1) * θ r = (n * omega n)⁻¹ *
      (n * omega n * r ^ (n - 1) * θ r * radialCutDeriv n R r ^ 2 - (besselZero n / R) ^ 2 *
        (n * omega n * r ^ (n - 1) * θ r * radialCut n R r ^ 2 + radialBessel n (besselZero n) *
          (n * omega n * r ^ (n - 1) * θ r * radialCut n R r))) := fun r => by
    field_simp
  have hK5 := intervalIntegral_mul_antitoneOn_nonpos hR.le hK2
    (fun t ht => integral_key_nonpos hn hR ht) (h.antitone.mono Ioo_subset_Ioi_self)
    (fun r hr => h.nonneg r hr.1) (by simpa only [hK4] using hK3.const_mul _)
  simp only [hK4] at hK5
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hj3
    ((hj2.add (hj1.const_mul _)).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hj2 (hj1.const_mul _), intervalIntegral.integral_const_mul,
    ← hI1, ← hI2, ← hI3] at hK5
  have hA := (mul_nonpos_iff_pos_imp_nonpos.1 hK5).1 (by positivity)
  -- the mean value of `ψ`
  have hj4 : IntervalIntegrable (fun r => n * (d * omega n) * r ^ (n - 1) * radialCut n R r)
      volume 0 R := by
    have : Continuous fun r => n * (d * omega n) * r ^ (n - 1) * radialCut n R r := by fun_prop
    exact this.intervalIntegrable _ _
  have hU : -radialBessel n (besselZero n) * μ.real univ - ∫ x, radialCut n R (dist x p) ∂μ =
      ∫ r in (0 : ℝ)..R, n * omega n * r ^ (n - 1) * radialCut n R r * (d - θ r) := by
    rw [← hV, ← integral_radialCut hn hR, hI1, ← intervalIntegral.integral_sub hj4 hj1]
    exact intervalIntegral.integral_congr fun r _ => by ring
  have hj5 : IntervalIntegrable (fun r => n * omega n * r ^ (n - 1) * radialCut n R r * (d - θ r))
      volume 0 R := by
    refine (hj4.sub hj1).congr fun r _ => ?_
    ring
  have hU0 : ∀ r ∈ Ioc 0 R, 0 ≤ n * omega n * r ^ (n - 1) * radialCut n R r * (d - θ r) :=
    fun r hr => mul_nonneg (mul_nonneg (hW0 r hr.1) (radialCut_nonneg hn hR hr.1.le))
      (sub_nonneg.2 (hd r hr.1))
  have hU1 : 0 ≤ -radialBessel n (besselZero n) * μ.real univ -
      ∫ x, radialCut n R (dist x p) ∂μ := by
    rw [hU]
    rw [intervalIntegral.integral_of_le hR.le]
    exact setIntegral_nonneg measurableSet_Ioc hU0
  -- positivity near `0`
  obtain ⟨r₀, hr₀, hθ₀⟩ := h.exists_pos hμ
  have hm0 : 0 < min r₀ R := lt_min hr₀ hR
  have hWpos : ∀ r ∈ Ioo 0 (min r₀ R), 0 < n * omega n * r ^ (n - 1) * θ r := fun r hr => by
    have h1 : 0 < θ r := hθ₀.trans_le (h.antitone hr.1 hr₀ (hr.2.le.trans (min_le_left _ _)))
    have h2 : 0 < r := hr.1
    positivity
  have hWnn : ∀ r ∈ Ioc 0 R, 0 ≤ n * omega n * r ^ (n - 1) * θ r := fun r hr =>
    mul_nonneg (hW0 r hr.1) (h.nonneg r hr.1)
  have hU2 : 0 < ∫ x, radialCut n R (dist x p) ∂μ := by
    rw [hI1]
    exact intervalIntegral_pos le_rfl hm0 (min_le_right _ _) hj1
      (fun r hr => mul_nonneg (hWnn r hr) (radialCut_nonneg hn hR hr.1.le))
      fun r hr => mul_pos (hWpos r hr)
        (radialCut_pos hn ⟨hr.1.le, hr.2.trans_le (min_le_right _ _)⟩)
  have hA0 : 0 < ∫ x, radialCutDeriv n R (dist x p) ^ 2 ∂μ := by
    rw [hI3]
    exact intervalIntegral_pos le_rfl hm0 (min_le_right _ _) hj3
      (fun r hr => mul_nonneg (hWnn r hr) (sq_nonneg _))
      fun r hr => mul_pos (hWpos r hr)
        (sq_pos_of_neg (radialCutDeriv_neg hn ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩))
  -- the Rayleigh quotient
  have hU3 : (∃ r ∈ Ioo 0 R, θ r < d) →
      0 < -radialBessel n (besselZero n) * μ.real univ - ∫ x, radialCut n R (dist x p) ∂μ := by
    rintro ⟨r₁, hr₁, hθ₁⟩
    rw [hU]
    refine intervalIntegral_pos hr₁.1.le hr₁.2 le_rfl hj5 hU0 fun r hr => ?_
    have h1 : θ r < d := (h.antitone hr₁.1 (hr₁.1.trans hr.1) hr.1.le).trans_lt hθ₁
    have h2 : 0 < r := hr₁.1.trans hr.1
    have h3 := radialCut_pos (n := n) hn ⟨h2.le, hr.2⟩
    have h4 : 0 < d - θ r := sub_pos.2 h1
    positivity
  have hray : ∀ hv : 0 < variance μ fun x => radialCut n R (dist x p),
      firstEigenvalue μ ≤ (∫ x, radialCutDeriv n R (dist x p) ^ 2 ∂μ) /
        variance μ fun x => radialCut n R (dist x p) := fun hv =>
    (firstEigenvalue_le hu hv).trans (div_le_div_of_nonneg_right hen hv.le)
  have hB2 : ∀ B, (∀ r, 0 ≤ r → radialCut n R r ≤ B) →
      ∫ x, radialCut n R (dist x p) ^ 2 ∂μ ≤ B * ∫ x, radialCut n R (dist x p) ∂μ := fun B hB' => by
    rw [← integral_const_mul]
    refine integral_mono hi2 (hi1.const_mul B) fun x => ?_
    beta_reduce
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hB' _ dist_nonneg) (radialCut_nonneg hn hR dist_nonneg)
  rw [← hU]
  generalize (∫ x, radialCutDeriv n R (dist x p) ^ 2 ∂μ) = A at *
  generalize (∫ x, radialCut n R (dist x p) ^ 2 ∂μ) = U₂ at *
  generalize (∫ x, radialCut n R (dist x p) ∂μ) = U₁ at *
  generalize (variance μ fun x => radialCut n R (dist x p)) = v at *
  generalize radialBessel n (besselZero n) = c at *
  generalize besselZero n / R = k at *
  have hk2 : 0 < k ^ 2 := by positivity
  have h1 : k ^ 2 * v - k ^ 2 * (U₂ + c * U₁) =
      k ^ 2 * (U₁ / μ.real univ * (-c * μ.real univ - U₁)) := by
    rw [hvar]
    field_simp
    ring
  have h2 : 0 ≤ k ^ 2 * (U₁ / μ.real univ * (-c * μ.real univ - U₁)) := by positivity
  have h3 : A ≤ k ^ 2 * v := by linarith
  have hv : 0 < v := (mul_pos_iff_of_pos_left hk2).1 (hA0.trans_le h3)
  refine ⟨(hray hv).trans ((div_le_iff₀ hv).2 h3), fun hθ => (hray hv).trans_lt ?_,
    fun B η hη hB' hl => ?_⟩
  · have h4 := hU3 hθ
    have h5 : 0 < k ^ 2 * (U₁ / μ.real univ * (-c * μ.real univ - U₁)) := by positivity
    rw [div_lt_iff₀ hv]
    linarith
  · have h4 := (le_div_iff₀ hv).1 (hl.trans (hray hv))
    have h5 : v ≤ B * U₁ := by
      rw [hvar]
      have h6 : 0 ≤ U₁ ^ 2 / μ.real univ := by positivity
      linarith [hB2 B hB']
    have h6 : k ^ 2 * (U₁ / μ.real univ * (-c * μ.real univ - U₁)) ≤ k ^ 2 * (η * (B * U₁)) := by
      have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hk2.le hη)
      linarith
    have h7 := le_of_mul_le_mul_left h6 hk2
    rw [div_mul_eq_mul_div, div_le_iff₀ hV0] at h7
    refine le_of_mul_le_mul_left (a := U₁) ?_ hU2
    linarith

/-- The radius `R` with `d ω Rⁿ = V`. -/
private theorem sq_div_eq (hn : 0 < n) {R V c j : ℝ} (hR : 0 < R) (hV0 : 0 < V)
    (hV : c * R ^ n = V) : (j / R) ^ 2 = j ^ 2 * (c / V) ^ (2 / n : ℝ) := by
  have hc : c / V = (R ^ n)⁻¹ := by
    have : 0 < R ^ n := by positivity
    rw [← hV]
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp only [zero_mul] at hV
      exact hV0.ne hV
    field_simp
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [hc, Real.inv_rpow (by positivity), ← Real.rpow_natCast R n, ← Real.rpow_mul hR.le,
    mul_div_cancel₀ _ hn', div_pow, Real.rpow_two, div_eq_mul_inv]

/-- **The bound with one point**: if the distance to `p` has the density `n ω r^{n-1} θ(r)` with a
function `θ ≤ d` that does not increase, then `λ₁ ≤ j² (d ω / V)^{2/n}`. -/
theorem firstEigenvalue_le_of_hasRadialProfile (hn : 0 < n) (h : HasRadialProfile n μ p θ)
    (hd : ∀ r, 0 < r → θ r ≤ d) (hμ : μ ≠ 0) :
    firstEigenvalue μ ≤ besselZero n ^ 2 * (d * omega n / μ.real univ) ^ (2 / n : ℝ) := by
  have hω := omega_pos n
  have hV0 : 0 < μ.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (by simpa using hμ) (measure_ne_top _ _)
  obtain ⟨r₀, hr₀, hθ₀⟩ := h.exists_pos hμ
  have hd0 : 0 < d := hθ₀.trans_le (hd r₀ hr₀)
  have hR : 0 < (μ.real univ / (d * omega n)) ^ (n⁻¹ : ℝ) := by positivity
  have hV : d * omega n * ((μ.real univ / (d * omega n)) ^ (n⁻¹ : ℝ)) ^ n = μ.real univ := by
    rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
    field_simp
  rw [← sq_div_eq hn hR hV0 hV]
  exact (firstEigenvalue_core hn h hd hμ hR hV).1

/-- If there is equality, the profile is that of a ball: `θ = d` on `(0, R)` with
`d ω Rⁿ = V`. -/
theorem HasRadialProfile.eq_of_firstEigenvalue_eq (hn : 0 < n) (h : HasRadialProfile n μ p θ)
    (hd : ∀ r, 0 < r → θ r ≤ d) (hμ : μ ≠ 0)
    (he : firstEigenvalue μ = besselZero n ^ 2 * (d * omega n / μ.real univ) ^ (2 / n : ℝ))
    {R : ℝ} (hR : 0 < R) (hV : d * omega n * R ^ n = μ.real univ) :
    ∀ r ∈ Ioo 0 R, θ r = d := by
  have hV0 : 0 < μ.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (by simpa using hμ) (measure_ne_top _ _)
  intro r hr
  by_contra! h1
  have h2 := (firstEigenvalue_core hn h hd hμ hR hV).2.1 ⟨r, hr, (hd r hr.1).lt_of_ne h1⟩
  rw [he, ← sq_div_eq hn hR hV0 hV] at h2
  exact lt_irrefl _ h2

/-- **Stability of the case of equality**: if `λ₁ ≥ (1 - η) j² / R²` with `d ω Rⁿ = V`, then the
profile satisfies `θ(r) ≥ d - C η` for `r < R`, where `C` does not depend on the space. -/
theorem exists_sub_le_of_le_firstEigenvalue (hn : 0 < n) {R : ℝ} (hR : 0 < R) (d : ℝ) {r : ℝ}
    (hr : r ∈ Ioo 0 R) : ∃ C : ℝ, 0 < C ∧ ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {p : X} {θ : ℝ → ℝ},
      HasRadialProfile n μ p θ → (∀ r, 0 < r → θ r ≤ d) → μ ≠ 0 →
      d * omega n * R ^ n = μ.real univ → ∀ η, 0 ≤ η →
      (1 - η) * (besselZero n / R) ^ 2 ≤ firstEigenvalue μ → d - θ r ≤ C * η := by
  have hω := omega_pos n
  have hψc := continuous_radialCut hn hR
  obtain ⟨B, hB⟩ := exists_bound_radialCut hn hR
  have hB' : ∀ r, 0 ≤ r → radialCut n R r ≤ B := fun r hr => (le_abs_self _).trans (hB r hr)
  have hB0 : 0 < B := (radialCut_pos hn ⟨le_rfl, hR⟩).trans_le (hB' 0 le_rfl)
  have hg : Continuous fun s => n * omega n * s ^ (n - 1) * radialCut n R s := by fun_prop
  have hc : 0 < ∫ s in r..R, n * omega n * s ^ (n - 1) * radialCut n R s := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hg.intervalIntegrable _ _)
      (fun s hs => ?_) hr.2
    have h1 : 0 < s := hr.1.trans hs.1
    have h2 := radialCut_pos hn ⟨h1.le, hs.2⟩
    positivity
  refine ⟨B * (|d| * omega n * R ^ n + 1) / ∫ s in r..R, n * omega n * s ^ (n - 1) *
    radialCut n R s, by positivity, ?_⟩
  intro X _ _ _ μ _ p θ h hd hμ hV η hη hl
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have h1 := (firstEigenvalue_core hn h hd hμ hR hV).2.2 B η hη hB' hl
  have hW : IntervalIntegrable (fun r => n * omega n * r ^ (n - 1) * θ r) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
      (h.integrableOn.mono_set Ioc_subset_Ioi_self)
  have hi : IntervalIntegrable (fun s => n * omega n * s ^ (n - 1) * radialCut n R s * (d - θ s))
      volume 0 R := by
    refine ((hg.mul_const d).intervalIntegrable 0 R |>.sub
      (hW.mul_continuousOn hψc.continuousOn)).congr fun r _ => ?_
    ring
  have h2 : (d - θ r) * ∫ s in r..R, n * omega n * s ^ (n - 1) * radialCut n R s ≤
      ∫ s in r..R, n * omega n * s ^ (n - 1) * radialCut n R s * (d - θ s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr.2.le
      ((hg.intervalIntegrable _ _).const_mul _) (hi.mono_set ?_) fun s hs => ?_
    · rw [uIcc_of_le hr.2.le, uIcc_of_le hR.le]
      exact Icc_subset_Icc hr.1.le le_rfl
    · have h3 : 0 < s := hr.1.trans_le hs.1
      have h4 := radialCut_nonneg hn hR h3.le
      have h5 : θ s ≤ θ r := h.antitone hr.1 h3 hs.1
      rw [mul_comm]
      gcongr
  have h3 : ∫ s in r..R, n * omega n * s ^ (n - 1) * radialCut n R s * (d - θ s) ≤
      ∫ s in (0 : ℝ)..R, n * omega n * s ^ (n - 1) * radialCut n R s * (d - θ s) := by
    refine intervalIntegral.integral_mono_interval hr.1.le hr.2.le le_rfl
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => ?_)) hi
    have h4 := radialCut_nonneg hn hR hs.1.le
    have h5 := hs.1
    have h6 := sub_nonneg.2 (hd s hs.1)
    beta_reduce
    positivity
  have h4 : μ.real univ ≤ |d| * omega n * R ^ n + 1 := by
    rw [← hV]
    have h5 : d * omega n * R ^ n ≤ |d| * omega n * R ^ n := by
      gcongr
      exact le_abs_self d
    linarith
  calc _ ≤ η * B * μ.real univ := h2.trans (h3.trans h1)
    _ ≤ η * B * (|d| * omega n * R ^ n + 1) := by gcongr
    _ = _ := by ring

/-- **The bound from the inequality of Bishop and Gromov** for annuli round `p`, and the density `d`
of the point `p`. -/
theorem firstEigenvalue_le_of_isBishopGromovAt (hn : 0 < n) (h : IsBishopGromovAt n μ p)
    (hd : HasDensityAt n μ p d) (hμ : μ ≠ 0) :
    firstEigenvalue μ ≤ besselZero n ^ 2 * (d * omega n / μ.real univ) ^ (2 / n : ℝ) := by
  obtain ⟨θ, h1, h2, -⟩ := h.exists_hasRadialProfile hn hd
  exact firstEigenvalue_le_of_hasRadialProfile hn h1 h2 hμ

/-- Example: for the ball of radius `R` in `ℝⁿ` the bound is `j² / R²`, the lowest eigenvalue for
functions of the distance to the centre. -/
theorem firstEigenvalue_closedBall_le {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    firstEigenvalue (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) ≤
      (besselZero n / R) ^ 2 := by
  have hV : (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).real univ =
      1 * omega n * R ^ n := by
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, measureReal_def,
      Measure.addHaar_closedBall _ _ hR.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), omega, measureReal_def]
    ring
  have hω := omega_pos n
  have hV0 : 0 < 1 * omega n * R ^ n := by positivity
  have hμ : volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ≠ 0 := by
    intro h0
    rw [h0] at hV
    simp only [measureReal_zero, Pi.zero_apply] at hV
    linarith
  have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) :=
    ⟨by simpa using measure_closedBall_lt_top⟩
  have h1 := firstEigenvalue_le_of_hasRadialProfile hn (hasRadialProfile_closedBall hn hR.le)
    (d := 1) (fun r _ => by split_ifs; exacts [le_rfl, zero_le_one]) hμ
  rwa [← sq_div_eq hn hR (hV ▸ hV0) hV.symm] at h1

end bound

end MetricMeasure
