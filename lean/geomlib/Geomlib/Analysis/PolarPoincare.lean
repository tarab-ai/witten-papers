/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SpecialFunctions.BesselZeroBounds
import Geomlib.Spectral.Circle

/-!
# An inequality of Poincaré in polar coordinates

Let `G r θ`, `0 ≤ r ≤ R`, be a Lipschitz function in the polar coordinates `r`, `θ` that has the
period `T ≤ 2π / 3` in the angle `θ`, the period `T / 2` for `r = R`, and the mean value zero with
respect to `r dr dθ`. Then

`(j / R)² ∫∫ G² r dθ dr ≤ ∫∫ ((∂_r G)² + (∂_θ G)² / r²) r dθ dr`,

where `j = 3.8317…` is the first zero of the Bessel function `J₁`.

The function `G` is the sum of its mean over the angle, of an even part with the period `T / 2`, and
of an odd part that changes its sign under `θ ↦ θ + T / 2`. For the mean this is the inequality of
Poincaré for radial functions. For the even part without its mean, Wirtinger's inequality gives
`∫ (∂_θ G)² ≥ (4π / T)² ∫ G² ≥ 36 ∫ G²`, and `36 > j²`. The odd part is zero for `r = R`, the factor
in Wirtinger's inequality is `(2π / T)² ≥ 9`, and `mul_integral_sq_mul_le` gives the constant
`16 > j²`.

## Main statements

* `PolarPoincare.mul_integral_angularSq_le`: the inequality.
* `PolarPoincare.mul_integral_sq_mul_le`: `(16 / R²) ∫ h² r ≤ ∫ (h'² r + 9 h² / r)` for a function
  with `h 0 = h R = 0`.
* `PolarPoincare.besselZero_two_mem_Ioo`: `3.8317 < j < 3.8318`.
-/

open MeasureTheory Set Filter intervalIntegral MetricMeasure
open scoped NNReal Topology

noncomputable section

namespace PolarPoincare

/-! ### Functions of one variable -/

/-- A bounded measurable function is integrable on an interval. -/
theorem intervalIntegrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) {a b C : ℝ}
    (h : ∀ x ∈ uIoc a b, |f x| ≤ C) : IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  exact (h x hx).trans (le_abs_self C)

/-- **Wirtinger's inequality** with the mean over one period, on the interval `[0, L]`. -/
theorem mul_integral_sub_mean_sq_le {v : ℝ → ℝ} {K : ℝ≥0} (hv : LipschitzWith K v) {L : ℝ}
    (hL : 0 < L) (hper : Function.Periodic v L) {a : ℝ} (ha : L * a = ∫ x in 0..L, v x) :
    (2 * Real.pi / L) ^ 2 * ∫ x in 0..L, (v x - a) ^ 2 ≤ ∫ x in 0..L, deriv v x ^ 2 := by
  obtain ⟨c, p, h⟩ := hv.exists_mul_integral_sub_sq_le hL hper
  have hvc := hv.continuous
  have hper1 : Function.Periodic (fun x => (v x - c) ^ 2) L := fun x => by simp only [hper x]
  have hper2 : Function.Periodic (fun x => deriv v x ^ 2) L := fun x => by
    simp only
    rw [← deriv_comp_add_const, funext hper]
  have h1 := hper1.intervalIntegral_add_eq p 0
  have h2 := hper2.intervalIntegral_add_eq p 0
  rw [zero_add] at h1 h2
  rw [h1, h2] at h
  refine le_trans ?_ h
  gcongr
  -- the mean is the best constant
  have h3 : ∫ x in 0..L, (v x - c) ^ 2 = (∫ x in 0..L, (v x - a) ^ 2) + L * (a - c) ^ 2 := by
    have h4 (x : ℝ) : (v x - c) ^ 2 =
        (v x - a) ^ 2 + (2 * (a - c) * v x + ((a - c) ^ 2 - 2 * (a - c) * a)) := by ring
    simp only [h4]
    rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, ← ha, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h3]
  have : 0 ≤ L * (a - c) ^ 2 := by positivity
  linarith

/-- **A Dirichlet problem on a sector**: for a Lipschitz function with `h 0 = h R = 0` one has
`16 / R² ∫ h² r dr ≤ ∫ h'² r dr + 9 ∫ h² / r dr`. For the proof put `q = 3 - 4 (r/R)²`; then
`r (h' - h q / r)² ≥ 0`, the function `h² q` vanishes at both ends, and `r q' + q² ≤ 9 - 16 (r/R)²`.
-/
theorem mul_integral_sq_mul_le {h : ℝ → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h) {R : ℝ} (hR : 0 < R)
    (h0 : h 0 = 0) (h1 : h R = 0) :
    16 / R ^ 2 * ∫ r in 0..R, h r ^ 2 * r ≤
      (∫ r in 0..R, deriv h r ^ 2 * r) + 9 * ∫ r in 0..R, h r ^ 2 / r := by
  have hc := hh.continuous
  have hb (r : ℝ) (hr : r ∈ uIoc 0 R) : 0 < r ∧ r ≤ R ∧ |h r| ≤ K * r ∧ |deriv h r| ≤ K := by
    rw [uIoc_of_le hR.le] at hr
    refine ⟨hr.1, hr.2, ?_, norm_deriv_le_of_lipschitz hh⟩
    have := hh.dist_le_mul r 0
    rwa [h0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hr.1] at this
  have hi1 : IntervalIntegrable (fun r => deriv h r ^ 2 * r) volume 0 R := by
    refine intervalIntegrable_of_bound (C := K ^ 2 * R) (by fun_prop) fun r hr => ?_
    obtain ⟨h2, h3, -, h5⟩ := hb r hr
    rw [abs_mul, abs_pow, abs_of_pos h2]
    gcongr
  have hi2 : IntervalIntegrable (fun r => h r ^ 2 / r) volume 0 R := by
    refine intervalIntegrable_of_bound (C := K ^ 2 * R) (by fun_prop) fun r hr => ?_
    obtain ⟨h2, h3, h4, -⟩ := hb r hr
    rw [abs_div, abs_pow, abs_of_pos h2, div_le_iff₀ h2]
    calc |h r| ^ 2 ≤ (K * r) ^ 2 := by gcongr
      _ = K ^ 2 * r * r := by ring
      _ ≤ K ^ 2 * R * r := by gcongr
  have hi3 : IntervalIntegrable (fun r => h r ^ 2 * r) volume 0 R :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  -- the function `h² q`
  let q : ℝ → ℝ := fun r => 3 - 4 / R ^ 2 * r ^ 2
  have hq (r : ℝ) : HasDerivAt q (-(8 * r / R ^ 2)) r := by
    refine (((hasDerivAt_pow 2 r).const_mul (4 / R ^ 2)).const_sub 3).congr_deriv ?_
    norm_num
    ring
  have hqc : ContDiff ℝ 1 q := by fun_prop
  have hac : AbsolutelyContinuousOnInterval (fun r => h r * h r * q r) 0 R := by
    have h2 := (hh.lipschitzOnWith (s := uIcc 0 R)).absolutelyContinuousOnInterval
    exact (h2.fun_mul h2).fun_mul hqc.contDiffOn.absolutelyContinuousOnInterval
  have h2 := hac.integral_deriv_eq_sub
  rw [h0, h1] at h2
  simp only [zero_mul, sub_self] at h2
  have h3 : 0 ≤ ∫ r in 0..R, (deriv h r ^ 2 * r + 9 * (h r ^ 2 / r) - 16 / R ^ 2 * (h r ^ 2 * r) -
      deriv (fun r => h r * h r * q r) r) := by
    refine integral_nonneg_of_ae_restrict hR.le ?_
    filter_upwards [ae_restrict_of_ae hh.ae_differentiableAt,
      ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne volume 0)]
      with r hd hr hr0
    have hr1 : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    have h4 : HasDerivAt (fun r => h r * h r * q r)
        ((deriv h r * h r + h r * deriv h r) * q r + h r * h r * -(8 * r / R ^ 2)) r :=
      (hd.hasDerivAt.mul hd.hasDerivAt).mul (hq r)
    rw [h4.deriv]
    have h5 : r ^ 2 ≤ R ^ 2 := by
      have := hr.2
      gcongr
    have h6 : deriv h r ^ 2 * r + 9 * (h r ^ 2 / r) - 16 / R ^ 2 * (h r ^ 2 * r) -
        ((deriv h r * h r + h r * deriv h r) * q r + h r * h r * -(8 * r / R ^ 2)) =
        (deriv h r * r - h r * q r) ^ 2 / r +
          16 * h r ^ 2 * r * (R ^ 2 - r ^ 2) / R ^ 4 := by
      simp only [q]
      field_simp
      ring
    change (0 : ℝ) ≤ _
    rw [h6]
    have : 0 ≤ R ^ 2 - r ^ 2 := by linarith
    positivity
  rw [integral_sub ((hi1.add (hi2.const_mul 9)).sub (hi3.const_mul _))
    hac.intervalIntegrable_deriv, h2, integral_sub (hi1.add (hi2.const_mul 9)) (hi3.const_mul _),
    integral_add hi1 (hi2.const_mul 9), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h3
  linarith

/-- The first zero `3.8317…` of `J₁`. -/
theorem besselZero_two_mem_Ioo : besselZero 2 ∈ Ioo (3.8317 : ℝ) 3.8318 := by
  have h0 (k : ℕ) (a : ℚ) (ha : |a ^ 2| ≤ 50) :
      |radialBessel (2 + 2 + 2 * k) a - horner (2 + k) (a ^ 2) 30 0| ≤ 1 / 10 ^ 20 := by
    have h1 := abs_hyp_sub_horner_le (c := 2 + k) (u := a ^ 2)
      (by linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]) ha
    have h2 : (((2 + 2 + 2 * k : ℕ) : ℝ) / 2) = ((2 + k : ℚ) : ℝ) := by
      push_cast
      ring
    rw [radialBessel_eq_hyp (by lia), h2]
    exact_mod_cast h1
  refine ⟨lt_besselZero_of_forall_pos (by norm_num) 7 (by norm_num) fun k hk => ?_, ?_⟩
  · have h1 : ∀ k < 7, 1 / 10 ^ 20 < horner (2 + (k : ℕ)) (3.8317 ^ 2) 30 0 := by
      decide +kernel
    have h2 : ((1 / 10 ^ 20 : ℚ) : ℝ) < horner (2 + (k : ℕ)) (3.8317 ^ 2) 30 0 := by
      exact_mod_cast h1 k hk
    have h3 := (abs_le.1 (h0 k 3.8317 (by norm_num [abs_of_nonneg]))).1
    push_cast at h2 h3 ⊢
    norm_num at h2 h3 ⊢
    linarith
  · have h1 : horner 2 (3.8318 ^ 2) 30 0 < -(1 / 10 ^ 20) := by decide +kernel
    have h2 : (horner 2 (3.8318 ^ 2) 30 0 : ℝ) < ((-(1 / 10 ^ 20) : ℚ) : ℝ) := by
      exact_mod_cast h1
    have h3 := (abs_le.1 (h0 0 3.8318 (by norm_num [abs_of_nonneg]))).2
    refine (besselZero_mem_Ioo (a := 0) (by norm_num) (by simp) (by norm_num) ?_).2
    push_cast at h2 h3 ⊢
    norm_num at h2 h3 ⊢
    linarith

/-! ### Functions of the two polar coordinates -/

/-- A function `G r θ` with the Lipschitz constant `K` in `r` and `K |r|` in `θ`, for example a
Lipschitz function on the plane in polar coordinates. -/
structure IsPolarLipschitz (K : ℝ≥0) (G : ℝ → ℝ → ℝ) : Prop where
  continuous : Continuous (Function.uncurry G)
  radial : ∀ θ, LipschitzWith K fun r => G r θ
  angular : ∀ r, LipschitzWith (K * ‖r‖₊) (G r)

namespace IsPolarLipschitz

variable {K K' : ℝ≥0} {G H : ℝ → ℝ → ℝ}

/-- A translate in the angle. -/
theorem comp_add (hG : IsPolarLipschitz K G) (c : ℝ) : IsPolarLipschitz K fun r θ => G r (θ + c) :=
  ⟨hG.continuous.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2 + c)),
    fun θ => hG.radial (θ + c), fun r => LipschitzWith.of_dist_le_mul fun x y => by
      simpa using (hG.angular r).dist_le_mul (x + c) (y + c)⟩

/-- Half the sum. -/
theorem half_add (hG : IsPolarLipschitz K G) (hH : IsPolarLipschitz K H) :
    IsPolarLipschitz K fun r θ => (G r θ + H r θ) / 2 := by
  refine ⟨?_, fun θ => LipschitzWith.of_dist_le_mul fun x y => ?_,
    fun r => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · have h1 := hG.continuous
    have h2 := hH.continuous
    exact (h1.add h2).div_const 2
  · have h1 := (hG.radial θ).dist_le_mul x y
    have h2 := (hH.radial θ).dist_le_mul x y
    rw [Real.dist_eq] at h1 h2 ⊢
    rw [show (G x θ + H x θ) / 2 - (G y θ + H y θ) / 2 =
      ((G x θ - G y θ) + (H x θ - H y θ)) / 2 by ring, abs_div, abs_two]
    linarith [abs_add_le (G x θ - G y θ) (H x θ - H y θ)]
  · have h1 := (hG.angular r).dist_le_mul x y
    have h2 := (hH.angular r).dist_le_mul x y
    rw [Real.dist_eq] at h1 h2 ⊢
    rw [show (G r x + H r x) / 2 - (G r y + H r y) / 2 =
      ((G r x - G r y) + (H r x - H r y)) / 2 by ring, abs_div, abs_two]
    linarith [abs_add_le (G r x - G r y) (H r x - H r y)]

/-- The negative. -/
theorem neg (hG : IsPolarLipschitz K G) : IsPolarLipschitz K fun r θ => -G r θ :=
  ⟨hG.continuous.neg, fun θ => LipschitzWith.of_dist_le_mul fun x y => by
    simpa [dist_neg_neg] using (hG.radial θ).dist_le_mul x y,
    fun r => LipschitzWith.of_dist_le_mul fun x y => by
      simpa [dist_neg_neg] using (hG.angular r).dist_le_mul x y⟩

/-- The derivative in `r` is a measurable function of the two variables. -/
theorem measurable_deriv_radial (hG : IsPolarLipschitz K G) :
    Measurable fun p : ℝ × ℝ => deriv (fun r => G r p.2) p.1 := by
  have h1 : Continuous (Function.uncurry fun θ r => G r θ) :=
    hG.continuous.comp continuous_swap
  exact (measurable_deriv_with_param h1).comp measurable_swap

/-- The derivative in `θ` is a measurable function of the two variables. -/
theorem measurable_deriv_angular (hG : IsPolarLipschitz K G) :
    Measurable fun p : ℝ × ℝ => deriv (G p.1) p.2 := measurable_deriv_with_param hG.continuous

/-- The derivative in `r` is bounded. -/
theorem abs_deriv_radial_le (hG : IsPolarLipschitz K G) (r θ : ℝ) :
    |deriv (fun r => G r θ) r| ≤ K := norm_deriv_le_of_lipschitz (hG.radial θ)

/-- The derivative in `θ` is bounded by `K |r|`. -/
theorem abs_deriv_angular_le (hG : IsPolarLipschitz K G) (r θ : ℝ) :
    |deriv (G r) θ| ≤ K * |r| := by
  simpa using norm_deriv_le_of_lipschitz (hG.angular r) (x₀ := θ)

/-- For almost every `r` the function is differentiable in `r` for almost every `θ`. -/
theorem ae_ae_differentiableAt (hG : IsPolarLipschitz K G) :
    ∀ᵐ r : ℝ, ∀ᵐ θ : ℝ, DifferentiableAt ℝ (fun r => G r θ) r := by
  have h1 : Continuous (Function.uncurry fun θ r => G r θ) :=
    hG.continuous.comp continuous_swap
  have h2 : MeasurableSet {p : ℝ × ℝ | DifferentiableAt ℝ (fun r => G r p.2) p.1} :=
    measurable_swap (measurableSet_of_differentiableAt_with_param ℝ h1)
  rw [Measure.ae_ae_comm h2]
  exact .of_forall fun θ => (hG.radial θ).ae_differentiableAt

/-! ### The mean over the angle -/

/-- The mean over the angles in `[0, T]`. -/
def _root_.PolarPoincare.angularMean (T : ℝ) (G : ℝ → ℝ → ℝ) (r : ℝ) : ℝ := T⁻¹ * ∫ θ in 0..T, G r θ

/-- The function of `θ` is continuous. -/
theorem continuous_angular (hG : IsPolarLipschitz K G) (r : ℝ) : Continuous (G r) :=
  (hG.angular r).continuous

/-- The mean is Lipschitz. -/
theorem lipschitzWith_angularMean (hG : IsPolarLipschitz K G) {T : ℝ} (hT : 0 < T) :
    LipschitzWith K (angularMean T G) := LipschitzWith.of_dist_le_mul fun x y => by
  rw [Real.dist_eq, angularMean, angularMean, ← mul_sub, ← integral_sub
    ((hG.continuous_angular x).intervalIntegrable _ _)
    ((hG.continuous_angular y).intervalIntegrable _ _), abs_mul, abs_of_pos (inv_pos.2 hT)]
  have h1 := norm_integral_le_of_norm_le_const (a := 0) (b := T) (f := fun θ => G x θ - G y θ)
    (C := K * dist x y) fun θ _ => by
      simpa [Real.dist_eq] using (hG.radial θ).dist_le_mul x y
  rw [sub_zero, abs_of_pos hT, Real.norm_eq_abs] at h1
  calc T⁻¹ * |∫ θ in 0..T, (G x θ - G y θ)| ≤ T⁻¹ * (K * dist x y * T) := by gcongr
    _ = K * dist x y := by field_simp

/-- **The derivative of the mean**: its square is at most the mean of the squares. -/
theorem ae_deriv_angularMean_sq_le (hG : IsPolarLipschitz K G) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ r : ℝ, T * deriv (angularMean T G) r ^ 2 ≤
      ∫ θ in 0..T, deriv (fun r => G r θ) r ^ 2 := by
  filter_upwards [hG.ae_ae_differentiableAt] with r hr
  have hm : Measurable fun θ => deriv (fun r => G r θ) r :=
    hG.measurable_deriv_radial.comp (by fun_prop : Measurable fun θ : ℝ => (r, θ))
  have h1 : HasDerivAt (fun r => ∫ θ in 0..T, G r θ)
      (∫ θ in 0..T, deriv (fun r => G r θ) r) r := by
    refine (hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => (K : ℝ))
      (F := G) (x₀ := r) (s := univ) univ_mem ?_ ?_ hm.aestronglyMeasurable ?_
      intervalIntegrable_const ?_).2
    · exact .of_forall fun x => (hG.continuous_angular x).aestronglyMeasurable
    · exact (hG.continuous_angular r).intervalIntegrable _ _
    · refine .of_forall fun θ _ => ?_
      have : Real.nnabs K = K := by simp
      rw [this]
      exact (hG.radial θ).lipschitzOnWith
    · filter_upwards [hr] with θ hθ _ using hθ.hasDerivAt
  have h2 : deriv (angularMean T G) r = T⁻¹ * ∫ θ in 0..T, deriv (fun r => G r θ) r :=
    (h1.const_mul T⁻¹).deriv
  set b := deriv (angularMean T G) r
  have h3 : ∫ θ in 0..T, deriv (fun r => G r θ) r = T * b := by
    rw [h2]
    field_simp
  have hi1 : IntervalIntegrable (fun θ => deriv (fun r => G r θ) r) volume 0 T :=
    intervalIntegrable_of_bound hm fun θ _ => hG.abs_deriv_radial_le r θ
  have hi2 : IntervalIntegrable (fun θ => deriv (fun r => G r θ) r ^ 2) volume 0 T := by
    refine intervalIntegrable_of_bound (C := K ^ 2) (hm.pow_const 2) fun θ _ => ?_
    rw [abs_pow]
    gcongr
    exact hG.abs_deriv_radial_le r θ
  have h4 : 0 ≤ ∫ θ in 0..T, (deriv (fun r => G r θ) r ^ 2 -
      2 * b * deriv (fun r => G r θ) r + b ^ 2) := by
    refine integral_nonneg_of_forall hT.le fun θ => ?_
    have : deriv (fun r => G r θ) r ^ 2 - 2 * b * deriv (fun r => G r θ) r + b ^ 2 =
      (deriv (fun r => G r θ) r - b) ^ 2 := by ring
    rw [this]
    positivity
  rw [integral_add (hi2.sub (hi1.const_mul _)) intervalIntegrable_const,
    integral_sub hi2 (hi1.const_mul _), intervalIntegral.integral_const_mul, h3,
    intervalIntegral.integral_const, smul_eq_mul] at h4
  linarith

end IsPolarLipschitz

/-! ### Iterated integrals of bounded functions -/

section iterated

variable {f : ℝ → ℝ → ℝ} {R T C : ℝ}

/-- An integral with a parameter is measurable. -/
theorem measurable_integral_left (hf : Measurable (Function.uncurry f)) (a b : ℝ) :
    Measurable fun θ => ∫ r in a..b, f r θ :=
  (hf.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc a b))).measurable.sub
    (hf.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc b a))).measurable

/-- An integral with a parameter is measurable. -/
theorem measurable_integral_right (hf : Measurable (Function.uncurry f)) (a b : ℝ) :
    Measurable fun r => ∫ θ in a..b, f r θ :=
  measurable_integral_left (f := fun θ r => f r θ) (hf.comp measurable_swap) a b

/-- An integral of a bounded function is bounded. -/
theorem abs_integral_le {g : ℝ → ℝ} {b C : ℝ} (hb : 0 ≤ b) (h : ∀ x ∈ uIoc 0 b, |g x| ≤ C) :
    |∫ x in 0..b, g x| ≤ C * b := by
  have := norm_integral_le_of_norm_le_const (f := g) (a := 0) (b := b) h
  rwa [sub_zero, abs_of_nonneg hb] at this

/-- **The order of integration** for a bounded measurable function on a rectangle. -/
theorem integral_swap (hR : 0 ≤ R) (hT : 0 ≤ T) (hf : Measurable (Function.uncurry f))
    (h : ∀ r ∈ uIoc 0 R, ∀ θ ∈ uIoc 0 T, |f r θ| ≤ C) :
    ∫ θ in 0..T, ∫ r in 0..R, f r θ = ∫ r in 0..R, ∫ θ in 0..T, f r θ := by
  rw [uIoc_of_le hR, uIoc_of_le hT] at h
  simp only [integral_of_le hR, integral_of_le hT]
  refine (integral_integral_swap (f := f) ?_).symm
  refine Integrable.of_bound (C := C) hf.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  exact h p.1 hp.1 p.2 hp.2

end iterated

/-! ### The inequality -/

section main

variable {K : ℝ≥0} {G : ℝ → ℝ → ℝ} {R T : ℝ}

/-- The integral `∫ (∂_r G)² r dr` along a ray. -/
def radialEnergy (R : ℝ) (G : ℝ → ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ r in 0..R, deriv (fun r => G r θ) r ^ 2 * r

/-- The integral `∫ (∂_θ G)² dθ` along an arc. -/
def angularEnergy (T : ℝ) (G : ℝ → ℝ → ℝ) (r : ℝ) : ℝ := ∫ θ in 0..T, deriv (G r) θ ^ 2

/-- The integral `∫ G² dθ` along an arc. -/
def angularSq (T : ℝ) (G : ℝ → ℝ → ℝ) (r : ℝ) : ℝ := ∫ θ in 0..T, G r θ ^ 2

namespace IsPolarLipschitz

/-- The integrand of `radialEnergy` is measurable. -/
theorem measurable_radial (hG : IsPolarLipschitz K G) :
    Measurable (Function.uncurry fun r θ => deriv (fun r => G r θ) r ^ 2 * r) :=
  (hG.measurable_deriv_radial.pow_const 2).mul measurable_fst

/-- The integrand of `radialEnergy` is bounded. -/
theorem abs_radial_le (hG : IsPolarLipschitz K G) (hR : 0 ≤ R) (r : ℝ) (hr : r ∈ uIoc 0 R) (θ : ℝ) :
    |deriv (fun r => G r θ) r ^ 2 * r| ≤ K ^ 2 * R := by
  rw [uIoc_of_le hR] at hr
  rw [abs_mul, abs_pow, abs_of_pos hr.1]
  have := hG.abs_deriv_radial_le r θ
  have := hr.1.le
  have := hr.2
  gcongr

/-- The integrand of `radialEnergy` is integrable. -/
theorem intervalIntegrable_radial (hG : IsPolarLipschitz K G) (hR : 0 ≤ R) (θ : ℝ) :
    IntervalIntegrable (fun r => deriv (fun r => G r θ) r ^ 2 * r) volume 0 R :=
  intervalIntegrable_of_bound (hG.measurable_radial.comp
    (by fun_prop : Measurable fun r : ℝ => (r, θ))) fun r hr => hG.abs_radial_le hR r hr θ

/-- The integral along the rays is integrable. -/
theorem intervalIntegrable_radialEnergy (hG : IsPolarLipschitz K G) (hR : 0 ≤ R) (a b : ℝ) :
    IntervalIntegrable (radialEnergy R G) volume a b :=
  intervalIntegrable_of_bound (measurable_integral_left hG.measurable_radial 0 R)
    fun θ _ => abs_integral_le hR fun r hr => hG.abs_radial_le hR r hr θ

/-- The integrand of `angularEnergy` is integrable. -/
theorem intervalIntegrable_angular (hG : IsPolarLipschitz K G) (r a b : ℝ) :
    IntervalIntegrable (fun θ => deriv (G r) θ ^ 2) volume a b := by
  refine intervalIntegrable_of_bound (C := (K * |r|) ^ 2) (by fun_prop) fun θ _ => ?_
  rw [abs_pow]
  gcongr
  exact hG.abs_deriv_angular_le r θ

/-- The integral along the arcs is measurable. -/
theorem measurable_angularEnergy (hG : IsPolarLipschitz K G) (T : ℝ) :
    Measurable (angularEnergy T G) :=
  measurable_integral_right (f := fun r θ => deriv (G r) θ ^ 2)
    (hG.measurable_deriv_angular.pow_const 2) 0 T

/-- The integral along the arcs is at most `K² r² T`. -/
theorem abs_angularEnergy_le (hG : IsPolarLipschitz K G) (hT : 0 ≤ T) (r : ℝ) :
    |angularEnergy T G r| ≤ (K * |r|) ^ 2 * T := by
  refine abs_integral_le hT fun θ _ => ?_
  rw [abs_pow]
  gcongr
  exact hG.abs_deriv_angular_le r θ

/-- The angular part of the energy is integrable. -/
theorem intervalIntegrable_angularEnergy_div (hG : IsPolarLipschitz K G) (hR : 0 ≤ R)
    (hT : 0 ≤ T) : IntervalIntegrable (fun r => angularEnergy T G r / r) volume 0 R := by
  refine intervalIntegrable_of_bound (C := K ^ 2 * T * R)
    (f := fun r => angularEnergy T G r / r)
    ((hG.measurable_angularEnergy T).div measurable_id) fun r hr => ?_
  rw [uIoc_of_le hR] at hr
  rw [abs_div, abs_of_pos hr.1, div_le_iff₀ hr.1]
  refine (hG.abs_angularEnergy_le hT r).trans ?_
  rw [abs_of_pos hr.1]
  calc (K * r) ^ 2 * T = K ^ 2 * T * r * r := by ring
    _ ≤ K ^ 2 * T * R * r := by
      have := hr.1.le
      have := hr.2
      gcongr

/-- `∫ G² dθ` is continuous. -/
theorem continuous_angularSq (hG : IsPolarLipschitz K G) (T : ℝ) : Continuous (angularSq T G) :=
  continuous_parametric_intervalIntegral_of_continuous' (f := fun r θ => G r θ ^ 2)
    (show Continuous fun p : ℝ × ℝ => Function.uncurry G p ^ 2 by
      have := hG.continuous
      fun_prop) 0 T

/-- The half sum and the half difference with the translate by half a period, along the rays. -/
theorem radialEnergy_add (hG : IsPolarLipschitz K G) (hR : 0 ≤ R) {c : ℝ} (θ : ℝ) :
    radialEnergy R G θ + radialEnergy R G (θ + c) =
      2 * (radialEnergy R (fun r θ => (G r θ + G r (θ + c)) / 2) θ +
        radialEnergy R (fun r θ => (G r θ + -G r (θ + c)) / 2) θ) := by
  have hS := hG.comp_add c
  have hP := hG.half_add hS
  have hO := hG.half_add hS.neg
  simp only [radialEnergy]
  rw [← integral_add (hG.intervalIntegrable_radial hR θ) (hG.intervalIntegrable_radial hR (θ + c)),
    ← integral_add (hP.intervalIntegrable_radial hR θ) (hO.intervalIntegrable_radial hR θ),
    ← intervalIntegral.integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(hG.radial θ).ae_differentiableAt, (hG.radial (θ + c)).ae_differentiableAt]
    with r h1 h2 _
  have h3 : HasDerivAt (fun r => (G r θ + G r (θ + c)) / 2) _ r :=
    (h1.hasDerivAt.add h2.hasDerivAt).div_const 2
  have h4 : HasDerivAt (fun r => (G r θ + -G r (θ + c)) / 2) _ r :=
    (h1.hasDerivAt.add h2.hasDerivAt.neg).div_const 2
  rw [h3.deriv, h4.deriv]
  ring

/-- The half sum and the half difference with the translate by half a period, along the arcs. -/
theorem angularEnergy_eq (hG : IsPolarLipschitz K G) (hper : ∀ r θ, G r (θ + T) = G r θ) (r : ℝ) :
    angularEnergy T G r = angularEnergy T (fun r θ => (G r θ + G r (θ + T / 2)) / 2) r +
      angularEnergy T (fun r θ => (G r θ + -G r (θ + T / 2)) / 2) r := by
  have hS := hG.comp_add (T / 2)
  have hP := hG.half_add hS
  have hO := hG.half_add hS.neg
  have h1 : angularEnergy T (fun r θ => G r (θ + T / 2)) r = angularEnergy T G r := by
    have h2 : Function.Periodic (fun θ => deriv (G r) θ ^ 2) T := fun θ => by
      simp only
      rw [← deriv_comp_add_const, funext (hper r)]
    simp only [angularEnergy, deriv_comp_add_const]
    rw [integral_comp_add_right (fun θ => deriv (G r) θ ^ 2), zero_add, add_comm T,
      h2.intervalIntegral_add_eq (T / 2) 0, zero_add]
  have h3 : angularEnergy T G r + angularEnergy T (fun r θ => G r (θ + T / 2)) r =
      2 * (angularEnergy T (fun r θ => (G r θ + G r (θ + T / 2)) / 2) r +
        angularEnergy T (fun r θ => (G r θ + -G r (θ + T / 2)) / 2) r) := by
    simp only [angularEnergy]
    rw [← integral_add (hG.intervalIntegrable_angular r 0 T) (hS.intervalIntegrable_angular r 0 T),
      ← integral_add (hP.intervalIntegrable_angular r 0 T) (hO.intervalIntegrable_angular r 0 T),
      ← intervalIntegral.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(hG.angular r).ae_differentiableAt, (hS.angular r).ae_differentiableAt]
      with θ h1 h2 _
    have h3 : HasDerivAt (fun θ => (G r θ + G r (θ + T / 2)) / 2) _ θ :=
      (h1.hasDerivAt.add h2.hasDerivAt).div_const 2
    have h4 : HasDerivAt (fun θ => (G r θ + -G r (θ + T / 2)) / 2) _ θ :=
      (h1.hasDerivAt.add h2.hasDerivAt.neg).div_const 2
    rw [h3.deriv, h4.deriv]
    ring
  linarith

/-- The same for the squares. -/
theorem angularSq_eq (hG : IsPolarLipschitz K G) (hper : ∀ r θ, G r (θ + T) = G r θ) (r : ℝ) :
    angularSq T G r = angularSq T (fun r θ => (G r θ + G r (θ + T / 2)) / 2) r +
      angularSq T (fun r θ => (G r θ + -G r (θ + T / 2)) / 2) r := by
  have hc := hG.continuous_angular r
  have h1 : angularSq T (fun r θ => G r (θ + T / 2)) r = angularSq T G r := by
    have h2 : Function.Periodic (fun θ => G r θ ^ 2) T := fun θ => by simp only [hper r]
    simp only [angularSq]
    rw [integral_comp_add_right (fun θ => G r θ ^ 2), zero_add, add_comm T,
      h2.intervalIntegral_add_eq (T / 2) 0, zero_add]
  have h3 : angularSq T G r + angularSq T (fun r θ => G r (θ + T / 2)) r =
      2 * (angularSq T (fun r θ => (G r θ + G r (θ + T / 2)) / 2) r +
        angularSq T (fun r θ => (G r θ + -G r (θ + T / 2)) / 2) r) := by
    simp only [angularSq]
    rw [← integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      ← integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    ring
  linarith

/-- **The radial part**: a function whose mean over the angles has the weighted mean `0`. -/
theorem mul_integral_angularMean_sq_le (hG : IsPolarLipschitz K G) (hR : 0 < R) (hT : 0 < T)
    (h0 : ∫ r in 0..R, angularMean T G r * r = 0) :
    (besselZero 2 / R) ^ 2 * ∫ r in 0..R, T * angularMean T G r ^ 2 * r ≤
      ∫ θ in 0..T, radialEnergy R G θ := by
  have hm := hG.lipschitzWith_angularMean hT
  have h1 := radial_poincare (n := 2) two_pos hR (hm.lipschitzOnWith (s := Icc 0 R))
    (by simpa using h0)
  simp only [Nat.add_one_sub_one, pow_one] at h1
  have h2 : ∫ θ in 0..T, radialEnergy R G θ =
      ∫ r in 0..R, ∫ θ in 0..T, deriv (fun r => G r θ) r ^ 2 * r :=
    integral_swap hR.le hT.le hG.measurable_radial fun r hr θ _ => hG.abs_radial_le hR.le r hr θ
  have h3 : ∫ r in 0..R, T * (deriv (angularMean T G) r ^ 2 * r) ≤
      ∫ r in 0..R, ∫ θ in 0..T, deriv (fun r => G r θ) r ^ 2 * r := by
    refine integral_mono_ae_restrict hR.le ?_ ?_ ?_
    · refine (intervalIntegrable_of_bound (C := K ^ 2 * R)
        ((measurable_deriv _).pow_const 2 |>.mul measurable_id) fun r hr => ?_).const_mul T
      rw [uIoc_of_le hR.le] at hr
      have h4 : |deriv (angularMean T G) r| ≤ K := norm_deriv_le_of_lipschitz hm
      have h5 := hr.1.le
      have h6 := hr.2
      change |deriv (angularMean T G) r ^ 2 * r| ≤ _
      rw [abs_mul, abs_pow, abs_of_nonneg h5]
      gcongr
    · exact intervalIntegrable_of_bound (measurable_integral_right hG.measurable_radial 0 T)
        fun r hr => abs_integral_le hT.le fun θ _ => hG.abs_radial_le hR.le r hr θ
    · filter_upwards [ae_restrict_of_ae (hG.ae_deriv_angularMean_sq_le hT),
        ae_restrict_mem measurableSet_Icc] with r h4 h5
      rw [intervalIntegral.integral_mul_const, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h4 h5.1
  rw [h2]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h1 hT.le).trans
    ((intervalIntegral.integral_const_mul _ _).symm.trans_le h3))
  simp only [mul_assoc, intervalIntegral.integral_const_mul]
  ring

/-- **The odd part**: a function which changes its sign after half a period and vanishes for
`r = R`. -/
theorem mul_integral_angularSq_le (hG : IsPolarLipschitz K G) (hR : 0 < R) (hT : 0 < T)
    (h0 : ∀ θ, G 0 θ = 0) (h1 : ∀ θ, G R θ = 0) :
    16 / R ^ 2 * ∫ r in 0..R, angularSq T G r * r ≤
      (∫ θ in 0..T, radialEnergy R G θ) + 9 * ∫ r in 0..R, angularSq T G r / r := by
  have hc := hG.continuous
  have hb (r : ℝ) (hr : r ∈ uIoc 0 R) (θ : ℝ) : 0 < r ∧ r ≤ R ∧ |G r θ| ≤ K * r := by
    rw [uIoc_of_le hR.le] at hr
    refine ⟨hr.1, hr.2, ?_⟩
    have := (hG.radial θ).dist_le_mul r 0
    rwa [h0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hr.1] at this
  have hb1 (r : ℝ) (hr : r ∈ uIoc 0 R) (θ : ℝ) : |G r θ ^ 2 * r| ≤ K ^ 2 * R ^ 3 := by
    obtain ⟨h2, h3, h4⟩ := hb r hr θ
    rw [abs_mul, abs_pow, abs_of_pos h2]
    calc |G r θ| ^ 2 * r ≤ (K * R) ^ 2 * R := by gcongr; exact h4.trans (by gcongr)
      _ = _ := by ring
  have hb2 (r : ℝ) (hr : r ∈ uIoc 0 R) (θ : ℝ) : |G r θ ^ 2 / r| ≤ K ^ 2 * R := by
    obtain ⟨h2, h3, h4⟩ := hb r hr θ
    rw [abs_div, abs_pow, abs_of_pos h2, div_le_iff₀ h2]
    calc |G r θ| ^ 2 ≤ (K * r) ^ 2 := by gcongr
      _ = K ^ 2 * r * r := by ring
      _ ≤ K ^ 2 * R * r := by gcongr
  have hcm : Measurable fun p : ℝ × ℝ => G p.1 p.2 := hc.measurable
  have hm1 : Measurable (Function.uncurry fun r θ => G r θ ^ 2 * r) :=
    (hcm.pow_const 2).mul measurable_fst
  have hm2 : Measurable (Function.uncurry fun r θ => G r θ ^ 2 / r) :=
    (hcm.pow_const 2).div measurable_fst
  have h2 : ∫ θ in 0..T, ∫ r in 0..R, G r θ ^ 2 * r = ∫ r in 0..R, angularSq T G r * r := by
    rw [integral_swap hR.le hT.le hm1 fun r hr θ _ => hb1 r hr θ]
    simp only [angularSq, intervalIntegral.integral_mul_const]
  have h3 : ∫ θ in 0..T, ∫ r in 0..R, G r θ ^ 2 / r = ∫ r in 0..R, angularSq T G r / r := by
    rw [integral_swap hR.le hT.le hm2 fun r hr θ _ => hb2 r hr θ]
    simp only [angularSq, intervalIntegral.integral_div]
  have hi1 : IntervalIntegrable (fun θ => ∫ r in 0..R, G r θ ^ 2 * r) volume 0 T :=
    intervalIntegrable_of_bound (measurable_integral_left hm1 0 R)
      fun θ _ => abs_integral_le hR.le fun r hr => hb1 r hr θ
  have hi2 : IntervalIntegrable (fun θ => ∫ r in 0..R, G r θ ^ 2 / r) volume 0 T :=
    intervalIntegrable_of_bound (measurable_integral_left hm2 0 R)
      fun θ _ => abs_integral_le hR.le fun r hr => hb2 r hr θ
  have hi3 := hG.intervalIntegrable_radialEnergy hR.le 0 T
  rw [← h2, ← h3, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← integral_add hi3 (hi2.const_mul 9)]
  exact integral_mono_on hT.le (hi1.const_mul _) (hi3.add (hi2.const_mul 9)) fun θ _ =>
    mul_integral_sq_mul_le (hG.radial θ) hR (h0 θ) (h1 θ)

end IsPolarLipschitz

/-- **The inequality of Poincaré on a glued cone.** Let `T ≤ 2π / 3`, and let `G r θ` be a Lipschitz
function in polar coordinates with the period `T` in `θ` whose boundary values `G R θ` have the
period `T / 2`. If `∫∫ G r dθ dr = 0`, then
`(j / R)² ∫∫ G² r dθ dr ≤ ∫∫ (∂_r G)² r dr dθ + ∫∫ (∂_θ G)² / r dθ dr`,
`j` the first zero of the Bessel function `J₁`. -/
theorem mul_integral_angularSq_le (hG : IsPolarLipschitz K G) (hR : 0 < R) (hT : 0 < T)
    (hT3 : 3 * T ≤ 2 * Real.pi) (hper : ∀ r θ, G r (θ + T) = G r θ) (hc : ∀ θ, G 0 θ = G 0 0)
    (hbd : ∀ θ, G R (θ + T / 2) = G R θ) (h0 : ∫ r in 0..R, (∫ θ in 0..T, G r θ) * r = 0) :
    (besselZero 2 / R) ^ 2 * ∫ r in 0..R, angularSq T G r * r ≤
      (∫ θ in 0..T, radialEnergy R G θ) + ∫ r in 0..R, angularEnergy T G r / r := by
  have hj : besselZero 2 ^ 2 ≤ 16 := by
    have h1 := besselZero_two_mem_Ioo
    have h2 := besselZero_pos (n := 2) two_pos
    nlinarith [h1.2]
  -- the even and the odd part
  let P : ℝ → ℝ → ℝ := fun r θ => (G r θ + G r (θ + T / 2)) / 2
  let O : ℝ → ℝ → ℝ := fun r θ => (G r θ + -G r (θ + T / 2)) / 2
  have hS := hG.comp_add (T / 2)
  have hP : IsPolarLipschitz K P := hG.half_add hS
  have hO : IsPolarLipschitz K O := hG.half_add hS.neg
  have hhalf (r θ : ℝ) : G r (θ + T / 2 + T / 2) = G r θ := by
    rw [add_assoc, add_halves, hper]
  have hPper (r θ : ℝ) : P r (θ + T / 2) = P r θ := by
    simp only [P, hhalf]
    ring
  have hOper (r θ : ℝ) : O r (θ + T / 2) = -O r θ := by
    simp only [O, hhalf]
    ring
  -- the mean
  let a := angularMean T P
  have ha (r : ℝ) : T * a r = ∫ θ in 0..T, P r θ := by
    simp only [a, angularMean]
    field_simp
  have hmean (r : ℝ) : ∫ θ in 0..T, P r θ = ∫ θ in 0..T, G r θ := by
    have hcr := hG.continuous_angular r
    have h1 : ∫ θ in 0..T, G r (θ + T / 2) = ∫ θ in 0..T, G r θ := by
      rw [integral_comp_add_right (G r), zero_add, add_comm T,
        Function.Periodic.intervalIntegral_add_eq (hper r) (T / 2) 0, zero_add]
    simp only [P]
    rw [intervalIntegral.integral_div, integral_add (hcr.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), h1]
    ring
  have ha0 : ∫ r in 0..R, a r * r = 0 := by
    have h1 : ∫ r in 0..R, T * (a r * r) = 0 := by
      refine (intervalIntegral.integral_congr fun r _ => ?_).trans h0
      rw [← mul_assoc, ha, hmean]
    rw [intervalIntegral.integral_const_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hT.ne'
  have hac : Continuous a := (hP.lipschitzWith_angularMean hT).continuous
  -- the radial part of the energy
  have hrad : ∫ θ in 0..T, radialEnergy R G θ =
      (∫ θ in 0..T, radialEnergy R P θ) + ∫ θ in 0..T, radialEnergy R O θ := by
    have hi := hG.intervalIntegrable_radialEnergy hR.le
    have h1 : ∫ θ in 0..T, radialEnergy R G (θ + T / 2) = ∫ θ in 0..T, radialEnergy R G θ := by
      have h2 : Function.Periodic (radialEnergy R G) T := fun θ => by
        simp only [radialEnergy, hper]
      rw [integral_comp_add_right (radialEnergy R G), zero_add, add_comm T,
        h2.intervalIntegral_add_eq (T / 2) 0, zero_add]
    have h2 : ∫ θ in 0..T, (radialEnergy R G θ + radialEnergy R G (θ + T / 2)) =
        ∫ θ in 0..T, 2 * (radialEnergy R P θ + radialEnergy R O θ) :=
      intervalIntegral.integral_congr fun θ _ => hG.radialEnergy_add hR.le θ
    have h3 : IntervalIntegrable (fun θ => radialEnergy R G (θ + T / 2)) volume 0 T := by
      have := (hi (0 + T / 2) (T + T / 2)).comp_add_right (T / 2)
      simpa using this
    rw [integral_add (hi 0 T) h3, h1, intervalIntegral.integral_const_mul,
      integral_add (hP.intervalIntegrable_radialEnergy hR.le 0 T)
        (hO.intervalIntegrable_radialEnergy hR.le 0 T)] at h2
    linarith
  have hradP := hP.mul_integral_angularMean_sq_le hR hT ha0
  have hradO := hO.mul_integral_angularSq_le hR hT
    (fun θ => by simp only [O]; rw [hc θ, hc (θ + T / 2)]; ring)
    (fun θ => by simp only [O]; rw [hbd θ]; ring)
  -- the angular part of the energy
  have hpi : 3 ≤ 2 * Real.pi / T := (le_div_iff₀ hT).2 hT3
  have hangO (r : ℝ) : 9 * angularSq T O r ≤ angularEnergy T O r := by
    have hcr := hO.continuous_angular r
    have h1 : ∫ θ in 0..T, O r θ = 0 := by
      have h2 := integral_add_adjacent_intervals (hcr.intervalIntegrable (μ := volume) 0 (T / 2))
        (hcr.intervalIntegrable (T / 2) T)
      have h3 : ∫ θ in (T / 2)..T, O r θ = ∫ θ in 0..(T / 2), O r (θ + T / 2) := by
        rw [integral_comp_add_right (O r), zero_add, add_halves]
      rw [h3] at h2
      simp only [hOper, intervalIntegral.integral_neg] at h2
      linarith
    have h2 := mul_integral_sub_mean_sq_le (hO.angular r) hT (fun θ => by
      rw [show θ + T = θ + T / 2 + T / 2 by ring, hOper, hOper, neg_neg]) (a := 0)
      (by rw [h1, mul_zero])
    simp only [sub_zero] at h2
    refine le_trans ?_ h2
    have h3 : 0 ≤ ∫ θ in 0..T, O r θ ^ 2 := integral_nonneg_of_forall hT.le fun θ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right (by nlinarith) h3
  have hangP (r : ℝ) : 36 * (angularSq T P r - T * a r ^ 2) ≤ angularEnergy T P r := by
    have hcr := hP.continuous_angular r
    have hT2 : 0 < T / 2 := by positivity
    -- two periods
    have h1 : ∀ f : ℝ → ℝ, (∀ θ, f (θ + T / 2) = f θ) → IntervalIntegrable f volume 0 (T / 2) →
        ∫ θ in 0..T, f θ = 2 * ∫ θ in 0..(T / 2), f θ := fun f hf hfi => by
      have h3 : ∫ θ in (T / 2)..T, f θ = ∫ θ in 0..(T / 2), f θ := by
        have := integral_comp_add_right (a := 0) (b := T / 2) f (T / 2)
        rw [zero_add, add_halves] at this
        rw [← this]
        simp only [hf]
      have h4 : IntervalIntegrable f volume (T / 2) T := by
        have := hfi.comp_sub_right (T / 2)
        rw [zero_add, add_halves] at this
        refine this.congr_ae (.of_forall fun θ => ?_)
        simp only
        rw [← hf (θ - T / 2), sub_add_cancel]
      rw [← integral_add_adjacent_intervals hfi h4, h3]
      ring
    have h2 := mul_integral_sub_mean_sq_le (hP.angular r) hT2 (hPper r) (a := a r) (by
      have := h1 (P r) (hPper r) (hcr.intervalIntegrable _ _)
      rw [← ha] at this
      linarith)
    have h3 : angularEnergy T P r = 2 * ∫ θ in 0..(T / 2), deriv (P r) θ ^ 2 :=
      h1 _ (fun θ => by rw [← deriv_comp_add_const, funext (hPper r)])
        (hP.intervalIntegrable_angular r _ _)
    have h4 : angularSq T P r - T * a r ^ 2 = 2 * ∫ θ in 0..(T / 2), (P r θ - a r) ^ 2 := by
      rw [← h1 _ (fun θ => by rw [hPper r]) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have h5 (θ : ℝ) : (P r θ - a r) ^ 2 = P r θ ^ 2 - (2 * a r * P r θ - a r ^ 2) := by ring
      simp only [h5]
      rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, ← ha, intervalIntegral.integral_const, smul_eq_mul,
        angularSq]
      ring
    rw [h3, h4]
    have h5 : 0 ≤ ∫ θ in 0..(T / 2), (P r θ - a r) ^ 2 :=
      integral_nonneg_of_forall hT2.le fun θ => sq_nonneg _
    have h6 : 36 ≤ (2 * Real.pi / (T / 2)) ^ 2 := by
      have : 2 * Real.pi / (T / 2) = 2 * (2 * Real.pi / T) := by field_simp
      rw [this]
      nlinarith
    have h7 := mul_le_mul_of_nonneg_right h6 h5
    linarith
  have hvar (r : ℝ) : 0 ≤ angularSq T P r - T * a r ^ 2 := by
    have hcr := hP.continuous_angular r
    have h1 : 0 ≤ ∫ θ in 0..T, (P r θ ^ 2 - (2 * a r * P r θ - a r ^ 2)) := by
      refine integral_nonneg_of_forall hT.le fun θ => ?_
      have : P r θ ^ 2 - (2 * a r * P r θ - a r ^ 2) = (P r θ - a r) ^ 2 := by ring
      rw [this]
      positivity
    rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, ← ha, intervalIntegral.integral_const, smul_eq_mul] at h1
    have : angularSq T P r = ∫ θ in 0..T, P r θ ^ 2 := rfl
    linarith
  -- the sum
  have hcP := hP.continuous_angularSq T
  have hcO := hO.continuous_angularSq T
  have hj2 : (besselZero 2 / R) ^ 2 ≤ 16 / R ^ 2 := by
    rw [div_pow]
    gcongr
  have hiO : IntervalIntegrable (fun r => angularSq T O r / r) volume 0 R := by
    refine ((hO.intervalIntegrable_angularEnergy_div hR.le hT.le).mono_fun
      (hcO.measurable.div measurable_id).aestronglyMeasurable ?_)
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [uIoc_of_le hR.le] at hr
    have h1 : 0 ≤ angularSq T O r := integral_nonneg_of_forall hT.le fun θ => sq_nonneg _
    have h2 := hangO r
    change ‖angularSq T O r / r‖ ≤ ‖angularEnergy T O r / r‖
    rw [Real.norm_of_nonneg (div_nonneg h1 hr.1.le),
      Real.norm_of_nonneg (div_nonneg (by linarith) hr.1.le)]
    have := hr.1.le
    gcongr
    linarith
  have hang : (∫ r in 0..R, 16 / R ^ 2 * ((angularSq T P r - T * a r ^ 2) * r)) +
      9 * ∫ r in 0..R, angularSq T O r / r ≤ ∫ r in 0..R, angularEnergy T G r / r := by
    rw [← intervalIntegral.integral_const_mul 9,
      ← integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (hiO.const_mul 9)]
    refine integral_mono_on_of_le_Ioo hR.le
      ((Continuous.intervalIntegrable (by fun_prop) _ _).add (hiO.const_mul 9))
      (hG.intervalIntegrable_angularEnergy_div hR.le hT.le) fun r hr => ?_
    have h1 := hG.angularEnergy_eq hper r
    have h2 := hangP r
    have h3 := hangO r
    have h4 := hvar r
    set v := angularSq T P r - T * a r ^ 2
    have h5 : 16 / R ^ 2 * (v * r) ≤ 36 * v / r := by
      rw [le_div_iff₀ hr.1]
      have h6 : r ^ 2 / R ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have := hr.1.le
        have := hr.2.le
        gcongr
      calc 16 / R ^ 2 * (v * r) * r = 16 * v * (r ^ 2 / R ^ 2) := by ring
        _ ≤ 16 * v * 1 := by gcongr
        _ ≤ 36 * v := by linarith
    calc 16 / R ^ 2 * (v * r) + 9 * (angularSq T O r / r)
        ≤ 36 * v / r + 9 * (angularSq T O r / r) := by linarith
      _ = (36 * v + 9 * angularSq T O r) / r := by ring
      _ ≤ angularEnergy T G r / r := by
        have := hr.1.le
        gcongr
        rw [h1]
        exact add_le_add h2 h3
  have hN : ∫ r in 0..R, angularSq T G r * r = (∫ r in 0..R, T * a r ^ 2 * r) +
      (∫ r in 0..R, (angularSq T P r - T * a r ^ 2) * r) + ∫ r in 0..R, angularSq T O r * r := by
    rw [← integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      ← integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [hG.angularSq_eq hper r]
    ring
  have hV0 : 0 ≤ ∫ r in 0..R, (angularSq T P r - T * a r ^ 2) * r :=
    integral_nonneg hR.le fun r hr => mul_nonneg (hvar r) hr.1
  have hO0 : 0 ≤ ∫ r in 0..R, angularSq T O r * r :=
    integral_nonneg hR.le fun r hr => mul_nonneg
      (integral_nonneg_of_forall hT.le fun θ => sq_nonneg _) hr.1
  rw [intervalIntegral.integral_const_mul] at hang
  rw [hN, hrad, mul_add, mul_add]
  have h1 := mul_le_mul_of_nonneg_right hj2 hV0
  have h2 := mul_le_mul_of_nonneg_right hj2 hO0
  linarith

end main

end PolarPoincare

end
