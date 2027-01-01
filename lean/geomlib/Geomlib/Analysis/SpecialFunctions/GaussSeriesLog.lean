/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SpecialFunctions.DigammaSeries
import Geomlib.Analysis.SpecialFunctions.GaussSeries
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Beta

/-!
# Euler's integral for `₂F₁`, and the logarithm of `₂F₁(a, b; a + b; ·)` at `1`

Context: pure mathematics. Nothing here concerns cryptography, code-breaking or security.

* `integral_euler_ordinaryHypergeometric`: for `0 < b < c` and `|x| < 1`,
  `∫₀¹ t^(b-1) (1-t)^(c-b-1) (1-xt)^(-a) dt = Γ(b) Γ(c-b)/Γ(c) ₂F₁(a, b; c; x)`;
* `tendsto_ordinaryHypergeometric_add_log`: for `a, b > 0`, as `x → 0+`,
  `Γ(a) Γ(b)/Γ(a+b) ₂F₁(a, b; a+b; 1-x) + log x → 2ψ(1) - ψ(a) - ψ(b)`;
* `neg_log_le_ordinaryHypergeometric`: for `0 < a, b ≤ 1` and `0 < x < 1`,
  `-log x ≤ Γ(a) Γ(b)/Γ(a+b) ₂F₁(a, b; a+b; 1-x)`.

Source: Whittaker and Watson, A Course of Modern Analysis, Chapter XIV; the second one is the
zero-balanced case `c = a + b`.
-/

open Filter Set MeasureTheory Real PowerSeries
open scoped Topology

noncomputable section

namespace Real

variable {a b c : ℝ}

/-! ### The Beta integral and the binomial series -/

private theorem measurable_beta_integrand (p q : ℝ) :
    Measurable fun t : ℝ => t ^ (p - 1) * (1 - t) ^ (q - 1) := by fun_prop

private theorem beta_lintegral {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (p - 1) * (1 - t) ^ (q - 1)) =
      ENNReal.ofReal (Gamma p * Gamma q / Gamma (p + q)) := by
  have h0 : 0 < ProbabilityTheory.beta p q := ProbabilityTheory.beta_pos hp hq
  have h1 := ProbabilityTheory.lintegral_betaPDF_eq_one hp hq
  rw [ProbabilityTheory.lintegral_betaPDF] at h1
  have h2 : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / ProbabilityTheory.beta p q *
      t ^ (p - 1) * (1 - t) ^ (q - 1)) = ENNReal.ofReal (1 / ProbabilityTheory.beta p q) *
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (p - 1) * (1 - t) ^ (q - 1)) := by
    rw [← lintegral_const_mul _ (measurable_beta_integrand p q).ennreal_ofReal]
    refine lintegral_congr fun t => ?_
    rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
  rw [h2] at h1
  have h3 := congr_arg (ENNReal.ofReal (ProbabilityTheory.beta p q) * ·) h1
  beta_reduce at h3
  rwa [← mul_assoc, ← ENNReal.ofReal_mul h0.le, mul_one_div_cancel h0.ne', ENNReal.ofReal_one,
    one_mul, mul_one] at h3

private theorem beta_nonneg (p q : ℝ) :
    0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t : ℝ => t ^ (p - 1) * (1 - t) ^ (q - 1) :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ ht =>
    mul_nonneg (rpow_nonneg ht.1.le _) (rpow_nonneg (sub_pos.2 ht.2).le _)

theorem integrableOn_beta {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ => t ^ (p - 1) * (1 - t) ^ (q - 1)) (Ioo 0 1) := by
  refine ⟨(measurable_beta_integrand p q).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (beta_nonneg p q), beta_lintegral hp hq]
  exact ENNReal.ofReal_lt_top

/-- The Beta integral, for real exponents. -/
theorem integral_beta {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (p - 1) * (1 - t) ^ (q - 1) =
      Gamma p * Gamma q / Gamma (p + q) := by
  have h1 := Gamma_pos_of_pos hp
  have h2 := Gamma_pos_of_pos hq
  have h3 := Gamma_pos_of_pos (add_pos hp hq)
  rw [integral_eq_lintegral_of_nonneg_ae (beta_nonneg p q)
    (measurable_beta_integrand p q).aestronglyMeasurable, beta_lintegral hp hq,
    ENNReal.toReal_ofReal (by positivity)]

/-- The binomial series `(1 - t)^(-a) = ∑ (a)ₙ/n! tⁿ`. -/
theorem hasSum_one_sub_rpow_neg (a : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a / n.factorial * t ^ n) ((1 - t) ^ (-a)) := by
  have h1 := (one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum (y := t) (by
    refine Metric.mem_eball.2 ?_
    rw [edist_zero_right, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_lt_one.2 ht)
  rw [zero_add, one_div, ← rpow_neg (by linarith [(abs_lt.1 ht).2])] at h1
  refine h1.congr_fun fun n => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  congr 1
  have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h2
  rw [Ring.choose, show a + n - 1 - n + 1 = a by ring, ← h2]
  have := n.factorial_pos
  field_simp

private theorem ascPochhammer_mul_Gamma (ha : 0 < a) (n : ℕ) :
    (ascPochhammer ℝ n).eval a * Gamma a = Gamma (a + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.cast_succ, ← add_assoc,
      Gamma_add_one (by positivity), mul_comm]

private theorem integral_term {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * (t ^ (p - 1) * (1 - t) ^ (q - 1))) (Ioo 0 1) ∧
    ∫ t in Ioo (0 : ℝ) 1, t ^ n * (t ^ (p - 1) * (1 - t) ^ (q - 1)) =
      Gamma (p + n) * Gamma q / Gamma (p + q + n) := by
  have h : EqOn (fun t : ℝ => t ^ n * (t ^ (p - 1) * (1 - t) ^ (q - 1)))
      (fun t => t ^ (p + n - 1) * (1 - t) ^ (q - 1)) (Ioo 0 1) := fun t ht => by
    dsimp only
    rw [← mul_assoc, ← rpow_natCast, ← rpow_add ht.1]
    congr 2
    ring
  have hpn : 0 < p + n := by positivity
  rw [integrableOn_congr_fun h measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo h,
    integral_beta hpn hq, add_right_comm]
  exact ⟨integrableOn_beta hpn hq, rfl⟩

/-! ### Euler's integral -/

/-- **Euler's integral** for the hypergeometric function of Gauss. -/
theorem integral_euler_ordinaryHypergeometric (a : ℝ) (hb : 0 < b) (hbc : b < c) {x : ℝ}
    (hx : |x| < 1) : ∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) *
      (1 - x * t) ^ (-a) = Gamma b * Gamma (c - b) / Gamma c * ordinaryHypergeometric a b c x := by
  have hq : 0 < c - b := sub_pos.2 hbc
  have hc : 0 < c := hb.trans hbc
  set w : ℝ → ℝ := fun t => t ^ (b - 1) * (1 - t) ^ (c - b - 1) with hw
  set e : ℕ → ℝ := fun n => (ascPochhammer ℝ n).eval a / n.factorial * x ^ n with he
  have hes : Summable fun n => |e n| := (hasSum_one_sub_rpow_neg a hx).summable.abs
  have hI : IntegrableOn w (Ioo 0 1) := integrableOn_beta hb hq
  have hxt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : |x * t| < 1 := by
    rw [abs_mul, abs_of_pos ht.1]
    nlinarith [ht.1, ht.2, abs_nonneg x]
  have h1 := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := fun (n : ℕ) (t : ℝ) => e n * (t ^ n * w t))
    (f := fun t => w t * (1 - x * t) ^ (-a)) (fun n t => |e n| * |w t|)
    (fun n => (by fun_prop : Measurable _).aestronglyMeasurable)
    (fun n => (ae_restrict_mem measurableSet_Ioo).mono fun t ht => by
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_mul (t ^ n), abs_pow, abs_of_pos ht.1]
      gcongr
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2.le))
    (Eventually.of_forall fun t => hes.mul_right _)
    (by simpa only [tsum_mul_right, norm_eq_abs] using hI.norm.const_mul (∑' n, |e n|))
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => by
      refine ((hasSum_one_sub_rpow_neg a (hxt t ht)).mul_left (w t)).congr_fun fun n => ?_
      rw [he, mul_pow]
      ring)
  rw [← h1.tsum_eq, ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h2 := ascPochhammer_pos n c hc
  have h3 := Gamma_pos_of_pos hc
  rw [integral_const_mul, (integral_term hb hq n).2, add_sub_cancel, ← ascPochhammer_mul_Gamma hb,
    ← ascPochhammer_mul_Gamma hc, smul_eq_mul, he]
  field_simp

/-- The case `a = b = 1`, `c = 2`. -/
example {x : ℝ} (hx : |x| < 1) : ∫ t in Ioo (0 : ℝ) 1, (1 - x * t) ^ (-1 : ℝ) =
    ordinaryHypergeometric (1 : ℝ) 1 2 x := by
  have h := integral_euler_ordinaryHypergeometric 1 one_pos one_lt_two hx
  norm_num at h
  simpa [rpow_neg_one] using h

/-! ### The case `c = a + b` -/

private theorem gauss_coeff (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Gamma a * Gamma b / Gamma (a + b) * coeff n (gaussSeries a b (a + b)) =
      (ascPochhammer ℝ n).eval a / n.factorial * (Gamma (b + n) * Gamma a / Gamma (b + a + n)) := by
  have hc : 0 < a + b := add_pos ha hb
  have h2 := ascPochhammer_pos n (a + b) hc
  have h3 := Gamma_pos_of_pos hc
  rw [← ascPochhammer_mul_Gamma hb, add_comm b a, ← ascPochhammer_mul_Gamma hc, coeff_mk,
    ordinaryHypergeometricCoefficient]
  field_simp

private theorem gauss_coeff_sub (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Gamma a * Gamma b / Gamma (a + b) * coeff n (gaussSeries a b (a + b)) - 1 / ((n : ℝ) + a) =
      ∫ t in Ioo (0 : ℝ) 1, (ascPochhammer ℝ n).eval a / n.factorial *
        (t ^ n * ((t ^ (b - 1) - 1) * (1 - t) ^ (a - 1))) := by
  have h2 := integral_term hb ha n
  have h3 := integral_term one_pos ha n
  have h4 : (fun t : ℝ => t ^ n * ((t ^ (b - 1) - 1) * (1 - t) ^ (a - 1))) =
      fun t => t ^ n * (t ^ (b - 1) * (1 - t) ^ (a - 1)) -
        t ^ n * (t ^ ((1 : ℝ) - 1) * (1 - t) ^ (a - 1)) := by
    funext t
    rw [sub_self, rpow_zero]
    ring
  rw [integral_const_mul, h4, integral_sub h2.1 h3.1, h2.2, h3.2, gauss_coeff ha hb, mul_sub]
  congr 1
  have h5 : 0 < a + n := by positivity
  have h6 := Gamma_pos_of_pos h5
  have h7 := Nat.cast_pos (α := ℝ).2 n.factorial_pos
  rw [show (1 : ℝ) + a + n = a + n + 1 by ring, Gamma_add_one h5.ne', add_comm (1 : ℝ) n,
    Gamma_nat_eq_factorial, add_comm (n : ℝ) a]
  have h8 := ascPochhammer_mul_Gamma ha n
  field_simp
  linear_combination -h8

private theorem hasSum_gauss_coeff_sub (ha : 0 < a) (hb : 0 < b) :
    HasSum (fun n : ℕ => Gamma a * Gamma b / Gamma (a + b) * coeff n (gaussSeries a b (a + b)) -
      1 / ((n : ℝ) + a)) (logDeriv Gamma 1 - logDeriv Gamma b) := by
  set w : ℝ → ℝ := fun t => (t ^ (b - 1) - 1) * (1 - t) ^ (a - 1) with hw
  set e : ℕ → ℝ := fun n => (ascPochhammer ℝ n).eval a / n.factorial with he
  have he0 (n : ℕ) : 0 < e n := div_pos (ascPochhammer_pos n a ha) (by positivity)
  have hg (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (r : ℝ) :
      HasSum (fun n : ℕ => e n * (t ^ n * (r * (1 - t) ^ (a - 1)))) (r / (1 - t)) := by
    have h1 : 0 < 1 - t := sub_pos.2 ht.2
    have h2 := (hasSum_one_sub_rpow_neg a (t := t) (by rw [abs_of_pos ht.1]; exact ht.2)).mul_left
      (r * (1 - t) ^ (a - 1))
    have h3 : (1 - t) ^ (a - 1) * (1 - t) ^ (-a) = (1 - t)⁻¹ := by
      rw [← rpow_add h1, ← rpow_neg_one]
      congr 1
      ring
    rw [mul_assoc, h3, ← div_eq_mul_inv] at h2
    exact h2.congr_fun fun n => by rw [he]; ring
  have h1 := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := fun (n : ℕ) (t : ℝ) => e n * (t ^ n * w t))
    (f := fun t => (t ^ (b - 1) - 1) / (1 - t))
    (fun n t => e n * (t ^ n * (|t ^ (b - 1) - 1| * (1 - t) ^ (a - 1))))
    (fun n => (by fun_prop : Measurable _).aestronglyMeasurable)
    (fun n => (ae_restrict_mem measurableSet_Ioo).mono fun t ht => le_of_eq (by
      have h1 : 0 < (1 - t) ^ (a - 1) := rpow_pos_of_pos (sub_pos.2 ht.2) _
      rw [hw, norm_mul, norm_mul, norm_mul, norm_pow, norm_eq_abs, norm_eq_abs, norm_eq_abs,
        norm_eq_abs, abs_of_pos ht.1, abs_of_pos (he0 n), abs_of_pos h1]))
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hg t ht _).summable)
    ((integrableOn_rpow_sub_one_div hb).norm.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => by
        dsimp only
        rw [(hg t ht _).tsum_eq, norm_div, norm_eq_abs, norm_eq_abs,
          abs_of_pos (sub_pos.2 ht.2)]))
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hg t ht _)
  rw [integral_rpow_sub_one_div_one_sub hb] at h1
  exact h1.congr_fun fun n => gauss_coeff_sub ha hb n

/-- `∑ (Γ(a) Γ(b)/Γ(a+b) cₙ - 1/(n+1)) = 2ψ(1) - ψ(a) - ψ(b)` for the coefficients `cₙ` of
`F(a, b; a+b)`. -/
theorem hasSum_gaussSeries_coeff_sub (ha : 0 < a) (hb : 0 < b) :
    HasSum (fun n : ℕ => Gamma a * Gamma b / Gamma (a + b) * coeff n (gaussSeries a b (a + b)) -
      1 / ((n : ℝ) + 1)) (2 * logDeriv Gamma 1 - logDeriv Gamma a - logDeriv Gamma b) := by
  convert! (hasSum_gauss_coeff_sub ha hb).add (hasSum_one_div_add_sub ha) using 1
  · funext n
    ring
  · ring

private theorem hasSum_log {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) * (1 - x) ^ n) (-log x / (1 - x)) := by
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  have h2 := (hasSum_pow_div_log_of_abs_lt_one (x := 1 - x) (by
    rw [abs_of_pos h1]; linarith [hx.1])).div_const (1 - x)
  rw [sub_sub_cancel] at h2
  refine h2.congr_fun fun n => ?_
  rw [pow_succ]
  field_simp

/-- **The logarithm of `₂F₁(a, b; a+b; ·)` at `1`**: as `x → 0+`,
`Γ(a) Γ(b)/Γ(a+b) ₂F₁(a, b; a+b; 1-x) + log x → 2ψ(1) - ψ(a) - ψ(b)`. -/
theorem tendsto_ordinaryHypergeometric_add_log (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x => Gamma a * Gamma b / Gamma (a + b) *
      ordinaryHypergeometric a b (a + b) (1 - x) + log x) (𝓝[>] 0)
      (𝓝 (2 * logDeriv Gamma 1 - logDeriv Gamma a - logDeriv Gamma b)) := by
  set K := Gamma a * Gamma b / Gamma (a + b) with hK
  set d : ℕ → ℝ := fun n => K * coeff n (gaussSeries a b (a + b)) - 1 / ((n : ℝ) + 1) with hd
  have hds : HasSum d (2 * logDeriv Gamma 1 - logDeriv Gamma a - logDeriv Gamma b) :=
    hasSum_gaussSeries_coeff_sub ha hb
  have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  have h1 : Tendsto (fun x : ℝ => ∑' n, d n * (1 - x) ^ n) (𝓝[>] 0) (𝓝 (∑' n, d n)) := by
    refine tendsto_tsum_of_dominated_convergence hds.summable.abs (fun n => ?_) ?_
    · have : Continuous fun x : ℝ => d n * (1 - x) ^ n := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [hI] with x hx n
      rw [norm_mul, norm_pow, norm_eq_abs, norm_eq_abs, abs_of_pos (sub_pos.2 hx.2)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (sub_pos.2 hx.2).le (by linarith [hx.1]))
  have h2 : Tendsto (fun x : ℝ => log x * x / (1 - x)) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun x : ℝ => 1 - x) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun x : ℝ => 1 - x := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h4 : Tendsto (fun x : ℝ => log x * x) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_rpow_nhdsGT_zero one_pos
    simpa [Pi.div_def] using h4.div h3 one_ne_zero
  have h4 := h1.sub h2
  rw [hds.tsum_eq, sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [hI] with x hx
  have h5 : 0 < 1 - x := sub_pos.2 hx.2
  have h6 := ((convUnit_gaussSeries (a := a) (b := b) (add_pos ha hb)).hasSum (x := 1 - x) (by
    rw [abs_of_pos h5]; linarith [hx.1])).mul_left K
  have h7 : ∑' n, d n * (1 - x) ^ n =
      K * (gaussSeries a b (a + b)).sumAt (1 - x) - -log x / (1 - x) := by
    rw [← (h6.sub (hasSum_log hx)).tsum_eq]
    exact tsum_congr fun n => by rw [hd]; ring
  rw [h7, sumAt_gaussSeries]
  field_simp
  ring

/-- For `0 < a, b ≤ 1` and `0 < x < 1`: `-log x ≤ Γ(a) Γ(b)/Γ(a+b) ₂F₁(a, b; a+b; 1-x)`. -/
theorem neg_log_le_ordinaryHypergeometric (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : -log x ≤
      Gamma a * Gamma b / Gamma (a + b) * ordinaryHypergeometric a b (a + b) (1 - x) := by
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  have h2 := ((convUnit_gaussSeries (a := a) (b := b) (add_pos ha hb)).hasSum (x := 1 - x) (by
    rw [abs_of_pos h1]; linarith [hx.1])).mul_left (Gamma a * Gamma b / Gamma (a + b))
  rw [sumAt_gaussSeries] at h2
  have h3 : -log x ≤ -log x / (1 - x) := by
    rw [le_div_iff₀ h1]
    have := log_neg hx.1 hx.2
    nlinarith [hx.1]
  refine h3.trans (hasSum_le (fun n => ?_) (hasSum_log hx) h2)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h4 : 0 ≤ Gamma a * Gamma b / Gamma (a + b) * coeff n (gaussSeries a b (a + b)) -
      1 / ((n : ℝ) + a) := by
    rw [gauss_coeff_sub ha hb]
    refine setIntegral_nonneg measurableSet_Ioo fun t ht => ?_
    have h5 := ascPochhammer_pos n a ha
    have h6 : 1 ≤ t ^ (b - 1) :=
      one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2.le (by linarith)
    have h7 : 0 ≤ (1 - t) ^ (a - 1) := rpow_nonneg (sub_pos.2 ht.2).le _
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ht.1.le _)
      (mul_nonneg (by linarith) h7))
  have h5 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + a) := by gcongr
  linarith

end Real
