import LeanProton.HypergeometricTau
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The integral of Klebanov and Witten as a sum over string levels

Context (true and complete): mathematical physics (proton decay in M-theory on `G₂` manifolds).
Nothing here concerns cryptography or security.

`kwIntegral θ = ∫₀¹ dx / (x (1 - x)) ∏ᵢ (sin πθᵢ / (Fᵢ(x) Fᵢ(1 - x)))^{1/2}` is the integral over
the worldsheet of Klebanov and Witten (hep-th/0304079) for the amplitude of four fields at the
intersection of two branes, `θᵢ` being `1` minus the angle divided by `π`, and `α' = 1`. Here:

* `levelWeight_nonneg`: the weights `wₙ(q)` of the string levels are `≥ 0` if `∑ θᵢ = 2`;
* `kwIntegral_eq_levels`: `kwIntegral θ = ∫_{ℝ³} ∑ₙ wₙ(q) / (|q|² + n) d³q`, and the sum is
  integrable; it converges for every `q ≠ 0` (`summable_levels`).

*Proof.* The product of the square roots is a Gaussian integral over `q`. The function of `x` and
`q` under both integrals is a power series in `x` with coefficients `≥ 0`, times `x^{|q|² - 1}`;
then the theorem of Tonelli.
-/

open MeasureTheory Set Filter Real PowerSeries
open scoped Topology ENNReal

noncomputable section

namespace Proton

/-! ### The integral -/

/-- The integrand `∏ √(sin π θᵢ / (Fᵢ(x) Fᵢ(1 - x))) / (x (1 - x))`. -/
def kwIntegrand (θ : Fin 3 → ℝ) (x : ℝ) : ℝ :=
  (x * (1 - x))⁻¹ * ∏ i, √(sin (π * θ i) / (hypF (θ i) x * hypF (θ i) (1 - x)))

/-- The integral `I(θ)` of Klebanov and Witten. -/
def kwIntegral (θ : Fin 3 → ℝ) : ℝ := ∫ x in Ioo (0 : ℝ) 1, kwIntegrand θ x

/-! ### The levels -/

/-- The series `exp(∑ qᵢ² A_i(x)) / ((1 - x) F₁(x) F₂(x) F₃(x))`. -/
def levelSeries (θ : Fin 3 → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ⟦X⟧ :=
  (PowerSeries.exp ℝ).subst (∑ i, C (q i ^ 2) * tauSeries (θ i)) *
    ((1 - X) * ∏ i, hypSeries (θ i))⁻¹

/-- The weight `w_n(q)` of the string level `n` at the momentum `q`. -/
def levelWeight (θ : Fin 3 → ℝ) (n : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  rexp (-∑ i, q i ^ 2 * logDelta (θ i)) * coeff n (levelSeries θ q)

variable {θ : Fin 3 → ℝ} {q : EuclideanSpace ℝ (Fin 3)} {x : ℝ}

private theorem abs_lt_one_of_mem (hx : x ∈ Ioo (0 : ℝ) 1) : |x| < 1 := by
  rw [abs_of_pos hx.1]; exact hx.2

private theorem constantCoeff_expo (θ : Fin 3 → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    constantCoeff (∑ i, C (q i ^ 2) * tauSeries (θ i)) = 0 := by simp

/-- The weight of the level `0` is a Gaussian function of `q`. -/
theorem levelWeight_zero_eq_exp (θ : Fin 3 → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    levelWeight θ 0 q = rexp (-∑ i, q i ^ 2 * logDelta (θ i)) := by
  have h1 : coeff 0 (levelSeries θ q) = 1 := by
    rw [levelSeries, coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_exp_subst (constantCoeff_expo θ q)]
    simp
  rw [levelWeight, h1, mul_one]

/-- The weight of the gauge bosons in seven dimensions, `w₀(q) = ∏ δ(θᵢ)^(-qᵢ²)`. -/
theorem levelWeight_zero (θ : Fin 3 → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    levelWeight θ 0 q = ∏ i, rexp (logDelta (θ i)) ^ (-(q i ^ 2)) := by
  rw [levelWeight_zero_eq_exp, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.exp_mul]
  congr 1
  ring

private theorem convUnit_expo (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) (q : EuclideanSpace ℝ (Fin 3)) :
    (∑ i, C (q i ^ 2) * tauSeries (θ i)).ConvUnit :=
  convUnit_sum fun i _ => (convUnit_C _).mul (convUnit_tauSeries (hθ i))

private theorem sumAt_expo (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) (q : EuclideanSpace ℝ (Fin 3))
    (hx : |x| < 1) : (∑ i, C (q i ^ 2) * tauSeries (θ i)).sumAt x =
      ∑ i, q i ^ 2 * (tauSeries (θ i)).sumAt x := by
  rw [sumAt_sum (fun i _ => (convUnit_C _).mul (convUnit_tauSeries (hθ i))) hx]
  exact Finset.sum_congr rfl fun i _ => by
    rw [(convUnit_C _).sumAt_mul (convUnit_tauSeries (hθ i)) hx, sumAt_C]

private theorem convUnit_denom (θ : Fin 3 → ℝ) : ((1 - X) * ∏ i, hypSeries (θ i)).ConvUnit :=
  convUnit_one_sub_X.mul (convUnit_prod fun i _ => convUnit_hypSeries (θ i))

private theorem convUnit_denom_inv (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) :
    ((1 - X) * ∏ i, hypSeries (θ i))⁻¹.ConvUnit :=
  convUnit_one_sub_X_inv.mul_inv (convUnit_prod_inv fun i _ => convUnit_hypSeries_inv (hθ i))

/-- The sum of the series `1 / ((1 - x) F₁ F₂ F₃)`. -/
theorem sumAt_inv_one_sub_mul_prod (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) (hx : |x| < 1) :
    ((1 - X) * ∏ i, hypSeries (θ i))⁻¹.sumAt x = ((1 - x) * ∏ i, hypF (θ i) x)⁻¹ := by
  rw [(convUnit_denom θ).sumAt_inv (convUnit_denom_inv hθ) (by simp) hx,
    convUnit_one_sub_X.sumAt_mul (convUnit_prod fun i _ => convUnit_hypSeries (θ i)) hx,
    sumAt_prod (fun i _ => convUnit_hypSeries (θ i)) hx, sumAt_one_sub_X]
  simp only [hypF_eq_sumAt]

/-- The function whose coefficients are the weights. -/
theorem hasSum_levelWeight (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1)
    (q : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ => levelWeight θ n q * x ^ (‖q‖ ^ 2 + n))
      (rexp (-∑ i, q i ^ 2 * tau (θ i) x) / ((1 - x) * ∏ i, hypF (θ i) x)) := by
  have hx' := abs_lt_one_of_mem hx
  have h0 := constantCoeff_expo θ q
  have h1 := (convUnit_expo hθ q).exp_subst h0
  have h2 : (levelSeries θ q).sumAt x = rexp (∑ i, q i ^ 2 * (tauSeries (θ i)).sumAt x) *
      ((1 - x) * ∏ i, hypF (θ i) x)⁻¹ := by
    rw [levelSeries, h1.sumAt_mul (convUnit_denom_inv hθ) hx',
      (convUnit_expo hθ q).sumAt_exp_subst h0 hx', sumAt_expo hθ q hx',
      sumAt_inv_one_sub_mul_prod hθ hx']
  have h3 := ((h1.mul (convUnit_denom_inv hθ)).hasSum hx').mul_left
    (rexp (-∑ i, q i ^ 2 * logDelta (θ i)) * x ^ (‖q‖ ^ 2))
  have h4 : rexp (-∑ i, q i ^ 2 * logDelta (θ i)) * x ^ (‖q‖ ^ 2) * (levelSeries θ q).sumAt x =
      rexp (-∑ i, q i ^ 2 * tau (θ i) x) / ((1 - x) * ∏ i, hypF (θ i) x) := by
    rw [h2, rpow_def_of_pos hx.1, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, div_eq_mul_inv]
    congr 2
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tau_eq (hθ i) hx]
    ring
  rw [← h4]
  refine h3.congr_fun fun n => ?_
  rw [levelWeight, levelSeries, rpow_add_natCast hx.1.ne']
  ring

/-- **The levels have weights `≥ 0`.** -/
theorem levelWeight_nonneg (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1)
    (hs : ∑ i, θ i = 2) (n : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : 0 ≤ levelWeight θ n q := by
  refine mul_nonneg (Real.exp_nonneg _) (coeff_mul_nonneg
    (coeff_exp_subst_nonneg (constantCoeff_expo θ q) fun n => ?_)
    (coeff_inv_mul_prod_nonneg Finset.univ (fun i _ => hθ i) ?_) n)
  · rw [map_sum]
    exact Finset.sum_nonneg fun i _ => by
      rw [coeff_C_mul]
      exact mul_nonneg (sq_nonneg _) (coeff_tauSeries_nonneg (hθ i) n)
  · calc ∑ i, min (θ i) (1 - θ i) ≤ ∑ i, (1 - θ i) :=
          Finset.sum_le_sum fun i _ => min_le_right _ _
      _ = 1 := by rw [Finset.sum_sub_distrib, hs]; norm_num

/-! ### The integrand -/

/-- The symmetry `x ↦ 1 - x` of the worldsheet. -/
theorem kwIntegrand_one_sub (θ : Fin 3 → ℝ) (x : ℝ) :
    kwIntegrand θ (1 - x) = kwIntegrand θ x := by
  simp only [kwIntegrand, sub_sub_cancel, mul_comm]

private theorem prod_hypF_pos (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < (1 - x) * ∏ i, hypF (θ i) x :=
  mul_pos (sub_pos.2 hx.2) (Finset.prod_pos fun i _ => hypF_pos (hθ i) hx.1.le hx.2)

/-- The integrand in terms of `τ`. -/
theorem kwIntegrand_eq (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    kwIntegrand θ x =
      x⁻¹ * ((1 - x) * ∏ i, hypF (θ i) x)⁻¹ * ∏ i, √(π / tau (θ i) x) := by
  have h (i : Fin 3) : √(sin (π * θ i) / (hypF (θ i) x * hypF (θ i) (1 - x))) =
      (hypF (θ i) x)⁻¹ * √(π / tau (θ i) x) := by
    have h1 := hypF_pos (hθ i) hx.1.le hx.2
    have h2 := hypF_pos (hθ i) (sub_pos.2 hx.2).le (by linarith [hx.1])
    have h3 := sin_pi_mul_pos (hθ i)
    have h4 : sin (π * θ i) / (hypF (θ i) x * hypF (θ i) (1 - x)) =
        (hypF (θ i) x)⁻¹ ^ 2 * (π / tau (θ i) x) := by
      rw [tau]
      field_simp
    rw [h4, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  rw [kwIntegrand, Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, mul_inv, mul_inv]
  ring

theorem kwIntegrand_nonneg (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ kwIntegrand θ x := by
  have h1 := prod_hypF_pos hθ hx
  have h2 := hx.1
  rw [kwIntegrand_eq hθ hx]
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => sqrt_nonneg _)

private theorem continuousOn_kwIntegrand (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (kwIntegrand θ) (Ioo 0 1) := by
  refine ContinuousOn.congr (f := fun x => x⁻¹ * ((1 - x) * ∏ i, hypF (θ i) x)⁻¹ *
    ∏ i, √(π / tau (θ i) x)) ?_ fun x hx => kwIntegrand_eq hθ hx
  refine ((continuousOn_id.inv₀ fun x (hx : x ∈ Ioo (0 : ℝ) 1) => hx.1.ne').mul
    (ContinuousOn.inv₀ ?_ fun x hx => (prod_hypF_pos hθ hx).ne')).mul
    (continuousOn_finsetProd _ fun i _ => (continuousOn_const.div (continuousOn_tau (hθ i))
      fun x hx => (tau_pos (hθ i) hx).ne').sqrt)
  exact (by fun_prop : Continuous fun x : ℝ => 1 - x).continuousOn.mul
    (continuousOn_finsetProd _ fun i _ =>
      (continuousOn_hypF (θ i)).mono (Ioo_subset_Ioo_left (by norm_num)))

/-! ### Integrability at the ends -/

private theorem hasDerivAt_sqrt_log {a : ℝ} (hx : 0 < x) (h : 0 < a - log x) :
    HasDerivAt (fun y => 2 * (√(a - log y))⁻¹) (x⁻¹ * (√(a - log x))⁻¹ ^ 3) x := by
  have h1 : HasDerivAt (fun y => a - log y) (-x⁻¹) x := (hasDerivAt_log hx.ne').const_sub a
  have h2 := ((h1.sqrt h.ne').inv (sqrt_pos.2 h).ne').const_mul 2
  refine h2.congr_deriv ?_
  have h3 := sqrt_pos.2 h
  field_simp

private theorem tendsto_sqrt_log (a : ℝ) :
    Tendsto (fun y => 2 * (√(a - log y))⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun y => a - log y) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ a (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  simpa using ((tendsto_sqrt_atTop.comp h1).inv_tendsto_atTop).const_mul 2

/-- `1 / (x (a - ln x)^{3/2})` is integrable at `0`. -/
theorem integrableOn_inv_mul_sqrt_log {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x => x⁻¹ * (√(a - log x))⁻¹ ^ 3) (Ioc 0 (1 / 2)) := by
  have hlog (x : ℝ) (hx0 : 0 < x) (hx : x ≤ 1 / 2) : 0 < -log x :=
    neg_pos.2 (log_neg hx0 (by linarith))
  have h0 : IntegrableOn (fun x => x⁻¹ * (√(0 - log x))⁻¹ ^ 3) (Ioc 0 (1 / 2)) := by
    refine intervalIntegral.integrableOn_deriv_of_nonneg
      (g := fun y => 2 * (√(0 - log y))⁻¹) (fun x hx => ?_)
      (fun x hx => hasDerivAt_sqrt_log hx.1 ?_) fun x hx => ?_
    · rcases hx.1.eq_or_lt with h | h
      · subst h
        have h1 : ContinuousWithinAt (fun y => 2 * (√(0 - log y))⁻¹) (Ioi 0) 0 := by
          simpa [ContinuousWithinAt] using tendsto_sqrt_log 0
        exact (continuousWithinAt_Ioi_iff_Ici.1 h1).mono Icc_subset_Ici_self
      · exact (hasDerivAt_sqrt_log h (by
          rw [zero_sub]; exact hlog x h hx.2)).continuousAt.continuousWithinAt
    · rw [zero_sub]
      exact hlog x hx.1 hx.2.le
    · have := hx.1
      positivity
  refine Integrable.mono' h0 (by fun_prop : Measurable _).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_)
  have h1 := hlog x hx.1 hx.2
  have h2 := hx.1
  have h3 : 0 < √(0 - log x) := sqrt_pos.2 (by linarith)
  rw [norm_of_nonneg (by positivity)]
  gcongr

/-- `∫₀^{1/2} dx / (x (a - ln x)^{3/2}) = 2/√(a + ln 2)` for `a ≥ 0`. -/
theorem integral_inv_mul_sqrt_log {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ioc (0 : ℝ) (1 / 2), x⁻¹ * (√(a - log x))⁻¹ ^ 3 = 2 / √(a + log 2) := by
  have hlog (x : ℝ) (hx0 : 0 < x) (hx : x ≤ 1 / 2) : 0 < a - log x := by
    linarith [log_neg hx0 (by linarith)]
  rw [← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num)
      (fun x hx => hasDerivAt_sqrt_log hx.1 (hlog x hx.1 hx.2.le))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
        (integrableOn_inv_mul_sqrt_log ha)) (tendsto_sqrt_log a)
      (((hasDerivAt_sqrt_log (by norm_num) (hlog (1 / 2) (by norm_num) le_rfl)
        ).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)]
  rw [sub_zero, one_div, log_inv, sub_neg_eq_add, div_eq_mul_inv]

private theorem kwIntegrand_le (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    kwIntegrand θ x ≤ 2 * √π ^ 3 * (x⁻¹ * (√(0 - log x))⁻¹ ^ 3) := by
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, by linarith⟩
  have hl : 0 < 0 - log x := by linarith [log_neg hx0 hx1.2]
  have h1 (i : Fin 3) : √(sin (π * θ i) / (hypF (θ i) x * hypF (θ i) (1 - x))) ≤
      √π * (√(0 - log x))⁻¹ := by
    rw [← sqrt_inv, ← sqrt_mul pi_pos.le]
    refine sqrt_le_sqrt ?_
    have h2 := one_le_hypF (hθ i) hx0.le hx1.2
    have h3 := hypF_pos (hθ i) (sub_pos.2 hx1.2).le (by linarith)
    have h4 := sin_pi_mul_pos (hθ i)
    have h5 := neg_log_le_hypF_one_sub (hθ i) hx1
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hl]
    rw [div_mul_eq_mul_div, le_div_iff₀ h4] at h5
    calc sin (π * θ i) * (0 - log x) = -log x * sin (π * θ i) := by ring
      _ ≤ π * hypF (θ i) (1 - x) := h5
      _ ≤ π * (hypF (θ i) x * hypF (θ i) (1 - x)) := by
          gcongr
          exact le_mul_of_one_le_left h3.le h2
  have h2 : (x * (1 - x))⁻¹ ≤ 2 * x⁻¹ := by
    rw [mul_inv, mul_comm 2]
    gcongr
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc kwIntegrand θ x ≤ 2 * x⁻¹ * ∏ _i : Fin 3, √π * (√(0 - log x))⁻¹ := by
        rw [kwIntegrand]
        have : 0 ≤ (x * (1 - x))⁻¹ := inv_nonneg.2 (mul_nonneg hx0.le (by linarith))
        gcongr with i _
        exact h1 i
    _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

private theorem intervalIntegrable_left (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (kwIntegrand θ) volume 0 (1 / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  refine Integrable.mono' ((integrableOn_inv_mul_sqrt_log le_rfl).const_mul (2 * √π ^ 3)) ?_
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_)
  · exact ((continuousOn_kwIntegrand hθ).mono fun x (hx : x ∈ Ioc 0 (1 / 2)) =>
      ⟨hx.1, by linarith [hx.2]⟩).aestronglyMeasurable measurableSet_Ioc
  · rw [norm_of_nonneg (kwIntegrand_nonneg hθ ⟨hx.1, by linarith [hx.2]⟩)]
    exact kwIntegrand_le hθ hx.1 hx.2

private theorem intervalIntegrable_right (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (kwIntegrand θ) volume (1 / 2) 1 := by
  have h := ((intervalIntegrable_left hθ).comp_sub_left 1).symm
  simp only [kwIntegrand_one_sub] at h
  norm_num at h
  exact h

/-- The integrand of `kwIntegral` is integrable: at the ends it is `O(1/(x |ln x|^{3/2}))`. -/
theorem integrableOn_kwIntegrand (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (kwIntegrand θ) (Ioo 0 1) := by
  have h := (intervalIntegrable_left hθ).trans (intervalIntegrable_right hθ)
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h).mono_set
    Ioo_subset_Ioc_self

/-- Both halves of the worldsheet give the same. -/
theorem kwIntegral_eq_two_mul (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) :
    kwIntegral θ = 2 * ∫ x in Ioo (0 : ℝ) (1 / 2), kwIntegrand θ x := by
  have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 / 2) (kwIntegrand θ) 1
  simp only [kwIntegrand_one_sub] at h1
  norm_num at h1
  rw [kwIntegral, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_left hθ)
      (intervalIntegrable_right hθ)]
  norm_num
  rw [← h1]
  ring

/-! ### The function of `x` and `q` under both integrals -/

/-- The Gaussian integral with three different widths. -/
theorem lintegral_exp_neg_sum_sq {b : Fin 3 → ℝ} (hb : ∀ i, 0 < b i) :
    ∫⁻ q : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (rexp (-∑ i, q i ^ 2 * b i)) =
      ENNReal.ofReal (∏ i, √(π / b i)) := by
  have h1 (q : Fin 3 → ℝ) : rexp (-∑ i, q i ^ 2 * b i) = ∏ i, rexp (-b i * q i ^ 2) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by ring_nf
  have hI : Integrable fun q : Fin 3 → ℝ => ∏ i, rexp (-b i * q i ^ 2) :=
    Integrable.fintype_prod (f := fun i x => rexp (-b i * x ^ 2))
      fun i => integrable_exp_neg_mul_sq (hb i)
  have h2 := (PiLp.volume_preserving_ofLp (Fin 3)).lintegral_comp
    (f := fun q : Fin 3 → ℝ => ENNReal.ofReal (∏ i, rexp (-b i * q i ^ 2))) (by fun_prop)
  simp only [h1]
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun q =>
      Finset.prod_nonneg fun i _ => Real.exp_nonneg _),
    integral_fintype_prod_volume_eq_prod (fun (i : Fin 3) (x : ℝ) => rexp (-b i * x ^ 2))]
  simp only [integral_gaussian]

/-- The function `x⁻¹ exp(-∑ qᵢ² τᵢ(x)) / ((1 - x) F₁(x) F₂(x) F₃(x))`. Its integral over `q` is the
integrand of `kwIntegral`, its integral over `x` is the sum over the levels. -/
def levelKernel (θ : Fin 3 → ℝ) (x : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x⁻¹ * (rexp (-∑ i, q i ^ 2 * tau (θ i) x) / ((1 - x) * ∏ i, hypF (θ i) x))

/-- The integral of `levelKernel` over `q`. -/
theorem lintegral_levelKernel_right (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ q, ENNReal.ofReal (levelKernel θ x q) = ENNReal.ofReal (kwIntegrand θ x) := by
  have h1 : 0 ≤ x⁻¹ * ((1 - x) * ∏ i, hypF (θ i) x)⁻¹ :=
    mul_nonneg (inv_nonneg.2 hx.1.le) (inv_nonneg.2 (prod_hypF_pos hθ hx).le)
  rw [kwIntegrand_eq hθ hx, ENNReal.ofReal_mul h1,
    ← lintegral_exp_neg_sum_sq fun i => tau_pos (hθ i) hx,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun q => ?_
  rw [← ENNReal.ofReal_mul h1, levelKernel]
  ring_nf

private theorem lintegral_rpow {w s r : ℝ} (hw : 0 ≤ w) (hs : 0 < s) (hr : 0 < r) :
    ∫⁻ x in Ioo 0 r, ENNReal.ofReal (w * x ^ (s - 1)) = ENNReal.ofReal (w * r ^ s / s) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (s - 1)) (Ioo 0 r) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hr).2 (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal (h1.const_mul w)
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx =>
      mul_nonneg hw (rpow_nonneg hx.1.le _)), integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, zero_rpow hs.ne', sub_zero, mul_div_assoc]

/-- The integral over a part `(0, r)` of the worldsheet as a sum over the levels. -/
theorem lintegral_levelKernel_left (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) (hs : ∑ i, θ i = 2)
    (hq : q ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) :
    ∫⁻ x in Ioo 0 r, ENNReal.ofReal (levelKernel θ x q) =
      ∑' n : ℕ, ENNReal.ofReal (levelWeight θ n q * r ^ (‖q‖ ^ 2 + n) / (‖q‖ ^ 2 + n)) := by
  have hq0 : 0 < ‖q‖ ^ 2 := by have := norm_pos_iff.2 hq; positivity
  have h1 : EqOn (fun x => ENNReal.ofReal (levelKernel θ x q)) (fun x => ∑' n : ℕ,
      ENNReal.ofReal (levelWeight θ n q * x ^ (‖q‖ ^ 2 + n - 1))) (Ioo 0 r) := fun x hx => by
    have h2 := (hasSum_levelWeight hθ q ⟨hx.1, hx.2.trans_le hr⟩).mul_left x⁻¹
    have h3 (n : ℕ) : x⁻¹ * (levelWeight θ n q * x ^ (‖q‖ ^ 2 + n)) =
        levelWeight θ n q * x ^ (‖q‖ ^ 2 + n - 1) := by
      rw [rpow_sub_one hx.1.ne']
      ring
    simp only [h3] at h2
    beta_reduce
    rw [levelKernel, ← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => ?_) h2.summable]
    exact mul_nonneg (levelWeight_nonneg hθ hs n q) (rpow_nonneg hx.1.le _)
  rw [setLIntegral_congr_fun measurableSet_Ioo h1, lintegral_tsum fun n => by fun_prop]
  exact tsum_congr fun n =>
    lintegral_rpow (levelWeight_nonneg hθ hs n q) (by positivity) hr0

private theorem aemeasurable_levelKernel (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr : r ≤ 1) :
    AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal (levelKernel θ p.1 p.2))
      ((volume.restrict (Ioo 0 r)).prod volume) := by
  have h1 (i : Fin 3) : AEMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => tau (θ i) p.1)
      ((volume.restrict (Ioo 0 r)).prod volume) :=
    (((continuousOn_tau (hθ i)).mono (Ioo_subset_Ioo_right hr)).aemeasurable
      measurableSet_Ioo).comp_fst
  have h2 (i : Fin 3) : AEMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => hypF (θ i) p.1)
      ((volume.restrict (Ioo 0 r)).prod volume) :=
    (((continuousOn_hypF (θ i)).mono (Ioo_subset_Ioo (by norm_num) hr)).aemeasurable
      measurableSet_Ioo).comp_fst
  unfold levelKernel
  fun_prop

/-- **Tonelli**: the integral over `q` and over the part `(0, r)` of the worldsheet. -/
theorem lintegral_lintegral_levelKernel (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr : r ≤ 1) :
    ∫⁻ q, ∫⁻ x in Ioo 0 r, ENNReal.ofReal (levelKernel θ x q) =
      ENNReal.ofReal (∫ x in Ioo 0 r, kwIntegrand θ x) := by
  have h1 : IntegrableOn (kwIntegrand θ) (Ioo 0 r) :=
    (integrableOn_kwIntegrand hθ).mono_set (Ioo_subset_Ioo_right hr)
  rw [← lintegral_lintegral_swap (aemeasurable_levelKernel hθ hr),
    ofReal_integral_eq_lintegral_ofReal h1 ((ae_restrict_mem measurableSet_Ioo).mono fun x hx =>
      kwIntegrand_nonneg hθ ⟨hx.1, hx.2.trans_le hr⟩)]
  exact setLIntegral_congr_fun measurableSet_Ioo fun x hx =>
    lintegral_levelKernel_right hθ ⟨hx.1, hx.2.trans_le hr⟩

theorem aemeasurable_lintegral_levelKernel (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr : r ≤ 1) :
    AEMeasurable fun q => ∫⁻ x in Ioo 0 r, ENNReal.ofReal (levelKernel θ x q) :=
  (aemeasurable_levelKernel hθ hr).lintegral_prod_left'

/-! ### Convergence for every `q ≠ 0` -/

private theorem lintegral_left_lt_top (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) (hs : ∑ i, θ i = 2)
    (hq : q ≠ 0) : ∫⁻ x in Ioo 0 (1 / 2), ENNReal.ofReal (levelKernel θ x q) < ∞ := by
  have hq0 : 0 < ‖q‖ ^ 2 := by have := norm_pos_iff.2 hq; positivity
  have h0 := levelWeight_nonneg hθ hs (q := q)
  rw [lintegral_levelKernel_left hθ hs hq (by norm_num) (by norm_num)]
  have h1 := (hasSum_levelWeight hθ q (x := 1 / 2) (by norm_num)).summable
  have h2 : Summable fun n : ℕ =>
      levelWeight θ n q * (1 / 2) ^ (‖q‖ ^ 2 + n) / (‖q‖ ^ 2 + n) := by
    refine (h1.mul_right (‖q‖ ^ 2)⁻¹).of_nonneg_of_le (fun n => ?_) fun n => ?_
    · have := h0 n
      positivity
    · rw [div_eq_mul_inv]
      have := h0 n
      gcongr
      exact le_add_of_nonneg_right n.cast_nonneg
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => ?_) h2]
  · exact ENNReal.ofReal_lt_top
  · have := h0 n
    positivity

private theorem tau_le (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ico (1 / 2 : ℝ) 1) (i : Fin 3) :
    tau (θ i) x ≤ π / sin (π * θ i) * hypF (θ i) (1 / 2) := by
  have h1 := one_le_hypF (hθ i) (x := x) (by linarith [hx.1]) hx.2
  have h2 := sin_pi_mul_pos (hθ i)
  have h3 := hypF_pos (hθ i) (x := 1 - x) (sub_pos.2 hx.2).le (by linarith [hx.1])
  rw [tau]
  gcongr
  calc hypF (θ i) (1 - x) / hypF (θ i) x ≤ hypF (θ i) (1 - x) := div_le_self h3.le h1
    _ ≤ hypF (θ i) (1 / 2) := by
      rw [hypF_eq_sumAt, hypF_eq_sumAt]
      have h4 : 0 ≤ 1 - x := (sub_pos.2 hx.2).le
      have h5 : 1 - x ≤ 1 / 2 := by linarith [hx.1]
      refine (convUnit_hypSeries (θ i) _ ?_).tsum_le_tsum (fun n => ?_)
        (convUnit_hypSeries (θ i) _ ?_)
      · rw [abs_of_nonneg h4]
        linarith
      · have := (coeff_hypSeries_pos (hθ i) n).le
        gcongr
      · norm_num [abs_of_pos]

private theorem lintegral_right_lt_top (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1)
    (q : EuclideanSpace ℝ (Fin 3)) :
    ∫⁻ x in Ico (1 / 2) 1, ENNReal.ofReal (levelKernel θ x q) < ∞ := by
  set M : Fin 3 → ℝ := fun i => π / sin (π * θ i) * hypF (θ i) (1 / 2) with hM
  have hM0 (i : Fin 3) : 0 < M i := mul_pos (div_pos pi_pos (sin_pi_mul_pos (hθ i)))
    (hypF_pos (hθ i) (by norm_num) (by norm_num))
  set c := ∏ i, √(π / M i) with hc
  have hc0 : 0 < c := Finset.prod_pos fun i _ => sqrt_pos.2 (div_pos pi_pos (hM0 i))
  have h1 : IntegrableOn (fun x => c⁻¹ * kwIntegrand θ x) (Ico (1 / 2) 1) :=
    ((integrableOn_kwIntegrand hθ).mono_set fun x (hx : x ∈ Ico (1 / 2 : ℝ) 1) =>
      ⟨by linarith [hx.1], hx.2⟩).const_mul c⁻¹
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ico fun x hx => ?_)
    (h1.lintegral_lt_top)
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := prod_hypF_pos hθ hx'
  have h3 : rexp (-∑ i, q i ^ 2 * tau (θ i) x) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (tau_pos (hθ i) hx').le))
  have h4 : c ≤ ∏ i, √(π / tau (θ i) x) := by
    rw [hc]
    gcongr with i _
    · exact tau_pos (hθ i) hx'
    · exact tau_le hθ hx i
  have h5 := hx'.1
  calc levelKernel θ x q ≤ x⁻¹ * (1 / ((1 - x) * ∏ i, hypF (θ i) x)) := by
        rw [levelKernel]
        gcongr
    _ = c⁻¹ * (x⁻¹ * ((1 - x) * ∏ i, hypF (θ i) x)⁻¹ * c) := by field_simp
    _ ≤ c⁻¹ * kwIntegrand θ x := by
        rw [kwIntegrand_eq hθ hx']
        gcongr

private theorem lintegral_levelKernel_lt_top (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1)
    (hs : ∑ i, θ i = 2) (hq : q ≠ 0) :
    ∫⁻ x in Ioo 0 1, ENNReal.ofReal (levelKernel θ x q) < ∞ := by
  rw [← Ioo_union_Ico_eq_Ioo (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
  exact (lintegral_union_le _ _ _).trans_lt
    (ENNReal.add_lt_top.2 ⟨lintegral_left_lt_top hθ hs hq, lintegral_right_lt_top hθ q⟩)

private theorem summable_and_eq (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) (hs : ∑ i, θ i = 2) (hq : q ≠ 0) :
    (Summable fun n : ℕ => levelWeight θ n q / (‖q‖ ^ 2 + n)) ∧
      ∑' n : ℕ, levelWeight θ n q / (‖q‖ ^ 2 + n) =
        (∫⁻ x in Ioo 0 1, ENNReal.ofReal (levelKernel θ x q)).toReal := by
  have h1 := lintegral_levelKernel_lt_top hθ hs hq
  have h0 (n : ℕ) : 0 ≤ levelWeight θ n q / (‖q‖ ^ 2 + n) :=
    div_nonneg (levelWeight_nonneg hθ hs n q) (by positivity)
  rw [lintegral_levelKernel_left hθ hs hq one_pos le_rfl] at h1 ⊢
  simp only [one_rpow, mul_one] at h1 ⊢
  have h2 : Summable fun n : ℕ => levelWeight θ n q / (‖q‖ ^ 2 + n) :=
    (ENNReal.summable_toReal h1.ne).congr fun n => ENNReal.toReal_ofReal (h0 n)
  exact ⟨h2, by rw [← ENNReal.ofReal_tsum_of_nonneg h0 h2, ENNReal.toReal_ofReal (tsum_nonneg h0)]⟩

/-- The sum over the levels converges for every momentum `q ≠ 0`. -/
theorem summable_levels (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1) (hs : ∑ i, θ i = 2)
    (hq : q ≠ 0) : Summable fun n : ℕ => levelWeight θ n q / (‖q‖ ^ 2 + n) :=
  (summable_and_eq hθ hs hq).1

/-- **The integral of Klebanov and Witten as a sum over levels.** -/
theorem kwIntegral_eq_levels (hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1)
    (hs : ∑ i, θ i = 2) :
    Integrable (fun q : EuclideanSpace ℝ (Fin 3) => ∑' n : ℕ, levelWeight θ n q / (‖q‖ ^ 2 + n)) ∧
    kwIntegral θ = ∫ q : EuclideanSpace ℝ (Fin 3), ∑' n : ℕ, levelWeight θ n q / (‖q‖ ^ 2 + n) := by
  have h1 : (fun q : EuclideanSpace ℝ (Fin 3) => ∑' n : ℕ, levelWeight θ n q / (‖q‖ ^ 2 + n))
      =ᵐ[volume] fun q => (∫⁻ x in Ioo 0 1, ENNReal.ofReal (levelKernel θ x q)).toReal :=
    (Measure.ae_ne volume 0).mono fun q hq => (summable_and_eq hθ hs hq).2
  have h2 := lintegral_lintegral_levelKernel hθ le_rfl
  have h3 := aemeasurable_lintegral_levelKernel hθ le_rfl
  have h4 : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, kwIntegrand θ x :=
    setIntegral_nonneg measurableSet_Ioo fun x hx => kwIntegrand_nonneg hθ hx
  refine ⟨(integrable_toReal_of_lintegral_ne_top h3 (h2 ▸ ENNReal.ofReal_ne_top)).congr h1.symm,
    ?_⟩
  rw [integral_congr_ae h1, integral_toReal h3 ((Measure.ae_ne volume 0).mono fun q hq =>
    lintegral_levelKernel_lt_top hθ hs hq), h2, ENNReal.toReal_ofReal h4, kwIntegral]

end Proton
