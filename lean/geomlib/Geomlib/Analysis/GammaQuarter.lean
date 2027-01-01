import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The quotient `Γ(x + 1/4) / Γ(x + 3/4)` and an integral of Euler

Context: pure mathematics. Nothing here concerns cryptography or security.

## Main statements

* `Real.sq_Gamma_div_Gamma_le`, `Real.le_sq_Gamma_div_Gamma`: for `x > 0`
  `16 x / (16 x² + 1) ≤ (Γ(x + 1/4) / Γ(x + 3/4))² ≤ 1 / x`.
  The two bounds differ by the factor `1 + 1 / (16 x²)`, so a few steps of the functional equation
  give good numbers for `Γ(1/4) / Γ(3/4)`.
* `Real.Gamma_div_Gamma_add_one`: one step of the functional equation for the quotient.
* `Real.integral_rpow_mul_one_sub_rpow`: the Beta integral over the real numbers.
* `Real.integral_Ioi_one_inv_sq_div_sqrt`: `∫_1^∞ ds / (s² √(1 - s⁻⁴)) = √π Γ(1/4) / (4 Γ(3/4))`.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace Real

/-- `Γ(x + 1/2)² ≤ x Γ(x)²`, by logarithmic convexity. -/
theorem sq_Gamma_add_half_le {x : ℝ} (hx : 0 < x) : Gamma (x + 1 / 2) ^ 2 ≤ x * Gamma x ^ 2 := by
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := x) (t := x + 1) (a := 1 / 2)
    (b := 1 / 2) hx (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have h0 : 0 < Gamma x := Gamma_pos_of_pos hx
  have h1 : 0 < Gamma (x + 1) := Gamma_pos_of_pos (by linarith)
  rw [← mul_rpow h0.le h1.le, ← sqrt_eq_rpow, Gamma_add_one hx.ne',
    show 1 / 2 * x + 1 / 2 * (x + 1) = x + 1 / 2 by ring] at h
  have h2 : 0 ≤ Gamma (x + 1 / 2) := (Gamma_pos_of_pos (by linarith)).le
  calc Gamma (x + 1 / 2) ^ 2 ≤ √(Gamma x * (x * Gamma x)) ^ 2 := by gcongr
    _ = x * Gamma x ^ 2 := by rw [sq_sqrt (by positivity)]; ring

private theorem ratio_lower {x : ℝ} (hx : 0 < x) :
    x / (x + 1 / 4) ≤ (Gamma (x + 1 / 4) / Gamma (x + 3 / 4)) ^ 2 * x := by
  have h := sq_Gamma_add_half_le (x := x + 1 / 4) (by linarith)
  rw [show x + 1 / 4 + 1 / 2 = x + 3 / 4 by ring] at h
  have h0 : 0 < Gamma (x + 3 / 4) := Gamma_pos_of_pos (by linarith)
  rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hx.le]

private theorem ratio_upper {x : ℝ} (hx : 0 < x) :
    (Gamma (x + 1 / 4) / Gamma (x + 3 / 4)) ^ 2 * x ≤
      (x / (x + 1 / 4)) * ((x + 3 / 4) / (x + 1 / 4)) := by
  have h := sq_Gamma_add_half_le (x := x + 3 / 4) (by linarith)
  rw [show x + 3 / 4 + 1 / 2 = x + 1 / 4 + 1 by ring, Gamma_add_one (by linarith)] at h
  have h0 : 0 < Gamma (x + 3 / 4) := Gamma_pos_of_pos (by linarith)
  rw [div_pow, div_mul_eq_mul_div, div_mul_div_comm, div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hx.le]

private theorem ratio_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (Gamma (x + n + 1 / 4) / Gamma (x + n + 3 / 4)) ^ 2 * (x + n))
      atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => x + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hi : ∀ c : ℝ, Tendsto (fun n : ℕ => c / (x + n + 1 / 4)) atTop (𝓝 0) := fun c =>
    (tendsto_atTop_add_const_right _ _ hn).const_div_atTop c
  have h1 : Tendsto (fun n : ℕ => (x + n) / (x + n + 1 / 4)) atTop (𝓝 1) := by
    have h := (hi (1 / 4)).const_sub 1
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    have : 0 < x + n + 1 / 4 := by positivity
    field_simp
    ring
  have h2 : Tendsto (fun n : ℕ => (x + n + 3 / 4) / (x + n + 1 / 4)) atTop (𝓝 1) := by
    have h := (hi (1 / 2)).const_add 1
    rw [add_zero] at h
    refine h.congr fun n => ?_
    have : 0 < x + n + 1 / 4 := by positivity
    field_simp
    ring
  have h3 := h1.mul h2
  rw [mul_one] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h3 (fun n => ratio_lower (by positivity))
    fun n => ratio_upper (by positivity)

/-- One step of the functional equation for `Γ(x + 1/4) / Γ(x + 3/4)`. -/
theorem Gamma_div_Gamma_add_one {x : ℝ} (hx : 0 < x + 1 / 4) :
    Gamma (x + 1 + 1 / 4) / Gamma (x + 1 + 3 / 4) =
      (x + 1 / 4) / (x + 3 / 4) * (Gamma (x + 1 / 4) / Gamma (x + 3 / 4)) := by
  rw [show x + 1 + 1 / 4 = x + 1 / 4 + 1 by ring, show x + 1 + 3 / 4 = x + 3 / 4 + 1 by ring,
    Gamma_add_one (by linarith), Gamma_add_one (by linarith), div_mul_div_comm]

/-- `(Γ(x + 1/4) / Γ(x + 3/4))² ≤ 1 / x`. -/
theorem sq_Gamma_div_Gamma_le {x : ℝ} (hx : 0 < x) :
    (Gamma (x + 1 / 4) / Gamma (x + 3 / 4)) ^ 2 ≤ 1 / x := by
  have hm : Monotone fun n : ℕ =>
      (Gamma (x + n + 1 / 4) / Gamma (x + n + 3 / 4)) ^ 2 * (x + n) := by
    refine monotone_nat_of_le_succ fun n => ?_
    have hy : 0 < x + n := by positivity
    rw [Nat.cast_succ, ← add_assoc, Gamma_div_Gamma_add_one (by linarith), mul_pow]
    generalize x + (n : ℝ) = y at hy ⊢
    have h : y ≤ ((y + 1 / 4) / (y + 3 / 4)) ^ 2 * (y + 1) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    calc _ ≤ (Gamma (y + 1 / 4) / Gamma (y + 3 / 4)) ^ 2 *
          (((y + 1 / 4) / (y + 3 / 4)) ^ 2 * (y + 1)) := by gcongr
      _ = _ := by ring
  have h := hm.ge_of_tendsto (ratio_tendsto hx) 0
  simp only [Nat.cast_zero, add_zero] at h
  rwa [le_div_iff₀ hx]

/-- `16 x / (16 x² + 1) ≤ (Γ(x + 1/4) / Γ(x + 3/4))²`. -/
theorem le_sq_Gamma_div_Gamma {x : ℝ} (hx : 0 < x) :
    16 * x / (16 * x ^ 2 + 1) ≤ (Gamma (x + 1 / 4) / Gamma (x + 3 / 4)) ^ 2 := by
  have hm : Antitone fun n : ℕ => (Gamma (x + n + 1 / 4) / Gamma (x + n + 3 / 4)) ^ 2 * (x + n) *
      (1 + 1 / (16 * (x + n) ^ 2)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have hy : 0 < x + n := by positivity
    rw [Nat.cast_succ, ← add_assoc, Gamma_div_Gamma_add_one (by linarith), mul_pow]
    generalize x + (n : ℝ) = y at hy ⊢
    have h : ((y + 1 / 4) / (y + 3 / 4)) ^ 2 * ((y + 1) * (1 + 1 / (16 * (y + 1) ^ 2))) ≤
        y * (1 + 1 / (16 * y ^ 2)) := by
      have e : ∀ z : ℝ, 0 < z → z * (1 + 1 / (16 * z ^ 2)) = (16 * z ^ 2 + 1) / (16 * z) := by
        intro z hz
        field_simp
      rw [e _ hy, e _ (by positivity), div_pow, div_mul_div_comm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ 16 * y ^ 2 + 16 * y + 9 := by positivity
      nlinarith
    calc _ = (Gamma (y + 1 / 4) / Gamma (y + 3 / 4)) ^ 2 *
          (((y + 1 / 4) / (y + 3 / 4)) ^ 2 * ((y + 1) * (1 + 1 / (16 * (y + 1) ^ 2)))) := by ring
      _ ≤ (Gamma (y + 1 / 4) / Gamma (y + 3 / 4)) ^ 2 * (y * (1 + 1 / (16 * y ^ 2))) := by gcongr
      _ = _ := by ring
  have hl : Tendsto (fun n : ℕ => (Gamma (x + n + 1 / 4) / Gamma (x + n + 3 / 4)) ^ 2 * (x + n) *
      (1 + 1 / (16 * (x + n) ^ 2))) atTop (𝓝 1) := by
    have hn : Tendsto (fun n : ℕ => x + n) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ => 1 / (16 * (x + n) ^ 2)) atTop (𝓝 0) :=
      (((tendsto_pow_atTop two_ne_zero).comp hn).const_mul_atTop (by norm_num)).const_div_atTop 1
    simpa using (ratio_tendsto hx).mul (h1.const_add 1)
  have h := hm.le_of_tendsto hl 0
  simp only [Nat.cast_zero, add_zero] at h
  rw [div_le_iff₀ (by positivity)]
  have e : x * (1 + 1 / (16 * x ^ 2)) = (16 * x ^ 2 + 1) / (16 * x) := by field_simp
  rw [mul_assoc, e, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul] at h
  exact h

/-- The **Beta integral** over the real numbers. -/
theorem integral_rpow_mul_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) =
      Gamma a * Gamma b / Gamma (a + b) := by
  have h : Complex.betaIntegral a b =
      ((∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have h1 : 0 ≤ 1 - x := by linarith [hx.2]
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow h1]
    push_cast
    rfl
  have h2 := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := a) (t := b) (by simpa) (by simpa)
  rw [h, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at h2
  rw [eq_div_iff (Gamma_pos_of_pos (by linarith)).ne', mul_comm]
  exact_mod_cast h2.symm

/-- The function in the Beta integral is integrable. -/
theorem intervalIntegrable_rpow_mul_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1)) volume 0 1 := by
  have h := (Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
  refine h.re.congr ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  have : (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1) =
      ((x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow h1]
    push_cast
    rfl
  simp only [this]
  exact RCLike.ofReal_re_ax _

private theorem image_inv_pow_four : (fun s : ℝ => s⁻¹ ^ 4) '' Ioi 1 = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨s, hs, rfl⟩
    have h0 : (0 : ℝ) < s := lt_trans one_pos hs
    exact ⟨by positivity, pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hs) (by norm_num)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨u ^ (-(1 / 4) : ℝ), one_lt_rpow_of_pos_of_lt_one_of_neg h0 h1 (by norm_num), ?_⟩
    change (u ^ (-(1 / 4) : ℝ))⁻¹ ^ 4 = u
    rw [← rpow_neg h0.le, neg_neg, ← rpow_natCast, ← rpow_mul h0.le]
    norm_num

private theorem hasDerivAt_inv_pow_four {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s : ℝ => s⁻¹ ^ 4) (-(4 * s⁻¹ ^ 5)) s := by
  refine ((hasDerivAt_inv hs).pow 4).congr_deriv ?_
  push_cast
  field_simp

private theorem injOn_inv_pow_four : InjOn (fun s : ℝ => s⁻¹ ^ 4) (Ioi 1) := by
  intro s hs t ht h
  have h0 : (0 : ℝ) < s := lt_trans one_pos hs
  have h1 : (0 : ℝ) < t := lt_trans one_pos ht
  exact inv_injective ((pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).1 h)

private theorem jacobian_mul {s : ℝ} (hs : s ∈ Ioi (1 : ℝ)) :
    |-(4 * s⁻¹ ^ 5)| • ((s⁻¹ ^ 4) ^ ((1 / 4 : ℝ) - 1) * (1 - s⁻¹ ^ 4) ^ ((1 / 2 : ℝ) - 1)) =
      4 * (s⁻¹ ^ 2 / √(1 - s⁻¹ ^ 4)) := by
  have h0 : (0 : ℝ) < s := lt_trans one_pos hs
  have h1 : 0 < 1 - s⁻¹ ^ 4 :=
    sub_pos.2 (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hs) (by norm_num))
  rw [abs_neg, abs_of_pos (by positivity), smul_eq_mul, sqrt_eq_rpow,
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, rpow_neg h1.le, ← rpow_natCast s⁻¹ 4,
    ← rpow_mul (by positivity)]
  rw [show ((4 : ℕ) : ℝ) * (1 / 4 - 1) = -((3 : ℕ) : ℝ) by norm_num, rpow_neg (by positivity),
    rpow_natCast]
  field_simp

/-- `1 / (s² √(1 - s⁻⁴))` is integrable on `(1, ∞)`. -/
theorem integrableOn_Ioi_one_inv_sq_div_sqrt :
    IntegrableOn (fun s : ℝ => s⁻¹ ^ 2 / √(1 - s⁻¹ ^ 4)) (Ioi 1) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (intervalIntegrable_rpow_mul_one_sub_rpow (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num))
  rw [← image_inv_pow_four, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun s hs => (hasDerivAt_inv_pow_four (lt_trans one_pos hs).ne').hasDerivWithinAt)
    injOn_inv_pow_four] at h
  have h2 := (integrableOn_congr_fun (fun s hs => jacobian_mul hs) measurableSet_Ioi).1 h
  refine (h2.const_mul (1 / 4)).congr (ae_of_all _ fun s => ?_)
  simp only
  ring

/-- **Euler**: `∫_1^∞ ds / (s² √(1 - s⁻⁴)) = √π Γ(1/4) / (4 Γ(3/4))`. -/
theorem integral_Ioi_one_inv_sq_div_sqrt :
    ∫ s in Ioi (1 : ℝ), s⁻¹ ^ 2 / √(1 - s⁻¹ ^ 4) = √π * Gamma (1 / 4) / (4 * Gamma (3 / 4)) := by
  have h := integral_rpow_mul_one_sub_rpow (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← image_inv_pow_four, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun s hs => (hasDerivAt_inv_pow_four (lt_trans one_pos hs).ne').hasDerivWithinAt)
    injOn_inv_pow_four, setIntegral_congr_fun measurableSet_Ioi (fun s hs => jacobian_mul hs),
    integral_const_mul, Gamma_one_half_eq] at h
  norm_num at h
  have h0 : Gamma (3 / 4) ≠ 0 := (Gamma_pos_of_pos (by norm_num)).ne'
  field_simp at h ⊢
  linarith

end Real
