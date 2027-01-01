/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.PowerSeriesUnitDisc
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# The hypergeometric series of Gauss as a formal power series

Context: pure mathematics. Nothing here concerns cryptography, code-breaking or security.

`gaussSeries a b c = ∑ (a)ₙ (b)ₙ / ((c)ₙ n!) Xⁿ` in `ℝ⟦X⟧`, with the coefficients
`ordinaryHypergeometricCoefficient` of Mathlib. For `c > 0`:

* `gaussSeries_contiguous`: `F(a, b; c) = F(a, b+1; c+1) - a(c-b)/(c(c+1)) x F(a+1, b+1; c+2)`;
* `gaussSeries_equation`: the differential equation of Gauss;
* `coeff_gaussSeries_mul_inv_nonneg`: the quotient `F(a, b+1; c+1) / F(a, b; c)`, which Gauss wrote
  as a continued fraction, has coefficients `≥ 0` for `0 ≤ a ≤ c + 1`, `0 ≤ b ≤ c`;
* `coeff_logDeriv_gaussSeries_le`: the coefficients of `F'/F` are `≤ min(a, b)` for
  `0 ≤ a, b ≤ c`;
* `convUnit_gaussSeries_inv`: `1/F` converges for `|x| < 1` if `0 < a ≤ 1`, `0 < b ≤ c`.
-/

open Finset
open scoped PowerSeries

noncomputable section

namespace PowerSeries

/-- The series of Gauss `F(a, b; c)` as a formal power series. -/
abbrev gaussSeries (a b c : ℝ) : ℝ⟦X⟧ := mk (ordinaryHypergeometricCoefficient a b c)

variable {a b c : ℝ}

theorem gaussSeries_symm (a b c : ℝ) : gaussSeries a b c = gaussSeries b a c := by
  ext n
  simp only [coeff_mk, ordinaryHypergeometricCoefficient]
  ring

@[simp]
theorem constantCoeff_gaussSeries (a b c : ℝ) : constantCoeff (gaussSeries a b c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [ordinaryHypergeometricCoefficient]

/-- The recursion of the coefficients. -/
theorem coeff_succ_gaussSeries (hc : 0 < c) (n : ℕ) : coeff (n + 1) (gaussSeries a b c) =
    (a + n) * (b + n) / ((n + 1) * (c + n)) * coeff n (gaussSeries a b c) := by
  have h := ascPochhammer_pos n c hc
  simp only [coeff_mk, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval,
    Nat.factorial_succ]
  push_cast
  field_simp

private theorem ascPochhammer_shift (x : ℝ) (n : ℕ) :
    x * (ascPochhammer ℝ n).eval (x + 1) = (x + n) * (ascPochhammer ℝ n).eval x := by
  have h1 := ascPochhammer_succ_eval n x
  rw [ascPochhammer_succ_left] at h1
  simpa [mul_comm] using h1

/-- `a F(a + 1, b; c + 1)` in terms of `F(a, b; c)`. -/
theorem coeff_gaussSeries_add_one (hc : 0 < c) (n : ℕ) :
    a * coeff n (gaussSeries (a + 1) b (c + 1)) =
      c * (a + n) / (c + n) * coeff n (gaussSeries a b c) := by
  have h := ascPochhammer_pos n c hc
  have h1 := ascPochhammer_pos n (c + 1) (by positivity)
  have h2 := ascPochhammer_shift a n
  have h3 := ascPochhammer_shift c n
  simp only [coeff_mk, ordinaryHypergeometricCoefficient]
  field_simp
  linear_combination (c + n) * (ascPochhammer ℝ n).eval c * (ascPochhammer ℝ n).eval b * h2 -
    (a + n) * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b * h3

/-- The relation between three neighbouring functions. -/
theorem gaussSeries_contiguous (hc : 0 < c) : gaussSeries a b c =
    gaussSeries a (b + 1) (c + 1) -
      C (a * (c - b) / (c * (c + 1))) * (X * gaussSeries (a + 1) (b + 1) (c + 2)) := by
  have hc1 : 0 < c + 1 := by positivity
  ext n
  rw [map_sub, coeff_C_mul]
  rcases n with _ | n
  · simp [ordinaryHypergeometricCoefficient]
  rw [coeff_succ_X_mul]
  have h (x : ℝ) : (ascPochhammer ℝ (n + 1)).eval x = x * (ascPochhammer ℝ n).eval (x + 1) := by
    simp [ascPochhammer_succ_left]
  have h1 := ascPochhammer_shift (c + 1) n
  have h2 := ascPochhammer_pos n (c + 1) hc1
  have h3 := ascPochhammer_pos n (c + 2) (by positivity)
  have h4 := ascPochhammer_succ_eval n (b + 1)
  have h5 := Nat.cast_pos (α := ℝ).2 n.factorial_pos
  rw [show c + 1 + 1 = c + 2 by ring] at h1
  have h6 : (ascPochhammer ℝ n).eval (c + 1) =
      (c + 1) * (ascPochhammer ℝ n).eval (c + 2) / (c + 1 + n) := by
    field_simp
    linear_combination -h1
  simp only [coeff_mk, ordinaryHypergeometricCoefficient, h a, h b, h c, h (c + 1), h4, h6,
    Nat.factorial_succ, show c + 1 + 1 = c + 2 by ring]
  push_cast
  field_simp
  ring

/-! ### The derivative and the differential equation -/

private theorem coeff_X_mul_derivative (f : ℝ⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX f) = n * coeff n f := by
  rcases n with _ | n
  · simp
  rw [coeff_succ_X_mul, coeff_derivative]
  push_cast
  ring

/-- The derivative: `(1 - x) F' = a F - (a (c - b)/c) F(a + 1, b; c + 1)`. -/
theorem one_sub_X_mul_derivative_gaussSeries (hc : 0 < c) :
    (1 - X) * d⁄dX (gaussSeries a b c) =
      C a * gaussSeries a b c - C (a * (c - b) / c) * gaussSeries (a + 1) b (c + 1) := by
  ext n
  have h1 := coeff_succ_gaussSeries (a := a) (b := b) hc n
  have h2 := coeff_gaussSeries_add_one (a := a) (b := b) hc n
  have h3 : a * (c - b) / c * coeff n (gaussSeries (a + 1) b (c + 1)) =
      (c - b) * (a + n) / (c + n) * coeff n (gaussSeries a b c) := by
    rw [show a * (c - b) / c * coeff n (gaussSeries (a + 1) b (c + 1)) =
      (c - b) / c * (a * coeff n (gaussSeries (a + 1) b (c + 1))) by ring, h2]
    field_simp
  rw [sub_mul, one_mul, map_sub, map_sub, coeff_X_mul_derivative, coeff_C_mul, coeff_C_mul, h3,
    coeff_derivative, h1]
  field_simp
  ring

/-- **The differential equation of Gauss**,
`x (1 - x) F'' + (c - (a + b + 1) x) F' = a b F`. -/
theorem gaussSeries_equation (hc : 0 < c) :
    X * (1 - X) * d⁄dX (d⁄dX (gaussSeries a b c)) +
      (C c - C (a + b + 1) * X) * d⁄dX (gaussSeries a b c) = C (a * b) * gaussSeries a b c := by
  set F := gaussSeries a b c with hF
  have h1 : d⁄dX (X * d⁄dX F) = d⁄dX F + X * d⁄dX (d⁄dX F) := by
    rw [Derivation.leibniz, derivative_X]
    simp only [smul_eq_mul]
    ring
  have h2 : X * (1 - X) * d⁄dX (d⁄dX F) + (C c - C (a + b + 1) * X) * d⁄dX F =
      d⁄dX (X * d⁄dX F) + C (c - 1) * d⁄dX F - X * d⁄dX (X * d⁄dX F) -
        C (a + b) * (X * d⁄dX F) := by
    rw [h1]
    simp only [map_add, map_sub, map_one]
    ring
  rw [h2]
  ext n
  have h3 := coeff_succ_gaussSeries (a := a) (b := b) hc n
  rw [← hF] at h3
  rw [map_sub, map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_mul_derivative,
    coeff_X_mul_derivative, coeff_derivative, coeff_X_mul_derivative, coeff_derivative, h3]
  push_cast
  field_simp
  ring

/-! ### Quotients -/

/-- **The quotient of Gauss** `F(a, b+1; c+1) / F(a, b; c)` has coefficients `≥ 0`. -/
theorem coeff_gaussSeries_mul_inv_nonneg (ha : 0 ≤ a) (hac : a ≤ c + 1) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hc : 0 < c) (n : ℕ) :
    0 ≤ coeff n (gaussSeries a (b + 1) (c + 1) * (gaussSeries a b c)⁻¹) := by
  induction n using Nat.strong_induction_on generalizing a b c with
  | _ n ih =>
    rcases n with _ | n
    · simp
    have hc1 : 0 < c + 1 := by positivity
    have h0 : gaussSeries a b c * (gaussSeries a b c)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have h1 : (gaussSeries a (b + 1) (c + 1))⁻¹ * gaussSeries a (b + 1) (c + 1) = 1 :=
      PowerSeries.inv_mul_cancel _ (by simp)
    have h2 : gaussSeries a (b + 1) (c + 1) * (gaussSeries a b c)⁻¹ =
        1 + C (a * (c - b) / (c * (c + 1))) *
          (X * (gaussSeries (b + 1) (a + 1) (c + 1 + 1) * (gaussSeries (b + 1) a (c + 1))⁻¹ *
            (gaussSeries a (b + 1) (c + 1) * (gaussSeries a b c)⁻¹))) := by
      rw [gaussSeries_symm (b + 1) (a + 1), gaussSeries_symm (b + 1) a,
        show c + 1 + 1 = c + 2 by ring]
      linear_combination (-(gaussSeries a b c)⁻¹) * gaussSeries_contiguous (a := a) (b := b) hc +
        h0 - C (a * (c - b) / (c * (c + 1))) * X * gaussSeries (a + 1) (b + 1) (c + 2) *
          (gaussSeries a b c)⁻¹ * h1
    rw [h2, map_add, coeff_one, ite_eq_right (by omega), zero_add, coeff_C_mul, coeff_succ_X_mul,
      coeff_mul]
    refine mul_nonneg (div_nonneg (mul_nonneg ha (by linarith)) (by positivity))
      (sum_nonneg fun p hp => mul_nonneg ?_ ?_)
    · exact ih p.1 (by have := mem_antidiagonal.1 hp; omega) (by linarith) (by linarith) ha hac hc1
    · exact ih p.2 (by have := mem_antidiagonal.1 hp; omega) ha hac hb hbc hc

private theorem coeff_logDeriv_gaussSeries_le_left (ha : 0 ≤ a) (hac : a ≤ c) (hb : 0 ≤ b)
    (hbc : b ≤ c) (hc : 0 < c) (n : ℕ) :
    coeff n (d⁄dX (gaussSeries a b c) * (gaussSeries a b c)⁻¹) ≤ a := by
  have h0 : gaussSeries a b c * (gaussSeries a b c)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have h1 : (1 - X : ℝ⟦X⟧) * (1 - X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have h2 : d⁄dX (gaussSeries a b c) * (gaussSeries a b c)⁻¹ =
      C a * (1 - X)⁻¹ - C (a * (c - b) / c) * ((1 - X)⁻¹ *
        (gaussSeries b (a + 1) (c + 1) * (gaussSeries b a c)⁻¹)) := by
    rw [gaussSeries_symm b (a + 1), gaussSeries_symm b a]
    linear_combination (1 - X)⁻¹ * (gaussSeries a b c)⁻¹ *
      one_sub_X_mul_derivative_gaussSeries (a := a) (b := b) hc + C a * (1 - X)⁻¹ * h0 -
      d⁄dX (gaussSeries a b c) * (gaussSeries a b c)⁻¹ * h1
  rw [h2, map_sub, coeff_C_mul, coeff_C_mul, one_sub_X_inv]
  have h3 : 0 ≤ coeff n (mk 1 * (gaussSeries b (a + 1) (c + 1) * (gaussSeries b a c)⁻¹)) :=
    coeff_mul_nonneg (fun n => by simp)
      (coeff_gaussSeries_mul_inv_nonneg hb (by linarith) ha hac hc) n
  have h4 : 0 ≤ a * (c - b) / c := div_nonneg (mul_nonneg ha (by linarith)) hc.le
  simpa using mul_nonneg h4 h3

/-- The coefficients of `F'/F` are at most `min(a, b)`. -/
theorem coeff_logDeriv_gaussSeries_le (ha : 0 ≤ a) (hac : a ≤ c) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hc : 0 < c) (n : ℕ) :
    coeff n (d⁄dX (gaussSeries a b c) * (gaussSeries a b c)⁻¹) ≤ min a b :=
  le_min (coeff_logDeriv_gaussSeries_le_left ha hac hb hbc hc n)
    (gaussSeries_symm a b c ▸ coeff_logDeriv_gaussSeries_le_left hb hbc ha hac hc n)

/-- A series `Y` with `Y(0) ≥ 0` and `Y' = Y P` has coefficients `≥ 0` if `P` has. -/
theorem coeff_nonneg_of_derivative_eq_mul {Y P : ℝ⟦X⟧} (h0 : 0 ≤ constantCoeff Y)
    (hY : d⁄dX Y = Y * P) (hP : ∀ n, 0 ≤ coeff n P) (n : ℕ) : 0 ≤ coeff n Y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa using h0
    have h := congr_arg (coeff n) hY
    rw [coeff_derivative, coeff_mul] at h
    have h1 : 0 ≤ coeff (n + 1) Y * ((n : ℝ) + 1) := h ▸ sum_nonneg fun p hp =>
      mul_nonneg (ih p.1 (by have := mem_antidiagonal.1 hp; omega)) (hP _)
    exact nonneg_of_mul_nonneg_left h1 (by positivity)

private theorem derivative_prod_inv {ι : Type*} (s : Finset ι) (F : ι → ℝ⟦X⟧)
    (h : ∀ i ∈ s, constantCoeff (F i) ≠ 0) : d⁄dX (∏ i ∈ s, F i)⁻¹ =
      -((∏ i ∈ s, F i)⁻¹ * ∑ i ∈ s, d⁄dX (F i) * (F i)⁻¹) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : F i * (F i)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (h i (mem_insert_self i s))
    rw [prod_insert hi, sum_insert hi, PowerSeries.mul_inv_rev, Derivation.leibniz,
      ih fun j hj => h j (mem_insert_of_mem hj), derivative_inv']
    simp only [smul_eq_mul]
    ring

/-- If the coefficients of `Fᵢ'/Fᵢ` are at most `mᵢ` and `∑ mᵢ ≤ 1`, then `1/((1 - x) ∏ Fᵢ)` has
coefficients `≥ 0`. -/
theorem coeff_inv_one_sub_X_mul_prod_nonneg {ι : Type*} (s : Finset ι) {F : ι → ℝ⟦X⟧} {m : ι → ℝ}
    (h0 : ∀ i ∈ s, constantCoeff (F i) = 1)
    (hm : ∀ i ∈ s, ∀ n, coeff n (d⁄dX (F i) * (F i)⁻¹) ≤ m i) (hs : ∑ i ∈ s, m i ≤ 1) (n : ℕ) :
    0 ≤ coeff n ((1 - X) * ∏ i ∈ s, F i)⁻¹ := by
  refine coeff_nonneg_of_derivative_eq_mul
    (P := (1 - X)⁻¹ - ∑ i ∈ s, d⁄dX (F i) * (F i)⁻¹) ?_ ?_ (fun n => ?_) n
  · simp [prod_congr rfl h0]
  · rw [PowerSeries.mul_inv_rev, Derivation.leibniz, derivative_prod_inv s F fun i hi => by
      simp [h0 i hi], derivative_inv']
    simp only [smul_eq_mul, map_sub, derivative_X, Derivation.map_one_eq_zero]
    ring
  · rw [map_sub, map_sum, one_sub_X_inv]
    have := sum_le_sum fun i hi => hm i hi n
    simp only [coeff_mk, Pi.one_apply]
    linarith

/-! ### Convergence -/

theorem convUnit_gaussSeries (hc : 0 < c) : (gaussSeries a b c).ConvUnit := fun x hx => by
  have h1 : 1 ≤ (ordinaryHypergeometricSeries ℝ a b c).radius := by
    by_cases ha : ∃ k : ℕ, a = -k
    · obtain ⟨k, rfl⟩ := ha
      simp [ordinaryHypergeometric_radius_top_of_neg_nat₁]
    by_cases hb : ∃ k : ℕ, b = -k
    · obtain ⟨k, rfl⟩ := hb
      simp [ordinaryHypergeometric_radius_top_of_neg_nat₂]
    rw [ordinaryHypergeometricSeries_radius_eq_one]
    intro k
    refine ⟨fun h => ha ⟨k, by linarith⟩, fun h => hb ⟨k, by linarith⟩, fun h => ?_⟩
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have h2 := (ordinaryHypergeometricSeries ℝ a b c).summable (x := x) (by
    refine Metric.mem_eball.2 (lt_of_lt_of_le ?_ h1)
    rw [edist_zero_right, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_lt_one.2 hx)
  simpa only [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, coeff_mk] using h2

theorem sumAt_gaussSeries (a b c x : ℝ) :
    (gaussSeries a b c).sumAt x = ordinaryHypergeometric a b c x := by
  simp only [ordinaryHypergeometric_eq_tsum, sumAt, coeff_mk, smul_eq_mul]

theorem coeff_gaussSeries_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    0 < coeff n (gaussSeries a b c) := by
  have h1 := ascPochhammer_pos n a ha
  have h2 := ascPochhammer_pos n b hb
  have h3 := ascPochhammer_pos n c hc
  have h4 := n.factorial_pos
  simp only [coeff_mk, ordinaryHypergeometricCoefficient]
  positivity

/-- For `0 < a ≤ 1`, `0 < b ≤ c` the inverse of `F(a, b; c)` converges for `|x| < 1` too: the
quotients of consecutive coefficients of `F` do not decrease. -/
theorem convUnit_gaussSeries_inv (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hbc : b ≤ c) :
    (gaussSeries a b c)⁻¹.ConvUnit := by
  have hc := hb.trans_le hbc
  have hpos := coeff_gaussSeries_pos ha hb hc
  refine (convUnit_gaussSeries (a := a) (b := b) hc).of_abs_le
    (abs_coeff_inv_le_of_logConvex (constantCoeff_gaussSeries a b c) hpos fun m n hmn => ?_)
  rw [coeff_succ_gaussSeries hc, coeff_succ_gaussSeries hc]
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h1 : (a + m) / (m + 1) ≤ (a + n) / (n + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : (b + m) / (c + m) ≤ (b + n) / (c + n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 : (a + m) * (b + m) / ((m + 1) * (c + m)) ≤ (a + n) * (b + n) / ((n + 1) * (c + n)) := by
    rw [← div_mul_div_comm, ← div_mul_div_comm]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  calc _ = (a + m) * (b + m) / ((m + 1) * (c + m)) *
        (coeff m (gaussSeries a b c) * coeff n (gaussSeries a b c)) := by ring
    _ ≤ (a + n) * (b + n) / ((n + 1) * (c + n)) *
        (coeff m (gaussSeries a b c) * coeff n (gaussSeries a b c)) :=
      mul_le_mul_of_nonneg_right h3 (mul_pos (hpos m) (hpos n)).le
    _ = _ := by ring

end PowerSeries
