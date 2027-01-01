/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.RicciFlat.Numbers

/-!
# The numbers of the table of Theorem 7.1

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 7.1: `m*₇ (1/2)^{1/7} < 7.9011` for a
singular point `ℝ³ × ℂ²/Γ`, and `m*₇ (16/27)^{1/7} < 8.0952` for the density of the conifold. Also
the number `m*₇ (1 - 2.9·10⁻⁷)^{1/7} < 8.72345843`.

## What is quoted

Nothing.

## Main statements

* `massBound_seven_mul_rpow_lt`: such a bound is an inequality between numbers of degree 14.
* `table_numbers`.
* `massBound_seven_mul_gap_lt`: the bound for all singular limits.
-/

open MetricMeasure

/-- `m*₇ d^{1/7} < m` follows from `d² j¹⁴ ω₇² < m¹⁴`. -/
theorem massBound_seven_mul_rpow_lt {d m : ℝ} (hd : 0 ≤ d) (hm : 0 ≤ m)
    (h : d ^ 2 * (besselZero 7 ^ 14 * omega 7 ^ 2) < m ^ 14) :
    massBound 7 * d ^ (1 / 7 : ℝ) < m := by
  refine lt_of_pow_lt_pow_left₀ 14 hm (lt_of_eq_of_lt ?_ h)
  have key : ∀ a : ℝ, 0 ≤ a → (a ^ (1 / 7 : ℝ)) ^ 14 = a ^ 2 := fun a ha => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, ← Real.rpow_natCast]
    norm_num
  have h2 := key (omega 7) (omega_pos 7).le
  have h3 : massBound 7 = besselZero 7 * omega 7 ^ (1 / 7 : ℝ) := by
    rw [massBound]
    norm_num
  rw [h3, mul_pow, mul_pow, key d hd, h2]
  ring

/-- **The numbers of the table.** -/
theorem table_numbers : massBound 7 * (1 / 2 : ℝ) ^ (1 / 7 : ℝ) < 7.9011 ∧
    massBound 7 * (16 / 27 : ℝ) ^ (1 / 7 : ℝ) < 8.0952 :=
  ⟨massBound_seven_mul_rpow_lt (by norm_num) (by norm_num) RicciFlat.number_7_1_half,
    massBound_seven_mul_rpow_lt (by norm_num) (by norm_num) RicciFlat.number_7_1_conifold⟩

/-- The bound for all singular limits: `m*₇ (1 - 2.9·10⁻⁷)^{1/7} < 8.72345843`. -/
theorem massBound_seven_mul_gap_lt :
    massBound 7 * (1 - 2.9e-7 : ℝ) ^ (1 / 7 : ℝ) < 8.72345843 := by
  have h1 := massBound_seven.2
  have h2 : 0 < massBound 7 := massBound_pos (by norm_num)
  refine lt_of_pow_lt_pow_left₀ 7 (by norm_num) ?_
  have h3 : ((1 - 2.9e-7 : ℝ) ^ (1 / 7 : ℝ)) ^ 7 = 1 - 2.9e-7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [mul_pow, h3]
  calc massBound 7 ^ 7 * (1 - 2.9e-7) ≤ 8.72345879 ^ 7 * (1 - 2.9e-7) := by
        gcongr
    _ < _ := by norm_num
