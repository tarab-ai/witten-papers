import LeanD0Hole.Conversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The two coefficients as numbers

The coefficients `κ₈` and `κ₁₂` are written as a rational number times a zeta value times a fifth root, and enclosed
between decimal numbers. For `I₈ = -1633622445 / (512 * 396)` the product `κ₈ I₈` is given exactly and lies between
`-12.37539` and `-12.37537`. The factor `396` is the value of an elementary integral. For every `I₁₂` within `40` of
`2722172` the product `κ₁₂ I₁₂` is within `0.00025` of `13.7249`.
-/

namespace D0Hole

open Real

/-- The number `-1633622445 / (512 * 396)`. -/
noncomputable def I8val : ℝ := -1633622445 / (512 * 396)

/-- `∫_0^1 (q / 24) x ^ (5/2) x ^ (-1/7 - 1) / 7 dx = q / 396`. -/
theorem integral_horizon (q : ℝ) :
    ∫ x in (0 : ℝ)..1, q / 24 * x ^ (5 / 2 : ℝ) * x ^ (-1 / 7 - 1 : ℝ) / 7 = q / 396 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1, q / 24 * x ^ (5 / 2 : ℝ) * x ^ (-1 / 7 - 1 : ℝ) / 7
      = q / 168 * x ^ (19 / 14 : ℝ) := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, zero_rpow (by norm_num), zero_rpow (by norm_num)]; ring
    · have h1 : x ^ (5 / 2 : ℝ) * x ^ (-1 / 7 - 1 : ℝ) = x ^ (19 / 14 : ℝ) := by
        rw [← rpow_add h0]; norm_num
      rw [← h1]; ring
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num)), one_rpow, zero_rpow (by norm_num)]
  ring

/-- The number `I8val` is the integral for `q = -1633622445 / 512`. -/
theorem I8val_eq_integral :
    ∫ x in (0 : ℝ)..1, (-1633622445 / 512) / 24 * x ^ (5 / 2 : ℝ) * x ^ (-1 / 7 - 1 : ℝ) / 7
      = I8val := by
  rw [integral_horizon, I8val]; norm_num

/-- `W ^ a = 2 ^ (4a) 15 ^ (a/2) π ^ (7a/2) / 7 ^ a`. -/
theorem W_rpow (a : ℝ) :
    W ^ a = 2 ^ (4 * a) * 15 ^ (a / 2) * π ^ (7 * a / 2) / 7 ^ a := by
  have h1 : √(240 * π ^ 5) = 4 * √15 * √π ^ 5 := by
    have h := sqrt_coupling (lam := 1) one_pos
    simpa using h
  have h2 : W = 2 ^ (4 : ℝ) * 15 ^ (1 / 2 : ℝ) * π ^ (7 / 2 : ℝ) / 7 := by
    have h3 : π ^ (7 / 2 : ℝ) = √π ^ 7 := by simpa using rpow_half_nat pi_pos.le 7
    have h4 : √π ^ 2 = π := sq_sqrt pi_pos.le
    rw [W, h1, h3, ← Real.sqrt_eq_rpow, show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num]
    linear_combination (-(16 / 7) * √15 * √π ^ 5) * h4
  rw [h2, div_rpow (by positivity) (by norm_num), mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) (by positivity), ← rpow_mul (by norm_num), ← rpow_mul (by norm_num),
    ← rpow_mul pi_pos.le]
  congr 3 <;> ring_nf

theorem mul_sq_rpow (a : ℝ) : (15 * π ^ 2) ^ a = 15 ^ a * π ^ (2 * a) := by
  rw [mul_rpow (by norm_num) (by positivity), ← rpow_natCast π 2, ← rpow_mul pi_pos.le]
  norm_num

/-- `κ₈ = (12288/175) ζ(3) (15 π²) ^ (4/5) / (2 ^ (43/5) 7 ^ (23/5))`. -/
theorem kappa8_closed : kappa8
    = 12288 / 175 * zetaR 3 * ((15 * π ^ 2) ^ (4 / 5 : ℝ) / (2 ^ (43 / 5 : ℝ) * 7 ^ (23 / 5 : ℝ))) := by
  have h2 : (2 : ℝ) ^ (4 * (23 / 5) : ℝ) * 2 ^ (43 / 5 : ℝ) = 134217728 := by
    rw [← rpow_add (by norm_num), show (4 * (23 / 5) + 43 / 5 : ℝ) = ((27 : ℕ) : ℝ) by norm_num,
      rpow_natCast]; norm_num
  have h15 : √(15 : ℝ) * 15 ^ (23 / 5 / 2 : ℝ) = 225 * 15 ^ (4 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← rpow_add (by norm_num),
      show (1 / 2 + 23 / 5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 4 / 5 by norm_num, rpow_add (by norm_num),
      rpow_natCast]; norm_num
  have hpi : π ^ (7 * (23 / 5) / 2 : ℝ) = π ^ (29 / 2 : ℝ) * π ^ (2 * (4 / 5) : ℝ) := by
    rw [← rpow_add pi_pos]; norm_num
  rw [kappa8, W_rpow, mul_sq_rpow, hpi]
  have p2 : 0 < (2 : ℝ) ^ (43 / 5 : ℝ) := by positivity
  have p7 : 0 < (7 : ℝ) ^ (23 / 5 : ℝ) := by positivity
  have pp : 0 < π ^ (29 / 2 : ℝ) := by positivity
  generalize (2 : ℝ) ^ (43 / 5 : ℝ) = b at *
  generalize (2 : ℝ) ^ (4 * (23 / 5) : ℝ) = b' at *
  generalize (15 : ℝ) ^ (23 / 5 / 2 : ℝ) = c at *
  generalize (15 : ℝ) ^ (4 / 5 : ℝ) = c' at *
  generalize (7 : ℝ) ^ (23 / 5 : ℝ) = d at *
  generalize π ^ (29 / 2 : ℝ) = e at *
  generalize π ^ (2 * (4 / 5) : ℝ) = e' at *
  have h : √15 * c * b' * b = 225 * 134217728 * c' := by
    linear_combination (b' * b) * h15 + (225 * c') * h2
  field_simp
  linear_combination (18 * 175 * zetaR 3 * e') * h

/-- `κ₁₂ = (8/25) ζ(5) 2 ^ (1/5) (15 π²) ^ (2/5) / 7 ^ (34/5)`. -/
theorem kappa12_closed : kappa12
    = 8 / 25 * zetaR 5 * (2 ^ (1 / 5 : ℝ) * (15 * π ^ 2) ^ (2 / 5 : ℝ) / 7 ^ (34 / 5 : ℝ)) := by
  have h2 : (2 : ℝ) ^ (4 * (29 / 5) : ℝ) = 8388608 * 2 ^ (1 / 5 : ℝ) := by
    rw [show (4 * (29 / 5) : ℝ) = ((23 : ℕ) : ℝ) + 1 / 5 by norm_num, rpow_add (by norm_num),
      rpow_natCast]; norm_num
  have h15 : √(15 : ℝ) * 15 ^ (29 / 5 / 2 : ℝ) = 3375 * 15 ^ (2 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← rpow_add (by norm_num),
      show (1 / 2 + 29 / 5 / 2 : ℝ) = ((3 : ℕ) : ℝ) + 2 / 5 by norm_num, rpow_add (by norm_num),
      rpow_natCast]; norm_num
  have hpi : π ^ (7 * (29 / 5) / 2 : ℝ) = π ^ (39 / 2 : ℝ) * π ^ (2 * (2 / 5) : ℝ) := by
    rw [← rpow_add pi_pos]; norm_num
  have h7 : (7 : ℝ) ^ (34 / 5 : ℝ) = 7 * 7 ^ (29 / 5 : ℝ) := by
    rw [show (34 / 5 : ℝ) = 1 + 29 / 5 by norm_num, rpow_add (by norm_num), rpow_one]
  rw [kappa12, W_rpow, mul_sq_rpow, hpi, h2, h7]
  have p7 : 0 < (7 : ℝ) ^ (29 / 5 : ℝ) := by positivity
  have pp : 0 < π ^ (39 / 2 : ℝ) := by positivity
  generalize (2 : ℝ) ^ (1 / 5 : ℝ) = b at *
  generalize (15 : ℝ) ^ (29 / 5 / 2 : ℝ) = c at *
  generalize (15 : ℝ) ^ (2 / 5 : ℝ) = c' at *
  generalize (7 : ℝ) ^ (29 / 5 : ℝ) = d at *
  generalize π ^ (39 / 2 : ℝ) = e at *
  generalize π ^ (2 * (2 / 5) : ℝ) = e' at *
  field_simp
  linear_combination (35232153600 * zetaR 5 * b * e') * h15

/-- `κ₈ I₈ = -(18/5) 1728701 (15 π²) ^ (4/5) ζ(3) / (11 2 ^ (43/5) 7 ^ (23/5))` for
`I₈ = -1633622445 / (512 * 396)`. -/
theorem kappa8_I8 : kappa8 * I8val = -(18 / 5) * 1728701 * (15 * π ^ 2) ^ (4 / 5 : ℝ) * zetaR 3
    / (11 * 2 ^ (43 / 5 : ℝ) * 7 ^ (23 / 5 : ℝ)) := by
  rw [kappa8_closed, I8val]
  have p2 : 0 < (2 : ℝ) ^ (43 / 5 : ℝ) := by positivity
  have p7 : 0 < (7 : ℝ) ^ (23 / 5 : ℝ) := by positivity
  field_simp
  ring

/-! ### Enclosures -/

theorem rpow_pow_five {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (x ^ ((n : ℝ) / 5)) ^ 5 = x ^ n := by
  rw [← rpow_natCast, ← rpow_mul hx, ← rpow_natCast]; norm_num

theorem root8_bounds :
    1.81971701e-5 < (15 * π ^ 2) ^ (4 / 5 : ℝ) / (2 ^ (43 / 5 : ℝ) * 7 ^ (23 / 5 : ℝ)) ∧
      (15 * π ^ 2) ^ (4 / 5 : ℝ) / (2 ^ (43 / 5 : ℝ) * 7 ^ (23 / 5 : ℝ)) < 1.81971702e-5 := by
  have h1 : ((15 * π ^ 2) ^ (4 / 5 : ℝ)) ^ 5 = (15 * π ^ 2) ^ 4 := by
    simpa using rpow_pow_five (x := 15 * π ^ 2) (by positivity) 4
  have h2 : ((2 : ℝ) ^ (43 / 5 : ℝ)) ^ 5 = 2 ^ 43 := by
    simpa using rpow_pow_five (x := 2) (by norm_num) 43
  have h3 : ((7 : ℝ) ^ (23 / 5 : ℝ)) ^ 5 = 7 ^ 23 := by
    simpa using rpow_pow_five (x := 7) (by norm_num) 23
  have h : ((15 * π ^ 2) ^ (4 / 5 : ℝ) / (2 ^ (43 / 5 : ℝ) * 7 ^ (23 / 5 : ℝ))) ^ 5
      = (15 * π ^ 2) ^ 4 / (2 ^ 43 * 7 ^ 23) := by
    rw [div_pow, mul_pow, h1, h2, h3]
  have lo := pi_gt_d20
  have hi := pi_lt_d20
  constructor
  · refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
    rw [h]
    calc (1.81971701e-5 : ℝ) ^ 5
        < (15 * 3.14159265358979323846 ^ 2) ^ 4 / (2 ^ 43 * 7 ^ 23) := by norm_num
      _ < (15 * π ^ 2) ^ 4 / (2 ^ 43 * 7 ^ 23) := by gcongr
  · refine lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_
    rw [h]
    calc (15 * π ^ 2) ^ 4 / (2 ^ 43 * 7 ^ 23)
        < (15 * 3.14159265358979323847 ^ 2) ^ 4 / (2 ^ 43 * 7 ^ 23) := by gcongr
      _ < (1.81971702e-5 : ℝ) ^ 5 := by norm_num

theorem root12_bounds :
    1.519482591e-5 < 2 ^ (1 / 5 : ℝ) * (15 * π ^ 2) ^ (2 / 5 : ℝ) / 7 ^ (34 / 5 : ℝ) ∧
      2 ^ (1 / 5 : ℝ) * (15 * π ^ 2) ^ (2 / 5 : ℝ) / 7 ^ (34 / 5 : ℝ) < 1.519482592e-5 := by
  have h1 : ((15 * π ^ 2) ^ (2 / 5 : ℝ)) ^ 5 = (15 * π ^ 2) ^ 2 := by
    simpa using rpow_pow_five (x := 15 * π ^ 2) (by positivity) 2
  have h2 : ((2 : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = 2 := by
    simpa using rpow_pow_five (x := 2) (by norm_num) 1
  have h3 : ((7 : ℝ) ^ (34 / 5 : ℝ)) ^ 5 = 7 ^ 34 := by
    simpa using rpow_pow_five (x := 7) (by norm_num) 34
  have h : (2 ^ (1 / 5 : ℝ) * (15 * π ^ 2) ^ (2 / 5 : ℝ) / 7 ^ (34 / 5 : ℝ)) ^ 5
      = 2 * (15 * π ^ 2) ^ 2 / 7 ^ 34 := by
    rw [div_pow, mul_pow, h1, h2, h3]
  have lo := pi_gt_d20
  have hi := pi_lt_d20
  constructor
  · refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
    rw [h]
    calc (1.519482591e-5 : ℝ) ^ 5 < 2 * (15 * 3.14159265358979323846 ^ 2) ^ 2 / 7 ^ 34 := by
          norm_num
      _ < 2 * (15 * π ^ 2) ^ 2 / 7 ^ 34 := by gcongr
  · refine lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_
    rw [h]
    calc 2 * (15 * π ^ 2) ^ 2 / 7 ^ 34 < 2 * (15 * 3.14159265358979323847 ^ 2) ^ 2 / 7 ^ 34 := by
          gcongr
      _ < (1.519482592e-5 : ℝ) ^ 5 := by norm_num

/-- `0.001535932 < κ₈ < 0.001535933`. -/
theorem kappa8_bounds : 0.001535932 < kappa8 ∧ kappa8 < 0.001535933 := by
  obtain ⟨z1, z2⟩ := zetaR_three_bounds
  obtain ⟨r1, r2⟩ := root8_bounds
  rw [kappa8_closed]
  generalize (15 * π ^ 2) ^ (4 / 5 : ℝ) / (2 ^ (43 / 5 : ℝ) * 7 ^ (23 / 5 : ℝ)) = a at *
  have lo : 1.20205688 * 1.81971701e-5 < zetaR 3 * a :=
    mul_lt_mul'' z1 r1 (by norm_num) (by norm_num)
  have hi : zetaR 3 * a < 1.20205705 * 1.81971702e-5 :=
    mul_lt_mul'' z2 r2 (by linarith) (by linarith)
  norm_num at lo hi ⊢
  constructor <;> linarith

/-- `5.0418997 * 10⁻⁶ < κ₁₂ < 5.0418998 * 10⁻⁶`. -/
theorem kappa12_bounds : 5.0418997e-6 < kappa12 ∧ kappa12 < 5.0418998e-6 := by
  obtain ⟨z1, z2⟩ := zetaR_five_bounds
  obtain ⟨r1, r2⟩ := root12_bounds
  rw [kappa12_closed]
  generalize 2 ^ (1 / 5 : ℝ) * (15 * π ^ 2) ^ (2 / 5 : ℝ) / 7 ^ (34 / 5 : ℝ) = a at *
  have lo : 1.036927755 * 1.519482591e-5 < zetaR 5 * a :=
    mul_lt_mul'' z1 r1 (by norm_num) (by norm_num)
  have hi : zetaR 5 * a < 1.0369277555 * 1.519482592e-5 :=
    mul_lt_mul'' z2 r2 (by linarith) (by linarith)
  norm_num at lo hi ⊢
  constructor <;> linarith

/-- `-12.37539 < κ₈ I₈ < -12.37537` for `I₈ = -1633622445 / (512 * 396)`. -/
theorem kappa8_I8_bounds : -12.37539 < kappa8 * I8val ∧ kappa8 * I8val < -12.37537 := by
  obtain ⟨h1, h2⟩ := kappa8_bounds
  rw [I8val]
  norm_num at h1 h2 ⊢
  constructor <;> linarith

/-- For `|I₁₂ - 2722172| ≤ 40` the product `κ₁₂ I₁₂` is within `0.00025` of `13.7249`. -/
theorem kappa12_I12 {I12 : ℝ} (h : |I12 - 2722172| ≤ 40) : |kappa12 * I12 - 13.7249| ≤ 0.00025 := by
  obtain ⟨h1, h2⟩ := kappa12_bounds
  obtain ⟨h3, h4⟩ := abs_le.1 h
  have lo : 5.0418997e-6 * 2722132 ≤ kappa12 * I12 :=
    mul_le_mul h1.le (by linarith) (by norm_num) (by linarith)
  have hi : kappa12 * I12 ≤ 5.0418998e-6 * 2722212 :=
    mul_le_mul h2.le (by linarith) (by linarith) (by norm_num)
  rw [abs_le]
  norm_num at lo hi ⊢
  constructor <;> linarith

end D0Hole
