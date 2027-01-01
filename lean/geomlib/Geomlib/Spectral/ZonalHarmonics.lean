/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Zonal harmonics

The zonal harmonic of degree `k` on the sphere of dimension `n ≥ 2` is, as a function of the inner
product `t` of two points, the Gegenbauer polynomial `C_k^{(n-1)/2} (t)`.

## Main definitions

* `zonal n k t`: the Gegenbauer polynomial `C_k^{(n-1)/2} (t)`, by its recursion in `k`.

## Main statements

* `zonal_three`: for `n = 3` it is the Chebyshev polynomial `U_k`;
  `zonal_three_cos_mul_sin`: `U_k (cos θ) sin θ = sin ((k + 1) θ)`.
* `zonal_neg`: `zonal n k (-t) = (-1) ^ k zonal n k t`.
-/

/-- The zonal harmonic of degree `k` on the sphere of dimension `n ≥ 2`, as a function of the inner
product: the Gegenbauer polynomial `C_k^{(n-1)/2}`, by its recursion. -/
noncomputable def zonal (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => (n - 1) * t
  | k + 2, t => ((2 * k + n + 1) * t * zonal n (k + 1) t - (k + n - 1) * zonal n k t) / (k + 2)

variable (n k : ℕ) (t : ℝ)

@[simp]
theorem zonal_zero : zonal n 0 t = 1 := by rw [zonal]

@[simp]
theorem zonal_one : zonal n 1 t = (n - 1) * t := by rw [zonal]

theorem zonal_add_two : zonal n (k + 2) t =
    ((2 * k + n + 1) * t * zonal n (k + 1) t - (k + n - 1) * zonal n k t) / (k + 2) := by
  rw [zonal]

/-- Zonal harmonics of even degree are even functions, and those of odd degree odd functions. -/
theorem zonal_neg : zonal n k (-t) = (-1) ^ k * zonal n k t := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k h1 h2 =>
    rw [zonal_add_two, zonal_add_two, h1, h2]
    ring

/-- The recursion of the zonal harmonics on the sphere of dimension `3`. -/
theorem zonal_three_add_two : zonal 3 (k + 2) t = 2 * t * zonal 3 (k + 1) t - zonal 3 k t := by
  have h : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [zonal_add_two, div_eq_iff h]
  push_cast
  ring

/-- On the sphere of dimension `3` the zonal harmonics are the Chebyshev polynomials of the second
kind. -/
theorem zonal_three : zonal 3 k t = (Polynomial.Chebyshev.U ℝ k).eval t := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp
    norm_num
  | more k h1 h2 =>
    rw [zonal_three_add_two, h1, h2]
    push_cast
    rw [Polynomial.Chebyshev.U_add_two]
    simp

/-- `U_k (cos θ) sin θ = sin ((k + 1) θ)`. -/
theorem zonal_three_cos_mul_sin (θ : ℝ) :
    zonal 3 k (Real.cos θ) * Real.sin θ = Real.sin ((k + 1) * θ) := by
  rw [zonal_three]
  simp

/-- Example: `U_k (1) = k + 1`. -/
example : zonal 3 k 1 = k + 1 := by simp [zonal_three]
