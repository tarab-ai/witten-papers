/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Blichfeldt's argument

Finitely many vectors with mutual distances of at least `√2 b` satisfy `∑ (1 - |xᵢ|² / b²) ≤ 1`.
-/

open Finset
open scoped RealInnerProductSpace

/-- `∑ |x_i - x_j|² = 2 N ∑ |x_i|² - 2 |∑ x_i|²`. -/
theorem sum_sum_norm_sub_sq {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : Finset ι) (x : ι → V) : ∑ i ∈ s, ∑ j ∈ s, ‖x i - x j‖ ^ 2 =
      2 * #s * ∑ i ∈ s, ‖x i‖ ^ 2 - 2 * ‖∑ i ∈ s, x i‖ ^ 2 := by
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum]
  rw [← real_inner_self_eq_norm_sq (∑ i ∈ s, x i), sum_inner]
  simp_rw [inner_sum]
  ring

/-- **Blichfeldt's argument.** -/
theorem sum_one_sub_norm_sq_div_le_one {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : Finset ι) (x : ι → V) {b : ℝ} (hb : 0 < b)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * b ^ 2 ≤ ‖x i - x j‖ ^ 2) :
    ∑ i ∈ s, (1 - ‖x i‖ ^ 2 / b ^ 2) ≤ 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hN : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have key := sum_sum_norm_sub_sq s x
  have low : ∑ i ∈ s, ∑ j ∈ s, (if i = j then 0 else 2 * b ^ 2) ≤
      ∑ i ∈ s, ∑ j ∈ s, ‖x i - x j‖ ^ 2 := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    split_ifs with hij
    · positivity
    · exact h i hi j hj hij
  have cnt : ∑ i ∈ s, ∑ j ∈ s, (if i = j then (0 : ℝ) else 2 * b ^ 2) =
      #s * (#s - 1) * (2 * b ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (if i = j then (0 : ℝ) else 2 * b ^ 2) =
        (#s - 1) * (2 * b ^ 2) := by
      intro i hi
      have h2 : ∀ j, (if i = j then (0 : ℝ) else 2 * b ^ 2) =
          2 * b ^ 2 - if i = j then 2 * b ^ 2 else 0 := fun j => by split_ifs <;> simp
      simp only [h2, sum_sub_distrib, sum_const, sum_ite_eq, hi, ite_true, nsmul_eq_mul]
      ring
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
    ring
  have h2 : (#s - 1 : ℝ) * b ^ 2 ≤ ∑ i ∈ s, ‖x i‖ ^ 2 := by
    have := sq_nonneg ‖∑ i ∈ s, x i‖
    have h3 : (#s : ℝ) * ((#s - 1) * b ^ 2) ≤ #s * ∑ i ∈ s, ‖x i‖ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left h3 hN
  rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one, sub_le_iff_le_add,
    ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  exact h2

/-- Equality for two opposite vectors of norm `b / √2`, here for `b = 2` and `x = ± √2` in `ℝ`. -/
example : ∑ i : Bool, (1 - ‖(if i then √2 else -√2 : ℝ)‖ ^ 2 / 2 ^ 2) = 1 ∧
    ∀ i ∈ (univ : Finset Bool), ∀ j ∈ (univ : Finset Bool), i ≠ j → 2 * (2 : ℝ) ^ 2 ≤
      ‖(if i then √2 else -√2 : ℝ) - if j then √2 else -√2‖ ^ 2 := by
  have h := Real.sq_sqrt (zero_le_two (α := ℝ))
  constructor
  · simp [h]
    norm_num
  · intro i _ j _ hij
    rw [Real.norm_eq_abs, sq_abs]
    cases i <;> cases j <;> simp at hij ⊢ <;> nlinarith
