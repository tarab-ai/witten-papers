/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Okumura's inequality

For `N` real numbers with the sum `0` one has `∑ x³ ≤ (N - 2) / √(N (N - 1)) · (∑ x²)^{3/2}`. For
the eigenvalues of a symmetric matrix `A` of size `N` with trace `0` this is
`tr A³ ≤ (N - 2) / √(N (N - 1)) · |A|³`.
-/

open Finset Matrix

variable {ι : Type*} [Fintype ι]

/-- **Okumura's inequality** for numbers with the sum `0`. -/
theorem sum_pow_three_le_of_sum_eq_zero (hι : 1 < Fintype.card ι) {x : ι → ℝ}
    (h0 : ∑ i, x i = 0) : ∑ i, x i ^ 3 ≤
      (Fintype.card ι - 2) / √(Fintype.card ι * (Fintype.card ι - 1)) * √(∑ i, x i ^ 2) ^ 3 := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  rw [← hN]
  have hN1 : 1 < N := by
    rw [hN]
    exact_mod_cast hι
  set S := ∑ i, x i ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => sq_nonneg _
  have hP : 0 < N * (N - 1) := mul_pos (by linarith) (by linarith)
  have hP' : √(N * (N - 1)) ^ 2 = N * (N - 1) := Real.sq_sqrt hP.le
  have hr : 0 < √(N * (N - 1)) := Real.sqrt_pos.2 hP
  set b := √S / √(N * (N - 1)) with hb
  have hb0 : 0 ≤ b := by positivity
  have hb2 : N * (N - 1) * b ^ 2 = S := by
    rw [hb, div_pow, hP', Real.sq_sqrt hS0]
    field_simp
  -- every number is at most `(N - 1) b`
  have h1 : ∀ i, x i ≤ (N - 1) * b := by
    intro i
    classical
    have h2 : x i = -∑ j ∈ univ.erase i, x j := by
      rw [← add_sum_erase _ _ (mem_univ i)] at h0
      linarith
    have h3 : x i ^ 2 ≤ (N - 1) * ∑ j ∈ univ.erase i, x j ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := univ.erase i) (f := x)
      rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub hι.le, ← hN, Nat.cast_one] at this
      rwa [h2, neg_sq]
    have h4 : x i ^ 2 + ∑ j ∈ univ.erase i, x j ^ 2 = S :=
      add_sum_erase _ (fun j => x j ^ 2) (mem_univ i)
    have h5 : N * x i ^ 2 ≤ N * ((N - 1) * b) ^ 2 := by
      have h6 : N * ((N - 1) * b) ^ 2 = (N - 1) * S := by
        rw [← hb2]
        ring
      rw [h6, ← h4]
      linarith
    exact le_of_sq_le_sq (le_of_mul_le_mul_left h5 (by linarith))
      (mul_nonneg (by linarith) hb0)
  have h2 : ∀ i, x i ^ 3 ≤ ((N - 1) * b - 2 * b) * x i ^ 2 +
      (2 * ((N - 1) * b) * b - b ^ 2) * x i + (N - 1) * b * b ^ 2 := by
    intro i
    have := mul_nonneg (sub_nonneg.2 (h1 i)) (sq_nonneg (x i + b))
    nlinarith
  calc ∑ i, x i ^ 3 ≤ ∑ i, (((N - 1) * b - 2 * b) * x i ^ 2 +
        (2 * ((N - 1) * b) * b - b ^ 2) * x i + (N - 1) * b * b ^ 2) := sum_le_sum fun i _ => h2 i
    _ = ((N - 1) * b - 2 * b) * S + b * (N * (N - 1) * b ^ 2) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h0, sum_const, card_univ,
        nsmul_eq_mul, ← hN]
      ring
    _ = (N - 2) / √(N * (N - 1)) * √S ^ 3 := by
      have h3 : √S ^ 3 = S * √S := by rw [pow_succ, Real.sq_sqrt hS0]
      rw [hb2, h3, hb]
      ring

namespace Matrix

variable [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- `tr A^k` is the sum of the powers of the eigenvalues. -/
theorem IsHermitian.trace_pow_eq_sum_eigenvalues (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, hA.eigenvalues i ^ k := by
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  simp

/-- `tr A² = |A|²` for a symmetric matrix. -/
theorem IsSymm.trace_sq (hA : A.IsSymm) : (A ^ 2).trace = ∑ i, ∑ j, A i j ^ 2 := by
  rw [pow_two, trace]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  exact sum_congr rfl fun j _ => by rw [hA.apply, pow_two]

/-- **Okumura's inequality** for a symmetric matrix with trace `0`. -/
theorem IsSymm.trace_pow_three_le (hA : A.IsSymm) (h0 : A.trace = 0) (hι : 1 < Fintype.card ι) :
    (A ^ 3).trace ≤ (Fintype.card ι - 2) / √(Fintype.card ι * (Fintype.card ι - 1)) *
      √(∑ i, ∑ j, A i j ^ 2) ^ 3 := by
  have hA' : A.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have h1 := hA'.trace_pow_eq_sum_eigenvalues 1
  simp only [pow_one, h0] at h1
  rw [← hA.trace_sq, hA'.trace_pow_eq_sum_eigenvalues, hA'.trace_pow_eq_sum_eigenvalues]
  exact sum_pow_three_le_of_sum_eq_zero hι h1.symm

end Matrix
