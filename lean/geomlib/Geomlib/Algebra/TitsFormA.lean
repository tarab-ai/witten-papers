/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Tits form of the Dynkin diagram `A_∞`

For a function `a : ℤ → ℤ` with finite support let `q a = ∑ i, a i ^ 2 - ∑ i, a i * a (i + 1)`.
This is the Tits form of the linear quiver, and half of the form of the Cartan matrix of type `A`.
It is positive definite, and its vectors of value one with entries `≥ 0` are the indicator functions
of the intervals, the positive roots.

## Main definitions

* `titsFormA a`: the form.

## Main results

* `two_mul_titsFormA`: `2 * q a` is the sum of the squares of the differences `a i - a (i + 1)`.
* `titsFormA_pos`: `1 ≤ q a` for `a ≠ 0`.
* `titsFormA_eq_one_iff`: for `a ≥ 0`, `q a = 1` if and only if `a` is the indicator function of
  an interval `{p, …, q}`.
-/

open Finset

/-- The Tits form `∑ i, a i ^ 2 - ∑ i, a i * a (i + 1)` of the Dynkin diagram `A_∞`. -/
def titsFormA (a : ℤ →₀ ℤ) : ℤ :=
  a.sum (fun _ x => x ^ 2) - a.sum fun i x => x * a (i + 1)

@[simp] theorem titsFormA_zero : titsFormA 0 = 0 := by simp [titsFormA]

/-- The form as a sum over any finite set that contains the support. -/
theorem titsFormA_eq_sum {a : ℤ →₀ ℤ} {s : Finset ℤ} (hs : a.support ⊆ s) :
    titsFormA a = ∑ i ∈ s, a i ^ 2 - ∑ i ∈ s, a i * a (i + 1) := by
  rw [titsFormA, Finsupp.sum_of_support_subset _ hs _ (by simp),
    Finsupp.sum_of_support_subset _ hs _ (by simp)]

/-- `2 q(a) = ∑ i, (a i - a (i + 1)) ^ 2`, the sum over a set that contains all `i` for which
`a i ≠ 0` or `a (i + 1) ≠ 0`. -/
theorem two_mul_titsFormA {a : ℤ →₀ ℤ} {s : Finset ℤ} (hs : a.support ⊆ s)
    (hs' : ∀ i, a (i + 1) ≠ 0 → i ∈ s) :
    2 * titsFormA a = ∑ i ∈ s, (a i - a (i + 1)) ^ 2 := by
  have h : ∑ i ∈ s, a (i + 1) ^ 2 = ∑ i ∈ s, a i ^ 2 := by
    trans a.sum fun _ x => x ^ 2
    · change ∑ i ∈ s, a (addRightEmbedding (1 : ℤ) i) ^ 2 = _
      rw [← sum_map s (addRightEmbedding (1 : ℤ)) fun i => a i ^ 2]
      refine (Finsupp.sum_of_support_subset a (fun i hi => ?_) (fun _ x => x ^ 2) (by simp)).symm
      refine mem_map.2 ⟨i - 1, hs' _ ?_, by simp⟩
      simpa using hi
    · exact Finsupp.sum_of_support_subset _ hs _ (by simp)
  have h2 : ∑ i ∈ s, (a i - a (i + 1)) ^ 2 =
      ∑ i ∈ s, a i ^ 2 + ∑ i ∈ s, a (i + 1) ^ 2 - 2 * ∑ i ∈ s, a i * a (i + 1) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [titsFormA_eq_sum hs, h2, h]; ring

/-- A nonzero function has a first and a last point of its support. -/
private theorem exists_ends {a : ℤ →₀ ℤ} (h : a ≠ 0) :
    ∃ p q, p ≤ q ∧ a p ≠ 0 ∧ a q ≠ 0 ∧ ∀ i, a i ≠ 0 → p ≤ i ∧ i ≤ q := by
  have hn : a.support.Nonempty := Finsupp.support_nonempty_iff.2 h
  refine ⟨a.support.min' hn, a.support.max' hn, min'_le_max' _ hn,
    Finsupp.mem_support_iff.1 (min'_mem _ hn), Finsupp.mem_support_iff.1 (max'_mem _ hn),
    fun i hi => ⟨min'_le _ _ (Finsupp.mem_support_iff.2 hi),
      le_max' _ _ (Finsupp.mem_support_iff.2 hi)⟩⟩

/-- The two ends of the support alone contribute `a p ^ 2 + a q ^ 2` to `2 q(a)`. -/
private theorem two_mul_eq {a : ℤ →₀ ℤ} {p q : ℤ} (hpq : p ≤ q)
    (hi : ∀ i, a i ≠ 0 → p ≤ i ∧ i ≤ q) :
    2 * titsFormA a = a p ^ 2 + a q ^ 2 + ∑ i ∈ Ico p q, (a i - a (i + 1)) ^ 2 := by
  have h0 : a (p - 1) = 0 := by by_contra h; exact absurd (hi _ h).1 (by omega)
  have h1 : a (q + 1) = 0 := by by_contra h; exact absurd (hi _ h).2 (by omega)
  rw [two_mul_titsFormA (s := insert (p - 1) (insert q (Ico p q))), sum_insert, sum_insert]
  · simp [h0, h1]; ring
  · simp
  · simp only [mem_insert, mem_Ico]; omega
  · intro i h
    have := hi i (Finsupp.mem_support_iff.1 h)
    simp only [mem_insert, mem_Ico]; omega
  · intro i h
    have := hi _ h
    simp only [mem_insert, mem_Ico]; omega

/-- The form is positive definite. -/
theorem titsFormA_pos {a : ℤ →₀ ℤ} (h : a ≠ 0) : 1 ≤ titsFormA a := by
  obtain ⟨p, q, hpq, hp, hq, hi⟩ := exists_ends h
  have := two_mul_eq hpq hi
  have h1 : 0 < a p ^ 2 := by positivity
  have h2 : 0 < a q ^ 2 := by positivity
  have h3 : 0 ≤ ∑ i ∈ Ico p q, (a i - a (i + 1)) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  linarith

theorem titsFormA_nonneg (a : ℤ →₀ ℤ) : 0 ≤ titsFormA a := by
  by_cases h : a = 0
  · simp [h]
  · exact zero_le_one.trans (titsFormA_pos h)

theorem titsFormA_eq_zero_iff {a : ℤ →₀ ℤ} : titsFormA a = 0 ↔ a = 0 :=
  ⟨fun h => by by_contra h0; have := titsFormA_pos h0; omega, fun h => by simp [h]⟩

/-- The vectors `a ≥ 0` with `q(a) = 1` are the indicator functions of the intervals. -/
theorem titsFormA_eq_one_iff {a : ℤ →₀ ℤ} (h0 : ∀ i, 0 ≤ a i) :
    titsFormA a = 1 ↔ ∃ p q, p ≤ q ∧ ∀ i, a i = if p ≤ i ∧ i ≤ q then 1 else 0 := by
  constructor
  · intro h1
    have ha : a ≠ 0 := by rintro rfl; simp at h1
    obtain ⟨p, q, hpq, hp, hq, hi⟩ := exists_ends ha
    have h := two_mul_eq hpq hi
    have hp1 : 1 ≤ a p := by have := h0 p; omega
    have hq1 : 1 ≤ a q := by have := h0 q; omega
    have h3 : 0 ≤ ∑ i ∈ Ico p q, (a i - a (i + 1)) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have hp2 : a p = 1 := by nlinarith
    have h4 : ∑ i ∈ Ico p q, (a i - a (i + 1)) ^ 2 = 0 := by nlinarith
    have h5 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h4
    have h6 : ∀ n : ℕ, p + n ≤ q → a (p + n) = 1 := by
      intro n
      induction n with
      | zero => intro _; simpa using hp2
      | succ n ih =>
        intro hn
        push_cast at hn ⊢
        have := pow_eq_zero_iff (two_ne_zero) |>.1 (h5 (p + n) (mem_Ico.2 ⟨by omega, by omega⟩))
        have h7 := ih (by omega)
        rw [← add_assoc]
        omega
    refine ⟨p, q, hpq, fun i => ?_⟩
    split_ifs with hc
    · have := h6 (i - p).toNat (by omega)
      rwa [show p + ((i - p).toNat : ℤ) = i by omega] at this
    · by_contra h; exact hc (hi i h)
  · rintro ⟨p, q, hpq, h⟩
    have h2 := two_mul_eq (a := a) hpq fun i hi => by
      by_contra hc; exact hi (by rw [h, ite_eq_right hc])
    have h3 : ∑ i ∈ Ico p q, (a i - a (i + 1)) ^ 2 = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [mem_Ico] at hi
      rw [h, h, ite_eq_left ⟨hi.1, by omega⟩, ite_eq_left ⟨by omega, by omega⟩]; norm_num
    rw [h3, h, h, ite_eq_left ⟨le_rfl, hpq⟩, ite_eq_left ⟨hpq, le_rfl⟩] at h2
    omega

/-- Two separate points: the value is two, and the vector is not an interval. -/
example : titsFormA (Finsupp.single 0 1 + Finsupp.single 5 1) = 2 := by
  rw [titsFormA_eq_sum (s := {0, 5})]
  · simp [Finsupp.single_apply]
  · refine Finsupp.support_add.trans ?_
    simp only [insert_eq]
    exact union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset
