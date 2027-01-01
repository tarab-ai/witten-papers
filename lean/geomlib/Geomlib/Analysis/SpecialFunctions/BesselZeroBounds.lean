/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SpecialFunctions.RadialBessel

/-!
# Lower bounds for the first zero of a Bessel function

`F_n = radialBessel n` falls as long as `F_{n+2}` is positive, and `F_n(r) > 0` for `r² ≤ n`. So a
number `a` is smaller than the first zero of `J_{n/2}`, if the finitely many numbers `F_{n+2}(a)`,
`F_{n+4}(a)`, … up to the index `a²` are positive. These are computed with rational numbers.

## Main statements

* `radialBessel_pos_of_sq_le`: `F_n(r) > 0` for `r² ≤ n`.
* `lt_besselZero_of_forall_pos`: the criterion.
* `besselZero_eight_mem_Ioo`: the first zero `7.58834…` of `J₄`.
* `besselZero_three_mem_Ioo`: the first zero `4.49340…` of `J_{3/2}`.
-/

open Set Finset

noncomputable section

namespace MetricMeasure

/-- `F_n(r) > 0` for `r² ≤ n`. -/
theorem radialBessel_pos_of_sq_le {n : ℕ} (hn : 0 < n) {r : ℝ} (h : r ^ 2 ≤ n) :
    0 < radialBessel n r := by
  have hc : (0 : ℝ) < n / 2 := by positivity
  set c : ℝ := n / 2 with hcdef
  set x := r ^ 2 with hx
  have hx0 : 0 ≤ x := sq_nonneg r
  have hxc : x ≤ 2 * c := by rw [hcdef]; linarith
  have h1 := abs_hyp_sub_sum_le hc (u := x) (N := 2) (by
    rw [abs_of_nonneg hx0]
    push_cast
    nlinarith)
  rw [radialBessel_eq_hyp hn]
  have h2 := (abs_le.1 h1).1
  rw [abs_of_nonneg hx0] at h2
  norm_num [Finset.sum_range_succ, ascPochhammer_succ_eval] at h2
  have h3 : x / 4 / c ≤ 1 / 2 := by
    rw [div_le_iff₀ hc]
    linarith
  have h4 : 2 * ((x / 4) ^ 2 / (2 * (c * (c + 1)))) ≤ 1 / 4 := by
    have h5 : (x / 4) ^ 2 ≤ (c / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h6 : -x / 4 / c = -(x / 4 / c) := by ring
  rw [h6] at h2
  linarith

/-- `F_n` falls as long as `F_{n+2}` is positive; so it is positive up to a point `a` with
`F_n(a) > 0`. -/
theorem radialBessel_pos_of_add_two {n : ℕ} (hn : 0 < n) {a : ℝ}
    (h : ∀ r ∈ Ioc 0 a, 0 < radialBessel (n + 2) r) (ha : 0 < radialBessel n a) :
    ∀ r ∈ Ioc 0 a, 0 < radialBessel n r := by
  intro r hr
  have h1 : AntitoneOn (radialBessel n) (Icc 0 a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 a)
      (contDiff_radialBessel n).continuous.continuousOn
      ((contDiff_radialBessel n).differentiable (by simp)).differentiableOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [deriv_radialBessel_eq hn, neg_mul, neg_nonpos]
    have := h x ⟨hx.1, hx.2.le⟩
    have := hx.1
    positivity
  exact ha.trans_le (h1 ⟨hr.1.le, hr.2⟩ ⟨hr.1.le.trans hr.2, le_rfl⟩ hr.2)

/-- **A lower bound for the first zero of `J_{n/2}`**: `a < j`, if `F_{n+2}(a)`, `F_{n+4}(a)`, … are
positive up to the index `a²`. -/
theorem lt_besselZero_of_forall_pos {n : ℕ} (hn : 0 < n) {a : ℝ} (m : ℕ)
    (hm : a ^ 2 ≤ n + 2 + 2 * m) (h : ∀ k < m, 0 < radialBessel (n + 2 + 2 * k) a) :
    a < besselZero n := by
  have h1 : ∀ j ≤ m, ∀ r ∈ Ioc 0 a, 0 < radialBessel (n + 2 + 2 * (m - j)) r := by
    intro j
    induction j with
    | zero =>
      intro _ r hr
      refine radialBessel_pos_of_sq_le (by lia) ?_
      push_cast
      exact (pow_le_pow_left₀ hr.1.le hr.2 2).trans hm
    | succ j ih =>
      intro hj
      have h2 : n + 2 + 2 * (m - j) = n + 2 + 2 * (m - (j + 1)) + 2 := by lia
      have h3 := ih (by lia)
      rw [h2] at h3
      exact radialBessel_pos_of_add_two (by lia) h3 (h _ (by lia))
  have h2 := h1 m le_rfl
  simp only [Nat.sub_self, mul_zero, add_zero] at h2
  by_contra! h3
  exact (h2 _ ⟨besselZero_pos hn, h3⟩).ne' (radialBessel_add_two_besselZero hn)

/-- For `c ≥ 5` and `0 ≤ u ≤ 60` the scheme of Horner with `30` steps has an error of at most
`10⁻²⁰`. (`abs_hyp_sub_horner_le` is the case `c ≥ 1/2`, `|u| ≤ 50`.) -/
theorem abs_hyp_sub_horner_le_of_five_le {c u : ℚ} (hc : 5 ≤ c) (hu0 : 0 ≤ u) (hu : u ≤ 60) :
    |hyp c u - horner c u 30 0| ≤ 1 / 10 ^ 20 := by
  have hc' : (5 : ℝ) ≤ c := by exact_mod_cast hc
  have hu0' : (0 : ℝ) ≤ u := by exact_mod_cast hu0
  have hu' : (u : ℝ) ≤ 60 := by exact_mod_cast hu
  have hc0 : (0 : ℝ) < c := by linarith
  rw [horner_eq_sum (by linarith)]
  refine (abs_hyp_sub_sum_le (N := 31) hc0 ?_).trans ?_
  · rw [abs_of_nonneg hu0']
    push_cast
    nlinarith
  have h1 : ∀ k : ℕ, (ascPochhammer ℝ k).eval (5 : ℝ) ≤ (ascPochhammer ℝ k).eval (c : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      have := ascPochhammer_pos k (5 : ℝ) (by norm_num)
      have := this.le.trans ih
      gcongr
  have h2 : (0 : ℝ) < (ascPochhammer ℝ 31).eval (5 : ℝ) := ascPochhammer_pos _ _ (by norm_num)
  rw [abs_of_nonneg hu0']
  calc 2 * (((u : ℝ) / 4) ^ 31 / (Nat.factorial 31 * (ascPochhammer ℝ 31).eval (c : ℝ)))
      ≤ 2 * ((60 / 4) ^ 31 / (Nat.factorial 31 * (ascPochhammer ℝ 31).eval (5 : ℝ))) := by
        gcongr
        exact h1 31
    _ ≤ 1 / 10 ^ 20 := by
        norm_num [ascPochhammer_succ_eval, Nat.factorial]

/-- **The first zero `7.58834…` of `J₄`.** -/
theorem besselZero_eight_mem_Ioo : besselZero 8 ∈ Ioo (7.5883 : ℝ) 7.58835 := by
  have h0 (k : ℕ) (a : ℚ) (ha0 : 0 ≤ a) (ha : a ^ 2 ≤ 60) :
      |radialBessel (8 + 2 + 2 * k) a - horner (5 + k) (a ^ 2) 30 0| ≤ 1 / 10 ^ 20 := by
    have h1 := abs_hyp_sub_horner_le_of_five_le (c := 5 + k) (u := a ^ 2) (by simp)
      (sq_nonneg a) ha
    have h2 : (((8 + 2 + 2 * k : ℕ) : ℝ) / 2) = ((5 + k : ℚ) : ℝ) := by
      push_cast
      ring
    rw [radialBessel_eq_hyp (by lia), h2]
    exact_mod_cast h1
  refine ⟨lt_besselZero_of_forall_pos (by norm_num) 24 (by norm_num) fun k hk => ?_, ?_⟩
  · have h1 : ∀ k < 24, 1 / 10 ^ 20 < horner (5 + (k : ℕ)) (7.5883 ^ 2) 30 0 := by decide +kernel
    have h2 : ((1 / 10 ^ 20 : ℚ) : ℝ) < horner (5 + (k : ℕ)) (7.5883 ^ 2) 30 0 := by
      exact_mod_cast h1 k hk
    have h3 := (abs_le.1 (h0 k 7.5883 (by norm_num) (by norm_num))).1
    push_cast at h2 h3 ⊢
    norm_num at h2 h3 ⊢
    linarith
  · have h1 : horner 5 (7.58835 ^ 2) 30 0 < -(1 / 10 ^ 20) := by decide +kernel
    have h2 : (horner 5 (7.58835 ^ 2) 30 0 : ℝ) < ((-(1 / 10 ^ 20) : ℚ) : ℝ) := by exact_mod_cast h1
    have h3 := (abs_le.1 (h0 0 7.58835 (by norm_num) (by norm_num))).2
    refine (besselZero_mem_Ioo (a := 0) (by norm_num) (by simp) (by norm_num) ?_).2
    push_cast at h2 h3 ⊢
    norm_num at h2 h3 ⊢
    linarith

/-- **The first zero `4.49340…` of `J_{3/2}`.** -/
theorem besselZero_three_mem_Ioo : besselZero 3 ∈ Ioo (4.4934 : ℝ) 4.49341 := by
  have h0 (k : ℕ) (a : ℚ) (ha : |a ^ 2| ≤ 50) :
      |radialBessel (3 + 2 + 2 * k) a - horner (5 / 2 + k) (a ^ 2) 30 0| ≤ 1 / 10 ^ 20 := by
    have h1 := abs_hyp_sub_horner_le (c := 5 / 2 + k) (u := a ^ 2)
      (by linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]) ha
    have h2 : (((3 + 2 + 2 * k : ℕ) : ℝ) / 2) = ((5 / 2 + k : ℚ) : ℝ) := by
      push_cast
      ring
    rw [radialBessel_eq_hyp (by lia), h2]
    exact_mod_cast h1
  refine ⟨lt_besselZero_of_forall_pos (by norm_num) 8 (by norm_num) fun k hk => ?_, ?_⟩
  · have h1 : ∀ k < 8, 1 / 10 ^ 20 < horner (5 / 2 + (k : ℕ)) (4.4934 ^ 2) 30 0 := by
      decide +kernel
    have h2 : ((1 / 10 ^ 20 : ℚ) : ℝ) < horner (5 / 2 + (k : ℕ)) (4.4934 ^ 2) 30 0 := by
      exact_mod_cast h1 k hk
    have h3 := (abs_le.1 (h0 k 4.4934 (by norm_num))).1
    push_cast at h2 h3 ⊢
    norm_num at h2 h3 ⊢
    linarith
  · have h1 : horner (5 / 2) (4.49341 ^ 2) 30 0 < -(1 / 10 ^ 20) := by decide +kernel
    have h2 : (horner (5 / 2) (4.49341 ^ 2) 30 0 : ℝ) < ((-(1 / 10 ^ 20) : ℚ) : ℝ) := by
      exact_mod_cast h1
    have h3 := (abs_le.1 (h0 0 4.49341 (by norm_num))).2
    refine (besselZero_mem_Ioo (a := 0) (by norm_num) (by simp) (by norm_num) ?_).2
    push_cast at h2 h3 ⊢
    norm_num at h2 h3 ⊢
    linarith

end MetricMeasure
