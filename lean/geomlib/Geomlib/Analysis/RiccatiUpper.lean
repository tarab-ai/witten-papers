/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.RiccatiLower
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# An upper bound for the solution of the equation of Riccati

Let `S` be a symmetric solution of `S' = -(2/t) S - S² - Q` on `(0, T)` with `S → 0` for `t → 0`,
and let `|Q| ≤ q`. If `c² r² + q < 3c`, then `|S(r)| ≤ c r`.

## Main statements

* `sum_sq_le_of_riccati`: this bound.
* `neg_integral_trace_le_of_riccati`: for `tr Q = 0` the integral of `-tr S` over `(0, r)` is at
  most `c² r⁴ / 20`.
-/

open MeasureTheory Set Filter Finset
open scoped Topology

variable {ι : Type*} [Fintype ι] {S Q : ℝ → Matrix ι ι ℝ} {T r : ℝ}

/-- The derivative of `|t² S|²` is at most `2t⁴ (|S|³ + q |S|)`. -/
private theorem exists_hasDerivAt_sum_sq (hsymm : ∀ t ∈ Ioo 0 T, (S t).IsSymm)
    (hS : ∀ t ∈ Ioo 0 T, ∀ i j,
      HasDerivAt (fun t => S t i j) (-(2 / t) * S t i j - (S t * S t) i j - Q t i j) t) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : ∀ t ∈ Ioo 0 T, ∑ i, ∑ j, Q t i j ^ 2 ≤ q ^ 2) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ F' : ℝ, HasDerivAt (fun t => t ^ 4 * ∑ i, ∑ j, S t i j ^ 2) F' t ∧
      F' ≤ 2 * t ^ 4 * (√(∑ i, ∑ j, S t i j ^ 2) *
        (√(∑ i, ∑ j, S t i j ^ 2) ^ 2 + q)) := by
  set N := √(∑ i, ∑ j, S t i j ^ 2) with hN
  have hsum0 : 0 ≤ ∑ i, ∑ j, S t i j ^ 2 := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have hN2 : N ^ 2 = ∑ i, ∑ j, S t i j ^ 2 := Real.sq_sqrt hsum0
  have h1 : HasDerivAt (fun t => ∑ i, ∑ j, S t i j ^ 2)
      (∑ i, ∑ j, 2 * S t i j * (-(2 / t) * S t i j - (S t * S t) i j - Q t i j)) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    simpa using (hS t ht i j).fun_pow 2
  refine ⟨_, (hasDerivAt_pow 4 t).fun_mul h1, ?_⟩
  have h2 : ∑ i, ∑ j, 2 * S t i j * (-(2 / t) * S t i j - (S t * S t) i j - Q t i j) =
      -(4 / t) * N ^ 2 - 2 * ∑ i, ∑ j, S t i j * (S t * S t) i j -
        2 * ∑ i, ∑ j, S t i j * Q t i j := by
    rw [hN2]
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h3 : -(N ^ 2 * N) ≤ ∑ i, ∑ j, S t i j * (S t * S t) i j := by
    rcases (show 0 ≤ N from Real.sqrt_nonneg _).eq_or_lt with h0 | h0
    · have h4 : ∀ i j, S t i j = 0 := fun i j => by
        have h5 : ∑ i, ∑ j, S t i j ^ 2 = 0 := by rw [← hN2, ← h0, zero_pow two_ne_zero]
        have h6 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _).1 h5 i
          (mem_univ i)
        exact pow_eq_zero_iff two_ne_zero |>.1
          ((sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h6 j (mem_univ j))
      rw [← h0]
      simp [h4]
    · have h4 := neg_sum_sq_le_sum_mul_mul_self (A := N⁻¹ • S t) (S := S t) (by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
        rw [← hN2, inv_pow, inv_mul_cancel₀ (pow_pos h0 2).ne']) (hsymm t ht)
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum] at h4
      rw [← hN2, inv_mul_eq_div, le_div_iff₀ h0] at h4
      linarith
  have h4 : -(N * q) ≤ ∑ i, ∑ j, S t i j * Q t i j := by
    refine (abs_le.1 (abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hq0))).1
    rw [mul_pow, hN2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hq t ht) hsum0)
    simp only [← sum_product']
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  rw [h2, ← hN2]
  have ht4 : (0 : ℝ) ≤ t ^ 4 := by positivity
  have h5 : ((4 : ℕ) : ℝ) * t ^ (4 - 1) * N ^ 2 + t ^ 4 * (-(4 / t) * N ^ 2 -
      2 * ∑ i, ∑ j, S t i j * (S t * S t) i j - 2 * ∑ i, ∑ j, S t i j * Q t i j) =
      2 * t ^ 4 * (-(∑ i, ∑ j, S t i j * (S t * S t) i j) - ∑ i, ∑ j, S t i j * Q t i j) := by
    have h6 := ht.1.ne'
    push_cast
    field_simp
    ring
  rw [h5]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **An upper bound for the solution of the equation of Riccati.** -/
theorem sum_sq_le_of_riccati (hsymm : ∀ t ∈ Ioo 0 T, (S t).IsSymm)
    (hS : ∀ t ∈ Ioo 0 T, ∀ i j,
      HasDerivAt (fun t => S t i j) (-(2 / t) * S t i j - (S t * S t) i j - Q t i j) t)
    (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) {q c : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ t ∈ Ioo 0 T, ∑ i, ∑ j, Q t i j ^ 2 ≤ q ^ 2) (hc : 0 < c) (hr : r ∈ Ioo 0 T)
    (hcr : (c * r) ^ 2 + q < 3 * c) : ∑ i, ∑ j, S r i j ^ 2 ≤ (c * r) ^ 2 := by
  -- it is enough to have the bound `c r + η` for all small `η`
  have key : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∑ i, ∑ j, S r i j ^ 2 ≤ (c * r + η) ^ 2 := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (c * r + η) ^ 2 + q < 3 * c := by
      have h2 : Tendsto (fun η : ℝ => (c * r + η) ^ 2 + q) (𝓝 0) (𝓝 ((c * r + 0) ^ 2 + q)) :=
        (by fun_prop : Continuous fun η : ℝ => (c * r + η) ^ 2 + q).tendsto 0
      rw [add_zero] at h2
      exact (h2.eventually (gt_mem_nhds hcr)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, self_mem_nhdsWithin] with η hη hη0
    have hη0 : 0 < η := hη0
    -- the starting point
    have h2 : Tendsto (fun t => ∑ i, ∑ j, S t i j ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h3 := tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => (h0 i j).pow 2
      simpa using h3
    obtain ⟨ε, hε1, hε2⟩ := ((h2.eventually (gt_mem_nhds (pow_pos hη0 2))).and
      (Ioo_mem_nhdsGT hr.1)).exists
    have hsub : ∀ t ∈ Icc ε r, t ∈ Ioo 0 T := fun t ht =>
      ⟨hε2.1.trans_le ht.1, ht.2.trans_lt hr.2⟩
    choose! F' hF hF' using fun t ht => exists_hasDerivAt_sum_sq hsymm hS hq0 hq (t := t) ht
    have hB : ∀ t : ℝ, HasDerivAt (fun t => (c * t ^ 3 + η * ε ^ 2) ^ 2)
        (2 * (c * t ^ 3 + η * ε ^ 2) * (3 * c * t ^ 2)) t := fun t => by
      refine ((((hasDerivAt_pow 3 t).const_mul c).add_const (η * ε ^ 2)).fun_pow 2).congr_deriv ?_
      push_cast
      ring
    have h3 := image_le_of_deriv_right_lt_deriv_boundary'
      (f := fun t => t ^ 4 * ∑ i, ∑ j, S t i j ^ 2) (a := ε) (b := r)
      (fun t ht => (hF t (hsub t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hF t (hsub t (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (B := fun t => (c * t ^ 3 + η * ε ^ 2) ^ 2) ?_
      (fun t _ => (hB t).continuousAt.continuousWithinAt) (fun t _ => (hB t).hasDerivWithinAt)
      (fun t ht hte => ?_) (right_mem_Icc.2 hε2.2.le)
    · have h4 : r ^ 4 * ∑ i, ∑ j, S r i j ^ 2 ≤ r ^ 4 * (c * r + η) ^ 2 := by
        refine h3.trans ?_
        have h5 : c * r ^ 3 + η * ε ^ 2 ≤ r ^ 2 * (c * r + η) := by
          have h6 : ε ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hε2.1.le hε2.2.le 2
          nlinarith
        have h6 : 0 ≤ c * r ^ 3 + η * ε ^ 2 := by
          have := hr.1
          positivity
        calc _ ≤ (r ^ 2 * (c * r + η)) ^ 2 := pow_le_pow_left₀ h6 h5 2
          _ = _ := by ring
      exact le_of_mul_le_mul_left h4 (pow_pos hr.1 4)
    · have h4 : ε ^ 4 * ∑ i, ∑ j, S ε i j ^ 2 ≤ (η * ε ^ 2) ^ 2 := by
        calc _ ≤ ε ^ 4 * η ^ 2 := mul_le_mul_of_nonneg_left hε1.le (pow_pos hε2.1 4).le
          _ = _ := by ring
      refine h4.trans (pow_le_pow_left₀ (mul_nonneg hη0.le (sq_nonneg _)) ?_ 2)
      have := hε2.1
      exact le_add_of_nonneg_left (by positivity)
    · -- the derivatives at a point where the bound is attained
      have ht' := hsub t (Ico_subset_Icc_self ht)
      set N := √(∑ i, ∑ j, S t i j ^ 2) with hN
      have hN2 : N ^ 2 = ∑ i, ∑ j, S t i j ^ 2 :=
        Real.sq_sqrt (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _)
      have hpos : 0 < c * t ^ 3 + η * ε ^ 2 := by
        have := ht'.1
        positivity
      have h4 : t ^ 2 * N = c * t ^ 3 + η * ε ^ 2 := by
        refine (pow_left_inj₀ (by positivity) hpos.le two_ne_zero).1 ?_
        rw [mul_pow, hN2, ← pow_mul]
        exact hte
      have h5 : N ≤ c * r + η := by
        have h6 : t ^ 2 * N ≤ t ^ 2 * (c * r + η) := by
          rw [h4]
          have h7 : ε ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hε2.1.le ht.1 2
          have h8 : c * t ^ 3 ≤ t ^ 2 * (c * r) := by
            have h9 := mul_le_mul_of_nonneg_left ht.2.le (mul_nonneg hc.le (sq_nonneg t))
            linarith
          nlinarith
        exact le_of_mul_le_mul_left h6 (pow_pos ht'.1 2)
      have h6 : N ^ 2 + q < 3 * c :=
        (add_le_add_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2) q).trans_lt hη
      refine (hF' t ht').trans_lt ?_
      rw [← h4]
      have h7 : 0 < t ^ 2 * (t ^ 2 * N) := mul_pos (pow_pos ht'.1 2) (h4 ▸ hpos)
      calc 2 * t ^ 4 * (N * (N ^ 2 + q)) = 2 * (t ^ 2 * (t ^ 2 * N)) * (N ^ 2 + q) := by ring
        _ < 2 * (t ^ 2 * (t ^ 2 * N)) * (3 * c) :=
          mul_lt_mul_of_pos_left h6 (mul_pos two_pos h7)
        _ = _ := by ring
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ?_ key
  have h2 : Tendsto (fun η : ℝ => (c * r + η) ^ 2) (𝓝 0) (𝓝 ((c * r + 0) ^ 2)) :=
    (by fun_prop : Continuous fun η : ℝ => (c * r + η) ^ 2).tendsto 0
  rw [add_zero] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- The integral of `-tr S`, if `tr Q = 0`. -/
theorem neg_integral_trace_le_of_riccati (hsymm : ∀ t ∈ Ioo 0 T, (S t).IsSymm)
    (hS : ∀ t ∈ Ioo 0 T, ∀ i j,
      HasDerivAt (fun t => S t i j) (-(2 / t) * S t i j - (S t * S t) i j - Q t i j) t)
    (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) (hQ : ∀ t ∈ Ioo 0 T, (Q t).trace = 0)
    {q c : ℝ} (hq0 : 0 ≤ q) (hq : ∀ t ∈ Ioo 0 T, ∑ i, ∑ j, Q t i j ^ 2 ≤ q ^ 2) (hc : 0 < c)
    (hr : r ∈ Ioo 0 T) (hcr : (c * r) ^ 2 + q < 3 * c) :
    -∫ t in (0 : ℝ)..r, (S t).trace ≤ c ^ 2 * r ^ 4 / 20 := by
  have h1 : ∫ t in (0 : ℝ)..r, t * (1 - t / r) * (c * t) ^ 2 = c ^ 2 * r ^ 4 / 20 := by
    have h2 : ∀ t : ℝ, t * (1 - t / r) * (c * t) ^ 2 = c ^ 2 * t ^ 3 - c ^ 2 / r * t ^ 4 :=
      fun t => by ring
    simp only [h2]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ => c ^ 2 * t ^ 3).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => c ^ 2 / r * t ^ 4).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      _root_.integral_pow, _root_.integral_pow]
    have h3 := hr.1.ne'
    field_simp
    ring
  rw [neg_integral_trace_eq hsymm hS h0 hQ hr, ← h1, intervalIntegral.integral_of_le hr.1.le,
    intervalIntegral.integral_of_le hr.1.le]
  have hw : ∀ t ∈ Ioc 0 r, 0 ≤ t * (1 - t / r) := fun t ht =>
    mul_nonneg ht.1.le (sub_nonneg.2 ((div_le_one hr.1).2 ht.2))
  refine integral_mono_of_nonneg ?_ ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (hw t ht) (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _)
  · exact ((by fun_prop : Continuous fun t : ℝ => t * (1 - t / r) * (c * t) ^ 2).integrableOn_Icc
      (a := 0) (b := r)).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine mul_le_mul_of_nonneg_left (sum_sq_le_of_riccati hsymm hS h0 hq0 hq hc
      ⟨ht.1, ht.2.trans_lt hr.2⟩ (lt_of_le_of_lt ?_ hcr)) (hw t ht)
    have h3 := ht.1
    have h4 := ht.2
    gcongr
