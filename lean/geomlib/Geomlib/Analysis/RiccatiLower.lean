/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.RiccatiTrace
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Lower bounds for the solution of the equation of Riccati

Let `S` be a symmetric solution of `S' = -(2/t) S - S² - Q` on `(0, T)` with `S → 0` for `t → 0`,
`tr Q = 0`, and let the matrix `A` with `|A| ≤ 1` satisfy `⟪A, Q(u)⟫ ≥ c - b ∫₀ᵘ h`. For
`L = -∫₀ʳ tr S` and `0 < t < r` the norm of `S(t)` is at least
`(t/3) c - (b/(3t²)) ∫₀ᵗ (t³ - u³) h(u) du - L / (t (1 - t/r))`.

## Main statements

* `le_sqrt_sum_sq_of_riccati`: this lower bound.
* `lintegral_sq_le_of_riccati`: `L` is at least the integral of its square with the weight
  `t (1 - t/r)`.
-/

open MeasureTheory Set Filter Finset
open scoped Topology ENNReal

variable {ι : Type*} [Fintype ι]

/-- `|⟪A, S²⟫| ≤ |S|²` for `|A| ≤ 1`. -/
theorem neg_sum_sq_le_sum_mul_mul_self {A S : Matrix ι ι ℝ} (hA : ∑ i, ∑ j, A i j ^ 2 ≤ 1)
    (hS : S.IsSymm) : -∑ i, ∑ j, S i j ^ 2 ≤ ∑ i, ∑ j, A i j * (S * S) i j := by
  set N := ∑ i, ∑ j, S i j ^ 2 with hN
  have hN0 : 0 ≤ N := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have h1 : ∀ i j, (S * S) i j ^ 2 ≤ (∑ k, S i k ^ 2) * ∑ k, S j k ^ 2 := fun i j => by
    rw [Matrix.mul_apply]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
    simp only [hS.apply]
  have h2 : ∑ i, ∑ j, (S * S) i j ^ 2 ≤ N ^ 2 := by
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j).trans_eq ?_
    simp only [← mul_sum, ← sum_mul]
    rw [pow_two]
  have h3 : (∑ i, ∑ j, A i j * (S * S) i j) ^ 2 ≤ N ^ 2 := by
    simp only [← sum_product'] at hA h2 ⊢
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    calc _ ≤ 1 * N ^ 2 := mul_le_mul hA h2 (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
      _ = _ := one_mul _
  exact (abs_le.1 (abs_le_of_sq_le_sq h3 hN0)).1

variable {S Q : ℝ → Matrix ι ι ℝ} {T r : ℝ}

/-- The trace of the equation of Riccati, multiplied by `t²`. -/
private theorem hasDerivAt_sq_mul_trace (hsymm : ∀ t ∈ Ioo 0 T, (S t).IsSymm)
    (hS : ∀ t ∈ Ioo 0 T, ∀ i j,
      HasDerivAt (fun t => S t i j) (-(2 / t) * S t i j - (S t * S t) i j - Q t i j) t)
    (hQ : ∀ t ∈ Ioo 0 T, (Q t).trace = 0) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun t => t ^ 2 * (S t).trace) (-(t ^ 2 * ∑ i, ∑ j, S t i j ^ 2)) t := by
  have h1 : HasDerivAt (fun t => (S t).trace)
      (-(2 / t) * (S t).trace - ∑ i, ∑ j, S t i j ^ 2) t := by
    refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hS t ht i i).congr_deriv ?_
    have h2 : ∑ i, (S t * S t) i i = ∑ i, ∑ j, S t i j ^ 2 :=
      sum_congr rfl fun i _ => by
        rw [Matrix.mul_apply]
        exact sum_congr rfl fun j _ => by rw [(hsymm t ht).apply, pow_two]
    have h3 : ∑ i, Q t i i = 0 := hQ t ht
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, h2, h3, sub_zero]
    rfl
  refine (((hasDerivAt_id t).fun_pow 2).fun_mul h1).congr_deriv ?_
  have h3 := ht.1.ne'
  simp only [id]
  push_cast
  field_simp
  ring

private theorem tendsto_trace (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => (S t).trace) (𝓝[>] 0) (𝓝 0) := by
  simpa [Matrix.trace] using tendsto_finsetSum univ fun i _ => h0 i i

/-- A function with limit `0` at `0` and nonnegative derivative is nonnegative. -/
private theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hf : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Ioo 0 T, 0 ≤ f' t) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : 0 ≤ f t := by
  have h1 : MonotoneOn f (Ioo 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 T)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ioo] at ht
      exact (hf t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at ht
      rw [(hf t ht).deriv]
      exact hf' t ht
  refine le_of_tendsto h0 ?_
  filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
  exact h1 ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le

/-- `-tr S(t) ≤ L / (t (1 - t/r))` for `L = -∫₀ʳ tr S`. -/
theorem neg_trace_le_of_riccati (hsymm : ∀ t ∈ Ioo 0 T, (S t).IsSymm)
    (hS : ∀ t ∈ Ioo 0 T, ∀ i j,
      HasDerivAt (fun t => S t i j) (-(2 / t) * S t i j - (S t * S t) i j - Q t i j) t)
    (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) (hQ : ∀ t ∈ Ioo 0 T, (Q t).trace = 0)
    (hr : r ∈ Ioo 0 T) (hi : IntervalIntegrable (fun t => (S t).trace) volume 0 r) {t : ℝ}
    (ht : t ∈ Ioo 0 r) :
    -(S t).trace ≤ (-∫ t in (0 : ℝ)..r, (S t).trace) / (t * (1 - t / r)) := by
  have hd := fun t ht => hasDerivAt_sq_mul_trace hsymm hS hQ (t := t) ht
  have hN : ∀ t, 0 ≤ t ^ 2 * ∑ i, ∑ j, S t i j ^ 2 := fun t =>
    mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _)
  have hneg : ∀ s ∈ Ioo 0 T, (S s).trace ≤ 0 := fun s hs => by
    have h1 : 0 ≤ -(s ^ 2 * (S s).trace) := by
      refine nonneg_of_deriv_nonneg (f := fun s => -(s ^ 2 * (S s).trace)) ?_
        (fun t ht => (hd t ht).fun_neg) (fun t _ => by simpa using hN t) hs
      have h3 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_pow 2).tendsto' (0 : ℝ) 0 (by simp)).mono_left nhdsWithin_le_nhds
      simpa using (h3.mul (tendsto_trace h0)).neg
    exact nonpos_of_mul_nonpos_right (neg_nonneg.1 h1) (pow_pos hs.1 2)
  have hanti : AntitoneOn (fun t => t ^ 2 * (S t).trace) (Ioo 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 T)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ioo] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at ht
      rw [(hd t ht).deriv]
      exact neg_nonpos.2 (hN t)
  have ht0 := ht.1
  have hr0 := hr.1
  have hw : 0 < t * (1 - t / r) := mul_pos ht.1 (sub_pos.2 ((div_lt_one hr0).2 ht.2))
  rw [le_div_iff₀ hw]
  have hi1 : IntervalIntegrable (fun t => (S t).trace) volume 0 t :=
    hi.mono_set (by rw [uIcc_of_le ht0.le, uIcc_of_le hr0.le]; exact Icc_subset_Icc_right ht.2.le)
  have hi2 : IntervalIntegrable (fun t => (S t).trace) volume t r :=
    hi.mono_set (by rw [uIcc_of_le ht.2.le, uIcc_of_le hr0.le]; exact Icc_subset_Icc_left ht0.le)
  have h1 : ∫ s in (0 : ℝ)..t, (S s).trace ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht0.le]
    exact setIntegral_nonpos measurableSet_Ioc fun u hu =>
      hneg u ⟨hu.1, (hu.2.trans_lt ht.2).trans hr.2⟩
  have hcont : ContinuousOn (fun s : ℝ => t ^ 2 * (S t).trace * (s ^ 2)⁻¹) (Icc t r) :=
    continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun s hs => by
      have : 0 < s := ht0.trans_le hs.1
      simp [this.ne'])
  have h2 : ∫ s in t..r, (S s).trace ≤ ∫ s in t..r, t ^ 2 * (S t).trace * (s ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on ht.2.le hi2
      (hcont.intervalIntegrable_of_Icc ht.2.le) fun s hs => ?_
    have hs0 : 0 < s := ht0.trans_le hs.1
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hanti ⟨ht0, ht.2.trans hr.2⟩ ⟨hs0, hs.2.trans_lt hr.2⟩ hs.1
  have h3 : ∫ s in t..r, t ^ 2 * (S t).trace * (s ^ 2)⁻¹ = (S t).trace * (t * (1 - t / r)) := by
    have h4 : ∀ s ∈ uIcc t r, HasDerivAt (fun s : ℝ => -(t ^ 2 * (S t).trace * s⁻¹))
        (t ^ 2 * (S t).trace * (s ^ 2)⁻¹) s := fun s hs => by
      rw [uIcc_of_le ht.2.le] at hs
      have hs0 : 0 < s := ht0.trans_le hs.1
      refine ((hasDerivAt_inv hs0.ne').const_mul (t ^ 2 * (S t).trace)).fun_neg.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h4 (hcont.intervalIntegrable_of_Icc
      ht.2.le)]
    field_simp
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  linarith

/-- **A lower bound for the solution of the equation of Riccati.** -/
theorem le_sqrt_sum_sq_of_riccati (hsymm : ∀ t ∈ Ioo 0 T, (S t).IsSymm)
    (hS : ∀ t ∈ Ioo 0 T, ∀ i j,
      HasDerivAt (fun t => S t i j) (-(2 / t) * S t i j - (S t * S t) i j - Q t i j) t)
    (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) (hQ : ∀ t ∈ Ioo 0 T, (Q t).trace = 0)
    (hr : r ∈ Ioo 0 T) (hi : IntervalIntegrable (fun t => (S t).trace) volume 0 r)
    {A : Matrix ι ι ℝ} (hA : ∑ i, ∑ j, A i j ^ 2 ≤ 1) {b c : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hAQ : ∀ u ∈ Ioo 0 T, c - b * ∫ w in (0 : ℝ)..u, h w ≤ ∑ i, ∑ j, A i j * Q u i j) {t : ℝ}
    (ht : t ∈ Ioo 0 r) :
    t / 3 * c - b / (3 * t ^ 2) * (∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) * h u) -
      (-∫ t in (0 : ℝ)..r, (S t).trace) / (t * (1 - t / r)) ≤ √(∑ i, ∑ j, S t i j ^ 2) := by
  have ht0 := ht.1
  have htT : t ∈ Ioo 0 T := ⟨ht0, ht.2.trans hr.2⟩
  let a : ℝ → ℝ := fun t => ∑ i, ∑ j, A i j * S t i j
  -- the integral as a function of `t`
  let Ψ : ℝ → ℝ := fun t => t ^ 3 * (∫ w in (0 : ℝ)..t, h w) - ∫ u in (0 : ℝ)..t, u ^ 3 * h u
  have hc3 : Continuous fun u => u ^ 3 * h u := by fun_prop
  have hΨ : ∀ t, HasDerivAt Ψ (3 * t ^ 2 * ∫ w in (0 : ℝ)..t, h w) t := fun t => by
    have h1 := (hh.integral_hasStrictDerivAt 0 t).hasDerivAt
    have h2 := (hc3.integral_hasStrictDerivAt 0 t).hasDerivAt
    refine (((hasDerivAt_pow 3 t).fun_mul h1).fun_sub h2).congr_deriv ?_
    push_cast
    ring
  have hΨe : ∀ t, Ψ t = ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) * h u := fun t => by
    simp only [Ψ, sub_mul]
    have hc4 : Continuous fun u => t ^ 3 * h u := by fun_prop
    rw [intervalIntegral.integral_sub (hc4.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  have ha : ∀ t ∈ Ioo 0 T, HasDerivAt a (-(2 / t) * a t - ∑ i, ∑ j, A i j * (S t * S t) i j -
      ∑ i, ∑ j, A i j * Q t i j) t := fun t ht => by
    refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
        (hS t ht i j).const_mul (A i j)).congr_deriv ?_
    simp only [a, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have ha0 : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
      (h0 i j).const_mul (A i j)
  have key : 0 ≤ -(t ^ 2 * a t) - t ^ 2 * (S t).trace - t ^ 3 / 3 * c + b / 3 * Ψ t := by
    refine nonneg_of_deriv_nonneg (T := T) (f := fun t => -(t ^ 2 * a t) - t ^ 2 * (S t).trace -
      t ^ 3 / 3 * c + b / 3 * Ψ t) (f' := fun t => t ^ 2 * (∑ i, ∑ j, A i j * (S t * S t) i j +
        ∑ i, ∑ j, S t i j ^ 2 + (∑ i, ∑ j, A i j * Q t i j -
          (c - b * ∫ w in (0 : ℝ)..t, h w)))) ?_ (fun s hs => ?_) (fun s hs => ?_) htT
    · have h3 : ∀ m : ℕ, m ≠ 0 → Tendsto (fun t : ℝ => t ^ m) (𝓝[>] 0) (𝓝 0) := fun m hm =>
        ((continuous_pow m).tendsto' (0 : ℝ) 0 (by simp [hm])).mono_left nhdsWithin_le_nhds
      have h4 : Tendsto Ψ (𝓝[>] 0) (𝓝 0) :=
        (hΨ 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp [Ψ])
      simpa using ((((h3 2 two_ne_zero).mul ha0).neg.sub ((h3 2 two_ne_zero).mul
        (tendsto_trace h0))).sub (((h3 3 three_ne_zero).div_const 3).mul_const c)).add
          (h4.const_mul (b / 3))
    · have h5 := ((((hasDerivAt_pow 2 s).fun_mul (ha s hs)).fun_neg.fun_sub
        (hasDerivAt_sq_mul_trace hsymm hS hQ hs)).fun_sub
          (((hasDerivAt_pow 3 s).div_const 3).mul_const c)).fun_add ((hΨ s).const_mul (b / 3))
      refine h5.congr_deriv ?_
      have := hs.1.ne'
      push_cast
      field_simp
      ring
    · have h6 := neg_sum_sq_le_sum_mul_mul_self hA (hsymm s hs)
      have h7 := hAQ s hs
      exact mul_nonneg (sq_nonneg _) (by linarith)
  have h1 := neg_trace_le_of_riccati hsymm hS h0 hQ hr hi ht
  have h2 : -a t ≤ √(∑ i, ∑ j, S t i j ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [neg_sq]
    simp only [a, ← sum_product'] at hA ⊢
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hA (sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := one_mul _
  have h3 : t / 3 * c - b / (3 * t ^ 2) * Ψ t ≤ -a t - (S t).trace := by
    have h4 : 0 < t ^ 2 := by positivity
    rw [← sub_nonneg] at key ⊢
    refine nonneg_of_mul_nonneg_right (key.trans_eq ?_) h4
    field_simp
    ring
  rw [hΨe] at h3
  linarith

/-- **The deficit** `L = -∫₀ʳ tr S` is at least the integral of the square of the lower bound. -/
theorem lintegral_sq_le_of_riccati (hsymm : ∀ t ∈ Ioo 0 T, (S t).IsSymm)
    (hS : ∀ t ∈ Ioo 0 T, ∀ i j,
      HasDerivAt (fun t => S t i j) (-(2 / t) * S t i j - (S t * S t) i j - Q t i j) t)
    (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) (hQ : ∀ t ∈ Ioo 0 T, (Q t).trace = 0)
    (hr : r ∈ Ioo 0 T) {A : Matrix ι ι ℝ} (hA : ∑ i, ∑ j, A i j ^ 2 ≤ 1) {b c : ℝ} {h : ℝ → ℝ}
    (hh : Continuous h) (hh0 : ∀ u, 0 ≤ h u) (hb : 0 ≤ b)
    (hAQ : ∀ u ∈ Ioo 0 T, c - b * ∫ w in (0 : ℝ)..u, h w ≤ ∑ i, ∑ j, A i j * Q u i j) {L : ℝ}
    (hL : L = -∫ t in (0 : ℝ)..r, (S t).trace) :
    ∫⁻ t in Ioo 0 r, ENNReal.ofReal (t * (1 - t / r)) * (ENNReal.ofReal (t / 3 * c) -
      (ENNReal.ofReal (b / (3 * t ^ 2)) *
          (∫⁻ u in Ioc 0 t, ENNReal.ofReal ((t ^ 3 - u ^ 3) * h u)) +
        ENNReal.ofReal (L / (t * (1 - t / r))))) ^ (2 : ℝ) ≤ ENNReal.ofReal L := by
  have hsub : Ioc 0 r ⊆ Ioo 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hr.2⟩
  have hSc : ∀ i j, ContinuousOn (fun t => S t i j) (Ioc 0 r) := fun i j t ht =>
    (hS t (hsub ht) i j).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun t => (S t).trace) volume 0 r := by
    refine intervalIntegrable_of_continuousOn_Ioc_of_tendsto hr.1 ?_ (tendsto_trace h0)
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuousOn_finsetSum _ fun i _ => hSc i i
  have hw0 : ∀ t ∈ Ioo 0 r, 0 < t * (1 - t / r) := fun t ht =>
    mul_pos ht.1 (sub_pos.2 ((div_lt_one hr.1).2 ht.2))
  have hσ : ∀ t, 0 ≤ ∑ i, ∑ j, S t i j ^ 2 := fun t =>
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have hi2 : IntervalIntegrable (fun t => t * (1 - t / r) * ∑ i, ∑ j, S t i j ^ 2) volume 0 r := by
    have hψ : Continuous fun t : ℝ => t * (1 - t / r) := by fun_prop
    refine intervalIntegrable_of_continuousOn_Ioc_of_tendsto hr.1 (hψ.continuousOn.mul
      (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => (hSc i j).pow 2))
      (((hψ.tendsto 0).mono_left nhdsWithin_le_nhds).mul (tendsto_finsetSum univ fun i _ =>
        tendsto_finsetSum univ fun j _ => (h0 i j).pow 2))
  have hLe : L = ∫ t in Ioo 0 r, t * (1 - t / r) * ∑ i, ∑ j, S t i j ^ 2 := by
    rw [hL, neg_integral_trace_eq hsymm hS h0 hQ hr, intervalIntegral.integral_of_le hr.1.le,
      integral_Ioc_eq_integral_Ioo]
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le] at hi2
  have hL0 : 0 ≤ L := by
    rw [hLe]
    exact setIntegral_nonneg measurableSet_Ioo fun t ht => mul_nonneg (hw0 t ht).le (hσ t)
  rw [show ENNReal.ofReal L = _ from congrArg ENNReal.ofReal hLe,
    ofReal_integral_eq_lintegral_ofReal hi2 ((ae_restrict_iff' measurableSet_Ioo).2
      (.of_forall fun t ht => mul_nonneg (hw0 t ht).le (hσ t)))]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  have ht0 := ht.1
  rw [ENNReal.ofReal_mul (hw0 t ht).le]
  refine mul_le_mul' le_rfl ?_
  have h1 := le_sqrt_sum_sq_of_riccati hsymm hS h0 hQ hr hi hA hh hAQ ht
  rw [← hL] at h1
  have hc4 : Continuous fun u => (t ^ 3 - u ^ 3) * h u := by fun_prop
  have h2 : ∫⁻ u in Ioc 0 t, ENNReal.ofReal ((t ^ 3 - u ^ 3) * h u) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) * h u) := by
    rw [intervalIntegral.integral_of_le ht0.le]
    refine (ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      ht0.le).1 (hc4.intervalIntegrable _ _)) ((ae_restrict_iff' measurableSet_Ioc).2
        (.of_forall fun u hu => mul_nonneg (sub_nonneg.2 ?_) (hh0 u)))).symm
    exact pow_le_pow_left₀ hu.1.le hu.2 3
  have h3 : 0 ≤ ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) * h u :=
    intervalIntegral.integral_nonneg ht0.le fun u hu =>
      mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hu.1 hu.2 3)) (hh0 u)
  have h4 : 0 ≤ b / (3 * t ^ 2) := by positivity
  have h5 : 0 ≤ L / (t * (1 - t / r)) := div_nonneg hL0 (hw0 t ht).le
  rw [h2, ← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_add (mul_nonneg h4 h3) h5]
  calc _ ≤ ENNReal.ofReal (√(∑ i, ∑ j, S t i j ^ 2)) ^ (2 : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [tsub_le_iff_right, ← ENNReal.ofReal_add (Real.sqrt_nonneg _)
          (add_nonneg (mul_nonneg h4 h3) h5)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
          Real.sq_sqrt (hσ t)]
