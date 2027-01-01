/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Comparison for the scalar equation of Riccati

Let `q` be a function on `(0, T)` with `q → 0` for `t → 0`. The function `u = 1/t + q` satisfies
`u' + u² = q' + (2/t) q + q²`. The solutions of `u' + u² = L` and `u' + u² = -L` with the same pole
at `0` are `√L coth(√L t)` and `√L cot(√L t)`.

## Main statements

* `riccati_le_coth`: if `u' + u² ≤ L`, then `u ≤ √L coth(√L t)`.
* `cot_le_riccati`: if `u' + u² ≥ -L`, then `u ≥ √L cot(√L t)`, for `t < π / √L`.
-/

open Set Filter MeasureTheory
open scoped Topology

variable {L T : ℝ} {q q' : ℝ → ℝ}

/-- **The scalar equation of Riccati, upper bound**: `1/t + q ≤ √L coth(√L t)` if
`q' ≤ -(2/t) q - q² + L` and `q → 0` for `t → 0`. -/
theorem riccati_le_coth (hL : 0 < L) (hq : ∀ t ∈ Ioo 0 T, HasDerivAt q (q' t) t)
    (h : ∀ t ∈ Ioo 0 T, q' t ≤ -(2 / t) * q t - q t ^ 2 + L)
    (h0 : Tendsto q (𝓝[>] 0) (𝓝 0)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    1 / t + q t ≤ √L * (Real.cosh (√L * t) / Real.sinh (√L * t)) := by
  have ha : 0 < √L := Real.sqrt_pos.2 hL
  have haL : √L ^ 2 = L := Real.sq_sqrt hL.le
  set a := √L
  let G : ℝ → ℝ := fun s => Real.sinh (a * s) ^ 2 * (1 / s + q s) -
    a * (Real.cosh (a * s) * Real.sinh (a * s))
  have hs : ∀ s, HasDerivAt (fun s => Real.sinh (a * s)) (a * Real.cosh (a * s)) s := fun s => by
    have h1 : HasDerivAt (fun s => a * s) a s := by simpa using (hasDerivAt_id s).const_mul a
    exact h1.sinh.congr_deriv (mul_comm _ _)
  have hc : ∀ s, HasDerivAt (fun s => Real.cosh (a * s)) (a * Real.sinh (a * s)) s := fun s => by
    have h1 : HasDerivAt (fun s => a * s) a s := by simpa using (hasDerivAt_id s).const_mul a
    exact h1.cosh.congr_deriv (mul_comm _ _)
  have hG : ∀ s ∈ Ioo 0 T, HasDerivAt G (2 * Real.sinh (a * s) * (a * Real.cosh (a * s)) *
      (1 / s + q s) + Real.sinh (a * s) ^ 2 * (-1 / s ^ 2 + q' s) -
        a * (a * Real.sinh (a * s) * Real.sinh (a * s) +
          Real.cosh (a * s) * (a * Real.cosh (a * s)))) s := fun s hs' => by
    have h1 : HasDerivAt (fun s : ℝ => 1 / s) (-1 / s ^ 2) s := by
      simpa [neg_div] using hasDerivAt_inv hs'.1.ne'
    refine ((((hs s).pow 2).mul (h1.add (hq s hs'))).sub
      (((hc s).mul (hs s)).const_mul a)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]
    push_cast
    ring
  have hG' : ∀ s ∈ Ioo 0 T, deriv G s ≤ 0 := fun s hs' => by
    rw [(hG s hs').deriv]
    have h1 := h s hs'
    have h2 : -1 / s ^ 2 + q' s ≤ a ^ 2 - (1 / s + q s) ^ 2 := by
      have : -1 / s ^ 2 + (-(2 / s) * q s - q s ^ 2 + L) = a ^ 2 - (1 / s + q s) ^ 2 := by
        rw [haL]
        ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.sinh (a * s)))
    nlinarith [sq_nonneg (Real.sinh (a * s) * (1 / s + q s) - a * Real.cosh (a * s))]
  have hanti : AntitoneOn G (Ioo 0 T) := antitoneOn_of_deriv_nonpos (convex_Ioo 0 T)
    (fun s hs' => (hG s hs').continuousAt.continuousWithinAt)
    (fun s hs' => (hG s (interior_subset hs')).differentiableAt.differentiableWithinAt)
    fun s hs' => hG' s (interior_subset hs')
  have hlim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s => Real.sinh (a * s) / s) (𝓝[>] 0) (𝓝 a) := by
      have := (hs 0).tendsto_slope_zero_right
      simpa [div_eq_inv_mul] using this
    have h2 : Tendsto (fun s => Real.sinh (a * s)) (𝓝[>] 0) (𝓝 0) := by
      have := (hs 0).continuousAt.tendsto
      simp only [mul_zero, Real.sinh_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun s => Real.cosh (a * s)) (𝓝[>] 0) (𝓝 1) := by
      have := (hc 0).continuousAt.tendsto
      simp only [mul_zero, Real.cosh_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h4 := ((h2.mul h1).add ((h2.pow 2).mul h0)).sub ((h3.mul h2).const_mul a)
    simp only [zero_mul, mul_zero, add_zero, sub_zero] at h4
    refine h4.congr fun s => ?_
    simp only [G]
    ring
  have hle : G t ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs'
    exact hanti ⟨hs'.1, hs'.2.trans ht.2⟩ ht hs'.2.le
  have hpos : 0 < Real.sinh (a * t) := Real.sinh_pos_iff.2 (mul_pos ha ht.1)
  rw [← mul_div_assoc, le_div_iff₀ hpos]
  have : Real.sinh (a * t) * ((1 / t + q t) * Real.sinh (a * t)) ≤
      Real.sinh (a * t) * (a * Real.cosh (a * t)) := by
    simp only [G] at hle
    nlinarith
  exact le_of_mul_le_mul_left this hpos

/-- **The scalar equation of Riccati, lower bound**: `√L cot(√L t) ≤ 1/t + q` for `t < π / √L` if
`q' ≥ -(2/t) q - q² - L` and `q → 0` for `t → 0`. -/
theorem cot_le_riccati (hL : 0 < L) (hT : T ≤ Real.pi / √L)
    (hq : ∀ t ∈ Ioo 0 T, HasDerivAt q (q' t) t)
    (h : ∀ t ∈ Ioo 0 T, -(2 / t) * q t - q t ^ 2 - L ≤ q' t)
    (h0 : Tendsto q (𝓝[>] 0) (𝓝 0)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    √L * (Real.cos (√L * t) / Real.sin (√L * t)) ≤ 1 / t + q t := by
  have ha : 0 < √L := Real.sqrt_pos.2 hL
  have haL : √L ^ 2 = L := Real.sq_sqrt hL.le
  set a := √L
  have hsin : ∀ s ∈ Ioo 0 T, 0 < Real.sin (a * s) := fun s hs =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hs.1) (by
      have := (lt_div_iff₀ ha).1 (hs.2.trans_le hT)
      linarith)
  -- a primitive of `q` which is bounded near `0`
  obtain ⟨r, hr, hqr⟩ : ∃ r ∈ Ioo 0 T, ∀ s ∈ Ioc 0 r, |q s| ≤ 1 := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), |q s| ≤ 1 := by
      have h2 : Tendsto (fun s => |q s|) (𝓝[>] 0) (𝓝 0) := by simpa using h0.abs
      exact h2.eventually (ge_mem_nhds zero_lt_one)
    obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h1
    have hr0 : 0 < r := hr
    refine ⟨min r t, ⟨lt_min hr0 ht.1, (min_le_right _ _).trans_lt ht.2⟩, fun s hs => ?_⟩
    exact hr' ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hqc : ContinuousOn q (Ioo 0 T) := fun s hs => (hq s hs).continuousAt.continuousWithinAt
  let Q : ℝ → ℝ := fun s => ∫ x in r..s, q x
  have hQ : ∀ s ∈ Ioo 0 T, HasDerivAt Q (q s) s := fun s hs => by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hq s hs).continuousAt
    · exact (hqc.mono (ordConnected_Ioo.uIcc_subset hr hs)).intervalIntegrable
    · exact hqc.stronglyMeasurableAtFilter isOpen_Ioo s hs
  have hQb : ∀ s ∈ Ioc 0 r, |Q s| ≤ r := fun s hs => by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := q) (C := 1) (a := r)
      (b := s) fun x hx => by
        rw [uIoc_of_ge hs.2] at hx
        exact hqr x ⟨hs.1.trans hx.1, hx.2⟩
    rw [one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)] at h1
    exact h1.trans (by linarith [hs.1])
  let F : ℝ → ℝ := fun s => Real.sin (a * s) * (1 + s * q s) - a * (s * Real.cos (a * s))
  have hs : ∀ s, HasDerivAt (fun s => Real.sin (a * s)) (a * Real.cos (a * s)) s := fun s => by
    have h1 : HasDerivAt (fun s => a * s) a s := by simpa using (hasDerivAt_id s).const_mul a
    exact h1.sin.congr_deriv (mul_comm _ _)
  have hc : ∀ s, HasDerivAt (fun s => Real.cos (a * s)) (-(a * Real.sin (a * s))) s := fun s => by
    have h1 : HasDerivAt (fun s => a * s) a s := by simpa using (hasDerivAt_id s).const_mul a
    exact h1.cos.congr_deriv (by ring)
  have hF : ∀ s ∈ Ioo 0 T, HasDerivAt F (a * Real.cos (a * s) * (1 + s * q s) +
      Real.sin (a * s) * (1 * q s + s * q' s) -
        a * (1 * Real.cos (a * s) + s * -(a * Real.sin (a * s)))) s := fun s hs' =>
    ((hs s).mul (((hasDerivAt_id s).mul (hq s hs')).const_add 1)).sub
      (((hasDerivAt_id s).mul (hc s)).const_mul a)
  have hG : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => Real.exp (Q s) * F s)
      (Real.exp (Q s) * (Real.sin (a * s) * s * (2 / s * q s + q s ^ 2 + a ^ 2 + q' s))) s :=
    fun s hs' => by
      refine ((hQ s hs').exp.mul (hF s hs')).congr_deriv ?_
      have h1 := hs'.1.ne'
      simp only [F]
      field_simp
      ring
  have hmono : MonotoneOn (fun s => Real.exp (Q s) * F s) (Ioo 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo 0 T)
      (fun s hs' => (hG s hs').continuousAt.continuousWithinAt)
      (fun s hs' => (hG s (interior_subset hs')).differentiableAt.differentiableWithinAt)
      fun s hs' => by
        have hs1 := interior_subset hs'
        rw [(hG s hs1).deriv]
        have h1 := h s hs1
        refine mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (hsin s hs1).le hs1.1.le) ?_)
        rw [haL]
        linarith
  have hlim : Tendsto (fun s => Real.exp (Q s) * F s) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s => Real.sin (a * s)) (𝓝[>] 0) (𝓝 0) := by
      have := (hs 0).continuousAt.tendsto
      simp only [mul_zero, Real.sin_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun s => Real.cos (a * s)) (𝓝[>] 0) (𝓝 1) := by
      have := (hc 0).continuousAt.tendsto
      simp only [mul_zero, Real.cos_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h4 := (h2.mul ((h1.mul h0).const_add 1)).sub ((h1.mul h3).const_mul a)
    simp only [zero_mul, mul_zero, sub_zero] at h4
    refine isBoundedUnder_le_mul_tendsto_zero ⟨Real.exp r, ?_⟩ h4
    refine eventually_map.2 ?_
    filter_upwards [Ioc_mem_nhdsGT hr.1] with s hs'
    rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hQb s hs'))
  have hle : 0 ≤ Real.exp (Q t) * F t := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs'
    exact hmono ⟨hs'.1, hs'.2.trans ht.2⟩ ht hs'.2.le
  have h1 : 0 ≤ F t := nonneg_of_mul_nonneg_right hle (Real.exp_pos _)
  have h2 := ht.1
  rw [← mul_div_assoc, div_le_iff₀ (hsin t ht)]
  refine le_of_mul_le_mul_left ?_ h2
  have h3 : t * ((1 / t + q t) * Real.sin (a * t)) = Real.sin (a * t) * (1 + t * q t) := by
    field_simp
  rw [h3]
  simp only [F] at h1
  linarith
