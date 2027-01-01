/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.Hypergeometric01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Picone's inequality for Lipschitz functions on an interval

If `P² ≤ w (v - P')` then `∫ w g'² + v g² ≥ [P g²]` for every Lipschitz function `g`: the integrand
is at least the derivative of `P g²`. Two applications to the functions `r^{1 - n/2} J(√μ r)` give
the one-dimensional inequalities of Poincaré for the first two angular modes of a ball.

## Main statements

* `LipschitzWith.picone`: the inequality.
* `LipschitzWith.mul_integral_sq_le_of_eq_zero`: `μ ∫ g² rⁿ⁻¹ ≤ ∫ g'² rⁿ⁻¹` on `[0, 1]`, if
  `g(1) = 0` and `₀F₁(; n/2; -μ r²/4) > 0` on `[0, 1]`.
* `LipschitzWith.mul_integral_sq_le_of_deriv_nonneg`: `μ ∫ g² rⁿ⁻¹ ≤ ∫ g'² rⁿ⁻¹ + 2n g² rⁿ⁻³`, if
  `R = r² ₀F₁(; n/2 + 2; -μ r²/4)` is positive on `(0, 1]` with `R'(1) ≥ 0`.
-/

open MeasureTheory Set Filter
open MetricMeasure
open scoped NNReal Topology

noncomputable section

namespace LipschitzWith

variable {g : ℝ → ℝ} {K : ℝ≥0}

/-- **Picone's inequality** for a Lipschitz function `g`. -/
theorem picone (hg : LipschitzWith K g) {a b : ℝ} (hab : a ≤ b) {P P' w v : ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P (Icc a b)) (hP' : ∀ r ∈ Ioo a b, HasDerivAt P (P' r) r)
    (hw : ContinuousOn w (Icc a b)) (hv : ContinuousOn v (Icc a b)) (hw0 : ∀ r ∈ Ioo a b, 0 < w r)
    (h : ∀ r ∈ Ioo a b, P r ^ 2 ≤ w r * (v r - P' r)) :
    P b * g b ^ 2 - P a * g a ^ 2 ≤ ∫ r in a..b, (w r * deriv g r ^ 2 + v r * g r ^ 2) := by
  have hgA : AbsolutelyContinuousOnInterval g a b :=
    hg.lipschitzOnWith.absolutelyContinuousOnInterval
  have hPA : AbsolutelyContinuousOnInterval P a b := by
    rw [← uIcc_of_le hab] at hP
    exact hP.absolutelyContinuousOnInterval
  have hW := hPA.fun_mul (hgA.fun_mul hgA)
  have h1 := hW.integral_deriv_eq_sub
  have h2 : IntervalIntegrable (fun r => w r * deriv g r ^ 2 + v r * g r ^ 2) volume a b := by
    refine IntervalIntegrable.add ?_ ?_
    · refine IntervalIntegrable.continuousOn_mul ?_ (by rwa [uIcc_of_le hab])
      rw [intervalIntegrable_iff]
      refine Measure.integrableOn_of_bounded (M := (K : ℝ) ^ 2) (by simp)
        ((measurable_deriv g).pow_const 2).aestronglyMeasurable (.of_forall fun r => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      gcongr
      exact norm_deriv_le_of_lipschitz hg
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      exact hv.mul (hg.continuous.continuousOn.pow 2)
  have h3 : ∫ r in a..b, deriv (fun r => P r * (g r * g r)) r ≤
      ∫ r in a..b, (w r * deriv g r ^ 2 + v r * g r ^ 2) := by
    refine intervalIntegral.integral_mono_ae_restrict hab hW.intervalIntegrable_deriv h2 ?_
    have h4 : ∀ᵐ r : ℝ, r ≠ a := by simp [ae_iff]
    have h5 : ∀ᵐ r : ℝ, r ≠ b := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h4, ae_restrict_of_ae h5,
      ae_restrict_of_ae hg.ae_differentiableAt_real] with r hr hra hrb hd
    have hr' : r ∈ Ioo a b := ⟨hr.1.lt_of_ne hra.symm, hr.2.lt_of_ne hrb⟩
    have h6 := (hP' r hr').fun_mul (hd.hasDerivAt.fun_mul hd.hasDerivAt)
    rw [h6.deriv]
    have h7 := hw0 r hr'
    have h8 := h r hr'
    refine le_of_mul_le_mul_left ?_ h7
    nlinarith [sq_nonneg (w r * deriv g r - P r * g r), mul_nonneg (sub_nonneg.2 h8)
      (sq_nonneg (g r))]
  rw [h1] at h3
  refine le_trans (le_of_eq ?_) h3
  ring

/-- The derivative of `r ↦ ₀F₁(; c; -μ r²/4)`. -/
theorem _root_.hasDerivAt_hyp_mul_sq {c : ℝ} (hc : 0 < c) (μ r : ℝ) :
    HasDerivAt (fun r => hyp c (μ * r ^ 2)) (-(μ * r * hyp (c + 1) (μ * r ^ 2) / (2 * c))) r := by
  have h1 : HasDerivAt (fun r : ℝ => μ * r ^ 2) (μ * (2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_mul μ
  refine ((hasDerivAt_hyp hc (μ * r ^ 2)).comp r h1).congr_deriv ?_
  field_simp
  ring

/-- The function `r ↦ ₀F₁(; c; -μ r²/4)` is smooth. -/
theorem _root_.contDiff_hyp_mul_sq {c : ℝ} (hc : 0 < c) (μ : ℝ) :
    ContDiff ℝ 1 fun r => hyp c (μ * r ^ 2) := by
  refine contDiff_one_iff_deriv.2 ⟨fun r => (hasDerivAt_hyp_mul_sq hc μ r).differentiableAt, ?_⟩
  have h1 : deriv (fun r => hyp c (μ * r ^ 2)) =
      fun r => -(μ * r * hyp (c + 1) (μ * r ^ 2) / (2 * c)) :=
    funext fun r => (hasDerivAt_hyp_mul_sq hc μ r).deriv
  have h2 : Continuous fun r => hyp (c + 1) (μ * r ^ 2) :=
    continuous_iff_continuousAt.2 fun r =>
      (hasDerivAt_hyp_mul_sq (by positivity) μ r).continuousAt
  rw [h1]
  fun_prop

/-- **The first mode of the ball that vanishes on the boundary**: `μ ∫ g² rⁿ⁻¹ ≤ ∫ g'² rⁿ⁻¹` if
`g(1) = 0` and `₀F₁(; n/2; -μ r²/4)` has no zero in `[0, 1]`. -/
theorem mul_integral_sq_le_of_eq_zero (hg : LipschitzWith K g) (hg1 : g 1 = 0) {n : ℕ}
    (hn : 0 < n) {μ : ℝ} (hA : ∀ r ∈ Icc (0 : ℝ) 1, 0 < hyp (n / 2) (μ * r ^ 2)) :
    0 ≤ ∫ r in (0 : ℝ)..1, (r ^ (n - 1) * deriv g r ^ 2 + -(μ * r ^ (n - 1)) * g r ^ 2) := by
  have hn' : (0 : ℝ) < n := by positivity
  set A : ℝ → ℝ := fun r => hyp (n / 2) (μ * r ^ 2) with hAdef
  set B : ℝ → ℝ := fun r => hyp (n / 2 + 1) (μ * r ^ 2) with hBdef
  set C : ℝ → ℝ := fun r => hyp (n / 2 + 1 + 1) (μ * r ^ 2) with hCdef
  have hA' : ∀ r, HasDerivAt A (-(μ * r * B r / (2 * (n / 2)))) r := fun r =>
    hasDerivAt_hyp_mul_sq (by positivity) μ r
  have hB' : ∀ r, HasDerivAt B (-(μ * r * C r / (2 * (n / 2 + 1)))) r := fun r =>
    hasDerivAt_hyp_mul_sq (by positivity) μ r
  have hAs : ContDiff ℝ 1 A := contDiff_hyp_mul_sq (by positivity) μ
  have hBs : ContDiff ℝ 1 B := contDiff_hyp_mul_sq (by positivity) μ
  have hABC : ∀ r, A r = B r - μ * r ^ 2 / (n * (n + 2)) * C r := fun r => by
    have h1 := hyp_eq_sub (c := n / 2) (by positivity) (μ * r ^ 2)
    rw [show (n / 2 + 2 : ℝ) = n / 2 + 1 + 1 by ring] at h1
    simp only [hAdef, hBdef, hCdef]
    rw [h1]
    congr 2
    field_simp
    ring
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h := hg.picone zero_le_one (P := fun r => -(μ * r ^ (k + 1) * B r / ((k + 1 : ℕ) * A r)))
    (P' := fun r => -(((μ * ((k + 1 : ℕ) * r ^ k) * B r + μ * r ^ (k + 1) *
      -(μ * r * C r / (2 * ((k + 1 : ℕ) / 2 + 1)))) * ((k + 1 : ℕ) * A r) -
        μ * r ^ (k + 1) * B r * ((k + 1 : ℕ) * -(μ * r * B r / (2 * ((k + 1 : ℕ) / 2))))) /
          ((k + 1 : ℕ) * A r) ^ 2))
    (w := fun r => r ^ k) (v := fun r => -(μ * r ^ k)) ?_ (fun r hr => ?_) (by fun_prop)
    (by fun_prop) (fun r hr => pow_pos hr.1 k) fun r hr => le_of_eq ?_
  · simpa [hg1] using h
  · exact ((((contDiff_const.mul (contDiff_id.pow (k + 1))).mul hBs).contDiffOn).div
      (contDiff_const.mul hAs).contDiffOn fun r hr => (mul_pos hn' (hA r hr)).ne').neg
  · refine HasDerivAt.fun_neg (HasDerivAt.fun_div ?_ ((hA' r).const_mul _)
      (mul_pos hn' (hA r (Ioo_subset_Icc_self hr))).ne')
    refine HasDerivAt.fun_mul ?_ (hB' r)
    simpa using (hasDerivAt_pow (k + 1) r).const_mul μ
  · have h2 := hr.1.ne'
    have h3 := hABC r
    have h4 : A r ≠ 0 := (hA r (Ioo_subset_Icc_self hr)).ne'
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp
    have h5 : C r = (B r - A r) * ((k + 1 : ℕ) * ((k + 1 : ℕ) + 2)) / (μ * r ^ 2) := by
      rw [h3]
      field_simp
      ring
    rw [h5]
    field_simp
    push_cast
    ring

/-- **The second angular mode of the ball**: `μ ∫ g² rⁿ⁻¹ ≤ ∫ g'² rⁿ⁻¹ + 2 n g² rⁿ⁻³` if
`R = r² ₀F₁(; n/2 + 2; -μ r²/4)` has no zero in `(0, 1]` and `R'(1) ≥ 0`. -/
theorem mul_integral_sq_le_of_deriv_nonneg (hg : LipschitzWith K g) {n : ℕ}
    (hn : 3 ≤ n) {μ : ℝ} (hA : ∀ r ∈ Icc (0 : ℝ) 1, 0 < hyp (n / 2 + 2) (μ * r ^ 2))
    (h1 : 0 ≤ 2 * hyp (n / 2 + 2) μ - μ / (n + 4) * hyp (n / 2 + 3) μ) :
    0 ≤ ∫ r in (0 : ℝ)..1,
      (r ^ (n - 1) * deriv g r ^ 2 + (2 * n * r ^ (n - 3) - μ * r ^ (n - 1)) * g r ^ 2) := by
  have hn' : (0 : ℝ) < n := by positivity
  set A : ℝ → ℝ := fun r => hyp (n / 2 + 2) (μ * r ^ 2) with hAdef
  set B : ℝ → ℝ := fun r => hyp (n / 2 + 2 + 1) (μ * r ^ 2) with hBdef
  set C : ℝ → ℝ := fun r => hyp (n / 2 + 2 + 1 + 1) (μ * r ^ 2) with hCdef
  have hA' : ∀ r, HasDerivAt A (-(μ * r * B r / (2 * (n / 2 + 2)))) r := fun r =>
    hasDerivAt_hyp_mul_sq (by positivity) μ r
  have hB' : ∀ r, HasDerivAt B (-(μ * r * C r / (2 * (n / 2 + 2 + 1)))) r := fun r =>
    hasDerivAt_hyp_mul_sq (by positivity) μ r
  have hAs : ContDiff ℝ 1 A := contDiff_hyp_mul_sq (by positivity) μ
  have hBs : ContDiff ℝ 1 B := contDiff_hyp_mul_sq (by positivity) μ
  have hABC : ∀ r, A r = B r - μ * r ^ 2 / ((n + 4) * (n + 6)) * C r := fun r => by
    have h1 := hyp_eq_sub (c := n / 2 + 2) (by positivity) (μ * r ^ 2)
    rw [show (n / 2 + 2 + 2 : ℝ) = n / 2 + 2 + 1 + 1 by ring] at h1
    simp only [hAdef, hBdef, hCdef]
    rw [h1]
    congr 2
    field_simp
    ring
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e2 : k + 3 - 3 = k := by omega
  rw [e1, e2]
  set N : ℝ := ((k + 3 : ℕ) : ℝ) with hN
  have hNk : (k : ℝ) = N - 3 := by rw [hN]; push_cast; ring
  have h := hg.picone zero_le_one
    (P := fun r => 2 * r ^ (k + 1) - μ * r ^ (k + 3) * B r / ((N + 4) * A r))
    (P' := fun r => 2 * ((k + 1 : ℕ) * r ^ k) -
      ((μ * ((k + 3 : ℕ) * r ^ (k + 2)) * B r + μ * r ^ (k + 3) *
      -(μ * r * C r / (2 * (N / 2 + 2 + 1)))) * ((N + 4) * A r) -
        μ * r ^ (k + 3) * B r * ((N + 4) * -(μ * r * B r / (2 * (N / 2 + 2))))) /
          ((N + 4) * A r) ^ 2)
    (w := fun r => r ^ (k + 2)) (v := fun r => 2 * N * r ^ k - μ * r ^ (k + 2)) ?_
    (fun r hr => ?_) (by fun_prop) (by fun_prop) (fun r hr => pow_pos hr.1 _)
    fun r hr => le_of_eq ?_
  · refine le_trans ?_ h
    have h2 : A 1 = hyp (N / 2 + 2) μ := by simp [hAdef]
    have h3 : B 1 = hyp (N / 2 + 3) μ := by
      simp only [hBdef]
      rw [one_pow, mul_one]
      congr 1
      ring
    have h4 : 0 < A 1 := hA 1 ⟨zero_le_one, le_rfl⟩
    rw [← h2, ← h3] at h1
    have h5 : 0 ≤ 2 * (1 : ℝ) ^ (k + 1) - μ * 1 ^ (k + 3) * B 1 / ((N + 4) * A 1) := by
      have h6 : 2 * (1 : ℝ) ^ (k + 1) - μ * 1 ^ (k + 3) * B 1 / ((N + 4) * A 1) =
          (2 * A 1 - μ / (N + 4) * B 1) / A 1 := by
        rw [one_pow, one_pow]
        field_simp
      rw [h6]
      positivity
    have h7 := mul_nonneg h5 (sq_nonneg (g 1))
    simpa using h7
  · refine (contDiff_const.mul (contDiff_id.pow (k + 1))).contDiffOn.sub
      ((((contDiff_const.mul (contDiff_id.pow (k + 3))).mul hBs).contDiffOn).div
      (contDiff_const.mul hAs).contDiffOn fun r hr => ?_)
    exact (mul_pos (by positivity : (0 : ℝ) < N + 4) (hA r hr)).ne'
  · refine HasDerivAt.fun_sub ?_ (HasDerivAt.fun_div ?_ ((hA' r).const_mul _)
      (mul_pos (by positivity : (0 : ℝ) < N + 4) (hA r (Ioo_subset_Icc_self hr))).ne')
    · simpa using (hasDerivAt_pow (k + 1) r).const_mul 2
    refine HasDerivAt.fun_mul ?_ (hB' r)
    simpa using (hasDerivAt_pow (k + 3) r).const_mul μ
  · have h2 := hr.1.ne'
    have h3 := hABC r
    have h4 : A r ≠ 0 := (hA r (Ioo_subset_Icc_self hr)).ne'
    rcases eq_or_ne μ 0 with rfl | hμ
    · push_cast
      rw [hNk]
      simp
      ring
    have h5 : C r = (B r - A r) * ((N + 4) * (N + 6)) / (μ * r ^ 2) := by
      rw [h3]
      field_simp
      ring
    have h6 : N / 2 + 2 ≠ 0 := by positivity
    have h7 : N / 2 + 2 + 1 ≠ 0 := by positivity
    have h8 : N + 4 ≠ 0 := by positivity
    have h9 : N + 6 ≠ 0 := by positivity
    rw [h5, show 2 * (N / 2 + 2 + 1) = N + 6 by ring, show 2 * (N / 2 + 2) = N + 4 by ring]
    push_cast
    rw [hNk]
    field_simp
    ring

end LipschitzWith
