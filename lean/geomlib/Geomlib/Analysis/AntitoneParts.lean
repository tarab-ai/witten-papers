/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.AntitoneWeight
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Partial integration with a weight that does not increase

Let `0 ≤ θ ≤ 1` not increase on `(a, b)`. For an absolutely continuous function `P ≥ 0` on `[a, b]`
the integral `∫ P' θ` is at least `-P(a)`: the boundary term at `b` and the integral of `P` against
`-θ'` are non-negative. No derivative of `θ` is needed.

## Main statements

* `intervalIntegral_mul_antitoneOn_le`: if `∫ₐᵗ g ≤ C` for all `t`, then `∫ₐᵇ g θ ≤ C`.
* `AbsolutelyContinuousOnInterval.neg_integral_deriv_mul_antitoneOn_le`: `-∫ₐᵇ P' θ ≤ P(a)`.
* `AbsolutelyContinuousOnInterval.neg_integral_mul_deriv_mul_antitoneOn_le`: the same for a product
  `F W` with `W(a) = 0`: `-∫ₐᵇ W F' θ ≤ ∫ₐᵇ F W' θ`.
-/

open MeasureTheory Set intervalIntegral

variable {a b C : ℝ} {g θ : ℝ → ℝ}

/-- A function that does not increase, with values in `[0, 1]`, is a bounded measurable factor. -/
theorem IntervalIntegrable.mul_antitoneOn (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (hθ : AntitoneOn θ (Ioo a b)) (h0 : ∀ r ∈ Ioo a b, 0 ≤ θ r) (h1 : ∀ r ∈ Ioo a b, θ r ≤ 1) :
    IntervalIntegrable (fun r => g r * θ r) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hg ⊢
  refine Integrable.mul_bdd (c := 1) hg
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hθ).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun r hr => ?_)
  rw [Real.norm_of_nonneg (h0 r hr)]
  exact h1 r hr

/-- If `∫ₐᵗ g ≤ C` for all `t ∈ [a, b]`, and `0 ≤ θ ≤ 1` does not increase, then `∫ₐᵇ g θ ≤ C`. -/
theorem intervalIntegral_mul_antitoneOn_le (hab : a ≤ b) (hC : 0 ≤ C)
    (hg : IntervalIntegrable g volume a b) (hG : ∀ t ∈ Icc a b, ∫ r in a..t, g r ≤ C)
    (hθ : AntitoneOn θ (Ioo a b)) (h0 : ∀ r ∈ Ioo a b, 0 ≤ θ r) (h1 : ∀ r ∈ Ioo a b, θ r ≤ 1) :
    ∫ r in a..b, g r * θ r ≤ C := by
  -- an interval of length `1` is added on the left, with `g = -C` and `θ = 1`
  let g' : ℝ → ℝ := fun r => if r ≤ 1 then -C else g (r + (a - 1))
  let θ' : ℝ → ℝ := fun r => if r ≤ 1 then 1 else θ (r + (a - 1))
  have hR : (1 : ℝ) ≤ b - a + 1 := by linarith
  have hgθ := hg.mul_antitoneOn hab hθ h0 h1
  have hs : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume a b → ∀ t ∈ Icc a b,
      IntervalIntegrable (fun r => f (r + (a - 1))) volume 1 (t - a + 1) := fun {f} hf t ht => by
    have h2 : IntervalIntegrable f volume a t := hf.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right ht.2)
    have h3 := h2.comp_add_right (a - 1)
    rwa [show a - (a - 1) = 1 by ring, show t - (a - 1) = t - a + 1 by ring] at h3
  have hv : ∀ f : ℝ → ℝ, ∀ t, ∫ r in (1 : ℝ)..(t - a + 1), f (r + (a - 1)) = ∫ r in a..t, f r :=
    fun f t => by
      rw [intervalIntegral.integral_comp_add_right]
      congr 1 <;> ring
  -- both pieces of an integral
  have hsplit : ∀ {f f' : ℝ → ℝ} {c : ℝ}, IntervalIntegrable f volume a b →
      (∀ r, r ≤ 1 → f' r = c) → (∀ r, 1 < r → f' r = f (r + (a - 1))) → ∀ t ∈ Icc a b,
      IntervalIntegrable f' volume 0 (t - a + 1) ∧
        ∫ r in (0 : ℝ)..(t - a + 1), f' r = c + ∫ r in a..t, f r := by
    intro f f' c hf hc hf' t ht
    have h2 : IntervalIntegrable f' volume 0 1 :=
      (intervalIntegrable_const (c := c)).congr fun r hr => by
        rw [uIoc_of_le zero_le_one] at hr
        exact (hc r hr.2).symm
    have h3 : IntervalIntegrable f' volume 1 (t - a + 1) := (hs hf t ht).congr fun r hr => by
      rw [uIoc_of_le (by linarith [ht.1])] at hr
      exact (hf' r hr.1).symm
    refine ⟨h2.trans h3, ?_⟩
    rw [← integral_add_adjacent_intervals h2 h3, ← hv f t]
    congr 1
    · rw [integral_congr_ae (g := fun _ => c) (.of_forall fun r hr => ?_)]
      · simp
      · rw [uIoc_of_le zero_le_one] at hr
        exact hc r hr.2
    · refine integral_congr_ae (.of_forall fun r hr => ?_)
      rw [uIoc_of_le (by linarith [ht.1])] at hr
      exact hf' r hr.1
  have hg1 : ∀ r, r ≤ 1 → g' r = -C := fun r hr => ite_eq_left hr
  have hg2 : ∀ r, 1 < r → g' r = g (r + (a - 1)) := fun r hr => ite_eq_right (not_le.2 hr)
  have hθ1 : ∀ r, r ≤ 1 → θ' r = 1 := fun r hr => ite_eq_left hr
  have hθ2 : ∀ r, 1 < r → θ' r = θ (r + (a - 1)) := fun r hr => ite_eq_right (not_le.2 hr)
  have hbm : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hmem : ∀ r, 1 < r → r < b - a + 1 → r + (a - 1) ∈ Ioo a b := fun r h2 h3 =>
    ⟨by linarith, by linarith⟩
  obtain ⟨h2, -⟩ := hsplit (f := g) hg hg1 hg2 b hbm
  obtain ⟨h3, h4⟩ := hsplit (f' := fun r => g' r * θ' r) (c := -C) hgθ
    (fun r hr => by rw [hg1 r hr, hθ1 r hr, mul_one])
    (fun r hr => by rw [hg2 r hr, hθ2 r hr]) b hbm
  have key := intervalIntegral_mul_antitoneOn_nonpos (by linarith) h2 (fun t ht => ?_)
    (fun x hx y hy hxy => ?_) (fun r hr => ?_) h3
  · rw [h4] at key
    linarith
  · rcases le_or_gt t 1 with h5 | h5
    · rw [integral_congr_ae (g := fun _ => -C) (.of_forall fun r hr => by
        rw [uIoc_of_le ht.1] at hr
        exact hg1 r (hr.2.trans h5)), intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos ht.1 (neg_nonpos.2 hC)
    · have h6 : t + (a - 1) ∈ Icc a b := ⟨by linarith, by linarith [ht.2]⟩
      have h7 := (hsplit (f := g) hg hg1 hg2 _ h6).2
      rw [show t + (a - 1) - a + 1 = t by ring] at h7
      rw [h7]
      linarith [hG _ h6]
  · rcases le_or_gt y 1 with h5 | h5
    · rw [hθ1 y h5, hθ1 x (hxy.trans h5)]
    · have hy' := hmem y h5 hy.2
      rcases le_or_gt x 1 with h6 | h6
      · rw [hθ1 x h6, hθ2 y h5]
        exact h1 _ hy'
      · rw [hθ2 x h6, hθ2 y h5]
        exact hθ (hmem x h6 hx.2) hy' (by linarith)
  · rcases le_or_gt r 1 with h5 | h5
    · rw [hθ1 r h5]
      exact zero_le_one
    · rw [hθ2 r h5]
      exact h0 _ (hmem r h5 hr.2)

namespace AbsolutelyContinuousOnInterval

variable {P F W W' : ℝ → ℝ}

/-- **Partial integration with a weight that does not increase**: `-∫ₐᵇ P' θ ≤ P(a)` for an
absolutely continuous function `P ≥ 0`. -/
theorem neg_integral_deriv_mul_antitoneOn_le (hab : a ≤ b)
    (hP : AbsolutelyContinuousOnInterval P a b) (hP0 : ∀ t ∈ Icc a b, 0 ≤ P t)
    (hθ : AntitoneOn θ (Ioo a b)) (h0 : ∀ r ∈ Ioo a b, 0 ≤ θ r) (h1 : ∀ r ∈ Ioo a b, θ r ≤ 1) :
    -∫ t in a..b, deriv P t * θ t ≤ P a := by
  rw [← intervalIntegral.integral_neg]
  simp only [← neg_mul]
  refine intervalIntegral_mul_antitoneOn_le hab (hP0 a ⟨le_rfl, hab⟩)
    hP.intervalIntegrable_deriv.neg (fun t ht => ?_) hθ h0 h1
  have h2 : AbsolutelyContinuousOnInterval P a t := hP.mono (by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right ht.2)
  rw [intervalIntegral.integral_neg, h2.integral_deriv_eq_sub]
  linarith [hP0 t ht]

/-- The same for a product `F W` with a differentiable function `W ≥ 0`, `W(a) = 0`. -/
theorem neg_integral_mul_deriv_mul_antitoneOn_le (hab : a ≤ b)
    (hF : AbsolutelyContinuousOnInterval F a b) (hF0 : ∀ t ∈ Icc a b, 0 ≤ F t)
    (hW : ContDiff ℝ 1 W) (hW0 : ∀ t ∈ Icc a b, 0 ≤ W t) (hWa : W a = 0)
    (hθ : AntitoneOn θ (Ioo a b)) (h0 : ∀ r ∈ Ioo a b, 0 ≤ θ r) (h1 : ∀ r ∈ Ioo a b, θ r ≤ 1) :
    -∫ t in a..b, W t * deriv F t * θ t ≤ ∫ t in a..b, F t * deriv W t * θ t := by
  have hWc : AbsolutelyContinuousOnInterval W a b := by
    obtain ⟨K, hK⟩ := hW.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_uIcc a b)
      isCompact_uIcc
    exact hK.absolutelyContinuousOnInterval
  have h2 := (hF.fun_mul hWc).neg_integral_deriv_mul_antitoneOn_le hab
    (fun t ht => mul_nonneg (hF0 t ht) (hW0 t ht)) hθ h0 h1
  rw [hWa, mul_zero] at h2
  have h3 : IntervalIntegrable (fun t => W t * deriv F t * θ t) volume a b :=
    (hF.intervalIntegrable_deriv.continuousOn_mul hW.continuous.continuousOn).mul_antitoneOn hab
      hθ h0 h1
  have h4 : IntervalIntegrable (fun t => F t * deriv W t * θ t) volume a b :=
    ((hW.continuous_deriv le_rfl).intervalIntegrable a b |>.continuousOn_mul
      hF.continuousOn).mul_antitoneOn hab hθ h0 h1
  have h5 : ∫ t in a..b, deriv (fun t => F t * W t) t * θ t =
      (∫ t in a..b, W t * deriv F t * θ t) + ∫ t in a..b, F t * deriv W t * θ t := by
    rw [← integral_add h3 h4]
    refine integral_congr_ae ?_
    filter_upwards [hF.ae_differentiableAt] with t ht hmem
    rw [deriv_fun_mul (ht (uIoc_subset_uIcc hmem)) (hW.differentiable one_ne_zero t)]
    ring
  rw [h5] at h2
  linarith

end AbsolutelyContinuousOnInterval
