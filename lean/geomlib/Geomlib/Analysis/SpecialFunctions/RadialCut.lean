/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SpecialFunctions.RadialBessel

/-!
# The radial eigenfunction of a ball, cut off at the first critical point

Let `F = radialBessel n` and let `j = besselZero n` be the first positive zero of `F'`. The function
`F(j r / R) - F(j)` for `r ≤ R`, and `0` for `r > R`, is differentiable for all `r`, positive for
`0 ≤ r < R`, and its derivative is bounded for `r ≥ 0`.

## Main definitions

* `radialCut n R`: the function.
* `radialCutDeriv n R`: its derivative (`hasDerivAt_radialCut`).
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace MetricMeasure

variable {n : ℕ} {R : ℝ}

/-- `F(j r / R) - F(j)` for `r ≤ R`, and `0` beyond. -/
def radialCut (n : ℕ) (R r : ℝ) : ℝ :=
  if r ≤ R then radialBessel n (besselZero n / R * r) - radialBessel n (besselZero n) else 0

/-- The derivative of `radialCut n R`. -/
def radialCutDeriv (n : ℕ) (R r : ℝ) : ℝ :=
  if r ≤ R then besselZero n / R * deriv (radialBessel n) (besselZero n / R * r) else 0

/-- The derivative of `F(k r)`. -/
theorem hasDerivAt_scaled (hn : 0 < n) (k r : ℝ) :
    HasDerivAt (fun r => radialBessel n (k * r)) (k * deriv (radialBessel n) (k * r)) r := by
  have h1 : HasDerivAt (fun r => k * r) k r := by simpa using (hasDerivAt_id r).const_mul k
  have h2 := (hasDerivAt_radialBessel hn (k * r)).differentiableAt.hasDerivAt.comp r h1
  exact h2.congr_deriv (mul_comm _ _)

/-- `F'` is continuous. -/
theorem continuous_deriv_radialBessel (n : ℕ) : Continuous (deriv (radialBessel n)) :=
  (contDiff_radialBessel n).continuous_deriv (by norm_num)

/-- `(j / R) R = j`. -/
theorem besselZero_div_mul_self (hR : 0 < R) : besselZero n / R * R = besselZero n :=
  div_mul_cancel₀ _ hR.ne'

/-- **The function `radialCut n R` is differentiable**, also at `r = R`, because `F'(j) = 0`. -/
theorem hasDerivAt_radialCut (hn : 0 < n) (hR : 0 < R) (r : ℝ) :
    HasDerivAt (radialCut n R) (radialCutDeriv n R r) r := by
  have h1 : ∀ r, HasDerivAt
      (fun r => radialBessel n (besselZero n / R * r) - radialBessel n (besselZero n))
      (besselZero n / R * deriv (radialBessel n) (besselZero n / R * r)) r := fun r =>
    (hasDerivAt_scaled hn _ r).sub_const _
  rcases lt_trichotomy r R with h | rfl | h
  · have h2 : radialCut n R =ᶠ[𝓝 r]
        fun r => radialBessel n (besselZero n / R * r) - radialBessel n (besselZero n) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      rw [radialCut, ite_eq_left (le_of_lt hs)]
    rw [radialCutDeriv, ite_eq_left h.le]
    exact (h1 r).congr_of_eventuallyEq h2
  · have h0 : radialCutDeriv n r r = 0 := by
      rw [radialCutDeriv, ite_eq_left le_rfl, besselZero_div_mul_self hR,
        deriv_radialBessel_besselZero hn, mul_zero]
    have h3 : radialCut n r r = 0 := by
      rw [radialCut, ite_eq_left le_rfl, besselZero_div_mul_self hR, sub_self]
    have h2 : HasDerivWithinAt (radialCut n r) (radialCutDeriv n r r) (Iic r) r := by
      rw [radialCutDeriv, ite_eq_left le_rfl]
      exact (h1 r).hasDerivWithinAt.congr
        (fun s hs => by rw [radialCut, ite_eq_left (mem_Iic.1 hs)])
        (by rw [radialCut, ite_eq_left le_rfl])
    have h4 : HasDerivWithinAt (radialCut n r) (radialCutDeriv n r r) (Ici r) r := by
      rw [h0]
      refine (hasDerivWithinAt_const r _ (0 : ℝ)).congr (fun s hs => ?_) h3
      rcases (mem_Ici.1 hs).eq_or_lt with rfl | hs
      · exact h3
      · rw [radialCut, ite_eq_right (not_le.2 hs)]
    have h5 := h2.union h4
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h5
  · have h2 : radialCut n R =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      rw [radialCut, ite_eq_right (not_le.2 hs)]
    rw [radialCutDeriv, ite_eq_right (not_le.2 h)]
    exact (hasDerivAt_const r _).congr_of_eventuallyEq h2

/-- `radialCut n R` is continuous. -/
theorem continuous_radialCut (hn : 0 < n) (hR : 0 < R) : Continuous (radialCut n R) :=
  continuous_iff_continuousAt.2 fun r => (hasDerivAt_radialCut hn hR r).continuousAt

/-- The derivative is measurable. -/
theorem measurable_radialCutDeriv (n : ℕ) (R : ℝ) : Measurable (radialCutDeriv n R) := by
  have := (continuous_deriv_radialBessel n).measurable
  exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

/-- The derivative is negative on `(0, R)`. -/
theorem radialCutDeriv_neg (hn : 0 < n) {r : ℝ} (hr : r ∈ Ioo 0 R) : radialCutDeriv n R r < 0 := by
  have hR : 0 < R := hr.1.trans hr.2
  have hk : 0 < besselZero n / R := div_pos (besselZero_pos hn) hR
  rw [radialCutDeriv, ite_eq_left hr.2.le]
  refine mul_neg_of_pos_of_neg hk (deriv_radialBessel_neg hn (mul_pos hk hr.1) ?_)
  calc besselZero n / R * r < besselZero n / R * R := mul_lt_mul_of_pos_left hr.2 hk
    _ = besselZero n := besselZero_div_mul_self hR

/-- `radialCut n R` is positive on `[0, R)`. -/
theorem radialCut_pos (hn : 0 < n) {r : ℝ} (hr : r ∈ Ico 0 R) : 0 < radialCut n R r := by
  have hR : 0 < R := hr.1.trans_lt hr.2
  have h1 : StrictAntiOn (radialCut n R) (Icc 0 R) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_radialCut hn hR).continuousOn
      fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hasDerivAt_radialCut hn hR s).deriv]
    exact radialCutDeriv_neg hn hs
  have h2 := h1 ⟨hr.1, hr.2.le⟩ (right_mem_Icc.2 hR.le) hr.2
  rwa [radialCut, ite_eq_left le_rfl, besselZero_div_mul_self hR, sub_self] at h2

/-- `radialCut n R` is `0` for `r ≥ R`. -/
theorem radialCut_of_ge (hR : 0 < R) {r : ℝ} (hr : R ≤ r) : radialCut n R r = 0 := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [radialCut, ite_eq_left le_rfl, besselZero_div_mul_self hR, sub_self]
  · rw [radialCut, ite_eq_right (not_le.2 hr)]

/-- The derivative is `0` for `r > R`. -/
theorem radialCutDeriv_of_gt {r : ℝ} (hr : R < r) : radialCutDeriv n R r = 0 := by
  rw [radialCutDeriv, ite_eq_right (not_le.2 hr)]

/-- `radialCut n R` is not negative for `r ≥ 0`. -/
theorem radialCut_nonneg (hn : 0 < n) (hR : 0 < R) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ radialCut n R r := by
  rcases lt_or_ge r R with h | h
  · exact (radialCut_pos hn ⟨hr, h⟩).le
  · exact (radialCut_of_ge hR h).ge

/-- The derivative is bounded for `r ≥ 0`. -/
theorem exists_bound_radialCutDeriv (n : ℕ) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ r, 0 ≤ r → ‖radialCutDeriv n R r‖ ≤ C := by
  have h1 : Continuous fun r => besselZero n / R * deriv (radialBessel n) (besselZero n / R * r) :=
    continuous_const.mul ((continuous_deriv_radialBessel n).comp (by fun_prop))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 R) h1.continuousOn
  refine ⟨C.toNNReal, fun r hr => ?_⟩
  rcases le_or_gt r R with h | h
  · rw [radialCutDeriv, ite_eq_left h]
    exact (hC r ⟨hr, h⟩).trans (Real.le_coe_toNNReal C)
  · rw [radialCutDeriv_of_gt h, norm_zero]
    exact NNReal.coe_nonneg _

/-- `radialCut n R` is bounded for `r ≥ 0`. -/
theorem exists_bound_radialCut (hn : 0 < n) (hR : 0 < R) :
    ∃ C : ℝ, ∀ r, 0 ≤ r → ‖radialCut n R r‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 R)
    (continuous_radialCut hn hR).continuousOn
  refine ⟨C, fun r hr => ?_⟩
  rcases le_or_gt r R with h | h
  · exact hC r ⟨hr, h⟩
  · rw [radialCut_of_ge hR h.le, norm_zero]
    exact (norm_nonneg _).trans (hC R (right_mem_Icc.2 hR.le))

end MetricMeasure
