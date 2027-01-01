/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A convex derivative and the expansion of the function at the end of the interval

Let `F` be differentiable on `(0, ∞)` with a convex derivative `F'`, and
`F w = M w - b w² + o(w²)` for `w → 0`. Then `F' w ≥ M - 2 b w` for all `w > 0`: the line that the
expansion gives for `F'` is a supporting line. The expansion is a statement on `F` only; nothing is
assumed on the behaviour of `F'` at `0`.

* `le_of_hasDerivAt_nonneg_of_tendsto`: a function with derivative `≥ 0` on `(0, b)` is at least its
  limit at `0`.
* `ConvexOn.line_le_of_tendsto`: the statement above.
-/

open Set Filter
open scoped Topology

/-- A function with a derivative `≥ 0` on `(0, b)` is at least its limit at `0`. -/
theorem le_of_hasDerivAt_nonneg_of_tendsto {g g' : ℝ → ℝ} {b l : ℝ}
    (hg : ∀ w ∈ Ioo 0 b, HasDerivAt g (g' w) w) (h0 : ∀ w ∈ Ioo 0 b, 0 ≤ g' w)
    (hl : Tendsto g (𝓝[>] 0) (𝓝 l)) {w : ℝ} (hw : w ∈ Ioo 0 b) : l ≤ g w := by
  have hm : MonotoneOn g (Ioo 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 b)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]
      exact fun x hx => (hg x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(hg x hx).deriv]
      exact h0 x hx
  refine le_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsGT hw.1] with x hx
  exact hm ⟨hx.1, hx.2.trans hw.2⟩ hw hx.2.le

/-- **The supporting line of a convex derivative, from the expansion of the function.** If `F'` is
convex on `(0, ∞)` and `F w = M w - b w² + o(w²)` for `w → 0`, then `M - 2 b w ≤ F' w`. -/
theorem ConvexOn.line_le_of_tendsto {F F' : ℝ → ℝ} {M b : ℝ} (hc : ConvexOn ℝ (Ioi 0) F')
    (hF : ∀ w > 0, HasDerivAt F (F' w) w)
    (h : Tendsto (fun w => (F w - M * w + b * w ^ 2) / w ^ 2) (𝓝[>] 0) (𝓝 0)) {w : ℝ}
    (hw : 0 < w) : M - 2 * b * w ≤ F' w := by
  by_contra! hneg
  -- `E` is the remainder of the expansion, and `D` is its derivative
  set E : ℝ → ℝ := fun v => F v - M * v + b * v ^ 2 with hE
  set D : ℝ → ℝ := fun v => F' v - (M - 2 * b * v) with hD
  have hED : ∀ v > 0, HasDerivAt E (D v) v := by
    intro v hv
    have h1 := ((hF v hv).sub ((hasDerivAt_id v).const_mul M)).add
      ((hasDerivAt_pow 2 v).const_mul b)
    refine h1.congr_deriv ?_
    simp only [hD]
    push_cast
    ring
  have hDw : D w < 0 := by
    simp only [hD]
    linarith
  -- there are points `u → 0` with `D u ≤ u`
  have hfreq : ∃ᶠ u in 𝓝[>] (0 : ℝ), D u ≤ u := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨r, hr, hrU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
    have hr0 : (0 : ℝ) < r := hr
    have h1 : ∀ᶠ v in 𝓝[>] (0 : ℝ), |E v / v ^ 2| < 1 / 5 := by
      have := (tendsto_order.1 h.abs).2 (1 / 5) (by norm_num)
      exact this
    obtain ⟨s, hs, hs'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    have hs0 : (0 : ℝ) < s := hs
    have hbound : ∀ v ∈ Ioo 0 s, |E v| ≤ v ^ 2 / 5 := by
      intro v hv
      have h2 : |E v / v ^ 2| < 1 / 5 := hs' hv
      have h3 : 0 < v ^ 2 := pow_pos hv.1 2
      rw [abs_div, abs_of_pos h3, div_lt_iff₀ h3] at h2
      linarith
    set v := min r s / 2 with hv
    have hv0 : 0 < v := by positivity
    have hvr : v < r := by
      have := min_le_left r s
      linarith
    have hvs : v < s := by
      have := min_le_right r s
      linarith
    obtain ⟨ξ, hξ, hξ'⟩ := exists_hasDerivAt_eq_slope E D (show v / 2 < v by linarith)
      (fun x hx => (hED x (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx => hED x (by linarith [hx.1]))
    refine ⟨ξ, hrU ⟨by linarith [hξ.1], hξ.2.trans hvr⟩, ?_⟩
    rw [hξ', div_le_iff₀ (by linarith)]
    have h4 := (abs_le.1 (hbound v ⟨hv0, hvs⟩)).2
    have h5 := (abs_le.1 (hbound (v / 2) ⟨by linarith, by linarith⟩)).1
    nlinarith [hξ.1, hξ.2]
  -- so `D` lies below the chord from `(0, 0)` to `(w, D w)`
  have hchord : ∀ v ∈ Ioo 0 w, D v * w ≤ v * D w := by
    intro v hv
    have hlim : Tendsto (fun u : ℝ => D v * (w - u) - ((w - v) * u + (v - u) * D w)) (𝓝[>] 0)
        (𝓝 (D v * (w - 0) - ((w - v) * 0 + (v - 0) * D w))) := by
      refine Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
      fun_prop
    have h1 := le_of_tendsto_of_frequently (b := 0) hlim ?_
    · linarith
    refine (hfreq.and_eventually (Ioo_mem_nhdsGT hv.1)).mono ?_
    rintro u ⟨hu, hu0, huv⟩
    have huw : 0 < w - u := by linarith [hv.2]
    have h2 := hc.2 (show u ∈ Ioi (0 : ℝ) from hu0) (show w ∈ Ioi (0 : ℝ) from hw)
      (show 0 ≤ (w - v) / (w - u) from div_nonneg (by linarith [hv.2]) huw.le)
      (show 0 ≤ (v - u) / (w - u) from div_nonneg (by linarith) huw.le)
      (by field_simp; ring)
    have h3 : (w - v) / (w - u) * u + (v - u) / (w - u) * w = v := by
      field_simp
      ring
    simp only [smul_eq_mul] at h2
    rw [h3] at h2
    have h4 : F' v * (w - u) ≤ (w - v) * F' u + (v - u) * F' w := by
      have h5 := mul_le_mul_of_nonneg_right h2 huw.le
      have h6 : ((w - v) / (w - u) * F' u + (v - u) / (w - u) * F' w) * (w - u) =
          (w - v) * F' u + (v - u) * F' w := by
        field_simp
      linarith
    have h7 : (w - v) * D u ≤ (w - v) * u := mul_le_mul_of_nonneg_left hu (by linarith [hv.2])
    simp only [hD] at h7 ⊢
    nlinarith
  -- and `E v ≤ v² D w / (2 w)`, which the expansion excludes
  have hE0 : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ => E v / v ^ 2 * v ^ 2) (𝓝[>] 0) (𝓝 (0 * 0 ^ 2)) :=
      h.mul (((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds)
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact div_mul_cancel₀ _ (pow_pos hv 2).ne'
  have hEle : ∀ v ∈ Ioo 0 w, E v ≤ v ^ 2 * (D w / (2 * w)) := by
    intro v hv
    have hl : Tendsto (fun v => v ^ 2 * (D w / (2 * w)) - E v) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun v : ℝ => v ^ 2 * (D w / (2 * w))) (𝓝[>] 0)
          (𝓝 (0 ^ 2 * (D w / (2 * w)))) :=
        ((by fun_prop : Continuous fun v : ℝ => v ^ 2 * (D w / (2 * w))).tendsto 0).mono_left
          nhdsWithin_le_nhds
      simpa using h1.sub hE0
    have h1 := le_of_hasDerivAt_nonneg_of_tendsto (b := w)
      (g' := fun v => 2 * v * (D w / (2 * w)) - D v) (fun x hx => ?_) (fun x hx => ?_) hl hv
    · linarith
    · refine (((hasDerivAt_pow 2 x).mul_const (D w / (2 * w))).sub (hED x hx.1)).congr_deriv ?_
      push_cast
      ring
    · have h2 := hchord x hx
      have h3 : 2 * x * (D w / (2 * w)) = x * D w / w := by
        field_simp
      rw [h3, sub_nonneg, le_div_iff₀ hw]
      exact h2
  have hcontra : (0 : ℝ) ≤ D w / (2 * w) := by
    refine le_of_tendsto h ?_
    filter_upwards [Ioo_mem_nhdsGT hw] with v hv
    rw [div_le_iff₀ (pow_pos hv.1 2)]
    exact (hEle v hv).trans_eq (mul_comm _ _)
  exact absurd hcontra (not_le.2 (div_neg_of_neg_of_pos hDw (by linarith)))

/-- An example: for `F w = 1 - exp (-w)` the line is the tangent `1 - w` of `F' w = exp (-w)`. -/
example {w : ℝ} (hw : 0 < w) : 1 - w ≤ Real.exp (-w) := by
  have hd : ∀ v : ℝ, HasDerivAt (fun v => Real.exp (-v)) (-Real.exp (-v)) v := fun v =>
    (hasDerivAt_neg v).exp.congr_deriv (by ring)
  have h := ConvexOn.line_le_of_tendsto (F := fun v => 1 - Real.exp (-v))
    (F' := fun v => Real.exp (-v)) (M := 1) (b := 1 / 2) ?_ (fun v _ => ?_) ?_ hw
  · linarith
  · refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab => ?_⟩
    have h1 := convexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
    have h2 : -(a • x + b • y) = a • -x + b • -y := by
      simp only [smul_eq_mul]
      ring
    simpa only [h2] using h1
  · simpa using (hd v).const_sub 1
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [Ioo_mem_nhdsGT one_pos] with v hv
    have h1 := Real.exp_bound (x := -v) (by rw [abs_neg, abs_of_pos hv.1]; exact hv.2.le)
      (n := 3) (by norm_num)
    have h2 : ∑ m ∈ Finset.range 3, (-v) ^ m / (m.factorial : ℝ) = 1 - v + v ^ 2 / 2 := by
      simp [Finset.sum_range_succ]
      ring
    rw [h2, abs_neg, abs_of_pos hv.1] at h1
    norm_num at h1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hv.1 2), div_le_iff₀ (pow_pos hv.1 2)]
    have h3 : 1 - Real.exp (-v) - 1 * v + 1 / 2 * v ^ 2 =
        -(Real.exp (-v) - (1 - v + v ^ 2 / 2)) := by ring
    rw [h3, abs_neg]
    have h4 : 0 < v ^ 3 := pow_pos hv.1 3
    nlinarith
