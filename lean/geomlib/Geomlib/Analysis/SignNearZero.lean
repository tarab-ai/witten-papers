/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Basic.Real.Sign

/-!
# The signs of two functions with the same zeros

Let `g` and `g'` be continuously differentiable near `a`, with derivatives that are not zero, and
with the same zeros near `a`, and `g a = 0`. Then `g' > 0` where `g > 0` and `g' < 0` where `g < 0`,
or the opposite, near `a`: both functions are strictly monotone on the lines in one direction.

## Main statement

* `ContDiffAt.exists_sign_eq_of_zero_iff`.
-/

open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem sign_eq_of_strictMonoOn {φ ψ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hφ : StrictMonoOn φ (Icc (-T) T)) (hψ : StrictMonoOn ψ (Icc (-T) T))
    (hφc : ContinuousOn φ (Icc (-T) T)) (h1 : φ (-T) < 0) (h2 : 0 < φ T)
    (h : ∀ t ∈ Icc (-T) T, φ t = 0 → ψ t = 0) : Real.sign (ψ 0) = Real.sign (φ 0) := by
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (by linarith) hφc ⟨h1.le, h2.le⟩
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have ht1 := h t ht ht0
  rcases lt_trichotomy 0 t with h3 | rfl | h3
  · have h4 := hφ h0 ht h3
    have h5 := hψ h0 ht h3
    rw [ht0] at h4
    rw [ht1] at h5
    rw [Real.sign_of_neg h4, Real.sign_of_neg h5]
  · rw [ht0, ht1]
  · have h4 := hφ ht h0 h3
    have h5 := hψ ht h0 h3
    rw [ht0] at h4
    rw [ht1] at h5
    rw [Real.sign_of_pos h4, Real.sign_of_pos h5]

/-- A continuously differentiable function is strictly monotone on short segments in a direction in
which its derivative at the point `a` is positive. -/
private theorem exists_strictMonoOn {g : E → ℝ} {a v : E} (hg : ContDiffAt ℝ 1 g a)
    (hv : 0 < fderiv ℝ g a v) : ∃ r > 0, (∀ y ∈ ball a r, ContinuousAt g y) ∧
      ∀ y ∈ ball a r, ∀ T : ℝ, T * ‖v‖ < r →
      ContinuousOn (fun t : ℝ => g (y + t • v)) (Icc (-T) T) ∧
        StrictMonoOn (fun t : ℝ => g (y + t • v)) (Icc (-T) T) := by
  have h1 : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ g y ∧ 0 < fderiv ℝ g y v := by
    have h2 : ContinuousAt (fun y => fderiv ℝ g y v) a :=
      (hg.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
    filter_upwards [hg.eventually (by simp), h2.eventually_const_lt hv] with y hy hy'
    exact ⟨hy.differentiableAt (by simp), hy'⟩
  obtain ⟨r, hr, h1⟩ := eventually_nhds_iff_ball.1 h1
  refine ⟨r / 2, by positivity, fun y hy =>
    (h1 y (ball_subset_ball (by linarith) hy)).1.continuousAt, fun y hy T hT => ?_⟩
  have h3 : ∀ t ∈ Icc (-T) T, y + t • v ∈ ball a r := fun t ht => by
    have h4 : ‖t • v‖ ≤ T * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
      exact abs_le.2 ht
    rw [mem_ball] at hy ⊢
    calc dist (y + t • v) a ≤ dist (y + t • v) y + dist y a := dist_triangle _ _ _
      _ < r := by
          rw [dist_eq_norm, add_sub_cancel_left]
          linarith
  have h5 : ∀ t ∈ Icc (-T) T,
      HasDerivAt (fun t : ℝ => g (y + t • v)) (fderiv ℝ g (y + t • v) v) t := fun t ht => by
    have h6 : HasDerivAt (fun t : ℝ => y + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    exact (h1 _ (h3 t ht)).1.hasFDerivAt.comp_hasDerivAt t h6
  have hc : ContinuousOn (fun t : ℝ => g (y + t • v)) (Icc (-T) T) := fun t ht =>
    (h5 t ht).continuousAt.continuousWithinAt
  refine ⟨hc, strictMonoOn_of_deriv_pos (convex_Icc _ _) hc fun t ht => ?_⟩
  have ht' := interior_subset ht
  rw [(h5 t ht').deriv]
  exact (h1 _ (h3 t ht')).2

private theorem sign_eq_of_pos {g g' : E → ℝ} {a v : E} (hg : ContDiffAt ℝ 1 g a)
    (hg' : ContDiffAt ℝ 1 g' a) (h0 : g a = 0) (hz : ∀ᶠ y in 𝓝 a, g y = 0 → g' y = 0)
    (hv : 0 < fderiv ℝ g a v) (hv' : 0 < fderiv ℝ g' a v) :
    ∀ᶠ y in 𝓝 a, Real.sign (g' y) = Real.sign (g y) := by
  obtain ⟨r₁, hr₁, h1c, h1⟩ := exists_strictMonoOn hg hv
  obtain ⟨r₂, hr₂, -, h2⟩ := exists_strictMonoOn hg' hv'
  obtain ⟨r₃, hr₃, h3⟩ := eventually_nhds_iff_ball.1 hz
  let r := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  -- the length of the segments
  let T := r / (2 * (‖v‖ + 1))
  have hT : 0 < T := by positivity
  have hTv : T * ‖v‖ < r / 2 := by
    have h4 : T * (‖v‖ + 1) = r / 2 := by simp only [T]; field_simp
    nlinarith
  have hTr : T * ‖v‖ < r := by linarith
  have hr1 : r ≤ r₁ := min_le_left _ _
  have hr2 : r ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hc, hm⟩ := h1 a (mem_ball_self hr₁) T (hTr.trans_le hr1)
  have hT0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have h5 : g (a + (-T) • v) < 0 := by
    have := hm (left_mem_Icc.2 (by linarith)) hT0 (neg_neg_of_pos hT)
    simpa [h0] using this
  have h6 : 0 < g (a + T • v) := by
    have := hm hT0 (right_mem_Icc.2 (by linarith)) hT
    simpa [h0] using this
  have h7 : ∀ᶠ y in 𝓝 a, g (y + (-T) • v) < 0 ∧ 0 < g (y + T • v) := by
    have h8 : ∀ t ∈ Icc (-T) T, ContinuousAt (fun y => g (y + t • v)) a := fun t ht => by
      have h9 : a + t • v ∈ ball a r₁ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have h10 : |t| ≤ T := abs_le.2 ht
        nlinarith [norm_nonneg v]
      exact ContinuousAt.comp (g := g) (f := fun y => y + t • v) (h1c _ h9) (by fun_prop)
    exact ((h8 _ (left_mem_Icc.2 (by linarith))).eventually_lt_const h5).and
      ((h8 _ (right_mem_Icc.2 (by linarith))).eventually_const_lt h6)
  filter_upwards [h7, ball_mem_nhds a (half_pos hr)] with y hy hyr
  have hyr' : ∀ ρ, r ≤ ρ → y ∈ ball a ρ := fun ρ hρ => ball_subset_ball (by linarith) hyr
  obtain ⟨hc1, hm1⟩ := h1 y (hyr' _ hr1) T (hTr.trans_le hr1)
  obtain ⟨-, hm2⟩ := h2 y (hyr' _ hr2) T (hTr.trans_le hr2)
  have h11 := sign_eq_of_strictMonoOn hT hm1 hm2 hc1 hy.1 hy.2 fun t ht => h3 _ ?_
  · simpa using h11
  · refine ball_subset_ball hr3 ?_
    rw [mem_ball] at hyr ⊢
    have h12 : dist (y + t • v) y ≤ T * ‖v‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      gcongr
      exact abs_le.2 ht
    linarith [dist_triangle (y + t • v) y a]

/-- **The signs of two functions with the same zeros.** Let `g` and `g'` be continuously
differentiable near `a` with derivatives `≠ 0` at `a`, and `g a = 0`. If `g'` vanishes where `g`
vanishes, near `a`, then the signs of `g` and `g'` are equal near `a`, or opposite. -/
theorem ContDiffAt.exists_sign_eq_of_zero_iff {g g' : E → ℝ} {a : E} (hg : ContDiffAt ℝ 1 g a)
    (hg' : ContDiffAt ℝ 1 g' a) (h0 : g a = 0) (hz : ∀ᶠ y in 𝓝 a, g y = 0 → g' y = 0)
    (hd : fderiv ℝ g a ≠ 0) (hd' : fderiv ℝ g' a ≠ 0) :
    ∃ σ : ℤˣ, ∀ᶠ y in 𝓝 a, Real.sign (g' y) = ((σ : ℤ) : ℝ) * Real.sign (g y) := by
  obtain ⟨v, hv, hv'⟩ : ∃ v, 0 < fderiv ℝ g a v ∧ fderiv ℝ g' a v ≠ 0 := by
    obtain ⟨v₁, h1⟩ : ∃ v, fderiv ℝ g a v ≠ 0 := by
      by_contra! h
      exact hd (ContinuousLinearMap.ext h)
    obtain ⟨v₂, h2⟩ : ∃ v, fderiv ℝ g' a v ≠ 0 := by
      by_contra! h
      exact hd' (ContinuousLinearMap.ext h)
    have key : ∃ v, fderiv ℝ g a v ≠ 0 ∧ fderiv ℝ g' a v ≠ 0 := by
      by_cases h3 : fderiv ℝ g' a v₁ = 0
      · by_cases h4 : fderiv ℝ g a v₂ = 0
        · exact ⟨v₁ + v₂, by simpa [h4] using h1, by simpa [h3] using h2⟩
        · exact ⟨v₂, h4, h2⟩
      · exact ⟨v₁, h1, h3⟩
    obtain ⟨v, h3, h4⟩ := key
    rcases lt_or_gt_of_ne h3 with h5 | h5
    · exact ⟨-v, by simpa using h5, by simpa using h4⟩
    · exact ⟨v, h5, h4⟩
  rcases lt_or_gt_of_ne hv' with h5 | h5
  · have h6 : fderiv ℝ (fun y => -g' y) a v = -(fderiv ℝ g' a v) := by
      rw [fderiv_fun_neg]
      rfl
    refine ⟨-1, (sign_eq_of_pos hg hg'.neg h0 (hz.mono fun y hy h => ?_) hv ?_).mono fun y hy => ?_⟩
    · rw [hy h, neg_zero]
    · change 0 < fderiv ℝ (fun y => -g' y) a v
      rw [h6]
      linarith
    · rw [Real.sign_neg] at hy
      rw [← hy]
      push_cast
      ring
  · refine ⟨1, (sign_eq_of_pos hg hg' h0 hz hv h5).mono fun y hy => ?_⟩
    rw [hy]
    simp
