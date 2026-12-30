/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Mollification

`β.mollify μ u` is the convolution of a function `u` with values in a normed space and the bump
function `β`, normed so that its integral is 1. It is Mathlib's convolution by definition, so the
theorems of `Mathlib.Analysis.Calculus.BumpFunction.Convolution` apply to it.

## Main statements

* `ContDiffBump.contDiff_mollify`: the mollification of a locally integrable function is smooth.
* `ContDiffBump.fderiv_mollify_apply`: its derivative is the convolution with the derivative of the
  bump function.
* `LipschitzWith.mollify`, `LipschitzWith.dist_mollify_le`: mollification keeps the Lipschitz
  constant, and moves a Lipschitz function by at most the constant times the radius.
* `LipschitzWith.fderiv_mollify_apply`: for a Lipschitz function the derivative of the mollification
  is the mollification of the derivative.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Convolution NNReal

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The reflected and translated function `s ↦ f (x - s)` has the derivative `-df (x - s)`. -/
theorem fderiv_comp_const_sub {f : E → G} (hf : Differentiable ℝ f) (x t : E) :
    fderiv ℝ (fun s => f (x - s)) t = -fderiv ℝ f (x - t) := by
  have h := (hf (x - t)).hasFDerivAt.comp t ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))
  have h2 := h.fderiv
  change fderiv ℝ (f ∘ HSub.hSub x) t = _
  rw [h2]
  ext v
  simp

namespace ContDiffBump

/-- The mollification of a function `u` with values in a normed space: the convolution of `u` with
the bump function `β`, normed so that its integral is 1. -/
noncomputable def mollify [HasContDiffBump E] [MeasurableSpace E] (β : ContDiffBump (0 : E))
    (μ : Measure E) (u : E → G) : E → G :=
  β.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u

variable [FiniteDimensional ℝ E] [MeasurableSpace E] (β : ContDiffBump (0 : E)) {μ : Measure E}
  {u v : E → G}

theorem mollify_apply (u : E → G) (x : E) :
    β.mollify μ u x = ∫ t, β.normed μ t • u (x - t) ∂μ := rfl

theorem mollify_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 G] [SMulCommClass ℝ 𝕜 G] (c : 𝕜)
    (u : E → G) : β.mollify μ (c • u) = c • β.mollify μ u := by
  funext x
  simp only [mollify_apply, Pi.smul_apply, smul_comm _ c]
  exact integral_smul c _

variable [BorelSpace E]

theorem mollify_apply' [μ.IsAddHaarMeasure] (u : E → G) (x : E) :
    β.mollify μ u x = ∫ t, β.normed μ (x - t) • u t ∂μ := by
  rw [mollify_apply, ← integral_sub_left_eq_self _ μ x]
  simp only [sub_sub_cancel]

theorem integrable_mollify [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (hu : Continuous u) (x : E) : Integrable (fun t => β.normed μ t • u (x - t)) μ :=
  (β.continuous_normed.smul
    (hu.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      β.hasCompactSupport_normed.smul_right

variable [μ.IsAddHaarMeasure]

theorem mollify_add (hu : LocallyIntegrable u μ) (hv : LocallyIntegrable v μ) :
    β.mollify μ (u + v) = β.mollify μ u + β.mollify μ v := by
  have h : ∀ {w : E → G}, LocallyIntegrable w μ →
      ConvolutionExists (β.normed μ) w (ContinuousLinearMap.lsmul ℝ ℝ) μ := fun hw =>
    β.hasCompactSupport_normed.convolutionExists_left _ β.continuous_normed hw
  exact (h hu).distrib_add (h hv)

theorem mollify_sub (hu : LocallyIntegrable u μ) (hv : LocallyIntegrable v μ) :
    β.mollify μ (u - v) = β.mollify μ u - β.mollify μ v := by
  have h := β.mollify_add (hu.sub hv) hv
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem mollify_congr_ae (h : u =ᵐ[μ] v) : β.mollify μ u = β.mollify μ v :=
  convolution_congr _ EventuallyEq.rfl h

/-- The mollification of a locally integrable function is smooth. -/
theorem contDiff_mollify (hu : LocallyIntegrable u μ) : ContDiff ℝ ∞ (β.mollify μ u) :=
  β.hasCompactSupport_normed.contDiff_convolution_left _ β.contDiff_normed hu

theorem fderiv_mollify_apply (hu : LocallyIntegrable u μ) (x w : E) :
    fderiv ℝ (β.mollify μ u) x w = ∫ t, fderiv ℝ (β.normed μ) (x - t) w • u t ∂μ := by
  have hβ : ContDiff ℝ 1 (β.normed μ) := β.contDiff_normed
  rw [mollify, ← convolution_flip,
    (β.hasCompactSupport_normed.hasFDerivAt_convolution_right _ hu hβ x).fderiv,
    convolution_precompR_apply _ hu (β.hasCompactSupport_normed.fderiv ℝ)
      (hβ.continuous_fderiv one_ne_zero)]
  simp [convolution_def]

theorem tsupport_mollify_subset (u : E → G) :
    tsupport (β.mollify μ u) ⊆ cthickening β.rOut (tsupport u) := by
  refine closure_minimal (fun x hx => ?_) isClosed_cthickening
  obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset _ hx
  rw [β.support_normed_eq] at ha
  refine mem_cthickening_of_dist_le (a + b) b _ _ (subset_tsupport _ hb) ?_
  simpa [dist_eq_norm] using (mem_ball_zero_iff.1 ha).le

theorem hasCompactSupport_mollify (hu : HasCompactSupport u) :
    HasCompactSupport (β.mollify μ u) :=
  have := FiniteDimensional.proper_real E
  hu.isCompact.cthickening.of_isClosed_subset (isClosed_tsupport _) (β.tsupport_mollify_subset u)

end ContDiffBump

namespace LipschitzWith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {C : ℝ≥0}

/-- Mollification does not enlarge the Lipschitz constant. -/
theorem mollify {u : E → G} (hu : LipschitzWith C u) (β : ContDiffBump (0 : E)) :
    LipschitzWith C (β.mollify μ u) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, β.mollify_apply, β.mollify_apply,
    ← integral_sub (β.integrable_mollify hu.continuous x) (β.integrable_mollify hu.continuous y)]
  have hb : ∀ t, ‖β.normed μ t • u (x - t) - β.normed μ t • u (y - t)‖ ≤
      β.normed μ t * (C * dist x y) := by
    intro t
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (β.nonneg_normed t)]
    refine mul_le_mul_of_nonneg_left ?_ (β.nonneg_normed t)
    have := hu.dist_le_mul (x - t) (y - t)
    rwa [dist_sub_right, dist_eq_norm] at this
  refine (norm_integral_le_of_norm_le (β.integrable_normed.mul_const _)
    (Eventually.of_forall hb)).trans ?_
  rw [integral_mul_const, β.integral_normed, one_mul]

theorem dist_mollify_le [CompleteSpace G] {u : E → G} (hu : LipschitzWith C u)
    (β : ContDiffBump (0 : E)) (x : E) : dist (β.mollify μ u x) (u x) ≤ C * β.rOut := by
  refine ContDiffBump.dist_normed_convolution_le hu.continuous.aestronglyMeasurable fun y hy => ?_
  exact (hu.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (mem_ball.1 hy).le C.2)

/-- For a Lipschitz function the directional derivative of the mollification is the mollification of
the directional derivative, which exists almost everywhere by Rademacher's theorem. -/
theorem fderiv_mollify_apply {φ : E → ℝ} (hφ : LipschitzWith C φ) (β : ContDiffBump (0 : E))
    (x v : E) :
    fderiv ℝ (β.mollify μ φ) x v = β.mollify μ (fun y => lineDeriv ℝ φ y v) x := by
  have hadd : ∀ (f : E → ℝ) (w : E),
      β.mollify μ f (x + w) = ∫ y, f (y + w) * β.normed μ (x - y) ∂μ := by
    intro f w
    rw [β.mollify_apply, ← integral_sub_left_eq_self _ μ x]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change β.normed μ (x - y) * f (x + w - (x - y)) = f (y + w) * β.normed μ (x - y)
    rw [mul_comm, show x + w - (x - y) = y + w by abel]
  have hg : Integrable (fun y => β.normed μ (x - y)) μ := β.integrable_normed.comp_sub_left x
  have h1 := LipschitzWith.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul hφ hg v
  have hint : ∀ w : E, Integrable (fun y => φ (y + w) * β.normed μ (x - y)) μ := fun w =>
    Continuous.integrable_of_hasCompactSupport
      ((hφ.continuous.comp (continuous_id.add continuous_const)).mul
        (β.continuous_normed.comp (continuous_const.sub continuous_id)))
      (HasCompactSupport.mul_left
        (β.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)))
  have h2 : ∀ s : ℝ, ∫ y, (s⁻¹ • (φ (y + s • v) - φ y)) * β.normed μ (x - y) ∂μ =
      s⁻¹ • (β.mollify μ φ (x + s • v) - β.mollify μ φ x) := by
    intro s
    have h0 := hadd φ 0
    have hi0 := hint 0
    simp only [add_zero] at h0 hi0
    rw [hadd, h0, ← integral_sub (hint _) hi0, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    ring
  simp_rw [h2] at h1
  have h3 : HasLineDerivAt ℝ (β.mollify μ φ) (fderiv ℝ (β.mollify μ φ) x v) x v :=
    ((β.contDiff_mollify hφ.continuous.locallyIntegrable).differentiable (by simp)
      x).hasFDerivAt.hasLineDerivAt v
  rw [tendsto_nhds_unique h3.tendsto_slope_zero_right h1]
  have h4 := hadd (fun y => lineDeriv ℝ φ y v) 0
  simp only [add_zero] at h4
  exact h4.symm

end LipschitzWith
