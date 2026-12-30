/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.Mollify
import Geomlib.Elliptic.Holder.Basic

/-!
# Mollification of Hölder continuous functions

* `ContDiffBump.norm_mollify_le`: mollification does not increase a bound of a function.
* `HolderWith.mollify`: mollification keeps the Hölder constant.
* `HolderWith.norm_mollify_sub_le`: the mollification with a bump function of outer radius `r`
  differs from the function by at most `C r ^ α`.
-/

open MeasureTheory Metric
open scoped NNReal

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure E}
  [μ.IsAddHaarMeasure] {f : E → G} {C α : ℝ≥0}

/-- Mollification does not increase a bound of a function. -/
theorem ContDiffBump.norm_mollify_le (β : ContDiffBump (0 : E)) {A : ℝ} (hA : ∀ x, ‖f x‖ ≤ A)
    (x : E) : ‖β.mollify μ f x‖ ≤ A := by
  rw [β.mollify_apply]
  refine (norm_integral_le_of_norm_le (g := fun t => β.normed μ t * A)
    (β.integrable_normed.mul_const A) (Filter.Eventually.of_forall fun t => ?_)).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg (β.nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (hA _) (β.nonneg_normed t)
  · rw [integral_mul_const, β.integral_normed, one_mul]

namespace HolderWith

/-- Mollification keeps the Hölder constant. -/
theorem mollify (hf : HolderWith C α f) (hα : 0 < α) (β : ContDiffBump (0 : E)) :
    HolderWith C α (β.mollify μ f) := by
  refine holderWith_iff_norm_sub_le.2 fun x y => ?_
  rw [β.mollify_apply, β.mollify_apply, ← integral_sub
    (β.integrable_mollify (hf.continuous hα) x) (β.integrable_mollify (hf.continuous hα) y)]
  refine (norm_integral_le_of_norm_le (g := fun t => β.normed μ t * (C * dist x y ^ (α : ℝ)))
    (β.integrable_normed.mul_const _) (Filter.Eventually.of_forall fun t => ?_)).trans ?_
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (β.nonneg_normed t)]
    refine mul_le_mul_of_nonneg_left ?_ (β.nonneg_normed t)
    simpa using holderWith_iff_norm_sub_le.1 hf (x - t) (y - t)
  · rw [integral_mul_const, β.integral_normed, one_mul]

/-- The difference between a Hölder continuous function and its mollification. -/
theorem norm_mollify_sub_le [CompleteSpace G] (hf : HolderWith C α f) (hα : 0 < α)
    (β : ContDiffBump (0 : E)) (x : E) : ‖β.mollify μ f x - f x‖ ≤ C * β.rOut ^ (α : ℝ) := by
  rw [← dist_eq_norm]
  refine ContDiffBump.dist_normed_convolution_le (hf.continuous hα).aestronglyMeasurable
    fun y hy => ?_
  rw [dist_eq_norm]
  refine (holderWith_iff_norm_sub_le.1 hf y x).trans ?_
  gcongr
  exact (mem_ball.1 hy).le

end HolderWith

/-- For `|x|` on the line, which has the Lipschitz constant `1`, the value of the mollification at
`0` is positive and at most the outer radius `r`; the value of `|x|` at `0` is `0`. -/
example (β : ContDiffBump (0 : ℝ)) : 0 < β.mollify volume (fun x : ℝ => |x|) 0 ∧
    β.mollify volume (fun x : ℝ => |x|) 0 ≤ β.rOut := by
  have h1 : HolderWith 1 1 fun x : ℝ => |x| := by
    refine LipschitzWith.holderWith (LipschitzWith.of_dist_le_mul fun x y => ?_)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    exact abs_abs_sub_abs_le_abs_sub x y
  constructor
  · rw [β.mollify_apply]
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := β.rOut / 2) ?_ ?_
      (fun t => mul_nonneg (β.nonneg_normed t) (abs_nonneg _)) ?_
    · exact β.continuous_normed.smul ((continuous_const.sub continuous_id).abs)
    · exact β.hasCompactSupport_normed.smul_right
    · have h2 : β.rOut / 2 ∈ Function.support (β.normed volume) := by
        rw [β.support_normed_eq, mem_ball_zero_iff, Real.norm_of_nonneg (by linarith [β.rOut_pos])]
        linarith [β.rOut_pos]
      exact mul_ne_zero h2 (by simp [β.rOut_pos.ne'])
  · have h2 := h1.norm_mollify_sub_le (μ := volume) one_pos β 0
    rw [abs_zero, sub_zero, NNReal.coe_one, one_mul, Real.rpow_one] at h2
    exact (le_abs_self _).trans h2
