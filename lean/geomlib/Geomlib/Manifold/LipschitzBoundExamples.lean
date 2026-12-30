/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.Distance
import Geomlib.Manifold.L2.Comparison
import Geomlib.Manifold.LipschitzBound
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Example for the bound of the derivative of a sum

The functions `|x|` and `x - |x|` on the line are Lipschitz and not differentiable at `0`. Their
sum is the identity. So at `0` the derivatives of the two functions are `0` by convention, but the
derivative of the sum is `1`: the rule for the derivative of a sum cannot be used at every point.
The bound `MLocallyLipschitzOn.norm_mvfderiv_add_le` holds at `0` too.
-/

open Set MeasureTheory Bundle
open scoped Manifold NNReal

private theorem not_differentiableAt_sub_abs : ¬DifferentiableAt ℝ (fun x : ℝ => x - |x|) 0 :=
  fun h => not_differentiableAt_abs_zero <| by
    simpa using (differentiableAt_id (𝕜 := ℝ) (x := (0 : ℝ))).sub h

/-- The derivatives of `|x|` and `x - |x|` at `0` are zero, the derivative of the sum is not. -/
example : fderiv ℝ (fun x : ℝ => |x|) 0 = 0 ∧ fderiv ℝ (fun x : ℝ => x - |x|) 0 = 0 ∧
    fderiv ℝ (fun x : ℝ => |x| + (x - |x|)) 0 1 = 1 := by
  refine ⟨fderiv_zero_of_not_differentiableAt not_differentiableAt_abs_zero,
    fderiv_zero_of_not_differentiableAt not_differentiableAt_sub_abs, ?_⟩
  simp

/-- The bound for the sum, at every point of the line. -/
example (x : ℝ) : ‖mvfderiv 𝓘(ℝ, ℝ) (fun x : ℝ => |x| + (x - |x|)) x‖ ≤ (1 : ℝ≥0) + (2 : ℝ≥0) := by
  have h : LipschitzWith 1 fun x : ℝ => |x| := lipschitzWith_one_norm
  have h' : LipschitzWith 2 fun x : ℝ => x - |x| := by
    simpa [one_add_one_eq_two] using LipschitzWith.id.sub h
  have hloc : ∀ {C : ℝ≥0} {f : ℝ → ℝ}, LipschitzWith C f → MLocallyLipschitzOn 𝓘(ℝ, ℝ) univ f :=
    fun hf => (mlocallyLipschitzOn_iff isOpen_univ).2 hf.locallyLipschitz.locallyLipschitzOn
  exact (hloc h).norm_mvfderiv_add_le (hloc h')
    (isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℝ)) isOpen_univ subset_rfl
    (fun x _ => h.norm_mvfderiv_le x) (fun x _ => h'.norm_mvfderiv_le x) (mem_univ x)
