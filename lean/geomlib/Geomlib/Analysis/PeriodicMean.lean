/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The mean of a derivative of a periodic function

Let `b` be a basis of a two-dimensional real space `E` and `f : E → F` a function of class `C¹` with
the periods `b 0` and `b 1`. Then the mean of every directional derivative of `f` over the cell
`{s • b 0 + s' • b 1 : 0 ≤ s, s' ≤ 1}` is zero. The mean is written as an iterated integral, so no
measure on `E` is needed.

## Main statement

* `integral_integral_fderiv_eq_zero_of_periodic`
-/

open MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- The derivative of a `C¹` function along a line, integrated over one period, is zero. -/
theorem integral_fderiv_eq_zero_of_periodic {f : E → F} (hf : ContDiff ℝ 1 f) {w : E}
    (h : ∀ x, f (x + w) = f x) (x : E) : ∫ s in (0 : ℝ)..1, fderiv ℝ f (x + s • w) w = 0 := by
  have h1 (s : ℝ) : HasDerivAt (fun s : ℝ => f (x + s • w)) (fderiv ℝ f (x + s • w) w) s := by
    have h2 : HasDerivAt (fun s : ℝ => x + s • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add x
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h2
  have h3 : Continuous fun s : ℝ => fderiv ℝ f (x + s • w) w :=
    ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
    (h3.intervalIntegrable 0 1), one_smul, zero_smul, add_zero, h, sub_self]

/-- **The mean of a derivative of a periodic function is zero.** Let `f` be of class `C¹`, with the
periods `b 0` and `b 1`. Then the integral of a directional derivative of `f` over the cell of the
lattice is zero. -/
theorem integral_integral_fderiv_eq_zero_of_periodic (b : Module.Basis (Fin 2) ℝ E) {f : E → F}
    (hf : ContDiff ℝ 1 f) (h : ∀ k x, f (x + b k) = f x) (w : E) :
    ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, fderiv ℝ f (s • b 0 + s' • b 1) w = 0 := by
  have hc (w : E) : Continuous fun p : ℝ × ℝ => fderiv ℝ f (p.1 • b 0 + p.2 • b 1) w :=
    ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  -- the direction `b 1`: the inner integral is zero
  have h1 : ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, fderiv ℝ f (s • b 0 + s' • b 1) (b 1) = 0 := by
    simp [integral_fderiv_eq_zero_of_periodic hf (h 1)]
  -- the direction `b 0`: the same after an exchange of the integrals
  have h0 : ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, fderiv ℝ f (s • b 0 + s' • b 1) (b 0) = 0 := by
    have h2 : Integrable (Function.uncurry fun s s' : ℝ => fderiv ℝ f (s • b 0 + s' • b 1) (b 0))
        ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) := by
      rw [Measure.prod_restrict]
      exact ((hc (b 0)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [integral_integral_swap h2]
    simp_rw [← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    simp [add_comm, integral_fderiv_eq_zero_of_periodic hf (h 0)]
  have hw : w = b.repr w 0 • b 0 + b.repr w 1 • b 1 := by
    rw [← Fin.sum_univ_two (fun k => b.repr w k • b k), b.sum_repr]
  have hi (c : ℝ) (w : E) (s : ℝ) :
      IntervalIntegrable (fun s' => c • fderiv ℝ f (s • b 0 + s' • b 1) w) volume 0 1 :=
    (((hc w).comp (by fun_prop : Continuous fun s' : ℝ => (s, s'))).const_smul
      c).intervalIntegrable 0 1
  have ho (c : ℝ) (w : E) : IntervalIntegrable
      (fun s => c • ∫ s' in (0 : ℝ)..1, fderiv ℝ f (s • b 0 + s' • b 1) w) volume 0 1 :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hc w) 0
      1).const_smul c).intervalIntegrable 0 1
  have hw' (x : E) : fderiv ℝ f x w =
      b.repr w 0 • fderiv ℝ f x (b 0) + b.repr w 1 • fderiv ℝ f x (b 1) := by
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
  have h3 (s : ℝ) : ∫ s' in (0 : ℝ)..1, fderiv ℝ f (s • b 0 + s' • b 1) w =
      b.repr w 0 • (∫ s' in (0 : ℝ)..1, fderiv ℝ f (s • b 0 + s' • b 1) (b 0)) +
        b.repr w 1 • ∫ s' in (0 : ℝ)..1, fderiv ℝ f (s • b 0 + s' • b 1) (b 1) := by
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_add (hi _ _ _) (hi _ _ _)]
    exact intervalIntegral.integral_congr fun s' _ => hw' _
  rw [intervalIntegral.integral_congr fun s _ => h3 s,
    intervalIntegral.integral_add (ho _ _) (ho _ _),
    intervalIntegral.integral_smul, intervalIntegral.integral_smul, h0, h1, smul_zero, smul_zero,
    add_zero]

/-- An example: the function `sin (2 π x) cos (2 π y)` on `ℝ × ℝ` with the lattice `ℤ × ℤ`, and the
derivative in the direction `(1, 1)`. -/
example : ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1,
    fderiv ℝ (fun p : ℝ × ℝ => Real.sin (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2))
      (s • Module.Basis.finTwoProd ℝ 0 + s' • Module.Basis.finTwoProd ℝ 1) (1, 1) = 0 :=
  integral_integral_fderiv_eq_zero_of_periodic _ (by fun_prop) (fun k p => by
    fin_cases k <;> simp [mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]) _
