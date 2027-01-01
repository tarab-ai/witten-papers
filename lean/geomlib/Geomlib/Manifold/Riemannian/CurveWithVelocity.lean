/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Geodesic

/-!
# Smooth curves with a given velocity

Context (true and complete): pure mathematics, differential geometry. Nothing here concerns
cryptography or security.

## Main statements

* `exists_contMDiff_velocity_eq`: every tangent vector of a manifold without boundary is the
  velocity of a smooth curve `ℝ → M`.
-/

open Set Metric Manifold
open scoped Manifold ContDiff

/-- A smooth curve in a vector space that stays near `y` and has the velocity `w` at `y`. -/
theorem exists_contDiff_curve_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y w : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : ℝ → E, ContDiff ℝ ∞ ℓ ∧ (∀ t, ℓ t ∈ ball y ε) ∧ ℓ 0 = y ∧ HasDerivAt ℓ w 0 := by
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, δ * ‖w‖ < ε := by
    refine ⟨ε / (‖w‖ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg w]
  refine ⟨fun t => y + (δ * Real.sin (t / δ)) • w, by fun_prop, fun t => ?_, by simp, ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos hδ]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hδε
    exact mul_le_of_le_one_right hδ.le (Real.abs_sin_le_one _)
  · have h5 : HasDerivAt (fun t : ℝ => δ * Real.sin (t / δ)) 1 0 := by
      have h6 : HasDerivAt (fun t : ℝ => δ * Real.sin (t / δ))
          (δ * (Real.cos (0 / δ) * (1 / δ))) 0 :=
        (((hasDerivAt_id' (0 : ℝ)).div_const δ).sin).const_mul δ
      rwa [zero_div, Real.cos_zero, one_mul, mul_one_div_cancel hδ.ne'] at h6
    simpa using (h5.smul_const w).const_add y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Every tangent vector is the velocity of a smooth curve** that is defined on `ℝ`. -/
theorem exists_contMDiff_velocity_eq (x : M) (u : TangentSpace I x) :
    ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ c 0 = x ∧
      (show E from velocity I c 0) = (show E from u) := by
  obtain ⟨w, hw⟩ : ∃ w : E, w = (show E from u) := ⟨_, rfl⟩
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := I) x)
    (extChartAt I x x) (mem_extChartAt_target x)
  obtain ⟨ℓ, h1, h2, h3, h4⟩ := exists_contDiff_curve_mem_ball (extChartAt I x x) w hε
  have h5 : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => (extChartAt I x).symm (ℓ t) :=
    contMDiffOn_univ.1 ((contMDiffOn_extChartAt_symm (n := ∞) x).comp h1.contMDiff.contMDiffOn
      fun t _ => hεt (h2 t))
  refine ⟨_, h5, by rw [h3]; exact extChartAt_to_inv x, ?_⟩
  have h6 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm (ℓ 0) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) (hεt (h2 0))
    rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have h7 := (h6.hasMFDerivAt.comp (0 : ℝ) h4.hasFDerivAt.hasMFDerivAt).mfderiv
  refine (congrArg (fun L : ℝ →L[ℝ] E => L 1) h7).trans ?_
  have h8 := mfderivWithin_range_extChartAt_symm (I := I) (x := x)
  rw [I.range_eq_univ, mfderivWithin_univ] at h8
  rw [h3]
  refine (congrArg (fun L : E →L[ℝ] E => L ((1 : ℝ) • w)) h8).trans ?_
  exact (one_smul ℝ w).trans hw
