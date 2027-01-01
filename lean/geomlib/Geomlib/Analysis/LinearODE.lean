/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Linear differential equations have solutions on the whole interval

The theorem of Picard and Lindelöf gives a solution on a short interval. For the linear equation
`z' = A(t) z` with continuous coefficients on `[0, 1]` the solution exists on `[0, 1]`: the right
side is replaced by a bounded one, which does not change the equation in a large ball, and
Grönwall's inequality shows that the solution stays in this ball.

## Main statement

* `exists_hasDerivWithinAt_eq_sum_mul`.
-/

open Set Metric
open scoped NNReal

/-- The truncation of a real number to `[-R, R]`. -/
private noncomputable def clip (R x : ℝ) : ℝ := max (-R) (min R x)

private theorem abs_clip_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clip R x| ≤ |x| := by
  unfold clip
  rw [abs_le]
  constructor
  · rcases le_total R x with h | h
    · rw [min_eq_left h]
      exact (neg_nonpos.2 (abs_nonneg x)).trans (hR.trans (le_max_right _ _))
    · rw [min_eq_right h]
      exact (neg_abs_le x).trans (le_max_right _ _)
  · exact max_le ((neg_nonpos.2 hR).trans (abs_nonneg x)) ((min_le_right _ _).trans (le_abs_self x))

private theorem abs_clip_le' {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clip R x| ≤ R :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_eq {R x : ℝ} (h : |x| ≤ R) : clip R x = x := by
  unfold clip
  rw [min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

private theorem abs_clip_sub_le (R x y : ℝ) : |clip R x - clip R y| ≤ |x - y| := by
  refine (abs_max_sub_max_le_max (-R) (min R x) (-R) (min R y)).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max R x R y).trans (max_le (by simp) le_rfl)

/-- **Linear differential equations**: for continuous functions `A i j` on `[0, 1]` the system
`zᵢ' = ∑ⱼ Aᵢⱼ(t) zⱼ` has a solution on `[0, 1]` for every initial value. -/
theorem exists_hasDerivWithinAt_eq_sum_mul {ι : Type*} [Fintype ι] {A : ℝ → ι → ι → ℝ}
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 1)) (z₀ : ι → ℝ) :
    ∃ z : ℝ → ι → ℝ, z 0 = z₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      HasDerivWithinAt (fun t => z t i) (∑ j, A t i j * z t j) (Icc 0 1) t := by
  -- a bound for the coefficients
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∑ j, |A t i j| ≤ K := by
    have h1 : ∀ i, ∃ K, ∀ t ∈ Icc (0 : ℝ) 1, ‖∑ j, |A t i j|‖ ≤ K := fun i =>
      isCompact_Icc.exists_bound_of_continuousOn
        (continuousOn_finsetSum _ fun j _ => (hA i j).abs)
    choose K hK using h1
    refine ⟨∑ i, |K i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun t ht i => ?_⟩
    exact ((le_abs_self _).trans (hK i t ht)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |K i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
  set R : ℝ := ‖z₀‖ * Real.exp K with hR
  have hR0 : 0 ≤ R := by positivity
  let F : ℝ → (ι → ℝ) → ι → ℝ := fun t y i => ∑ j, A t i j * clip R (y j)
  have hF1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y (C : ℝ), 0 ≤ C → (∀ j, |clip R (y j)| ≤ C) →
      ‖F t y‖ ≤ K * C := by
    intro t ht y C hC h
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    calc ‖F t y i‖ ≤ ∑ j, |A t i j| * C := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
      _ ≤ K * C := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hK t ht i) hC
  have hPL : IsPicardLindelof F (tmin := 0) (tmax := 1) ⟨0, by simp⟩ z₀ ⟨K * R, by positivity⟩ 0
      ⟨K * R, by positivity⟩ ⟨K, hK0⟩ := by
    refine ⟨fun t ht => LipschitzWith.lipschitzOnWith ?_, fun y _ => ?_, fun t ht y _ => ?_, ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun y y' => ?_
      rw [dist_eq_norm, dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (norm_nonneg _))).2 fun i => ?_
      have h1 : (F t y - F t y') i = ∑ j, A t i j * (clip R (y j) - clip R (y' j)) := by
        simp only [F, Pi.sub_apply, ← Finset.sum_sub_distrib, mul_sub]
      rw [h1]
      calc ‖∑ j, A t i j * (clip R (y j) - clip R (y' j))‖ ≤ ∑ j, |A t i j| * ‖y - y'‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul_of_nonneg_left ((abs_clip_sub_le R _ _).trans ?_) (abs_nonneg _)
            exact norm_le_pi_norm (y - y') j
        _ ≤ K * ‖y - y'‖ := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hK t ht i) (norm_nonneg _)
    · exact continuousOn_pi.2 fun i => continuousOn_finsetSum _ fun j _ =>
        (hA i j).mul continuousOn_const
    · exact hF1 t ht y R hR0 fun j => abs_clip_le' hR0 _
    · simp
  obtain ⟨z, hz0, hz⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hz0' : z 0 = z₀ := hz0
  -- Grönwall: the solution stays in the ball
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖z t‖ ≤ R := by
    intro t ht
    have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := z) (f' := fun t => F t (z t))
      (δ := ‖z₀‖) (K := K) (ε := 0) (a := 0) (b := 1)
      (fun t ht => (hz t ht).continuousWithinAt)
      (fun t ht => ((hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))) (by rw [hz0'])
      (fun t ht => by
        rw [add_zero]
        exact hF1 t (Ico_subset_Icc_self ht) _ _ (norm_nonneg _) fun j =>
          (abs_clip_le hR0 _).trans (norm_le_pi_norm (z t) j)) t ht
    rw [gronwallBound_ε0, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    exact mul_le_of_le_one_right hK0 ht.2
  refine ⟨z, hz0', fun t ht i => ?_⟩
  have h1 := hasDerivWithinAt_pi.1 (hz t ht) i
  refine h1.congr_deriv (Finset.sum_congr rfl fun j _ => ?_)
  rw [clip_eq ((norm_le_pi_norm (z t) j).trans (hb t ht))]
