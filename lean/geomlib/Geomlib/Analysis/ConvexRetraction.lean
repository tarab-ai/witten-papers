/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The nearest point of a closed convex set

In a complete real inner product space the map to the nearest point of a nonempty closed convex set
is a retraction with Lipschitz constant `1`.

## Main results

* `Convex.exists_lipschitz_retraction`.
-/

open Set Metric
open scoped InnerProductSpace

/-- **Nearest point retraction.** A nonempty closed convex set `K` in a complete real inner product
space has a retraction `P` which is Lipschitz with the constant `1`, and `P x` is a point of `K`
nearest to `x`. -/
theorem Convex.exists_lipschitz_retraction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Set E} (hK : Convex ℝ K) (hc : IsClosed K)
    (hn : K.Nonempty) : ∃ P : E → E, LipschitzWith 1 P ∧ (∀ x, P x ∈ K) ∧ (∀ x ∈ K, P x = x) ∧
      ∀ x, ‖x - P x‖ = infDist x K := by
  choose P hP hP' using exists_norm_eq_iInf_of_complete_convex hn hc.isComplete hK
  have hinf : ∀ x, ‖x - P x‖ = infDist x K := fun x => by
    rw [hP' x, infDist_eq_iInf]
    simp only [dist_eq_norm]
  have hvar : ∀ x, ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0 := fun x =>
    (norm_eq_iInf_iff_real_inner_le_zero hK (hP x)).1 (hP' x)
  refine ⟨P, LipschitzWith.of_dist_le_mul fun x y => ?_, hP, fun x hx => ?_, hinf⟩
  · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h1 := hvar x (P y) (hP y)
    have h2 := hvar y (P x) (hP x)
    have h3 : ‖P x - P y‖ ^ 2 ≤ ⟪x - y, P x - P y⟫_ℝ := by
      have h4 : ⟪x - y, P x - P y⟫_ℝ - ‖P x - P y‖ ^ 2 =
          -(⟪x - P x, P y - P x⟫_ℝ + ⟪y - P y, P x - P y⟫_ℝ) := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right]
        ring
      linarith
    have h5 := h3.trans (real_inner_le_norm _ _)
    rcases (norm_nonneg (P x - P y)).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg _
    · rw [sq] at h5
      exact le_of_mul_le_mul_right h5 h
  · have h1 := hinf x
    rw [infDist_zero_of_mem hx, norm_eq_zero, sub_eq_zero] at h1
    exact h1.symm

/-- The nearest point retraction to the half line `[1, ∞)` maps `-2` to `1`. -/
example : ∃ P : ℝ → ℝ, LipschitzWith 1 P ∧ (∀ x ∈ Ici (1 : ℝ), P x = x) ∧ P (-2) = 1 := by
  obtain ⟨P, h1, h2, h3, h4⟩ :=
    (convex_Ici (1 : ℝ)).exists_lipschitz_retraction isClosed_Ici nonempty_Ici
  refine ⟨P, h1, h3, le_antisymm ?_ (h2 (-2))⟩
  have h5 : ‖-2 - P (-2)‖ ≤ dist (-2 : ℝ) 1 :=
    (h4 (-2)).trans_le (infDist_le_dist_of_mem self_mem_Ici)
  rw [Real.dist_eq, Real.norm_eq_abs] at h5
  have h6 := (abs_le.1 h5).1
  norm_num at h6
  linarith
