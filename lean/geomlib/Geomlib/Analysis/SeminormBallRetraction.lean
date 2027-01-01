/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.ConvexRetraction
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# The nearest point of the unit ball of a second norm

Let `p` be a continuous seminorm on a real Hilbert space `E`. The nearest-point map to `{p ≤ 1}`,
for the distance of `E`, is odd and maps the points with `p x ≥ 1` to `{p = 1}`.

## Main results

* `Seminorm.exists_retraction`.
-/

open Set Metric
open scoped InnerProductSpace

/-- **The nearest-point map to the unit ball of a seminorm.** It does not increase distances, it is
odd, and it maps the points outside of the open unit ball to the unit sphere. A point `k` of the
ball is the nearest point of `x` if `x - k` is an outer normal at `k`. -/
theorem Seminorm.exists_retraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (p : Seminorm ℝ E) (hp : Continuous p) : ∃ P : E → E,
      LipschitzWith 1 P ∧ (∀ x, p (P x) ≤ 1) ∧ (∀ x, p x ≤ 1 → P x = x) ∧
      (∀ x k, p k ≤ 1 → ‖x - P x‖ ≤ ‖x - k‖) ∧
      (∀ x k, p k ≤ 1 → (∀ w, p w ≤ 1 → ⟪x - k, w - k⟫_ℝ ≤ 0) → P x = k) ∧
      (∀ x, P (-x) = -P x) ∧ ∀ x, 1 ≤ p x → p (P x) = 1 := by
  set K : Set E := {x | p x ≤ 1} with hK
  have hc : Convex ℝ K := by
    have h := p.convexOn.convex_le 1
    simpa [hK] using h
  have hcl : IsClosed K := isClosed_le hp continuous_const
  have h0 : K.Nonempty := ⟨0, by simp [hK]⟩
  obtain ⟨P, h1, h2, h3, h4⟩ := hc.exists_lipschitz_retraction hcl h0
  have h5 : ∀ x k, p k ≤ 1 → ‖x - P x‖ ≤ ‖x - k‖ := fun x k hk => by
    rw [h4, ← dist_eq_norm]
    exact infDist_le_dist_of_mem hk
  have h6 : ∀ x w, p w ≤ 1 → ⟪x - P x, w - P x⟫_ℝ ≤ 0 := fun x w hw => by
    refine (norm_eq_iInf_iff_real_inner_le_zero hc (h2 x)).1 ?_ w hw
    rw [h4, infDist_eq_iInf]
    simp only [dist_eq_norm]
  have h7 : ∀ x k, p k ≤ 1 → (∀ w, p w ≤ 1 → ⟪x - k, w - k⟫_ℝ ≤ 0) → P x = k := by
    intro x k hk h
    have e1 := h6 x k hk
    have e2 := h (P x) (h2 x)
    have e3 : ⟪P x - k, P x - k⟫_ℝ = ⟪x - P x, k - P x⟫_ℝ + ⟪x - k, P x - k⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    have e4 : ⟪P x - k, P x - k⟫_ℝ = 0 := le_antisymm (by linarith) real_inner_self_nonneg
    exact sub_eq_zero.1 (inner_self_eq_zero.1 e4)
  refine ⟨P, h1, h2, h3, h5, h7, fun x => ?_, fun x hx => ?_⟩
  · refine h7 _ _ (by rw [map_neg_eq_map]; exact h2 x) fun w hw => ?_
    have := h6 x (-w) (by rwa [map_neg_eq_map])
    rw [← inner_neg_neg]
    rwa [show -(-x - -P x) = x - P x by abel, show -(w - -P x) = -w - P x by abel]
  · refine le_antisymm (h2 x) (le_of_not_gt fun h => ?_)
    -- a point nearer to `x`
    have e0 : 0 ≤ p (x - P x) := apply_nonneg p _
    set s := (1 - p (P x)) / (p (x - P x) + 1) with hs
    have hs0 : 0 < s := div_pos (by linarith) (by linarith)
    have e1 : p (P x + s • (x - P x)) ≤ 1 := by
      refine (map_add_le_add p _ _).trans ?_
      rw [map_smul_eq_mul, Real.norm_of_nonneg hs0.le]
      have : s * (p (x - P x) + 1) = 1 - p (P x) := div_mul_cancel₀ _ (by linarith)
      linarith
    have e2 := h6 x _ e1
    rw [add_sub_cancel_left, inner_smul_right] at e2
    have e3 : ⟪x - P x, x - P x⟫_ℝ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right e2 hs0) real_inner_self_nonneg
    have e4 : x = P x := sub_eq_zero.1 (inner_self_eq_zero.1 e3)
    rw [← e4] at h
    exact absurd hx (not_le.2 h)
