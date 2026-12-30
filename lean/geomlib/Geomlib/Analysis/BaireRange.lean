/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Bounded operators whose range is not meagre

A bounded operator between Banach spaces is onto, or its range is meagre. This is the open mapping
theorem in the form in which Baire's theorem gives it. So, if countably many bounded operators have
ranges that together cover a Banach space, then one of them is onto.

## Main statements

* `ContinuousLinearMap.surjective_of_not_isMeagre_range`
* `ContinuousLinearMap.exists_surjective_of_iUnion_range`

## References

* W. Rudin, *Functional Analysis*, Theorem 2.11.
-/

open Function Metric Set Filter
open scoped Topology

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If every `y` can be approximated by the image of a vector of norm at most `C * ‖y‖` with an
error of at most `‖y‖ / 2`, then the bounded operator is onto. -/
theorem surjective_of_forall_exists_norm_sub_le [CompleteSpace E] (f : E →L[𝕜] F) {C : ℝ}
    (h : ∀ y, ∃ x, ‖y - f x‖ ≤ 1 / 2 * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖) : Surjective f := by
  choose g hg hg' using h
  intro y
  -- the remainders of the successive approximations
  set r : ℕ → F := fun n => (fun z => z - f (g z))^[n] y with hr
  have hr1 (n : ℕ) : r (n + 1) = r n - f (g (r n)) := iterate_succ_apply' _ _ _
  have hr2 (n : ℕ) : ‖r n‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    induction n with
    | zero => simp [hr]
    | succ n ih =>
      rw [hr1, pow_succ', mul_assoc]
      exact (hg _).trans (by gcongr)
  have hr3 : Tendsto r atTop (𝓝 0) := by
    refine squeeze_zero_norm hr2 ?_
    rw [← zero_mul ‖y‖]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  have hs : Summable fun n => g (r n) := by
    refine Summable.of_norm_bounded (g := fun n => (1 / 2 : ℝ) ^ n * (|C| * ‖y‖))
      (summable_geometric_two.mul_right _) fun n => (hg' _).trans ?_
    calc C * ‖r n‖ ≤ |C| * ((1 / 2) ^ n * ‖y‖) :=
          mul_le_mul (le_abs_self C) (hr2 n) (norm_nonneg _) (abs_nonneg C)
      _ = _ := by ring
  refine ⟨∑' n, g (r n), tendsto_nhds_unique
    ((f.continuous.tendsto _).comp hs.hasSum.tendsto_sum_nat) ?_⟩
  have h1 (n : ℕ) : f (∑ i ∈ Finset.range n, g (r i)) = y - r n := by
    induction n with
    | zero => simp [hr]
    | succ n ih => rw [Finset.sum_range_succ, map_add, ih, hr1]; abel
  simpa only [comp_def, h1, sub_zero] using hr3.const_sub y

/-- If the closure of the image of a ball has an interior point, the bounded operator is onto. -/
theorem surjective_of_nonempty_interior_closure [CompleteSpace E] (f : E →L[𝕜] F) {R : ℝ}
    (h : (interior (closure (f '' ball 0 R))).Nonempty) : Surjective f := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨ε, hε, H⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ha)
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  refine f.surjective_of_forall_exists_norm_sub_le (C := (ε / 2)⁻¹ * ‖c‖ * (R + R)) fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, by simp⟩
  obtain ⟨d, hd, hd1, -, hd2⟩ := rescale_to_shell hc (half_pos hε) hy
  have hδ : 0 < ‖d‖ * ‖y‖ / 4 := by positivity
  have h1 : a + d • y ∈ ball a ε := by simpa using hd1.trans (half_lt_self hε)
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, h₁⟩ := Metric.mem_closure_iff.1 (H h1) _ hδ
  obtain ⟨_, ⟨x₂, hx₂, rfl⟩, h₂⟩ := Metric.mem_closure_iff.1 (H (mem_ball_self hε)) _ hδ
  rw [mem_ball_zero_iff] at hx₁ hx₂
  rw [dist_eq_norm] at h₁ h₂
  refine ⟨d⁻¹ • (x₁ - x₂), ?_, ?_⟩
  · have h2 : y - f (d⁻¹ • (x₁ - x₂)) = d⁻¹ • ((a + d • y - f x₁) - (a - f x₂)) := by
      rw [map_smul, map_sub, show a + d • y - f x₁ - (a - f x₂) = d • y - (f x₁ - f x₂) by abel,
        smul_sub d⁻¹ (d • y), inv_smul_smul₀ hd]
    rw [h2, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hd)]
    calc ‖a + d • y - f x₁ - (a - f x₂)‖ ≤ ‖a + d • y - f x₁‖ + ‖a - f x₂‖ := norm_sub_le _ _
      _ ≤ ‖d‖ * ‖y‖ / 4 + ‖d‖ * ‖y‖ / 4 := add_le_add h₁.le h₂.le
      _ = _ := by ring
  · rw [norm_smul, norm_inv]
    calc ‖d‖⁻¹ * ‖x₁ - x₂‖ ≤ ((ε / 2)⁻¹ * ‖c‖ * ‖y‖) * (R + R) :=
          mul_le_mul hd2 ((norm_sub_le _ _).trans (add_le_add hx₁.le hx₂.le)) (norm_nonneg _)
            (by positivity)
      _ = _ := by ring

/-- **Open mapping theorem, the form with category**: a bounded operator from a Banach space whose
range is not meagre is onto. -/
theorem surjective_of_not_isMeagre_range [CompleteSpace E] (f : E →L[𝕜] F)
    (h : ¬IsMeagre (range f)) : Surjective f := by
  by_contra h1
  refine h (IsMeagre.mono (s := ⋃ n : ℕ, closure (f '' ball 0 n)) ?_ (isMeagre_iUnion fun n => ?_))
  swap
  · refine IsNowhereDense.isMeagre ?_
    rw [isClosed_closure.isNowhereDense_iff]
    by_contra h2
    exact h1 (f.surjective_of_nonempty_interior_closure (ne_empty_iff_nonempty.1 h2))
  · rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.2 ⟨n, subset_closure ⟨x, mem_ball_zero_iff.2 hn, rfl⟩⟩

/-- **If the ranges of countably many bounded operators cover a Banach space, one of the operators
is onto.** The operators may have different domains. -/
theorem exists_surjective_of_iUnion_range [CompleteSpace F] {ι : Type*} [Countable ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, CompleteSpace (E i)] (f : ∀ i, E i →L[𝕜] F) (h : ⋃ i, range (f i) = univ) :
    ∃ i, Surjective (f i) := by
  by_contra! h1
  have h2 : IsMeagre (univ : Set F) := by
    rw [← h]
    exact isMeagre_iUnion fun i => by_contra fun h3 =>
      h1 i ((f i).surjective_of_not_isMeagre_range h3)
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty h2

end ContinuousLinearMap
