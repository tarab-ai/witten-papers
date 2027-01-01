/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sets that meet each ray in at most one point

## Main statement

* `addHaar_eq_zero_of_forall_smul_notMem`: a measurable set in a vector space of finite dimension
  that meets every ray from `0` in at most one point has measure `0`. For example a sphere round
  `0`, or the boundary of a star-shaped domain that is given by a function of the direction.
-/

open Set Filter Metric MeasureTheory Module
open scoped Topology ENNReal Pointwise

noncomputable section

/-- **A measurable set that meets every ray from `0` in at most one point has measure `0`.** The
sets `c Z`, `½ < c ≤ 1`, are disjoint, and for a bounded `Z` infinitely many of them with measures
that are bounded from below lie in one ball. -/
theorem addHaar_eq_zero_of_forall_smul_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {Z : Set E} (hZ : MeasurableSet Z)
    (h : ∀ w ∈ Z, ∀ c : ℝ, 0 < c → c < 1 → c • w ∉ Z) : μ Z = 0 := by
  have key : ∀ R : ℕ, μ (Z ∩ ball 0 R) = 0 := by
    intro R
    by_contra hne
    set A := Z ∩ ball (0 : E) R with hA
    have hAm : MeasurableSet A := hZ.inter measurableSet_ball
    let c : ℕ → ℝ := fun k => 2⁻¹ + 2⁻¹ * (1 / (k + 1))
    have hc : ∀ k, 2⁻¹ < c k ∧ c k ≤ 1 := fun k => by
      have h1 : (0 : ℝ) < 1 / (k + 1) := by positivity
      have h2 : (1 : ℝ) / (k + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      constructor <;> simp only [c] <;> linarith
    have hc0 : ∀ k, 0 < c k := fun k => lt_trans (by norm_num) (hc k).1
    have hanti : StrictAnti c := fun i j hij => by
      have : (1 : ℝ) / (j + 1) < 1 / (i + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hij)
      simp only [c]
      linarith
    have hdis' : ∀ i j, i < j → Disjoint (c i • A) (c j • A) := fun i j hij => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have h1 : x = (c j / c i) • y := by
        have h2 : c j • y = c i • x := hxy
        rw [div_eq_inv_mul, mul_smul, h2, smul_smul, inv_mul_cancel₀ (hc0 i).ne', one_smul]
      exact h y hy.1 _ (div_pos (hc0 j) (hc0 i)) ((div_lt_one (hc0 i)).2 (hanti hij))
        (h1 ▸ hx.1)
    have hdis : Pairwise fun i j => Disjoint (c i • A) (c j • A) := fun i j hij =>
      hij.lt_or_gt.elim (hdis' i j) fun h => (hdis' j i h).symm
    have hsub : ⋃ k, c k • A ⊆ ball 0 R := by
      refine iUnion_subset fun k => ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx2 := mem_ball_zero_iff.1 hx.2
      refine mem_ball_zero_iff.2 ?_
      change ‖c k • x‖ < R
      rw [norm_smul, Real.norm_of_nonneg (hc0 k).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc k).2).trans_lt hx2
    have h1 : ∑' k, μ (c k • A) ≤ μ (ball 0 R) := by
      rw [← measure_iUnion hdis fun k => hAm.const_smul₀ _]
      exact measure_mono hsub
    have h2 : ∀ k, ENNReal.ofReal ((2⁻¹ : ℝ) ^ finrank ℝ E) * μ A ≤ μ (c k • A) := fun k => by
      rw [Measure.addHaar_smul]
      gcongr
      rw [abs_of_nonneg (by have := hc0 k; positivity)]
      exact pow_le_pow_left₀ (by norm_num) (hc k).1.le _
    have h3 : (∞ : ℝ≥0∞) ≤ μ (ball 0 R) := by
      refine le_trans ?_ ((tsum_le_tsum h2).trans h1)
      rw [ENNReal.tsum_const_eq_top_of_ne_zero]
      exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hne
    exact measure_ball_lt_top.not_ge h3
  rw [← inter_univ Z, ← iUnion_ball_nat (0 : E), inter_iUnion]
  exact measure_iUnion_null key

/-- Example: the unit sphere has measure `0`. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ (sphere 0 1) = 0 := by
  refine addHaar_eq_zero_of_forall_smul_notMem μ isClosed_sphere.measurableSet
    fun w hw c hc hc1 h => ?_
  rw [mem_sphere_zero_iff_norm] at hw h
  rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hc.le] at h
  exact hc1.ne h

end
