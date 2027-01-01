/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Metric.InnerDistance

/-!
# Comparison of a distance with the inner distance, near every point

* `le_mul_innerEDist_of_eventually`: let `d` be a second distance on a metric space `X`. If near
  every point `x` the distance `d x y` is at most `K` times the distance of `X`, then everywhere `d`
  is at most `K` times the inner distance, the infimum of the lengths of curves. The neighbourhoods
  may depend on the point.
-/

open Set Filter Topology
open scoped ENNReal

/-- A function `d` of two points with the properties of a distance, which is at most `K` times the
distance near every point, is at most `K` times the inner distance. The neighbourhood depends on the
point. -/
theorem le_mul_innerEDist_of_eventually {X : Type*} [MetricSpace X] {d : X → X → ℝ≥0∞}
    (h0 : ∀ x, d x x = 0) (hc : ∀ x y, d x y = d y x) (ht' : ∀ x y z, d x z ≤ d x y + d y z)
    {K : ℝ≥0∞} (hK₀ : K ≠ 0) (hK : K ≠ ⊤) (h : ∀ x, ∀ᶠ y in 𝓝 x, d x y ≤ K * edist x y)
    (x y : X) : d x y ≤ K * innerEDist x y := by
  rw [innerEDist, ENNReal.mul_iInf_of_ne hK₀ hK]
  refine le_iInf fun γ => ?_
  have hV : ∀ {a b : unitInterval}, a ≤ b →
      eVariationOn γ (Icc 0 a) + edist (γ a) (γ b) ≤ eVariationOn γ (Icc 0 b) := fun {a b} hab => by
    have h1 := eVariationOn.Icc_add_Icc (γ : unitInterval → X) (s := univ) (a := 0) (b := a)
      (c := b) a.2.1 hab (mem_univ _)
    simp only [univ_inter] at h1
    rw [← h1]
    gcongr
    exact eVariationOn.edist_le _ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have hγ : ∀ t, ∀ᶠ s in 𝓝 t, d (γ t) (γ s) ≤ K * edist (γ t) (γ s) := fun t =>
    γ.continuous.continuousAt.eventually (h (γ t))
  -- continuous induction on the interval, with an initial segment
  have key : Icc (0 : unitInterval) 1 ⊆
      {t | ∀ r ≤ t, d x (γ r) ≤ K * eVariationOn γ (Icc 0 r)} := by
    have h00 : ∀ r ≤ (0 : unitInterval), d x (γ r) ≤ K * eVariationOn γ (Icc 0 r) := fun r hr => by
      rw [le_antisymm hr r.2.1, γ.source, h0]
      exact zero_le
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ h00 ?_
    · refine isClosed_of_closure_subset fun t ht => ⟨fun r hr => ?_, t.2⟩
      have h1 : ∀ r < t, d x (γ r) ≤ K * eVariationOn γ (Icc 0 r) := fun r hr => by
        obtain ⟨s, hs, hs1⟩ := mem_closure_iff_nhds.1 ht _ (Ioi_mem_nhds hr)
        exact hs1.1 r (le_of_lt hs)
      rcases hr.lt_or_eq with hr | rfl
      · exact h1 r hr
      rcases r.2.1.eq_or_lt with h2 | h2
      · exact h00 r (le_of_eq (Subtype.ext h2.symm))
      have h2' : (0 : unitInterval) < r := h2
      obtain ⟨l, hl, hl1⟩ := exists_Ioc_subset_of_mem_nhds (hγ r) ⟨0, h2'⟩
      obtain ⟨s, hs, hs1⟩ := exists_between hl
      have h3 : d (γ r) (γ s) ≤ K * edist (γ r) (γ s) := hl1 ⟨hs, hs1.le⟩
      calc d x (γ r) ≤ d x (γ s) + d (γ s) (γ r) := ht' _ _ _
        _ ≤ K * eVariationOn γ (Icc 0 s) + K * edist (γ s) (γ r) := by
          rw [hc (γ s), edist_comm (γ s)]
          exact add_le_add (h1 s hs1) h3
        _ ≤ K * eVariationOn γ (Icc 0 r) := by
          rw [← mul_add]
          gcongr
          exact hV hs1.le
    · rintro t ⟨ht, -, ht1⟩ s hs
      obtain ⟨u, hu, hu1⟩ := exists_Ico_subset_of_mem_nhds (hγ t) ⟨1, ht1⟩
      obtain ⟨v, hv, hv1⟩ := exists_between (lt_min hu hs)
      refine ⟨v, fun r hr => ?_, hv, (hv1.le.trans (min_le_right _ _))⟩
      rcases le_total r t with h1 | h1
      · exact ht r h1
      calc d x (γ r) ≤ d x (γ t) + d (γ t) (γ r) := ht' _ _ _
        _ ≤ K * eVariationOn γ (Icc 0 t) + K * edist (γ t) (γ r) :=
          add_le_add (ht t le_rfl) (hu1 ⟨h1, hr.trans_lt (hv1.trans_le (min_le_left _ _))⟩)
        _ ≤ K * eVariationOn γ (Icc 0 r) := by
          rw [← mul_add]
          gcongr
          exact hV h1
  have h1 := key (right_mem_Icc.2 zero_le_one) 1 le_rfl
  rw [γ.target] at h1
  exact h1.trans (by gcongr; exact eVariationOn.mono _ (subset_univ _))
