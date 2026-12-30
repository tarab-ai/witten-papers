/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Closed balls in complete length spaces are compact

`HasIntermediatePoints X` says that between two points at distance less than `a + b` there is a
point at distance at most `a` from the first and at most `b` from the second. This holds if the
distance is the infimum of the lengths of paths.

## Main statements

* `HasIntermediatePoints.isCompact_closedEBall`: in a complete and locally compact space with this
  property the closed balls of finite radius are compact. This is the theorem of Hopf, Rinow and
  Cohn-Vossen. Infinite distances are allowed.
* `HasIntermediatePoints.properSpace`: the same for finite distances.
* `hasIntermediatePoints_of_normedSpace`: normed spaces have the property.

## References

* D. Burago, Yu. Burago, S. Ivanov, *A Course in Metric Geometry*, Theorem 2.5.28.
-/

open Set Filter Metric
open scoped Topology ENNReal NNReal

/-- Between two points at distance less than `a + b` there is a point at distance at most `a` from
the first and at most `b` from the second. -/
def HasIntermediatePoints (X : Type*) [PseudoEMetricSpace X] : Prop :=
  ∀ ⦃x y : X⦄ ⦃a b : ℝ≥0∞⦄, edist x y < a + b → ∃ z, edist x z ≤ a ∧ edist z y ≤ b

/-- It is enough to look at finite positive numbers `a` and `b`. -/
theorem hasIntermediatePoints_iff {X : Type*} [PseudoEMetricSpace X] :
    HasIntermediatePoints X ↔ ∀ (x y : X) (a b : ℝ≥0∞), 0 < a → a < ⊤ → 0 < b → b < ⊤ →
      a < edist x y → edist x y < a + b → ∃ z, edist x z ≤ a ∧ edist z y ≤ b := by
  refine ⟨fun h x y a b _ _ _ _ _ hab => h hab, fun h x y a b hab => ?_⟩
  rcases le_or_gt (edist x y) a with h1 | h1
  · exact ⟨y, h1, by simp⟩
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨x, by simp, by simpa using hab.le⟩
  rcases eq_or_ne b 0 with rfl | hb
  · exact absurd hab (by simpa using h1.le)
  rcases eq_or_ne b ⊤ with rfl | hb'
  · exact ⟨x, by simp, le_top⟩
  exact h x y a b (pos_iff_ne_zero.2 ha) (h1.trans_le le_top) (pos_iff_ne_zero.2 hb)
    hb'.lt_top h1 hab

/-- A normed space has intermediate points: they lie on the segment. -/
theorem hasIntermediatePoints_of_normedSpace (V : Type*) [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] : HasIntermediatePoints V := by
  refine hasIntermediatePoints_iff.2 fun x y a b _ ha _ hb h1 h2 => ?_
  lift a to ℝ≥0 using ha.ne
  lift b to ℝ≥0 using hb.ne
  have h3 : (a : ℝ) < dist x y := by
    rw [eDist_nnDist] at h1
    exact_mod_cast h1
  have h4 : dist x y < a + b := by
    rw [eDist_nnDist] at h2
    exact_mod_cast h2
  have hd : 0 < dist x y := lt_of_le_of_lt a.coe_nonneg h3
  have key : ∀ (p q : V) (c : ℝ≥0), dist p q ≤ c → edist p q ≤ c := fun p q c h => by
    rw [eDist_nnDist]
    exact_mod_cast h
  refine ⟨AffineMap.lineMap x y ((a : ℝ) / dist x y), key _ _ _ ?_, key _ _ _ ?_⟩
  · rw [dist_left_lineMap, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd.ne']
  · have h5 : (a : ℝ) / dist x y ≤ 1 := (div_le_one hd).2 h3.le
    rw [dist_lineMap_right, Real.norm_of_nonneg (by linarith), sub_mul, one_mul,
      div_mul_cancel₀ _ hd.ne']
    linarith

namespace HasIntermediatePoints

variable {X : Type*} [PseudoEMetricSpace X]

/-- A compact closed ball lies in a larger compact closed ball. -/
theorem exists_isCompact_closedEBall_add [WeaklyLocallyCompactSpace X]
    (h : HasIntermediatePoints X) {x : X} {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (hK : IsCompact (closedEBall x r)) : ∃ δ : ℝ≥0∞, 0 < δ ∧ IsCompact (closedEBall x (r + δ)) := by
  obtain ⟨K, hKc, hKs⟩ := exists_compact_superset hK
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open isOpen_interior hKs
  have hδ' : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  refine ⟨ENNReal.ofReal δ / 2, ENNReal.half_pos hδ',
    (hKc.closure).of_isClosed_subset isClosed_closedEBall fun y hy => subset_closure ?_⟩
  have h1 : edist x y < r + ENNReal.ofReal δ :=
    (mem_closedEBall'.1 hy).trans_lt (ENNReal.add_lt_add_left hr
      (ENNReal.half_lt_self hδ' ENNReal.ofReal_ne_top))
  obtain ⟨z, hz1, hz2⟩ := h h1
  refine interior_subset (hδK ?_)
  rw [mem_cthickening_iff]
  exact (infEDist_le_edist_of_mem (mem_closedEBall'.2 hz1)).trans (by rwa [edist_comm])

/-- If the closed balls of smaller radius are compact, so is the closed ball. -/
theorem isCompact_closedEBall_of_lt [CompleteSpace X] (h : HasIntermediatePoints X) {x : X}
    {r : ℝ≥0∞} (hr : r ≠ ⊤) (hr0 : r ≠ 0) (hK : ∀ s < r, IsCompact (closedEBall x s)) :
    IsCompact (closedEBall x r) := by
  refine TotallyBounded.isCompact_of_isClosed ?_ isClosed_closedEBall
  rw [EMetric.totallyBounded_iff]
  intro ε hε
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ≥0∞, 0 < η ∧ η + η + η < ε ∧ η ≤ r ∧ η ≠ ⊤ := by
    obtain ⟨η, h1, h2⟩ := exists_between (lt_min (ENNReal.div_pos hε.ne' (by simp : (4 : ℝ≥0∞) ≠ ⊤))
      (pos_iff_ne_zero.2 hr0))
    have h3 := h2.trans_le (min_le_left _ _)
    have h4 : η ≠ ⊤ := ((h2.trans_le (min_le_right _ _)).trans_le le_top).ne
    refine ⟨η, h1, ?_, (h2.trans_le (min_le_right _ _)).le, h4⟩
    rw [ENNReal.lt_div_iff_mul_lt (by simp) (by simp)] at h3
    refine lt_of_le_of_lt ?_ h3
    calc η + η + η ≤ η + η + η + η := le_self_add
      _ = η * 4 := by ring
  obtain ⟨hη3, hηr, hηt⟩ := hη
  have h1 : r - η < r := ENNReal.sub_lt_self hr hr0 hη0.ne'
  obtain ⟨t, ht, hts⟩ := EMetric.totallyBounded_iff.1 (hK _ h1).totallyBounded η hη0
  refine ⟨t, ht, fun y hy => ?_⟩
  have h2 : edist x y < (r - η) + (η + η) := by
    rw [← add_assoc, tsub_add_cancel_of_le hηr]
    exact (mem_closedEBall'.1 hy).trans_lt (ENNReal.lt_add_right hr hη0.ne')
  obtain ⟨z, hz1, hz2⟩ := h h2
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hts (mem_closedEBall'.2 hz1))
  refine mem_iUnion₂.2 ⟨w, hw, ?_⟩
  rw [mem_eball] at hzw ⊢
  calc edist y w ≤ edist y z + edist z w := edist_triangle _ _ _
    _ ≤ (η + η) + η := add_le_add (by rwa [edist_comm]) hzw.le
    _ < ε := hη3

/-- **The theorem of Hopf, Rinow and Cohn-Vossen.** In a complete and locally compact space with
intermediate points the closed balls of finite radius are compact. -/
theorem isCompact_closedEBall [CompleteSpace X] [WeaklyLocallyCompactSpace X]
    (h : HasIntermediatePoints X) (x : X) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    IsCompact (closedEBall x r) := by
  -- a ball in a compact neighbourhood of `x`
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ≥0∞, 0 < s ∧ IsCompact (closedEBall x s) := by
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
    obtain ⟨s, hs0, hs⟩ := nhds_basis_closedEBall.mem_iff.1 hxK
    exact ⟨s, hs0, hK.closure.of_isClosed_subset isClosed_closedEBall (hs.trans subset_closure)⟩
  have hmono : ∀ {a b : ℝ≥0∞}, a ≤ b → IsCompact (closedEBall x b) → IsCompact (closedEBall x a) :=
    fun hab hb => hb.of_isClosed_subset isClosed_closedEBall (closedEBall_subset_closedEBall hab)
  by_contra hcon
  let R := sSup {a : ℝ≥0∞ | IsCompact (closedEBall x a)}
  have hR : R ≤ r := sSup_le fun a ha => le_of_not_ge fun h1 => hcon (hmono h1 ha)
  have hRt : R ≠ ⊤ := ne_top_of_le_ne_top hr hR
  have hR0 : R ≠ 0 := (hs0.trans_le (le_sSup (α := ℝ≥0∞) hs)).ne'
  have hRc : IsCompact (closedEBall x R) := by
    refine h.isCompact_closedEBall_of_lt hRt hR0 fun a ha => ?_
    obtain ⟨b, hb, hab⟩ := lt_sSup_iff.1 ha
    exact hmono hab.le hb
  obtain ⟨δ, hδ, hc⟩ := h.exists_isCompact_closedEBall_add hRt hRc
  exact absurd (le_sSup (α := ℝ≥0∞) hc) (not_le.2 (ENNReal.lt_add_right hRt hδ.ne'))

/-- The set of points at finite distance at most `r` from a compact set is compact. -/
theorem isCompact_infEDist_le [CompleteSpace X] [WeaklyLocallyCompactSpace X]
    (h : HasIntermediatePoints X) {K : Set X} (hK : IsCompact K) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    IsCompact {x | infEDist x K ≤ r} := by
  -- the set lies in the union of finitely many balls of radius `r + 2`
  obtain ⟨t, ht, hts⟩ := EMetric.totallyBounded_iff.1 hK.totallyBounded 1 one_pos
  refine (ht.isCompact_biUnion fun x _ => h.isCompact_closedEBall x
    (ENNReal.add_ne_top.2 ⟨hr, (by simp : (2 : ℝ≥0∞) ≠ ⊤)⟩)).of_isClosed_subset
    (isClosed_le continuous_infEDist continuous_const) fun x hx => ?_
  have h1 : infEDist x K < r + 1 := lt_of_le_of_lt hx (ENNReal.lt_add_right hr one_ne_zero)
  obtain ⟨y, hy, hxy⟩ := infEDist_lt_iff.1 h1
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hts hy)
  refine mem_iUnion₂.2 ⟨z, hz, ?_⟩
  rw [mem_closedEBall]
  calc edist x z ≤ edist x y + edist y z := edist_triangle _ _ _
    _ ≤ (r + 1) + 1 := add_le_add hxy.le (mem_eball.1 hyz).le
    _ = r + 2 := by rw [add_assoc, one_add_one_eq_two]

/-- The theorem of Hopf, Rinow and Cohn-Vossen for finite distances: a complete, locally compact
space with intermediate points is proper. -/
theorem properSpace {X : Type*} [PseudoMetricSpace X] [CompleteSpace X]
    [WeaklyLocallyCompactSpace X] (h : HasIntermediatePoints X) : ProperSpace X :=
  ⟨fun x r => by
    rcases lt_or_ge r 0 with hr | hr
    · rw [closedBall_eq_empty.2 hr]
      exact isCompact_empty
    · rw [← closedEBall_ofReal hr]
      exact h.isCompact_closedEBall x ENNReal.ofReal_ne_top⟩

end HasIntermediatePoints
