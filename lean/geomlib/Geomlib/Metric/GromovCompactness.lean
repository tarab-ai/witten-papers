/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.LengthSpace
import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Gromov's precompactness theorem

A sequence of compact metric spaces with bounded diameters, in which the number of points of an
`ε`-separated set is bounded for every `ε > 0`, has a subsequence that converges in the sense of
Gromov and Hausdorff. Mathlib has the compactness criterion in the space `GHSpace` of the isometry
classes. Here the limit is given as a metric space `X`, and the convergence by maps to `X` that
change the distances by at most `ε i → 0` and whose image is `ε i`-dense.

## Main statements

* `exists_approx_of_ghDist_lt`: a bound for the Gromov-Hausdorff distance gives such a map.
* `exists_subseq_approx_of_card_le`: the precompactness theorem.
* `HasIntermediatePoints.of_approx`: the limit of spaces with intermediate points has intermediate
  points.

## References

* M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Proposition 5.2.
* D. Burago, Yu. Burago, S. Ivanov, *A Course in Metric Geometry*, Theorem 7.4.15.
-/

open Set Filter Metric GromovHausdorff
open scoped Topology ENNReal NNReal Cardinal

universe u v

/-- **From the Gromov-Hausdorff distance to a map**: if the distance of `X` and `Y` is less than
`r`, there is a map `f : X → Y` which changes distances by at most `2 r` and whose image is
`2 r`-dense. -/
theorem exists_approx_of_ghDist_lt {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {r : ℝ} (h : ghDist X Y < r) :
    ∃ f : X → Y, (∀ a b, |dist (f a) (f b) - dist a b| ≤ 2 * r) ∧ ∀ y, ∃ a, dist (f a) y ≤ 2 * r :=
    by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hd⟩ := ghDist_eq_hausdorffDist X Y
  rw [hd] at h
  have hfin : hausdorffEDist (range Φ) (range Ψ) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty _) (range_nonempty _)
      (isCompact_range hΦ.continuous).isBounded (isCompact_range hΨ.continuous).isBounded
  have h1 : ∀ a, ∃ y, dist (Φ a) (Ψ y) < r := fun a => by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_range_self a) h hfin
    exact ⟨y, hy⟩
  have h2 : ∀ y, ∃ a, dist (Φ a) (Ψ y) < r := fun y => by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_dist_lt_of_hausdorffDist_lt' (mem_range_self y) h hfin
    exact ⟨a, ha⟩
  choose f hf using h1
  refine ⟨f, fun a b => ?_, fun y => ?_⟩
  · rw [← hΦ.dist_eq, ← hΨ.dist_eq]
    have h3 := dist_triangle4 (Ψ (f a)) (Φ a) (Φ b) (Ψ (f b))
    have h4 := dist_triangle4 (Φ a) (Ψ (f a)) (Ψ (f b)) (Φ b)
    rw [dist_comm (Ψ (f a)) (Φ a)] at h3
    rw [dist_comm (Ψ (f b)) (Φ b)] at h4
    rw [abs_le]
    constructor <;> linarith [hf a, hf b]
  · obtain ⟨a, ha⟩ := h2 y
    refine ⟨a, ?_⟩
    rw [← hΨ.dist_eq]
    have h3 := dist_triangle_left (Ψ (f a)) (Ψ y) (Φ a)
    linarith [hf a]

/-- If the number of points of an `ε`-separated set is bounded by `N`, the space is covered by at
most `N` balls of radius `ε`. -/
theorem exists_finset_cover_of_card_le {X : Type*} [MetricSpace X] {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (h : ∀ s : Finset X, (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y) → s.card ≤ N) :
    ∃ s : Finset X, s.card ≤ N ∧ ∀ y, ∃ x ∈ s, dist y x < ε := by
  classical
  let S : Set ℕ := {n | ∃ s : Finset X, (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y) ∧ s.card = n}
  have hS : S.Nonempty := ⟨0, ∅, by simp, rfl⟩
  have hSb : BddAbove S := ⟨N, by
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs⟩
  obtain ⟨s, hs, hcard⟩ := Nat.sSup_mem hS hSb
  refine ⟨s, h s hs, fun y => ?_⟩
  by_contra! h1
  have hy : y ∉ s := fun hy => by
    have := h1 y hy
    rw [dist_self] at this
    linarith
  have h2 : (insert y s).card ∈ S := by
    refine ⟨insert y s, fun a ha b hb hab => ?_, rfl⟩
    rcases Finset.mem_insert.1 ha with h3 | ha <;> rcases Finset.mem_insert.1 hb with h4 | hb
    · exact absurd (h3.trans h4.symm) hab
    · rw [h3]
      exact h1 b hb
    · rw [h4, dist_comm]
      exact h1 a ha
    · exact hs a ha b hb hab
  have h3 := le_csSup hSb h2
  rw [Finset.card_insert_of_notMem hy, hcard] at h3
  omega

/-- **Gromov's precompactness theorem.** Let `M i` be compact metric spaces with diameters at most
`D`, in which an `ε`-separated set has at most `N ε` points, for every `ε > 0`. Then a subsequence
converges to a compact metric space `X`: there are maps `f i : M (φ i) → X` which change distances
by at most `ε i` and whose image is `ε i`-dense, with `ε i → 0`. -/
theorem exists_subseq_approx_of_card_le (M : ℕ → Type u) [∀ i, MetricSpace (M i)]
    [∀ i, CompactSpace (M i)] [∀ i, Nonempty (M i)] {D : ℝ} (hD : ∀ i, ∀ x y : M i, dist x y ≤ D)
    {N : ℝ → ℕ} (hN : ∀ ε, 0 < ε → ∀ i, ∀ s : Finset (M i),
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ dist x y) → s.card ≤ N ε) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nonempty X) (φ : ℕ → ℕ) (ε : ℕ → ℝ)
      (f : ∀ i, M (φ i) → X), StrictMono φ ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ i, (∀ a b, |dist (f i a) (f i b) - dist a b| ≤ ε i) ∧ ∀ y, ∃ a, dist (f i a) y ≤ ε i := by
  let p : ℕ → GHSpace := fun i => toGHSpace (M i)
  have he : ∀ i, Nonempty ((p i).Rep ≃ᵢ M i) := fun i =>
    toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 (GHSpace.toGHSpace_rep (p i))
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD 0 (Classical.arbitrary _) (Classical.arbitrary _))
  have hu : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have htb : TotallyBounded (range p) := by
    refine GromovHausdorff.totallyBounded (C := D) (u := fun n : ℕ => 1 / (n + 1 : ℝ))
      (K := fun n => N (1 / (n + 1 : ℝ))) tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · rintro _ ⟨i, rfl⟩
      obtain ⟨e⟩ := he i
      refine diam_le_of_forall_dist_le hD0 fun x _ y _ => ?_
      rw [← e.dist_eq]
      exact hD i _ _
    · rintro _ ⟨i, rfl⟩ n
      obtain ⟨e⟩ := he i
      obtain ⟨s, hs, hcov⟩ := exists_finset_cover_of_card_le (hu n) (hN _ (hu n) i)
      refine ⟨(s.map e.symm.toEquiv.toEmbedding : Finset (p i).Rep), ?_, fun y _ => ?_⟩
      · refine (Cardinal.mk_coe_finset (s := s.map e.symm.toEquiv.toEmbedding)).trans_le ?_
        rw [Finset.card_map]
        exact_mod_cast hs
      · obtain ⟨x, hx, hxy⟩ := hcov (e y)
        refine mem_iUnion₂.2 ⟨e.symm x, by simpa using hx, ?_⟩
        rw [mem_ball, ← e.dist_eq, e.apply_symm_apply]
        exact hxy
  obtain ⟨a, -, φ, hφ, ha⟩ := (htb.closure.isCompact_of_isClosed isClosed_closure)
    |>.tendsto_subseq (x := p) fun i => subset_closure (mem_range_self i)
  have hgh : ∀ i, ghDist (M (φ i)) a.Rep = dist (p (φ i)) a := fun i => by
    rw [ghDist, GHSpace.toGHSpace_rep]
  have hr : ∀ i, ghDist (M (φ i)) a.Rep < dist (p (φ i)) a + 1 / (i + 1 : ℝ) := fun i => by
    rw [hgh]
    linarith [hu i]
  choose f hf using fun i => exists_approx_of_ghDist_lt (hr i)
  refine ⟨a.Rep, inferInstance, inferInstance, inferInstance, φ,
    fun i => 2 * (dist (p (φ i)) a + 1 / (i + 1 : ℝ)), f, hφ, ?_, hf⟩
  have h1 := (tendsto_iff_dist_tendsto_zero.1 ha).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa using h1.const_mul 2

private theorem edist_le_coe_iff {Z : Type*} [MetricSpace Z] (p q : Z) (c : ℝ≥0) :
    edist p q ≤ c ↔ dist p q ≤ c := by
  rw [eDist_nnDist, ← coe_nnDist]
  norm_cast

private theorem edist_lt_coe_iff {Z : Type*} [MetricSpace Z] (p q : Z) (c : ℝ≥0) :
    edist p q < c ↔ dist p q < c := by
  rw [eDist_nnDist, ← coe_nnDist]
  norm_cast

/-- **The limit of spaces with intermediate points has intermediate points.** -/
theorem HasIntermediatePoints.of_approx {M : ℕ → Type u} [∀ i, MetricSpace (M i)] {X : Type v}
    [MetricSpace X] [CompactSpace X] {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (f : ∀ i, M i → X)
    (h1 : ∀ i a b, |dist (f i a) (f i b) - dist a b| ≤ ε i) (h2 : ∀ i y, ∃ a, dist (f i a) y ≤ ε i)
    (h : ∀ i, HasIntermediatePoints (M i)) : HasIntermediatePoints X := by
  refine hasIntermediatePoints_iff.2 fun x y a b ha0 ha hb0 hb _ hab => ?_
  lift a to ℝ≥0 using ha.ne
  lift b to ℝ≥0 using hb.ne
  rw [← ENNReal.coe_add, edist_lt_coe_iff] at hab
  choose x' hx' using fun i => h2 i x
  choose y' hy' using fun i => h2 i y
  have h3 : ∀ᶠ i in atTop, dist (x' i) (y' i) < (a + b : ℝ≥0) := by
    have h4 : Tendsto (fun i => dist x y + 3 * ε i) atTop (𝓝 (dist x y + 3 * 0)) :=
      (hε.const_mul 3).const_add _
    rw [mul_zero, add_zero] at h4
    filter_upwards [h4.eventually_lt_const hab] with i hi
    have h5 := (abs_le.1 (h1 i (x' i) (y' i))).1
    have h6 := dist_triangle4 (f i (x' i)) x y (f i (y' i))
    rw [dist_comm y] at h6
    linarith [hx' i, hy' i]
  have h7 : ∀ᶠ i in atTop, ∃ z : M i, dist (x' i) z ≤ a ∧ dist z (y' i) ≤ b := by
    filter_upwards [h3] with i hi
    rw [← edist_lt_coe_iff, ENNReal.coe_add] at hi
    obtain ⟨z, hz1, hz2⟩ := h i hi
    exact ⟨z, (edist_le_coe_iff _ _ _).1 hz1, (edist_le_coe_iff _ _ _).1 hz2⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h7
  choose z hz1 hz2 using fun i : ℕ => hn₀ (i + n₀) (Nat.le_add_left _ _)
  obtain ⟨w, -, φ, hφ, hw⟩ := isCompact_univ.tendsto_subseq (x := fun i => f (i + n₀) (z i))
    fun _ => mem_univ _
  have hε' : Tendsto (fun i => ε (φ i + n₀)) atTop (𝓝 0) :=
    hε.comp ((tendsto_add_atTop_nat n₀).comp hφ.tendsto_atTop)
  refine ⟨w, (edist_le_coe_iff _ _ _).2 ?_, (edist_le_coe_iff _ _ _).2 ?_⟩
  · have h8 : Tendsto (fun i => 2 * ε (φ i + n₀) + a) atTop (𝓝 (2 * 0 + a)) :=
      (hε'.const_mul 2).add_const _
    rw [mul_zero, zero_add] at h8
    refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist hw) h8 fun i => ?_
    have h9 := (abs_le.1 (h1 _ (x' (φ i + n₀)) (z (φ i)))).2
    have h10 := dist_triangle_left x (f _ (z (φ i))) (f _ (x' (φ i + n₀)))
    have h11 := hz1 (φ i)
    simp only [Function.comp_apply]
    linarith [hx' (φ i + n₀)]
  · have h8 : Tendsto (fun i => 2 * ε (φ i + n₀) + b) atTop (𝓝 (2 * 0 + b)) :=
      (hε'.const_mul 2).add_const _
    rw [mul_zero, zero_add] at h8
    refine le_of_tendsto_of_tendsto' (hw.dist tendsto_const_nhds) h8 fun i => ?_
    have h9 := (abs_le.1 (h1 _ (z (φ i)) (y' (φ i + n₀)))).2
    have h10 := dist_triangle (f _ (z (φ i))) (f _ (y' (φ i + n₀))) y
    have h11 := hz2 (φ i)
    simp only [Function.comp_apply]
    linarith [hy' (φ i + n₀)]
