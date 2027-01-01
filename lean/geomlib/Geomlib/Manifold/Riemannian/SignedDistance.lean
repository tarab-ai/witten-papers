/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# The signed distance to the boundary of a domain

For a closed set `D` in a Riemannian manifold the function that is the distance to the boundary of
`D` on `D` and minus this distance outside is `1`-Lipschitz: a path from a point of `D` to a point
outside meets the boundary.

## Main statements

* `infDist_frontier_add_le_dist`: for `x ∈ D` and `y ∉ D` the distances to the boundary have a sum
  at most `dist x y`.
* `signedDist D`, `lipschitzWith_signedDist`.
-/

open Set Filter Metric Manifold Bundle
open scoped Topology ENNReal NNReal

noncomputable section

/-- A connected set that meets `D` and its complement meets the boundary of `D`. -/
theorem IsPreconnected.inter_frontier_nonempty {X : Type*} [TopologicalSpace X] {t D : Set X}
    (ht : IsPreconnected t) (h1 : (t ∩ D).Nonempty) (h2 : (t ∩ Dᶜ).Nonempty) :
    (t ∩ frontier D).Nonempty := by
  by_contra! h
  have key : ∀ x ∈ t, x ∈ closure D → x ∈ interior D := fun x hx hxD => by
    by_contra h3
    exact (h ▸ (⟨hx, hxD, h3⟩ : x ∈ t ∩ frontier D) : x ∈ (∅ : Set X))
  obtain ⟨x, hx, hxD⟩ := h1
  obtain ⟨y, hy, hyD⟩ := h2
  obtain ⟨z, -, hz, hz'⟩ := ht (interior D) (closure D)ᶜ isOpen_interior
    isClosed_closure.isOpen_compl (fun z hz => or_iff_not_imp_right.2 fun h3 =>
      key z hz (not_not.1 h3)) ⟨x, hx, key x hx (subset_closure hxD)⟩
    ⟨y, hy, fun h3 => hyD (interior_subset (key y hy h3))⟩
  exact hz' (subset_closure (interior_subset hz))

/-- The distance to the boundary of `D` on `D`, and minus this distance outside. -/
def signedDist {M : Type*} [PseudoMetricSpace M] (D : Set M) (x : M) : ℝ := by
  classical exact if x ∈ D then infDist x (frontier D) else -infDist x (frontier D)

section basic

variable {M : Type*} [PseudoMetricSpace M] {D : Set M} {x : M}

theorem signedDist_of_mem (h : x ∈ D) : signedDist D x = infDist x (frontier D) := ite_eq_left h

theorem signedDist_of_notMem (h : x ∉ D) : signedDist D x = -infDist x (frontier D) :=
  ite_eq_right h

@[simp]
theorem abs_signedDist (D : Set M) (x : M) : |signedDist D x| = infDist x (frontier D) := by
  by_cases h : x ∈ D
  · rw [signedDist_of_mem h, abs_of_nonneg infDist_nonneg]
  · rw [signedDist_of_notMem h, abs_neg, abs_of_nonneg infDist_nonneg]

/-- Example: for the half line `D = [0, ∞)` the signed distance to the boundary is `x`. -/
example (x : ℝ) : signedDist (Ici (0 : ℝ)) x = x := by
  by_cases h : x ∈ Ici (0 : ℝ)
  · rw [signedDist_of_mem h, frontier_Ici, infDist_singleton, Real.dist_eq, sub_zero,
      abs_of_nonneg h]
  · rw [signedDist_of_notMem h, frontier_Ici, infDist_singleton, Real.dist_eq, sub_zero,
      abs_of_neg (not_le.1 h), neg_neg]

end basic

section riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] {D : Set M}

include I

/-- A path from a point of `D` to a point outside meets the boundary. -/
theorem infDist_frontier_add_le_dist {x y : M} (hx : x ∈ D) (hy : y ∉ D) :
    infDist x (frontier D) + infDist y (frontier D) ≤ dist x y := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h1 : riemannianEDist I x y < ENNReal.ofReal (dist x y + η) := by
    rw [← IsRiemannianManifold.out (I := I) x y, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  obtain ⟨γ, h0, h1', hγ, hl⟩ := exists_lt_of_riemannianEDist_lt h1
  obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ : (γ '' Icc 0 1 ∩ frontier D).Nonempty :=
    (isPreconnected_Icc.image γ hγ.continuousOn).inter_frontier_nonempty
      ⟨x, ⟨0, left_mem_Icc.2 zero_le_one, h0⟩, hx⟩ ⟨y, ⟨1, right_mem_Icc.2 zero_le_one, h1'⟩, hy⟩
  have h3 : edist x (γ t) ≤ pathELength I γ 0 t := by
    rw [IsRiemannianManifold.out (I := I) x]
    exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) h0 rfl ht.1
  have h4 : edist (γ t) y ≤ pathELength I γ t 1 := by
    rw [IsRiemannianManifold.out (I := I) (γ t)]
    exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_left ht.1)) rfl h1' ht.2
  rw [← pathELength_add ht.1 ht.2] at hl
  have h5 := (add_le_add h3 h4).trans hl.le
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  have h6 := infDist_le_dist_of_mem (x := x) hz
  have h7 := infDist_le_dist_of_mem (x := y) hz
  rw [dist_comm y] at h7
  linarith

/-- **The signed distance to the boundary of a set is `1`-Lipschitz** on a Riemannian manifold. -/
theorem lipschitzWith_signedDist (D : Set M) : LipschitzWith 1 (signedDist D) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 := infDist_le_infDist_add_dist (s := frontier D) (x := x) (y := y)
  have h2 := infDist_le_infDist_add_dist (s := frontier D) (x := y) (y := x)
  rw [dist_comm y] at h2
  have hx0 := infDist_nonneg (x := x) (s := frontier D)
  have hy0 := infDist_nonneg (x := y) (s := frontier D)
  by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
  · rw [signedDist_of_mem hx, signedDist_of_mem hy, abs_le]
    constructor <;> linarith
  · rw [signedDist_of_mem hx, signedDist_of_notMem hy, sub_neg_eq_add, abs_of_nonneg (by linarith)]
    exact infDist_frontier_add_le_dist I hx hy
  · rw [signedDist_of_notMem hx, signedDist_of_mem hy, abs_sub_comm, sub_neg_eq_add,
      abs_of_nonneg (by linarith), dist_comm]
    exact infDist_frontier_add_le_dist I hy hx
  · rw [signedDist_of_notMem hx, signedDist_of_notMem hy, abs_le]
    constructor <;> linarith

end riemannian
