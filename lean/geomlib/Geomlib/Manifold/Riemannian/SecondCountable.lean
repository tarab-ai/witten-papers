/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.Distance

/-!
# Connected Riemannian manifolds are second countable

A Riemannian manifold whose distance is finite is connected, and a connected locally compact metric
space is second countable. So second countability is not a hypothesis for Riemannian manifolds that
are metric spaces.

## Main statements

* `secondCountableTopology_of_preconnectedSpace`: connected locally compact metric spaces.
* `IsRiemannianManifold.preconnectedSpace`, `IsRiemannianManifold.secondCountableTopology`.
-/

open Set Metric Topology Bundle
open scoped Manifold ENNReal

/-- **A connected locally compact metric space is second countable.** -/
theorem secondCountableTopology_of_preconnectedSpace (X : Type*) [PseudoMetricSpace X]
    [PreconnectedSpace X] [WeaklyLocallyCompactSpace X] : SecondCountableTopology X := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · infer_instance
  let R : X → Set ℝ := fun x => {r | 0 < r ∧ r ≤ 1 ∧ IsCompact (closedBall x r)}
  have hR : ∀ x, (R x).Nonempty := fun x => by
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
    obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.mem_iff.1 hxK
    refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, hK.of_isClosed_subset isClosed_closedBall
      ((closedBall_subset_closedBall (min_le_left _ _)).trans h)⟩
  -- for every point a compact ball of nearly maximal radius
  have h1 : ∀ x, ∃ r ∈ R x, ∀ s ∈ R x, s ≤ 2 * r := fun x => by
    have hb : BddAbove (R x) := ⟨1, fun r hr => hr.2.1⟩
    obtain ⟨r₀, hr₀⟩ := hR x
    have h2 : 0 < sSup (R x) := hr₀.1.trans_le (le_csSup hb hr₀)
    obtain ⟨r, hr, h3⟩ := exists_lt_of_lt_csSup (hR x) (half_lt_self h2)
    exact ⟨r, hr, fun s hs => (le_csSup hb hs).trans (by linarith)⟩
  choose r hrR hr using h1
  have h2 : ∀ x, ∃ c : Set X, c.Countable ∧ closedBall x (r x) ⊆ closure c := fun x =>
    (hrR x).2.2.isSeparable
  choose D hDc hD using h2
  -- the smallest set that contains `x₀` and with a point `a` the set `D a`
  let A : ℕ → Set X := fun k => Nat.rec {x₀} (fun _ s => ⋃ a ∈ s, D a) k
  have hA : ∀ k, (A k).Countable := fun k => by
    induction k with
    | zero => exact countable_singleton x₀
    | succ k ih => exact ih.biUnion fun a _ => hDc a
  set S := ⋃ k, A k
  have hS : ∀ a ∈ S, closedBall a (r a) ⊆ closure S := fun a ha => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 ha
    refine (hD a).trans (closure_mono ?_)
    exact (subset_biUnion_of_mem (u := D) hk).trans (subset_iUnion A (k + 1))
  have hopen : IsOpen (closure S) := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨ρ, hρ, hρ1, hc⟩ := hR x
    obtain ⟨a, haS, hxa⟩ := Metric.mem_closure_iff.1 hx (ρ / 4) (by linarith)
    have h3 : 3 * ρ / 4 ∈ R a := by
      refine ⟨by linarith, by linarith, hc.of_isClosed_subset isClosed_closedBall
        (closedBall_subset_closedBall' ?_)⟩
      rw [dist_comm]
      linarith
    have h4 := hr a _ h3
    exact Filter.mem_of_superset (isOpen_ball.mem_nhds (show x ∈ ball a (r a) from by
      rw [mem_ball]; linarith)) (ball_subset_closedBall.trans (hS a haS))
  have huniv : closure S = univ := IsClopen.eq_univ ⟨isClosed_closure, hopen⟩
    ⟨x₀, subset_closure (mem_iUnion.2 ⟨0, rfl⟩)⟩
  have : TopologicalSpace.SeparableSpace X :=
    ⟨⟨S, countable_iUnion hA, dense_iff_closure_eq.2 huniv⟩⟩
  exact UniformSpace.secondCountable_of_separable X

namespace IsRiemannianManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

include I

/-- A Riemannian manifold with a finite distance is connected. -/
theorem preconnectedSpace : PreconnectedSpace M := by
  refine ⟨isPreconnected_of_forall_pair fun x _ y _ => ?_⟩
  have h1 : Manifold.riemannianEDist I x y < ⊤ := by
    rw [← IsRiemannianManifold.out (I := I) x y]
    exact edist_lt_top x y
  obtain ⟨γ, h0, h1, hγ, -⟩ := Manifold.exists_lt_of_riemannianEDist_lt h1
  exact ⟨γ '' Icc 0 1, subset_univ _, ⟨0, left_mem_Icc.2 zero_le_one, h0⟩,
    ⟨1, right_mem_Icc.2 zero_le_one, h1⟩, isPreconnected_Icc.image _ hγ.continuousOn⟩

/-- **A Riemannian manifold with a finite distance is second countable.** -/
theorem secondCountableTopology [FiniteDimensional ℝ E] : SecondCountableTopology M := by
  have := preconnectedSpace I M
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  exact secondCountableTopology_of_preconnectedSpace M

end IsRiemannianManifold
