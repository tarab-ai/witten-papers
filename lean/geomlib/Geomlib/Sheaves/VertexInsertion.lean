/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.FaceDiagram

/-!
# Insertion of a vertex

Let `M` be a diagram of modules on a set `S` of finite sets, and let `a` be a vertex. If there are
linear maps `ρ I : M (I ∪ {a}) → M I` against the direction of the restrictions, then the insertion
of `a` is an operator of degree `-1` on the cochains of `M`. The usual examples are the identity,
for a diagram with constant values, and the multiplication by a function of a partition of unity.

## Main definitions

* `FaceDiagram.insertVertex ρ`: the operator.

## Main results

* `FaceDiagram.cobd_insertVertex_add`: the sum `δ h + h δ` for the insertion `h` of a vertex.
* `FaceDiagram.cobd_singleton`: the coboundary at the vertices of a simplicial complex.

The theorems are used in `Geomlib.Sheaves.LocalExt`, `Geomlib.Sheaves.CechExt` and
`Geomlib.Sheaves.FineCover`.
-/

open CategoryTheory LinearMap Finset

universe w v u

namespace FaceDiagram

variable {ι : Type v} [LinearOrder ι] {R : Type u} [Ring R] {S : Set (Finset ι)}
  {M : S ⥤ ModuleCat.{w} R} {a : ι}

open Classical in
/-- **The insertion of the vertex** `a`. Let `ρ I : M (I ∪ {a}) → M I` be linear maps. The component
`I` of `insertVertex ρ z` is `(-1) ^ pos a (I ∪ {a}) • ρ I (z (I ∪ {a}))` if `a` is not in `I` and
`I ∪ {a}` is in `S`, and it is zero otherwise. -/
noncomputable def insertVertex
    (ρ : ∀ (I : S) (h : insert a I.1 ∈ S), M.obj ⟨insert a I.1, h⟩ →ₗ[R] M.obj I) :
    Module.End R (Cochain M) :=
  LinearMap.pi fun I => if h : a ∉ I.1 ∧ insert a I.1 ∈ S then
    (-1 : ℤ) ^ pos a (insert a I.1) • ρ I h.2 ∘ₗ
      LinearMap.proj (φ := fun I : S => M.obj I) ⟨insert a I.1, h.2⟩ else 0

variable {ρ : ∀ (I : S) (h : insert a I.1 ∈ S), M.obj ⟨insert a I.1, h⟩ →ₗ[R] M.obj I}

theorem insertVertex_apply (z : Cochain M) {I : S} (ha : a ∉ I.1) (h : insert a I.1 ∈ S) :
    insertVertex ρ z I = (-1 : ℤ) ^ pos a (insert a I.1) • ρ I h (z ⟨insert a I.1, h⟩) := by
  rw [insertVertex, LinearMap.pi_apply, dite_eq_left ⟨ha, h⟩]
  rfl

theorem insertVertex_apply_of_mem (z : Cochain M) {I : S} (ha : a ∈ I.1) :
    insertVertex ρ z I = 0 := by
  rw [insertVertex, LinearMap.pi_apply, dite_eq_right fun h => h.1 ha, LinearMap.zero_apply]

/-- The insertion of a vertex has the degree `-1`. -/
theorem hasDegree_insertVertex :
    HasDegree (cochains M) (cochains M) (-1) (insertVertex ρ) := by
  intro p z hz
  rw [mem_cochains_iff] at hz ⊢
  intro I hI
  by_cases h : a ∉ I.1 ∧ insert a I.1 ∈ S
  · rw [insertVertex_apply z h.1 h.2, hz, map_zero, smul_zero]
    intro h1
    refine hI ?_
    rw [← h1, ← dim_erase (mem_insert_self a I.1), erase_insert h.1, add_neg_cancel_right]
  · rw [insertVertex, LinearMap.pi_apply, dite_eq_right h, LinearMap.zero_apply]

private theorem sign_insert {i : ι} {I : Finset ι} (hi : i ∈ I) (ha : a ∉ I) :
    (-1 : ℤ) ^ pos i I * (-1) ^ pos a (insert a (I.erase i)) =
      -((-1) ^ pos a (insert a I) * (-1) ^ pos i (insert a I)) := by
  have hia : i ≠ a := fun h => ha (h ▸ hi)
  have h1 := sign_erase (mem_insert_of_mem (b := a) hi) (mem_insert_self a I) hia
  rw [erase_insert ha, erase_insert_of_ne hia.symm] at h1
  have h2 (n : ℕ) : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-1 : ℤ) ^ pos i (insert a I) * (-1) ^ pos i I * h1 -
    (-1 : ℤ) ^ pos i I * (-1) ^ pos a (insert a (I.erase i)) * h2 (pos i (insert a I)) -
      (-1 : ℤ) ^ pos a (insert a I) * (-1) ^ pos i (insert a I) * h2 (pos i I)

/-- **The insertion of a vertex as a homotopy.** Let the maps `ρ I : M (I ∪ {a}) → M I` be natural.
Then the component `I` of `δ (h z) + h (δ z)`, where `h` is the insertion of `a`, is `ρ I` of the
restriction of `z I` to `I ∪ {a}`. If there are `i ∈ I` such that `I \ {i}` is not in `S`, a
condition on `z` is needed for these `i`. -/
theorem cobd_insertVertex_add [S.OrdConnected]
    (hρ : ∀ (I J : S) (h : I ≤ J) (hI : insert a I.1 ∈ S) (hJ : insert a J.1 ∈ S)
      (x : M.obj ⟨insert a I.1, hI⟩), M.map (homOfLE h) (ρ I hI x) =
        ρ J hJ (M.map (homOfLE (show (⟨insert a I.1, hI⟩ : S) ≤ ⟨insert a J.1, hJ⟩ from
          insert_subset_insert a h)) x))
    (z : Cochain M) (I : S) (hI : insert a I.1 ∈ S)
    (hz : ∀ i ∈ I.1, I.1.erase i ∉ S →
      ρ I hI (res M (insert a (I.1.erase i)) ⟨insert a I.1, hI⟩ z) = 0) :
    (cobd M (insertVertex ρ z) + insertVertex ρ (cobd M z)) I =
      ρ I hI (M.map (homOfLE (show I ≤ ⟨insert a I.1, hI⟩ from subset_insert a I.1)) (z I)) := by
  -- the terms of `δ (h z)`
  have h1 (i) (hi : i ∈ I.1) (ha : a ∉ I.1.erase i) : res M (I.1.erase i) I (insertVertex ρ z) =
      (-1 : ℤ) ^ pos a (insert a (I.1.erase i)) •
        ρ I hI (res M (insert a (I.1.erase i)) ⟨insert a I.1, hI⟩ z) := by
    by_cases hS : I.1.erase i ∈ S
    · have hS' : insert a (I.1.erase i) ∈ S := Set.OrdConnected.out ‹_› hS hI
        ⟨subset_insert _ _, insert_subset_insert a (erase_subset i I.1)⟩
      rw [res_apply (I := ⟨_, hS⟩) (erase_subset i I.1), insertVertex_apply z ha hS', map_zsmul,
        hρ _ _ _ hS' hI]
      exact congrArg _ (congrArg _ (res_apply (I := ⟨_, hS'⟩) _ z).symm)
    · rw [res_eq_zero I hS, LinearMap.zero_apply, hz i hi hS, smul_zero]
  have h2 : M.map (homOfLE (show I ≤ ⟨insert a I.1, hI⟩ from subset_insert a I.1)) (z I) =
      res M I ⟨insert a I.1, hI⟩ z :=
    (res_apply (J := ⟨insert a I.1, hI⟩) (subset_insert a I.1) z).symm
  rw [h2, Pi.add_apply, cobd_apply]
  by_cases ha : a ∈ I.1
  · rw [insertVertex_apply_of_mem _ ha, add_zero, sum_eq_single_of_mem a ha]
    · rw [h1 a ha (notMem_erase a I.1), smul_smul, insert_erase ha, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, one_smul]
    · intro i hi hia
      by_cases hS : I.1.erase i ∈ S
      · rw [res_apply (I := ⟨_, hS⟩) (erase_subset i I.1),
          insertVertex_apply_of_mem _ (mem_erase.2 ⟨hia.symm, ha⟩), map_zero, smul_zero]
      · rw [res_eq_zero I hS, LinearMap.zero_apply, smul_zero]
  · rw [insertVertex_apply _ ha hI, cobd_apply, map_sum, sum_insert ha, smul_add, smul_sum,
      ← add_assoc, add_right_comm, ← sum_add_distrib, sum_eq_zero, zero_add]
    · rw [map_zsmul, smul_smul, erase_insert ha, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    · intro i hi
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [h1 i hi fun h => ha (mem_of_mem_erase h), map_zsmul, smul_smul, smul_smul,
        sign_insert hi ha, erase_insert_of_ne hia.symm, neg_smul, neg_add_cancel]

/-- For a simplicial complex the coboundary is zero at the vertices, since the empty set is not a
face. -/
theorem cobd_singleton {K : PreAbstractSimplicialComplex ι} {N : K.faces ⥤ ModuleCat.{w} R} {v : ι}
    (hv : {v} ∈ K.faces) (z : Cochain N) : cobd N z ⟨{v}, hv⟩ = 0 := by
  rw [cobd_apply]
  refine sum_eq_zero fun i hi => ?_
  rw [mem_singleton.1 hi, erase_singleton, res_eq_zero _ fun h =>
    (K.isRelLowerSet_faces h).1.ne_empty rfl, LinearMap.zero_apply, smul_zero]

end FaceDiagram
