/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Lists up to permutation

Context (true and complete): pure mathematics (finite combinatorics). Nothing here concerns
cryptography or security.

## Main statements

* `List.ofFn_perm_ofFn_iff`: two functions on `Fin n` have the same list of values up to the order
  if and only if a permutation of `Fin n` carries one to the other.
* `List.permReps`, `List.card_multisets`: a list of lists without those which are permutations of a
  later one; its length is the number of different multisets. The kernel evaluates it.
* `Function.Surjective.nonempty_equiv`: two surjections with the same fibres have equivalent
  targets.
-/

/-- Two functions on `Fin n` have the same values up to the order if and only if a permutation
carries one to the other. -/
theorem List.ofFn_perm_ofFn_iff {α : Type*} {n : ℕ} {a b : Fin n → α} :
    (List.ofFn a).Perm (List.ofFn b) ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, a i = b (σ i) := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · have hc : ∀ c, Nonempty ({i // a i = c} ≃ {i // b i = c}) := fun c => by
      have h1 := h.count_eq c
      rw [List.count_ofFn, List.count_ofFn] at h1
      refine Fintype.card_eq.mp ?_
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact h1
    let e := Equiv.ofFiberEquiv fun c => (hc c).some
    exact ⟨e, fun i => (Equiv.ofFiberEquiv_map (fun c => (hc c).some) i).symm⟩
  · rintro ⟨σ, h⟩
    rw [show a = b ∘ σ from funext h]
    exact σ.ofFn_comp_perm b

/-- Two surjections with the same fibres have equivalent targets. -/
theorem Function.Surjective.nonempty_equiv {X A B : Type*} {f : X → A} {g : X → B}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) : Nonempty (A ≃ B) := by
  refine ⟨Equiv.ofBijective (fun a => g (Function.surjInv hf a)) ⟨fun a b hab => ?_, fun b => ?_⟩⟩
  · have h1 := (h _ _).mpr hab
    rwa [Function.surjInv_eq hf, Function.surjInv_eq hf] at h1
  · obtain ⟨x, rfl⟩ := hg b
    exact ⟨f x, (h _ _).mp (Function.surjInv_eq hf _)⟩

namespace List
variable {α : Type*} [DecidableEq α]

/-- the lists of `L`, without those which are permutations of a later one -/
def permReps : List (List α) → List (List α)
  | [] => []
  | l :: L => if (permReps L).any fun m => l.isPerm m then permReps L else l :: permReps L

theorem mem_multisets_permReps (L : List (List α)) (m : Multiset α) :
    (∃ l ∈ permReps L, m = ↑l) ↔ ∃ l ∈ L, m = ↑l := by
  induction L with
  | nil => simp [permReps]
  | cons l L ih =>
    rw [permReps]
    split_ifs with h
    · obtain ⟨l', hl', hp⟩ := List.any_eq_true.mp h
      rw [ih, List.exists_mem_cons_iff]
      refine ⟨Or.inr, ?_⟩
      rintro (rfl | h')
      · exact ih.mp ⟨l', hl', Quot.sound (List.isPerm_iff.mp hp)⟩
      · exact h'
    · rw [List.exists_mem_cons_iff, List.exists_mem_cons_iff, ih]

theorem nodup_permReps (L : List (List α)) :
    ((permReps L).map Multiset.ofList).Nodup := by
  induction L with
  | nil => simp [permReps]
  | cons l L ih =>
    rw [permReps]
    split_ifs with h
    · exact ih
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => h ?_, ih⟩
      obtain ⟨l', hl', he⟩ := List.mem_map.mp hm
      exact List.any_eq_true.mpr ⟨l', hl', List.isPerm_iff.mpr (Quotient.exact he.symm)⟩

theorem mem_multisets_iff (L : List (List α)) (m : Multiset α) : (∃ l ∈ L, m = ↑l) ↔
    m ∈ ((permReps L).map Multiset.ofList).toFinset := by
  rw [← mem_multisets_permReps, List.mem_toFinset, List.mem_map]
  simp only [eq_comm]

theorem finite_multisets (L : List (List α)) : Finite {m : Multiset α // ∃ l ∈ L, m = ↑l} :=
  Finite.of_equiv _ (Equiv.subtypeEquivRight (mem_multisets_iff L)).symm

/-- The number of multisets given by the lists of `L`. -/
theorem card_multisets (L : List (List α)) :
    Nat.card {m : Multiset α // ∃ l ∈ L, m = ↑l} = (permReps L).length := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (mem_multisets_iff L)), Nat.card_eq_fintype_card,
    Fintype.card_coe, List.toFinset_card_of_nodup (nodup_permReps L), List.length_map]

end List

/-- The lists of length 2 with entries 0, 1, 2, up to the order: there are 6. -/
example : Nat.card {m : Multiset ℕ // ∃ l ∈ [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [2, 0],
    [2, 1], [2, 2]], m = ↑l} = 6 := by
  rw [List.card_multisets]
  decide
