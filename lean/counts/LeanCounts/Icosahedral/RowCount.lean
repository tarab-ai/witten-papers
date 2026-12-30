/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.PermClasses
import LeanCounts.Icosahedral.Classes
import LeanCounts.Icosahedral.Rows

/-!
# The number of all classes from the 41 rows

Context (true and complete): pure mathematics (homomorphisms of finite groups to matrix groups, in
Lean 4). Nothing here concerns cryptography or security.

Paper: `papers/note-2I-E8/note-2I-E8.tex`, the count in the proof of Theorem 2, for an abstract group
`G` in place of `E₈(ℂ)`, with a subgroup `D r` in place of `[L,L]` and a set `N r` in place of the
normaliser of `L`, for each row `r`.

* `Row.labels`: the choices of one component for each factor; `labels_count`: up to permutations of
  equal factors there are `Row.count r` choices, for each of the 41 rows.
* `ConjBy`: conjugacy by the elements of a set `N`.
* `ComponentsOf`: the classes for one row are the choices of one component for each factor, up to
  permutations of equal factors.
* `card_rowClasses`: then the number of classes for the row is `Row.count r`.
* `card_all_classes`: the number of all classes is the sum over the rows, if each homomorphism
  belongs to exactly one row.

Nothing is assumed: the statements about the groups `D r` are hypotheses of `card_all_classes`.
-/

namespace Counts
open Icosahedral

namespace Icosahedral

/-- the choices of one component for each factor, as lists of types with numbers -/
def Row.labels : Row → List (List (SType × ℕ))
  | [] => [[]]
  | c :: r => (List.range (compNum c.1)).flatMap fun v => (Row.labels r).map ((c.1, v) :: ·)

theorem Row.mem_labels (r : Row) (l : List (SType × ℕ)) : l ∈ r.labels ↔
    ∃ f : Fin r.length → ℕ, (∀ i, f i < compNum (r.get i).1) ∧
      l = List.ofFn fun i => ((r.get i).1, f i) := by
  induction r generalizing l with
  | nil => simp [Row.labels]
  | cons c r ih =>
    rw [Row.labels, List.mem_flatMap]
    constructor
    · rintro ⟨v, hv, hl⟩
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      obtain ⟨f, hf, rfl⟩ := (ih l').mp hl'
      refine ⟨Fin.cons v f, Fin.cases (List.mem_range.mp hv) hf, ?_⟩
      rw [List.ofFn_succ]
      rfl
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f 0, List.mem_range.mpr (hf 0), ?_⟩
      rw [List.ofFn_succ]
      exact List.mem_map.mpr ⟨_, (ih _).mpr ⟨fun i => f i.succ, fun i => hf i.succ, rfl⟩, rfl⟩

/-- For each of the 41 rows the number of choices up to permutations of equal factors is the product
of the numbers `multichoose`. -/
theorem labels_count : rows.all (fun r => (List.permReps r.labels).length == r.count) = true := by
  decide +kernel

end Icosahedral

variable {G : Type*} [Group G]

/-- conjugacy by elements of `N` -/
def ConjBy (N : Set G) {D : Subgroup G} (ρ ρ' : Γ →* D) : Prop :=
  ∃ n ∈ N, ∀ x, n * incl ρ x * n⁻¹ = incl ρ' x

/-- The classes for the row `r` are the choices of one component for each factor, up to permutations
of equal factors: `lab i ρ` is the number of the component of the `i`-th factor. -/
def ComponentsOf (r : Row) (D : Subgroup G) (N : Set G) : Prop :=
  ∃ lab : Fin r.length → (Γ →* D) → ℕ,
    (fun ρ : Γ →* D => fun i => lab i ρ) '' {ρ | (cent ρ).Finite} =
      {f | ∀ i, f i < compNum (r.get i).1} ∧
    ∀ ρ ρ' : Γ →* D, (cent ρ).Finite → (cent ρ').Finite →
      (ConjBy N ρ ρ' ↔ ∃ σ : Equiv.Perm (Fin r.length), ∀ i, (r.get (σ i)).1 = (r.get i).1 ∧
        lab i ρ = lab (σ i) ρ')

/-- the classes in `G` of the homomorphisms to `D` with finite centraliser in `D` -/
def RowClasses (D : Subgroup G) : Type _ :=
  {S : Set (Γ →* G) // ∃ ρ' : Γ →* D, (cent ρ').Finite ∧ S = {σ | (homSetoid G).r (incl ρ') σ}}

/-- The number of classes for one row. -/
theorem card_rowClasses {r : Row} (hr : r ∈ rows) {D : Subgroup G} {N : Set G}
    (hN : ∀ ρ ρ' : Γ →* D, (cent ρ).Finite → (cent ρ').Finite →
      (homSetoid G).r (incl ρ) (incl ρ') → ConjBy N ρ ρ')
    (hc : ComponentsOf r D N) :
    Finite (RowClasses D) ∧ Nat.card (RowClasses D) = r.count := by
  obtain ⟨lab, h1, h2⟩ := hc
  let f : {ρ : Γ →* D // (cent ρ).Finite} → RowClasses D := fun ρ => ⟨_, ρ.1, ρ.2, rfl⟩
  let g : {ρ : Γ →* D // (cent ρ).Finite} → {m : Multiset (SType × ℕ) // ∃ l ∈ r.labels, m = ↑l} :=
    fun ρ => ⟨_, _, (r.mem_labels _).mpr ⟨fun i => lab i ρ.1, by
      have h3 : (fun i => lab i ρ.1) ∈ {f | ∀ i, f i < compNum (r.get i).1} := by
        rw [← h1]; exact ⟨ρ.1, ρ.2, rfl⟩
      exact h3, rfl⟩, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨S, ρ, hρ, rfl⟩
    exact ⟨⟨ρ, hρ⟩, rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨m, l, hl, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := (r.mem_labels l).mp hl
    have h3 : φ ∈ {f | ∀ i, f i < compNum (r.get i).1} := hφ
    rw [← h1] at h3
    obtain ⟨ρ, hρ, rfl⟩ := h3
    exact ⟨⟨ρ, hρ⟩, rfl⟩
  have hfg : ∀ x y, f x = f y ↔ g x = g y := fun x y => by
    have h4 : f x = f y ↔ (homSetoid G).r (incl x.1) (incl y.1) := by
      refine ⟨fun e => ?_, fun e => Subtype.ext (Set.ext fun σ => ?_)⟩
      · have h5 : incl y.1 ∈ (f y).1 := (homSetoid G).refl _
        rwa [← e] at h5
      · exact ⟨fun t => (homSetoid G).trans ((homSetoid G).symm e) t,
          fun t => (homSetoid G).trans e t⟩
    have h5 : (homSetoid G).r (incl x.1) (incl y.1) ↔ ConjBy N x.1 y.1 :=
      ⟨hN _ _ x.2 y.2, fun ⟨n, _, h⟩ => ⟨n, h⟩⟩
    rw [h4, h5, h2 _ _ x.2 y.2, Subtype.ext_iff]
    show _ ↔ (Multiset.ofList _ = Multiset.ofList _)
    rw [Multiset.coe_eq_coe, List.ofFn_perm_ofFn_iff]
    refine exists_congr fun σ => forall_congr' fun i => ?_
    rw [Prod.ext_iff]
    exact and_congr eq_comm Iff.rfl
  obtain ⟨e⟩ := hf.nonempty_equiv hg hfg
  have := List.finite_multisets r.labels
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, List.card_multisets]
  exact beq_iff_eq.mp (List.all_eq_true.mp labels_count r hr)

/-- The number of all classes: if each homomorphism `Γ → G` belongs to exactly one row of the list
`rs`, two homomorphisms for the same row which are conjugate in `G` are conjugate by an element of
`N r`, and `ComponentsOf` holds for each row, then the number of classes is the sum of the numbers
of the rows. -/
theorem card_all_classes {rs : List Row} (hrs : ∀ r ∈ rs, r ∈ rows) (hnd : rs.Nodup)
    (D : Row → Subgroup G) (N : Row → Set G)
    (h1 : ∀ ρ : Γ →* G, ∃! r : Row, r ∈ rs ∧
      ∃ ρ' : Γ →* D r, (cent ρ').Finite ∧ (homSetoid G).r ρ (incl ρ'))
    (h2 : ∀ r ∈ rs, ∀ ρ ρ' : Γ →* D r, (cent ρ).Finite → (cent ρ').Finite →
      (homSetoid G).r (incl ρ) (incl ρ') → ConjBy (N r) ρ ρ')
    (h3 : ∀ r ∈ rs, ComponentsOf r (D r) (N r)) :
    Nat.card {S : Set (Γ →* G) // ∃ ρ, S = {ρ' | (homSetoid G).r ρ ρ'}} =
      (rs.map Row.count).sum := by
  have hR := fun r : rs.toFinset => card_rowClasses (hrs r.1 (List.mem_toFinset.mp r.2))
    (h2 r.1 (List.mem_toFinset.mp r.2)) (h3 r.1 (List.mem_toFinset.mp r.2))
  have hfin : ∀ r : rs.toFinset, Finite (RowClasses (D r.1)) := fun r => (hR r).1
  let F : (Σ r : rs.toFinset, RowClasses (D r.1)) →
      {S : Set (Γ →* G) // ∃ ρ, S = {ρ' | (homSetoid G).r ρ ρ'}} :=
    fun p => ⟨p.2.1, incl p.2.2.choose, p.2.2.choose_spec.2⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨⟨r, hr⟩, S, ρ, hρ, rfl⟩ ⟨⟨r', hr'⟩, S', ρ', hρ', rfl⟩ h
      have h4 : {σ | (homSetoid G).r (incl ρ) σ} = {σ | (homSetoid G).r (incl ρ') σ} :=
        congrArg Subtype.val h
      have h5 : (homSetoid G).r (incl ρ) (incl ρ') := by
        have h6 : incl ρ' ∈ {σ | (homSetoid G).r (incl ρ') σ} := (homSetoid G).refl _
        rwa [← h4] at h6
      obtain rfl : r = r' := (h1 (incl ρ)).unique
        ⟨List.mem_toFinset.mp hr, ρ, hρ, (homSetoid G).refl _⟩
        ⟨List.mem_toFinset.mp hr', ρ', hρ', h5⟩
      exact congrArg (Sigma.mk _) (Subtype.ext h4)
    · rintro ⟨S, ρ, rfl⟩
      obtain ⟨r, ⟨hr, ρ', hρ', hc⟩, -⟩ := h1 ρ
      refine ⟨⟨⟨r, List.mem_toFinset.mpr hr⟩, _, ρ', hρ', rfl⟩, Subtype.ext (Set.ext fun σ => ?_)⟩
      exact ⟨fun t => (homSetoid G).trans hc t,
        fun t => (homSetoid G).trans ((homSetoid G).symm hc) t⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sigma,
    Finset.sum_congr rfl fun r _ => (hR r).2, Finset.sum_coe_sort rs.toFinset Row.count,
    List.sum_toFinset _ hnd]

end Counts
