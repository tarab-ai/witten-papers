-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.Order

/-!
# Fans and sets of vacua

A fan of the positive half-plane from `i` to `j` is determined by the set of its interior vacua, which can be
any set of lower vacua between `i` and `j` in the order `0, F₁, 1, F₂, 2, …`; for the negative half-plane it
can be any set of upper vacua between `j` and `i`.
-/

open Thimbles.Model

namespace Thimbles.Rot

variable {N : ℕ} {f : Fin N → ℤ} {vis : Fin N → Prop} {i j : Fin N}

/-- The interior vacua of the sequence `i :: t`. -/
def inner (t : List (Fin N)) : Finset (Fin N) := t.dropLast.toFinset

/-- The vacua that can stand in the interior of a sequence from `i` to `j`. -/
def room (f : Fin N → ℤ) (vis : Fin N → Prop) [DecidablePred vis] (i j : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun m => f i < f m ∧ f m < f j ∧ vis m

lemma last_eq_getLast {t : List (Fin N)} (h : t ≠ []) : last i t = t.getLast h := by
  unfold last
  rw [List.getLast_cons h]

lemma Mono.dropLast_append {t : List (Fin N)} (hl : last i t = j) (hne : t ≠ []) :
    t.dropLast ++ [j] = t := by
  rw [← hl, last_eq_getLast hne]
  exact List.dropLast_append_getLast hne

lemma mono_append_iff {l : List (Fin N)} :
    Mono f vis i (l ++ [j]) ↔ f i < f j ∧ l.Pairwise (fun a b => f a < f b) ∧
      ∀ m ∈ l, f i < f m ∧ f m < f j ∧ vis m := by
  unfold Mono
  rw [List.dropLast_concat, ← List.cons_append, List.pairwise_append, List.pairwise_cons]
  simp only [List.mem_singleton, forall_eq]
  simp only [List.mem_cons]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, -, h3⟩, h4⟩
    exact ⟨h3 i (Or.inl rfl), h2, fun m hm => ⟨h1 m hm, h3 m (Or.inr hm), h4 m hm⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨⟨fun m hm => (h3 m hm).1, h2⟩, List.pairwise_singleton _ _, ?_⟩, fun m hm => (h3 m hm).2.2⟩
    rintro a (rfl | ha)
    · exact h1
    · exact (h3 a ha).2.1

lemma nodup_of_pairwise {l : List (Fin N)} (h : l.Pairwise fun a b => f a < f b) : l.Nodup :=
  h.imp fun {a b} hab he => by rw [he] at hab; exact lt_irrefl _ hab

/-- Two increasing lists with the same elements are equal. -/
lemma eq_of_toFinset {l l' : List (Fin N)} (h : l.Pairwise fun a b => f a < f b)
    (h' : l'.Pairwise fun a b => f a < f b) (he : l.toFinset = l'.toFinset) : l = l' := by
  have hp : l.Perm l' := (List.perm_ext_iff_of_nodup (nodup_of_pairwise h) (nodup_of_pairwise h')).mpr
    fun a => by rw [← List.mem_toFinset, he, List.mem_toFinset]
  exact hp.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _)) h h'

/-- Every set can be listed in increasing order. -/
lemma exists_list (hf : Function.Injective f) (S : Finset (Fin N)) :
    ∃ l : List (Fin N), l.Pairwise (fun a b => f a < f b) ∧ l.toFinset = S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨m, hm, hmin⟩ := S.exists_min_image f hS
      obtain ⟨l, h1, h2⟩ := ih (S.erase m) (Finset.erase_ssubset hm)
      refine ⟨m :: l, List.pairwise_cons.mpr ⟨fun a ha => ?_, h1⟩, ?_⟩
      · have h3 : a ∈ S.erase m := by rw [← h2]; exact List.mem_toFinset.mpr ha
        obtain ⟨h4, h5⟩ := Finset.mem_erase.mp h3
        exact lt_of_le_of_ne (hmin a h5) fun h => h4 (hf h).symm
      · rw [List.toFinset_cons, h2, Finset.insert_erase hm]
    · exact ⟨[], List.Pairwise.nil, by simp [Finset.not_nonempty_iff_eq_empty.mp hS]⟩

/-- `S` listed in increasing order. -/
noncomputable def listOf (hf : Function.Injective f) (S : Finset (Fin N)) : List (Fin N) :=
  (exists_list hf S).choose

lemma listOf_pairwise (hf : Function.Injective f) (S : Finset (Fin N)) :
    (listOf hf S).Pairwise fun a b => f a < f b := (exists_list hf S).choose_spec.1

lemma listOf_toFinset (hf : Function.Injective f) (S : Finset (Fin N)) :
    (listOf hf S).toFinset = S := (exists_list hf S).choose_spec.2

lemma inner_append {l : List (Fin N)} : inner (l ++ [j]) = l.toFinset := by
  rw [inner, List.dropLast_concat]

variable [DecidablePred vis]

lemma mem_room {m : Fin N} : m ∈ room f vis i j ↔ f i < f m ∧ f m < f j ∧ vis m := by simp [room]

lemma Mono.inner_subset {t : List (Fin N)} (h : Mono f vis i t) (hl : last i t = j) :
    inner t ⊆ room f vis i j := by
  rcases eq_or_ne t [] with rfl | hne
  · simp [inner]
  · rw [← Mono.dropLast_append hl hne] at h ⊢
    intro m hm
    rw [inner_append, List.mem_toFinset] at hm
    exact mem_room.mpr ((mono_append_iff.mp h).2.2 m hm)

/-- The sequence with a given set of interior vacua. -/
lemma mono_listOf (hf : Function.Injective f) (hij : f i < f j) {S : Finset (Fin N)}
    (hS : S ⊆ room f vis i j) : Mono f vis i (listOf hf S ++ [j]) := by
  refine mono_append_iff.mpr ⟨hij, listOf_pairwise hf S, fun m hm => mem_room.mp (hS ?_)⟩
  rw [← listOf_toFinset hf S]; exact List.mem_toFinset.mpr hm

omit [DecidablePred vis] in
lemma Mono.eq_listOf (hf : Function.Injective f) (hij : f i < f j) {t : List (Fin N)}
    (h : Mono f vis i t) (hl : last i t = j) : listOf hf (inner t) ++ [j] = t := by
  have hne : t ≠ [] := by rintro rfl; rw [last_nil] at hl; rw [hl] at hij; exact lt_irrefl _ hij
  have h1 := Mono.dropLast_append hl hne
  refine Eq.trans (congrArg (· ++ [j]) ?_) h1
  refine eq_of_toFinset (listOf_pairwise hf _) ?_ (listOf_toFinset hf _)
  rw [← h1] at h
  have := (mono_append_iff.mp h).2.1
  exact this

/-- Removing an interior vacuum. -/
lemma inner_eraseIdx {t : List (Fin N)} (hnd : t.dropLast.Nodup) {n : ℕ} (hn : n + 1 < t.length) :
    inner (t.eraseIdx n) = (inner t).erase (t[n]'(by omega)) := by
  have h1 : (t.eraseIdx n).dropLast = t.dropLast.eraseIdx n := by
    obtain ⟨l, a, rfl⟩ : ∃ l a, t = l ++ [a] := ⟨t.dropLast, t.getLast (by rintro rfl; simp at hn),
      (List.dropLast_append_getLast _).symm⟩
    have h2 : n < l.length := by simpa using hn
    rw [List.eraseIdx_append_of_lt_length h2, List.dropLast_concat, List.dropLast_concat]
  have h3 : n < t.dropLast.length := by simp; omega
  have h4 : t.dropLast[n]'h3 = t[n]'(by omega) := by simp
  unfold inner
  rw [h1, ← h4]
  ext m
  rw [List.mem_toFinset, Finset.mem_erase, List.mem_toFinset, ← hnd.erase_getElem n h3, hnd.mem_erase_iff]

/-- The sum over the interior places is the sum over the interior vacua. -/
lemma sum_places {M : Type*} [AddCommMonoid M] {t : List (Fin N)} (hnd : t.dropLast.Nodup)
    (F : ℕ → Fin N → M) : ∑ n : Fin (t.length - 1), F n (t[(n : ℕ)]'(by omega)) =
      ∑ m ∈ inner t, F (t.dropLast.idxOf m) m := by
  refine Finset.sum_bij (fun n _ => t[(n : ℕ)]'(by omega)) ?_ ?_ ?_ ?_
  · intro n _
    rw [inner, List.mem_toFinset]
    have h3 : (n : ℕ) < t.dropLast.length := by simp
    have h4 : t.dropLast[(n : ℕ)]'h3 = t[(n : ℕ)]'(by omega) := by simp
    rw [← h4]; exact List.getElem_mem h3
  · intro n _ n' _ h
    have h3 : (n : ℕ) < t.dropLast.length := by simp
    have h3' : (n' : ℕ) < t.dropLast.length := by simp
    have h4 : t.dropLast[(n : ℕ)]'h3 = t[(n : ℕ)]'(by omega) := by simp
    have h4' : t.dropLast[(n' : ℕ)]'h3' = t[(n' : ℕ)]'(by omega) := by simp
    rw [← h4, ← h4'] at h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
  · intro m hm
    rw [inner, List.mem_toFinset] at hm
    obtain ⟨n, hn, h⟩ := List.getElem_of_mem hm
    exact ⟨⟨n, by simpa using hn⟩, Finset.mem_univ _, by rw [← h]; simp⟩
  · intro n _
    have h3 : (n : ℕ) < t.dropLast.length := by simp
    have h4 : t.dropLast[(n : ℕ)]'h3 = t[(n : ℕ)]'(by omega) := by simp
    rw [← h4, hnd.idxOf_getElem]

end Thimbles.Rot
