/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanCounts.Icosahedral.TypeD

/-!
# Counting classes of homomorphisms through subgroups

Context (true and complete): pure mathematics (homomorphisms of finite groups to matrix groups, in
Lean 4). Nothing here concerns cryptography or security.

Paper: `papers/note-2I-E8/note-2I-E8.tex`, the counts in the proof of Theorem 1, for an abstract
group `G` in place of `E₈(ℂ)`. `Γ` is `SL(2,5)`.

* `compCongr`, `compProd`: the classes with finite centraliser for isomorphic groups, and
  `Comp (G × H) = Comp G × Comp H`.
* `ClassesOf`: the classes of homomorphisms `Γ → G` with a given property.
* `card_classesOf_le`: if each homomorphism with the property is conjugate to one with finite
  centraliser in a member of a finite family of subgroups, the number of classes is at most the sum
  of the numbers for the subgroups.
* `card_classesOf_eq`: this bound together with the same number of homomorphisms which are not
  conjugate.
* `card_comp_maximal`: the numbers `0, 0, 0, 4, 2, 4, 4, 2` for the eight maximal Levi subgroups,
  from their structure.

Nothing is assumed: the structure of the groups enters `card_comp_maximal` as hypotheses.
-/

namespace Counts
open Icosahedral Matrix

variable {G H : Type*} [Group G] [Group H]

/-- the class of a homomorphism with finite centraliser -/
def Comp.mk (ρ : Γ →* G) (h : (cent ρ).Finite) : Comp G :=
  ⟨{ρ' | (homSetoid G).r ρ ρ'}, ρ, h, rfl⟩

theorem Comp.mk_eq_iff {ρ ρ' : Γ →* G} {h : (cent ρ).Finite} {h' : (cent ρ').Finite} :
    Comp.mk ρ h = Comp.mk ρ' h' ↔ (homSetoid G).r ρ ρ' := by
  refine ⟨fun e => ?_, fun e => Subtype.ext (Set.ext fun σ => ?_)⟩
  · have h1 : ρ' ∈ (Comp.mk ρ' h').1 := (homSetoid G).refl ρ'
    rwa [← e] at h1
  · exact ⟨fun t => (homSetoid G).trans ((homSetoid G).symm e) t, fun t => (homSetoid G).trans e t⟩

theorem Comp.exists_mk (c : Comp G) : ∃ ρ h, c = Comp.mk ρ h := by
  obtain ⟨S, ρ, h, rfl⟩ := c
  exact ⟨ρ, h, rfl⟩

/-- Isomorphic groups have the same number of classes with finite centraliser. -/
theorem compCongr (e : G ≃* H) : Nonempty (Comp G ≃ Comp H) := by
  choose r hr hrc using fun c : Comp G => c.exists_mk
  refine comp_equiv (fun c => e.toMonoidHom.comp (r c)) (fun c => ?_) (fun c d h => ?_)
    fun ρ h => ?_
  · refine ((hr c).image e).subset fun a ha => ⟨e.symm a, fun x => e.injective ?_, by simp⟩
    simpa using ha x
  · obtain ⟨a, ha⟩ := h
    rw [hrc c, hrc d, Comp.mk_eq_iff]
    exact ⟨e.symm a, fun x => e.injective (by simpa using ha x)⟩
  · have hf : (cent (e.symm.toMonoidHom.comp ρ)).Finite := by
      refine (h.image e.symm).subset fun a ha => ⟨e a, fun x => e.symm.injective ?_, by simp⟩
      simpa using ha x
    refine ⟨Comp.mk _ hf, ?_⟩
    obtain ⟨a, ha⟩ := Comp.mk_eq_iff.mp (hrc (Comp.mk _ hf)).symm
    exact ⟨e a, fun x => by simpa using congrArg e (ha x)⟩

theorem cent_prod (ρ : Γ →* G) (σ : Γ →* H) : cent (ρ.prod σ) = cent ρ ×ˢ cent σ := by
  ext c
  simp only [cent, Set.mem_ofPred_eq, Set.mem_prod, MonoidHom.prod_apply, Prod.ext_iff,
    Prod.fst_mul, Prod.snd_mul, forall_and]

theorem cent_prod_finite_iff {ρ : Γ →* G} {σ : Γ →* H} :
    (cent (ρ.prod σ)).Finite ↔ (cent ρ).Finite ∧ (cent σ).Finite := by
  have h1 : (cent ρ).Nonempty := ⟨1, fun x => by simp⟩
  have h2 : (cent σ).Nonempty := ⟨1, fun x => by simp⟩
  rw [cent_prod]
  exact ⟨fun h => ⟨h.of_prod_left h2, h.of_prod_right h1⟩, fun h => h.1.prod h.2⟩

/-- The classes for a product are the pairs of classes. -/
theorem compProd (G H : Type*) [Group G] [Group H] :
    Nonempty (Comp G × Comp H ≃ Comp (G × H)) := by
  choose r hr hrc using fun c : Comp G => c.exists_mk
  choose s hs hsc using fun c : Comp H => c.exists_mk
  refine comp_equiv (fun c => (r c.1).prod (s c.2)) (fun c => ?_) (fun c d h => ?_) fun ρ h => ?_
  · exact cent_prod_finite_iff.mpr ⟨hr _, hs _⟩
  · obtain ⟨a, ha⟩ := h
    refine Prod.ext ?_ ?_
    · rw [hrc c.1, hrc d.1, Comp.mk_eq_iff]
      exact ⟨a.1, fun x => congrArg Prod.fst (ha x)⟩
    · rw [hsc c.2, hsc d.2, Comp.mk_eq_iff]
      exact ⟨a.2, fun x => congrArg Prod.snd (ha x)⟩
  · have hρ : ((MonoidHom.fst G H).comp ρ).prod ((MonoidHom.snd G H).comp ρ) = ρ :=
      MonoidHom.ext fun x => rfl
    rw [← hρ, cent_prod_finite_iff] at h
    refine ⟨(Comp.mk _ h.1, Comp.mk _ h.2), ?_⟩
    obtain ⟨a, ha⟩ := Comp.mk_eq_iff.mp (hrc (Comp.mk _ h.1)).symm
    obtain ⟨b, hb⟩ := Comp.mk_eq_iff.mp (hsc (Comp.mk _ h.2)).symm
    exact ⟨(a, b), fun x => Prod.ext (ha x) (hb x)⟩

theorem card_comp_congr (e : G ≃* H) : Nat.card (Comp G) = Nat.card (Comp H) :=
  Nat.card_congr (compCongr e).some

/-- `Comp (G × H) = Comp G × Comp H`, for the numbers. -/
theorem card_comp_prod (G H : Type*) [Group G] [Group H] :
    Nat.card (Comp (G × H)) = Nat.card (Comp G) * Nat.card (Comp H) := by
  rw [← Nat.card_congr (compProd G H).some, Nat.card_prod]

/-! ## Classes with a property -/

/-- a homomorphism to a subgroup, as a homomorphism to the group -/
def incl {D : Subgroup G} (ρ : Γ →* D) : Γ →* G := D.subtype.comp ρ

/-- The classes of homomorphisms `Γ → G` with the property `P`. -/
def ClassesOf (P : (Γ →* G) → Prop) : Type _ :=
  {S : Set (Γ →* G) // ∃ ρ, P ρ ∧ S = {ρ' | (homSetoid G).r ρ ρ'}}

/-- the class of a homomorphism with the property `P` -/
def ClassesOf.mk {P : (Γ →* G) → Prop} (ρ : Γ →* G) (h : P ρ) : ClassesOf P :=
  ⟨{ρ' | (homSetoid G).r ρ ρ'}, ρ, h, rfl⟩

theorem ClassesOf.mk_eq_iff {P : (Γ →* G) → Prop} {ρ ρ' : Γ →* G} {h : P ρ} {h' : P ρ'} :
    ClassesOf.mk ρ h = ClassesOf.mk ρ' h' ↔ (homSetoid G).r ρ ρ' := by
  refine ⟨fun e => ?_, fun e => Subtype.ext (Set.ext fun σ => ?_)⟩
  · have h1 : ρ' ∈ (ClassesOf.mk ρ' h').1 := (homSetoid G).refl ρ'
    rwa [← e] at h1
  · exact ⟨fun t => (homSetoid G).trans ((homSetoid G).symm e) t, fun t => (homSetoid G).trans e t⟩

theorem ClassesOf.exists_mk {P : (Γ →* G) → Prop} (c : ClassesOf P) :
    ∃ ρ h, c = ClassesOf.mk ρ h := by
  obtain ⟨S, ρ, h, rfl⟩ := c
  exact ⟨ρ, h, rfl⟩

/-- homomorphisms to a subgroup which are conjugate in the subgroup are conjugate in the group -/
theorem incl_conj {D : Subgroup G} {ρ ρ' : Γ →* D} (h : (homSetoid D).r ρ ρ') :
    (homSetoid G).r (incl ρ) (incl ρ') := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun x => congrArg Subtype.val (hc x)⟩

/-- The upper bound: if each homomorphism with the property `P` is conjugate to a homomorphism with
finite centraliser in one of the subgroups `D i`, the number of classes is at most the sum of the
numbers for the `D i`. -/
theorem card_classesOf_le {ι : Type*} [Fintype ι] (P : (Γ →* G) → Prop) (D : ι → Subgroup G)
    (hP : ∀ ρ, P ρ → ∃ (i : ι) (ρ' : Γ →* D i), (cent ρ').Finite ∧ (homSetoid G).r ρ (incl ρ'))
    (hD : ∀ i, Finite (Comp (D i))) :
    Finite (ClassesOf P) ∧ Nat.card (ClassesOf P) ≤ ∑ i, Nat.card (Comp (D i)) := by
  have hex : ∀ c : ClassesOf P, ∃ p : Σ i, Comp (D i),
      c.1 = {σ | ∃ τ ∈ p.2.1, (homSetoid G).r (incl τ) σ} := fun c => by
    obtain ⟨ρ, h, rfl⟩ := c.exists_mk
    obtain ⟨i, ρ', h1, h2⟩ := hP ρ h
    refine ⟨⟨i, Comp.mk ρ' h1⟩, Set.ext fun σ => ⟨fun hσ => ?_, ?_⟩⟩
    · exact ⟨ρ', (homSetoid _).refl ρ', (homSetoid G).trans ((homSetoid G).symm h2) hσ⟩
    · rintro ⟨τ, hτ, hσ⟩
      exact (homSetoid G).trans h2 ((homSetoid G).trans (incl_conj hτ) hσ)
  choose f hf using hex
  have hinj : Function.Injective f := fun c d h => Subtype.ext (by rw [hf c, hf d, h])
  have hfin : Finite (Σ i, Comp (D i)) := inferInstance
  refine ⟨Finite.of_injective f hinj, (Nat.card_le_card_of_injective f hinj).trans_eq ?_⟩
  rw [Nat.card_sigma]

/-- The number of classes with the property `P`, if there are `n` homomorphisms with the property of
which no two are conjugate, and at most `n` classes. Each homomorphism with the property is then
conjugate to one of them. -/
theorem card_classesOf_eq {n : ℕ} (P : (Γ →* G) → Prop) (r : Fin n → (Γ →* G)) (hP : ∀ i, P (r i))
    (hr : ∀ i j, i ≠ j → ¬(homSetoid G).r (r i) (r j)) (hf : Finite (ClassesOf P))
    (hn : Nat.card (ClassesOf P) ≤ n) :
    Nat.card (ClassesOf P) = n ∧ ∀ ρ, P ρ → ∃ i, (homSetoid G).r (r i) ρ := by
  let g : Fin n → ClassesOf P := fun i => ClassesOf.mk (r i) (hP i)
  have hg : Function.Injective g := fun i j h => by
    by_contra hij
    exact hr i j hij (ClassesOf.mk_eq_iff.mp h)
  have h1 : n ≤ Nat.card (ClassesOf P) := by
    simpa using Nat.card_le_card_of_injective g hg
  have h2 : Nat.card (ClassesOf P) = n := le_antisymm hn h1
  refine ⟨h2, fun ρ hρ => ?_⟩
  have hb : Function.Bijective g :=
    (Nat.bijective_iff_injective_and_card g).mpr ⟨hg, by rw [h2, Nat.card_fin]⟩
  obtain ⟨i, hi⟩ := hb.2 (ClassesOf.mk ρ hρ)
  exact ⟨i, ClassesOf.mk_eq_iff.mp hi⟩

/-! ## The eight maximal Levi subgroups -/

/-- there are at most `n` classes with finite centraliser -/
def CompLe (G : Type*) [Group G] (n : ℕ) : Prop := Finite (Comp G) ∧ Nat.card (Comp G) ≤ n

theorem CompLe.congr {n : ℕ} (e : Nonempty (G ≃* H)) (h : CompLe H n) : CompLe G n :=
  have := h.1
  ⟨Finite.of_equiv _ (compCongr e.some).some.symm, (card_comp_congr e.some).trans_le h.2⟩

theorem CompLe.prod {m n : ℕ} (h : CompLe G m) (h' : CompLe H n) : CompLe (G × H) (m * n) :=
  have := h.1
  have := h'.1
  ⟨Finite.of_equiv _ (compProd G H).some, (card_comp_prod G H).trans_le (Nat.mul_le_mul h.2 h'.2)⟩

theorem compLe_SL (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 8) :
    CompLe (SpecialLinearGroup (Fin n) ℂ) ([2, 2, 2, 1, 1, 0, 0].getD (n - 2) 0) :=
  ⟨finite_comp_SL (by omega), (comp_SL n hn hn').le⟩

theorem compLe_cover (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 7) (h : IsCover (2 * n) G) :
    CompLe G ([4, 2, 3, 0].getD (n - 4) 0) :=
  have h1 := comp_cover_le h (finite_comp_SO n hn hn')
  ⟨h1.1, h1.2.trans (comp_SO n hn hn').le⟩

theorem compLe_of_card {n : ℕ} (hn : n ≠ 0) (h : Nat.card (Comp G) = n) : CompLe G n :=
  ⟨(Nat.card_ne_zero.mp (h ▸ hn)).2, h.le⟩

/-- The numbers of classes for the derived groups of the eight maximal Levi subgroups. `K₅`, `K₆`
are the factors of type `D₅` and `E₆`. For `D₇` and `D₅` only the upper bound is used. -/
theorem card_comp_maximal {D : Fin 8 → Type*} [∀ i, Group (D i)] {K₅ K₆ : Type*} [Group K₅]
    [Group K₆] (h0 : IsCover 14 (D 0)) (h1 : Nonempty (D 1 ≃* SpecialLinearGroup (Fin 8) ℂ))
    (h2 : Nonempty (D 2 ≃* SpecialLinearGroup (Fin 2) ℂ × SpecialLinearGroup (Fin 7) ℂ))
    (h3 : Nonempty (D 3 ≃* SpecialLinearGroup (Fin 3) ℂ × SpecialLinearGroup (Fin 2) ℂ ×
      SpecialLinearGroup (Fin 5) ℂ))
    (h4 : Nonempty (D 4 ≃* SpecialLinearGroup (Fin 5) ℂ × SpecialLinearGroup (Fin 4) ℂ))
    (h5 : IsCover 10 K₅) (h5' : Nonempty (D 5 ≃* K₅ × SpecialLinearGroup (Fin 3) ℂ))
    (h6 : Nonempty (D 6 ≃* K₆ × SpecialLinearGroup (Fin 2) ℂ)) (h6' : Nat.card (Comp K₆) = 2)
    (h7 : Nat.card (Comp (D 7)) = 2) (i : Fin 8) :
    CompLe (D i) (![0, 0, 0, 4, 2, 4, 4, 2] i) := by
  have hSL := compLe_SL
  fin_cases i
  · exact compLe_cover 7 (by norm_num) (by norm_num) h0
  · exact (hSL 8 (by norm_num) (by norm_num)).congr h1
  · exact ((hSL 2 (by norm_num) (by norm_num)).prod (hSL 7 (by norm_num) (by norm_num))).congr h2
  · exact ((hSL 3 (by norm_num) (by norm_num)).prod
      ((hSL 2 (by norm_num) (by norm_num)).prod (hSL 5 (by norm_num) (by norm_num)))).congr h3
  · exact ((hSL 5 (by norm_num) (by norm_num)).prod (hSL 4 (by norm_num) (by norm_num))).congr h4
  · exact ((compLe_cover 5 (by norm_num) (by norm_num) h5).prod
      (hSL 3 (by norm_num) (by norm_num))).congr h5'
  · exact ((compLe_of_card (by norm_num) h6').prod
      (hSL 2 (by norm_num) (by norm_num))).congr h6
  · exact compLe_of_card (by norm_num) h7

theorem sum_maximal : ∑ i, (![0, 0, 0, 4, 2, 4, 4, 2] : Fin 8 → ℕ) i = 16 := by decide

end Counts
