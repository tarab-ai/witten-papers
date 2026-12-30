/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanCounts.Icosahedral.RowCount

/-!
# Examples: all classes of homomorphisms from `SL(2,5)` to `SL_2(ℂ)`

Context (true and complete): pure mathematics (homomorphisms of finite groups to matrix groups, in
Lean 4). Nothing here concerns cryptography or security.

The hypotheses of the counting theorems can hold.

* `card_all_SL_two`: `card_all_classes` for `SL_2(ℂ)` in place of `E₈(ℂ)`, with the rows `[]` (the
  trivial homomorphism) and `A₁` (the two irreducible ones): `1 + 2 = 3` classes.
* `compLe_example`: `card_comp_maximal` for a family of eight matrix groups.
-/

namespace Counts.Examples
open Counts Icosahedral Matrix Representation

theorem sum_nine (f : Fin 9 → ℕ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- Nine numbers `m i` with `Σ m i dim i = 2`: one of the two representations of dimension 2, or
twice the trivial one. -/
theorem mult_two {m : Fin 9 → ℕ} (h : 2 = ∑ i, m i * dm i) :
    ∑ i, m i * m i = 1 ∨ (m 0 = 2 ∧ ∀ i, i ≠ 0 → m i = 0) := by
  have h1 : 2 = m 0 * 1 + m 1 * 2 + m 2 * 2 + m 3 * 3 + m 4 * 3 + m 5 * 4 + m 6 * 4 + m 7 * 5 +
      m 8 * 6 := h.trans (sum_nine _)
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ : m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0 ∧ m 6 = 0 ∧ m 7 = 0 ∧ m 8 = 0 := by
    omega
  rcases (by omega : (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1) ∨
    (m 0 = 2 ∧ m 1 = 0 ∧ m 2 = 0)) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact Or.inl (by simp only [sum_nine, a, b, c, h3, h4, h5, h6, h7, h8])
  · exact Or.inl (by simp only [sum_nine, a, b, c, h3, h4, h5, h6, h7, h8])
  · refine Or.inr ⟨a, fun i hi => ?_⟩
    fin_cases i
    exacts [absurd rfl hi, b, c, h3, h4, h5, h6, h7, h8]

/-- A homomorphism to `SL_2(ℂ)` has finite centraliser or is trivial. -/
theorem finite_or_eq_one (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) : (cent ρ).Finite ∨ ρ = 1 := by
  have h1 := finrank_eq_sum (ofMat (mat ρ))
  rw [Module.finrank_fin_fun] at h1
  rcases mult_two h1 with h | ⟨h, h'⟩
  · exact Or.inl (finite_of_hom_eq_one (by norm_num) ((hom_eq_sum _ _).trans h))
  · right
    obtain ⟨c, hc⟩ := conj_SL (n := 2) (by norm_num) (ρ := 1) (ρ' := ρ) fun x => by
      rw [← ofMat_char (mat ρ), char_eq, Fin.sum_univ_succ, h, Finset.sum_eq_zero fun i _ => by
        rw [h' _ (Fin.succ_ne_zero i), Nat.cast_zero, zero_mul], add_zero,
        show tab 0 (cl x) = (1, 0) by generalize cl x = c; revert c; decide, val_int]
      show (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = _
      simp
    ext1 x
    rw [← hc x]
    simp

/-- The trivial homomorphism to `SL_2(ℂ)` has infinite centraliser. -/
theorem cent_one_infinite : ¬(cent (1 : Γ →* SpecialLinearGroup (Fin 2) ℂ)).Finite := fun h => by
  rw [cent_finite_iff (by norm_num)] at h
  let U : Submodule ℂ (Fin 2 → ℂ) := LinearMap.ker (LinearMap.proj 1)
  rcases h U (fun x v hv => by simpa using hv) with h | h
  · have h1 : ![(1 : ℂ), 0] ∈ U := by simp [U]
    rw [h, Submodule.mem_bot] at h1
    simpa using congrFun h1 0
  · have h1 : ![(0 : ℂ), 1] ∈ U := by rw [h]; exact Submodule.mem_top
    simp [U] at h1

/-- the subgroups for the two rows -/
def exD : Row → Subgroup (SpecialLinearGroup (Fin 2) ℂ)
  | [] => ⊥
  | _ :: _ => ⊤

/-- the two rows -/
def exRows : List Row := [[], [(.A 1, [0])]]

theorem exRows_spec : (∀ r ∈ exRows, r ∈ rows) ∧ exRows.Nodup := by decide +kernel

/-- For a row with one factor `ComponentsOf` follows from the number of classes. -/
theorem componentsOf_single {G : Type*} [Group G] {t : SType} {l : List (Fin 8)} {D : Subgroup G}
    {N : Set G} (h0 : compNum t ≠ 0) (h : Nat.card (Comp D) = compNum t)
    (hN : ∀ ρ ρ' : Γ →* D, ConjBy N ρ ρ' ↔ (homSetoid D).r ρ ρ') :
    ComponentsOf [(t, l)] D N := by
  classical
  have : Finite (Comp D) := (Nat.card_ne_zero.mp (h ▸ h0)).2
  let e : Comp D ≃ Fin (compNum t) := Finite.equivFinOfCardEq h
  obtain ⟨L, hL⟩ : ∃ L : (Γ →* D) → ℕ, ∀ ρ (hρ : (cent ρ).Finite), L ρ = e (Comp.mk ρ hρ) :=
    ⟨fun ρ => if hρ : (cent ρ).Finite then e (Comp.mk ρ hρ) else 0, fun ρ hρ => dite_eq_left hρ⟩
  refine ⟨fun _ => L, Set.ext fun f => ⟨?_, fun hf => ?_⟩, fun ρ ρ' hρ hρ' => ?_⟩
  · rintro ⟨ρ, hρ, rfl⟩ i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (hL ρ hρ).trans_lt (e _).2
  · obtain ⟨ρ, hρ, hc⟩ := (e.symm ⟨f (0 : Fin 1), hf (0 : Fin 1)⟩).exists_mk
    refine ⟨ρ, hρ, funext fun i => ?_⟩
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (hL ρ hρ).trans (by rw [← hc, Equiv.apply_symm_apply])
  · rw [hN, ← Comp.mk_eq_iff (h := hρ) (h' := hρ')]
    refine ⟨fun h => ⟨1, fun i => ⟨rfl, ?_⟩⟩, fun ⟨σ, h⟩ => e.injective (Fin.ext ?_)⟩
    · exact (hL ρ hρ).trans (by rw [h]; exact (hL ρ' hρ').symm)
    · rw [← hL ρ hρ, ← hL ρ' hρ']
      exact (h (0 : Fin 1)).2

theorem cent_top_finite_iff {G : Type*} [Group G] (ρ : Γ →* (⊤ : Subgroup G)) :
    (cent ρ).Finite ↔ (cent (incl ρ)).Finite := by
  have h : (fun c : (⊤ : Subgroup G) => c.1) '' cent ρ = cent (incl ρ) := by
    ext c
    refine ⟨?_, fun hc => ⟨⟨c, Subgroup.mem_top c⟩, fun x => Subtype.ext (hc x), rfl⟩⟩
    rintro ⟨c, hc, rfl⟩ x
    exact congrArg Subtype.val (hc x)
  rw [← h]
  exact ⟨fun h => h.image _, fun h => h.of_finite_image Subtype.val_injective.injOn⟩

theorem eq_one_of_conj {G : Type*} [Group G] {ρ : Γ →* G} (h : (homSetoid G).r ρ 1) : ρ = 1 := by
  obtain ⟨c, hc⟩ := h
  ext1 x
  have h1 := hc x
  rwa [MonoidHom.one_apply, mul_inv_eq_one, mul_eq_left] at h1

/-- Each homomorphism belongs to exactly one of the two rows. -/
theorem existsUnique_row (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) : ∃! r : Row, r ∈ exRows ∧
    ∃ ρ' : Γ →* exD r, (cent ρ').Finite ∧ (homSetoid _).r ρ (incl ρ') := by
  have h0 : ∀ ρ' : Γ →* exD [], incl ρ' = 1 := fun ρ' =>
    MonoidHom.ext fun x => Subgroup.mem_bot.mp (ρ' x).2
  have hmem : ∀ r ∈ exRows, r = [] ∨ r = [(.A 1, [0])] := fun r hr => by simpa [exRows] using hr
  rcases finite_or_eq_one ρ with h | rfl
  · let ρ₁ : Γ →* exD [(.A 1, [0])] := Subgroup.topEquiv.symm.toMonoidHom.comp ρ
    have h1 : incl ρ₁ = ρ := rfl
    refine ⟨[(.A 1, [0])], ⟨by simp [exRows], ρ₁, (cent_top_finite_iff ρ₁).mpr h,
      (homSetoid _).refl ρ⟩, ?_⟩
    rintro r ⟨hr, ρ', -, hc⟩
    refine (hmem r hr).resolve_left ?_
    rintro rfl
    rw [h0] at hc
    exact cent_one_infinite (eq_one_of_conj hc ▸ h)
  · have : Finite (exD []) := inferInstanceAs (Finite (⊥ : Subgroup _))
    refine ⟨[], ⟨by simp [exRows], 1, Set.toFinite _, ⟨1, fun x => by simp [incl]⟩⟩, ?_⟩
    rintro r ⟨hr, ρ', hρ', hc⟩
    refine (hmem r hr).resolve_right ?_
    rintro rfl
    have h1 := (cent_top_finite_iff ρ').mp hρ'
    have h2 : incl ρ' = 1 := eq_one_of_conj ((homSetoid _).symm hc)
    exact cent_one_infinite (by rw [← h2]; exact h1)

/-- There are three classes of homomorphisms `SL(2,5) → SL_2(ℂ)`: the trivial one and the two
irreducible representations of dimension 2. -/
theorem card_all_SL_two : Nat.card {S : Set (Γ →* SpecialLinearGroup (Fin 2) ℂ) //
    ∃ ρ, S = {ρ' | (homSetoid _).r ρ ρ'}} = 3 := by
  refine (card_all_classes exRows_spec.1 exRows_spec.2 exD (fun _ => Set.univ) existsUnique_row
    (fun r _ ρ ρ' _ _ ⟨c, hc⟩ => ⟨c, Set.mem_univ c, hc⟩) fun r hr => ?_).trans (by decide +kernel)
  rcases (by simpa [exRows] using hr : r = [] ∨ r = [(.A 1, [0])]) with rfl | rfl
  · have : Finite (exD []) := inferInstanceAs (Finite (⊥ : Subgroup _))
    have h0 : ∀ (ρ' : Γ →* exD []) x, incl ρ' x = 1 := fun ρ' x => Subgroup.mem_bot.mp (ρ' x).2
    refine ⟨fun i => i.elim0, Set.ext fun f => ⟨fun _ i => i.elim0, fun _ => ?_⟩,
      fun ρ ρ' _ _ => ⟨fun _ => ⟨1, fun i => i.elim0⟩, fun _ => ⟨1, Set.mem_univ _, fun x => ?_⟩⟩⟩
    · exact ⟨1, Set.toFinite _, funext fun i => i.elim0⟩
    · rw [h0, h0, mul_one, inv_one, mul_one]
  · refine componentsOf_single (D := ⊤) (by decide)
      ((card_comp_congr Subgroup.topEquiv).trans (comp_SL 2 (by norm_num) (by norm_num)))
      fun ρ ρ' => ⟨fun ⟨c, _, hc⟩ => ⟨⟨c, Subgroup.mem_top c⟩, fun x => Subtype.ext (hc x)⟩,
        fun ⟨c, hc⟩ => ⟨c, Set.mem_univ _, fun x => congrArg Subtype.val (hc x)⟩⟩

/-! ## The eight groups of `card_comp_maximal` -/

/-- the matrix groups themselves, with `SL_2(ℂ)` in the places of the groups of type `E₆` and `E₇`,
because it also has two classes -/
def exGroup : Fin 8 → Type
  | 0 => SOC 14
  | 1 => SpecialLinearGroup (Fin 8) ℂ
  | 2 => SpecialLinearGroup (Fin 2) ℂ × SpecialLinearGroup (Fin 7) ℂ
  | 3 => SpecialLinearGroup (Fin 3) ℂ × SpecialLinearGroup (Fin 2) ℂ × SpecialLinearGroup (Fin 5) ℂ
  | 4 => SpecialLinearGroup (Fin 5) ℂ × SpecialLinearGroup (Fin 4) ℂ
  | 5 => SOC 10 × SpecialLinearGroup (Fin 3) ℂ
  | 6 => SpecialLinearGroup (Fin 2) ℂ × SpecialLinearGroup (Fin 2) ℂ
  | 7 => SpecialLinearGroup (Fin 2) ℂ

instance : ∀ i, Group (exGroup i)
  | 0 => inferInstanceAs (Group (SOC 14))
  | 1 => inferInstanceAs (Group (SpecialLinearGroup (Fin 8) ℂ))
  | 2 => inferInstanceAs (Group (SpecialLinearGroup (Fin 2) ℂ × SpecialLinearGroup (Fin 7) ℂ))
  | 3 => inferInstanceAs (Group (SpecialLinearGroup (Fin 3) ℂ × SpecialLinearGroup (Fin 2) ℂ ×
      SpecialLinearGroup (Fin 5) ℂ))
  | 4 => inferInstanceAs (Group (SpecialLinearGroup (Fin 5) ℂ × SpecialLinearGroup (Fin 4) ℂ))
  | 5 => inferInstanceAs (Group (SOC 10 × SpecialLinearGroup (Fin 3) ℂ))
  | 6 => inferInstanceAs (Group (SpecialLinearGroup (Fin 2) ℂ × SpecialLinearGroup (Fin 2) ℂ))
  | 7 => inferInstanceAs (Group (SpecialLinearGroup (Fin 2) ℂ))

theorem isCover_self (n : ℕ) : IsCover n (SOC n) :=
  ⟨MonoidHom.id _, Function.surjective_id, by simp⟩

theorem compLe_example (i : Fin 8) : CompLe (exGroup i) (![0, 0, 0, 4, 2, 4, 4, 2] i) :=
  have h2 := comp_SL 2 (by norm_num) (by norm_num)
  card_comp_maximal (D := exGroup) (K₅ := SOC 10) (K₆ := SpecialLinearGroup (Fin 2) ℂ)
    (isCover_self 14) ⟨MulEquiv.refl _⟩ ⟨MulEquiv.refl _⟩ ⟨MulEquiv.refl _⟩ ⟨MulEquiv.refl _⟩
    (isCover_self 10) ⟨MulEquiv.refl _⟩ ⟨MulEquiv.refl _⟩ h2 h2 i

end Counts.Examples
