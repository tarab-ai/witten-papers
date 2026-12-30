/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import E8Hom.Final
import Geomlib.Algebra.Sl2Rank
import LeanCountsE8.Levi

/-!
# Theorem 1: exactly 16 classes with centraliser of rank one

Context (true and complete): pure mathematics (Lie algebras, homomorphisms of finite groups, in
Lean 4). Nothing here concerns cryptography or security.

Paper: `papers/note-2I-E8/note-2I-E8.tex`, Theorem 1. `Γ` is `SL(2,5)`, `AutE8` is `E₈(ℂ)`, and
`fixed ρ`, the subalgebra of the vectors fixed by `Γ`, is the Lie algebra of the centraliser of `ρ`.

* `exactly_sixteen`: there are exactly 16 classes of homomorphisms `ρ : Γ → AutE8` for which
  `fixed ρ` has rank one. For all of them `fixed ρ` has dimension 3 and contains an `sl₂`-triple.
* `rank_fixed_eq_one`: conversely, if `fixed ρ` has dimension 3 and contains an `sl₂`-triple, its
  rank is one.
* `finrank_fixed_congr`, `exists_triple_congr`: conjugate homomorphisms.

The lower bound is `E8Hom.at_least_sixteen`, which assumes nothing. The upper bound uses the eight
maximal Levi subgroups, with the numbers `0, 0, 0, 4, 2, 4, 4, 2` of `card_comp_maximal`.

## What is assumed

Three hypotheses of `exactly_sixteen`, theorems of the literature about the actual group `AutE8`:

* `Lemma1RankOne`: Lemma 1 of the paper for centralisers of rank one, with the fact that each
  maximal Levi subgroup is conjugate to a standard one.
* `LeviStructure`: the groups `[L, L]` for the eight maximal Levi subgroups are the products of
  their simple factors, which are simply connected, because `E₈` is simply connected.
* `LusztigE6E7`: there are two classes with finite centraliser for the simply connected groups of
  type `E₆` and `E₇` (Proposition 1 of the paper, from Lusztig, math/0202111, 1.10, 4.5, 4.6).

## Differences to the paper

The rank of the centraliser is `LieAlgebra.rank ℂ (fixed ρ)`, Mathlib's rank of the Lie algebra of
the centraliser. That the identity component has type `A₁` is expressed by the dimension 3 and the
`sl₂`-triple. For the types `D₅` and `D₇` the hypothesis says that the group is a central extension
of `SO_10`, `SO_14`, and only the upper bound for the number of classes is used.
-/

namespace Counts
open Icosahedral Matrix
open E8Hom (E8 AutE8 fixed IsConjHom)

/-! ## Conjugate homomorphisms -/

theorem fixed_eq_map {ρ ρ' : Γ →* AutE8} {φ : AutE8} (h : ∀ x, φ * ρ x * φ⁻¹ = ρ' x) :
    (fixed ρ').toSubmodule = (fixed ρ).toSubmodule.map φ.1.toLinearMap := by
  have h1 : ∀ x v, (ρ' x).1 (φ.1 v) = φ.1 ((ρ x).1 v) := fun x v => by
    have h2 : ρ' x * φ = φ * ρ x := by rw [← h x, inv_mul_cancel_right]
    exact congrArg (fun a : AutE8 => a.1 v) h2
  ext v
  constructor
  · intro hv
    refine ⟨φ.1.symm v, fun x => φ.1.injective ?_, φ.1.apply_symm_apply v⟩
    rw [← h1, φ.1.apply_symm_apply]
    exact hv x
  · rintro ⟨w, hw, rfl⟩ x
    exact (h1 x w).trans (congrArg φ.1 (hw x))

theorem finrank_fixed_congr {ρ ρ' : Γ →* AutE8} (h : IsConjHom ρ ρ') :
    Module.finrank ℂ (fixed ρ') = Module.finrank ℂ (fixed ρ) := by
  obtain ⟨φ, h⟩ := h
  show Module.finrank ℂ (fixed ρ').toSubmodule = Module.finrank ℂ (fixed ρ).toSubmodule
  rw [fixed_eq_map h]
  exact LinearEquiv.finrank_map_eq φ.1 _

theorem exists_triple_congr {ρ ρ' : Γ →* AutE8} (hc : IsConjHom ρ ρ')
    (t : ∃ h e f : E8, h ∈ fixed ρ ∧ e ∈ fixed ρ ∧ f ∈ fixed ρ ∧ IsSl2Triple h e f) :
    ∃ h e f : E8, h ∈ fixed ρ' ∧ e ∈ fixed ρ' ∧ f ∈ fixed ρ' ∧ IsSl2Triple h e f := by
  obtain ⟨φ, hc⟩ := hc
  obtain ⟨h, e, f, hh, he, hf, t⟩ := t
  have hm : ∀ v ∈ fixed ρ, φ.1 v ∈ fixed ρ' := fun v hv => by
    show φ.1 v ∈ (fixed ρ').toSubmodule
    rw [fixed_eq_map hc]
    exact ⟨v, hv, rfl⟩
  refine ⟨φ.1 h, φ.1 e, φ.1 f, hm h hh, hm e he, hm f hf, ?_, ?_, ?_, ?_⟩
  · exact fun h0 => t.h_ne_zero (φ.1.injective (h0.trans (map_zero _).symm))
  · rw [← φ.2 e f, t.lie_e_f]
  · rw [← φ.2 h e, t.lie_h_e_nsmul, map_nsmul]
  · rw [← φ.2 h f, t.lie_h_f_nsmul, map_neg, map_nsmul]

/-- If the fixed algebra has dimension 3 and contains an `sl₂`-triple, it has rank one. -/
theorem rank_fixed_eq_one {ρ : Γ →* AutE8} (h3 : Module.finrank ℂ (fixed ρ) = 3)
    (t : ∃ h e f : E8, h ∈ fixed ρ ∧ e ∈ fixed ρ ∧ f ∈ fixed ρ ∧ IsSl2Triple h e f) :
    LieAlgebra.rank ℂ (fixed ρ) = 1 := by
  obtain ⟨h, e, f, hh, he, hf, t⟩ := t
  have t' : IsSl2Triple (⟨h, hh⟩ : fixed ρ) ⟨e, he⟩ ⟨f, hf⟩ :=
    ⟨fun h0 => t.h_ne_zero (congrArg Subtype.val h0), Subtype.ext t.lie_e_f,
      Subtype.ext t.lie_h_e_nsmul, Subtype.ext t.lie_h_f_nsmul⟩
  exact t'.rank_eq_one h3

/-! ## The inputs -/

/-- Input: Lemma 1 for centralisers of rank one, and: every maximal Levi subgroup is conjugate to a
standard one. -/
def Lemma1RankOne : Prop := ∀ ρ : Γ →* AutE8, LieAlgebra.rank ℂ (fixed ρ) = 1 →
  ∃ (i : Fin 8) (ρ' : Γ →* LeviDer {i}ᶜ), (cent ρ').Finite ∧ IsConjHom ρ (incl ρ')

/-- the nodes of the subdiagram of type `E₆` -/
def nodesE6 : Finset (Fin 8) := {0, 1, 2, 3, 4, 5}

/-- the nodes of the subdiagram of type `E₇` -/
def nodesE7 : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6}

theorem compl_seven : ({7}ᶜ : Finset (Fin 8)) = nodesE7 := by decide

/-- Input: `E₈` is simply connected, so `[L,L]` is the product of its simple, simply connected
factors; here for the maximal Levi subgroups except the one of type `E₇` (nodes numbered from 0 as
in Mathlib's `CartanMatrix.E 8`). -/
def LeviStructure : Prop :=
  IsCover 14 (LeviDer {0}ᶜ) ∧
  Nonempty (LeviDer {1}ᶜ ≃* SpecialLinearGroup (Fin 8) ℂ) ∧
  Nonempty (LeviDer {2}ᶜ ≃* SpecialLinearGroup (Fin 2) ℂ × SpecialLinearGroup (Fin 7) ℂ) ∧
  Nonempty (LeviDer {3}ᶜ ≃* SpecialLinearGroup (Fin 3) ℂ × SpecialLinearGroup (Fin 2) ℂ ×
    SpecialLinearGroup (Fin 5) ℂ) ∧
  Nonempty (LeviDer {4}ᶜ ≃* SpecialLinearGroup (Fin 5) ℂ × SpecialLinearGroup (Fin 4) ℂ) ∧
  (IsCover 10 (LeviDer {0, 1, 2, 3, 4}) ∧
    Nonempty (LeviDer {5}ᶜ ≃* LeviDer {0, 1, 2, 3, 4} × SpecialLinearGroup (Fin 3) ℂ)) ∧
  Nonempty (LeviDer {6}ᶜ ≃* LeviDer nodesE6 × SpecialLinearGroup (Fin 2) ℂ)

/-- Input: Proposition 1 for `E₆` and `E₇`, which the paper derives from
[Lusztig, math/0202111, 1.10, 4.5, 4.6]. -/
def LusztigE6E7 : Prop :=
  Nat.card (Comp (LeviDer nodesE6)) = 2 ∧ Nat.card (Comp (LeviDer nodesE7)) = 2

/-! ## Theorem 1 -/

/-- The upper bound: at most 16 classes with centraliser of rank one. -/
theorem at_most_sixteen (h1 : Lemma1RankOne) (h2 : LeviStructure) (h3 : LusztigE6E7) :
    Finite (ClassesOf fun ρ : Γ →* AutE8 => LieAlgebra.rank ℂ (fixed ρ) = 1) ∧
      Nat.card (ClassesOf fun ρ : Γ →* AutE8 => LieAlgebra.rank ℂ (fixed ρ) = 1) ≤ 16 := by
  obtain ⟨g0, g1, g2, g3, g4, ⟨g5, g5'⟩, g6⟩ := h2
  have hD := card_comp_maximal (D := fun i => LeviDer {i}ᶜ) g0 g1 g2 g3 g4 g5 g5' g6 h3.1
    (by rw [compl_seven]; exact h3.2)
  obtain ⟨hf, hle⟩ := card_classesOf_le _ (fun i : Fin 8 => LeviDer {i}ᶜ) h1 fun i => (hD i).1
  exact ⟨hf, hle.trans ((Finset.sum_le_sum fun i _ => (hD i).2).trans_eq sum_maximal)⟩

/-- **Theorem 1.** There are exactly 16 classes of homomorphisms `SL(2,5) → E₈(ℂ)` for which the
centraliser has rank one. For all of them the centraliser has dimension 3, and its Lie algebra
contains an `sl₂`-triple. -/
theorem exactly_sixteen (h1 : Lemma1RankOne) (h2 : LeviStructure) (h3 : LusztigE6E7) :
    Nat.card {S : Set (Γ →* AutE8) //
      ∃ ρ, LieAlgebra.rank ℂ (fixed ρ) = 1 ∧ S = {ρ' | IsConjHom ρ ρ'}} = 16 ∧
    ∀ ρ : Γ →* AutE8, LieAlgebra.rank ℂ (fixed ρ) = 1 → Module.finrank ℂ (fixed ρ) = 3 ∧
      ∃ h e f : E8, h ∈ fixed ρ ∧ e ∈ fixed ρ ∧ f ∈ fixed ρ ∧ IsSl2Triple h e f := by
  obtain ⟨r, hr, hne⟩ := E8Hom.at_least_sixteen
  obtain ⟨hf, hle⟩ := at_most_sixteen h1 h2 h3
  obtain ⟨h4, h5⟩ := card_classesOf_eq (fun ρ : Γ →* AutE8 => LieAlgebra.rank ℂ (fixed ρ) = 1) r
    (fun i => rank_fixed_eq_one (hr i).1 (hr i).2) hne hf hle
  refine ⟨h4, fun ρ hρ => ?_⟩
  obtain ⟨i, hi⟩ := h5 ρ hρ
  exact ⟨(finrank_fixed_congr hi).trans (hr i).1, exists_triple_congr hi (hr i).2⟩

end Counts
