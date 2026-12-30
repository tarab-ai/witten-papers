/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Maschke

/-!
# The character determines a representation of a finite group

Mathlib has the orthogonality of the characters of a finite group. Here are the consequences for
unbundled representations: an irreducible constituent splits off, a representation with
one-dimensional commutant is irreducible, and two representations with the same character are
isomorphic.

## Main definitions

* `Representation.transport e ρ`: the representation `ρ` carried over by a linear isomorphism `e`.
* `Representation.homRank ρ σ`: the dimension of the space of the equivariant maps from `ρ` to `σ`.

## Main statements

* `Representation.exists_equiv_prod`: an irreducible `ρ` with an equivariant map `≠ 0` to `σ` is a
  direct summand of `σ`.
* `Representation.sum_character_mul_character`: `homRank` in terms of the characters.
* `Representation.isIrreducible_iff_homRank_eq_one`: over an algebraically closed field of
  characteristic zero, `ρ` is irreducible if and only if `homRank ρ ρ = 1`.
* `Representation.nonempty_equiv_iff_character_eq`: over a field of characteristic zero two
  representations are isomorphic if and only if their characters agree.
-/

open Module

namespace Representation

variable {k G : Type*} [Field k] [Group G]

section Transport
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The representation `g ↦ e ∘ ρ g ∘ e⁻¹` for a linear isomorphism `e`. -/
def transport (e : V ≃ₗ[k] W) (ρ : Representation k G V) : Representation k G W where
  toFun g := e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
  map_one' := by ext w; simp
  map_mul' g h := by ext w; simp

theorem transport_apply (e : V ≃ₗ[k] W) (ρ : Representation k G V) (g : G) (w : W) :
    transport e ρ g w = e (ρ g (e.symm w)) := rfl

/-- The linear isomorphism `e` as an isomorphism from `ρ` to `transport e ρ`. -/
def equivTransport (e : V ≃ₗ[k] W) (ρ : Representation k G V) :
    Representation.Equiv ρ (transport e ρ) :=
  Representation.Equiv.mk e fun g => by ext v; simp [transport]

/-- Every representation of dimension `n` is isomorphic to one on `Fin n → k`. -/
theorem exists_equiv_fin [FiniteDimensional k V] {n : ℕ} (ρ : Representation k G V)
    (hn : finrank k V = n) :
    ∃ σ : Representation k G (Fin n → k), Nonempty (Representation.Equiv ρ σ) :=
  ⟨transport (LinearEquiv.ofFinrankEq _ _ (by simp [hn])) ρ, ⟨equivTransport _ ρ⟩⟩

/-- Irreducibility is invariant under isomorphisms. -/
theorem Equiv.isIrreducible {ρ : Representation k G V} {σ : Representation k G W}
    (e : Representation.Equiv ρ σ) (h : IsIrreducible ρ) : IsIrreducible σ := by
  let o : Subrepresentation σ ≃o Subrepresentation ρ :=
    { toFun := fun S => ⟨S.toSubmodule.comap e.toLinearMap, fun g v hv => by
        have h1 := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
        exact (congrArg (· ∈ S.toSubmodule) h1).mpr (S.apply_mem_toSubmodule g hv)⟩
      invFun := fun S => ⟨S.toSubmodule.comap e.symm.toLinearMap, fun g v hv => by
        have h1 := IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g v
        exact (congrArg (· ∈ S.toSubmodule) h1).mpr (S.apply_mem_toSubmodule g hv)⟩
      left_inv := fun S => Subrepresentation.toSubmodule_injective (by
        ext v
        show e (e.symm v) ∈ S.toSubmodule ↔ _
        rw [Representation.Equiv.apply_symm_apply])
      right_inv := fun S => Subrepresentation.toSubmodule_injective (by
        ext v
        show e.symm (e v) ∈ S.toSubmodule ↔ _
        rw [Representation.Equiv.symm_apply_apply])
      map_rel_iff' := fun {S T} => by
        refine ⟨fun hST v hv => ?_, fun hST v hv => hST hv⟩
        have h2 : e (e.symm v) ∈ T.toSubmodule := hST (show e (e.symm v) ∈ S.toSubmodule by
          rwa [Representation.Equiv.apply_symm_apply])
        rwa [Representation.Equiv.apply_symm_apply] at h2 }
  exact (OrderIso.isSimpleOrder_iff o).mpr h

/-- The direct sum of two isomorphisms. -/
noncomputable def Equiv.prodCongr {V' W' : Type*} [AddCommGroup V'] [Module k V']
    [AddCommGroup W'] [Module k W']
    {ρ : Representation k G V} {ρ' : Representation k G V'}
    {σ : Representation k G W} {σ' : Representation k G W'}
    (e : Representation.Equiv ρ ρ') (f : Representation.Equiv σ σ') :
    Representation.Equiv (ρ.prod σ) (ρ'.prod σ') :=
  Representation.Equiv.mk (e.toLinearEquiv.prodCongr f.toLinearEquiv) fun g =>
    LinearMap.ext fun v => Prod.ext
      (IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v.1)
      (IntertwiningMap.isIntertwining _ _ f.toIntertwiningMap g v.2)

/-- The character of a direct sum. -/
theorem character_prod [FiniteDimensional k V] [FiniteDimensional k W] (ρ : Representation k G V)
    (σ : Representation k G W) (g : G) :
    (ρ.prod σ).character g = ρ.character g + σ.character g :=
  LinearMap.trace_prodMap' _ _

/-- The dimension of the space of the equivariant maps from `ρ` to `σ`. -/
noncomputable def homRank (ρ : Representation k G V) (σ : Representation k G W) : ℕ :=
  finrank k (IntertwiningMap ρ σ)

end Transport

/-! ### Splitting off an irreducible constituent -/

section Finite
variable {U V W : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

omit [FiniteDimensional k U] in
/-- An irreducible representation `ρ` with an equivariant map `≠ 0` to `σ` is a direct summand of
`σ`, if the order of the group is not zero in the field. -/
theorem exists_equiv_prod [NeZero (Nat.card G : k)] {ρ : Representation k G U}
    {σ : Representation k G V} (hρ : IsIrreducible ρ) (f : IntertwiningMap ρ σ) (hf : f ≠ 0) :
    ∃ (n : ℕ) (τ : Representation k G (Fin n → k)),
      Nonempty (Representation.Equiv σ (ρ.prod τ)) := by
  have hinj : Function.Injective f := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  obtain ⟨r', hr'⟩ := MonoidAlgebra.exists_leftInverse_of_injective
    (IntertwiningMap.equivLinearMapAsModule ρ σ f) (LinearMap.ker_eq_bot.mpr hinj)
  let r : IntertwiningMap σ ρ := (IntertwiningMap.equivLinearMapAsModule σ ρ).symm r'
  have hr : ∀ u, r (f u) = u := fun u => LinearMap.congr_fun hr' u
  let K := r.ker
  obtain ⟨τ, ⟨eτ⟩⟩ := exists_equiv_fin (n := finrank k K.toSubmodule) K.toRepresentation rfl
  let p : V →ₗ[k] K.toSubmodule :=
    (LinearMap.id - f.toLinearMap ∘ₗ r.toLinearMap).codRestrict _ fun v => by
      show r (v - f (r v)) = 0
      rw [map_sub, hr, sub_self]
  let e : V ≃ₗ[k] U × (Fin (finrank k K.toSubmodule) → k) :=
    { toFun := fun v => (r v, eτ (p v))
      map_add' := fun v w => by simp
      map_smul' := fun c v => by simp
      invFun := fun x => f x.1 + (eτ.symm x.2).1
      left_inv := fun v => by
        show f (r v) + (eτ.symm (eτ (p v))).1 = v
        rw [Representation.Equiv.symm_apply_apply]
        show f (r v) + (v - f (r v)) = v
        abel
      right_inv := fun x => by
        have h0 : r (eτ.symm x.2).1 = 0 := (eτ.symm x.2).2
        have h1 : r (f x.1 + (eτ.symm x.2).1) = x.1 := by rw [map_add, hr, h0, add_zero]
        have h2 : p (f x.1 + (eτ.symm x.2).1) = eτ.symm x.2 := by
          apply Subtype.ext
          show f x.1 + (eτ.symm x.2).1 - f (r (f x.1 + (eτ.symm x.2).1)) = _
          rw [h1]; abel
        show (r (f x.1 + _), eτ (p (f x.1 + _))) = x
        rw [h1, h2, Representation.Equiv.apply_symm_apply] }
  refine ⟨_, τ, ⟨Representation.Equiv.mk e fun g => ?_⟩⟩
  refine LinearMap.ext fun v => Prod.ext ?_ ?_
  · exact IntertwiningMap.isIntertwining _ _ r g v
  · show eτ (p (σ g v)) = τ g (eτ (p v))
    have h1 : p (σ g v) = K.toRepresentation g (p v) := by
      apply Subtype.ext
      show σ g v - f (r (σ g v)) = σ g (v - f (r v))
      rw [map_sub, IntertwiningMap.isIntertwining _ _ r, IntertwiningMap.isIntertwining _ _ f]
    rw [h1]
    exact IntertwiningMap.isIntertwining _ _ eτ.toIntertwiningMap g _

/-- A representation on a space `≠ 0` of finite dimension contains an irreducible one. -/
theorem exists_isIrreducible_hom_ne_zero {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] (ρ : Representation k G V) :
    ∃ (n : ℕ) (σ : Representation k G (Fin n → k)), IsIrreducible σ ∧
      ∃ f : IntertwiningMap σ ρ, f ≠ 0 := by
  obtain ⟨d, hd⟩ : ∃ d, finrank k V = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing V with
  | _ d ih =>
    by_cases hirr : IsIrreducible ρ
    · obtain ⟨σ, ⟨e⟩⟩ := exists_equiv_fin ρ hd
      refine ⟨d, σ, e.isIrreducible hirr, e.symm.toIntertwiningMap, fun h => ?_⟩
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have : e.symm (e v) = 0 := DFunLike.congr_fun h (e v)
      rw [Representation.Equiv.symm_apply_apply] at this
      exact hv this
    · have hS : ∃ S : Subrepresentation ρ, S ≠ ⊥ ∧ S ≠ ⊤ := by
        by_contra hne
        push Not at hne
        have : Nontrivial (Subrepresentation ρ) := ⟨⊥, ⊤, fun h => by
          obtain ⟨v, hv⟩ := exists_ne (0 : V)
          have h1 : v ∈ (⊤ : Subrepresentation ρ).toSubmodule := Submodule.mem_top
          rw [← h] at h1
          exact hv h1⟩
        exact hirr ⟨fun S => or_iff_not_imp_left.mpr (hne S)⟩
      obtain ⟨S, hb, ht⟩ := hS
      have h1 : S.toSubmodule ≠ ⊥ := fun h => hb (Subrepresentation.toSubmodule_injective h)
      have h2 : S.toSubmodule ≠ ⊤ := fun h => ht (Subrepresentation.toSubmodule_injective h)
      have : Nontrivial S.toSubmodule := (Submodule.nontrivial_iff_ne_bot).mpr h1
      obtain ⟨n, σ, hσ, f, hf⟩ := ih _ (hd ▸ Submodule.finrank_lt h2) S.toRepresentation rfl
      let i : IntertwiningMap S.toRepresentation ρ := ⟨S.toSubmodule.subtype, fun g => rfl⟩
      refine ⟨n, σ, hσ, i.comp f, fun h => hf ?_⟩
      exact DFunLike.ext _ _ fun v => Subtype.ext (DFunLike.congr_fun h v)

/-! ### The dimension of the space of equivariant maps -/

theorem homRank_ne_zero_iff {ρ : Representation k G V} {σ : Representation k G W} :
    homRank ρ σ ≠ 0 ↔ ∃ f : IntertwiningMap ρ σ, f ≠ 0 := by
  rw [homRank, ← Nat.pos_iff_ne_zero, finrank_pos_iff_exists_ne_zero]

theorem finrank_eq_zero_of_homRank_self {ρ : Representation k G V} (h : homRank ρ ρ = 0) :
    finrank k V = 0 := by
  by_contra h0
  have hnt : Nontrivial V := finrank_pos_iff (R := k).mp (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact homRank_ne_zero_iff.mpr ⟨IntertwiningMap.id ρ, fun h1 => hv (DFunLike.congr_fun h1 v)⟩ h

/-- The sum `∑ g, χ_σ(g) χ_ρ(g⁻¹)` is `|G|` times the dimension of the space of the equivariant maps
from `ρ` to `σ`. -/
theorem sum_character_mul_character [Fintype G] [NeZero (Nat.card G : k)]
    (ρ : Representation k G V) (σ : Representation k G W) :
    ∑ g : G, σ.character g * ρ.character g⁻¹ = Nat.card G * homRank ρ σ := by
  have hc : (Nat.card G : k) ≠ 0 := NeZero.ne _
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero hc
  rw [homRank, ← card_inv_mul_sum_char_mul_char_eq_finrank, mul_inv_cancel_left₀ hc]

variable [Finite G] [CharZero k]

omit [FiniteDimensional k V] [FiniteDimensional k W] in
/-- `homRank` is determined by the characters. -/
theorem homRank_congr {V' W' : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup W']
    [Module k W'] [FiniteDimensional k V] [FiniteDimensional k V'] [FiniteDimensional k W]
    [FiniteDimensional k W'] {ρ : Representation k G V} {ρ' : Representation k G V'}
    {σ : Representation k G W} {σ' : Representation k G W'}
    (h : ρ.character = ρ'.character) (h' : σ.character = σ'.character) :
    homRank ρ σ = homRank ρ' σ' := by
  have := Fintype.ofFinite G
  have hc : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : NeZero (Nat.card G : k) := ⟨hc⟩
  have h1 := sum_character_mul_character ρ σ
  rw [h, h', sum_character_mul_character ρ' σ'] at h1
  exact_mod_cast (mul_left_cancel₀ hc h1).symm

theorem homRank_prod_right (ρ : Representation k G U) (σ : Representation k G V)
    (τ : Representation k G W) : homRank ρ (σ.prod τ) = homRank ρ σ + homRank ρ τ := by
  have := Fintype.ofFinite G
  have hc : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : NeZero (Nat.card G : k) := ⟨hc⟩
  have h1 := sum_character_mul_character ρ (σ.prod τ)
  simp only [character_prod, add_mul, Finset.sum_add_distrib, sum_character_mul_character] at h1
  rw [← mul_add] at h1
  exact_mod_cast (mul_left_cancel₀ hc h1).symm

theorem homRank_prod_left (ρ : Representation k G U) (σ : Representation k G V)
    (τ : Representation k G W) : homRank (σ.prod τ) ρ = homRank σ ρ + homRank τ ρ := by
  have := Fintype.ofFinite G
  have hc : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : NeZero (Nat.card G : k) := ⟨hc⟩
  have h1 := sum_character_mul_character (σ.prod τ) ρ
  simp only [character_prod, mul_add, Finset.sum_add_distrib, sum_character_mul_character] at h1
  rw [← mul_add] at h1
  exact_mod_cast (mul_left_cancel₀ hc h1).symm

/-- A representation is irreducible if and only if its commutant has dimension 1. -/
theorem isIrreducible_iff_homRank_eq_one [IsAlgClosed k] {ρ : Representation k G V} :
    IsIrreducible ρ ↔ homRank ρ ρ = 1 := by
  refine ⟨fun _ => IsIrreducible.finrank_intertwiningMap_self ρ, fun h => ?_⟩
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hnt : Nontrivial V := by
    obtain ⟨f, hf⟩ := homRank_ne_zero_iff.mp (by omega : homRank ρ ρ ≠ 0)
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    exact hf (DFunLike.ext _ _ fun v => Subsingleton.elim _ _)
  obtain ⟨n, σ, hσ, f, hf⟩ := exists_isIrreducible_hom_ne_zero ρ
  obtain ⟨m, τ, ⟨e⟩⟩ := exists_equiv_prod hσ f hf
  have h1 : homRank (σ.prod τ) (σ.prod τ) = 1 :=
    (homRank_congr (char_iso e) (char_iso e)).symm.trans h
  have h2 : homRank σ σ ≠ 0 := fun h0 => hf (DFunLike.ext _ _ fun v => by
    have : Subsingleton (Fin n → k) := finrank_zero_iff.mp (finrank_eq_zero_of_homRank_self h0)
    rw [Subsingleton.elim v 0, map_zero, map_zero])
  rw [homRank_prod_left, homRank_prod_right, homRank_prod_right] at h1
  have hm : finrank k (Fin m → k) = 0 := finrank_eq_zero_of_homRank_self (ρ := τ) (by omega)
  have : Subsingleton (Fin m → k) := finrank_zero_iff.mp hm
  let e' : ((Fin n → k) × (Fin m → k)) ≃ₗ[k] (Fin n → k) :=
    { LinearMap.fst k _ _ with
      invFun := fun v => (v, 0)
      left_inv := fun x => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun v => rfl }
  have e2 : Representation.Equiv (σ.prod τ) σ :=
    Representation.Equiv.mk e' fun g => LinearMap.ext fun v => rfl
  exact (e.trans e2).symm.isIrreducible hσ

/-- Two representations of a finite group over a field of characteristic zero are isomorphic if and
only if their characters agree. -/
theorem nonempty_equiv_iff_character_eq {ρ : Representation k G V} {σ : Representation k G W} :
    Nonempty (Representation.Equiv ρ σ) ↔ ρ.character = σ.character := by
  refine ⟨fun ⟨e⟩ => char_iso e, fun h => ?_⟩
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have key : ∀ (d m : ℕ) (ρ : Representation k G (Fin d → k)) (σ : Representation k G (Fin m → k)),
      ρ.character = σ.character → Nonempty (Representation.Equiv ρ σ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro m ρ σ h
      have hdim : d = m := by
        have := congrFun h 1
        rw [char_one, char_one, finrank_fin_fun, finrank_fin_fun] at this
        exact_mod_cast this
      subst hdim
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact ⟨Representation.Equiv.mk (LinearEquiv.refl k _) fun g =>
          LinearMap.ext fun v => Subsingleton.elim _ _⟩
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      obtain ⟨n, τ, hτ, f, hf⟩ := exists_isIrreducible_hom_ne_zero ρ
      have h1 : homRank τ ρ ≠ 0 := homRank_ne_zero_iff.mpr ⟨f, hf⟩
      rw [homRank_congr (rfl : τ.character = τ.character) h] at h1
      obtain ⟨f', hf'⟩ := homRank_ne_zero_iff.mp h1
      obtain ⟨m, ρ', ⟨e⟩⟩ := exists_equiv_prod hτ f hf
      obtain ⟨m', σ', ⟨e'⟩⟩ := exists_equiv_prod hτ f' hf'
      have hn : n ≠ 0 := fun hn => by
        subst hn
        exact hf (DFunLike.ext _ _ fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero])
      have hm : d = n + m := by simpa using e.toLinearEquiv.finrank_eq
      have hc : ρ'.character = σ'.character := by
        funext g
        have h2 := congrFun h g
        rw [char_iso e, char_iso e', character_prod, character_prod] at h2
        exact add_left_cancel h2
      obtain ⟨e''⟩ := ih m (by omega) m' ρ' σ' hc
      exact ⟨(e.trans ((Representation.Equiv.refl τ).prodCongr e'')).trans e'.symm⟩
  obtain ⟨ρ', ⟨e⟩⟩ := exists_equiv_fin ρ rfl
  obtain ⟨σ', ⟨e'⟩⟩ := exists_equiv_fin σ rfl
  obtain ⟨e''⟩ := key _ _ ρ' σ' ((char_iso e).symm.trans (h.trans (char_iso e')))
  exact ⟨(e.trans e'').trans e'.symm⟩

end Finite

/-! ### Examples -/

/-- The order of the summands does not matter: the characters agree. -/
example [Finite G] (ρ : Representation ℚ G (Fin 2 → ℚ)) (σ : Representation ℚ G (Fin 3 → ℚ)) :
    Nonempty (Representation.Equiv (ρ.prod σ) (σ.prod ρ)) :=
  nonempty_equiv_iff_character_eq.mpr (by ext g; rw [character_prod, character_prod, add_comm])

/-- A representation of dimension one is irreducible. -/
example [Finite G] [CharZero k] [IsAlgClosed k] (χ : Representation k G k) : IsIrreducible χ := by
  let l : IntertwiningMap χ χ →ₗ[k] k →ₗ[k] k :=
    { toFun := fun f => f.toLinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h1 : homRank χ χ ≤ 1 := by
    simpa [homRank, finrank_linearMap] using
      LinearMap.finrank_le_finrank_of_injective (f := l)
        (IntertwiningMap.toLinearMap_injective χ χ)
  refine isIrreducible_iff_homRank_eq_one.mpr (le_antisymm h1 (Nat.one_le_iff_ne_zero.mpr ?_))
  exact homRank_ne_zero_iff.mpr
    ⟨IntertwiningMap.id χ, fun h => one_ne_zero (DFunLike.congr_fun h (1 : k))⟩

/-- The double of an irreducible representation is not irreducible: its commutant has the
dimension 4. -/
example [Finite G] [CharZero k] [IsAlgClosed k] {σ : Representation k G (Fin 3 → k)}
    (hσ : IsIrreducible σ) : homRank (σ.prod σ) (σ.prod σ) = 4 ∧ ¬IsIrreducible (σ.prod σ) := by
  have h : homRank (σ.prod σ) (σ.prod σ) = 4 := by
    rw [homRank_prod_left, homRank_prod_right, isIrreducible_iff_homRank_eq_one.mp hσ]
  exact ⟨h, fun h' => by rw [isIrreducible_iff_homRank_eq_one, h] at h'; omega⟩

end Representation
