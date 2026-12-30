/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.DirectImageClass
import Geomlib.Sheaves.HomotopyInvariance
import Geomlib.Sheaves.BoundedDevissage
import Geomlib.Sheaves.ExactFunctorDerived
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Constant complexes on contractible spaces

For a contractible space `X` the functor that maps a vector space to the constant sheaf induces
bijections on extensions. So all morphisms between constant complexes on `X` are constant, for
bounded complexes of vector spaces, which may have infinite dimension.

## Main results

* `ModuleSheaf.bijective_mapExtAddHom_const`: extensions of constant sheaves.
* `ModuleSheaf.bijective_const_map`: morphisms between constant complexes.
* `ModuleSheaf.constComplexPullbackIso`: the inverse image of a constant complex.
* `ModuleSheaf.bijectiveOnPullback_const`: the inverse image under a map between contractible spaces
  is bijective on the morphisms between constant complexes.
-/

open CategoryTheory Limits Pretriangulated Triangulated TopologicalSpace DerivedCategory Opposite
open CategoryTheory.Abelian

universe w w' u

namespace ModuleSheaf

variable {k : Type u} [Field k]

/-! ### Extensions of constant sheaves -/

section Ext

/-- The space with one point. -/
private abbrev P : TopCat.{u} := TopCat.of PUnit.{u + 1}

private theorem full_and_faithful_const : (const k P.{u}).Full ∧ (const k P.{u}).Faithful := by
  have h1 : (stalk k (X := P.{u}) PUnit.unit).Faithful :=
    ⟨fun h => hom_ext_stalk fun _ => h⟩
  let e := constStalkIso k (X := P.{u}) PUnit.unit
  exact ⟨Functor.Full.of_comp_faithful_iso e, Functor.Faithful.of_comp_iso e⟩

private theorem projective_moduleCat (V : ModuleCat.{u} k) : Projective V :=
  ModuleCat.projective_of_free (Module.Free.chooseBasis k V)

private theorem projective_const (V : ModuleCat.{u} k) : Projective ((const k P.{u}).obj V) := by
  have h0 (U : Opens P.{u}) (h : PUnit.unit ∈ U) : U = ⊤ :=
    Opens.ext (Set.eq_univ_of_forall fun _ => h)
  have h1 : ((sheafSections (Opens.grothendieckTopology P.{u}) (ModuleCat.{u} k)).obj
      (op ⊤)).PreservesEpimorphisms := ⟨fun {A B} φ hφ => by
    refine (ModuleCat.epi_iff_surjective _).2 fun s => ?_
    have h2 : Function.Surjective ((stalk k (X := P.{u}) PUnit.unit).map φ) :=
      (ModuleCat.epi_iff_surjective _).1 inferInstance
    obtain ⟨t, ht⟩ := h2 (TopCat.Sheaf.presheaf B |>.germ ⊤ PUnit.unit trivial s)
    obtain ⟨U, hU, t, rfl⟩ := (TopCat.Sheaf.presheaf A).exists_germ_eq t
    obtain rfl := h0 U hU
    refine ⟨t, TopCat.Presheaf.section_ext B _ _ _ ?_⟩
    rintro ⟨⟩ _
    change (TopCat.Presheaf.stalkFunctor _ _).map φ.hom _ = _ at ht
    rwa [TopCat.Presheaf.stalkFunctor_map_germ_apply] at ht⟩
  exact (constAdj k P.{u}).map_projective V (projective_moduleCat V)

private theorem bijective_mapExtAddHom_const_point (V W : ModuleCat.{u} k) (n : ℕ) :
    Function.Bijective ((const k P.{u}).mapExtAddHom V W n : Ext.{u} _ _ n → Ext.{u} _ _ n) := by
  cases n with
  | zero =>
    obtain ⟨h1, h2⟩ := full_and_faithful_const (k := k)
    have h : ((const k P.{u}).mapExtAddHom V W 0 : Ext.{u} _ _ 0 → Ext.{u} _ _ 0) ∘
        Ext.homEquiv₀.symm = Ext.homEquiv₀.symm ∘ (const k P.{u}).map :=
      funext fun φ => Ext.mapExactFunctor_mk₀ _ φ
    rw [← Equiv.bijective_comp Ext.homEquiv₀.symm, h, Equiv.comp_bijective]
    exact (Functor.FullyFaithful.ofFullyFaithful (const k P.{u})).map_bijective V W
  | succ n =>
    have := projective_const V
    have := projective_moduleCat V
    exact ⟨fun a b _ => (Ext.eq_zero_of_projective a).trans (Ext.eq_zero_of_projective b).symm,
      fun b => ⟨0, (map_zero _).trans (Ext.eq_zero_of_projective b).symm⟩⟩

variable {X : TopCat.{u}} [ContractibleSpace X]

variable (X) in
/-- **On a contractible space all extensions of constant sheaves are constant.** -/
theorem bijective_mapExtAddHom_const (V W : ModuleCat.{u} k) (n : ℕ) :
    Function.Bijective ((const k X).mapExtAddHom V W n : Ext.{u} _ _ n → Ext.{u} _ _ n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv PUnit.{u + 1} X
  let f : P.{u} ⟶ X := TopCat.ofHom e.toFun
  have h1 : (extConstPullback V W n f) ∘ ((const k X).mapExtAddHom V W n : Ext.{u} _ _ n → _) =
      (const k P.{u}).mapExtAddHom V W n := funext fun a => by
    have h := Ext.mapExactFunctor_eq_congrIso.{u, u} (constPullbackIso k f) a
    rw [Ext.comp_mapExactFunctor] at h
    exact h.symm
  have h2 : Function.Bijective (extConstPullback V W n f) :=
    bijective_extConstPullback_of_homotopyEquiv (X := PUnit.{u + 1}) (Y := X) e
  exact (Function.Bijective.of_comp_iff' h2 _).1 (h1 ▸ bijective_mapExtAddHom_const_point V W n)

end Ext

/-! ### Morphisms between constant complexes -/

section Complex

variable [HasDerivedCategory.{w'} (ModuleCat.{u} k)]
  [∀ Y : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Y)]

/-- **On a contractible space all morphisms between constant complexes are constant**: for bounded
complexes `K` and `L` of vector spaces the map `Hom (K, L⟦n⟧) → Hom (K_X, L_X⟦n⟧)` is bijective. -/
theorem bijective_const_map (X : TopCat.{u}) [ContractibleSpace X]
    {K L : DerivedCategory (ModuleCat.{u} k)} (hK : TStructure.t.bounded K)
    (hL : TStructure.t.bounded L) (n : ℤ) : Function.Bijective fun α : ShiftedHom K L n =>
      α.map (const k X).mapDerivedCategory := by
  let G := (const k X).mapDerivedCategory
  refine (Functor.bijectiveOnSources_id_iff (G := G)).1 (prop_of_homology _ hK fun j => ?_) n
  refine Functor.bijectiveOnSources_id_iff.2 (Functor.bijectiveOnTargets_id_iff.1 ?_)
  exact Functor.bijectiveOnTargets_singleFunctor (const k X) hL fun i m =>
    bijective_mapExtAddHom_const X _ _ m

/-- The inverse image of a constant complex. -/
noncomputable def constComplexPullbackIso {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (const k Y).mapDerivedCategory ⋙ (pullback k f).mapDerivedCategory ≅
      (const k X).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫ NatIso.mapDerivedCategory (constPullbackIso k f)

/-- **The inverse image is bijective on the morphisms between constant complexes** for a map between
contractible spaces. -/
theorem bijectiveOnPullback_const {X Y : TopCat.{u}} [ContractibleSpace X] [ContractibleSpace Y]
    (f : X ⟶ Y) {K L : DerivedCategory (ModuleCat.{u} k)} (hK : TStructure.t.bounded K)
    (hL : TStructure.t.bounded L) : BijectiveOnPullback f ((const k Y).mapDerivedCategory.obj K)
      ((const k Y).mapDerivedCategory.obj L) := fun n => by
  let e := constComplexPullbackIso (k := k) f
  have : NatTrans.CommShift e.hom ℤ := by
    dsimp only [e, constComplexPullbackIso, Iso.trans_hom, NatIso.mapDerivedCategory_hom]
    infer_instance
  refine (Function.Bijective.of_comp_iff _ (bijective_const_map Y hK hL n)).1 ?_
  let c : ShiftedHom (((const k X).mapDerivedCategory).obj K)
      (((const k X).mapDerivedCategory).obj L) n → ShiftedHom
      ((pullback k f).mapDerivedCategory.obj ((const k Y).mapDerivedCategory.obj K))
      ((pullback k f).mapDerivedCategory.obj ((const k Y).mapDerivedCategory.obj L)) n :=
    Iso.homCongr (e.app K).symm ((shiftFunctor _ n).mapIso (e.app L).symm)
  have h1 : (fun α : ShiftedHom ((const k Y).mapDerivedCategory.obj K)
      ((const k Y).mapDerivedCategory.obj L) n => α.map (pullback k f).mapDerivedCategory) ∘
      (fun α : ShiftedHom K L n => α.map (const k Y).mapDerivedCategory) =
      c ∘ fun α => α.map (const k X).mapDerivedCategory := funext fun α => by
    have h2 := ShiftedHom.map_naturality_2 α e
    rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.comp_map] at h2
    exact h2.symm
  rw [h1]
  exact (Equiv.bijective _).comp (bijective_const_map X hK hL n)

end Complex

end ModuleSheaf
