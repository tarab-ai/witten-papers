/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.NerveComparison

/-!
# Comparison of complexes with complexes of diagrams, examples

Examples for `Geomlib.Sheaves.BoundedDevissage`, `Geomlib.Sheaves.DiagramDevissage` and
`Geomlib.Sheaves.NerveComparison`.

* `CategoryTheory.hom_eq_zero_of_isCoprime`: two bounded complexes whose homology is killed by
  coprime numbers have no morphisms in any degree.
* `CategoryTheory.bijectiveOnTargets_derivedConst`: let `K` be a partially ordered set with a
  greatest element. The functor that maps a complex to its constant diagram on `K` is bijective on
  the morphisms `F ⟶ E⟦n⟧` of the derived categories. For two elements that are not comparable it is
  not, see `CategoryTheory.not_surjective_map_derivedConst`.
* `CategoryTheory.shiftedEndConstEquiv`: the same for the algebras of shifted endomorphisms.
* `CategoryTheory.bijective_map_onDiagrams`: if an exact functor is bijective on the morphisms of
  the derived categories, then also the functor that it gives for diagrams on a finite partially
  ordered set.
-/

open CategoryTheory Limits Pretriangulated ZeroObject DerivedCategory

universe w₁ w₂ w₃ w₄ w

namespace CategoryTheory

/-! ### Objects that are killed by coprime numbers -/

section Coprime

variable {A : Type*} [Category* A] [Abelian A]

/-- If `X` is killed by `a` and `Y` by `b`, and `a` and `b` are coprime, then the groups `Ext` of
`X` and `Y` are zero. -/
theorem ext_eq_zero_of_isCoprime [HasExt.{w} A] {X Y : A} {a b : ℤ} (hab : IsCoprime a b)
    (hX : a • 𝟙 X = 0) (hY : b • 𝟙 Y = 0) {m : ℕ} (x : Abelian.Ext.{w} X Y m) : x = 0 := by
  obtain ⟨u, v, huv⟩ := hab
  have h1 : a • x = 0 := by
    let φ : (X ⟶ X) →+ Abelian.Ext.{w} X Y m :=
      { toFun f := (Abelian.Ext.mk₀ f).comp x (zero_add m)
        map_zero' := by simp
        map_add' f g := by simp [Abelian.Ext.mk₀_add] }
    have h : φ (a • 𝟙 X) = a • φ (𝟙 X) := map_zsmul φ _ _
    rw [hX, map_zero] at h
    exact (h.trans (congrArg (a • ·) (Abelian.Ext.mk₀_id_comp x))).symm
  have h2 : b • x = 0 := by
    let φ : (Y ⟶ Y) →+ Abelian.Ext.{w} X Y m :=
      { toFun f := x.comp (Abelian.Ext.mk₀ f) (add_zero m)
        map_zero' := by simp
        map_add' f g := by simp [Abelian.Ext.mk₀_add] }
    have h : φ (b • 𝟙 Y) = b • φ (𝟙 Y) := map_zsmul φ _ _
    rw [hY, map_zero] at h
    exact (h.trans (congrArg (b • ·) (Abelian.Ext.comp_mk₀_id x))).symm
  rw [← one_smul ℤ x, ← huv, add_smul, mul_smul, mul_smul, h1, h2, smul_zero, smul_zero, add_zero]

/-- **Example** for `DerivedCategory.hom_eq_zero_of_ext_eq_zero`. Let the numbers `a` and `b` be
coprime, and let `X` and `Y` be bounded complexes such that the homology of `X` is killed by `a` and
the homology of `Y` by `b`. Then all morphisms `X ⟶ Y⟦n⟧` in the derived category are zero. -/
theorem hom_eq_zero_of_isCoprime [HasDerivedCategory.{w} A] {X Y : DerivedCategory A}
    (hX : TStructure.t.bounded X) (hY : TStructure.t.bounded Y) {a b : ℤ} (hab : IsCoprime a b)
    (hX' : ∀ i, a • 𝟙 ((homologyFunctor A i).obj X) = 0)
    (hY' : ∀ i, b • 𝟙 ((homologyFunctor A i).obj Y) = 0) {n : ℤ} (f : X ⟶ Y⟦n⟧) : f = 0 := by
  have : HasExt.{w} A := hasExt_of_hasDerivedCategory A
  exact hom_eq_zero_of_ext_eq_zero hX hY
    (fun i j _ => ext_eq_zero_of_isCoprime.{w} hab (hX' i) (hY' j)) f

end Coprime

/-- The complexes with the only term `ℤ / 2` and `ℤ / 3` have no morphisms in any degree. -/
example [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] (n : ℤ)
    (f : (singleFunctor (ModuleCat.{0} ℤ) 0).obj (.of ℤ (ZMod 2)) ⟶
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (.of ℤ (ZMod 3)))⟦n⟧) : f = 0 := by
  have h (a : ℕ) (i : ℤ) : (a : ℤ) • 𝟙 ((homologyFunctor (ModuleCat.{0} ℤ) i).obj
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (.of ℤ (ZMod a)))) = 0 := by
    have h1 : (a : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod a)) = 0 :=
      ModuleCat.hom_ext (LinearMap.ext fun x => by simp)
    have h2 := congrArg (singleFunctor (ModuleCat.{0} ℤ) 0 ⋙ homologyFunctor _ i).map h1
    rw [Functor.map_zsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h2
    exact h2
  exact hom_eq_zero_of_isCoprime (a := (2 : ℕ)) (b := (3 : ℕ))
    ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩ ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩
    ⟨-1, 1, by norm_num⟩ (h 2) (h 3) f

/-! ### Constant diagrams -/

section Constant

variable {K : Type*} [Category* K] {A : Type*} [Category* A] [Abelian A]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} (K ⥤ A)]

instance : (Functor.const K : A ⥤ K ⥤ A).Additive where

variable (K A) in
/-- The constant diagrams, as a functor between the derived categories. -/
noncomputable abbrev derivedConst : DerivedCategory A ⥤ DerivedCategory (K ⥤ A) :=
  (Functor.const K).mapDerivedCategory

end Constant

section OrderTop

variable {K : Type*} [PartialOrder K] [OrderTop K] {A : Type*} [Category* A] [Abelian A]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} (K ⥤ A)]

/-- **Example** for `CategoryTheory.bijectiveOnTargets_of_isCoinducedFrom`. Let `K` have a greatest
element. Then the constant diagrams on `K` have the same morphisms in the derived category as the
complexes `F` and `E` in `A`: a constant diagram is coinduced from the greatest element. -/
theorem bijectiveOnTargets_derivedConst (F E : DerivedCategory A) :
    (derivedConst K A).bijectiveOnTargets (𝟙 _) E (X := F) := by
  let η : (Functor.const K : A ⥤ K ⥤ A) ⟶ Functor.const K := 𝟙 _
  have h1 : IsIso ((derivedConstToValue η ⊤).app F) := by
    have : IsIso (constToValue η ⊤) :=
      (NatTrans.isIso_iff_isIso_app _).2 fun F => inferInstanceAs (IsIso (𝟙 F))
    have : IsIso (constToValue η ⊤).mapDerivedCategory :=
      (NatIso.mapDerivedCategory (asIso (constToValue η ⊤))).isIso_hom
    dsimp only [derivedConstToValue, NatTrans.comp_app]
    infer_instance
  refine bijectiveOnTargets_of_isCoinducedFrom η _ (I := ⊤) (Q.objObjPreimageIso E)
    (fun i => ⟨fun J _ => inferInstanceAs (IsIso (𝟙 _)), fun J hJ => absurd le_top hJ⟩)
    (fun n => ?_) (fun n => ?_)
  · exact (asIso ((derivedConstToValue η ⊤).app F)).symm.homFromEquiv.bijective
  · exact (asIso ((derivedEvaluation A (⊤ : K)).map
      (𝟙 ((derivedConst K A).obj F)))).symm.homFromEquiv.bijective

/-- **Example** for `CategoryTheory.ShiftedEnd.correspondenceEquiv`. Let `K` have a greatest
element, and let `X` be a complex of diagrams on `K` that is isomorphic in the derived category to
the constant diagram of a complex `F`. Then the algebras of shifted endomorphisms of `F` and `X` are
isomorphic. -/
noncomputable def shiftedEndConstEquiv (R : Type*) [CommRing R] [Linear R A]
    {F : DerivedCategory A} {X : DerivedCategory (K ⥤ A)} (e : X ≅ (derivedConst K A).obj F) :
    ShiftedEnd F ≃ₐ[R] ShiftedEnd X :=
  have : (Functor.const K : A ⥤ K ⥤ A).Linear R := ⟨fun _ _ => rfl⟩
  ShiftedEnd.correspondenceEquiv R (S := derivedConst K A) (T := 𝟭 _) (ε := e.hom)
    (Functor.bijectiveOnTargets_of_isIso _ (bijectiveOnTargets_derivedConst F F))
    (Functor.bijectiveOnSources_of_isIso _
      (Functor.bijectiveOnSources_id_iff.2 fun _ =>
        (congrArg Function.Bijective (funext ShiftedHom.id_map)).mpr Function.bijective_id))

end OrderTop

section TwoPoints

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w₁} A]
  [HasDerivedCategory.{w₂} (Discrete Bool ⥤ A)]

/-- The greatest element is necessary in `CategoryTheory.bijectiveOnTargets_derivedConst`: for the
set with two elements that are not comparable the constant diagram of an object `Y ≠ 0` has an
endomorphism that does not come from `Y`, the identity at one point and zero at the other. -/
theorem not_surjective_map_derivedConst {Y : A} (hY : ¬ IsZero Y) : ¬ Function.Surjective
    ((derivedConst (Discrete Bool) A).map :
      ((singleFunctor A 0).obj Y ⟶ (singleFunctor A 0).obj Y) → _) := by
  intro h
  let c : A ⥤ Discrete Bool ⥤ A := Functor.const _
  let g : c.obj Y ⟶ c.obj Y := Discrete.natTrans fun j => if j.as then 𝟙 Y else 0
  let i := (c.mapDerivedCategorySingleFunctor 0).app Y
  obtain ⟨α, hα⟩ := h (i.hom ≫ (singleFunctor _ 0).map g ≫ i.inv)
  obtain ⟨a, rfl⟩ := (singleFunctor A 0).map_surjective α
  have h1 : (singleFunctor (Discrete Bool ⥤ A) 0).map (c.map a) = (singleFunctor _ 0).map g := by
    have h2 : c.mapDerivedCategory.map ((singleFunctor A 0).map a) ≫ i.hom =
      i.hom ≫ (singleFunctor _ 0).map (c.map a) :=
      (c.mapDerivedCategorySingleFunctor 0).hom.naturality a
    rw [← cancel_epi i.hom, ← h2]
    exact (congrArg (· ≫ i.hom) hα).trans (by simp)
  have h2 := (singleFunctor (Discrete Bool ⥤ A) 0).map_injective h1
  have h3 : a = 𝟙 Y := congrArg (fun φ => NatTrans.app φ ⟨true⟩) h2
  have h4 : a = 0 := congrArg (fun φ => NatTrans.app φ ⟨false⟩) h2
  exact hY ((IsZero.iff_id_eq_zero Y).2 (h3.symm.trans h4))

end TwoPoints

/-! ### Diagrams in two categories -/

section FullyFaithful

variable {N : Type*} [PartialOrder N] [Finite N] {V : Type*} [Category* V] [Abelian V] {X : Type*}
  [Category* X] [Abelian X] [HasDerivedCategory.{w₁} V] [HasDerivedCategory.{w₂} X]
  [HasDerivedCategory.{w₃} (N ⥤ V)] [HasDerivedCategory.{w₄} (N ⥤ X)]

/-- **Example** for `CategoryTheory.bijectiveOnSources_onDiagrams`. Let `c : V ⥤ X` be an exact
functor that is bijective on all groups of morphisms `W ⟶ W'⟦n⟧` of the derived categories. Then it
has the same property for complexes of diagrams on every finite partially ordered set `N`. -/
theorem bijective_map_onDiagrams (c : V ⥤ X) [c.Additive] [PreservesFiniteLimits c]
    [PreservesFiniteColimits c] (h : ∀ (W W' : DerivedCategory V) (n : ℤ),
      Function.Bijective fun α : ShiftedHom W W' n => α.map c.mapDerivedCategory)
    (M M' : DerivedCategory (N ⥤ V)) (n : ℤ) :
    Function.Bijective fun α : ShiftedHom M M' n => α.map (c.onDiagrams N).mapDerivedCategory := by
  refine Functor.bijectiveOnSources_id_iff.1 (bijectiveOnSources_onDiagrams (𝟙 _) fun J I => ?_) n
  have : IsIso (derivedValueMap (𝟙 ((c.onDiagrams N).mapDerivedCategory.obj M')) J) := by
    unfold derivedValueMap
    infer_instance
  exact Functor.bijectiveOnSources_of_isIso _ (Functor.bijectiveOnSources_id_iff.2 (h _ _))

/-- Let `K` have a greatest element. Then the diagrams on `N × K` that are constant in the direction
of `K` have the same morphisms in the derived category as the diagrams on `N`. -/
example {K : Type*} [PartialOrder K] [OrderTop K] [HasDerivedCategory.{w₂} (K ⥤ V)]
    [HasDerivedCategory.{w₄} (N ⥤ K ⥤ V)] (M M' : DerivedCategory (N ⥤ V)) (n : ℤ) :
    Function.Bijective fun α : ShiftedHom M M' n =>
      α.map ((Functor.const K).onDiagrams N).mapDerivedCategory :=
  bijective_map_onDiagrams _
    (fun W W' => Functor.bijectiveOnTargets_id_iff.1 (bijectiveOnTargets_derivedConst W W')) M M' n

end FullyFaithful

end CategoryTheory
