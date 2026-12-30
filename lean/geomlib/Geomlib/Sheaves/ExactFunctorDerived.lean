/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.BoundedDevissage
import Geomlib.Sheaves.Devissage
import Geomlib.Sheaves.DiagramDevissage
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Localization.Bousfield

/-!
# Exact functors on derived categories, and bijections on morphisms

An exact functor `F : A ⥤ B` between abelian categories induces the functor `F.mapDerivedCategory`
between the derived categories, and a natural transformation `τ : F ⟶ G` induces a natural
transformation. This file contains what is needed to check statements about these functors on the
homology objects of a complex.

## Main definitions

* `CategoryTheory.Functor.mapDerivedCategoryHomologyIso F n`: the isomorphism
  `H^n(F X) ≅ F(H^n(X))`, natural in `X` and, by
  `CategoryTheory.NatTrans.mapDerivedCategoryHomologyIso_naturality`, in `F`.
* `CategoryTheory.Functor.mapDerivedCategorySingleMap T₁ T₂ f n`: a morphism `T₁(V₁) ⟶ T₂(V₂)`
  between values of exact functors, as a morphism of complexes in degree `n`.
* `CategoryTheory.bijectiveOnHomsTo E`: the class of the morphisms `f : X ⟶ Y` such that the
  composition with `f` is a bijection from `Hom (Y, E⟦n⟧)` to `Hom (X, E⟦n⟧)` for all `n`. It has
  the two-out-of-three property.

## Main results

* `CategoryTheory.NatTrans.exists_mapDerivedCategory_distTriang`: a short exact sequence of exact
  functors gives distinguished triangles.
* `CategoryTheory.Functor.isIso_mapDerivedCategory_map_iff`,
  `CategoryTheory.NatTrans.isIso_map_mapDerivedCategory_app`: isomorphisms can be tested on the
  homology objects.
* `CategoryTheory.prop_of_bounded_of_homology`: induction for the bounded complexes whose homology
  objects have a given property.
* `CategoryTheory.bounded_of_derivedEvaluation`: a complex of diagrams over a finite category is
  bounded if its values are bounded.
* `CategoryTheory.Functor.bijectiveOnTargets_singleFunctor`: bijections on the groups `Ext` give
  bijections on the morphisms from an object to a bounded complex.
* `CategoryTheory.Functor.bijectiveOnSources_of_retraction`: a comparison for a functor `T` follows
  from one for a functor `G` with `G T = 𝟭`.
* `CategoryTheory.bijectiveOnHomsTo_of_homology`,
  `CategoryTheory.NatTrans.bijectiveOnHomsTo_mapDerivedCategory_app`: if all extensions of the
  kernels and the cokernels of `H^i(f)` by the homology objects of `E` are zero, then `f` is in
  `bijectiveOnHomsTo E`.
-/

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w₁ w₂ w₃ w₄ w w'

namespace CategoryTheory

variable {A : Type*} [Category* A] [Abelian A] {B : Type*} [Category* B] [Abelian B]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]

section Homology

variable (F G : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The homology objects of a complex and an exact functor `F` commute, for complexes. -/
private noncomputable def mapHomologyIso (n : ℤ) :
    F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor B (.up ℤ) n ≅
      HomologicalComplex.homologyFunctor A (.up ℤ) n ⋙ F :=
  NatIso.ofComponents (fun K => (K.sc n).mapHomologyIso F) fun f =>
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor A (.up ℤ) n).map f) F

private noncomputable def homologyIsoQ (n : ℤ) :
    Q ⋙ F.mapDerivedCategory ⋙ homologyFunctor B n ≅ Q ⋙ homologyFunctor A n ⋙ F :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (homologyFunctorFactors B n) ≪≫ mapHomologyIso F n ≪≫
    (Functor.isoWhiskerRight (homologyFunctorFactors A n) F).symm ≪≫ Functor.associator _ _ _

/-- **An exact functor commutes with the homology objects**: `H^n(F X) = F(H^n(X))` for the objects
`X` of the derived category. -/
noncomputable def Functor.mapDerivedCategoryHomologyIso (n : ℤ) :
    F.mapDerivedCategory ⋙ homologyFunctor B n ≅ homologyFunctor A n ⋙ F :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso A (.up ℤ))
    (Q ⋙ F.mapDerivedCategory ⋙ homologyFunctor B n) (Q ⋙ homologyFunctor A n ⋙ F) _ _
    (homologyIsoQ F n)

private theorem mapDerivedCategoryHomologyIso_hom_app_Q (n : ℤ) (K : CochainComplex A ℤ) :
    (F.mapDerivedCategoryHomologyIso n).hom.app (Q.obj K) =
      (homologyFunctor B n).map (F.mapDerivedCategoryFactors.hom.app K) ≫
        (homologyFunctorFactors B n).hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        ((K.sc n).mapHomologyIso F).hom ≫ F.map ((homologyFunctorFactors A n).inv.app K) := by
  refine (Localization.liftNatTrans_app ..).trans ?_
  simp only [homologyIsoQ, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_inv, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Functor.associator_hom_app, Localization.Lifting.iso]
  simp
  rfl

variable {F G}

/-- The isomorphism `H^n(F X) = F(H^n(X))` is natural in `F`. -/
@[reassoc]
theorem NatTrans.mapDerivedCategoryHomologyIso_naturality (τ : F ⟶ G) (n : ℤ)
    (X : DerivedCategory A) :
    (homologyFunctor B n).map (τ.mapDerivedCategory.app X) ≫
        (G.mapDerivedCategoryHomologyIso n).hom.app X =
      (F.mapDerivedCategoryHomologyIso n).hom.app X ≫ τ.app ((homologyFunctor A n).obj X) := by
  let a : F.mapDerivedCategory ⋙ homologyFunctor B n ⟶ homologyFunctor A n ⋙ G :=
    Functor.whiskerRight τ.mapDerivedCategory _ ≫ (G.mapDerivedCategoryHomologyIso n).hom
  let b : F.mapDerivedCategory ⋙ homologyFunctor B n ⟶ homologyFunctor A n ⋙ G :=
    (F.mapDerivedCategoryHomologyIso n).hom ≫ Functor.whiskerLeft _ τ
  suffices a = b from NatTrans.congr_app this X
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (.up ℤ)) fun K => ?_
  have h1 : HomologicalComplex.homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app K) n ≫
      ((K.sc n).mapHomologyIso G).hom = ((K.sc n).mapHomologyIso F).hom ≫ τ.app (K.homology n) := by
    rw [← Iso.eq_comp_inv, Category.assoc]
    exact ShortComplex.homologyMap_mapNatTrans (K.sc n) τ
  dsimp only [a, b, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [mapDerivedCategoryHomologyIso_hom_app_Q, mapDerivedCategoryHomologyIso_hom_app_Q,
    NatTrans.mapDerivedCategory_app_Q_obj]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (homologyFunctor B n) (G.mapDerivedCategoryFactors.inv.app K),
    Iso.inv_hom_id_app]
  simp only [Functor.comp_obj, Functor.map_id, Category.id_comp]
  rw [homologyFunctorFactors_hom_naturality_assoc, reassoc_of% h1]
  congr 3
  exact (τ.naturality ((homologyFunctorFactors A n).inv.app K)).symm

/-- If `F ⟶ G ⟶ H` is a short exact sequence at every object, then there are distinguished triangles
`F X ⟶ G X ⟶ H X ⟶` for the objects `X` of the derived category. -/
theorem NatTrans.exists_mapDerivedCategory_distTriang {H : A ⥤ B} [H.Additive]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H] (τ : F ⟶ G) (σ : G ⟶ H)
    (w : ∀ V, τ.app V ≫ σ.app V = 0) (h : ∀ V, (ShortComplex.mk _ _ (w V)).ShortExact)
    (X : DerivedCategory A) : ∃ δ, Triangle.mk (τ.mapDerivedCategory.app X)
      (σ.mapDerivedCategory.app X) δ ∈ distTriang (DerivedCategory B) := by
  let K := Q.objPreimage X
  let e : Q.obj K ≅ X := Q.objObjPreimageIso X
  let S : ShortComplex (CochainComplex B ℤ) :=
    ShortComplex.mk ((τ.mapHomologicalComplex (.up ℤ)).app K)
      ((σ.mapHomologicalComplex (.up ℤ)).app K) (by ext i; exact w (K.X i))
  have hS : S.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact S fun i =>
    h (K.X i)
  let e₁ := F.mapDerivedCategory.mapIso e.symm ≪≫ F.mapDerivedCategoryFactors.app K
  let e₂ := G.mapDerivedCategory.mapIso e.symm ≪≫ G.mapDerivedCategoryFactors.app K
  let e₃ := H.mapDerivedCategory.mapIso e.symm ≪≫ H.mapDerivedCategoryFactors.app K
  have h₁ : τ.mapDerivedCategory.app X ≫ e₂.hom = e₁.hom ≫ Q.map S.f := by
    simp only [e₁, e₂, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
      Category.assoc, ← NatTrans.naturality_assoc, NatTrans.mapDerivedCategory_app_Q_obj]
    simp [S]
  have h₂ : σ.mapDerivedCategory.app X ≫ e₃.hom = e₂.hom ≫ Q.map S.g := by
    simp only [e₂, e₃, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
      Category.assoc, ← NatTrans.naturality_assoc, NatTrans.mapDerivedCategory_app_Q_obj]
    simp [S]
  refine ⟨e₃.hom ≫ triangleOfSESδ hS ≫ e₁.inv⟦(1 : ℤ)⟧', isomorphic_distinguished _
    (triangleOfSES_distinguished hS) _ (Triangle.isoMk _ _ e₁ e₂ e₃ h₁ h₂ ?_)⟩
  change (e₃.hom ≫ triangleOfSESδ hS ≫ e₁.inv⟦(1 : ℤ)⟧') ≫ e₁.hom⟦(1 : ℤ)⟧' =
    e₃.hom ≫ triangleOfSESδ hS
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, e₁.inv_hom_id]
  exact congrArg (fun f => e₃.hom ≫ triangleOfSESδ hS ≫ f) (Functor.map_id _ _) |>.trans
    (congrArg (e₃.hom ≫ ·) (Category.comp_id _))

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C] (H : B ⥤ C) [H.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- That an exact functor `H` maps a morphism `f` of the derived category to an isomorphism can be
tested on the maps between the homology objects. -/
theorem Functor.isIso_mapDerivedCategory_map_iff {X Y : DerivedCategory B} (f : X ⟶ Y) :
    IsIso (H.mapDerivedCategory.map f) ↔ ∀ n, IsIso (H.map ((homologyFunctor B n).map f)) := by
  rw [DerivedCategory.isIso_iff]
  exact forall_congr' fun n => (NatIso.isIso_map_iff (H.mapDerivedCategoryHomologyIso n) f)

/-- If an exact functor reflects isomorphisms, then the functor between the derived categories
reflects isomorphisms. -/
instance [H.ReflectsIsomorphisms] : H.mapDerivedCategory.ReflectsIsomorphisms where
  reflects f _ := (_root_.DerivedCategory.isIso_iff (f := f)).2 fun n =>
    have := (H.isIso_mapDerivedCategory_map_iff f).1 inferInstance n
    isIso_of_reflects_iso _ H

/-- Let `τ : F ⟶ G` be a natural transformation between exact functors, and let `H` be an exact
functor. If `H` maps `F(W) ⟶ G(W)` to an isomorphism for the homology objects `W` of `X`, then it
maps `F X ⟶ G X` to an isomorphism. -/
theorem NatTrans.isIso_map_mapDerivedCategory_app (τ : F ⟶ G) (X : DerivedCategory A)
    (h : ∀ n, IsIso (H.map (τ.app ((homologyFunctor A n).obj X)))) :
    IsIso (H.mapDerivedCategory.map (τ.mapDerivedCategory.app X)) := by
  refine (H.isIso_mapDerivedCategory_map_iff _).2 fun n => ?_
  have h1 := τ.mapDerivedCategoryHomologyIso_naturality n X
  rw [← Iso.app_hom, ← Iso.app_hom, ← Iso.eq_comp_inv] at h1
  rw [h1, Functor.map_comp, Functor.map_comp]
  have := h n
  infer_instance

section Single

variable {A₁ A₂ : Type*} [Category* A₁] [Abelian A₁] [Category* A₂] [Abelian A₂]
  [HasDerivedCategory.{w₃} A₁] [HasDerivedCategory.{w₄} A₂]
  (T₁ : A₁ ⥤ A) (T₂ : A₂ ⥤ A) [T₁.Additive] [PreservesFiniteLimits T₁]
  [PreservesFiniteColimits T₁] [T₂.Additive] [PreservesFiniteLimits T₂]
  [PreservesFiniteColimits T₂] {V₁ : A₁} {V₂ : A₂}

/-- Let `T₁` and `T₂` be exact functors with values in `A`. A morphism `T₁(V₁) ⟶ T₂(V₂)` of `A` as a
morphism of complexes in degree `n`. -/
noncomputable def Functor.mapDerivedCategorySingleMap (f : T₁.obj V₁ ⟶ T₂.obj V₂) (n : ℤ) :
    T₁.mapDerivedCategory.obj ((singleFunctor A₁ n).obj V₁) ⟶
      T₂.mapDerivedCategory.obj ((singleFunctor A₂ n).obj V₂) :=
  (T₁.mapDerivedCategorySingleFunctor n).hom.app V₁ ≫ (singleFunctor A n).map f ≫
    (T₂.mapDerivedCategorySingleFunctor n).inv.app V₂

/-- If the composition of the exact functors `F` and `H` maps `f` to an isomorphism, then it does so
also with `f` as a morphism of complexes in degree `n`. -/
theorem Functor.isIso_map_mapDerivedCategorySingleMap (f : T₁.obj V₁ ⟶ T₂.obj V₂) (n : ℤ)
    (h : IsIso (H.map (F.map f))) : IsIso (H.mapDerivedCategory.map
      (F.mapDerivedCategory.map (T₁.mapDerivedCategorySingleMap T₂ f n))) := by
  let e : (singleFunctor A n ⋙ F.mapDerivedCategory) ⋙ H.mapDerivedCategory ≅
      (F ⋙ H) ⋙ singleFunctor C n :=
    Functor.isoWhiskerRight (F.mapDerivedCategorySingleFunctor n) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F (H.mapDerivedCategorySingleFunctor n) ≪≫
      (Functor.associator _ _ _).symm
  have h1 : IsIso (H.mapDerivedCategory.map (F.mapDerivedCategory.map
      ((singleFunctor A n).map f))) :=
    (NatIso.isIso_map_iff e f).2
      (inferInstanceAs (IsIso ((singleFunctor C n).map (H.map (F.map f)))))
  rw [mapDerivedCategorySingleMap, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Functor.map_comp]
  infer_instance

end Single

end Homology

/-! ### Induction on the homology objects -/

section Induction

/-- **Induction for bounded complexes with restricted homology objects.** Let `P` be a class of
objects of an abelian category `A`, and look at the bounded complexes with homology objects in `P`.
A property `R` holds for all of them if it holds for the objects of `P`, placed in any degree, and
if it holds for the middle term of a distinguished triangle of such complexes whenever it holds for
the outer terms. In contrast to `DerivedCategory.prop_of_homology` these complexes need not form a
triangulated subcategory. -/
theorem prop_of_bounded_of_homology (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms]
    [P.ContainsZero] (R : ObjectProperty (DerivedCategory A)) [R.IsClosedUnderIsomorphisms]
    (h₁ : ∀ V, P V → ∀ n, R ((singleFunctor A n).obj V))
    (h₂ : ∀ T ∈ distTriang (DerivedCategory A),
      (TStructure.t.bounded T.obj₁ ∧ ∀ n, P ((homologyFunctor A n).obj T.obj₁)) →
      (TStructure.t.bounded T.obj₃ ∧ ∀ n, P ((homologyFunctor A n).obj T.obj₃)) →
      R T.obj₁ → R T.obj₃ → R T.obj₂) {X : DerivedCategory A} (hX : TStructure.t.bounded X)
    (h : ∀ n, P ((homologyFunctor A n).obj X)) : R X := by
  have hP {V : A} (hV : IsZero V) : P V := by
    obtain ⟨Z, hZ, hZ'⟩ := P.exists_prop_of_containsZero
    exact P.prop_of_iso (hZ.iso hV) hZ'
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hX
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b ≤ a - 1 + m := ⟨(b - (a - 1)).toNat, by lia⟩
  have hb' : TStructure.t.IsLE X (a - 1 + m) := TStructure.t.isLE_of_le _ b _ hm
  clear hb hm
  induction m generalizing X with
  | zero =>
    have h3 : TStructure.t.IsLE X (a - 1) :=
      TStructure.t.isLE_of_le _ (a - 1 + (0 : ℕ)) _ (by simp)
    have h4 : IsZero X := TStructure.t.isZero X (a - 1) a (by lia)
    exact R.prop_of_iso (((singleFunctor A 0).map_isZero (isZero_zero _)).iso h4)
      (h₁ _ (hP (isZero_zero _)) 0)
  | succ m ih =>
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n = a + m := ⟨_, rfl⟩
    have hT := TStructure.t.triangleLTGE_distinguished n X
    let X₁ := (TStructure.t.truncLT n).obj X
    let X₃ := (TStructure.t.truncGE n).obj X
    let ι : X₁ ⟶ X := (TStructure.t.truncLTι n).app X
    let π : X ⟶ X₃ := (TStructure.t.truncGEπ n).app X
    have g1 : TStructure.t.IsLE X₁ (n - 1) := inferInstance
    have g2 : TStructure.t.IsLE X₁ (a - 1 + m) := TStructure.t.isLE_of_le _ (n - 1) _ (by lia)
    have g3 : TStructure.t.IsGE X₃ n := inferInstance
    have g4 : TStructure.t.IsLE X n := TStructure.t.isLE_of_le _ (a - 1 + (m + 1 : ℕ)) _
      (by push_cast; lia)
    -- the homology objects of `X` are those of `X₁` below `n`, and those of `X₃` from `n` on
    have k1 (i : ℤ) (hi : n ≤ i) : IsZero ((homologyFunctor A i).obj X₁) :=
      isZero_of_isLE X₁ (n - 1) i (by lia)
    have k3 (i : ℤ) (hi : i < n) : IsZero ((homologyFunctor A i).obj X₃) :=
      isZero_of_isGE X₃ n i hi
    have e1 (i : ℤ) (hi : i < n) : IsIso ((homologyFunctor A i).map ι) := by
      have : Mono ((homologyFunctor A i).map ι) :=
        (HomologySequence.mono_homologyMap_mor₁_iff _ hT (i - 1) i).2
          ((k3 (i - 1) (by lia)).eq_of_src _ _)
      have : Epi ((homologyFunctor A i).map ι) :=
        (HomologySequence.epi_homologyMap_mor₁_iff _ hT i).2 ((k3 i hi).eq_of_tgt _ _)
      exact isIso_of_mono_of_epi _
    have e3 (i : ℤ) (hi : n ≤ i) : IsIso ((homologyFunctor A i).map π) := by
      have : Mono ((homologyFunctor A i).map π) :=
        (HomologySequence.mono_homologyMap_mor₂_iff _ hT i).2 ((k1 i hi).eq_of_src _ _)
      have : Epi ((homologyFunctor A i).map π) :=
        (HomologySequence.epi_homologyMap_mor₂_iff _ hT i (i + 1)).2
          ((k1 (i + 1) (by lia)).eq_of_tgt _ _)
      exact isIso_of_mono_of_epi _
    have g5 : TStructure.t.IsGE X₁ a := (isGE_iff _ _).2 fun i hi => by
      have := e1 i (by lia)
      exact (isZero_of_isGE X a i hi).of_iso (asIso ((homologyFunctor A i).map ι))
    have g6 : TStructure.t.IsLE X₃ n := (isLE_iff _ _).2 fun i hi => by
      have := e3 i hi.le
      exact (isZero_of_isLE X n i hi).of_iso (asIso ((homologyFunctor A i).map π)).symm
    have p1 (i : ℤ) : P ((homologyFunctor A i).obj X₁) := by
      obtain hi | hi := lt_or_ge i n
      · have := e1 i hi
        exact P.prop_of_iso (asIso ((homologyFunctor A i).map ι)).symm (h i)
      · exact hP (k1 i hi)
    have p3 (i : ℤ) : P ((homologyFunctor A i).obj X₃) := by
      obtain hi | hi := lt_or_ge i n
      · exact hP (k3 i hi)
      · have := e3 i hi
        exact P.prop_of_iso (asIso ((homologyFunctor A i).map π)) (h i)
    obtain ⟨V, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X₃ n
    refine h₂ _ hT ⟨⟨⟨a, g5⟩, ⟨_, g2⟩⟩, p1⟩ ⟨⟨⟨n, g3⟩, ⟨n, g6⟩⟩, p3⟩ (ih p1 g5 g2) ?_
    refine R.prop_of_iso e.symm (h₁ V (P.prop_of_iso ?_ (p3 n)) n)
    exact (homologyFunctor A n).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso A n).app V

end Induction

/-! ### Complexes of diagrams -/

section Diagrams

variable {N : Type*} [Category* N] [HasDerivedCategory.{w} (N ⥤ A)]

/-- For finitely many `J` a complex of diagrams is bounded if its values are bounded. -/
theorem bounded_of_derivedEvaluation [Finite N] {X : DerivedCategory (N ⥤ A)}
    (h : ∀ J, TStructure.t.bounded ((derivedEvaluation A J).obj X)) : TStructure.t.bounded X := by
  have key (n : ℤ) (h : ∀ J, IsZero ((homologyFunctor A n).obj ((derivedEvaluation A J).obj X))) :
      IsZero ((homologyFunctor (N ⥤ A) n).obj X) := by
    rw [Functor.isZero_iff]
    exact fun J => (h J).of_iso
      ((((evaluation N A).obj J).mapDerivedCategoryHomologyIso n).app X).symm
  choose a ha using fun J => (h J).1
  choose b hb using fun J => (h J).2
  obtain ⟨a', ha'⟩ := (Set.finite_range a).bddBelow
  obtain ⟨b', hb'⟩ := (Set.finite_range b).bddAbove
  refine ⟨⟨a', (isGE_iff X a').2 fun i hi => key i fun J => ?_⟩,
    ⟨b', (isLE_iff X b').2 fun i hi => key i fun J => ?_⟩⟩
  · have := ha J
    exact isZero_of_isGE _ (a J) i (hi.trans_le (ha' ⟨J, rfl⟩))
  · have := hb J
    exact isZero_of_isLE _ (b J) i ((hb' ⟨J, rfl⟩).trans_lt hi)

end Diagrams

/-! ### Bijections on morphisms -/

section Ext

variable (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [HasDerivedCategory.{w₂} B] in
private theorem hom_eq_zero_of_neg {V W : A} {n : ℤ} (hn : n < 0)
    (f : (singleFunctor A 0).obj V ⟶ ((singleFunctor A 0).obj W)⟦n⟧) : f = 0 := by
  have h : TStructure.t.IsGE (((singleFunctor A 0).obj W)⟦n⟧) (-n) :=
    TStructure.t.isGE_shift _ 0 n (-n) (by lia)
  exact TStructure.t.zero f 0 (-n) (by lia)

/-- Let the maps `Ext^m (V, W) → Ext^m (F V, F W)` be bijective for the homology objects `W` of a
bounded complex `Y` and for all `m`. Then the maps `Hom (V, Y⟦n⟧) → Hom (F V, (F Y)⟦n⟧)` are
bijective for all `n : ℤ`. -/
theorem Functor.bijectiveOnTargets_singleFunctor [HasExt.{w} A] [HasExt.{w'} B] {V : A}
    {Y : DerivedCategory A} (hY : TStructure.t.bounded Y)
    (h : ∀ (j : ℤ) (m : ℕ), Function.Bijective
      (F.mapExtAddHom V ((homologyFunctor A j).obj Y) m : Abelian.Ext.{w} _ _ m → _)) :
    F.mapDerivedCategory.bijectiveOnTargets
      (𝟙 (F.mapDerivedCategory.obj ((singleFunctor A 0).obj V))) Y := by
  refine prop_of_homology _ hY fun j => ?_
  rw [Functor.bijectiveOnTargets_id_iff]
  intro n
  let W := (homologyFunctor A j).obj Y
  let eV := (F.mapDerivedCategorySingleFunctor 0).app V
  let eW := (F.mapDerivedCategorySingleFunctor 0).app W
  -- the conjugation with these isomorphisms
  let c (f : ShiftedHom (F.mapDerivedCategory.obj ((singleFunctor A 0).obj V))
      (F.mapDerivedCategory.obj ((singleFunctor A 0).obj W)) n) :
      ShiftedHom ((singleFunctor B 0).obj (F.obj V)) ((singleFunctor B 0).obj (F.obj W)) n :=
    eV.inv ≫ f ≫ eW.hom⟦n⟧'
  have hc : Function.Bijective c := Function.Bijective.comp
    (g := fun f => eV.inv ≫ f) (f := fun f => f ≫ eW.hom⟦n⟧')
    eV.homFromEquiv.bijective
    ((shiftFunctor (DerivedCategory B) n).mapIso eW).homToEquiv.bijective
  refine (hc.of_comp_iff' _).1 ?_
  obtain hn | hn := lt_or_ge n 0
  · exact ⟨fun f g _ => (hom_eq_zero_of_neg hn f).trans (hom_eq_zero_of_neg hn g).symm,
      fun g => ⟨0, (hom_eq_zero_of_neg hn _).trans (hom_eq_zero_of_neg hn g).symm⟩⟩
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    refine (Function.Bijective.of_comp_iff _
      (Abelian.Ext.homEquiv (X := V) (Y := W)).bijective).1 ?_
    refine (congrArg Function.Bijective (funext fun e => ?_)).mpr
      ((Abelian.Ext.homEquiv (X := F.obj V) (Y := F.obj W)).bijective.comp (h j m))
    exact (Abelian.Ext.mapExactFunctor_hom F e).symm

end Ext

section Shift

variable {C D : Type*} [Category* C] [HasShift C ℤ] [Category* D] [HasShift D ℤ] {T : C ⥤ D}
  [T.CommShift ℤ] {G : D ⥤ C} [G.CommShift ℤ]

/-- Let `T : C ⥤ D` and `G : D ⥤ C` be functors with `G T = 𝟭`, and let `ε : T Y ⟶ Z` be a morphism
that `G` maps to an isomorphism. If `G` is bijective on the morphisms `T X ⟶ Z⟦n⟧` for all `n`, then
the map `Hom (X, Y⟦n⟧) → Hom (T X, Z⟦n⟧)`, `α ↦ T α ≫ ε⟦n⟧`, is bijective for all `n : ℤ`. -/
theorem Functor.bijectiveOnSources_of_retraction (σ : 𝟭 C ≅ T ⋙ G) [NatTrans.CommShift σ.hom ℤ]
    {X Y : C} {Z : D} (ε : T.obj Y ⟶ Z) [IsIso (G.map ε)]
    (h : G.bijectiveOnTargets (𝟙 (G.obj (T.obj X))) Z) : T.bijectiveOnSources ε X := fun n => by
  rw [Functor.bijectiveOnTargets_id_iff] at h
  let u : Y ≅ G.obj Z := σ.app Y ≪≫ asIso (G.map ε)
  have key (α : ShiftedHom X Y n) : ShiftedHom.map (X := T.obj X) (Y := Z) (α.map T ≫ ε⟦n⟧') G =
      σ.inv.app X ≫ α ≫ u.hom⟦n⟧' := by
    have h1 := ShiftedHom.map_naturality_1 α σ
    rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.id_map, ShiftedHom.comp_map] at h1
    rw [← ShiftedHom.comp_mk₀ _ 0 rfl, ShiftedHom.map_comp _ _ (zero_add n), ShiftedHom.map_mk₀,
      ShiftedHom.comp_mk₀, ← h1]
    simp [u]
  refine ((h n).of_comp_iff' _).1 ?_
  refine (congrArg Function.Bijective (funext key)).mpr ?_
  exact ((σ.app X).homFromEquiv (Z := (G.obj Z)⟦n⟧)).bijective.comp
    ((shiftFunctor C n).mapIso u).homToEquiv.bijective

end Shift

section Local

variable {D : Type*} [Category* D] [HasShift D ℤ]

/-- The class of the morphisms `f : X ⟶ Y` such that the composition with `f` is a bijection from
`Hom (Y, E⟦n⟧)` to `Hom (X, E⟦n⟧)` for all `n : ℤ`. -/
def bijectiveOnHomsTo (E : D) : MorphismProperty D := fun _ Y f =>
  ∀ n : ℤ, Function.Bijective fun g : Y ⟶ E⟦n⟧ => f ≫ g

private theorem bijectiveOnHomsTo_eq (E : D) :
    bijectiveOnHomsTo E = (ObjectProperty.ofObj fun n : ℤ => E⟦n⟧).isLocal := by
  ext X Y f
  refine ⟨fun h => ?_, fun h n => h _ ⟨n⟩⟩
  rintro _ ⟨n⟩
  exact h n

instance (E : D) : (bijectiveOnHomsTo E).IsMultiplicative :=
  bijectiveOnHomsTo_eq E ▸ inferInstance

instance (E : D) : (bijectiveOnHomsTo E).HasTwoOutOfThreeProperty :=
  bijectiveOnHomsTo_eq E ▸ inferInstance

theorem bijectiveOnHomsTo_of_isIso (E : D) {X Y : D} (f : X ⟶ Y) [IsIso f] :
    bijectiveOnHomsTo E f :=
  bijectiveOnHomsTo_eq E ▸ ObjectProperty.isLocal_of_isIso _ f

variable [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- If all morphisms from the cone of `f` to the `E⟦n⟧` are zero, then the composition with `f` is
bijective. -/
theorem bijectiveOnHomsTo_of_distTriang {E : D} {T : Triangle D} (hT : T ∈ distTriang D)
    (h : ∀ (n : ℤ) (g : T.obj₃ ⟶ E⟦n⟧), g = 0) : bijectiveOnHomsTo E T.mor₁ := by
  let P : ObjectProperty D :=
    ((ObjectProperty.ofObj fun _ : Unit => E).shiftClosure ℤ).leftOrthogonal
  have h1 : P.trW T.mor₁ := by
    refine ObjectProperty.trW.mk P hT ?_
    rintro Z g ⟨_, n, e, ⟨⟩⟩
    rw [← cancel_mono e.hom, zero_comp]
    exact h n _
  have h2 (n : ℤ) : P.rightOrthogonal (E⟦n⟧) := fun Z g hZ => hZ g ⟨_, n, Iso.refl _, ⟨()⟩⟩
  rw [← ObjectProperty.isLocal_trW] at h2
  exact fun n => h2 n _ h1

end Local

section Cone

variable [HasExt.{w} A]

omit [HasDerivedCategory.{w₁} A] in
/-- If all extensions of `W` by the outer terms of a short exact sequence are zero, then those by
the middle term are zero. -/
private theorem ext_eq_zero_of_shortExact {S : ShortComplex A} (hS : S.ShortExact) {W : A}
    (h₁ : ∀ (m : ℕ) (a : Abelian.Ext.{w} S.X₁ W m), a = 0)
    (h₃ : ∀ (m : ℕ) (a : Abelian.Ext.{w} S.X₃ W m), a = 0) (m : ℕ) (a : Abelian.Ext.{w} S.X₂ W m) :
    a = 0 := by
  obtain ⟨b, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₂ hS W a (h₁ m _)
  rw [h₃ m b, Abelian.Ext.comp_zero]

/-- **Bijections by dévissage.** Let `f : X ⟶ Y` be a morphism between bounded complexes, and `E` a
bounded complex. Suppose that the groups `Ext` from the kernels and the cokernels of the maps
`H^i(X) ⟶ H^i(Y)` to the homology objects of `E` are zero in all degrees. Then the composition with
`f` is a bijection from `Hom (Y, E⟦n⟧)` to `Hom (X, E⟦n⟧)` for all `n : ℤ`. -/
theorem bijectiveOnHomsTo_of_homology {X Y E : DerivedCategory A} (f : X ⟶ Y)
    (hX : TStructure.t.bounded X) (hY : TStructure.t.bounded Y) (hE : TStructure.t.bounded E)
    (h : ∀ (i j : ℤ) (m : ℕ)
      (a : Abelian.Ext.{w} (kernel ((homologyFunctor A i).map f)) ((homologyFunctor A j).obj E) m),
      a = 0)
    (h' : ∀ (i j : ℤ) (m : ℕ)
      (a : Abelian.Ext.{w} (cokernel ((homologyFunctor A i).map f))
        ((homologyFunctor A j).obj E) m), a = 0) :
    bijectiveOnHomsTo E f := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  have hZ : TStructure.t.bounded Z :=
    TStructure.t.bounded.ext_of_isTriangulatedClosed₃ _ hT hX hY
  refine bijectiveOnHomsTo_of_distTriang hT fun n => hom_eq_zero_of_ext_eq_zero hZ hE
    fun i j m => ?_
  -- `H^i(Z)` is an extension of a kernel by a cokernel
  let H (i : ℤ) := homologyFunctor A i
  let d : (H i).obj Z ⟶ (H (i + 1)).obj X :=
    HomologySequence.δ (Triangle.mk f g δ) i (i + 1)
  have w₁ : (H i).map f ≫ (H i).map g = 0 := by
    rw [← Functor.map_comp, show f ≫ g = 0 from comp_distTriang_mor_zero₁₂ _ hT,
      Functor.map_zero]
  have w₂ : (H i).map g ≫ d = 0 := HomologySequence.comp_δ _ hT i (i + 1)
  have w₃ : d ≫ (H (i + 1)).map f = 0 := HomologySequence.δ_comp _ hT i (i + 1)
  have h₁ : (ShortComplex.mk _ _ w₁).Exact := HomologySequence.exact₂ _ hT i
  have h₂ : (ShortComplex.mk _ _ w₂).Exact := HomologySequence.exact₃ _ hT i (i + 1)
  have h₃ : (ShortComplex.mk _ _ w₃).Exact := HomologySequence.exact₁ _ hT i (i + 1)
  let a : cokernel ((H i).map f) ⟶ (H i).obj Z := cokernel.desc _ _ w₁
  let b : (H i).obj Z ⟶ kernel ((H (i + 1)).map f) := kernel.lift _ _ w₃
  have ha : cokernel.π _ ≫ a = (H i).map g := cokernel.π_desc _ _ _
  have hb : b ≫ kernel.ι _ = d := kernel.lift_ι _ _ _
  have w₄ : (H i).map g ≫ b = 0 := by rw [← cancel_mono (kernel.ι _), Category.assoc, hb, w₂,
    zero_comp]
  have w₅ : a ≫ b = 0 := by rw [← cancel_epi (cokernel.π _), reassoc_of% ha, w₄, comp_zero]
  have hS : (ShortComplex.mk a b w₅).ShortExact :=
    { exact := by
        let φ : ShortComplex.mk _ _ w₄ ⟶ ShortComplex.mk _ _ w₂ :=
          { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι _ }
        let ψ : ShortComplex.mk _ _ w₄ ⟶ ShortComplex.mk a b w₅ :=
          { τ₁ := cokernel.π _, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
        have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
        have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
        have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι _))
        have : Epi ψ.τ₁ := inferInstanceAs (Epi (cokernel.π _))
        have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
        have : Mono ψ.τ₃ := inferInstanceAs (Mono (𝟙 _))
        exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1
          ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 h₂)
      mono_f := h₁.mono_cokernelDesc
      epi_g := h₃.epi_kernelLift }
  exact ext_eq_zero_of_shortExact hS (h' i j) (h (i + 1) j) m

omit [HasDerivedCategory.{w₁} A] in
private theorem ext_eq_zero_of_iso {V V' W : A} (e : V ≅ V')
    (h : ∀ (m : ℕ) (a : Abelian.Ext.{w} V W m), a = 0) (m : ℕ) (a : Abelian.Ext.{w} V' W m) :
    a = 0 := by
  rw [← Abelian.Ext.mk₀_id_comp a, ← e.inv_hom_id, ← Abelian.Ext.mk₀_comp_mk₀,
    Abelian.Ext.comp_assoc_of_second_deg_zero, h m (.comp _ a _), Abelian.Ext.comp_zero]

variable {A' : Type*} [Category* A'] [Abelian A'] [HasDerivedCategory.{w₂} A']

/-- Let `τ : F ⟶ G` be a natural transformation between exact functors, and let `X` and `E` be
bounded complexes. Suppose that the groups `Ext` from the kernel and the cokernel of
`F(W) ⟶ G(W)` to the homology objects of `E` are zero in all degrees, for the homology objects `W`
of `X`. Then the composition with `F X ⟶ G X` is a bijection from `Hom (G X, E⟦n⟧)` to
`Hom (F X, E⟦n⟧)` for all `n : ℤ`. -/
theorem NatTrans.bijectiveOnHomsTo_mapDerivedCategory_app {F G : A' ⥤ A} [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (τ : F ⟶ G) {X : DerivedCategory A'} {E : DerivedCategory A}
    (hX : TStructure.t.bounded X) (hE : TStructure.t.bounded E)
    (h : ∀ (i j : ℤ) (m : ℕ) (a : Abelian.Ext.{w} (kernel (τ.app ((homologyFunctor A' i).obj X)))
      ((homologyFunctor A j).obj E) m), a = 0)
    (h' : ∀ (i j : ℤ) (m : ℕ)
      (a : Abelian.Ext.{w} (cokernel (τ.app ((homologyFunctor A' i).obj X)))
      ((homologyFunctor A j).obj E) m), a = 0) :
    bijectiveOnHomsTo E (τ.mapDerivedCategory.app X) := by
  let e (F : A' ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (i : ℤ) :=
    (F.mapDerivedCategoryHomologyIso i).app X
  have w (i : ℤ) : (homologyFunctor A i).map (τ.mapDerivedCategory.app X) ≫ (e G i).hom =
      (e F i).hom ≫ τ.app ((homologyFunctor A' i).obj X) :=
    τ.mapDerivedCategoryHomologyIso_naturality i X
  exact bijectiveOnHomsTo_of_homology _ (bounded_mapDerivedCategory_obj F hX)
    (bounded_mapDerivedCategory_obj G hX) hE
    (fun i j => ext_eq_zero_of_iso (kernel.mapIso _ _ (e F i) (e G i) (w i)).symm (h i j))
    (fun i j => ext_eq_zero_of_iso (cokernel.mapIso _ _ (e F i) (e G i) (w i)).symm (h' i j))

end Cone

end CategoryTheory
