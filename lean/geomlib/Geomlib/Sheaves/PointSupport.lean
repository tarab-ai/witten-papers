/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.DerivedAdjunction
import Geomlib.Sheaves.PerverseTStructure
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Sheaves.Skyscraper

/-!
# A point as a support

Let `x` be a point of `X` such that `{x}` is a set of dimension `0` of the family of closed sets,
let `k` be a field, and let `δ` be the skyscraper sheaf `k` at `x`. The morphisms from `δ` to `F⟦m⟧`
are the cohomology `H^m_x(F)` with support in `x`, and the maps between the stalks at `x` give the
map `H^m_x(F) ⟶ H^m(F)_x`. We show that this map only sees the summands of the perverse cohomology
of `F` whose support is the point `x`.

## Main results

* `DerivedCategory.bijective_homologyFunctor_map_of_projective`: the morphisms from a projective
  object in degree `0` to a complex `L` are the morphisms to `H^0(L)`.
* `ModuleSheaf.bijective_stalk_mapDerivedCategory_map`: the morphisms to a complex that is supported
  in a closed point are the morphisms between the stalks. The complexes need not be bounded.
* `PerverseTStructure.mem_heart_of_iso_skyscraperSheaf`: `δ` is a perverse sheaf.
* `PerverseTStructure.isZero_stalk_of_hasStrictSupport`,
  `PerverseTStructure.shiftedHom_eq_zero_of_hasStrictSupport`: if the strict support of `P` is not
  the point `x`, then `H^m(P)_x = 0` for `m ≥ 0` and `H^m_x(P) = 0` for `m ≤ 0`.
* `PerverseTStructure.bijective_stalk_map`: `H^0_x(P) ⟶ H^0(P)_x` is bijective if `P` has a
  decomposition by strict support.
* `PerverseTStructure.stalk_map_eq_zero_of_hasSupportsIn`: `H^m_x(F) ⟶ H^m(F)_x` is zero for all `m`
  if the point `x` is not a support of `F`.
-/

open CategoryTheory Limits Pretriangulated Triangulated TopologicalSpace Opposite DerivedCategory

universe w w' v v' u u'

/-! ### Morphisms from projective objects to complexes -/

namespace DerivedCategory

open TStructure

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- There are no morphisms from a projective object in degree `0` to a complex in negative
degrees. -/
theorem eq_zero_of_projective_of_isLE (V : A) [Projective V] {M : DerivedCategory A}
    [hM : M.IsLE (-1)] (f : (singleFunctor A 0).obj V ⟶ M) : f = 0 := by
  obtain ⟨M', _, ⟨e⟩⟩ := exists_iso_Q_obj_of_isLE M (-1)
  let K := (CochainComplex.singleFunctor A 0).obj V
  have h1 (n : ℤ) : Projective (K.X n) := by
    obtain rfl | hn := eq_or_ne n 0
    · exact Projective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 V).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 V n hn).projective
  have h2 : K.IsStrictlyLE 0 := inferInstance
  have h3 : K.IsKProjective := K.isKProjective_of_projective 0
  have h4 (g : K ⟶ M') : g = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    obtain hn | hn := le_or_gt n (-1)
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 V n (by lia)).eq_of_src _ _
    · exact (M'.isZero_of_isStrictlyLE (-1) n hn).eq_of_tgt _ _
  let e' := (singleFunctorIsoCompQ A 0).app V
  have h5 (g : Q.obj K ⟶ Q.obj M') : g = 0 := by
    obtain ⟨g', hg'⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K
      ((HomotopyCategory.quotient _ _).obj M')).surjective
        ((quotientCompQhIso A).hom.app K ≫ g ≫ (quotientCompQhIso A).inv.app M')
    obtain ⟨g'', rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g'
    rw [h4 g'', Functor.map_zero, Functor.map_zero] at hg'
    rw [← cancel_epi ((quotientCompQhIso A).hom.app K),
      ← cancel_mono ((quotientCompQhIso A).inv.app M'), Category.assoc, ← hg']
    simp
  rw [← cancel_epi e'.inv, ← cancel_mono e.hom, Category.assoc, comp_zero, zero_comp]
  exact h5 _

/-- The homology of an object that is placed in degree `d` is zero in the other degrees. -/
theorem isZero_homologyFunctor_singleFunctor_obj {d n : ℤ} (hn : n ≠ d) (Y : A) :
    IsZero ((homologyFunctor A n).obj ((singleFunctor A d).obj Y)) := by
  rcases lt_or_gt_of_ne hn with hn | hn
  · exact isZero_of_isGE _ d n hn
  · exact isZero_of_isLE _ d n hn

private theorem isIso_homology_map_truncLEι (n : ℤ) (X : DerivedCategory A) :
    IsIso ((homologyFunctor A n).map ((t.truncLEι n).app X)) :=
  (isIso_coh_map_iff _).1 (t.isIso_coh_map_truncLEι le_rfl X)

private theorem isIso_homology_map_cohπ (n : ℤ) (X : DerivedCategory A) :
    IsIso ((homologyFunctor A n).map ((t.cohπ n).app X)) :=
  (isIso_coh_map_iff _).1 inferInstance

private theorem isZero_homology_coh {n i : ℤ} (hi : i ≠ n) (X : DerivedCategory A) :
    IsZero ((homologyFunctor A i).obj ((t.coh n).obj X)) := by
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact isZero_of_isGE _ n i hi
  · exact isZero_of_isLE _ n i hi

/-- **Morphisms from a projective object** `V` in degree `0` to a complex `L` are the morphisms from
`V` to the homology object `H^0(L)`. -/
theorem bijective_homologyFunctor_map_of_projective (V : A) [Projective V]
    (L : DerivedCategory A) : Function.Bijective
      ((homologyFunctor A 0).map : ((singleFunctor A 0).obj V ⟶ L) → _) := by
  have hι := isIso_homology_map_truncLEι 0 L
  have hπ := isIso_homology_map_cohπ 0 L
  have h1 : t.IsLE ((singleFunctor A 0).obj V) 0 := inferInstance
  have hb := bijective_homologyFunctor_map (L := (t.coh 0).obj L) 0
    (fun n hn => isZero_homologyFunctor_singleFunctor_obj hn V) fun n hn => isZero_homology_coh hn L
  constructor
  · refine (injective_iff_map_eq_zero (homologyFunctor A 0).mapAddHom).2 fun f hf => ?_
    replace hf : (homologyFunctor A 0).map f = 0 := hf
    have h2 : t.liftTruncLE f 0 ≫ (t.cohπ 0).app L = 0 := hb.injective <| by
      rw [Functor.map_zero, Functor.map_comp]
      have h3 : (homologyFunctor A 0).map (t.liftTruncLE f 0) = 0 := by
        rw [← cancel_mono ((homologyFunctor A 0).map ((t.truncLEι 0).app L)), ← Functor.map_comp,
          t.liftTruncLE_ι, hf, zero_comp]
      rw [h3, zero_comp]
    obtain ⟨g, hg⟩ := t.exists_eq_comp_of_comp_cohπ_eq_zero (m := -1) (n := 0) rfl _ h2
    have h4 : ((t.truncLE (-1)).obj L).IsLE (-1) :=
      inferInstanceAs (t.IsLE ((t.truncLE (-1)).obj L) (-1))
    rw [← t.liftTruncLE_ι f 0, hg, eq_zero_of_projective_of_isLE V g, zero_comp]
  · intro u
    obtain ⟨v, hv⟩ := hb.surjective (u ≫ inv ((homologyFunctor A 0).map ((t.truncLEι 0).app L)) ≫
      (homologyFunctor A 0).map ((t.cohπ 0).app L))
    have hT := t.triangleLEGE_distinguished (-1) 0 rfl ((t.truncLE 0).obj L)
    have h2 : (((t.truncLE (-1)).obj ((t.truncLE 0).obj L))⟦(1 : ℤ)⟧).IsLE (-1) := by
      have h3 : t.IsLE (((t.truncLE (-1)).obj ((t.truncLE 0).obj L))⟦(1 : ℤ)⟧) (-2) :=
        t.isLE_shift _ (-1) 1 (-2)
      exact t.isLE_of_le _ (-2) (-1)
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _ hT v (eq_zero_of_projective_of_isLE (hM := h2) V _)
    replace hf : v = f ≫ (t.cohπ 0).app L := hf
    refine ⟨f ≫ (t.truncLEι 0).app L, ?_⟩
    rw [hf, Functor.map_comp, ← Category.assoc, cancel_mono] at hv
    rw [Functor.map_comp, hv, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Let `K` be in degrees `≤ 0`, and let `L` have homology only in degree `0`. Then every morphism
`H^0(K) ⟶ H^0(L)` is given by a morphism `K ⟶ L`. -/
theorem exists_homologyFunctor_map_eq {K L : DerivedCategory A} [hK : K.IsLE 0]
    (hL : ∀ n ≠ 0, IsZero ((homologyFunctor A n).obj L))
    (u : (homologyFunctor A 0).obj K ⟶ (homologyFunctor A 0).obj L) :
    ∃ f : K ⟶ L, (homologyFunctor A 0).map f = u := by
  have hι := isIso_homology_map_truncLEι 0 K
  have hπ := isIso_homology_map_cohπ 0 K
  have h1 : t.IsLE K 0 := hK
  have h2 : IsIso ((t.truncLEι 0).app K) := inferInstance
  obtain ⟨g, hg⟩ := (bijective_homologyFunctor_map (K := (t.coh 0).obj K) 0
    (fun n hn => isZero_homology_coh hn K) hL).surjective
      (inv ((homologyFunctor A 0).map ((t.cohπ 0).app K)) ≫
        (homologyFunctor A 0).map ((t.truncLEι 0).app K) ≫ u)
  exact ⟨inv ((t.truncLEι 0).app K) ≫ (t.cohπ 0).app K ≫ g, by simp [hg]⟩

end DerivedCategory

/-! ### Complexes that are supported in a point -/

namespace ModuleSheaf

variable {k : Type u} [Field k] {X : TopCat.{u}} [HasDerivedCategory.{w} (ModuleSheaf k X)] {x : X}

/-- A morphism between complexes that are supported in the point `x` is an isomorphism if it is an
isomorphism on the stalks of the homology sheaves at `x`. -/
private theorem isIso_of_isIso_stalk {K L : DerivedCategory (ModuleSheaf k X)}
    (hK : ∀ n, supportedOn k {x} ((homologyFunctor _ n).obj K))
    (hL : ∀ n, supportedOn k {x} ((homologyFunctor _ n).obj L)) (f : K ⟶ L)
    (hf : ∀ n, IsIso ((stalk k x).map ((homologyFunctor _ n).map f))) : IsIso f := by
  refine (isIso_iff _ f).2 fun n => ?_
  rw [isIso_iff_stalk]
  intro y
  obtain rfl | hy := eq_or_ne y x
  · exact hf n
  · exact (hK n y hy).isIso (hL n y hy) _

/-- **Morphisms to complexes that are supported in a point** `x`: if `L` is such a complex, the
morphisms from `K` to `L` are the morphisms between the stalks at `x`. -/
theorem bijective_stalk_mapDerivedCategory_map [HasDerivedCategory.{w'} (ModuleCat.{u} k)]
    (hx : IsClosed ({x} : Set X)) (K : DerivedCategory (ModuleSheaf k X))
    {L : DerivedCategory (ModuleSheaf k X)}
    (hL : ∀ n, supportedOn k {x} ((homologyFunctor _ n).obj L)) :
    Function.Bijective ((stalk k x).mapDerivedCategory.map : (K ⟶ L) → _) := by
  classical
  let Φ := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} k) x
  let S : ModuleCat.{u} k ⥤ ModuleSheaf k X := skyscraperSheafFunctor x
  -- the skyscraper sheaf is an exact functor, since the exact sequences over a field split
  have h1 : PreservesLimitsOfSize.{u, u} S := Φ.rightAdjoint_preservesLimits
  have h2 : PreservesFiniteLimits S := PreservesLimitsOfSize.preservesFiniteLimits _
  have h3 : S.Additive := Φ.right_adjoint_additive
  have h4 : PreservesFiniteColimits S := by
    refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun T hT => ?_
    have := hT.epi_g
    have h5 : IsSplitEpi T.g :=
      ⟨⟨⟨Projective.factorThru (𝟙 _) T.g, Projective.factorThru_comp _ _⟩⟩⟩
    exact ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).1 h2 T hT).1,
      inferInstance⟩
  have h5 : IsIso Φ.counit := (NatTrans.isIso_iff_isIso_app _).2 fun V =>
    (skyscraperPresheafStalkOfSpecializes x V specializes_rfl).isIso_hom
  have h6 (V : ModuleCat.{u} k) : supportedOn k {x} (S.obj V) := fun y hy =>
    (skyscraperPresheafStalkOfNotSpecializesIsTerminal x V fun h =>
      hy (h.mem_closed hx rfl)).isZero
  let Φ' := Φ.mapDerivedCategory
  have h7 (n : ℤ) : supportedOn k {x} ((homologyFunctor _ n).obj
      (S.mapDerivedCategory.obj ((stalk k x).mapDerivedCategory.obj L))) :=
    ObjectProperty.prop_of_iso (supportedOn k (X := X) _)
      ((S.mapDerivedCategoryHomologyIso n).app _).symm (h6 _)
  have h8 : IsIso (Φ'.unit.app L) := by
    refine isIso_of_isIso_stalk hL h7 _ fun n => ?_
    have h9 : IsIso ((stalk k x).mapDerivedCategory.map (Φ'.unit.app L)) := by
      have h10 := Φ'.left_triangle_components L
      have : IsIso ((stalk k x).mapDerivedCategory.map (Φ'.unit.app L) ≫
          Φ'.counit.app ((stalk k x).mapDerivedCategory.obj L)) := by
        rw [h10]
        exact IsIso.id _
      exact IsIso.of_isIso_comp_right _
        (Φ'.counit.app ((stalk k x).mapDerivedCategory.obj L))
    exact (NatIso.isIso_map_iff ((stalk k x).mapDerivedCategoryHomologyIso n) (Φ'.unit.app L)).1
      (inferInstanceAs (IsIso ((homologyFunctor _ n).map
        ((stalk k x).mapDerivedCategory.map (Φ'.unit.app L)))))
  have h9 : ((stalk k x).mapDerivedCategory.map : (K ⟶ L) → _) =
      (Φ'.homEquiv _ _).symm ∘ fun f : K ⟶ L => f ≫ Φ'.unit.app L := by
    ext f
    simp only [Function.comp_apply, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    exact ((congrArg _ (Φ'.left_triangle_components L)).trans (Category.comp_id _)).symm
  rw [h9]
  exact (Equiv.bijective _).comp ((isIso_iff_yoneda_map_bijective (Φ'.unit.app L)).1 h8 K)

/-- Let `K` have homology only in degree `0`, and let `L` be supported in the point `x`. Then the
morphisms from `K` to `L` are the linear maps between the stalks at `x` of the homology sheaves in
degree `0`. -/
theorem bijective_stalk_homologyFunctor_map (hx : IsClosed ({x} : Set X))
    {K L : DerivedCategory (ModuleSheaf k X)}
    (hK : ∀ n ≠ 0, IsZero ((homologyFunctor _ n).obj K))
    (hL : ∀ n, supportedOn k {x} ((homologyFunctor _ n).obj L)) :
    Function.Bijective fun f : K ⟶ L => (stalk k x).map ((homologyFunctor _ 0).map f) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  let P := stalk k x
  let H := homologyFunctor (ModuleCat.{u} k) 0
  obtain ⟨V, ⟨e⟩⟩ := exists_iso_singleFunctor_obj (K := P.mapDerivedCategory.obj K) 0 fun n hn =>
    (P.map_isZero (hK n hn)).of_iso ((P.mapDerivedCategoryHomologyIso n).app K)
  have h1 : Function.Bijective
      (H.map : (P.mapDerivedCategory.obj K ⟶ P.mapDerivedCategory.obj L) → _) := by
    refine (Function.Bijective.of_comp_iff'
      (Iso.homCongr (H.mapIso e) (Iso.refl _)).bijective _).1 ?_
    convert (bijective_homologyFunctor_map_of_projective V (P.mapDerivedCategory.obj L)).comp
      (Iso.homCongr e (Iso.refl _)).bijective using 1
    ext1 f
    simp [Iso.homCongr, H]
  have h2 := h1.comp (bijective_stalk_mapDerivedCategory_map hx K hL)
  let α := P.mapDerivedCategoryHomologyIso 0
  have h3 : ((α.app K).homCongr (α.app L)).symm ∘
      (fun f : K ⟶ L => P.map ((homologyFunctor _ 0).map f)) =
      H.map ∘ P.mapDerivedCategory.map := funext fun f => by
    change α.hom.app K ≫ P.map _ ≫ α.inv.app L = _
    rw [← Category.assoc]
    exact (α.app L).comp_inv_eq.2 (α.hom.naturality f).symm
  exact (Function.Bijective.of_comp_iff' (Equiv.bijective _) _).1 (h3 ▸ h2)

/-- Let `K` have no homology in positive degrees, and let `L` be supported in the point `x`, with
homology only in degree `0`. Then every linear map between the stalks at `x` of the homology sheaves
in degree `0` is given by a morphism from `K` to `L`. -/
theorem exists_stalk_homologyFunctor_map_eq (hx : IsClosed ({x} : Set X))
    {K L : DerivedCategory (ModuleSheaf k X)} [K.IsLE 0]
    (hL : ∀ n, supportedOn k {x} ((homologyFunctor _ n).obj L))
    (hL' : ∀ n ≠ 0, IsZero ((homologyFunctor _ n).obj L))
    (u : (stalk k x).obj ((homologyFunctor _ 0).obj K) ⟶
      (stalk k x).obj ((homologyFunctor _ 0).obj L)) :
    ∃ f : K ⟶ L, (stalk k x).map ((homologyFunctor _ 0).map f) = u := by
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  let P := stalk k x
  let α := P.mapDerivedCategoryHomologyIso 0
  have h1 : TStructure.t.IsLE K 0 := inferInstanceAs (K.IsLE 0)
  have h2 : (P.mapDerivedCategory.obj K).IsLE 0 := isLE_mapDerivedCategory_obj P K 0
  obtain ⟨g, hg⟩ := exists_homologyFunctor_map_eq (K := P.mapDerivedCategory.obj K)
    (L := P.mapDerivedCategory.obj L) (fun n hn => (P.map_isZero (hL' n hn)).of_iso
      ((P.mapDerivedCategoryHomologyIso n).app L)) (α.hom.app K ≫ u ≫ α.inv.app L)
  obtain ⟨f, rfl⟩ := (bijective_stalk_mapDerivedCategory_map hx K hL).surjective g
  refine ⟨f, ?_⟩
  have h3 := α.hom.naturality f
  rw [← cancel_epi (α.hom.app K), ← cancel_mono (α.inv.app L), Category.assoc]
  refine Eq.trans ?_ hg
  rw [← Category.assoc]
  exact (α.app L).comp_inv_eq.2 h3.symm

section Skyscraper

variable [∀ U : Opens X, Decidable (x ∈ U)] {K : DerivedCategory (ModuleSheaf k X)}
  {V : ModuleCat.{u} k} (e : K ≅ (singleFunctor _ 0).obj (skyscraperSheaf x V))

include e

private theorem isZero_homology_skyscraper {n : ℤ} (hn : n ≠ 0) :
    IsZero ((homologyFunctor _ n).obj K) :=
  (isZero_homologyFunctor_singleFunctor_obj hn _).of_iso ((homologyFunctor _ n).mapIso e)

private theorem supportedOn_homology_skyscraper (hx : IsClosed ({x} : Set X)) (n : ℤ) :
    supportedOn k {x} ((homologyFunctor _ n).obj K) := by
  obtain rfl | hn := eq_or_ne n 0
  · refine ObjectProperty.prop_of_iso (supportedOn k (X := X) _) ((homologyFunctor _ 0).mapIso e ≪≫
      (singleFunctorCompHomologyFunctorIso _ 0).app _).symm fun y hy => ?_
    exact (skyscraperPresheafStalkOfNotSpecializesIsTerminal x _ fun h =>
      hy (h.mem_closed hx rfl)).isZero
  · exact ObjectProperty.prop_of_isZero _ (isZero_homology_skyscraper e hn)

private theorem nonempty_stalk_homology_skyscraper_iso :
    Nonempty ((stalk k x).obj ((homologyFunctor _ 0).obj K) ≅ V) :=
  ⟨(stalk k x).mapIso ((homologyFunctor _ 0).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso _ 0).app _) ≪≫
      skyscraperPresheafStalkOfSpecializes x V specializes_rfl⟩

end Skyscraper

/-- Between two vector spaces that are not zero there is a linear map that is not zero. -/
private theorem exists_linearMap_ne_zero {V W : ModuleCat.{u} k} (hV : ¬ IsZero V)
    (hW : ¬ IsZero W) : ∃ u : V ⟶ W, u ≠ 0 := by
  rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at hV hW
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k v).1 hv)
  refine ⟨ModuleCat.ofHom (φ.smulRight w), fun h => ?_⟩
  have h1 := congrArg (fun f : V ⟶ W => f v) h
  exact (smul_ne_zero hφ hw) h1

end ModuleSheaf

/-! ### The point as a support -/

namespace PerverseTStructure

variable {X : TopCat.{u}} {k : Type u} [Field k]
  [∀ Y : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Y)]
  {C : Type u'} [Category.{v'} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {𝒞 : ClosedFamily X} {R : C ⥤ DerivedCategory (ModuleSheaf k X)} [R.CommShift ℤ]
  [R.IsTriangulated] [R.Full] [R.Faithful] {p : PerverseTStructure 𝒞 R}
  {x : X} {b : 𝒞.sets} (hb : ((b : Closeds X) : Set X) = {x}) (hdim : 𝒞.dim b = 0)
  [∀ U : Opens X, Decidable (x ∈ U)] {δ : C}
  (e : R.obj δ ≅ (singleFunctor _ 0).obj (skyscraperSheaf x (ModuleCat.of k k)))

omit [R.Full] [R.Faithful] in
private theorem sum_hom_comp_hom {P : p.Perv} (D : p.supports.Decomposition P) :
    ∑ a ∈ D.support, (D.π a).hom ≫ (D.ι a).hom = 𝟙 P.obj := by
  have h := congrArg p.t.heart.ι.map D.total
  rw [Functor.map_sum, p.t.heart.ι.map_id] at h
  exact h

include hb hdim e

omit [R.Full] in
variable (p) in
/-- The skyscraper sheaf at the point `x` is a perverse sheaf. -/
theorem mem_heart_of_iso_skyscraperSheaf : p.t.heart δ := by
  have hx : IsClosed ({x} : Set X) := hb ▸ (b : Closeds X).isClosed
  refine (p.t.mem_heart_iff δ).2 ⟨(p.isLE_iff δ 0).2 fun i => ?_, ?_⟩
  · obtain rfl | hi := eq_or_ne i 0
    · exact ⟨b, fun _ => by simp [hdim], hb ▸ ModuleSheaf.supportedOn_homology_skyscraper e hx 0⟩
    · exact ⟨⊥, fun h => (h (ClosedFamily.coe_bot 𝒞)).elim,
        ObjectProperty.prop_of_isZero _ (ModuleSheaf.isZero_homology_skyscraper e hi)⟩
  · refine (p.t.isGE_iff_orthogonal (-1) 0 rfl δ).2 fun Y f hY => R.map_injective ?_
    have h1 : TStructure.t.IsLE (R.obj Y) (-1) :=
      (DerivedCategory.isLE_iff _ _).2 fun i hi => ((p.isLE_iff Y (-1)).1 hY).isZero hi
    have h2 : TStructure.t.IsGE (R.obj δ) 0 :=
      (DerivedCategory.isGE_iff _ _).2 fun i hi => ModuleSheaf.isZero_homology_skyscraper e hi.ne
    rw [R.map_zero]
    exact TStructure.t.zero _ (-1) 0

/-- The stalks at `x` of a perverse sheaf whose strict support is not the point `x` are zero in the
degrees `m ≥ 0`. -/
theorem isZero_stalk_of_hasStrictSupport {P : p.Perv} {a : 𝒞.sets}
    (hP : p.supports.HasStrictSupport P a) (ha : a ≠ b) {m : ℤ} (hm : 0 ≤ m) :
    IsZero ((ModuleSheaf.stalk k x).obj (p.sheaf P m)) := by
  have hx : IsClosed ({x} : Set X) := hb ▸ (b : Closeds X).isClosed
  have hxb : x ∈ (b : Closeds X) := (hb ▸ rfl : x ∈ ((b : Closeds X) : Set X))
  by_cases hxa : x ∈ (a : Closeds X)
  swap
  · exact hP.supp m x hxa
  have hba : b ≤ a := fun y hy => by
    have h1 : y ∈ ((b : Closeds X) : Set X) := hy
    rw [hb, Set.mem_singleton_iff] at h1
    exact h1 ▸ hxa
  obtain rfl | hm := hm.eq_or_lt
  swap
  · exact (ModuleSheaf.stalk k x).map_isZero (p.isZero_sheaf P hm)
  -- a linear form on the stalk of `H^0(P)` would give a morphism from `P` to the skyscraper sheaf
  by_contra h0
  let Q : p.Perv := ⟨δ, p.mem_heart_of_iso_skyscraperSheaf hb hdim e⟩
  have hQ : p.supports.supp b Q := fun i => hb ▸ ModuleSheaf.supportedOn_homology_skyscraper e hx i
  have h1 : ¬ IsZero ((ModuleSheaf.stalk k x).obj ((homologyFunctor _ 0).obj (R.obj δ))) := by
    obtain ⟨c⟩ := ModuleSheaf.nonempty_stalk_homology_skyscraper_iso e
    rw [c.isZero_iff, ModuleCat.isZero_iff_subsingleton]
    exact not_subsingleton k
  obtain ⟨u, hu⟩ := ModuleSheaf.exists_linearMap_ne_zero h0 h1
  have h2 : (R.obj P.obj).IsLE 0 := (DerivedCategory.isLE_iff _ _).2 fun i hi => p.isZero_sheaf P hi
  obtain ⟨f, hf⟩ := ModuleSheaf.exists_stalk_homologyFunctor_map_eq hx
    (ModuleSheaf.supportedOn_homology_skyscraper e hx)
    (fun n hn => ModuleSheaf.isZero_homology_skyscraper e hn) u
  obtain ⟨f, rfl⟩ := R.map_surjective f
  have h3 : ObjectProperty.homMk (P := p.t.heart) (X := P) (Y := Q) f = 0 :=
    hP.eq_zero_of_supp_target hQ (fun h => ha (le_antisymm h hba)) _
  have h4 : f = 0 := congrArg (fun g => p.t.heart.ι.map g) h3
  refine hu (hf.symm.trans ?_)
  rw [h4, R.map_zero, Functor.map_zero, Functor.map_zero]

omit [R.Full] in
private theorem hom_eq_zero_of_hasStrictSupport {P : p.Perv} {a : 𝒞.sets}
    (hP : p.supports.HasStrictSupport P a) (ha : a ≠ b) (g : δ ⟶ P.obj) : g = 0 := by
  have hx : IsClosed ({x} : Set X) := hb ▸ (b : Closeds X).isClosed
  by_cases hab : a ≤ b
  · -- `a` is empty, and `P` is zero
    have hxa : x ∉ (a : Closeds X) := fun h => ha (le_antisymm hab fun y hy => by
      have h1 : y ∈ ((b : Closeds X) : Set X) := hy
      rw [hb, Set.mem_singleton_iff] at h1
      exact h1 ▸ h)
    have h1 : IsZero (R.obj P.obj) := (isZero_iff_homology _).2 fun n =>
      (ModuleSheaf.isZero_iff_stalk _).2 fun y => hP.supp n y fun hy => by
        have h1 : y ∈ ((b : Closeds X) : Set X) := hab hy
        rw [hb, Set.mem_singleton_iff] at h1
        exact hxa (h1 ▸ hy)
    exact R.map_injective (h1.eq_of_tgt _ _)
  · let Q : p.Perv := ⟨δ, p.mem_heart_of_iso_skyscraperSheaf hb hdim e⟩
    have hQ : p.supports.supp b Q := fun i =>
      hb ▸ ModuleSheaf.supportedOn_homology_skyscraper e hx i
    have h3 : ObjectProperty.homMk (P := p.t.heart) (X := Q) (Y := P) g = 0 :=
      hP.eq_zero_of_supp_source hQ hab _
    exact congrArg (fun g => p.t.heart.ι.map g) h3

omit [R.Full] in
/-- There are no morphisms from the skyscraper sheaf at `x` to `P⟦m⟧` for `m ≤ 0`, if the strict
support of `P` is not the point `x`; that is `H^m_x(P) = 0`. -/
theorem shiftedHom_eq_zero_of_hasStrictSupport {P : p.Perv} {a : 𝒞.sets}
    (hP : p.supports.HasStrictSupport P a) (ha : a ≠ b) {m : ℤ} (hm : m ≤ 0)
    (g : ShiftedHom δ P.obj m) : g = 0 := by
  obtain rfl | hm := hm.eq_or_lt
  · have h1 := hom_eq_zero_of_hasStrictSupport hb hdim e hP ha
      (g ≫ (shiftFunctorZero C ℤ).hom.app P.obj)
    rwa [← cancel_mono ((shiftFunctorZero C ℤ).hom.app P.obj), zero_comp]
  · have h1 := ((p.t.mem_heart_iff δ).1 (p.mem_heart_of_iso_skyscraperSheaf hb hdim e)).1
    have h2 := ((p.t.mem_heart_iff P.obj).1 P.property).2
    have h3 := p.t.isGE_shift P.obj 0 m (-m)
    exact p.t.zero g 0 (-m)

variable (R x) in
/-- The stalk at `x` of the homology sheaf in degree `0`. -/
private noncomputable abbrev stalkH : C ⥤ ModuleCat.{u} k :=
  R ⋙ homologyFunctor (ModuleSheaf k X) 0 ⋙ ModuleSheaf.stalk k x

/-- **The summand with the support `x`.** If `P` has a decomposition by strict support, then the map
`H^0_x(P) ⟶ H^0(P)_x` is bijective: both sides are given by the summand with the support `x`. -/
theorem bijective_stalk_map {P : p.Perv} (D : p.supports.Decomposition P) :
    Function.Bijective fun g : δ ⟶ P.obj =>
      (ModuleSheaf.stalk k x).map ((homologyFunctor _ 0).map (R.map g)) := by
  have hx : IsClosed ({x} : Set X) := hb ▸ (b : Closeds X).isClosed
  let Ψ := stalkH R x
  -- the statement for the summands
  have key (a : 𝒞.sets) : Function.Bijective (Ψ.map : (δ ⟶ (D.obj a).obj) → _) := by
    obtain rfl | ha := eq_or_ne a b
    · have h1 := ModuleSheaf.bijective_stalk_homologyFunctor_map (K := R.obj δ)
        (L := R.obj (D.obj a).obj) hx (fun n hn => ModuleSheaf.isZero_homology_skyscraper e hn)
        fun n => hb ▸ (D.hasStrictSupport a).supp n
      exact h1.comp ((Functor.FullyFaithful.ofFullyFaithful R).map_bijective _ _)
    · have h1 : IsZero (Ψ.obj (D.obj a).obj) :=
        isZero_stalk_of_hasStrictSupport hb hdim e (D.hasStrictSupport a) ha le_rfl
      exact ⟨fun g g' _ => (hom_eq_zero_of_hasStrictSupport hb hdim e (D.hasStrictSupport a) ha
        g).trans (hom_eq_zero_of_hasStrictSupport hb hdim e (D.hasStrictSupport a) ha g').symm,
        fun u => ⟨0, h1.eq_of_tgt _ _⟩⟩
  have h1 := sum_hom_comp_hom D
  constructor
  · refine (injective_iff_map_eq_zero (Ψ.mapAddHom (X := δ) (Y := P.obj))).2 fun g hg => ?_
    replace hg : Ψ.map g = 0 := hg
    rw [← Category.comp_id g, ← h1, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h2 : g ≫ (D.π a).hom = 0 := (key a).injective <| by
      rw [Ψ.map_comp, hg, zero_comp, Ψ.map_zero]
    rw [← Category.assoc, h2, zero_comp]
  · intro u
    choose g hg using fun a => (key a).surjective (u ≫ Ψ.map (D.π a).hom)
    refine ⟨∑ a ∈ D.support, g a ≫ (D.ι a).hom, ?_⟩
    change Ψ.map _ = u
    rw [Functor.map_sum]
    simp only [Ψ.map_comp, hg, Category.assoc]
    simp only [← Ψ.map_comp]
    rw [← Preadditive.comp_sum, ← Functor.map_sum, h1, Ψ.map_id]
    exact Category.comp_id _

/-- **The map from the cohomology with support in `x` to the cohomology of the stalk**
`H^m_x(F) ⟶ H^m(F)_x` is zero for all `m` if the point `x` is not a support of `F`. -/
theorem stalk_map_eq_zero_of_hasSupportsIn {F : C} (hF : p.t.bounded F) (s : p.t.Splitting F)
    {S : Set 𝒞.sets} (hS : p.HasSupportsIn F S) (h : b ∉ S) {m : ℤ} (g : ShiftedHom δ F m) :
    (ModuleSheaf.stalk k x).map ((homologyFunctor _ 0).map (R.map g)) = 0 := by
  let Ψ := stalkH R x
  -- the statement for the summands `H^n(F)`
  have key (n j : ℤ) (g : δ ⟶ (p.coh F n).obj⟦j⟧) : Ψ.map g = 0 := by
    obtain ⟨E, hE⟩ := hS n
    have h1 := sum_hom_comp_hom E
    have h2 (a : 𝒞.sets) (ha : ¬ IsZero (E.obj a)) : a ≠ b := fun h' => ha (hE a (h' ▸ h))
    have h3 (a : 𝒞.sets) (g : δ ⟶ (E.obj a).obj⟦j⟧) : Ψ.map g = 0 := by
      by_cases ha : IsZero (E.obj a)
      · have h4 : IsZero ((E.obj a).obj⟦j⟧) := (p.t.heart.ι ⋙ shiftFunctor C j).map_isZero ha
        rw [h4.eq_of_tgt g 0, Ψ.map_zero]
      obtain hj | hj := le_or_gt j 0
      · rw [shiftedHom_eq_zero_of_hasStrictSupport hb hdim e (E.hasStrictSupport a) (h2 a ha) hj g,
          Ψ.map_zero]
      · have h4 := isZero_stalk_of_hasStrictSupport hb hdim e (E.hasStrictSupport a) (h2 a ha) hj.le
        have h5 : IsZero (Ψ.obj ((E.obj a).obj⟦j⟧)) :=
          h4.of_iso ((ModuleSheaf.stalk k x).mapIso ((homologyFunctor _ 0).mapIso
            ((R.commShiftIso j).app _) ≪≫ ((homologyFunctor (ModuleSheaf k X) 0).shiftIso j 0 j
              (add_zero j)).app _))
        exact h5.eq_of_tgt _ _
    have h4 : g = ∑ a ∈ E.support, (g ≫ (E.π a).hom⟦j⟧') ≫ (E.ι a).hom⟦j⟧' := by
      simp only [Category.assoc, ← Functor.map_comp]
      rw [← Preadditive.comp_sum, ← Functor.map_sum, h1, (shiftFunctor C j).map_id,
        Category.comp_id]
    rw [h4, Functor.map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Ψ.map_comp, h3, zero_comp]
  let D := s.decomposition hF
  have h1 : g = ∑ n ∈ D.support, (g ≫ (D.π n)⟦m⟧') ≫ (D.ι n)⟦m⟧' := by
    simp only [Category.assoc, ← Functor.map_comp]
    rw [← Preadditive.comp_sum, ← Functor.map_sum, D.sum_π_ι, (shiftFunctor C m).map_id,
      Category.comp_id]
  change Ψ.map g = 0
  rw [h1, Functor.map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [Ψ.map_comp]
  let := p.t.hasHeartFullSubcategory
  let κ : (D.obj n)⟦m⟧ ≅ (p.coh F n).obj⟦m - n⟧ :=
    (shiftFunctorAdd' C n (m - n) m (by ring)).app (D.obj n) ≪≫
      (shiftFunctor C (m - n)).mapIso ((p.t.shiftHeartCohCompιHeart p.Perv n).app F).symm
  have h2 := key n _ ((g ≫ (D.π n)⟦m⟧') ≫ κ.hom)
  rw [Ψ.map_comp] at h2
  have h3 : Ψ.map (g ≫ (D.π n)⟦m⟧') = 0 := by
    rw [← cancel_mono (Ψ.map κ.hom), h2, zero_comp]
  rw [h3, zero_comp]

end PerverseTStructure
