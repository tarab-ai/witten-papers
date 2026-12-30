/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.BoundedDevissage
import Geomlib.Sheaves.ClosedFamily
import Geomlib.Sheaves.Deligne
import Geomlib.Sheaves.ExactFunctorDerived
import Geomlib.Sheaves.Heart
import Geomlib.Sheaves.HeartCohomology
import Geomlib.Sheaves.LocalSystem

/-!
# Perverse t-structures and the decomposition theorem, as hypotheses

A perverse t-structure on a triangulated category `C` of complexes of sheaves on `X` is a
t-structure whose objects in degrees `≤ n` are given by the condition on the supports of the
homology sheaves (`ClosedFamily.supportLE`), and for which the restriction to the complement of a
set of the family is exact. This file has no construction of such a t-structure. It has the
structure, the statement of the decomposition theorem as a hypothesis on an object `F` of `C`, and
what follows from them.

## Main definitions

* `PerverseTStructure 𝒞 R`: a perverse t-structure, for a family `𝒞` of closed subsets with
  dimensions and a functor `R` from `C` to the derived category of sheaves.
* `PerverseTStructure.supports`: the supports of perverse sheaves, as a `SupportFamily`.
* `PerverseTStructure.HasExtensions`: morphisms between perverse sheaves with the strict support `a`
  extend from the complement of a smaller set.
* `PerverseTStructure.IsGenericLocalSystem`, `PerverseTStructure.IsStrictlyDecomposable`,
  `PerverseTStructure.DecompositionTheorem`, `PerverseTStructure.HasSupportsIn`: the parts of the
  decomposition theorem.

## Main results

* `PerverseTStructure.t_le_eq`: the t-structure is determined by the condition on the supports.
* `PerverseTStructure.HasExtensions.nonempty_iso`: a perverse sheaf with strict support `a` is
  determined by its restriction to the complement of a smaller set.
* `PerverseTStructure.IsGenericLocalSystem.exists_eq_zero`: an endomorphism of a perverse sheaf with
  strict support that is zero on the stalks at one general point is zero.
* `PerverseTStructure.isZero_obj_of_retract`,
  `PerverseTStructure.isZero_obj_of_retract_of_splitting`: the supports of a direct summand.
-/

open CategoryTheory Limits Pretriangulated Triangulated TopologicalSpace Opposite DerivedCategory
open scoped ZeroObject

universe w v v' u u'

/-! ### Morphisms that a functor maps to the identity -/

namespace CategoryTheory

/-- If `α : F ⟶ G` is an isomorphism at `X`, then `F` maps an endomorphism of `X` to the identity
if and only if `G` does. -/
theorem NatTrans.map_eq_id_iff_of_isIso_app {A B : Type*} [Category* A] [Category* B] {F G : A ⥤ B}
    (α : F ⟶ G) {X : A} [IsIso (α.app X)] (f : X ⟶ X) : F.map f = 𝟙 _ ↔ G.map f = 𝟙 _ := by
  rw [← cancel_mono (α.app X), α.naturality, ← cancel_epi (α.app X) (g := G.map f),
    Category.id_comp, Category.comp_id]

namespace Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] {t : TStructure C}

/-- Let `F` have a decomposition into objects in one degree, and let `e` be an endomorphism of `F`.
If an additive functor maps `e` to the identity, then it maps `H^n(e)` to the identity. The
components of the identity on the diagonal are identities. -/
theorem DegreeDecomposition.map_coh_map_eq_id {A : Type*} [Category* A] {F : C}
    (D : t.DegreeDecomposition F) (Φ : C ⥤ A) {e : F ⟶ F} (he : Φ.map e = 𝟙 _) (n : ℤ) :
    Φ.map ((t.coh n).map e) = 𝟙 _ := by
  -- the component of `e` on the summand of degree `n`
  let u : D.obj n ⟶ D.obj n := D.ι n ≫ e ≫ D.π n
  have h1 : Φ.map u = 𝟙 _ := by
    simp only [u, Φ.map_comp, he, Category.id_comp]
    rw [← Φ.map_comp, D.ι_π, Φ.map_id]
  -- on this summand, `H^n` is the identity
  have h2 : IsIso ((Functor.whiskerRight (t.truncLEι n) Φ).app (D.obj n)) :=
    inferInstanceAs (IsIso (Φ.map ((t.truncLEι n).app (D.obj n))))
  have h3 : IsIso ((Functor.whiskerRight (t.cohπ n) Φ).app (D.obj n)) :=
    inferInstanceAs (IsIso (Φ.map ((t.cohπ n).app (D.obj n))))
  have h4 : Φ.map ((t.coh n).map u) = 𝟙 _ :=
    (NatTrans.map_eq_id_iff_of_isIso_app (Functor.whiskerRight (t.cohπ n) Φ) u).1
      ((NatTrans.map_eq_id_iff_of_isIso_app (Functor.whiskerRight (t.truncLEι n) Φ) u).2 h1)
  have h5 : (t.coh n).map e = (t.coh n).map (D.π n) ≫ (t.coh n).map u ≫ (t.coh n).map (D.ι n) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    have h6 : D.π n ≫ u ≫ D.ι n = (D.π n ≫ D.ι n) ≫ e ≫ (D.π n ≫ D.ι n) := by
      simp only [u, Category.assoc]
    rw [h6, Functor.map_comp, D.coh_map_π_comp_ι, Functor.map_comp, D.coh_map_π_comp_ι]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [h5, Φ.map_comp, Φ.map_comp, h4, Category.id_comp, ← Φ.map_comp, ← Functor.map_comp,
    D.coh_map_π_comp_ι, Φ.map_id]

end Triangulated.TStructure

end CategoryTheory

/-! ### Zero objects and zero morphisms of the derived category -/

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- An object of the derived category is zero if and only if all its homology objects are zero. -/
theorem isZero_iff_homology (K : DerivedCategory A) :
    IsZero K ↔ ∀ n, IsZero ((homologyFunctor A n).obj K) := by
  refine ⟨fun h n => (homologyFunctor A n).map_isZero h, fun h => ?_⟩
  have h1 : IsIso (0 : K ⟶ 0) := (isIso_iff _ _).2 fun n =>
    (h n).isIso ((homologyFunctor A n).map_isZero (isZero_zero _)) _
  exact (isZero_zero _).of_iso (asIso (0 : K ⟶ 0))

/-- If the homology objects of `K` are zero in the degrees different from `d`, then `K` is an object
of the abelian category, placed in degree `d`. -/
theorem exists_iso_singleFunctor_obj {K : DerivedCategory A} (d : ℤ)
    (hK : ∀ n ≠ d, IsZero ((homologyFunctor A n).obj K)) :
    ∃ Y : A, Nonempty (K ≅ (singleFunctor A d).obj Y) := by
  have h1 : K.IsLE d := (isLE_iff K d).2 fun n hn => hK n hn.ne'
  have h2 : K.IsGE d := (isGE_iff K d).2 fun n hn => hK n hn.ne
  exact exists_iso_singleFunctor_obj_of_isGE_of_isLE K d

/-- **Complexes with homology in one degree**: if the homology objects of `K` and `L` are zero in
the degrees different from `d`, then the morphisms from `K` to `L` are the morphisms between the
homology objects in degree `d`. -/
theorem bijective_homologyFunctor_map {K L : DerivedCategory A} (d : ℤ)
    (hK : ∀ n ≠ d, IsZero ((homologyFunctor A n).obj K))
    (hL : ∀ n ≠ d, IsZero ((homologyFunctor A n).obj L)) :
    Function.Bijective ((homologyFunctor A d).map : (K ⟶ L) → _) := by
  obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj d hK
  obtain ⟨Z, ⟨e'⟩⟩ := exists_iso_singleFunctor_obj d hL
  let α := singleFunctorCompHomologyFunctorIso A d
  have h1 : (singleFunctor A d ⋙ homologyFunctor A d).FullyFaithful :=
    (Functor.FullyFaithful.id A).ofIso α.symm
  have h2 : Function.Bijective fun f : K ⟶ L =>
      (homologyFunctor A d).map (e.inv ≫ f ≫ e'.hom) := by
    have h3 : Function.Bijective fun f : K ⟶ L => e.inv ≫ f ≫ e'.hom :=
      (Iso.homCongr e e').bijective
    obtain ⟨u, hu, hu'⟩ := Function.bijective_iff_has_inverse.1
      ((Functor.FullyFaithful.ofFullyFaithful (singleFunctor A d)).map_bijective Y Z)
    have h4 : ((homologyFunctor A d).map :
        ((singleFunctor A d).obj Y ⟶ (singleFunctor A d).obj Z) → _) =
        (singleFunctor A d ⋙ homologyFunctor A d).map ∘ u :=
      funext fun f => congrArg _ (hu' f).symm
    refine Function.Bijective.comp (g := (homologyFunctor A d).map) ?_ h3
    rw [h4]
    exact (h1.map_bijective Y Z).comp (Function.bijective_iff_has_inverse.2 ⟨_, hu', hu⟩)
  refine (Function.Bijective.of_comp_iff' (Iso.homCongr ((homologyFunctor A d).mapIso e)
    ((homologyFunctor A d).mapIso e')).bijective _).1 ?_
  convert h2 using 2 with f
  simp [Iso.homCongr]

end DerivedCategory

/-! ### The restriction to the complement of a closed set -/

namespace ModuleSheaf

variable {X : TopCat.{u}} {k : Type u} [Ring k]

theorem supportedOn_iff_isZero_pullback (Z : Closeds X) (F : ModuleSheaf k X) :
    supportedOn k (Z : Set X) F ↔ IsZero ((pullback k (openIncl Z.compl)).obj F) := by
  rw [isZero_iff_stalk]
  exact ⟨fun h x => (h x x.2).of_iso ((pullbackStalkIso k (openIncl Z.compl) x).app F),
    fun h x hx => (h ⟨x, hx⟩).of_iso ((pullbackStalkIso k (openIncl Z.compl) ⟨x, hx⟩).app F).symm⟩

variable [∀ Y : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Y)]

variable (k) in
/-- The restriction of complexes of sheaves to the complement of the closed set `Z`. -/
noncomputable abbrev restrictCompl (Z : Closeds X) :
    DerivedCategory (ModuleSheaf k X) ⥤ DerivedCategory (ModuleSheaf k (TopCat.of Z.compl)) :=
  (pullback k (openIncl Z.compl)).mapDerivedCategory

/-- A complex is zero on the complement of `Z` if and only if its homology sheaves are supported in
`Z`. -/
theorem isZero_restrictCompl_iff (Z : Closeds X) (K : DerivedCategory (ModuleSheaf k X)) :
    IsZero ((restrictCompl k Z).obj K) ↔
      ∀ n, supportedOn k (Z : Set X) ((homologyFunctor _ n).obj K) := by
  rw [isZero_iff_homology]
  refine forall_congr' fun n => ?_
  rw [supportedOn_iff_isZero_pullback]
  exact (((pullback k (openIncl Z.compl)).mapDerivedCategoryHomologyIso n).app K).isZero_iff

/-- Let the homology sheaves of `K` and `L` be supported in `Z` in the degrees different from `d`.
Then a morphism from `K` to `L` is zero on the complement of `Z` if it is zero there on the stalks
of the homology sheaves in degree `d`. -/
theorem restrictCompl_map_eq_zero (Z : Closeds X) {K L : DerivedCategory (ModuleSheaf k X)} (d : ℤ)
    (hK : ∀ n ≠ d, supportedOn k (Z : Set X) ((homologyFunctor _ n).obj K))
    (hL : ∀ n ≠ d, supportedOn k (Z : Set X) ((homologyFunctor _ n).obj L)) {φ : K ⟶ L}
    (hφ : ∀ x ∉ Z, (stalk k x).map ((homologyFunctor _ d).map φ) = 0) :
    (restrictCompl k Z).map φ = 0 := by
  let P := pullback k (openIncl Z.compl)
  have h1 (M : DerivedCategory (ModuleSheaf k X))
      (hM : ∀ n ≠ d, supportedOn k (Z : Set X) ((homologyFunctor _ n).obj M)) (n : ℤ)
      (hn : n ≠ d) : IsZero ((homologyFunctor _ n).obj (P.mapDerivedCategory.obj M)) :=
    ((supportedOn_iff_isZero_pullback _ _).1 (hM n hn)).of_iso
      ((P.mapDerivedCategoryHomologyIso n).app M)
  refine (bijective_homologyFunctor_map d (h1 K hK) (h1 L hL)).injective ?_
  rw [Functor.map_zero]
  have h2 := (P.mapDerivedCategoryHomologyIso d).hom.naturality φ
  have h3 : P.map ((homologyFunctor _ d).map φ) = 0 := hom_ext_stalk fun x => by
    rw [Functor.map_zero, stalk_map_pullback_map_eq_zero_iff]
    exact hφ x x.2
  rw [← cancel_mono ((P.mapDerivedCategoryHomologyIso d).hom.app L), zero_comp]
  refine h2.trans ?_
  rw [Functor.comp_map, h3, comp_zero]

end ModuleSheaf

/-! ### Perverse t-structures -/

section Perverse

variable {X : TopCat.{u}} {k : Type u} [Field k]
  [∀ Y : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Y)]
  {C : Type u'} [Category.{v'} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- **The perverse t-structure** on a triangulated category `C` of complexes of sheaves on `X`,
which is given by a functor `R` to the derived category. Usually `C` consists of the constructible
complexes and `R` is the inclusion.

* `isLE_iff`: the objects in degrees `≤ n` are those that satisfy the condition on the supports.
  This determines the t-structure.
* `supp_image`: restriction to the open complement of `b` is exact: if a morphism `f` of perverse
  sheaves is zero outside `b`, then its image is supported in `b`. -/
structure PerverseTStructure (𝒞 : ClosedFamily X) (R : C ⥤ DerivedCategory (ModuleSheaf k X)) where
  /-- The t-structure. -/
  t : TStructure C
  isLE_iff (K : C) (n : ℤ) : t.IsLE K n ↔ 𝒞.supportLE n (R.obj K)
  supp_image (b : 𝒞.sets) {P Q : t.heart.FullSubcategory} (f : P ⟶ Q)
    (hf : (ModuleSheaf.restrictCompl k (b : Closeds X)).map (R.map (t.heart.ι.map f)) = 0)
    (i : ℤ) : ModuleSheaf.supportedOn k ((b : Closeds X) : Set X)
      ((homologyFunctor _ i).obj (R.obj (Abelian.image f).obj))

namespace PerverseTStructure

variable {𝒞 : ClosedFamily X} {R : C ⥤ DerivedCategory (ModuleSheaf k X)}

/-- The perverse t-structure is unique. -/
theorem t_le_eq (p p' : PerverseTStructure 𝒞 R) (n : ℤ) : p.t.le n = p'.t.le n := by
  ext K
  exact ⟨fun h => ((p'.isLE_iff K n).2 ((p.isLE_iff K n).1 ⟨h⟩)).le,
    fun h => ((p.isLE_iff K n).2 ((p'.isLE_iff K n).1 ⟨h⟩)).le⟩

variable (p : PerverseTStructure 𝒞 R)

/-- The perverse sheaves. -/
abbrev Perv : Type _ := p.t.heart.FullSubcategory

/-- The homology sheaf `H^i(P)` of a perverse sheaf. -/
noncomputable abbrev sheaf (P : p.Perv) (i : ℤ) : ModuleSheaf k X :=
  (homologyFunctor _ i).obj (R.obj P.obj)

/-- The homology sheaves of a perverse sheaf are zero in positive degrees. -/
theorem isZero_sheaf (P : p.Perv) {i : ℤ} (hi : 0 < i) : IsZero (p.sheaf P i) :=
  ((p.isLE_iff P.obj 0).1 ((p.t.mem_heart_iff _).1 P.property).1).isZero hi

/-- The perverse sheaf `P` is supported in `a` if all its homology sheaves are zero outside `a`. -/
def IsSupportedIn (a : 𝒞.sets) : ObjectProperty p.Perv :=
  fun P => ∀ i, ModuleSheaf.supportedOn k ((a : Closeds X) : Set X) (p.sheaf P i)

variable {p}

theorem isSupportedIn_iff {a : 𝒞.sets} {P : p.Perv} : p.IsSupportedIn a P ↔
    IsZero ((ModuleSheaf.restrictCompl k (a : Closeds X)).obj (R.obj P.obj)) :=
  (ModuleSheaf.isZero_restrictCompl_iff _ _).symm

instance (a : 𝒞.sets) : (p.IsSupportedIn a).IsClosedUnderIsomorphisms where
  of_iso e h := isSupportedIn_iff.2 ((isSupportedIn_iff.1 h).of_iso
    ((p.t.heart.ι ⋙ R ⋙ ModuleSheaf.restrictCompl k (a : Closeds X)).mapIso e).symm)

/-- A subobject of a perverse sheaf that is supported in `a` is supported in `a`. -/
theorem IsSupportedIn.of_mono {a : 𝒞.sets} {P Q : p.Perv} (f : P ⟶ Q) [Mono f]
    (h : p.IsSupportedIn a Q) : p.IsSupportedIn a P := by
  have h1 : p.IsSupportedIn a (Abelian.image f) :=
    p.supp_image a f ((isSupportedIn_iff.1 h).eq_of_tgt _ _)
  have : IsIso (Abelian.factorThruImage f) := isIso_of_mono_of_epi _
  exact (p.IsSupportedIn a).prop_of_iso (asIso (Abelian.factorThruImage f)).symm h1

/-- A quotient of a perverse sheaf that is supported in `a` is supported in `a`. -/
theorem IsSupportedIn.of_epi {a : 𝒞.sets} {P Q : p.Perv} (f : P ⟶ Q) [Epi f]
    (h : p.IsSupportedIn a P) : p.IsSupportedIn a Q := by
  have h1 : p.IsSupportedIn a (Abelian.image f) :=
    p.supp_image a f ((isSupportedIn_iff.1 h).eq_of_src _ _)
  have : IsIso (Abelian.image.ι f) := isIso_of_mono_of_epi _
  exact (p.IsSupportedIn a).prop_of_iso (asIso (Abelian.image.ι f)) h1

variable [R.CommShift ℤ] [R.IsTriangulated]

/-- An extension of perverse sheaves that are supported in `a` is supported in `a`. -/
theorem IsSupportedIn.of_shortExact {a : 𝒞.sets} {S : ShortComplex p.Perv} (hS : S.ShortExact)
    (h₁ : p.IsSupportedIn a S.X₁) (h₃ : p.IsSupportedIn a S.X₃) : p.IsSupportedIn a S.X₂ := by
  let := p.t.hasHeartFullSubcategory
  obtain ⟨δ, hδ⟩ := (p.t.shortExact_iff_exists_distTriang S.f S.g).1 ⟨S.zero, hS⟩
  intro i
  exact (ModuleSheaf.supportedOn k (X := X) _).prop_X₂_of_exact
    ((homologyFunctor (ModuleSheaf k X) i).map_distinguished_exact _
      (R.map_distinguished _ hδ)) (h₁ i) (h₃ i)

variable (p) in
/-- **The supports of perverse sheaves**: `P` is supported in `a` if all its homology sheaves are
zero outside `a`. -/
def supports : SupportFamily p.Perv 𝒞.sets where
  supp a := p.IsSupportedIn a
  isSerreClass a :=
    { exists_zero := ⟨0, isZero_zero _, isSupportedIn_iff.2 ((p.t.heart.ι ⋙ R ⋙
        ModuleSheaf.restrictCompl k (a : Closeds X)).map_isZero (isZero_zero _))⟩
      prop_of_mono f _ h := h.of_mono f
      prop_of_epi f _ h := h.of_epi f
      prop_X₂_of_shortExact hS h₁ h₃ := .of_shortExact hS h₁ h₃ }
  supp_inf a b := by
    ext P
    exact ⟨fun h => ⟨fun i => ((ModuleSheaf.sheafSupport k X).supp_inf_iff.1 (h i)).1,
      fun i => ((ModuleSheaf.sheafSupport k X).supp_inf_iff.1 (h i)).2⟩,
      fun h i => (ModuleSheaf.sheafSupport k X).supp_inf_iff.2 ⟨h.1 i, h.2 i⟩⟩

@[simp]
theorem supports_supp {a : 𝒞.sets} {P : p.Perv} : p.supports.supp a P ↔
    ∀ i, ModuleSheaf.supportedOn k ((a : Closeds X) : Set X) (p.sheaf P i) :=
  Iff.rfl

variable (p) in
/-- **Morphisms extend from the general part of a support**: let `P` and `Q` have the strict support
`a`, and let `b < a`. Then every morphism between the restrictions of `P` and `Q` to the complement
of `b` is the restriction of a morphism from `P` to `Q`. -/
def HasExtensions : Prop :=
  ∀ ⦃a b : 𝒞.sets⦄, b < a → ∀ ⦃P Q : p.Perv⦄, p.supports.HasStrictSupport P a →
    p.supports.HasStrictSupport Q a →
    ∀ g : (ModuleSheaf.restrictCompl k (b : Closeds X)).obj (R.obj P.obj) ⟶
        (ModuleSheaf.restrictCompl k (b : Closeds X)).obj (R.obj Q.obj),
      ∃ f : P ⟶ Q,
        (ModuleSheaf.restrictCompl k (b : Closeds X)).map (R.map (p.t.heart.ι.map f)) = g

/-- A morphism to a perverse sheaf with the strict support `a` is zero if it is zero on the
complement of a smaller set `b`. -/
theorem eq_zero_of_restrictCompl_map_eq_zero {a b : 𝒞.sets} (hb : b < a) {P Q : p.Perv}
    (hQ : p.supports.HasStrictSupport Q a) {f : P ⟶ Q}
    (hf : (ModuleSheaf.restrictCompl k (b : Closeds X)).map (R.map (p.t.heart.ι.map f)) = 0) :
    f = 0 :=
  hQ.eq_zero_of_supp_image hb f (p.supp_image b f hf)

/-- **A perverse sheaf with strict support `a` is determined by its restriction to the complement of
a smaller set `b`.** -/
theorem HasExtensions.nonempty_iso (hp : p.HasExtensions) {a b : 𝒞.sets} (hb : b < a)
    {P Q : p.Perv} (hP : p.supports.HasStrictSupport P a) (hQ : p.supports.HasStrictSupport Q a)
    (g : (ModuleSheaf.restrictCompl k (b : Closeds X)).obj (R.obj P.obj) ≅
      (ModuleSheaf.restrictCompl k (b : Closeds X)).obj (R.obj Q.obj)) : Nonempty (P ≅ Q) := by
  let F : p.Perv ⥤ _ := p.t.heart.ι ⋙ R ⋙ ModuleSheaf.restrictCompl k (b : Closeds X)
  obtain ⟨f, hf⟩ := hp hb hP hQ g.hom
  obtain ⟨f', hf'⟩ := hp hb hQ hP g.inv
  have key {P : p.Perv} (hP : p.supports.HasStrictSupport P a) (u : P ⟶ P)
      (hu : F.map u = 𝟙 _) : u = 𝟙 P :=
    sub_eq_zero.1 (eq_zero_of_restrictCompl_map_eq_zero hb hP (Eq.trans (F.map_sub) (by
      rw [hu, F.map_id, sub_self])))
  exact ⟨⟨f, f', key hP _ ((F.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hf hf').trans g.hom_inv_id)),
    key hQ _ ((F.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hf' hf).trans g.inv_hom_id))⟩⟩

/-! ### The perverse cohomology, and the decomposition theorem -/

variable (p) in
/-- The perverse cohomology `H^n(F)`, as a functor. -/
noncomputable abbrev cohFunctor (n : ℤ) : C ⥤ p.Perv :=
  letI := p.t.hasHeartFullSubcategory
  (p.t.heartCoh p.Perv).shift n

variable (p) in
/-- The perverse cohomology `H^n(F)`. -/
noncomputable abbrev coh (F : C) (n : ℤ) : p.Perv := (p.cohFunctor n).obj F

variable (p) in
/-- The perverse sheaf `P` is **generically a local system on `a`**: there is a smaller set `b` of
the family such that `a \ b` is connected and `P` is, outside `b`, a local system on `a \ b` in the
degree `- dim a`. -/
def IsGenericLocalSystem (P : p.Perv) (a : 𝒞.sets) : Prop :=
  ∃ b < a, IsPreconnected (((a : Closeds X) : Set X) \ (b : Closeds X)) ∧
    (∀ i ≠ -(𝒞.dim a : ℤ), ModuleSheaf.supportedOn k ((b : Closeds X) : Set X) (p.sheaf P i)) ∧
    ModuleSheaf.IsLocalSystemOn (((a : Closeds X) : Set X) \ (b : Closeds X))
      (p.sheaf P (-(𝒞.dim a : ℤ)))

variable (p) in
/-- **Decomposition by strict support**: every perverse cohomology `H^n(F)` is a finite direct sum
of objects with different strict supports, each of which is generically a local system. -/
def IsStrictlyDecomposable (F : C) : Prop :=
  ∀ n, ∃ D : p.supports.Decomposition (p.coh F n),
    ∀ a ∈ D.support, p.IsGenericLocalSystem (D.obj a) a

variable (p) in
/-- **The decomposition theorem for `F`**: `F` is bounded for the perverse t-structure, the powers
of `η` induce isomorphisms `H^{c - k}(F) ⟶ H^{c + k}(F)`, and every `H^n(F)` has a decomposition by
strict support.

The case for which this is written: the field `k` has characteristic `0`, `F` is the derived direct
image of the constant sheaf under a projective map from a complex manifold of dimension `c`, the
family consists of the closed analytic subsets of `X`, only finitely many supports occur, and `η` is
the cup product with the first Chern class of a relatively ample line bundle. Nothing is said on the
semisimplicity of the local systems. -/
structure DecompositionTheorem {F : C} (η : ShiftedHom F F (2 : ℤ)) (c : ℤ) : Prop where
  bounded : p.t.bounded F
  isLefschetz : p.t.IsLefschetz η c
  isStrictlyDecomposable : p.IsStrictlyDecomposable F

variable (p) in
/-- Every perverse cohomology `H^n(F)` has a decomposition by strict support, and all supports that
occur belong to the set `S`. -/
def HasSupportsIn (F : C) (S : Set 𝒞.sets) : Prop :=
  ∀ n, ∃ D : p.supports.Decomposition (p.coh F n), ∀ a ∉ S, IsZero (D.obj a)

/-- **The splitting**: `F` is the direct sum of its perverse cohomology objects. -/
theorem DecompositionTheorem.nonempty_splitting {F : C} {η : ShiftedHom F F (2 : ℤ)} {c : ℤ}
    (h : p.DecompositionTheorem η c) : Nonempty (p.t.Splitting F) :=
  h.isLefschetz.nonempty_splitting h.bounded

theorem HasSupportsIn.isZero {F : C} {S : Set 𝒞.sets} (h : p.HasSupportsIn F S) {n : ℤ}
    (D : p.supports.Decomposition (p.coh F n)) {a : 𝒞.sets} (ha : a ∉ S) : IsZero (D.obj a) := by
  obtain ⟨E, hE⟩ := h n
  exact (hE a ha).of_iso (D.objIso E a)

/-- **An endomorphism that is zero on the stalk at a general point of the support is zero.** -/
theorem IsGenericLocalSystem.exists_eq_zero {P : p.Perv} {a : 𝒞.sets}
    (h : p.IsGenericLocalSystem P a) (hP : p.supports.HasStrictSupport P a) :
    ∃ b < a, ∀ x ∈ (a : Closeds X), x ∉ (b : Closeds X) → ∀ f : P ⟶ P,
      (∀ i, (ModuleSheaf.stalk k x).map
        ((homologyFunctor _ i).map (R.map (p.t.heart.ι.map f))) = 0) → f = 0 := by
  obtain ⟨b, hb, hc, hd, hl⟩ := h
  refine ⟨b, hb, fun x hx hx' f hf => eq_zero_of_restrictCompl_map_eq_zero hb hP ?_⟩
  refine ModuleSheaf.restrictCompl_map_eq_zero _ (-(𝒞.dim a : ℤ)) hd hd fun y hy => ?_
  by_cases hy' : y ∈ (a : Closeds X)
  · exact hl.stalk_map_eq_zero hc hl ⟨hx, hx'⟩ (hf _) ⟨hy', hy⟩
  · exact (hP.supp _ y hy').eq_of_src _ _

/-! ### The supports of a direct summand -/

/-- Let `F'` be a direct summand of `F`, and suppose that `a` is not a support of `F'`. If the
projection `F ⟶ F' ⟶ F` is the identity on the stalks of the homology sheaves of `H^n(F)` at a
general point of `a`, then `a` is not a support of `H^n(F)`. -/
theorem isZero_obj_of_retract {F F' : C} (r : Retract F' F) {S : Set 𝒞.sets}
    (hS : p.HasSupportsIn F' S) {n : ℤ} (D : p.supports.Decomposition (p.coh F n)) {a : 𝒞.sets}
    (ha : a ∉ S) (h : p.IsGenericLocalSystem (D.obj a) a) :
    ∃ b < a, ∀ x ∈ (a : Closeds X), x ∉ (b : Closeds X) →
      (∀ i, (ModuleSheaf.stalk k x).map ((homologyFunctor _ i).map
        (R.map (p.t.heart.ι.map ((p.cohFunctor n).map (r.r ≫ r.i))))) = 𝟙 _) →
      IsZero (D.obj a) := by
  obtain ⟨b, hb, hb'⟩ := h.exists_eq_zero (D.hasStrictSupport a)
  refine ⟨b, hb, fun x hx hx' hxi => ?_⟩
  obtain ⟨E, hE⟩ := hS n
  let e := (p.cohFunctor n).map (r.r ≫ r.i)
  -- the component of the projection at `a` is zero, since it factors through `H^n(F')`
  have h1 : D.ι a ≫ e ≫ D.π a = 0 := by
    have h2 : D.ι a ≫ (p.cohFunctor n).map r.r = 0 := by
      rw [D.ι_comp E, (hE a ha).eq_of_tgt (D.ι a ≫ (p.cohFunctor n).map r.r ≫ E.π a) 0, zero_comp]
    simp only [e, Functor.map_comp, Category.assoc]
    rw [← Category.assoc, h2, zero_comp]
  -- on the stalks at `x` this component is the identity
  refine (IsZero.iff_id_eq_zero _).2 (hb' x hx hx' _ fun i => ?_)
  let Φ := p.t.heart.ι ⋙ R ⋙ homologyFunctor (ModuleSheaf k X) i ⋙ ModuleSheaf.stalk k x
  have h3 : Φ.map e = 𝟙 _ := hxi i
  have h4 : Φ.map (D.ι a ≫ e ≫ D.π a) = Φ.map (𝟙 _) := by
    rw [Φ.map_comp, Φ.map_comp, h3, Category.id_comp, ← Φ.map_comp, D.ι_π_self]
  refine h4.symm.trans ?_
  rw [h1]
  exact Φ.map_zero _ _

omit [R.IsTriangulated] in
/-- Let `F` have a splitting, and let `e` be an endomorphism of `F` that is the identity on the
stalks at `x` of all homology sheaves `H^m(F)`. Then `e` is the identity on the stalks at `x` of the
homology sheaves of every perverse cohomology `H^n(F)`. -/
theorem stalk_map_coh_map_eq_id {F : C} (s : p.t.Splitting F)
    (hF : p.t.bounded F) {e : F ⟶ F} {x : X}
    (he : ∀ m, (ModuleSheaf.stalk k x).map ((homologyFunctor _ m).map (R.map e)) = 𝟙 _) (n i : ℤ) :
    (ModuleSheaf.stalk k x).map ((homologyFunctor _ i).map
      (R.map (p.t.heart.ι.map ((p.cohFunctor n).map e)))) = 𝟙 _ := by
  let := p.t.hasHeartFullSubcategory
  let H (j : ℤ) := homologyFunctor (ModuleSheaf k X) j ⋙ ModuleSheaf.stalk k x
  have h1 := (s.decomposition hF).map_coh_map_eq_id (R ⋙ H (n + i)) (he (n + i)) n
  let α : p.cohFunctor n ⋙ p.t.heart.ι ⋙ R ⋙ H i ≅ p.t.coh n ⋙ R ⋙ H (n + i) :=
    Functor.isoWhiskerRight (p.t.shiftHeartCohCompιHeart p.Perv n) (R ⋙ H i) ≪≫
      Functor.isoWhiskerLeft (p.t.coh n) (Functor.isoWhiskerRight (R.commShiftIso n) (H i) ≪≫
        Functor.isoWhiskerLeft R (Functor.isoWhiskerRight
          ((homologyFunctor (ModuleSheaf k X) 0).shiftIso n i (n + i) rfl) (ModuleSheaf.stalk k x)))
  exact (NatTrans.map_eq_id_iff_of_isIso_app α.hom e).2 h1

/-- **The supports of a direct summand.** Let `F` have a splitting, let `F'` be a direct summand of
`F`, and suppose that `a` is not a support of `F'`. If the projection `F ⟶ F' ⟶ F` is the identity
on the stalks of all homology sheaves `H^m(F)` at a general point of `a`, then `a` is not a support
of `H^n(F)`. -/
theorem isZero_obj_of_retract_of_splitting {F F' : C} (s : p.t.Splitting F)
    (hF : p.t.bounded F) (r : Retract F' F) {S : Set 𝒞.sets} (hS : p.HasSupportsIn F' S) {n : ℤ}
    (D : p.supports.Decomposition (p.coh F n)) {a : 𝒞.sets} (ha : a ∉ S)
    (h : p.IsGenericLocalSystem (D.obj a) a) :
    ∃ b < a, ∀ x ∈ (a : Closeds X), x ∉ (b : Closeds X) →
      (∀ m, (ModuleSheaf.stalk k x).map ((homologyFunctor _ m).map (R.map (r.r ≫ r.i))) = 𝟙 _) →
      IsZero (D.obj a) := by
  obtain ⟨b, hb, hb'⟩ := isZero_obj_of_retract r hS D ha h
  exact ⟨b, hb, fun x hx hx' hm => hb' x hx hx' (stalk_map_coh_map_eq_id s hF hm n)⟩

end PerverseTStructure

end Perverse
