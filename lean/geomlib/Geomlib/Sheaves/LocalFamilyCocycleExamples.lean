/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalFamilyCocycle

/-!
# The sign of the local map of a cocycle: an example in odd degree

Let `C q` be the constant diagram `ℚ` on the faces of an interval, as a complex in degree `q`. The
identity of `ℚ` is a cocycle of degree `1` from `C 0` to `C 1`. Its closed local map is the identity
on the vertices and minus the identity on the edge.

* `FaceDiagram.Interval.ofCocycle_shift_vertexElement`: the elements `1` at the vertices go to the
  elements `1`.
* `FaceDiagram.Interval.homClass_shift_ne_zero`: the class of this local map is not zero.
* `FaceDiagram.Interval.homClass_sectionHom_ne_zero`: the elements `1` of `C 1` are a closed and
  compatible family, and its class in degree `1` is not zero.
* `FaceDiagram.Interval.dimSign_comp_shift_not_mem`: without the sign the map is not closed.

At the end there are examples in degree `0`: the sections of flasque and of injective resolutions,
the identity of a complex, and the class of the function `1`.
-/

open CategoryTheory LinearMap Finset
open CochainComplex.HomComplex

universe v

namespace FaceDiagram.Interval

open LocalFamily

/-- The nonempty subsets of `{0, 1}`. -/
abbrev Faces : PreAbstractSimplicialComplex (Fin 2) := ⊤

/-- The vertex `i`. -/
def vertex (i : Fin 2) : Faces.faces := ⟨{i}, singleton_nonempty _⟩

/-- The edge. -/
def edge : Faces.faces := ⟨{0, 1}, insert_nonempty _ _⟩

/-- The constant diagram `ℚ` as a complex in degree `q`. -/
noncomputable abbrev C (q : ℤ) : CochainComplex (Faces.faces ⥤ ModuleCat.{0} ℚ) ℤ :=
  (HomologicalComplex.single _ (.up ℤ) q).obj (constDiagram ℚ Faces)

/-- The element `1` of the module `ℚ` of `C q` at the face `J`. -/
noncomputable def unitElement (q : ℤ) (J : Faces.faces) : ((C q).X q).obj J :=
  (HomologicalComplex.singleObjXSelf (.up ℤ) q (constDiagram ℚ Faces)).inv.app J (1 : ℚ)

theorem unitElement_ne_zero (q : ℤ) (J : Faces.faces) : unitElement q J ≠ 0 := fun h => by
  have h1 := congrArg (fun φ : constDiagram ℚ Faces ⟶ constDiagram ℚ Faces => φ.app J (1 : ℚ))
    (HomologicalComplex.singleObjXSelf (.up ℤ) q (constDiagram ℚ Faces)).inv_hom_id
  have h2 := (congrArg ((HomologicalComplex.singleObjXSelf (.up ℤ) q
    (constDiagram ℚ Faces)).hom.app J) h).symm.trans h1
  rw [map_zero] at h2
  exact zero_ne_one (α := ℚ) h2

theorem map_unitElement (q : ℤ) {I J : Faces.faces} (h : I ≤ J) :
    ((C q).X q).map (homOfLE h) (unitElement q I) = unitElement q J :=
  (congrArg (fun φ => φ.hom (1 : ℚ)) ((HomologicalComplex.singleObjXSelf (.up ℤ) q
    (constDiagram ℚ Faces)).inv.naturality (homOfLE h))).symm

/-- The elements `1` form a closed and compatible family. -/
theorem unitElement_mem (q : ℤ) : unitElement q ∈ closedSections (C q) q :=
  ⟨fun _ _ h => map_unitElement q h, fun J => by rw [HomologicalComplex.single_obj_d]; rfl⟩

/-- The identity of `ℚ`, as a cocycle of degree `1` from `C 0` to `C 1`. -/
noncomputable def shift : Cocycle (C 0) (C 1) 1 :=
  Cocycle.fromSingleMk (HomologicalComplex.singleObjXSelf (.up ℤ) 1 (constDiagram ℚ Faces)).inv
    (zero_add 1) 2 rfl (by simp)

theorem shift_unitElement (J : Faces.faces) :
    (shift.1.v 0 1 rfl).app J (unitElement 0 J) = unitElement 1 J := by
  have h1 : (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constDiagram ℚ Faces)).inv ≫
      shift.1.v 0 1 rfl =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 1 (constDiagram ℚ Faces)).inv :=
    (congrArg (_ ≫ ·) (Cochain.fromSingleMk_v _ _)).trans (Iso.inv_hom_id_assoc _ _)
  exact congrArg (fun φ => φ.app J (1 : ℚ)) h1

/-- The local map of `shift` at the element `1` over the face `J`: the sign is `(-1) ^ dim J`. -/
theorem ofCocycle_shift_apply {x : (ofComplex (C 0)).Total} {J : Faces.faces}
    (h : (x J : ∀ q, ((C 0).X q).obj J) 0 = unitElement 0 J) :
    ((ofCocycle shift).1 x J : ∀ q, ((C 1).X q).obj J) 1 =
      ((dim J.1).negOnePow : ℤ) • unitElement 1 J := by
  refine (cochainTotal_apply shift.1 (zero_add 1) x J).trans ?_
  rw [one_mul]
  exact congrArg _ ((congrArg _ h).trans (shift_unitElement J))

/-- **The elements** `vertexElement`: the local map of `shift` maps the elements `1` at the vertices
to the elements `1`, without a sign, by `ofCocycle_vertexElement`. -/
theorem ofCocycle_shift_vertexElement :
    (ofCocycle shift).1 (vertexElement (unitElement 0)) = vertexElement (unitElement 1) :=
  (ofCocycle_vertexElement shift (zero_add 1) _).trans
    (congrArg vertexElement (funext shift_unitElement))

/-- There are no elements of total degree `0` in `C 1`. -/
private theorem eq_zero_of_mem {y : (ofComplex (C 1)).Total}
    (hy : y ∈ (ofComplex (C 1)).totalGrading 0) : y = 0 := by
  refine funext fun J => funext fun q => ?_
  by_cases hq : q = 1
  · subst hq
    refine mem_prodGrading_iff.1 (LinearMap.mem_piGrading_iff.1 hy J) 1 ?_
    have h1 := J.2.card_pos
    unfold dim
    omega
  · have h2 : Limits.IsZero (((C 1).X q).obj J) :=
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 1 (constDiagram ℚ Faces) q hq).obj J
    exact (ModuleCat.subsingleton_of_isZero h2).elim _ _

/-- **The class of the local map** of the cocycle `shift` **is not zero.** -/
theorem homClass_shift_ne_zero [HasDerivedCategory.{v} (Faces.faces ⥤ ModuleCat.{0} ℚ)] :
    homClass _ _ 1 (ofCocycle shift) ≠ 0 := by
  intro h
  have (q : ℤ) (J : Faces.faces) : Injective (((C 1).X q).obj J) := injective_of_isSemisimpleRing _
  obtain ⟨g, hg, hgf⟩ := (mem_boundaryHom_iff (zero_add 1)).1
    ((homClass_eq_zero_iff 0 0 1 (.refl (ofComplex (C 0))) (.refl (ofComplex (C 1))) _).1 h)
  have hv := vertexElement_mem ⟨_, unitElement_mem 0⟩
  have h1 := hg.2 0 _ hv.1
  rw [add_zero] at h1
  have h2 := LinearMap.congr_fun hgf (vertexElement (unitElement 0))
  rw [bracket_apply, eq_zero_of_mem h1, LinearMap.mem_ker.1 hv.2, map_zero, map_zero, smul_zero,
    sub_zero] at h2
  have h3 := ofCocycle_shift_apply (vertexElement_apply_self (unitElement 0) (J := vertex 0) rfl)
  rw [← h2] at h3
  refine unitElement_ne_zero 1 (vertex 0) (h3.trans ?_).symm
  exact one_smul ℤ _

/-- The elements `1` of the modules of `C 1` give a class of degree `1` that is not zero. -/
theorem homClass_sectionHom_ne_zero [HasDerivedCategory.{v} (Faces.faces ⥤ ModuleCat.{0} ℚ)] :
    DerivedCategory.homClass (sectionHom ⟨_, unitElement_mem 1⟩)
      (sectionHom_comp_d ⟨_, unitElement_mem 1⟩) ≠ 0 := by
  have (q : ℤ) (J : Faces.faces) : Injective (((C 1).X q).obj J) := injective_of_isSemisimpleRing _
  rw [← totalHomologyEquiv_vertexElement 1, LinearEquiv.map_ne_zero_iff]
  intro h
  obtain ⟨y, hy, h1⟩ := totalClass_eq_zero_iff.1 h
  rw [eq_zero_of_mem hy, map_zero] at h1
  refine unitElement_ne_zero 1 (vertex 0) ((vertexElement_apply_self (unitElement 1) (J := vertex 0)
    rfl).symm.trans ?_)
  exact (congrFun (congrFun h1 (vertex 0)) 1).symm

/-- The differential of the family of `C q` is the coboundary. -/
private theorem D_eq_cobd (q : ℤ) (y : (ofComplex (C q)).Total) :
    (ofComplex (C q)).D y = cobd ((C q).asFunctor ⋙ prodFunctor) y := by
  have h1 : cochainMap (Functor.whiskerLeft (C q).asFunctor prodD) y = 0 :=
    funext fun J => funext fun p => by
      change ((C q).d (p - 1) p).app J ((y J : ∀ q', ((C q).X q').obj J) (p - 1)) = 0
      rw [HomologicalComplex.single_obj_d]
      rfl
  exact (congrArg (dimSign _ · + _) h1).trans ((congrArg (· + _) (map_zero _)).trans (zero_add _))

/-- **Without the sign** `(-1) ^ dim J` **the local map is not closed.** -/
theorem dimSign_comp_shift_not_mem :
    dimSign ((C 1).asFunctor ⋙ prodFunctor) ∘ₗ (ofCocycle shift).1 ∉
      closedHom (ofComplex (C 0)) (ofComplex (C 1)) 1 := by
  intro h
  let f := (ofCocycle shift).1
  let s := dimSign ((C 1).asFunctor ⋙ prodFunctor)
  -- the element `1` at the vertex `0`, and zero at the other faces
  let x : (ofComplex (C 0)).Total := fun J =>
    if J = vertex 0 then (Pi.single (M := fun q => ((C 0).X q).obj J) 0 (unitElement 0 J)) else 0
  have h1 : (ofComplex (C 1)).D (f x) = -f ((ofComplex (C 0)).D x) :=
    (LinearMap.congr_fun (mem_closedHom_iff.1 (ofCocycle shift).2).2 x).trans (neg_one_smul ℤ _)
  have h2 : (ofComplex (C 1)).D (s (f x)) = -s (f ((ofComplex (C 0)).D x)) :=
    (LinearMap.congr_fun (mem_closedHom_iff.1 h).2 x).trans (neg_one_smul ℤ _)
  have h3 : (ofComplex (C 1)).D (s (f x)) = -s ((ofComplex (C 1)).D (f x)) :=
    (D_eq_cobd 1 (s (f x))).trans ((neg_eq_iff_eq_neg.2
      (LinearMap.congr_fun dimSign_mul_cobd (f x))).symm.trans
        (congrArg (fun y => -s y) (D_eq_cobd 1 (f x)).symm))
  have h4 (y) : s (s y) = y := LinearMap.congr_fun dimSign_mul_self y
  have h5 : (ofComplex (C 1)).D (f x) = f ((ofComplex (C 0)).D x) :=
    (h4 _).symm.trans ((congrArg s (neg_injective (h3.symm.trans h2))).trans (h4 _))
  have h6 : (ofComplex (C 1)).D (f x) = 0 := by
    have h7 : (2 : ℚ) • (ofComplex (C 1)).D (f x) = 0 := by
      rw [two_smul]
      exact (congrArg (_ + ·) (h1.trans (congrArg _ h5.symm))).trans (add_neg_cancel _)
    exact (inv_smul_smul₀ two_ne_zero _).symm.trans ((congrArg _ h7).trans (smul_zero _))
  have h7 : f x (vertex 1) = 0 := by
    refine (ofCocycle shift).2.1.1 x (vertex 1) fun I hI => ite_eq_right fun h => ?_
    subst h
    exact absurd (hI (mem_singleton_self 0)) (by simp [vertex])
  have h8 : (f x (vertex 0) : ∀ q, ((C 1).X q).obj (vertex 0)) 1 = unitElement 1 (vertex 0) := by
    refine (ofCocycle_shift_apply ?_).trans (one_smul ℤ _)
    exact (congrFun (ite_eq_left rfl) 0).trans
      (Pi.single_eq_same (M := fun q => ((C 0).X q).obj (vertex 0)) 0 _)
  have hle (i : Fin 2) : vertex i ≤ edge := singleton_subset_iff.2 (by fin_cases i <;> simp [edge])
  have h9 := (cobd_apply_pair (M := (C 1).asFunctor ⋙ prodFunctor) (f x) zero_lt_one edge
    rfl).symm.trans (congrFun ((D_eq_cobd 1 (f x)).symm.trans h6) edge)
  replace h9 := (congrArg₂ (· - ·) (res_apply (hle 1) (f x))
    (res_apply (hle 0) (f x))).symm.trans h9
  replace h9 := congrFun ((congrArg (· - _) ((congrArg _ h7).trans (map_zero _))).symm.trans h9) 1
  have h10 : ((C 1).X 1).map (homOfLE (hle 0))
      ((f x (vertex 0) : ∀ q, ((C 1).X q).obj (vertex 0)) 1) = 0 :=
    neg_eq_zero.1 ((zero_sub _).symm.trans h9)
  exact unitElement_ne_zero 1 edge
    ((map_unitElement 1 (hle 0)).symm.trans ((congrArg _ h8.symm).trans h10))

end FaceDiagram.Interval

/-! ### Sections of acyclic sheaves, and models of complexes of sheaves -/

open Abelian DerivedCategory TopologicalSpace Opposite

universe w₁ w₂ w₃ w₄ u

/-- **Example** for `ModuleSheaf.quasiIso_sectionDiagram`: flasque and injective resolutions of a
sheaf have quasi-isomorphic diagrams of sections. -/
example {k : Type u} [CommRing k] {B : TopCat.{u}} {N : Type v} [PartialOrder N]
    (O : N ⥤ (Opens B)ᵒᵖ) {A A' : CochainComplex (ModuleSheaf k B) ℤ} [A.IsStrictlyGE 0]
    [A'.IsStrictlyGE 0] [∀ p, TopCat.Sheaf.IsFlasque (A.X p)] [∀ p, Injective (A'.X p)]
    (φ : A ⟶ A') [QuasiIso φ] :
    QuasiIso (((ModuleSheaf.sectionDiagram k O).mapHomologicalComplex (.up ℤ)).map φ) :=
  ModuleSheaf.quasiIso_sectionDiagram O 0 0
    (fun p _ => ModuleSheaf.isExtAcyclic_free_of_isFlasque (A.X p) _)
    (fun p _ => .of_injective _ (A'.X p)) φ

namespace ConicCover.LocalModel

open FaceDiagram FaceDiagram.LocalFamily

variable {ι : Type u} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} [Finite K.faces]
  {X : TopCat.{u}} {C : ConicCover K.faces X} {k : Type u} [CommRing k]
  [HasDerivedCategory.{w₁} (ModuleSheaf k X)] [HasDerivedCategory.{w₂} (K.faces ⥤ ModuleSheaf k X)]
  [HasDerivedCategory.{w₃} (ModuleCat.{u} k)] [HasDerivedCategory.{w₄} (K.faces ⥤ ModuleCat.{u} k)]

/-- **Example** for `homEquiv_homMap_ofCocycle`: the identity of a complex of diagrams that
represents a model of `F` gives the identity of `F`. -/
example {F : DerivedCategory (ModuleSheaf k X)} (hF : C.isConicComplex k F) (M : C.Model F)
    {L : CochainComplex (K.faces ⥤ ModuleCat.{u} k) ℤ} (e : M.diagram ≅ Q.obj L) (a b : ℤ)
    [L.IsStrictlyGE a] [L.IsStrictlyLE b] :
    homMap (ofCochainComplex hF M L e a b) (ofCochainComplex hF M L e a b) 0
      (ofCocycle (Cocycle.ofHom (𝟙 L))) = .mk₀ 0 rfl (𝟙 F) := by
  refine (homEquiv hF hF M M 0).injective ((homEquiv_homMap_ofCocycle hF hF M M e e a b a b _).trans
    (Eq.trans ?_ (homEquiv_id hF M).symm))
  rw [Cocycle.derivedClass_ofHom, CategoryTheory.Functor.map_id, ← ShiftedHom.comp_mk₀ _ 0 rfl,
    ShiftedHom.mk₀_comp_mk₀, Category.id_comp, ← ShiftedHom.mk₀_comp 0 rfl,
    ShiftedHom.mk₀_comp_mk₀, e.hom_inv_id]

variable (C k) in
/-- **Example** for `homEquiv_cohomologyMap_vertexElement`: in the local model of the constant sheaf
the element with the value `1` at all vertices gives the class of the function `1`, that is the
identity of the constant sheaf. -/
example : let L := (CochainComplex.singleFunctor _ 0).obj (constDiagram k K)
    let x : closedSections L 0 := ⟨fun J => (HomologicalComplex.singleObjXSelf (.up ℤ) 0
      (constDiagram k K)).inv.app J (1 : k), fun _ _ h => (congrArg (fun φ => φ.hom (1 : k))
        ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constDiagram k K)).inv.naturality
          (homOfLE h))).symm, fun J => by rw [HomologicalComplex.single_obj_d]; rfl⟩
    cohomologyMap (ofCochainComplex (const C k).isConicComplex (const C k).model L (.refl _) 0 0) 0
      ⟨vertexElement x.1, vertexElement_mem x⟩ = .mk₀ 0 rfl (𝟙 _) := by
  intro L x
  let M := const C k
  refine (homEquiv M.isConicComplex M.isConicComplex M.model M.model 0).injective
    ((homEquiv_cohomologyMap_vertexElement M.isConicComplex M.model (.refl _) 0 0 x).trans
      (Eq.trans ?_ (homEquiv_id M.isConicComplex M.model).symm))
  have h1 : DerivedCategory.homClass (sectionHom x) (sectionHom_comp_d x) =
      ShiftedHom.mk₀ 0 rfl (𝟙 (Q.obj L)) := by
    rw [← CategoryTheory.Functor.map_id, ← Cocycle.derivedClass_ofHom]
    refine congrArg Cocycle.derivedClass (Subtype.ext (Cochain.ext _ _ fun p q h => ?_))
    obtain rfl : p = q := by omega
    by_cases hp : p = 0
    · subst hp
      refine (Cochain.fromSingleMk_v _ _).trans (Eq.trans ?_ (Cochain.ofHom_v _ _).symm)
      refine (congrArg (_ ≫ ·) (show sectionHom x = (HomologicalComplex.singleObjXSelf (.up ℤ) 0
        (constDiagram k K)).inv from ?_)).trans (Iso.hom_inv_id _)
      ext J
      exact sectionHom_app_one x J
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ p hp).eq_of_src _ _
  exact (congrArg (· ≫ _) h1).trans
    ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))

end ConicCover.LocalModel
