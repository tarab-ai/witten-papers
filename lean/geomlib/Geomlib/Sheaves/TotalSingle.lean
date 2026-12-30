/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.FaceDiagram

/-!
# The total complex of a diagram of modules in degree zero

A diagram of modules on a set of finite sets has a cochain complex, `FaceDiagram.cechFunctor`. A
diagram of cochain complexes has a total complex, `FaceDiagram.totalFunctor`. The cochain complex of
a diagram of modules is the total complex of the diagram of the complexes with these modules in
degree zero.

## Main definitions

* `FaceDiagram.singleProdIso`: the product of the modules of a complex that is concentrated in
  degree zero is the module in degree zero.
* `FaceDiagram.cechTotalIso`, `FaceDiagram.cechTotalNatIso`: the comparison of the two complexes.

`FaceDiagram.Triangle.homology_one_total` is an example.
-/

open CategoryTheory LinearMap Finset

universe w v u

namespace FaceDiagram

variable {ι : Type v} [LinearOrder ι] {R : Type u} [Ring R]

/-- The product of the modules of a complex that is concentrated in degree zero is the module in
degree zero. -/
noncomputable def singleProdIso :
    HomologicalComplex.single (ModuleCat.{w} R) (ComplexShape.up ℤ) 0 ⋙ prodFunctor ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X =>
    let C := (HomologicalComplex.single (ModuleCat.{w} R) (ComplexShape.up ℤ) 0).obj X
    let e : C.X 0 ≅ X := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X
    { hom := ModuleCat.ofHom (e.hom.hom ∘ₗ LinearMap.proj (φ := fun q => C.X q) 0)
      inv := ModuleCat.ofHom (LinearMap.single R (fun q => C.X q) 0 ∘ₗ e.inv.hom)
      hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun x : ∀ q, C.X q => by
        have h : e.inv (e.hom (x 0)) = x 0 :=
          LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) (x 0)
        refine (congrArg (Pi.single (M := fun q => C.X q) 0) h).trans (funext fun q => ?_)
        by_cases hq : q = 0
        · subst hq
          exact Pi.single_eq_same _ _
        · have := ModuleCat.subsingleton_of_isZero
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X q hq)
          exact this.elim _ _
      inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun x =>
        (congrArg e.hom (Pi.single_eq_same (M := fun q => C.X q) 0 (e.inv x))).trans
          (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) x) })
    fun {X Y} f => ModuleCat.hom_ext <| LinearMap.ext fun x : ∀ q, _ => by
      have h : ((HomologicalComplex.single (ModuleCat.{w} R) (ComplexShape.up ℤ) 0).map f).f 0 ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom =
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).hom ≫ f := by
        simp [HomologicalComplex.single_map_f_self]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (x 0)

theorem whiskerLeft_single_prodD :
    Functor.whiskerLeft (HomologicalComplex.single (ModuleCat.{w} R) (ComplexShape.up ℤ) 0)
      prodD = 0 := by
  ext X (x : ∀ q, _)
  refine funext fun q => (prodD_app_apply _ x q).trans ?_
  rw [HomologicalComplex.single_obj_d]
  rfl

variable {S : Set (Finset ι)} (G : S ⥤ ModuleCat.{w} R)

/-- The products of the modules of the diagram of complexes in degree zero are the modules of the
diagram. -/
noncomputable def compSingleProdIso :
    (G ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0) ⋙ prodFunctor ≅ G :=
  NatIso.ofComponents (fun I => singleProdIso.app (G.obj I))
    fun f => singleProdIso.hom.naturality (G.map f)

private theorem totalCobd_single : totalCobd
    ((G ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0) ⋙ prodFunctor)
      (Functor.whiskerLeft (G ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0) prodD) =
        cobd _ := by
  have h : Functor.whiskerLeft (G ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0) prodD =
      (0 : (G ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0) ⋙ prodFunctor ⟶ _) := by
    ext1
    funext I
    exact NatTrans.congr_app whiskerLeft_single_prodD (G.obj I)
  rw [h, totalCobd, add_eq_right]
  refine LinearMap.ext fun x => funext fun I => ?_
  rw [mul_apply_eq_comp, dimSign_apply, cochainMap_apply]
  simp

/-- **The complex of the cochains of a diagram of modules** is the total complex of the diagram of
the complexes with these modules in degree zero. -/
noncomputable def cechTotalIso [S.OrdConnected] : cechFunctor.obj G ≅
    totalFunctor.obj (G ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0) where
  hom := gradedComplexMap (hDD := cobd_mul_self G) (hDD' := totalCobd_prodD_mul_self _)
    (cochainMap (compSingleProdIso G).inv) (fun n m hm => by
    refine mem_totalGrading_iff.2 fun I q hq => ?_
    by_cases h : q = 0
    · subst h
      have h1 : m I = 0 := mem_cochains_iff.1 hm I fun h => hq (by omega)
      rw [cochainMap_apply, h1, map_zero]
      rfl
    · have := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (G.obj I) q h)
      exact this.elim _ _) (by rw [totalCobd_single, cochainMap_comp_cobd])
  inv := gradedComplexMap (hDD := totalCobd_prodD_mul_self _) (hDD' := cobd_mul_self G)
    (cochainMap (compSingleProdIso G).hom) (fun n m hm => by
    refine mem_cochains_iff.2 fun I hI => ?_
    have h1 : (m I : ∀ q, _) 0 = 0 := mem_totalGrading_iff.1 hm I 0 (by omega)
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj I)
    exact (congrArg e.hom h1).trans (map_zero _)) (by rw [totalCobd_single, cochainMap_comp_cobd])
  hom_inv_id := by
    ext n m
    exact Subtype.ext (funext fun I => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((compSingleProdIso G).inv_hom_id_app I)) (m.1 I))
  inv_hom_id := by
    ext n m
    exact Subtype.ext (funext fun I => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((compSingleProdIso G).hom_inv_id_app I)) (m.1 I))

/-- The comparison is natural in the diagram. -/
noncomputable def cechTotalNatIso [S.OrdConnected] :
    (cechFunctor : (S ⥤ ModuleCat.{w} R) ⥤ _) ≅ (Functor.whiskeringRight _ _ _).obj
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0) ⋙ totalFunctor :=
  NatIso.ofComponents (fun G => cechTotalIso G) fun {G G'} f => by
    ext n m
    exact Subtype.ext (funext fun I => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (singleProdIso.inv.naturality (f.app I))) (m.1 I))

/-- **Example.** The constant diagram `ℚ` on the boundary of a triangle, as a diagram of complexes
in degree zero: the cohomology of the total complex in degree `1` is `ℚ`. -/
theorem Triangle.homology_one_total : Nonempty ((totalFunctor.obj (Triangle.diagram 1 ⋙
    HomologicalComplex.single _ (ComplexShape.up ℤ) 0)).homology 1 ≃ₗ[ℚ] ℚ) :=
  Triangle.homology_one_diagram.map fun e => ((HomologicalComplex.homologyFunctor _ _ 1).mapIso
    (cechTotalNatIso.app (Triangle.diagram 1))).symm.toLinearEquiv ≪≫ₗ e

end FaceDiagram
