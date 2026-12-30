/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.CechExt
import Geomlib.Sheaves.ConicComparison

/-!
# The cohomology of conic sheaves

Let `X` be covered by cones `A_I`, for `I` in a finite partially ordered set `N`, as in
`ConicCover N X`. For single sheaves the comparison of `Geomlib.Sheaves.ConicComparison` can be
stated without derived categories: a conic sheaf `G` has a model, which is one diagram
`M : N ⥤ ModuleCat k`, and the extensions between conic sheaves are the extensions between their
models.

The constant sheaf has the constant diagram as a model. So the cohomology of `X` with coefficients
in `G`, that is the group of the extensions of the constant sheaf by `G`, is the group of the
extensions of the constant diagram by `M`. If `N` consists of the faces of a simplicial complex, for
example of the nerve of a covering, this is the cohomology of the complex with coefficients in `M`.

## Main results

* `ConicCover.extEquiv`: the extensions of conic sheaves and of their models, with
  `ConicCover.extEquiv_comp`.
* `ConicCover.isZero_of_isZero_stalk_vertex`: a conic sheaf is zero if its stalks at the vertices
  are zero.
* `ConicCover.cohomologyEquiv`: the cohomology of a conic sheaf.
* `ConicCover.cechHomologyEquiv`: the same as the cohomology of a simplicial complex.
* `ConicCover.nerveHomologyEquiv`: the cohomology of the constant sheaf is the cohomology of the
  simplicial complex.
-/

open CategoryTheory Limits Abelian DerivedCategory ModuleSheaf

universe w v u

namespace ConicCover

/-- A sheaf that is conic for the covering, as a complex. -/
theorem isConicComplex_singleFunctor {N : Type v} [PartialOrder N] {X : TopCat.{u}}
    {C : ConicCover N X} {k : Type u} [Ring k] [HasDerivedCategory.{w} (ModuleSheaf k X)]
    {G : ModuleSheaf k X} (hG : C.isConic k G) (n : ℤ) :
    C.isConicComplex k ((singleFunctor (ModuleSheaf k X) n).obj G) := by
  refine ⟨⟨⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩, fun i => ?_⟩
  obtain rfl | hi := eq_or_ne i n
  · exact (C.isConic k).prop_of_iso ((singleFunctorCompHomologyFunctorIso _ i).app G).symm hG
  · refine (C.isConic k).prop_of_isZero ?_
    obtain hi | hi := lt_or_gt_of_ne hi
    · exact isZero_of_isGE _ n i hi
    · exact isZero_of_isLE _ n i hi

section Ext

variable {N : Type v} [PartialOrder N] [Finite N] {X : TopCat.{u}} {C : ConicCover N X}
  {k : Type u} [CommRing k] [HasExt.{w} (N ⥤ ModuleCat.{u} k)] {G G' G'' : ModuleSheaf k X}

/-- **Extensions of conic sheaves.** Let `G` and `G'` be sheaves that are conic for the covering,
with models `M` and `M'`. Then `Ext G G' n ≅ Ext M M' n` for all `n`. -/
noncomputable def extEquiv (hG : C.isConic k G) (hG' : C.isConic k G') (M : C.SheafModel G)
    (M' : C.SheafModel G') (n : ℕ) : Ext.{u} G G' n ≃ₗ[k] Ext.{w} M.diagram M'.diagram n :=
  letI := HasDerivedCategory.standard (ModuleSheaf k X)
  letI := HasDerivedCategory.standard (N ⥤ ModuleSheaf k X)
  letI := HasDerivedCategory.standard (ModuleCat.{u} k)
  letI := HasDerivedCategory.standard (N ⥤ ModuleCat.{u} k)
  Ext.homLinearEquiv ≪≫ₗ homEquiv (isConicComplex_singleFunctor hG 0)
    (isConicComplex_singleFunctor hG' 0) (M.toModel 0) (M'.toModel 0) n ≪≫ₗ
      (Ext.homLinearEquiv (R := k) (X := M.diagram) (Y := M'.diagram) (n := n)).symm

/-- The isomorphisms `ConicCover.extEquiv` are compatible with the composition of extensions. -/
theorem extEquiv_comp (hG : C.isConic k G) (hG' : C.isConic k G') (hG'' : C.isConic k G'')
    (M : C.SheafModel G) (M' : C.SheafModel G') (M'' : C.SheafModel G'') {n m l : ℕ}
    (a : Ext.{u} G G' n) (b : Ext.{u} G' G'' m) (h : n + m = l) :
    extEquiv hG hG'' M M'' l (a.comp b h) =
      (extEquiv hG hG' M M' n a).comp (extEquiv hG' hG'' M' M'' m b) h := by
  let := HasDerivedCategory.standard (ModuleSheaf k X)
  let := HasDerivedCategory.standard (N ⥤ ModuleSheaf k X)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  let := HasDerivedCategory.standard (N ⥤ ModuleCat.{u} k)
  have key {G G' : ModuleSheaf k X} (hG : C.isConic k G) (hG' : C.isConic k G')
      (M : C.SheafModel G) (M' : C.SheafModel G') {n : ℕ} (a : Ext.{u} G G' n) :
      (extEquiv hG hG' M M' n a).hom = homEquiv (isConicComplex_singleFunctor hG 0)
        (isConicComplex_singleFunctor hG' 0) (M.toModel 0) (M'.toModel 0) n a.hom :=
    (Ext.homLinearEquiv (R := k) (X := M.diagram) (Y := M'.diagram)
      (n := n)).apply_symm_apply _
  refine Ext.ext ?_
  rw [Ext.comp_hom, key, key, key, Ext.comp_hom]
  exact homEquiv_comp _ _ _ _ _ _ _ _ _

omit [HasExt.{w} (N ⥤ ModuleCat.{u} k)] in
/-- A sheaf that is conic for the covering is zero if its stalks at the vertices are zero. -/
theorem isZero_of_isZero_stalk_vertex (hG : C.isConic k G)
    (h : ∀ I, IsZero ((stalk k (C.cone I).vertex).obj G)) : IsZero G := by
  have := HasExt.standard (N ⥤ ModuleCat.{u} k)
  let M := SheafModel.ofIsConic hG
  have hM : IsZero M.diagram := (Functor.isZero_iff _).2 fun J => (h J).of_iso (M.stalkIso J)
  have hM' (a : Ext M.diagram M.diagram 0) : a = 0 := by
    rw [← Ext.mk₀_id_comp a, hM.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]
  rw [IsZero.iff_id_eq_zero, ← Ext.mk₀_eq_zero_iff]
  exact (extEquiv hG hG M M 0).injective ((hM' _).trans (map_zero _).symm)

/-- **The cohomology of a conic sheaf** `G` with the model `M` is the group of the extensions of
the constant diagram by `M`. -/
noncomputable def cohomologyEquiv (hG : C.isConic k G) (M : C.SheafModel G) (n : ℕ) :
    Ext.{u} ((const k X).obj (.of k k)) G n ≃ₗ[k]
      Ext.{w} ((Functor.const N).obj (.of k k)) M.diagram n :=
  extEquiv (fun I => (C.cone I).isConic_const _) hG (.ofConst _) M n

end Ext

section Cech

variable {ι : Type u} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} [Finite K.faces]
  {X : TopCat.{u}} {C : ConicCover K.faces X} {k : Type u} [CommRing k]

/-- **The cohomology of a conic sheaf** `G` with the model `M`, for a covering that is indexed by
the faces of a simplicial complex `K`, is the cohomology of `K` with coefficients in `M`. The values
of `M`, which are isomorphic to the stalks of `G` at the vertices of the cones, must be injective
modules, for example vector spaces over a field. -/
noncomputable def cechHomologyEquiv {G : ModuleSheaf k X} (hG : C.isConic k G)
    (M : C.SheafModel G) [∀ J, Injective (M.diagram.obj J)] (n : ℕ) :
    (FaceDiagram.cechFunctor.obj M.diagram).homology n ≃ₗ[k]
      Ext.{u} ((const k X).obj (.of k k)) G n :=
  letI := HasExt.standard (K.faces ⥤ ModuleCat.{u} k)
  FaceDiagram.cechHomologyEquivExt M.diagram n ≪≫ₗ (cohomologyEquiv hG M n).symm

variable (C k) in
/-- **The cohomology of a space with a conic covering** is the cohomology of the simplicial complex
`K`, for example of the nerve, with constant coefficients. The ring `k` must be injective as a
module, for example a field. -/
noncomputable def nerveHomologyEquiv [Injective (ModuleCat.of k k)] (n : ℕ) :
    (FaceDiagram.cechFunctor.obj (FaceDiagram.constDiagram k K)).homology n ≃ₗ[k]
      Ext.{u} ((const k X).obj (.of k k)) ((const k X).obj (.of k k)) n :=
  have : ∀ J, Injective ((SheafModel.ofConst (C := C) (ModuleCat.of k k)).diagram.obj J) :=
    fun _ => ‹_›
  cechHomologyEquiv (C := C) (fun I => (C.cone I).isConic_const _) (.ofConst _) n

end Cech

end ConicCover
