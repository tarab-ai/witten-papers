/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.DeRhamWedge
import Geomlib.Sheaves.DirectImageClass

/-!
# Direct images of complexes of acyclic sheaves

Let `f : X ⟶ Y` be a continuous map and `A` a bounded below complex of sheaves on `X`. If the
sheaves `A.X p` are acyclic for the open sets `f⁻¹ V`, then the complex `f_* A`, which is formed in
every degree, is the derived direct image of `A`, in the sense of the universal property
`ModuleSheaf.IsDirectImage`. A cocycle between two complexes gives a cocycle between the direct
images, and this is the action of its class on the direct image.

The main example is the complex `Ω^•` of the smooth forms on a manifold `M` with a continuous map
`h : M ⟶ B`. The complex of sheaves `V ↦ Ω^•(h⁻¹ V)` is the direct image of the constant sheaf, and
the product with a closed form `η` is the action of the class of `η`. There is no condition on `h`.
The circle over a point is in `Geomlib.Sheaves.DirectImageComplexExamples`.

## Main definitions

* `ModuleSheaf.pushforwardComplex f A`: the direct image of a complex in every degree.
* `ModuleSheaf.pushforwardCounit f A`: the morphism `f⁻¹ f_* A ⟶ A` in the derived category.
* `ModuleSheaf.pushforwardCocycle f z`: the action of a cocycle on the direct images.

## Main results

* `ModuleSheaf.isDirectImage_pushforwardComplex`: the complex `f_* A` is the direct image.
* `ModuleSheaf.pushforwardCocycle_derivedClass`: a cocycle acts as its class.
* `ModuleSheaf.IsDirectImage.action_eq_zero_iff`: if `G` is an inverse image, then only the class
  zero acts by zero on the direct image of `G`.
* `DeRhamSheaf.isDirectImage_forms`: the direct image of a constant sheaf by the smooth forms.
* `DeRhamSheaf.pushforwardCocycle_wedgeCocycle`: the product with `η` is the action of its class.
* `DeRhamSheaf.pushforwardCocycle_wedgeCocycle_eq_zero_iff`: this action is zero if and only if `η`
  is exact.
-/

open CategoryTheory Limits TopologicalSpace Opposite Abelian DerivedCategory
open CochainComplex.HomComplex

universe u v w w' v'

/-! ### Morphisms to a K-injective complex -/

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {K L : CochainComplex C ℤ}

/-- A morphism of complexes that is homotopic to zero is zero in the derived category. -/
theorem Q_map_eq_zero_of_homotopy {g : K ⟶ L} (h : Homotopy g 0) : Q.map g = 0 := by
  have h1 := (quotientCompQhIso C).hom.naturality g
  rw [← cancel_epi ((quotientCompQhIso C).hom.app K), ← h1, Functor.comp_map,
    HomotopyCategory.eq_of_homotopy _ _ h, Functor.map_zero, Functor.map_zero, zero_comp, comp_zero]

variable [L.IsKInjective]

/-- Every morphism to a K-injective complex in the derived category is given by a morphism of
complexes. -/
theorem Q_map_surjective_of_isKInjective : Function.Surjective (Q.map : (K ⟶ L) → _) := by
  intro x
  obtain ⟨g', hg'⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj K) L).surjective
      ((quotientCompQhIso C).hom.app K ≫ x ≫ (quotientCompQhIso C).inv.app L)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g'
  refine ⟨g, ?_⟩
  have h1 := (quotientCompQhIso C).hom.naturality g
  rw [Functor.comp_map, hg'] at h1
  rw [← cancel_epi ((quotientCompQhIso C).hom.app K), ← h1]
  simp

/-- A morphism to a K-injective complex that is zero in the derived category is homotopic to
zero. -/
theorem nonempty_homotopy_of_Q_map_eq_zero {g : K ⟶ L} (h : Q.map g = 0) :
    Nonempty (Homotopy g 0) := by
  have h1 := (quotientCompQhIso C).hom.naturality g
  rw [h, comp_zero, Functor.comp_map, Preadditive.IsIso.comp_right_eq_zero] at h1
  refine ⟨HomotopyCategory.homotopyOfEq _ _ (((CochainComplex.IsKInjective.Qh_map_bijective
    _ L).injective ?_).trans (Functor.map_zero _ _ _).symm)⟩
  exact h1.trans (Functor.map_zero _ _ _).symm

end DerivedCategory

namespace ModuleSheaf

section General

variable {k : Type u} [Ring k] [∀ Z : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Z)]
  {X Y : TopCat.{u}} (f : X ⟶ Y)

/-! ### Direct images and isomorphisms -/

variable {f} in
/-- The property of being the direct image does not change under isomorphisms. -/
theorem IsDirectImage.of_isIso {G G' : DerivedCategory (ModuleSheaf k X)}
    {F F' : DerivedCategory (ModuleSheaf k Y)} {ε : (pullback k f).mapDerivedCategory.obj F ⟶ G}
    {ε' : (pullback k f).mapDerivedCategory.obj F' ⟶ G'} (h : IsDirectImage f ε') (u : F ⟶ F')
    [IsIso u] (v : G ⟶ G') [IsIso v] (w : (pullback k f).mapDerivedCategory.map u ≫ ε' = ε ≫ v) :
    IsDirectImage f ε := fun K => by
  let P := (pullback k f).mapDerivedCategory
  have h1 : (fun β : P.obj K ⟶ G => β ≫ v) ∘ (fun α : K ⟶ F => P.map α ≫ ε) =
      (fun α : K ⟶ F' => P.map α ≫ ε') ∘ fun α : K ⟶ F => α ≫ u := funext fun α => by
    change (P.map α ≫ ε) ≫ v = P.map (α ≫ u) ≫ ε'
    rw [P.map_comp, Category.assoc, Category.assoc, w]
  refine (Function.Bijective.of_comp_iff' (asIso v).homToEquiv.bijective _).1 ?_
  exact h1 ▸ (h K).comp (asIso u).homToEquiv.bijective

/-! ### The direct image of a complex in every degree -/

section Complex

variable (A : CochainComplex (ModuleSheaf k X) ℤ)

/-- The direct image of a complex of sheaves, in every degree. -/
noncomputable abbrev pushforwardComplex : CochainComplex (ModuleSheaf k Y) ℤ :=
  ((pushforward k f).mapHomologicalComplex (.up ℤ)).obj A

/-- The morphism `f⁻¹ f_* A ⟶ A` in the derived category. -/
noncomputable def pushforwardCounit :
    (pullback k f).mapDerivedCategory.obj (Q.obj (pushforwardComplex f A)) ⟶ Q.obj A :=
  (pullback k f).mapDerivedCategoryFactors.hom.app _ ≫
    Q.map (((adj k f).mapHomologicalComplex (.up ℤ)).counit.app A)

variable {A}

/-- The inverse image of a morphism `a : K ⟶ f_* A`, followed by `f⁻¹ f_* A ⟶ A`, is the morphism
`f⁻¹ K ⟶ A` that belongs to `a` under the adjunction. -/
theorem map_Q_map_comp_pushforwardCounit {K : CochainComplex (ModuleSheaf k Y) ℤ}
    (a : K ⟶ pushforwardComplex f A) :
    (pullback k f).mapDerivedCategory.map (Q.map a) ≫ pushforwardCounit f A =
      (pullback k f).mapDerivedCategoryFactors.hom.app K ≫
        Q.map ((((adj k f).mapHomologicalComplex (.up ℤ)).homEquiv K A).symm a) := by
  rw [Adjunction.homEquiv_counit, Q.map_comp, pushforwardCounit]
  exact (pullback k f).mapDerivedCategoryFactors.hom.naturality_assoc a _

/-- The morphism `f⁻¹ f_* A ⟶ A` is natural in `A`. -/
theorem pushforwardCounit_naturality {B : CochainComplex (ModuleSheaf k X) ℤ} (φ : A ⟶ B) :
    (pullback k f).mapDerivedCategory.map
        (Q.map (((pushforward k f).mapHomologicalComplex (.up ℤ)).map φ)) ≫
      pushforwardCounit f B = pushforwardCounit f A ≫ Q.map φ := by
  rw [map_Q_map_comp_pushforwardCounit, pushforwardCounit, Category.assoc, ← Q.map_comp,
    Adjunction.homEquiv_counit]
  exact congrArg (_ ≫ Q.map ·) (((adj k f).mapHomologicalComplex (.up ℤ)).counit.naturality φ)

/-- For a bounded below complex of injective sheaves the direct image in every degree is the derived
direct image. -/
private theorem isDirectImage_of_injective (a : ℤ) [A.IsStrictlyGE a] [∀ p, Injective (A.X p)] :
    IsDirectImage f (pushforwardCounit f A) := by
  have h1 : A.IsKInjective := CochainComplex.isKInjective_of_injective A a
  have h2 (p : ℤ) : Injective ((pushforwardComplex f A).X p) :=
    Injective.injective_of_adjoint (adj k f) (A.X p)
  have h3 : (pushforwardComplex f A).IsStrictlyGE a := inferInstance
  have h4 : (pushforwardComplex f A).IsKInjective := CochainComplex.isKInjective_of_injective _ a
  let e := (adj k f).mapHomologicalComplex (.up ℤ)
  let P := (pullback k f).mapDerivedCategory
  -- it is enough to consider the objects `Q.obj K`
  suffices h5 : ∀ K : CochainComplex (ModuleSheaf k Y) ℤ, Function.Bijective
      fun α : Q.obj K ⟶ Q.obj (pushforwardComplex f A) => P.map α ≫ pushforwardCounit f A by
    intro K
    let i := (Q.objObjPreimageIso K).symm
    have h6 : (fun α : Q.obj (Q.objPreimage K) ⟶ _ => P.map α ≫ pushforwardCounit f A) ∘
        i.homFromEquiv = (P.mapIso i).homFromEquiv ∘
          fun α : K ⟶ Q.obj (pushforwardComplex f A) => P.map α ≫ pushforwardCounit f A :=
      funext fun α => by
        change P.map (i.inv ≫ α) ≫ pushforwardCounit f A = P.map i.inv ≫ P.map α ≫ _
        rw [P.map_comp, Category.assoc]
    refine (Function.Bijective.of_comp_iff' (P.mapIso i).homFromEquiv.bijective _).1 ?_
    exact h6 ▸ (h5 _).comp i.homFromEquiv.bijective
  refine fun K => ⟨(injective_iff_map_eq_zero' (AddMonoidHom.mk' _ fun α β => ?_)).2 fun α => ?_,
    fun γ => ?_⟩
  · exact (congrArg (· ≫ _) P.map_add).trans (Preadditive.add_comp _ _ _ _ _ _)
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨g, rfl⟩ := Q_map_surjective_of_isKInjective α
      have h6 : Q.map ((e.homEquiv K A).symm g) = 0 := by
        rw [← cancel_epi ((pullback k f).mapDerivedCategoryFactors.hom.app K), comp_zero]
        exact (map_Q_map_comp_pushforwardCounit f g).symm.trans h
      obtain ⟨h7⟩ := nonempty_homotopy_of_Q_map_eq_zero h6
      refine Q_map_eq_zero_of_homotopy ?_
      have h8 := ((pushforward k f).mapHomotopy h7).compLeft (e.unit.app K)
      refine (Homotopy.ofEq ?_).trans (h8.trans (Homotopy.ofEq ?_))
      · exact ((e.homEquiv K A).apply_symm_apply g).symm.trans (e.homEquiv_unit ..)
      · simp
    · subst h
      exact (congrArg (· ≫ _) (P.map_zero _ _)).trans zero_comp
  · obtain ⟨b, hb⟩ := Q_map_surjective_of_isKInjective
      ((pullback k f).mapDerivedCategoryFactors.inv.app K ≫ γ)
    refine ⟨Q.map (e.homEquiv K A b), ?_⟩
    refine (map_Q_map_comp_pushforwardCounit f _).trans ?_
    rw [Equiv.symm_apply_apply, hb, Iso.hom_inv_id_app_assoc]

/-- A cocycle between complexes of sheaves acts on the direct images, in every degree. -/
noncomputable def pushforwardCocycle {B : CochainComplex (ModuleSheaf k X) ℤ} {n : ℤ}
    (z : Cocycle A B n) : Cocycle (pushforwardComplex f A) (pushforwardComplex f B) n :=
  z.map (pushforward k f)

/-- **A cocycle acts on the direct images as its class**, in the sense of
`IsDirectImage.existsUnique_shiftedHom`. There is no condition on the complexes. -/
theorem pushforwardCocycle_derivedClass {B : CochainComplex (ModuleSheaf k X) ℤ} {n : ℤ}
    (z : Cocycle A B n) :
    (pushforwardCocycle f z).derivedClass.map (pullback k f).mapDerivedCategory ≫
        (pushforwardCounit f B)⟦n⟧' = pushforwardCounit f A ≫ z.derivedClass := by
  have h1 := (pushforwardCocycle f z).derivedClass_map (pullback k f)
  rw [pushforwardCounit, pushforwardCounit, Functor.map_comp, ← Category.assoc, ← h1,
    Category.assoc, Category.assoc, ← Cocycle.derivedClass_postcomp, ← Cocycle.derivedClass_precomp]
  refine congrArg (fun y => _ ≫ Cocycle.derivedClass y) (Subtype.ext (Cochain.ext _ _ ?_))
  intro p q h
  simp [pushforwardCocycle, Cocycle.map_v, Cocycle.postcomp, Cocycle.precomp]

end Complex

/-! ### The action of a class that is not zero -/

namespace IsDirectImage

variable {f} {G : DerivedCategory (ModuleSheaf k X)} {F K : DerivedCategory (ModuleSheaf k Y)}
  {ε : (pullback k f).mapDerivedCategory.obj F ⟶ G}

/-- **The action of a class is zero if and only if the class is zero**, if `G` is the inverse image
of a complex `K` on `Y`. This applies to the constant sheaves. -/
theorem action_eq_zero_iff (h : IsDirectImage f ε)
    (e : (pullback k f).mapDerivedCategory.obj K ≅ G) {n : ℤ} {α : ShiftedHom F F n}
    {η : ShiftedHom G G n}
    (hα : α.map (pullback k f).mapDerivedCategory ≫ (shiftFunctor _ n).map ε = ε ≫ η) :
    α = 0 ↔ η = 0 := by
  have h1 : (0 : ShiftedHom F F n).map (pullback k f).mapDerivedCategory ≫
      (shiftFunctor _ n).map ε = 0 := by simp [ShiftedHom.map]
  constructor
  · rintro rfl
    obtain ⟨β, hβ⟩ := (h K).surjective e.hom
    rw [← cancel_epi e.hom, ← hβ, comp_zero]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hα.symm.trans h1)).trans comp_zero)
  · rintro rfl
    exact (h.existsUnique_shiftedHom 0).unique hα (h1.trans comp_zero.symm)

end IsDirectImage

end General

section Acyclic

variable {k : Type u} [CommRing k] [∀ Z : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf k Z)]
  {X Y : TopCat.{u}} (f : X ⟶ Y) (A : CochainComplex (ModuleSheaf k X) ℤ)

/-- **The direct image of a bounded below complex of acyclic sheaves** is the direct image in every
degree. The object `K` in the definition of the direct image may be unbounded. -/
theorem isDirectImage_pushforwardComplex (a : ℤ) [A.IsStrictlyGE a]
    (hA : ∀ p (V : Opens Y),
      IsExtAcyclic.{u} ((free k X).obj ((Opens.map f).obj V)) (A.X p)) :
    IsDirectImage f (pushforwardCounit f A) := by
  obtain ⟨J, j, _, _, hJ, _⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_mono_quasiIso_injective A (a - 1) a
  let j' := ((pushforward k f).mapHomologicalComplex (.up ℤ)).map j
  have h1 : QuasiIso j' := by
    refine quasiIso_of_local _ (fun n V x hx b hb => ?_) fun n V x hx s hs h => ?_
    · obtain ⟨s, hs, c, h1⟩ := exists_eq_app_add_sectionD (V := (Opens.map f).obj V) a (a - 1)
        (fun p => hA p V) (fun p => .of_injective _ _) j hb
      exact ⟨V, le_rfl, hx, s, hs, c, (res_self _ _).trans h1⟩
    · obtain ⟨c, h1⟩ := exists_eq_sectionD_of_app (V := (Opens.map f).obj V) a (a - 1)
        (fun p => hA p V) (fun p => .of_injective _ _) j hs h
      exact ⟨V, le_rfl, hx, c, (res_self _ _).trans h1⟩
  exact (isDirectImage_of_injective f (a - 1)).of_isIso (Q.map j') (Q.map j)
    (pushforwardCounit_naturality f j)

end Acyclic

end ModuleSheaf

/-! ### The direct image of the constant sheaf by the smooth forms -/

namespace DeRhamSheaf

open scoped Manifold ContDiff

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] {F : Type u} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {𝕜 : Type u} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {p : ℕ}
  [FiniteDimensional ℝ E] [∀ Z : TopCat.{u}, HasDerivedCategory.{w} (ModuleSheaf 𝕜 Z)]
  {B : TopCat.{u}} (h : TopCat.of M ⟶ B)

variable (I F 𝕜) in
/-- The morphism from the inverse image of `h_* Ω^•` to the constant sheaf `F` in the derived
category. -/
noncomputable def formsCounit [CompleteSpace F] :
    (ModuleSheaf.pullback 𝕜 h).mapDerivedCategory.obj
        (Q.obj (ModuleSheaf.pushforwardComplex h (complex I M F 𝕜))) ⟶
      (singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).obj
        ((ModuleSheaf.const 𝕜 (TopCat.of M)).obj (.of 𝕜 F)) :=
  ModuleSheaf.pushforwardCounit h (complex I M F 𝕜) ≫ (augmentationIso I M F 𝕜).inv

/-- **The direct image of the constant sheaf** `F` under a continuous map `h : M ⟶ B` is the complex
of sheaves `V ↦ Ω^•(h⁻¹ V)`. There is no condition on `h`. -/
theorem isDirectImage_forms [CompleteSpace F] [T2Space M] [SigmaCompactSpace M] :
    ModuleSheaf.IsDirectImage h (formsCounit I F 𝕜 h) := by
  refine (ModuleSheaf.isDirectImage_pushforwardComplex h (complex I M F 𝕜) 0 fun p V =>
    isExtAcyclic_complex _ p).of_isIso (𝟙 _) (augmentationIso I M F 𝕜).hom ?_
  rw [CategoryTheory.Functor.map_id, Category.id_comp, formsCounit, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- **The product with `η` is the action of its class on the direct image** under a continuous map
`h : M ⟶ B`, in the sense of `ModuleSheaf.IsDirectImage.existsUnique_shiftedHom`. -/
theorem pushforwardCocycle_wedgeCocycle [CompleteSpace F]
    (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M))) :
    (ModuleSheaf.pushforwardCocycle h (wedgeCocycle F η)).derivedClass.map
          (ModuleSheaf.pullback 𝕜 h).mapDerivedCategory ≫
        (shiftFunctor _ (p : ℤ)).map (formsCounit I F 𝕜 h) =
      formsCounit I F 𝕜 h ≫ wedgeClass F η := by
  rw [formsCounit, Functor.map_comp, wedgeClass, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, ModuleSheaf.pushforwardCocycle_derivedClass, Category.assoc]

/-- **The product with `η` acts by zero on the direct image of the constant sheaf `𝕜` if and only if
`η` is exact.** -/
theorem pushforwardCocycle_wedgeCocycle_eq_zero_iff [T2Space M] [SigmaCompactSpace M]
    (η : closedForms I 𝕜 p 𝕜 (isOpen_univ (X := M))) :
    (ModuleSheaf.pushforwardCocycle h (wedgeCocycle 𝕜 η)).derivedClass = 0 ↔
      DeRhamCohomologyOn.mk η = 0 := by
  let e := ((ModuleSheaf.pullback 𝕜 h).mapDerivedCategorySingleFunctor 0).app
      ((ModuleSheaf.const 𝕜 B).obj (.of 𝕜 𝕜)) ≪≫
    (singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).mapIso
      ((ModuleSheaf.constPullbackIso 𝕜 h).app (.of 𝕜 𝕜))
  refine ((isDirectImage_forms h).action_eq_zero_iff e
    (pushforwardCocycle_wedgeCocycle h η)).trans ?_
  rw [← deRhamEquiv_mk]
  exact LinearEquiv.map_eq_zero_iff _

end DeRhamSheaf
