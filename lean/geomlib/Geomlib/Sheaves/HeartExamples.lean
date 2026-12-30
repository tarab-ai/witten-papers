/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.HeartCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.RingTheory.Regular.Category

/-!
# The heart of a t-structure, examples

* `CategoryTheory.Triangulated.TStructure.mono_iff_isZero_heartCoh` and
  `CategoryTheory.Triangulated.TStructure.epi_iff_isZero_heartCoh`: let `K` be the cone of a
  morphism `f` of the heart. Then `f` is a monomorphism if and only if `H^{-1}(K) = 0`, and an
  epimorphism if and only if `H^0(K) = 0`. The proof uses the long exact sequence.
* `DerivedCategory.exists_distTriang_ne_zero`: a short exact sequence that is not split gives a
  distinguished triangle whose third morphism is not zero. An example is
  `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ / 2 ⟶ 0`.
* `DerivedCategory.heartCoh_homologySequenceδ_triangleOfSES`: for the triangle of a short exact
  sequence of complexes the connecting map of the functors `H^n` is the connecting map of the long
  exact homology sequence, with the sign `+`.
-/

open CategoryTheory Limits Pretriangulated Triangulated

universe w v v' u u'

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] (t : TStructure C)
  {H : Type u'} [Category.{v'} H] [Abelian H] [t.Heart H] {X Y : H} (f : X ⟶ Y) {K : C}
  {g : t.ιHeart.obj Y ⟶ K} {δ : K ⟶ (t.ιHeart.obj X)⟦(1 : ℤ)⟧}

/-- The arrow `H^0(f)` is isomorphic to `f`, for a morphism `f` of the heart. -/
private noncomputable def arrowIso :
    Arrow.mk (((t.heartCoh H).shift (0 : ℤ)).map (t.ιHeart.map f)) ≅ Arrow.mk f :=
  let e := Functor.isoWhiskerLeft t.ιHeart ((t.heartCoh H).isoShiftZero ℤ) ≪≫
    t.ιHeartCompHeartCohIso H
  Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm

/-- **Example** for the long exact sequence. A morphism `f` of the heart is a monomorphism if and
only if `H^{-1}` of its cone `K` is zero. -/
theorem mono_iff_isZero_heartCoh (hT : Triangle.mk (t.ιHeart.map f) g δ ∈ distTriang C) :
    Mono f ↔ IsZero (((t.heartCoh H).shift (-1 : ℤ)).obj K) := by
  have h1 := t.isZero_shift_heartCoh_obj_ιHeart_obj (show (-1 : ℤ) ≠ 0 by simp) Y
  have h2 := (t.heartCoh H).homologySequence_mono_shift_map_mor₁_iff _ hT (-1) 0 rfl
  have h3 := ((t.heartCoh H).homologySequence_exact₃ _ hT (-1) 0 rfl).isZero_X₂_iff
  exact ((MorphismProperty.monomorphisms H).arrow_iso_iff (arrowIso t f)).symm.trans
    (h2.trans ⟨fun h => h3.2 ⟨h1.eq_of_src _ _, h⟩, fun h => (h3.1 h).2⟩)

/-- A morphism `f` of the heart is an epimorphism if and only if `H^0` of its cone `K` is zero. -/
theorem epi_iff_isZero_heartCoh (hT : Triangle.mk (t.ιHeart.map f) g δ ∈ distTriang C) :
    Epi f ↔ IsZero (((t.heartCoh H).shift (0 : ℤ)).obj K) := by
  have h1 := t.isZero_shift_heartCoh_obj_ιHeart_obj (show (1 : ℤ) ≠ 0 by simp) X
  have h2 := (t.heartCoh H).homologySequence_epi_shift_map_mor₁_iff _ hT 0
  have h3 := ((t.heartCoh H).homologySequence_exact₃ _ hT 0 1 rfl).isZero_X₂_iff
  exact ((MorphismProperty.epimorphisms H).arrow_iso_iff (arrowIso t f)).symm.trans
    (h2.trans ⟨fun h => h3.2 ⟨h, h1.eq_of_tgt _ _⟩, fun h => (h3.1 h).1⟩)

end CategoryTheory.Triangulated.TStructure

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- **Example** for `DerivedCategory.shiftHeartCohIso`. A morphism `f` of `A` is a monomorphism if
and only if the homology in degree `-1` of its cone in the derived category is zero. -/
example {X Y : A} (f : X ⟶ Y) {K : DerivedCategory A} {g : (singleFunctor A 0).obj Y ⟶ K}
    {δ : K ⟶ ((singleFunctor A 0).obj X)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((singleFunctor A 0).map f) g δ ∈ distTriang (DerivedCategory A)) :
    Mono f ↔ IsZero ((homologyFunctor A (-1)).obj K) :=
  let := heartSingleFunctor A
  (TStructure.t.mono_iff_isZero_heartCoh f hT).trans ((shiftHeartCohIso A (-1)).app K).isZero_iff

/-- **Example** for `DerivedCategory.shortExact_iff_exists_distTriang`. A short exact sequence that
is not split gives a distinguished triangle whose third morphism is not zero. -/
theorem exists_distTriang_ne_zero {S : ShortComplex A} (hS : S.ShortExact)
    (hS' : IsEmpty S.Splitting) :
    ∃ δ : (singleFunctor A 0).obj S.X₃ ⟶ ((singleFunctor A 0).obj S.X₁)⟦(1 : ℤ)⟧, δ ≠ 0 ∧
      Triangle.mk ((singleFunctor A 0).map S.f) ((singleFunctor A 0).map S.g) δ ∈
        distTriang (DerivedCategory A) := by
  obtain ⟨δ, h⟩ := (shortExact_iff_exists_distTriang S.f S.g).1 ⟨S.zero, hS⟩
  refine ⟨δ, fun h0 => ?_, h⟩
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ h (𝟙 _) (by
    change 𝟙 _ ≫ δ = 0
    rw [h0, comp_zero])
  have := hS.mono_f
  have := hS.epi_g
  obtain ⟨s', rfl⟩ := (singleFunctor A 0).map_surjective s
  exact hS'.false (ShortComplex.Splitting.ofExactOfSection S hS.exact s'
    ((singleFunctor A 0).map_injective (by
      rw [Functor.map_comp, CategoryTheory.Functor.map_id]
      exact hs.symm)) hS.mono_f)

/-- The sequence `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ / 2 ⟶ 0` gives a distinguished triangle of the derived category
whose third morphism `ℤ / 2 ⟶ ℤ⟦1⟧` is not zero. -/
example [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    let S := ModuleCat.smulShortComplex (ModuleCat.of ℤ ℤ) 2
    ∃ δ : (singleFunctor (ModuleCat ℤ) 0).obj S.X₃ ⟶
        ((singleFunctor (ModuleCat ℤ) 0).obj S.X₁)⟦(1 : ℤ)⟧, δ ≠ 0 ∧
      Triangle.mk ((singleFunctor (ModuleCat ℤ) 0).map S.f)
        ((singleFunctor (ModuleCat ℤ) 0).map S.g) δ ∈ distTriang _ := by
  have h2 : IsSMulRegular (ModuleCat.of ℤ ℤ) (2 : ℤ) := fun a b h =>
    mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) h
  refine exists_distTriang_ne_zero h2.smulShortComplex_shortExact ⟨fun s => ?_⟩
  -- a retraction `r : ℤ ⟶ ℤ` of the multiplication by `2` has `2 * r 1 = 1`
  let r : ℤ →ₗ[ℤ] ℤ := s.r.hom
  have h3 : r ((2 : ℤ) • 1) = 1 := congrArg (fun φ => φ.hom (1 : ℤ)) s.f_r
  rw [map_smul, smul_eq_mul] at h3
  lia

/-! ### The connecting maps -/

section Snake

variable {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact) (a b : ℤ) (h : a + 1 = b)

omit [HasDerivedCategory.{w} A] in
private theorem homologyδOfTriangle_mappingCone :
    CochainComplex.homologyδOfTriangle (CochainComplex.mappingCone.triangle S.f) a b h =
      HomologicalComplex.homologyMap (CochainComplex.mappingCone.descShortComplex S) a ≫
        hS.δ a b h := by
  have h1 := CochainComplex.mappingCone.homologySequenceδ_triangleh hS a b h
  rw [← cancel_epi ((HomotopyCategory.homologyFunctorFactors A (.up ℤ) a).hom.app _),
    ← cancel_mono ((HomotopyCategory.homologyFunctorFactors A (.up ℤ) b).inv.app _),
    Category.assoc, Category.assoc, Category.assoc]
  refine Eq.trans ?_ h1
  exact (HomotopyCategory.homologyFunctor_shiftMap
    (CochainComplex.mappingCone.triangle S.f).mor₃ a b (by lia)).symm

private theorem homologySequence_δ_triangleOfSES :
    HomologySequence.δ (triangleOfSES hS) a b h ≫ (homologyFunctorFactors A b).hom.app S.X₁ =
      (homologyFunctorFactors A a).hom.app S.X₃ ≫ hS.δ a b h := by
  have : QuasiIso (CochainComplex.mappingCone.descShortComplex S) :=
    CochainComplex.mappingCone.quasiIso_descShortComplex hS
  have h1 := CochainComplex.homologyFunctorFactors_hom_app_homologyδOfTriangle
    (CochainComplex.mappingCone.triangle S.f) a b h
  rw [homologyδOfTriangle_mappingCone hS a b h] at h1
  have h2 := (homologyFunctorFactors A a).hom.naturality
    (CochainComplex.mappingCone.descShortComplex S)
  have h3 := (homologyFunctor A 0).homologySequenceδ_naturality (triangleOfSESIso hS).inv a b h
  have h4 : ((homologyFunctor A 0).shift b).map (triangleOfSESIso hS).inv.hom₁ = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  rw [h4, Category.comp_id] at h3
  have : IsIso (Q.map (CochainComplex.mappingCone.descShortComplex S)) := inferInstance
  rw [← cancel_epi ((homologyFunctor A a).map
    (Q.map (CochainComplex.mappingCone.descShortComplex S))), ← Category.assoc, ← Category.assoc]
  refine (congrArg (· ≫ _) h3).trans (h1.symm.trans ?_)
  rw [← Category.assoc]
  exact congrArg (· ≫ _) h2.symm

/-- **Example** for `DerivedCategory.shiftHeartCohIso_shiftMap`. The functors `H^n` with values in
the heart are the homology functors, and for the triangle of a short exact sequence of complexes
the connecting map of the long exact sequence is the connecting map of the homology of complexes,
with the sign `+`. -/
theorem heartCoh_homologySequenceδ_triangleOfSES :
    letI := heartSingleFunctor A
    (TStructure.t.heartCoh A).homologySequenceδ (triangleOfSES hS) a b h ≫
        (shiftHeartCohIso A b).hom.app _ ≫ (homologyFunctorFactors A b).hom.app S.X₁ =
      (shiftHeartCohIso A a).hom.app _ ≫ (homologyFunctorFactors A a).hom.app S.X₃ ≫
        hS.δ a b h := by
  let := heartSingleFunctor A
  have h1 := shiftHeartCohIso_shiftMap (triangleOfSESδ hS) a b (by lia)
  have h2 := homologySequence_δ_triangleOfSES hS a b h
  rw [← Category.assoc]
  refine (congrArg (· ≫ _) h1).trans ?_
  rw [Category.assoc]
  exact congrArg (_ ≫ ·) h2

end Snake

end DerivedCategory
