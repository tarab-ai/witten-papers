/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# Adjunctions between derived categories

An adjunction `F ⊣ G` between exact functors of abelian categories gives an adjunction between the
functors on the derived categories, and if the unit or the counit is an isomorphism, then also the
one for the derived categories. The main example is the evaluation of diagrams at an object `c`: its
two adjoints are exact if the sets of morphisms of the index category are finite.

## Main definitions

* `CategoryTheory.Adjunction.mapHomologicalComplex`: the adjunction between categories of complexes.
* `CategoryTheory.Adjunction.mapDerivedCategory`: the adjunction between derived categories.

## Main results

* `CategoryTheory.isIso_counit_mapDerivedCategory`, `CategoryTheory.isIso_unit_mapDerivedCategory`.
* The functors `evaluationLeftAdjoint A c` and `evaluationRightAdjoint A c` are exact (instances),
  and if the index category is thin, then `d ↦ (evaluationRightAdjoint A c d)(c)` and
  `d ↦ (evaluationLeftAdjoint A c d)(c)` are the identity, up to the isomorphisms given by the
  counit and the unit.
-/

open CategoryTheory Limits

universe w₁ w₂

namespace CategoryTheory

variable {A : Type*} [Category* A] {B : Type*} [Category* B]

section Complex

variable [HasZeroMorphisms A] [HasZeroMorphisms B] {F : A ⥤ B} {G : B ⥤ A}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

/-- An adjunction between functors that preserve zero morphisms gives an adjunction between the
functors on the categories of complexes. -/
@[simps! unit_app_f counit_app_f]
def Adjunction.mapHomologicalComplex (adj : F ⊣ G) {ι : Type*} (c : ComplexShape ι) :
    F.mapHomologicalComplex c ⊣ G.mapHomologicalComplex c :=
  Adjunction.mkOfUnitCounit
    { unit := { app K := { f i := adj.unit.app (K.X i) } }
      counit := { app K := { f i := adj.counit.app (K.X i) } } }

end Complex

section Derived

variable [Abelian A] [Abelian B] [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

noncomputable instance mapDerivedCategoryCatCommSq :
    CatCommSq (F.mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q DerivedCategory.Q
      F.mapDerivedCategory where
  iso := F.mapDerivedCategoryFactors.symm

/-- **An adjunction between exact functors** gives an adjunction between the derived categories. -/
noncomputable def Adjunction.mapDerivedCategory (adj : F ⊣ G) :
    F.mapDerivedCategory ⊣ G.mapDerivedCategory :=
  (adj.mapHomologicalComplex (ComplexShape.up ℤ)).localization DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) DerivedCategory.Q
    (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) _ _

theorem Adjunction.mapDerivedCategory_unit_app (adj : F ⊣ G) (K : CochainComplex A ℤ) :
    adj.mapDerivedCategory.unit.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map ((adj.mapHomologicalComplex _).unit.app K) ≫
        (G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex _).obj K)) ≫
          G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app K) :=
  Adjunction.localization_unit_app ..

theorem Adjunction.mapDerivedCategory_counit_app (adj : F ⊣ G) (K : CochainComplex B ℤ) :
    adj.mapDerivedCategory.counit.app (DerivedCategory.Q.obj K) =
      F.mapDerivedCategory.map (G.mapDerivedCategoryFactors.hom.app K) ≫
        (F.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex _).obj K)) ≫
          DerivedCategory.Q.map ((adj.mapHomologicalComplex _).counit.app K) :=
  Adjunction.localization_counit_app ..

/-- If the counit of an adjunction between exact functors is an isomorphism, then also the counit of
the adjunction between the derived categories. -/
instance isIso_counit_mapDerivedCategory (adj : F ⊣ G) [IsIso adj.counit] :
    IsIso adj.mapDerivedCategory.counit := by
  have h (K : CochainComplex B ℤ) :
      IsIso (adj.mapDerivedCategory.counit.app (DerivedCategory.Q.obj K)) := by
    have : ∀ i, IsIso (((adj.mapHomologicalComplex (.up ℤ)).counit.app K).f i) := fun i => by
      rw [adj.mapHomologicalComplex_counit_app_f]
      infer_instance
    have : IsIso ((adj.mapHomologicalComplex (.up ℤ)).counit.app K) :=
      HomologicalComplex.Hom.isIso_of_components _
    rw [adj.mapDerivedCategory_counit_app]
    infer_instance
  refine (NatTrans.isIso_iff_isIso_app _).2 fun X => ?_
  let e := DerivedCategory.Q.objObjPreimageIso X
  exact (NatTrans.isIso_app_iff_of_iso _ e).1 (h _)

/-- If the unit of an adjunction between exact functors is an isomorphism, then also the unit of the
adjunction between the derived categories. -/
instance isIso_unit_mapDerivedCategory (adj : F ⊣ G) [IsIso adj.unit] :
    IsIso adj.mapDerivedCategory.unit := by
  have h (K : CochainComplex A ℤ) :
      IsIso (adj.mapDerivedCategory.unit.app (DerivedCategory.Q.obj K)) := by
    have : ∀ i, IsIso (((adj.mapHomologicalComplex (.up ℤ)).unit.app K).f i) := fun i => by
      rw [adj.mapHomologicalComplex_unit_app_f]
      infer_instance
    have : IsIso ((adj.mapHomologicalComplex (.up ℤ)).unit.app K) :=
      HomologicalComplex.Hom.isIso_of_components _
    rw [adj.mapDerivedCategory_unit_app]
    infer_instance
  refine (NatTrans.isIso_iff_isIso_app _).2 fun X => ?_
  let e := DerivedCategory.Q.objObjPreimageIso X
  exact (NatTrans.isIso_app_iff_of_iso _ e).1 (h _)

/-- An isomorphism between exact functors gives an isomorphism between the functors on the derived
categories. -/
noncomputable def NatIso.mapDerivedCategory {F' : A ⥤ B} [F'.Additive] [PreservesFiniteLimits F']
    [PreservesFiniteColimits F'] (e : F ≅ F') : F.mapDerivedCategory ≅ F'.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    _ _ _ _ (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e _) DerivedCategory.Q)

@[simp]
theorem NatIso.mapDerivedCategory_hom {F' : A ⥤ B} [F'.Additive] [PreservesFiniteLimits F']
    [PreservesFiniteColimits F'] (e : F ≅ F') :
    (NatIso.mapDerivedCategory e).hom = NatTrans.mapDerivedCategory e.hom := rfl

@[simp]
theorem NatIso.mapDerivedCategory_inv {F' : A ⥤ B} [F'.Additive] [PreservesFiniteLimits F']
    [PreservesFiniteColimits F'] (e : F ≅ F') :
    (NatIso.mapDerivedCategory e).inv = NatTrans.mapDerivedCategory e.inv := rfl

end Derived

/-! ### The adjoints of the evaluation of diagrams -/

section Evaluation

variable {J : Type*} [Category* J] {A : Type*} [Category* A] [Abelian A]

section Exact

variable [∀ s t : J, Finite (s ⟶ t)] (c : J)

instance : (evaluationRightAdjoint A c).Additive :=
  (evaluationAdjunctionLeft A c).right_adjoint_additive

instance : (evaluationLeftAdjoint A c).Additive :=
  (evaluationAdjunctionRight A c).left_adjoint_additive

instance : PreservesFiniteLimits (evaluationRightAdjoint A c) :=
  have := (evaluationAdjunctionLeft A c).rightAdjoint_preservesLimits
  inferInstance

instance : PreservesFiniteColimits (evaluationLeftAdjoint A c) :=
  have := (evaluationAdjunctionRight A c).leftAdjoint_preservesColimits
  inferInstance

instance : PreservesFiniteColimits (evaluationRightAdjoint A c) := by
  have h1 := ((Functor.preservesFiniteLimits_tfae (evaluationRightAdjoint A c)).out 4 1
    rfl rfl).1 inferInstance
  refine ((Functor.preservesFiniteColimits_tfae (evaluationRightAdjoint A c)).out 1 4 rfl rfl).1
    fun S hS => ⟨(h1 S hS).1, (NatTrans.epi_iff_epi_app _).2 fun t => ?_⟩
  have := hS.epi_g
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := A)
  have h2 : Epi (Limits.Pi.map fun _ => S.g : (∏ᶜ fun _ : t ⟶ c => S.X₂) ⟶ ∏ᶜ fun _ => S.X₃) :=
    inferInstance
  exact h2

instance : PreservesFiniteLimits (evaluationLeftAdjoint A c) := by
  have h1 := ((Functor.preservesFiniteColimits_tfae (evaluationLeftAdjoint A c)).out 4 1
    rfl rfl).1 inferInstance
  refine ((Functor.preservesFiniteLimits_tfae (evaluationLeftAdjoint A c)).out 1 4 rfl rfl).1
    fun S hS => ⟨(h1 S hS).1, (NatTrans.mono_iff_mono_app _).2 fun t => ?_⟩
  have := hS.mono_f
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := A)
  have h2 : Mono (Limits.Sigma.map fun _ => S.f : (∐ fun _ : c ⟶ t => S.X₁) ⟶ ∐ fun _ => S.X₂) :=
    inferInstance
  exact h2

end Exact

variable [Quiver.IsThin J] (c : J)

instance : IsIso (evaluationAdjunctionLeft A c).counit := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun V => ?_
  let : Unique (c ⟶ c) := ⟨⟨𝟙 c⟩, fun _ => Subsingleton.elim _ _⟩
  rw [evaluationAdjunctionLeft_counit_app]
  exact (productUniqueIso fun _ : c ⟶ c => V).isIso_hom

instance : IsIso (evaluationAdjunctionRight A c).unit := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun V => ?_
  let : Unique (c ⟶ c) := ⟨⟨𝟙 c⟩, fun _ => Subsingleton.elim _ _⟩
  rw [evaluationAdjunctionRight_unit_app]
  exact (coproductUniqueIso fun _ : c ⟶ c => V).isIso_inv

end Evaluation

end CategoryTheory
