/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.DerivedAdjunction
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.UpperLower.Basic

/-!
# Complexes of diagrams on a partially ordered set

Let `N` be a finite partially ordered set and `A` an abelian category. We look at the derived
category of the category of diagrams `N ⥤ A`. For `J : N` the evaluation at `J` has a left adjoint
`evaluationLeftAdjoint A J`. It maps `W` to the diagram with the value `W` at the `I ≥ J` and `0` at
the other `I`; this is the diagram *induced* from `J` by `W`. The right adjoint
`evaluationRightAdjoint A J` maps `W` to the diagram with the value `W` at the `I ≤ J` and `0` at
the other `I`; this is the diagram *coinduced* from `J` by `W`.

Every complex of diagrams `X` is obtained by finitely many distinguished triangles from the
complexes that are induced from the `J : N` by the values `X(I)`. So a triangulated subcategory that
contains these contains `X`. The complexes need not be bounded.

## Main definitions

* `CategoryTheory.derivedEvaluation A J`: the functor `X ↦ X(J)` between the derived categories.
* `CategoryTheory.derivedEvaluationInduced`: the values of an induced complex.
* `CategoryTheory.Functor.onDiagrams N c`: the functor `c` applied to the values of diagrams.

## Main results

* `CategoryTheory.isZero_of_derivedEvaluation`, `CategoryTheory.isIso_of_derivedEvaluation`: zero
  objects and isomorphisms can be tested on the values.
* `CategoryTheory.ObjectProperty.prop_of_induced`: dévissage for complexes of diagrams.
* `CategoryTheory.isIso_evaluationAdjunctionLeft_unit_app`: a criterion for coinduced diagrams.
* `CategoryTheory.Functor.onDiagramsInducedIso`: exact functors commute with the formation of
  induced diagrams.
-/

open CategoryTheory Limits Pretriangulated ZeroObject

universe w₁ w₂

namespace CategoryTheory

/-! ### Complexes and exact functors -/

section Termwise

variable {A : Type*} [Category* A] [Abelian A] {B : Type*} [Category* B] [Abelian B]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
  {F G : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- A natural transformation between exact functors that is an isomorphism at all terms of a complex
gives an isomorphism in the derived category. -/
theorem NatTrans.isIso_mapDerivedCategory_app_Q_obj (τ : F ⟶ G) (K : CochainComplex A ℤ)
    (h : ∀ i, IsIso (τ.app (K.X i))) :
    IsIso (τ.mapDerivedCategory.app (DerivedCategory.Q.obj K)) := by
  have h1 (i : ℤ) : IsIso (((τ.mapHomologicalComplex (.up ℤ)).app K).f i) := h i
  have h2 : IsIso ((τ.mapHomologicalComplex (.up ℤ)).app K) :=
    HomologicalComplex.Hom.isIso_of_components _
  rw [τ.mapDerivedCategory_app_Q_obj]
  infer_instance

/-- If an exact functor maps all terms of a complex to zero, then it maps the complex to zero. -/
theorem Functor.isZero_mapDerivedCategory_obj_Q_obj (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K : CochainComplex A ℤ)
    (h : ∀ i, IsZero (F.obj (K.X i))) :
    IsZero (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) := by
  have h1 : IsZero ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
    rw [IsZero.iff_id_eq_zero]
    ext i
    exact (h i).eq_of_src _ _
  exact (DerivedCategory.Q.map_isZero h1).of_iso (F.mapDerivedCategoryFactors.app K)

end Termwise

/-! ### The values of a complex of diagrams -/

section Evaluation

variable {N : Type*} [Category* N] {A : Type*} [Category* A] [Abelian A]
  [HasDerivedCategory.{w₁} (N ⥤ A)] [HasDerivedCategory.{w₂} A]

variable (A) in
/-- The value at `J` of a complex of diagrams, as a functor between the derived categories. -/
noncomputable abbrev derivedEvaluation (J : N) : DerivedCategory (N ⥤ A) ⥤ DerivedCategory A :=
  ((evaluation N A).obj J).mapDerivedCategory

/-- A complex of diagrams is zero in the derived category if its values at all `J` are zero. -/
theorem isZero_of_derivedEvaluation {X : DerivedCategory (N ⥤ A)}
    (h : ∀ J, IsZero ((derivedEvaluation A J).obj X)) : IsZero X := by
  let K := DerivedCategory.Q.objPreimage X
  let e : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  refine IsZero.of_iso ?_ e.symm
  have hK : QuasiIso (0 : K ⟶ 0) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro J
    have h1 : IsZero (DerivedCategory.Q.obj
        ((((evaluation N A).obj J).mapHomologicalComplex (.up ℤ)).obj K)) :=
      (h J).of_iso ((((evaluation N A).obj J).mapDerivedCategoryFactors.app K).symm ≪≫
        (derivedEvaluation A J).mapIso e)
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    have h2 := DerivedCategory.Q.map_isZero
      ((((evaluation N A).obj J).mapHomologicalComplex (.up ℤ)).map_isZero
        (isZero_zero (CochainComplex (N ⥤ A) ℤ)))
    exact h1.isIso h2 _
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := (0 : K ⟶ 0))).2 hK
  exact (DerivedCategory.Q.map_isZero (isZero_zero _)).of_iso
    (asIso (DerivedCategory.Q.map (0 : K ⟶ 0)))

/-- A morphism in the derived category of diagrams is an isomorphism if it is an isomorphism at
every `J`. -/
theorem isIso_of_derivedEvaluation {X Y : DerivedCategory (N ⥤ A)} (f : X ⟶ Y)
    (h : ∀ J, IsIso ((derivedEvaluation A J).map f)) : IsIso f := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_derivedEvaluation fun J => ?_)
  exact (Triangle.isZero₃_iff_isIso₁ _ ((derivedEvaluation A J).map_distinguished _ hT)).2 (h J)

end Evaluation

/-! ### Diagrams on a partially ordered set -/

section Poset

variable {N : Type*} [PartialOrder N] {A : Type*} [Category* A] [Abelian A]

variable (A) in
/-- For `J ≤ I` the map from `W` to the value at `I` of the diagram that is induced from `J` by
`W`. -/
noncomputable def toEvaluationLeftAdjoint {J I : N} (h : J ≤ I) :
    𝟭 A ⟶ evaluationLeftAdjoint A J ⋙ (evaluation N A).obj I where
  app W := Sigma.ι (fun _ : J ⟶ I => W) (homOfLE h)
  naturality _ W f := (Sigma.ι_comp_desc (fun g : J ⟶ I => f ≫ Sigma.ι (fun _ => W) g) _).symm

instance {J I : N} (h : J ≤ I) : IsIso (toEvaluationLeftAdjoint A h) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun V => ?_
  let : Unique (J ⟶ I) := ⟨⟨homOfLE h⟩, fun _ => Subsingleton.elim _ _⟩
  have h1 : (coproductUniqueIso fun _ : J ⟶ I => V).inv = (toEvaluationLeftAdjoint A h).app V :=
    coproductUniqueIso_inv _
  exact h1 ▸ Iso.isIso_inv _

/-- The value at `I` of the diagram that is induced from `J` is zero if not `J ≤ I`. -/
theorem isZero_evaluationLeftAdjoint_obj_obj {J I : N} (h : ¬ J ≤ I) (V : A) :
    IsZero (((evaluationLeftAdjoint A J).obj V).obj I) := by
  have : IsEmpty (J ⟶ I) := ⟨fun f => h (leOfHom f)⟩
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ fun f => isEmptyElim f

/-- Let `Y` be a diagram such that `Y(J) ⟶ Y(I)` is an isomorphism for `J ≤ I`, and `Y(J) = 0` for
the other `J`. Then `Y` is coinduced from `I`, that is, the unit of the adjunction is an isomorphism
at `Y`. -/
theorem isIso_evaluationAdjunctionLeft_unit_app {I : N} {Y : N ⥤ A}
    (h : ∀ J (hJ : J ≤ I), IsIso (Y.map (homOfLE hJ))) (h' : ∀ J, ¬ J ≤ I → IsZero (Y.obj J)) :
    IsIso ((evaluationAdjunctionLeft A I).unit.app Y) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun J => ?_
  by_cases hJ : J ≤ I
  · let : Unique (J ⟶ I) := ⟨⟨homOfLE hJ⟩, fun _ => Subsingleton.elim _ _⟩
    let e : (∏ᶜ fun _ : J ⟶ I => Y.obj I) ≅ Y.obj I := productUniqueIso _
    have h1 : ((evaluationAdjunctionLeft A I).unit.app Y).app J ≫ e.hom = Y.map (homOfLE hJ) := by
      rw [evaluationAdjunctionLeft_unit_app_app]
      exact limit.lift_π _ _
    have h2 := h J hJ
    rw [← h1] at h2
    have h3 : IsIso e.hom := e.isIso_hom
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ e.hom h3 h2
  · have : IsEmpty (J ⟶ I) := ⟨fun f => hJ (leOfHom f)⟩
    refine (h' J hJ).isIso ?_ _
    rw [IsZero.iff_id_eq_zero]
    exact Pi.hom_ext _ _ fun f => isEmptyElim f

section Derived

variable [HasDerivedCategory.{w₁} (N ⥤ A)] [HasDerivedCategory.{w₂} A]

/-- The value at `I` of the diagram that is induced from `J` by a complex `V` is `V` if `J ≤ I`. -/
noncomputable def derivedEvaluationInduced {J I : N} (h : J ≤ I) (V : DerivedCategory A) :
    V ≅ (derivedEvaluation A I).obj ((evaluationLeftAdjoint A J).mapDerivedCategory.obj V) :=
  (Functor.mapDerivedCategoryIdIso A).symm.app V ≪≫
    (NatIso.mapDerivedCategory (asIso (toEvaluationLeftAdjoint A h))).app V ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm.app V

/-- The value at `I` of the diagram that is induced from `J` by a complex is zero if not
`J ≤ I`. -/
theorem isZero_derivedEvaluation_induced {J I : N} (h : ¬ J ≤ I) (V : DerivedCategory A) : IsZero
    ((derivedEvaluation A I).obj ((evaluationLeftAdjoint A J).mapDerivedCategory.obj V)) := by
  let e : DerivedCategory.Q.obj _ ≅ V := DerivedCategory.Q.objObjPreimageIso V
  refine IsZero.of_iso ?_ ((Functor.mapDerivedCategoryCompIso _ _).app V ≪≫
    (evaluationLeftAdjoint A J ⋙ (evaluation N A).obj I).mapDerivedCategory.mapIso e.symm)
  exact Functor.isZero_mapDerivedCategory_obj_Q_obj _ _ fun i =>
    isZero_evaluationLeftAdjoint_obj_obj h _

/-- **Dévissage for complexes of diagrams.** Let `P` be a triangulated subcategory of the derived
category of diagrams on a finite partially ordered set, closed under isomorphisms. If `P` contains
the diagrams that are induced by the values `X(I)` of `X`, from all `J`, then `P` contains `X`. -/
theorem ObjectProperty.prop_of_induced [Finite N] (P : ObjectProperty (DerivedCategory (N ⥤ A)))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] {X : DerivedCategory (N ⥤ A)}
    (hX : ∀ J I, P ((evaluationLeftAdjoint A J).mapDerivedCategory.obj
      ((derivedEvaluation A I).obj X))) : P X := by
  suffices ∀ (n : ℕ) (U : Set N) (X : DerivedCategory (N ⥤ A)), U.ncard = n → IsUpperSet U →
      (∀ I ∉ U, IsZero ((derivedEvaluation A I).obj X)) →
      (∀ J I, P ((evaluationLeftAdjoint A J).mapDerivedCategory.obj
        ((derivedEvaluation A I).obj X))) → P X from
    this _ Set.univ X rfl isUpperSet_univ (fun I hI => absurd (Set.mem_univ I) hI) hX
  intro n
  induction n with
  | zero =>
    intro U X hU _ h0 _
    obtain rfl := (Set.ncard_eq_zero).1 hU
    exact P.prop_of_isZero (isZero_of_derivedEvaluation fun I => h0 I (Set.notMem_empty I))
  | succ n ih =>
    intro U X hU hU' h0 hX
    have hne : U.Nonempty := (Set.ncard_pos).1 (hU ▸ n.succ_pos)
    obtain ⟨J, hJ⟩ := U.toFinite.exists_minimal hne
    let L (J : N) := (evaluationLeftAdjoint A J).mapDerivedCategory
    let adj := (evaluationAdjunctionRight A J).mapDerivedCategory
    -- the cone of `J_! X(J) ⟶ X`
    obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle (adj.counit.app X)
    have hT' (I : N) := (derivedEvaluation A I).map_distinguished _ hT
    refine P.ext_of_isTriangulatedClosed₂ _ hT (hX J J) (ih (U \ {J}) Z ?_ ?_ (fun I hI => ?_) ?_)
    · rw [Set.ncard_sdiff_singleton_of_mem hJ.1, hU, Nat.add_sub_cancel]
    · intro I I' hI hIU
      refine ⟨hU' hI hIU.1, fun h' => hIU.2 ?_⟩
      exact le_antisymm (hI.trans_eq h') (hJ.2 hIU.1 (hI.trans_eq h'))
    · refine (Triangle.isZero₃_iff_isIso₁ _ (hT' I)).2 ?_
      by_cases hIJ : I = J
      · subst hIJ
        have h1 := adj.right_triangle_components X
        have h2 : IsIso (adj.unit.app ((derivedEvaluation A I).obj X)) := inferInstance
        have h3 : IsIso ((derivedEvaluation A I).map (adj.counit.app X)) := by
          rw [IsIso.eq_inv_of_hom_inv_id h1]
          infer_instance
        exact h3
      · have hI' : I ∉ U := fun h => hI ⟨h, hIJ⟩
        exact (isZero_derivedEvaluation_induced (fun h => hI' (hU' h hJ.1)) _).isIso (h0 I hI') _
    · intro J' I
      refine P.ext_of_isTriangulatedClosed₃ _ ((L J').map_distinguished _ (hT' I)) ?_ (hX J' I)
      by_cases hJI : J ≤ I
      · exact P.prop_of_iso ((L J').mapIso (derivedEvaluationInduced hJI _)) (hX J' J)
      · exact P.prop_of_isZero ((L J').map_isZero (isZero_derivedEvaluation_induced hJI _))

end Derived

end Poset

/-! ### Functors applied to the values of diagrams -/

section Diagrams

variable {N : Type*} [Category* N] {V : Type*} [Category* V] {X : Type*} [Category* X]

variable (N) in
/-- The functor `M ↦ (J ↦ c (M J))` on diagrams. -/
abbrev Functor.onDiagrams (c : V ⥤ X) : (N ⥤ V) ⥤ N ⥤ X := (Functor.whiskeringRight N V X).obj c

instance {R : Type*} [Ring R] [Preadditive V] [Preadditive X] [Linear R V] [Linear R X] (c : V ⥤ X)
    [c.Linear R] : (c.onDiagrams N).Linear R where
  map_smul f r := by ext; simp

instance [HasFiniteLimits V] (c : V ⥤ X) [PreservesFiniteLimits c] :
    PreservesFiniteLimits (c.onDiagrams N) where
  preservesFiniteLimits _ _ _ := inferInstance

instance [HasFiniteColimits V] (c : V ⥤ X) [PreservesFiniteColimits c] :
    PreservesFiniteColimits (c.onDiagrams N) where
  preservesFiniteColimits K _ _ := ⟨fun {F} => ⟨fun {s} hs => ⟨by
    refine evaluationJointlyReflectsColimits _ fun J => ?_
    change IsColimit (((evaluation N V).obj J ⋙ c).mapCocone s)
    exact isColimitOfPreserves _ hs⟩⟩⟩

variable [Abelian V] [Abelian X] (c : V ⥤ X) [PreservesFiniteColimits c]

variable [∀ J I : N, Finite (J ⟶ I)]

omit [Abelian V] [Abelian X] [PreservesFiniteColimits c] [∀ J I : N, Finite (J ⟶ I)] in
private theorem desc_comp_sigmaComparison {T T' : Type*} {W W' : V} [HasCoproduct fun _ : T => W]
    [HasCoproduct fun _ : T' => W'] [HasCoproduct fun _ : T => c.obj W]
    [HasCoproduct fun _ : T' => c.obj W'] (φ : W ⟶ W') (q : T → T') :
    (Sigma.desc fun t => c.map φ ≫ Sigma.ι (fun _ : T' => c.obj W') (q t)) ≫
        sigmaComparison c (fun _ : T' => W') =
      sigmaComparison c (fun _ : T => W) ≫
        c.map (Sigma.desc fun t => φ ≫ Sigma.ι (fun _ : T' => W') (q t)) := by
  refine Sigma.hom_ext _ _ fun t => ?_
  simp

/-- A functor that preserves finite colimits commutes with the formation of induced diagrams. -/
noncomputable def Functor.onDiagramsInducedIso (J : N) :
    c ⋙ evaluationLeftAdjoint X J ≅ evaluationLeftAdjoint V J ⋙ c.onDiagrams N :=
  NatIso.ofComponents (fun W => NatIso.ofComponents
    (fun I => @asIso _ _ _ _ (sigmaComparison c fun _ : J ⟶ I => W)
      (inferInstanceAs (IsIso (sigmaComparison c fun _ : J ⟶ I => W))))
    (fun {I I'} f => by
      have h := desc_comp_sigmaComparison c (𝟙 W) fun g : J ⟶ I => g ≫ f
      simp only [Functor.map_id, Category.id_comp] at h
      exact h))
    (fun {W W'} φ => NatTrans.ext (funext fun I =>
      desc_comp_sigmaComparison c φ fun g : J ⟶ I => g))

end Diagrams

end CategoryTheory
