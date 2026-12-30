/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
import Mathlib.CategoryTheory.Triangulated.Opposite.Subcategory
import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.UpperLower.Basic

/-!
# Comparison of morphisms by dévissage

Let `τ : F ⟶ F'` be a natural transformation between two homological functors on a triangulated
category `C`. The objects `X` such that `τ` is an isomorphism at all shifts of `X` form a
triangulated subcategory, by the five lemma. So it is enough to test `τ` on pieces from which `X` is
obtained by finitely many distinguished triangles.

We use this for a triangulated functor `G : C ⥤ D`, in both variables of the groups of morphisms.
For a morphism `ε : Z ⟶ G.obj X` we have the maps `Hom (X, Y⟦n⟧) → Hom (Z, (G Y)⟦n⟧)`,
`α ↦ ε ≫ G α`, natural in `Y`, and for a morphism `ε : G.obj Y ⟶ Z` the maps
`Hom (X, Y⟦n⟧) → Hom (G X, Z⟦n⟧)`, `α ↦ G α ≫ ε⟦n⟧`, natural in `X`. For `ε = 𝟙` both are the action
of `G` on morphisms.

## Main definitions

* `CategoryTheory.NatTrans.shiftIsoLocus`: the objects at which `τ` is an isomorphism, with all
  their shifts.
* `CategoryTheory.Functor.bijectiveOnTargets`: the `Y` such that `α ↦ ε ≫ G α` is bijective on
  `Hom (X, Y⟦n⟧)` for all `n`.
* `CategoryTheory.Functor.bijectiveOnSources`: the `X` such that `α ↦ G α ≫ ε⟦n⟧` is bijective on
  `Hom (X, Y⟦n⟧)` for all `n`.

## Main results

* These three classes are triangulated subcategories, closed under isomorphisms (instances).
* `CategoryTheory.Adjunction.bijectiveOnTargets_obj`,
  `CategoryTheory.Adjunction.bijectiveOnSources_obj`: objects in the two classes that come from a
  fully faithful adjoint of `G`.
* `CategoryTheory.ObjectProperty.prop_of_filtration`: a triangulated subcategory that contains the
  pieces of a filtration indexed by a finite partially ordered set contains the complete object.
-/

open CategoryTheory Limits Pretriangulated ZeroObject

universe w w' v v' u u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-! ### Natural transformations between homological functors -/

section Homological

variable {A : Type*} [Category* A] {F F' : C ⥤ A}

variable [HasShift C ℤ]

/-- The class of the objects `X` such that the natural transformation `τ` is an isomorphism at all
shifts `X⟦n⟧`, `n : ℤ`. -/
def NatTrans.shiftIsoLocus (τ : F ⟶ F') : ObjectProperty C := fun X => ∀ n : ℤ, IsIso (τ.app (X⟦n⟧))

private theorem tautological_homologySequenceδ (H : C ⥤ A) (T : Triangle C) (n : ℤ) :
    (letI := Functor.ShiftSequence.tautological H ℤ; H.homologySequenceδ T n (n + 1) rfl) =
      H.map (T.mor₃⟦n⟧' ≫ (shiftFunctorAdd' C 1 n (n + 1) (add_comm 1 n)).inv.app T.obj₁) := by
  rw [H.map_comp]
  exact congrArg (H.map (T.mor₃⟦n⟧') ≫ ·) (Category.id_comp _)

variable (τ : F ⟶ F')

instance : τ.shiftIsoLocus.IsClosedUnderIsomorphisms where
  of_iso e h n := (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctor C n).mapIso e)).1 (h n)

instance : τ.shiftIsoLocus.IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun X h n =>
    (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorAdd C a n).app X)).1 (h (a + n))⟩

variable [Abelian A] [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [F.IsHomological] [F'.IsHomological]

/-- **Dévissage for a natural transformation** `τ` between two homological functors: the objects `X`
such that `τ` is an isomorphism at all shifts of `X` form a triangulated subcategory. If two objects
of a distinguished triangle are in the class, then also the third. -/
instance : τ.shiftIsoLocus.IsTriangulated where
  exists_zero := by
    refine ⟨0, isZero_zero C, fun n => ?_⟩
    have h : IsZero ((0 : C)⟦n⟧) := (shiftFunctor C n).map_isZero (isZero_zero C)
    exact (F.map_isZero h).isIso (F'.map_isZero h) _
  toIsTriangulatedClosed₂ := by
    have : τ.shiftIsoLocus.IsTriangulatedClosed₃ := .mk' fun T hT h₁ h₂ n => by
      let := Functor.ShiftSequence.tautological F ℤ
      let := Functor.ShiftSequence.tautological F' ℤ
      have hδ : F.homologySequenceδ T n (n + 1) rfl ≫ τ.app (T.obj₁⟦n + 1⟧) =
          τ.app (T.obj₃⟦n⟧) ≫ F'.homologySequenceδ T n (n + 1) rfl := by
        refine (congrArg (· ≫ τ.app _) (tautological_homologySequenceδ F T n)).trans ?_
        refine Eq.trans ?_ (congrArg (τ.app _ ≫ ·) (tautological_homologySequenceδ F' T n)).symm
        exact τ.naturality _
      let φ : F.homologySequenceComposableArrows₅ T n (n + 1) rfl ⟶
          F'.homologySequenceComposableArrows₅ T n (n + 1) rfl :=
        ComposableArrows.homMk₅ (τ.app (T.obj₁⟦n⟧)) (τ.app (T.obj₂⟦n⟧)) (τ.app (T.obj₃⟦n⟧))
          (τ.app (T.obj₁⟦n + 1⟧)) (τ.app (T.obj₂⟦n + 1⟧)) (τ.app (T.obj₃⟦n + 1⟧))
          (τ.naturality _) (τ.naturality _) hδ (τ.naturality _) (τ.naturality _)
      have h₁' : Epi (τ.app (T.obj₁⟦n⟧)) := have := h₁ n; inferInstance
      have h₂' : Mono (τ.app (T.obj₂⟦n + 1⟧)) := have := h₂ (n + 1); inferInstance
      exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono' (n := 5) (k := 0) (by lia)
        (F.homologySequenceComposableArrows₅_exact T hT n (n + 1) rfl)
        (F'.homologySequenceComposableArrows₅_exact T hT n (n + 1) rfl) φ 0 1 2 3 4 rfl rfl rfl rfl
        rfl h₁' (h₂ n) (h₁ (n + 1)) h₂'
    exact .of_isTriangulatedClosed₃

end Homological

/-! ### Maps between groups of morphisms given by a functor -/

section Adjunction

/-- Let `L` be left adjoint to `R`, and let the counit `L R V → V` be an isomorphism for all `V`.
Then `L` is bijective on the morphisms to an object that is isomorphic to some `R V`. -/
theorem Adjunction.bijective_map_of_isIso_counit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [IsIso adj.counit] (X : C) {W : C} {V : D} (e : W ≅ R.obj V) :
    Function.Bijective fun f : X ⟶ W => L.map f := by
  let t : L.obj W ≅ V := L.mapIso e ≪≫ asIso (adj.counit.app V)
  have h : t.homToEquiv ∘ (fun f : X ⟶ W => L.map f) =
      (adj.homEquiv X V).symm ∘ e.homToEquiv := by
    ext f
    simp [t, Adjunction.homEquiv_counit]
  rw [← (Equiv.bijective t.homToEquiv).of_comp_iff', h]
  exact (Equiv.bijective _).comp (Equiv.bijective _)

/-- Let `L` be left adjoint to `R`, and let the unit `V → R L V` be an isomorphism for all `V`.
Then `R` is bijective on the morphisms from an object that is isomorphic to some `L V`. -/
theorem Adjunction.bijective_map_of_isIso_unit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [IsIso adj.unit] (Y : D) {W : D} {V : C} (e : L.obj V ≅ W) :
    Function.Bijective fun f : W ⟶ Y => R.map f := by
  let t : V ≅ R.obj W := asIso (adj.unit.app V) ≪≫ R.mapIso e
  have h : t.symm.homFromEquiv ∘ (fun f : W ⟶ Y => R.map f) =
      adj.homEquiv V Y ∘ e.symm.homFromEquiv := by
    ext f
    simp [t, Adjunction.homEquiv_unit]
  rw [← (Equiv.bijective t.symm.homFromEquiv).of_comp_iff', h]
  exact (Equiv.bijective _).comp (Equiv.bijective _)

end Adjunction

section Shift

variable [HasShift C ℤ] [HasShift D ℤ] (G : C ⥤ D) [G.CommShift ℤ]

/-- Let `ε : Z ⟶ G.obj X` be a morphism. The class of the objects `Y` such that the map
`Hom (X, Y⟦n⟧) → Hom (Z, (G Y)⟦n⟧)`, `α ↦ ε ≫ G α`, is bijective for all `n : ℤ`. -/
def Functor.bijectiveOnTargets {X : C} {Z : D} (ε : Z ⟶ G.obj X) : ObjectProperty C := fun Y =>
  ∀ n : ℤ, Function.Bijective fun α : ShiftedHom X Y n => ε ≫ α.map G

/-- Let `ε : G.obj Y ⟶ Z` be a morphism. The class of the objects `X` such that the map
`Hom (X, Y⟦n⟧) → Hom (G X, Z⟦n⟧)`, `α ↦ G α ≫ ε⟦n⟧`, is bijective for all `n : ℤ`. -/
def Functor.bijectiveOnSources {Y : C} {Z : D} (ε : G.obj Y ⟶ Z) : ObjectProperty C := fun X =>
  ∀ n : ℤ, Function.Bijective fun α : ShiftedHom X Y n => α.map G ≫ ε⟦n⟧'

variable {G} {X Y : C}

theorem Functor.bijectiveOnTargets_id_iff : G.bijectiveOnTargets (𝟙 (G.obj X)) Y ↔
    ∀ n : ℤ, Function.Bijective fun α : ShiftedHom X Y n => α.map G := by
  simp only [bijectiveOnTargets, Category.id_comp]

theorem Functor.bijectiveOnSources_id_iff : G.bijectiveOnSources (𝟙 (G.obj Y)) X ↔
    ∀ n : ℤ, Function.Bijective fun α : ShiftedHom X Y n => α.map G := by
  simp only [bijectiveOnSources, Functor.map_id, Category.comp_id]

/-- If the counit of an adjunction `G ⊣ R` is an isomorphism, then the map
`Hom (X, (R V)⟦n⟧) → Hom (G X, (G R V)⟦n⟧)` is bijective for all `X`, `V` and `n`. -/
theorem Adjunction.bijectiveOnTargets_obj {R : D ⥤ C} [R.CommShift ℤ] (adj : G ⊣ R)
    [IsIso adj.counit] (X : C) (V : D) : G.bijectiveOnTargets (𝟙 (G.obj X)) (R.obj V) :=
  Functor.bijectiveOnTargets_id_iff.2 fun n =>
    (Equiv.bijective ((G.commShiftIso n).app (R.obj V)).homToEquiv).comp
      (adj.bijective_map_of_isIso_counit X ((R.commShiftIso n).app V).symm)

/-- If the unit of an adjunction `L ⊣ G` is an isomorphism, then the map
`Hom (L V, Y⟦n⟧) → Hom (G L V, (G Y)⟦n⟧)` is bijective for all `V`, `Y` and `n`. -/
theorem Adjunction.bijectiveOnSources_obj {L : D ⥤ C} (adj : L ⊣ G) [IsIso adj.unit] (V : D)
    (Y : C) : G.bijectiveOnSources (𝟙 (G.obj Y)) (L.obj V) :=
  Functor.bijectiveOnSources_id_iff.2 fun n =>
    (Equiv.bijective ((G.commShiftIso n).app Y).homToEquiv).comp
      (adj.bijective_map_of_isIso_unit (Y⟦n⟧) (Iso.refl _))

end Shift

section Triangulated

variable [HasZeroObject C] [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {G : C ⥤ D} [G.CommShift ℤ]
  [G.IsTriangulated]

private instance (H : C ⥤ AddCommGrpCat.{w}) [H.IsHomological] :
    (H ⋙ AddCommGrpCat.uliftFunctor.{w', w}).IsHomological where
  exact T hT := (H.map_distinguished_exact T hT).map AddCommGrpCat.uliftFunctor.{w', w}

/-- The natural transformation `α ↦ ε ≫ G α` between homological functors. -/
private def targetTransformation {X : C} {Z : D} (ε : Z ⟶ G.obj X) :
    preadditiveCoyoneda.obj (.op X) ⋙ AddCommGrpCat.uliftFunctor.{v', v} ⟶
      (G ⋙ preadditiveCoyoneda.obj (.op Z)) ⋙ AddCommGrpCat.uliftFunctor.{v, v'} where
  app Y := AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    (AddMonoidHom.comp
      { toFun (α : X ⟶ Y) := ε ≫ G.map α
        map_zero' := by simp
        map_add' _ _ := by simp } AddEquiv.ulift.toAddMonoidHom))
  naturality Y Y' f := by
    have h (α : X ⟶ Y) : ε ≫ G.map (α ≫ f) = (ε ≫ G.map α) ≫ G.map f := by simp
    ext ⟨α⟩
    exact congrArg ULift.up (h α)

private theorem isIso_targetTransformation_app_iff {X : C} {Z : D} (ε : Z ⟶ G.obj X) (Y : C) :
    IsIso ((targetTransformation ε).app Y) ↔
      Function.Bijective fun α : X ⟶ Y => ε ≫ G.map α := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact (ULift.up_bijective.of_comp_iff' _).trans (Function.Bijective.of_comp_iff
    (fun α : X ⟶ Y => ε ≫ G.map α) (g := (ULift.down : ULift.{v', v} (X ⟶ Y) → (X ⟶ Y)))
    ULift.down_bijective)

private theorem bijectiveOnTargets_eq {X : C} {Z : D} (ε : Z ⟶ G.obj X) :
    G.bijectiveOnTargets ε = (targetTransformation ε).shiftIsoLocus := by
  ext Y
  refine forall_congr' fun n => Iff.trans ?_ (isIso_targetTransformation_app_iff ε _).symm
  have h : (fun α : ShiftedHom X Y n => ε ≫ α.map G) =
      ((G.commShiftIso n).app Y).homToEquiv ∘ fun α : X ⟶ Y⟦n⟧ => ε ≫ G.map α := by
    ext α
    simp [ShiftedHom.map]
  rw [h]
  exact (Equiv.bijective _).of_comp_iff' _

instance {X : C} {Z : D} (ε : Z ⟶ G.obj X) :
    (G.bijectiveOnTargets ε).IsClosedUnderIsomorphisms := by
  rw [bijectiveOnTargets_eq]
  infer_instance

/-- **Dévissage in the second variable.** The objects `Y` such that `α ↦ ε ≫ G α` is bijective on
`Hom (X, Y⟦n⟧)` for all `n` form a triangulated subcategory. -/
instance {X : C} {Z : D} (ε : Z ⟶ G.obj X) : (G.bijectiveOnTargets ε).IsTriangulated := by
  rw [bijectiveOnTargets_eq]
  infer_instance

open Pretriangulated.Opposite

/-- The natural transformation `α ↦ G α ≫ ε` between homological functors. -/
private def sourceTransformation {Y : C} {Z : D} (ε : G.obj Y ⟶ Z) :
    preadditiveYoneda.obj Y ⋙ AddCommGrpCat.uliftFunctor.{v', v} ⟶
      (G.op ⋙ preadditiveYoneda.obj Z) ⋙ AddCommGrpCat.uliftFunctor.{v, v'} where
  app X := AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    (AddMonoidHom.comp
      { toFun (α : X.unop ⟶ Y) := G.map α ≫ ε
        map_zero' := by simp
        map_add' _ _ := by simp } AddEquiv.ulift.toAddMonoidHom))
  naturality X X' f := by
    have h (α : X.unop ⟶ Y) : G.map (f.unop ≫ α) ≫ ε = G.map f.unop ≫ G.map α ≫ ε := by simp
    ext ⟨α⟩
    exact congrArg ULift.up (h α)

private theorem isIso_sourceTransformation_app_iff {Y : C} {Z : D} (ε : G.obj Y ⟶ Z) (X : C) :
    IsIso ((sourceTransformation ε).app (.op X)) ↔
      Function.Bijective fun α : X ⟶ Y => G.map α ≫ ε := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact (ULift.up_bijective.of_comp_iff' _).trans (Function.Bijective.of_comp_iff
    (fun α : X ⟶ Y => G.map α ≫ ε) (g := (ULift.down : ULift.{v', v} (X ⟶ Y) → (X ⟶ Y)))
    ULift.down_bijective)

/-- The bijection between the morphisms `X ⟶ Y⟦n⟧` and the morphisms `X⟦m⟧ ⟶ Y`, for
`n + m = 0`. -/
private noncomputable def unshiftEquiv {E : Type*} [Category* E] [HasShift E ℤ] (X Y : E) (n m : ℤ)
    (h : n + m = 0) : (X ⟶ Y⟦n⟧) ≃ (X⟦m⟧ ⟶ Y) :=
  (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor E m)).homEquiv.trans
    ((shiftFunctorCompIsoId E n m h).app Y).homToEquiv

private theorem unshiftEquiv_apply {E : Type*} [Category* E] [HasShift E ℤ] {X Y : E} {n m : ℤ}
    (h : n + m = 0) (f : X ⟶ Y⟦n⟧) :
    unshiftEquiv X Y n m h f = f⟦m⟧' ≫ (shiftFunctorCompIsoId E n m h).hom.app Y := rfl

private theorem bijectiveOnSources_eq {Y : C} {Z : D} (ε : G.obj Y ⟶ Z) :
    G.bijectiveOnSources ε = (sourceTransformation ε).shiftIsoLocus.unop := by
  ext X
  refine forall_congr' fun n => ?_
  have hm : n + -n = 0 := add_neg_cancel n
  let e := (Pretriangulated.shiftFunctorOpIso C n (-n) hm).app (.op X)
  refine Iff.trans ?_ (show IsIso ((sourceTransformation ε).app (.op (X⟦-n⟧))) ↔ _ from
    (NatTrans.isIso_app_iff_of_iso _ e).symm)
  rw [isIso_sourceTransformation_app_iff]
  have h : (((G.commShiftIso (-n)).app X).symm.homFromEquiv ∘ unshiftEquiv (G.obj X) Z n (-n) hm) ∘
      (fun α : ShiftedHom X Y n => α.map G ≫ ε⟦n⟧') =
      (fun α : X⟦-n⟧ ⟶ Y => G.map α ≫ ε) ∘ unshiftEquiv X Y n (-n) hm := by
    ext α
    have h1 := (shiftFunctorCompIsoId D n (-n) hm).hom.naturality ε
    dsimp at h1
    simp [unshiftEquiv_apply, ShiftedHom.map, G.map_shiftFunctorCompIsoId_hom_app, h1]
  rw [← ((Equiv.bijective _).comp (Equiv.bijective _)).of_comp_iff' (fun α : ShiftedHom X Y n =>
    α.map G ≫ ε⟦n⟧'), h, Function.Bijective.of_comp_iff _ (Equiv.bijective _)]

instance {Y : C} {Z : D} (ε : G.obj Y ⟶ Z) :
    (G.bijectiveOnSources ε).IsClosedUnderIsomorphisms := by
  rw [bijectiveOnSources_eq]
  infer_instance

/-- **Dévissage in the first variable.** The objects `X` such that `α ↦ G α ≫ ε⟦n⟧` is bijective on
`Hom (X, Y⟦n⟧)` for all `n` form a triangulated subcategory. -/
instance {Y : C} {Z : D} (ε : G.obj Y ⟶ Z) : (G.bijectiveOnSources ε).IsTriangulated := by
  rw [bijectiveOnSources_eq]
  infer_instance

end Triangulated

/-! ### Filtrations indexed by a partially ordered set -/

section Filtration

variable [HasZeroObject C] [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] {K : Type*} [PartialOrder K]

/-- **Dévissage for a filtration.** Let `P` be a triangulated subcategory that is closed under
isomorphisms. Let `K` be a finite partially ordered set, and let `Y U` be objects for the subsets
`U` of `K`, such that `Y ∅ = 0`, and such that for every upper set `U` and every minimal element `I`
of `U` there is a distinguished triangle `N I → Y U → Y (U \ {I}) →`. If all `N I` are in `P`, then
also `Y U` for all upper sets `U`. -/
theorem ObjectProperty.prop_of_filtration [Finite K] (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] {Y : Set K → C} {N : K → C} (h0 : IsZero (Y ∅))
    (hT : ∀ (U : Set K) (I : K), IsUpperSet U → Minimal (· ∈ U) I →
      ∃ (f : N I ⟶ Y U) (g : Y U ⟶ Y (U \ {I})) (h : Y (U \ {I}) ⟶ (N I)⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ distTriang C)
    (hN : ∀ I, P (N I)) {U : Set K} (hU : IsUpperSet U) : P (Y U) := by
  induction h : U.ncard generalizing U with
  | zero =>
    obtain rfl := (Set.ncard_eq_zero).1 h
    exact P.prop_of_isZero h0
  | succ n ih =>
    have hne : U.Nonempty := (Set.ncard_pos).1 (h ▸ n.succ_pos)
    obtain ⟨I, hI⟩ := U.toFinite.exists_minimal hne
    obtain ⟨f, g, δ, hd⟩ := hT U I hU hI
    refine P.ext_of_isTriangulatedClosed₂ _ hd (hN I) (ih (U := U \ {I}) ?_ ?_)
    · intro J J' hJ hJU
      refine ⟨hU hJ hJU.1, fun h' => hJU.2 ?_⟩
      exact le_antisymm (hJ.trans_eq h') (hI.2 hJU.1 (hJ.trans_eq h'))
    · rw [Set.ncard_sdiff_singleton_of_mem hI.1, h, Nat.add_sub_cancel]

end Filtration

end CategoryTheory
