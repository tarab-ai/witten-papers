/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.HeartCohomology
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Dévissage of bounded objects

A bounded object `X` of a triangulated category with a t-structure is obtained from its cohomology
objects by finitely many distinguished triangles. So a triangulated subcategory that contains the
cohomology objects contains `X`. For the derived category of an abelian category this reduces
statements on bounded complexes to statements on objects.

## Main results

* `CategoryTheory.Triangulated.TStructure.prop_of_coh`: dévissage for a t-structure.
* `DerivedCategory.prop_of_homology`: dévissage for the derived category, with the homology objects.
* `DerivedCategory.hom_eq_zero_of_ext_eq_zero`: if the groups `Ext` between the homology objects of
  two bounded objects `X` and `Y` are zero, then all morphisms `X ⟶ Y⟦n⟧` are zero.
* `DerivedCategory.bounded_mapDerivedCategory_obj`: exact functors preserve bounded objects.
-/

open CategoryTheory Limits Pretriangulated Triangulated

universe w w' v u

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] {t : TStructure C}

/-- **Dévissage by the cohomology objects.** A triangulated subcategory that is closed under
isomorphisms contains a bounded object `X` if it contains the objects `H^n(X)`. -/
theorem prop_of_coh (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] {X : C}
    (hX : t.bounded X) (h : ∀ n, P ((t.coh n).obj X)) : P X := by
  obtain ⟨⟨a, _⟩, ⟨b, _⟩⟩ := hX
  have key (k : ℕ) : P ((t.truncLE (a - 1 + k)).obj X) := by
    induction k with
    | zero => exact P.prop_of_isZero (t.isZero_truncLE_obj_of_isGE _ a (by simp) X)
    | succ k ih =>
      have hT := t.triangleLEGE_distinguished (a - 1 + k) (a - 1 + (k + 1 : ℕ)) (by push_cast; ring)
        ((t.truncLE (a - 1 + (k + 1 : ℕ))).obj X)
      refine P.ext_of_isTriangulatedClosed₂ _ hT (P.prop_of_iso ?_ ih) (h _)
      have h1 : IsIso ((t.truncLE (a - 1 + k)).map
          ((t.truncLEι (a - 1 + (k + 1 : ℕ))).app X)) :=
        t.isIso_truncLE_map_truncLEι_app _ _ (by push_cast; lia) X
      exact (asIso ((t.truncLE (a - 1 + k)).map ((t.truncLEι (a - 1 + (k + 1 : ℕ))).app X))).symm
  have h1 := key (b - (a - 1)).toNat
  have h2 : b ≤ a - 1 + (b - (a - 1)).toNat := by lia
  have h3 : t.IsLE X (a - 1 + (b - (a - 1)).toNat) := t.isLE_of_le X _ _ h2
  exact P.prop_of_iso (asIso ((t.truncLEι _).app X)) h1

end CategoryTheory.Triangulated.TStructure

namespace DerivedCategory

open TStructure

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- The cohomology object of the canonical t-structure is the homology, placed in degree `n`. -/
theorem nonempty_coh_iso (n : ℤ) (X : DerivedCategory A) :
    Nonempty ((t.coh n).obj X ≅ (singleFunctor A n).obj ((homologyFunctor A n).obj X)) := by
  obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE ((t.coh n).obj X) n
  have h1 : IsIso ((homologyFunctor A n).map ((t.truncLEι n).app X)) :=
    (isIso_coh_map_iff _).1 (t.isIso_coh_map_truncLEι le_rfl X)
  have h2 : IsIso ((homologyFunctor A n).map ((t.cohπ n).app X)) :=
    (isIso_coh_map_iff _).1 inferInstance
  exact ⟨e ≪≫ (singleFunctor A n).mapIso
    (((singleFunctorCompHomologyFunctorIso A n).app Y).symm ≪≫
      (homologyFunctor A n).mapIso e.symm ≪≫
      (asIso ((homologyFunctor A n).map ((t.cohπ n).app X))).symm ≪≫
      asIso ((homologyFunctor A n).map ((t.truncLEι n).app X)))⟩

/-- **Dévissage by the homology objects.** A triangulated subcategory of the derived category that
is closed under isomorphisms contains a bounded object `X` if it contains the homology objects of
`X`, placed in degree `0`. -/
theorem prop_of_homology (P : ObjectProperty (DerivedCategory A)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] {X : DerivedCategory A} (hX : t.bounded X)
    (h : ∀ n, P ((singleFunctor A 0).obj ((homologyFunctor A n).obj X))) : P X := by
  refine prop_of_coh P hX fun n => ?_
  obtain ⟨e⟩ := nonempty_coh_iso n X
  let e' := ((singleFunctors A).shiftIso (-n) n 0 (neg_add_cancel n)).app
    ((homologyFunctor A n).obj X)
  exact P.prop_of_iso (e' ≪≫ e.symm) (P.le_shift (-n) _ (h n))

private theorem hom_eq_zero_of_single [HasExt.{w'} A] {X Y : A}
    (h : ∀ (m : ℕ) (x : Abelian.Ext.{w'} X Y m), x = 0) (n : ℤ)
    (f : (singleFunctor A 0).obj X ⟶ ((singleFunctor A 0).obj Y)⟦n⟧) : f = 0 := by
  obtain hn | hn := lt_or_ge n 0
  · have h1 : t.IsLE ((singleFunctor A 0).obj X) 0 := inferInstance
    have h2 : t.IsGE ((singleFunctor A 0).obj Y) 0 := inferInstance
    have h3 : t.IsGE (((singleFunctor A 0).obj Y)⟦n⟧) (-n) :=
      t.isGE_shift _ 0 n (-n) (by lia)
    exact t.zero f 0 (-n) (by lia)
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have h1 := h m (Abelian.Ext.homAddEquiv.symm f)
    exact (AddEquiv.map_eq_zero_iff _).1 h1

/-- **Vanishing by dévissage.** Let `X` and `Y` be bounded objects of the derived category. If the
groups `Ext` between the homology objects of `X` and `Y` are zero in all degrees, then all morphisms
`X ⟶ Y⟦n⟧` are zero. -/
theorem hom_eq_zero_of_ext_eq_zero [HasExt.{w'} A] {X Y : DerivedCategory A} (hX : t.bounded X)
    (hY : t.bounded Y) (h : ∀ (i j : ℤ) (m : ℕ) (x : Abelian.Ext.{w'} ((homologyFunctor A i).obj X)
      ((homologyFunctor A j).obj Y) m), x = 0) {n : ℤ} (f : X ⟶ Y⟦n⟧) : f = 0 := by
  let H (Y : DerivedCategory A) (j : ℤ) := (singleFunctor A 0).obj ((homologyFunctor A j).obj Y)
  have h1 (j : ℤ) : ((ObjectProperty.singleton (H Y j)).shiftClosure ℤ).leftOrthogonal X := by
    refine prop_of_homology _ hX fun i => ?_
    rintro Z g ⟨W, a, e, ⟨⟩⟩
    rw [← cancel_mono e.hom, zero_comp]
    exact hom_eq_zero_of_single (h i j) a _
  have h2 : ((ObjectProperty.singleton X).shiftClosure ℤ).rightOrthogonal Y := by
    refine prop_of_homology _ hY fun j => ?_
    rintro Z g ⟨W, a, e, ⟨⟩⟩
    rw [← cancel_epi e.inv, comp_zero]
    refine (shiftFunctor _ (-a)).map_injective ?_
    rw [Functor.map_zero, ← cancel_epi ((shiftFunctorCompIsoId _ a (-a) (by simp)).inv.app X),
      comp_zero]
    exact h1 j _ ⟨_, -a, Iso.refl _, ⟨()⟩⟩
  exact ObjectProperty.le_shift _ n _ h2 f ((ObjectProperty.le_shiftClosure _) _ ⟨()⟩)

/-! ### Exact functors -/

section Exact

variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory.{w'} B] (F : A ⥤ B) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem isLE_mapDerivedCategory_obj (X : DerivedCategory A) (n : ℤ) [h : t.IsLE X n] :
    t.IsLE (F.mapDerivedCategory.obj X) n := by
  obtain ⟨K, e, hK⟩ := h.le
  exact ⟨⟨(F.mapHomologicalComplex _).obj K,
    F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K, inferInstance⟩⟩

theorem isGE_mapDerivedCategory_obj (X : DerivedCategory A) (n : ℤ) [h : t.IsGE X n] :
    t.IsGE (F.mapDerivedCategory.obj X) n := by
  obtain ⟨K, e, hK⟩ := h.ge
  exact ⟨⟨(F.mapHomologicalComplex _).obj K,
    F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K, inferInstance⟩⟩

/-- An exact functor maps bounded objects to bounded objects. -/
theorem bounded_mapDerivedCategory_obj {X : DerivedCategory A} (hX : t.bounded X) :
    t.bounded (F.mapDerivedCategory.obj X) := by
  obtain ⟨⟨a, _⟩, ⟨b, _⟩⟩ := hX
  exact ⟨⟨a, isGE_mapDerivedCategory_obj F X a⟩, ⟨b, isLE_mapDerivedCategory_obj F X b⟩⟩

end Exact

end DerivedCategory
