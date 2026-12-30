/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.AbelianSubcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# The heart of a t-structure is an abelian category

Let `C` be a triangulated category with a t-structure `t`, and let `H` be a heart of `t`: a
preadditive category with a fully faithful additive functor to `C` whose essential image consists of
the objects in degree `0`. We show that `H` is an abelian category, by the criterion in
`Mathlib.CategoryTheory.Triangulated.TStructure.AbelianSubcategory`, and that the short exact
sequences of `H` are the distinguished triangles of `C` with all three objects in `H`.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.abelianHeart`: the structure of an abelian category on a
  heart of `t`.
* `DerivedCategory.heartSingleFunctor`: an abelian category is a heart of the canonical t-structure
  of its derived category.

## Main results

* `CategoryTheory.Triangulated.TStructure.hasFiniteProducts_heart`
* `CategoryTheory.Triangulated.TStructure.shortExact_iff_exists_distTriang`: short exact sequences
  of a heart are distinguished triangles.
* `DerivedCategory.shortExact_iff_exists_distTriang`: the case of the derived category.

## References

* A. A. Beilinson, J. Bernstein, P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982), 1.3.6.
-/

universe v' u' v u

open CategoryTheory Limits Pretriangulated Triangulated ZeroObject

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-! ### Finite products -/

instance (n : ℤ) : (t.le n).ContainsZero :=
  ⟨0, isZero_zero C, t.le_of_isLE 0 n⟩

instance (n : ℤ) : (t.ge n).ContainsZero :=
  ⟨0, isZero_zero C, t.ge_of_isGE 0 n⟩

theorem heart_biprod {X Y : C} (hX : t.heart X) (hY : t.heart Y) : t.heart (X ⊞ Y) := by
  rw [mem_heart_iff] at hX hY ⊢
  exact ⟨t.isLE₂ _ (binaryBiproductTriangle_distinguished X Y) 0 hX.1 hY.1,
    t.isGE₂ _ (binaryBiproductTriangle_distinguished X Y) 0 hX.2 hY.2⟩

instance : t.heart.ContainsZero :=
  ⟨0, isZero_zero C, (t.mem_heart_iff 0).2 ⟨inferInstance, inferInstance⟩⟩

instance : t.heart.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    exact t.heart.prop_of_iso
      (p.isLimit.conePointsIsoOfNatIso (BinaryBiproduct.isLimit _ _) (diagramIsoPair p.diag)).symm
      (t.heart_biprod (p.prop_diag_obj _) (p.prop_diag_obj _))

instance : t.heart.IsClosedUnderFiniteProducts :=
  .mk'

variable (H : Type u') [Category.{v'} H] [Preadditive H] [t.Heart H]

/-- A heart is equivalent to the full subcategory of the objects in degree `0`. -/
instance : (t.heart.lift (t.ιHeart (H := H)) t.ιHeart_obj_mem).IsEquivalence where
  essSurj := ⟨fun X => by
    obtain ⟨Y, ⟨e⟩⟩ : (t.ιHeart (H := H)).essImage X.obj := by
      rw [essImage_ιHeart]
      exact X.property
    exact ⟨Y, ⟨t.heart.isoMk e⟩⟩⟩

include t in
/-- A heart has finite products. -/
theorem hasFiniteProducts_heart : HasFiniteProducts H :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence
    (t.heart.lift (t.ιHeart (H := H)) t.ιHeart_obj_mem)⟩

/-! ### The abelian structure -/

variable {H}

/-- There are no nonzero morphisms of negative degree between objects of a heart. -/
theorem ιHeart_hom_eq_zero ⦃X Y : H⦄ ⦃n : ℤ⦄ (f : t.ιHeart.obj X ⟶ (t.ιHeart.obj Y)⟦n⟧)
    (hn : n < 0) : f = 0 := by
  have := t.isGE_shift (t.ιHeart.obj Y) 0 n (-n)
  exact t.zero f 0 (-n)

/-- An object in degree `0` is isomorphic to the image of an object of the heart. -/
theorem exists_iso_ιHeart (X : C) [t.IsLE X 0] [t.IsGE X 0] :
    ∃ Y : H, Nonempty (t.ιHeart.obj Y ≅ X) := by
  have h : (t.ιHeart (H := H)).essImage X := by
    rw [essImage_ιHeart, mem_heart_iff]
    exact ⟨inferInstance, inferInstance⟩
  exact h

/-- Every morphism of a heart is admissible: its cone is an extension of an object of the heart in
degree `0` by an object of the heart in degree `-1`. -/
theorem admissibleMorphism_ιHeart [IsTriangulated C] :
    AbelianSubcategory.admissibleMorphism (t.ιHeart (H := H)) = ⊤ := by
  ext X₁ X₂ f
  simp only [MorphismProperty.top_apply, iff_true]
  intro X₃ f₂ f₃ hT
  -- the cone is in the degrees `-1` and `0`
  have hT' := rot_of_distTriang _ hT
  have h₁ : t.IsLE X₃ 0 := by
    have : t.IsLE ((t.ιHeart.obj X₁)⟦(1 : ℤ)⟧) (-1) := t.isLE_shift _ 0 1 (-1)
    exact t.isLE₂ _ hT' 0 (inferInstanceAs (t.IsLE (t.ιHeart.obj X₂) 0))
      (t.isLE_of_le ((t.ιHeart.obj X₁)⟦(1 : ℤ)⟧) (-1) 0)
  have h₂ : t.IsGE X₃ (-1) := by
    have : t.IsGE ((t.ιHeart.obj X₁)⟦(1 : ℤ)⟧) (-1) := t.isGE_shift _ 0 1 (-1)
    exact t.isGE₂ _ hT' (-1) (t.isGE_of_ge (t.ιHeart.obj X₂) (-1) 0) this
  -- the two truncations of the cone
  have h₃ : t.IsLE (((t.truncLE (-1)).obj X₃)⟦(-1 : ℤ)⟧) 0 := t.isLE_shift _ (-1) (-1) 0
  have h₄ : t.IsGE (((t.truncLE (-1)).obj X₃)⟦(-1 : ℤ)⟧) 0 := t.isGE_shift _ (-1) (-1) 0
  obtain ⟨K, ⟨e⟩⟩ := t.exists_iso_ιHeart (H := H) (((t.truncLE (-1)).obj X₃)⟦(-1 : ℤ)⟧)
  obtain ⟨Q, ⟨e'⟩⟩ := t.exists_iso_ιHeart (H := H) ((t.truncGE 0).obj X₃)
  let e₁ : (t.ιHeart.obj K)⟦(1 : ℤ)⟧ ≅ (t.truncLE (-1)).obj X₃ :=
    (shiftFunctor C (1 : ℤ)).mapIso e ≪≫ shiftNegShift _ 1
  refine ⟨K, Q, e₁.hom ≫ (t.truncLEι (-1)).app X₃, (t.truncGEπ 0).app X₃ ≫ e'.inv,
    e'.hom ≫ (t.truncGEδLE (-1) 0 rfl).app X₃ ≫ e₁.inv⟦1⟧', ?_⟩
  exact isomorphic_distinguished _ (t.triangleLEGE_distinguished (-1) 0 rfl X₃) _
    (Triangle.isoMk _ _ e₁ (Iso.refl _) e' (by simp) (by simp) (by simp))

variable (H)

/-- **The heart of a t-structure is an abelian category.** -/
@[instance_reducible]
noncomputable def abelianHeart [IsTriangulated C] : Abelian H :=
  have := t.hasFiniteProducts_heart H
  AbelianSubcategory.abelian t.ιHeart t.ιHeart_hom_eq_zero t.admissibleMorphism_ιHeart

/-- The full subcategory of the objects in degree `0` is an abelian category. -/
noncomputable instance abelianHeartFullSubcategory [IsTriangulated C] :
    Abelian t.heart.FullSubcategory :=
  letI := t.hasHeartFullSubcategory
  t.abelianHeart t.heart.FullSubcategory

/-! ### Short exact sequences -/

section ShortExact

variable {H} [IsTriangulated C] {X₁ X₂ X₃ : H} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)

/-- **Short exact sequences of a heart are distinguished triangles**: two morphisms `f`, `g` of a
heart form a short exact sequence if and only if there is a distinguished triangle that starts with
them. The heart has here the structure of an abelian category of
`CategoryTheory.Triangulated.TStructure.abelianHeart`. -/
theorem shortExact_iff_exists_distTriang :
    letI := t.abelianHeart H
    (∃ w : f ≫ g = 0, (ShortComplex.mk f g w).ShortExact) ↔
      ∃ δ : t.ιHeart.obj X₃ ⟶ (t.ιHeart.obj X₁)⟦(1 : ℤ)⟧,
        Triangle.mk (t.ιHeart.map f) (t.ιHeart.map g) δ ∈ distTriang C := by
  let := t.abelianHeart H
  have := t.hasFiniteProducts_heart H
  constructor
  · rintro ⟨w, h⟩
    have := h.epi_g
    obtain ⟨Y, i, δ, hδ⟩ := AbelianSubcategory.exists_distinguished_triangle_of_epi
      t.ιHeart_hom_eq_zero t.admissibleMorphism_ιHeart g
    let e : X₁ ≅ Y := h.fIsKernel.conePointUniqueUpToIso
      (AbelianSubcategory.isLimitKernelForkOfDistTriang t.ιHeart_hom_eq_zero i g δ hδ)
    have he : e.hom ≫ i = f :=
      h.fIsKernel.conePointUniqueUpToIso_hom_comp _ WalkingParallelPair.zero
    refine ⟨δ ≫ (t.ιHeart.map e.inv)⟦(1 : ℤ)⟧', isomorphic_distinguished _ hδ _
      (Triangle.isoMk _ _ (t.ιHeart.mapIso e) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
    · simp [← Functor.map_comp, he]
    · simp
    · simp [← Functor.map_comp]
  · rintro ⟨δ, hδ⟩
    have h₁ := AbelianSubcategory.isLimitKernelForkOfDistTriang t.ιHeart_hom_eq_zero f g δ hδ
    have h₂ := AbelianSubcategory.isColimitCokernelCoforkOfDistTriang t.ιHeart_hom_eq_zero f g δ hδ
    have w : f ≫ g = 0 := t.ιHeart.map_injective <| by
      rw [Functor.map_comp, Functor.map_zero]
      exact comp_distTriang_mor_zero₁₂ _ hδ
    exact ⟨w, { exact := ShortComplex.exact_of_f_is_kernel _ h₁
                mono_f := mono_of_isLimit_fork h₁
                epi_g := epi_of_isColimit_cofork h₂ }⟩

end ShortExact

end CategoryTheory.Triangulated.TStructure

/-! ### The heart of the derived category -/

namespace DerivedCategory

variable (A : Type u) [Category.{v} A] [Abelian A] [HasDerivedCategory.{v'} A]

/-- An abelian category `A` is a heart of the canonical t-structure of its derived category, by the
functor that places an object in degree `0`. -/
@[instance_reducible]
noncomputable def heartSingleFunctor : (TStructure.t (C := A)).Heart A where
  ι := singleFunctor A 0
  essImage_eq_heart := by
    ext X
    rw [TStructure.t.mem_heart_iff]
    constructor
    · rintro ⟨Y, ⟨e⟩⟩
      exact ⟨TStructure.t.isLE_of_iso e 0, TStructure.t.isGE_of_iso e 0⟩
    · rintro ⟨h, h'⟩
      obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X 0
      exact ⟨Y, ⟨e.symm⟩⟩

variable {A}

/-- Two morphisms of an abelian category `A` form a short exact sequence if and only if they are the
first two morphisms of a distinguished triangle of the derived category. -/
theorem shortExact_iff_exists_distTriang {X₁ X₂ X₃ : A} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) :
    (∃ w : f ≫ g = 0, (ShortComplex.mk f g w).ShortExact) ↔
      ∃ δ : (singleFunctor A 0).obj X₃ ⟶ ((singleFunctor A 0).obj X₁)⟦(1 : ℤ)⟧,
        Triangle.mk ((singleFunctor A 0).map f) ((singleFunctor A 0).map g) δ ∈
          distTriang (DerivedCategory A) :=
  let := heartSingleFunctor A
  (TStructure.t (C := A)).shortExact_iff_exists_distTriang f g

end DerivedCategory
