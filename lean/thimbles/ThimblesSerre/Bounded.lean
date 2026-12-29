-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Mathlib

/-!
# Bounded complexes, and finite formal sums

* `bdd C`: the bounded complexes, a triangulated subcategory of the homotopy category of complexes in `C`; `Kb C`: this
  category;
* `matLift F : Mat_ C ⥤ A`: the extension of an additive functor to the finite formal sums; it is full and faithful if `F` is.
-/

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

namespace ThimblesSerre

/-! ### Bounded complexes up to homotopy -/

section
variable (C : Type*) [Category* C] [Preadditive C]

/-- The bounded complexes. -/
def bddC : ObjectProperty (CochainComplex C ℤ) := fun K => (∃ a, K.IsStrictlyGE a) ∧ ∃ b, K.IsStrictlyLE b

/-- The bounded complexes, in the homotopy category. -/
def bdd : ObjectProperty (HomotopyCategory C (ComplexShape.up ℤ)) := (bddC C).strictMap (HomotopyCategory.quotient _ _)

variable {C}

lemma bdd_iff (K : CochainComplex C ℤ) : bdd C ((HomotopyCategory.quotient _ _).obj K) ↔ bddC C K := by
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  simp only [bdd, ObjectProperty.strictMap_iff]
  rintro ⟨L, h, hL⟩
  obtain rfl : L = K := congr(Quotient.as $hL)
  exact h

variable [HasZeroObject C]

instance : (bdd C).ContainsZero where
  exists_zero := ⟨(HomotopyCategory.quotient _ _).obj 0, Functor.map_isZero _ (isZero_zero _), by
    rw [bdd_iff]
    exact ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩⟩

omit [HasZeroObject C] in
instance : (bdd C).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun K hK => by
    obtain ⟨K : CochainComplex _ _, rfl⟩ := K.quotient_obj_surjective
    rw [bdd_iff] at hK
    obtain ⟨⟨a, _⟩, ⟨b, _⟩⟩ := hK
    rw [ObjectProperty.prop_shift_iff, HomotopyCategory.shift_quotient_obj, bdd_iff]
    exact ⟨⟨a - n, K.isStrictlyGE_shift a n (a - n) (by lia)⟩, ⟨b - n, K.isStrictlyLE_shift b n (b - n) (by lia)⟩⟩⟩

variable [HasBinaryBiproducts C]

instance : (bdd C).IsTriangulatedClosed₃ where
  ext₃' T hT h₁ h₂ := by
    obtain ⟨⟨a₁, _⟩, ⟨b₁, _⟩⟩ : bddC C T.obj₁.as := by rwa [← bdd_iff]
    obtain ⟨⟨a₂, _⟩, ⟨b₂, _⟩⟩ : bddC C T.obj₂.as := by rwa [← bdd_iff]
    obtain ⟨f : T.obj₁.as ⟶ T.obj₂.as, hf⟩ := (HomotopyCategory.quotient _ _).map_surjective T.mor₁
    refine ⟨_, ?_, ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ T _ hT (HomotopyCategory.mappingCone_triangleh_distinguished f)
      (Iso.refl _) (Iso.refl _) ?_)⟩⟩
    · dsimp
      rw [bdd_iff]
      refine ⟨⟨min (a₁ - 1) a₂, CochainComplex.isStrictlyGE_mappingCone f a₁ a₂ _ (by simp) (by simp)⟩,
        ⟨max b₁ b₂, (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi => ?_⟩⟩
      rw [CochainComplex.mappingCone.isZero_X_iff]
      have h3 := le_max_left b₁ b₂
      have h4 := le_max_right b₁ b₂
      exact ⟨CochainComplex.isZero_of_isStrictlyLE _ b₁ _ (by omega), CochainComplex.isZero_of_isStrictlyLE _ b₂ _ (by omega)⟩
    · simp [hf]

instance : (bdd C).IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

variable (C) in
/-- **The homotopy category of the bounded complexes.** -/
abbrev Kb := (bdd C).FullSubcategory

end

/-! ### Finite formal sums -/

section
variable {C : Type*} [Category* C] [Preadditive C] {A : Type*} [Category* A] [Preadditive A] [HasFiniteBiproducts A]
  (F : C ⥤ A) [F.Additive]

/-- The extension of an additive functor to the finite formal sums.  (`Mat_.lift` of Mathlib is the same for categories in
the same universe.) -/
noncomputable def matLift : Mat_ C ⥤ A where
  obj M := ⨁ fun i => F.obj (M.X i)
  map f := biproduct.matrix fun i j => F.map (f i j)
  map_id M := by
    classical
    refine biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => ?_
    rw [biproduct.matrix_π, biproduct.ι_desc, Category.id_comp, Mat_.id_apply, biproduct.ι_π]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  map_comp {M N K} f g := by
    refine biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => ?_
    rw [biproduct.matrix_π, biproduct.ι_desc, Category.assoc, biproduct.matrix_π, biproduct.ι_matrix_assoc,
      biproduct.lift_desc, Mat_.comp_apply, F.map_sum]
    exact Finset.sum_congr rfl fun k _ => F.map_comp _ _

lemma matLift_obj (M : Mat_ C) : (matLift F).obj M = ⨁ fun i => F.obj (M.X i) := rfl

lemma matLift_components {M N : Mat_ C} (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    biproduct.components ((matLift F).map f) i j = F.map (f i j) :=
  biproduct.matrix_components _ i j

instance : (matLift F).Additive where
  map_add {M N f g} := by
    refine biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => ?_
    have h : ∀ φ ψ : (⨁ fun i => F.obj (M.X i)) ⟶ ⨁ fun j => F.obj (N.X j),
        biproduct.components (φ + ψ) i j = biproduct.components φ i j + biproduct.components ψ i j := fun φ ψ => by
      simp only [biproduct.components, Preadditive.add_comp, Preadditive.comp_add]
    refine (matLift_components F (f + g) i j).trans (Eq.trans F.map_add ?_)
    refine Eq.trans ?_ (h ((matLift F).map f) ((matLift F).map g)).symm
    exact (congrArg₂ (· + ·) (matLift_components F f i j) (matLift_components F g i j)).symm

instance lift_faithful [F.Faithful] : (matLift F).Faithful where
  map_injective {M N} f g h := by
    ext i j
    refine F.map_injective ?_
    rw [← matLift_components, h, matLift_components]

instance lift_full [F.Full] : (matLift F).Full where
  map_surjective {M N} φ := by
    refine ⟨fun i j => F.preimage (biproduct.components φ i j), biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => ?_⟩
    exact (matLift_components F _ i j).trans (F.map_preimage _)

end

end ThimblesSerre
