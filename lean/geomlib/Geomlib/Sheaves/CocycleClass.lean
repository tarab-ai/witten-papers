/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit

/-!
# The class of a cocycle in the derived category

Let `K` and `L` be cochain complexes in an abelian category. A cocycle of degree `n` of the complex
of morphisms from `K` to `L` is a morphism of complexes `K ⟶ L⟦n⟧`. This file is about its image in
the derived category.

## Main definitions

* `CochainComplex.HomComplex.Cocycle.derivedClass z`: the class of a cocycle `z`.

## Main results

* `CochainComplex.HomComplex.Cocycle.derivedClass_comp`: the class is multiplicative.
* `CochainComplex.HomComplex.Cocycle.derivedClass_eq_zero_iff`,
  `CochainComplex.HomComplex.Cocycle.derivedClass_surjective`: if `L` is K-injective, the classes
  are all morphisms of the derived category, and only the coboundaries have the class zero.
* `CochainComplex.HomComplex.Cocycle.triangleOfSESδ_eq_derivedClass`: the connecting morphism of a
  degreewise split short exact sequence is the class of the cocycle `r d s`, with the sign `+`.
-/

open CategoryTheory

universe v

namespace CochainComplex.HomComplex.Cocycle

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{v} C]
  {K L N : CochainComplex C ℤ} {n : ℤ}

/-- The class of a cocycle of degree `n`: the shifted morphism of the derived category given by the
morphism of complexes `K ⟶ L⟦n⟧`. -/
noncomputable def derivedClass (z : Cocycle K L n) :
    ShiftedHom (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) n :=
  ShiftedHom.map (equivHomShift.symm z : ShiftedHom K L n) DerivedCategory.Q

theorem derivedClass_add (z z' : Cocycle K L n) :
    derivedClass (z + z') = derivedClass z + derivedClass z' :=
  (congrArg (ShiftedHom.map · DerivedCategory.Q) (map_add equivHomShift.symm z z')).trans
    (ShiftedHom.map_add _ _ _)

theorem derivedClass_smul {R : Type*} [CommRing R] [Linear R C] (c : R) (z : Cocycle K L n) :
    derivedClass (c • z) = c • derivedClass z :=
  (congrArg (ShiftedHom.map · DerivedCategory.Q) (equivHomShift_symm_smul c z)).trans
    (ShiftedHom.map_smul _ _ _)

/-- The class is multiplicative. -/
theorem derivedClass_comp {a b c : ℤ} (h : a + b = c) (z : Cocycle K L a) (z' : Cocycle L N b) :
    derivedClass (z.comp z' h) =
      (derivedClass z).comp (derivedClass z') ((add_comm b a).trans h) := by
  have h1 := shiftedHomComp_equivHomShift_symm z' (equivHomShift.symm z) ((add_comm b a).trans h)
  rw [AddEquiv.apply_symm_apply] at h1
  exact (congrArg (ShiftedHom.map · DerivedCategory.Q) h1.symm).trans (ShiftedHom.map_comp _ _ _ _)

theorem derivedClass_ofHom (φ : K ⟶ L) :
    derivedClass (.ofHom φ) = ShiftedHom.mk₀ 0 rfl (DerivedCategory.Q.map φ) := by
  refine Eq.trans ?_ (ShiftedHom.map_mk₀ 0 rfl φ DerivedCategory.Q)
  refine congrArg (ShiftedHom.map · DerivedCategory.Q) ((AddEquiv.symm_apply_eq _).2 ?_)
  ext p
  simp [equivHomShift_apply, Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero p), ShiftedHom.mk₀,
    shiftFunctorZero'_eq_shiftFunctorZero, shiftFunctorZero_inv_app_f, HomologicalComplex.XIsoOfEq]

/-- The class of a cocycle is, up to the canonical isomorphisms, the image of its class in the
homotopy category. -/
private theorem derivedClass_eq (z : Cocycle K L n) : derivedClass z =
    ((DerivedCategory.quotientCompQhIso C).inv.app K ≫
      DerivedCategory.Qh.map (CohomologyClass.toHom (.mk z)) ≫
        (DerivedCategory.quotientCompQhIso C).hom.app (L⟦n⟧)) ≫
          (DerivedCategory.Q.commShiftIso n).hom.app L := by
  rw [CohomologyClass.toHom_mk, DerivedCategory.quotientCompQhIso_hom_naturality,
    Iso.inv_hom_id_app_assoc]
  rfl

/-- The coboundaries have the class zero. -/
theorem derivedClass_eq_zero {z : Cocycle K L n} (h : z ∈ coboundaries K L n) :
    derivedClass z = 0 := by
  rw [derivedClass_eq, (CohomologyClass.toHom_mk_eq_zero_iff z).2 h, Functor.map_zero,
    Limits.zero_comp, Limits.comp_zero, Limits.zero_comp]

/-- If `L` is K-injective, only the coboundaries have the class zero. -/
theorem derivedClass_eq_zero_iff [L.IsKInjective] {z : Cocycle K L n} :
    derivedClass z = 0 ↔ z ∈ coboundaries K L n := by
  refine ⟨fun h => ?_, derivedClass_eq_zero⟩
  rw [derivedClass_eq, Preadditive.IsIso.comp_right_eq_zero, Preadditive.IsIso.comp_left_eq_zero,
    Preadditive.IsIso.comp_right_eq_zero] at h
  refine (CohomologyClass.toHom_mk_eq_zero_iff z).1
    ((IsKInjective.Qh_map_bijective _ _).injective ?_)
  exact h.trans (Functor.map_zero _ _ _).symm

/-- If `L` is K-injective, every shifted morphism is the class of a cocycle. -/
theorem derivedClass_surjective [L.IsKInjective] :
    Function.Surjective (derivedClass : Cocycle K L n → _) := by
  intro f
  obtain ⟨g, hg⟩ := (IsKInjective.Qh_map_bijective ((HomotopyCategory.quotient _ _).obj K)
    (L⟦n⟧)).surjective ((DerivedCategory.quotientCompQhIso C).hom.app K ≫
      (f ≫ (DerivedCategory.Q.commShiftIso n).inv.app L) ≫
        (DerivedCategory.quotientCompQhIso C).inv.app (L⟦n⟧))
  obtain ⟨z, rfl⟩ := (CohomologyClass.toHom_bijective K L n).surjective g
  obtain ⟨z, rfl⟩ := z.mk_surjective
  refine ⟨z, ?_⟩
  rw [derivedClass_eq, hg]
  simp


theorem derivedClass_neg (z : Cocycle K L n) : derivedClass (-z) = -derivedClass z :=
  eq_neg_of_add_eq_zero_left (by
    rw [← derivedClass_add, neg_add_cancel]
    exact derivedClass_eq_zero (AddSubgroup.zero_mem _))

theorem derivedClass_precomp (φ : N ⟶ K) (z : Cocycle K L n) :
    derivedClass (z.precomp φ) = DerivedCategory.Q.map φ ≫ derivedClass z := by
  refine (congrArg (ShiftedHom.map · DerivedCategory.Q) (equivHomShift_symm_precomp z φ)).trans ?_
  exact (congrArg (· ≫ _) (DerivedCategory.Q.map_comp φ _)).trans (Category.assoc _ _ _)

/-- **The connecting morphism of a degreewise split sequence.** The connecting morphism
`K'' ⟶ K'⟦1⟧` of a short exact sequence `0 ⟶ K' ⟶ K ⟶ K'' ⟶ 0` of complexes is the class of the
cocycle `r d s`, for sections `s` and retractions `r` in each degree. -/
theorem triangleOfSESδ_eq_derivedClass {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact)
    (σ : ∀ n, (S.map (HomologicalComplex.eval C _ n)).Splitting) :
    DerivedCategory.triangleOfSESδ hS = (cocycleOfDegreewiseSplit S σ).derivedClass := by
  have := mappingCone.quasiIso_descShortComplex hS
  let z := cocycleOfDegreewiseSplit S σ
  let r : Cochain S.X₂ S.X₁ 0 := .ofHoms fun n => (σ n).r
  -- the difference of the two cocycles on the mapping cone is a coboundary
  have h1 : (z.precomp (mappingCone.descShortComplex S) - -mappingCone.fst S.f :
      Cocycle (mappingCone S.f) S.X₁ 1) ∈ coboundaries _ _ 1 := by
    refine (mem_coboundaries_iff _ 0 (zero_add 1)).2
      ⟨-(mappingCone.snd S.f).comp r (add_zero 0), ?_⟩
    ext p q hpq
    have h3 := (σ p).g_s
    have h4 := (σ q).f_r
    dsimp at h3 h4
    subst hpq
    simp [mappingCone.ext_from_iff _ _ _ rfl, z, r, cocycleOfDegreewiseSplit,
      mappingCone.inl_v_d_assoc _ (p + 1) p (p + 1 + 1) (by omega) (by omega), h4, reassoc_of% h3,
      Cochain.comp_v _ _ (zero_add 1) p p (p + 1) (add_zero p) rfl]
  have h2 := derivedClass_eq_zero h1
  rw [sub_eq_add_neg, derivedClass_add, derivedClass_neg, add_neg_eq_zero,
    derivedClass_precomp] at h2
  rw [← cancel_epi (DerivedCategory.Q.map (mappingCone.descShortComplex S)), h2]
  exact DerivedCategory.descShortComplex_triangleOfSESδ hS

end CochainComplex.HomComplex.Cocycle
