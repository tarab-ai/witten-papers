/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalFamilyExt

/-!
# The minimal model of a complex of diagrams

Let `S` be a finite set of finite sets and let `M` be a bounded complex of diagrams of vector spaces
on `S`. Then `M` is homotopy equivalent to a family whose modules are the cohomologies of the
complexes `M I`, with a differential that has only components from `I` to `J` with `I < J`, see
`Geomlib.Sheaves.LocalFamily`. In general this family is not a complex of diagrams. The
endomorphisms of `M` in the derived category of the diagrams, of all degrees, are the closed local
endomorphisms of this family modulo the boundaries.

## Main results

* `FaceDiagram.isInternal_prodGrading`, `FaceDiagram.nonempty_homologyGrading_equiv`: the product of
  the terms of a bounded complex of modules, its grading and its homology.
* `FaceDiagram.LocalFamily.exists_minimalModel`: the minimal model.
* `FaceDiagram.LocalFamily.exists_minimalModel_algEquiv`: the shifted endomorphisms of `M` in terms
  of the minimal model.
-/

open CategoryTheory LinearMap Finset

universe v u w

namespace FaceDiagram

/-! ### The product of the terms of a bounded complex -/

/-- The product of the terms of a bounded complex is the direct sum of its parts of degree `q`. -/
theorem isInternal_prodGrading {R : Type u} [Ring R] (C : CochainComplex (ModuleCat.{w} R) ℤ)
    (a b : ℤ) [C.IsStrictlyGE a] [C.IsStrictlyLE b] : DirectSum.IsInternal (prodGrading C) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun q => ?_)
    (eq_top_iff.2 fun x _ => ?_)
  · have h1 : ⨆ q', ⨆ (_ : q' ≠ q), prodGrading C q' ≤
        ker (LinearMap.proj (R := R) (φ := fun q => C.X q) q) :=
      iSup₂_le fun q' hq' x hx => mem_prodGrading_iff.1 hx q hq'.symm
    refine Submodule.disjoint_def.2 fun x hx hx' => funext fun q' => ?_
    by_cases hq : q' = q
    · subst hq
      exact h1 hx'
    · exact mem_prodGrading_iff.1 hx q' hq
  · obtain ⟨x, rfl⟩ : ∃ y : ∀ q, C.X q, y = x := ⟨x, rfl⟩
    have h1 : ∑ q ∈ Icc a b, (Pi.single q (x q) : ∀ q, C.X q) = x := by
      refine funext fun q => (Finset.sum_apply q _ _).trans ?_
      by_cases hq : q ∈ Icc a b
      · refine (sum_eq_single_of_mem q hq fun p _ hp => ?_).trans (Pi.single_eq_same _ _)
        exact Pi.single_eq_of_ne hp.symm _
      · have h2 : Limits.IsZero (C.X q) := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hq
          exact hq.elim (C.isZero_of_isStrictlyGE a q ·) (C.isZero_of_isStrictlyLE b q ·)
        exact (ModuleCat.subsingleton_of_isZero h2).elim _ _
    refine (congrArg (· ∈ ⨆ q, prodGrading C q) h1).mp (Submodule.sum_mem _ fun q _ => ?_)
    exact Submodule.mem_iSup_of_mem q
      (mem_prodGrading_iff.2 fun q' hq' => Pi.single_eq_of_ne hq' _)

open Module.End (Homology homologyGrading) in
/-- The cohomology of a complex of modules is the homology of the product of its terms, with the
differential `d` or `-d`. -/
theorem nonempty_homologyGrading_equiv {R : Type u} [Ring R]
    (C : CochainComplex (ModuleCat.{w} R) ℤ) {D : Module.End R (prodFunctor.obj C)} (ε : ℤˣ)
    (hD : D = (ε : ℤ) • (prodD.app C).hom) (n : ℤ) :
    Nonempty (homologyGrading (prodGrading C) D n ≃ₗ[R] C.homology n) := by
  have hε (x : prodFunctor.obj C) : (ε : ℤ) • (ε : ℤ) • x = x := by
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  have h0 (x) : D x = (ε : ℤ) • (prodD.app C).hom x := LinearMap.congr_fun hD x
  have h1 (x) (hx : (prodD.app C).hom x = 0) : D x = 0 := by rw [h0, hx, smul_zero]
  let g : ↥(prodGrading C n ⊓ ker (prodD.app C).hom) →ₗ[R] homologyGrading (prodGrading C) D n :=
    { toFun x := ⟨Homology.mk D ⟨x, h1 x x.2.2⟩, _, x.2.1, rfl⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨(gradedComplexHomologyEquivOfSurjective (hD := hasDegree_prodD C)
    (hDD := congrArg ModuleCat.Hom.hom (NatTrans.congr_app prodD_comp_prodD C)) g ?_ ?_).symm ≪≫ₗ
      ((HomologicalComplex.homologyFunctor _ _ n).mapIso (prodComplexIso C)).toLinearEquiv⟩
  · rintro ⟨_, x, hx, rfl⟩
    refine ⟨⟨x, hx, ?_⟩, rfl⟩
    have h2 : (ε : ℤ) • (prodD.app C).hom x = 0 := (h0 x).symm.trans x.2
    exact (hε _).symm.trans ((congrArg _ h2).trans (smul_zero _))
  · intro x
    refine (Subtype.ext_iff.trans (Module.End.Homology.mk_eq_zero_iff (D := D))).trans
      ⟨fun ⟨y, hy⟩ => ?_, fun ⟨y, _, hy⟩ => ⟨(ε : ℤ) • y, ?_⟩⟩
    · -- the component of degree `n - 1` of `y` is sufficient
      obtain ⟨y, rfl⟩ : ∃ z : ∀ q, C.X q, z = y := ⟨y, rfl⟩
      let z : ∀ q, C.X q := Pi.single (n - 1) ((ε : ℤ) • y (n - 1))
      refine ⟨z, mem_prodGrading_iff.2 fun q hq => Pi.single_eq_of_ne hq _, funext fun q => ?_⟩
      have h3 : (x.1 : ∀ q, C.X q) q = (ε : ℤ) • C.d (q - 1) q (y (q - 1)) :=
        (congrFun hy q).symm.trans (congrFun (h0 y) q)
      refine Eq.trans ?_ h3.symm
      change C.d (q - 1) q (z (q - 1)) = _
      by_cases hq : q = n
      · subst hq
        rw [show z (q - 1) = (ε : ℤ) • y (q - 1) from Pi.single_eq_same _ _, map_zsmul]
      · rw [show z (q - 1) = 0 from Pi.single_eq_of_ne (by omega) _, map_zero, ← h3]
        exact (mem_prodGrading_iff.1 x.2.1 q hq).symm
    · rw [h0, map_zsmul, hε]
      exact hy

/-! ### The minimal model -/

namespace LocalFamily

variable {ι : Type u} [LinearOrder ι] {S : Set (Finset ι)} [S.OrdConnected] [Finite S]

open Module.End (Homology homologyGrading) in
/-- **The minimal model.** Over a field a bounded complex of diagrams `M` is homotopy equivalent to
a family whose modules are the cohomologies of the complexes `M I`, with a strictly local
differential. The modules of this family are the direct sums of their parts of degree `n`. By
`FaceDiagram.LocalFamily.HomotopyEquivalent.nonempty_iso` and
`FaceDiagram.LocalFamily.derivedObjectIso` its object of the derived category is `M`. -/
theorem exists_minimalModel {F : Type u} [Field F]
    (M : CochainComplex (S ⥤ ModuleCat.{u} F) ℤ) (a b : ℤ) [M.IsStrictlyGE a] [M.IsStrictlyLE b] :
    ∃ X : LocalFamily S F, IsStrictlyLocal X.D ∧ HomotopyEquivalent X (ofComplex M) ∧
      (∀ I, DirectSum.IsInternal (X.grading I)) ∧
        ∀ I n, Nonempty (X.grading I n ≃ₗ[F] (M.asFunctor.obj I).homology n) := by
  classical
  have hGE (I : S) : CochainComplex.IsStrictlyGE (M.asFunctor.obj I) a :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun q hq => (M.isZero_of_isStrictlyGE a q hq).obj I
  have hLE (I : S) : CochainComplex.IsStrictlyLE (M.asFunctor.obj I) b :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun q hq => (M.isZero_of_isStrictlyLE b q hq).obj I
  have h𝒯 (I : S) : DirectSum.IsInternal ((ofComplex M).grading I) :=
    isInternal_prodGrading (M.asFunctor.obj I) a b
  obtain ⟨d, π, j, k, h, hd, ⟨hπ, hj, hk⟩, h1, h2, h3, h4⟩ :=
    (ofComplex M).isLocal_D.exists_minimalModel (ofComplex M).D_mul_self h𝒯
      (ofComplex M).hasDegree_D
  let X : LocalFamily S F :=
    { obj I := Homology (diagMap (ofComplex M).D I)
      grading I := homologyGrading ((ofComplex M).grading I) (diagMap (ofComplex M).D I)
      D := d
      isLocal_D := hd.isLocal
      hasDegree_D := h1
      D_mul_self := h.mul_self_right }
  refine ⟨X, hd, .symm ⟨π, ⟨hπ, h2⟩, j, ⟨hj, h3⟩, k, ⟨hk, h4⟩, 0, Submodule.zero_mem _,
    h.isHomotopyEquiv⟩, fun I => ?_, fun I n => ?_⟩
  · exact ((ofComplex M).hasDegree_D.diagMap I).isInternal_homologyGrading (h𝒯 I)
      (((ofComplex M).isLocal_D.diagMap_comp (ofComplex M).isLocal_D I).symm.trans (by
        rw [show (ofComplex M).D ∘ₗ (ofComplex M).D = 0 from (ofComplex M).D_mul_self]; rfl))
  · obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, (ε : ℤ) = (-1) ^ (#I.1 + 1) := ⟨(-1) ^ (#I.1 + 1), by simp⟩
    refine nonempty_homologyGrading_equiv (M.asFunctor.obj I) ε ?_ n
    rw [hε]
    exact diagMap_totalCobd _ I

/-- The isomorphism of the rings of shifted endomorphisms is linear. -/
private theorem congr_algebraMap {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {R : Type*} [CommRing R] [Linear R C]
    [∀ n : ℤ, (shiftFunctor C n).Linear R] {A B : C} (e : A ≅ B) (r : R) :
    ShiftedEnd.congr e (algebraMap R _ r) = algebraMap R _ r := by
  have h (A : C) : algebraMap R (ShiftedEnd A) r = ShiftedEnd.ofHom (r • 𝟙 A) := by
    rw [Algebra.algebraMap_eq_smul_one, ← ShiftedEnd.smul_ofHom, ShiftedEnd.ofHom_id]
  rw [h, h, ShiftedEnd.congr_ofHom, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    e.inv_hom_id]

/-- **The shifted endomorphisms of a bounded complex of diagrams** `M` over a field are the
cohomology algebra of the local endomorphisms of a minimal model of `M`. -/
theorem exists_minimalModel_algEquiv {F : Type u} [Field F]
    [HasDerivedCategory.{v} (S ⥤ ModuleCat.{u} F)]
    (M : CochainComplex (S ⥤ ModuleCat.{u} F) ℤ) (a b : ℤ) [M.IsStrictlyGE a] [M.IsStrictlyLE b] :
    ∃ X : LocalFamily S F, IsStrictlyLocal X.D ∧ (∀ I, DirectSum.IsInternal (X.grading I)) ∧
      (∀ I n, Nonempty (X.grading I n ≃ₗ[F] (M.asFunctor.obj I).homology n)) ∧
        Nonempty (EndCohomology X ≃ₐ[F] ShiftedEnd (DerivedCategory.Q.obj M)) := by
  have (q : ℤ) (J : S) : Injective ((M.X q).obj J) := injective_of_isSemisimpleRing _
  obtain ⟨X, h1, h2, h3, h4⟩ := exists_minimalModel M a b
  obtain ⟨e⟩ := h2.nonempty_iso
  exact ⟨X, h1, h3, h4, ⟨(endEquiv a b h2).trans
    (AlgEquiv.ofCommutes (ShiftedEnd.congr (e ≪≫ (derivedObjectIso M).symm))
      (congr_algebraMap _))⟩⟩

end LocalFamily

end FaceDiagram
