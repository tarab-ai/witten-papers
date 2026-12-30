/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.CechExt
import Geomlib.Sheaves.LocalFamilyExt
import Geomlib.Sheaves.LocalFamilyExtension

/-!
# The cohomology of the total complex in the derived category

Let `K` be a finite simplicial complex and `M` a complex of diagrams of injective modules on the
faces of `K`, bounded below. The cohomology of the total complex of `M` in degree `n` is the group
of the shifted morphisms of degree `n` from the constant diagram to `M` in the derived category of
the diagrams. For a single diagram this is `FaceDiagram.cechHomologyEquivExt`.

The proof is for a family `X` of graded modules with a local differential in place of `M`, see
`Geomlib.Sheaves.LocalFamily`. The value of a local map from the constant diagram to `X` at the
cochain `1` is an element of the product of the modules of `X`. Every cycle is the value of a closed
local map, and a closed local map is a boundary if its value is a boundary.

## Main definitions

* `FaceDiagram.LocalFamily.totalClass M n`: the class of a cycle of the total complex.
* `FaceDiagram.LocalFamily.constHomClass M n`: the class of a closed local map from the constant
  diagram to `M`, as a shifted morphism from the constant diagram to `M`.
* `FaceDiagram.LocalFamily.totalHomologyEquiv M a n`: the isomorphism.

## Main results

* `FaceDiagram.LocalFamily.exists_closedHom_one_eq`,
  `FaceDiagram.LocalFamily.mem_boundaryHom_iff_one`: the local maps from the constant diagram and
  their values at the cochain `1`.
* `FaceDiagram.LocalFamily.totalHomologyEquiv_class`: the isomorphism maps the class of the value of
  a closed local map `f` to the class of `f`.
-/

open CategoryTheory LinearMap Finset

universe v u

namespace FaceDiagram

variable {ι : Type u} [LinearOrder ι] {R : Type u} [CommRing R]

namespace LocalFamily

/-! ### Local maps from the constant diagram -/

section Constant

variable {K : PreAbstractSimplicialComplex ι} {X : LocalFamily K.faces R} {n : ℤ}

omit [LinearOrder ι] in
private theorem singleton_mem {J : K.faces} {v : ι} (hv : v ∈ J.1) : {v} ∈ K.faces :=
  (K.isRelLowerSet_faces J.2).2 (singleton_subset_iff.2 hv) (singleton_nonempty v)

/-- The constant diagram has contractions onto the multiples of the cochain with the value `1` at
all vertices. -/
theorem contractibleBelow_constDiagram (J : K.faces) :
    ContractibleBelow (ofDiagram (constDiagram R K)) (R ∙ oneCochain R K) J := by
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces J.2).1
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_homotopy_const (R := R) hv (singleton_mem hv)
  refine ⟨h, fun x => ⟨_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
    fun I hI => h1 x I hI⟩, fun w hw I _ => ?_,
      fun x hx I hI => h2 x _ (fun I' hI' _ => hx I' hI') I hI rfl, h3⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  exact congrFun ((map_smul h c _).trans ((congrArg _ h4).trans (smul_zero c))) I

private theorem D_mem (w) (hw : w ∈ (R ∙ oneCochain R K : Submodule R (Cochain _))) :
    (ofDiagram (constDiagram R K)).D w ∈ (R ∙ oneCochain R K : Submodule R (Cochain _)) := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have h1 : cobd _ (c • oneCochain R K) = 0 := by rw [map_smul, cobd_oneCochain, smul_zero]
  exact (congrArg (· ∈ (R ∙ oneCochain R K : Submodule R (Cochain _))) h1).mpr
    (Submodule.zero_mem _)

/-- A closed local map from the constant diagram that is zero at the cochain `1` is `[D, g]` for a
local map `g` that is zero at the cochain `1`. -/
private theorem exists_bracket_eq_of_one [Finite K.faces]
    {f : (ofDiagram (constDiagram R K)).Total →ₗ[R] X.Total}
    (hf : f ∈ closedHom (ofDiagram (constDiagram R K)) X n) (h : f (oneCochain R K) = 0) :
    ∃ g ∈ localHom (ofDiagram (constDiagram R K)) X (n - 1),
      bracket _ _ (n - 1) g = f ∧ g (oneCochain R K) = 0 := by
  obtain ⟨g, hg, hgf, h1⟩ := exists_bracket_eq isUpperSet_univ
    (fun J _ => contractibleBelow_constDiagram J) D_mem hf (fun I hI => absurd (Set.mem_univ I) hI)
      fun w hw => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
        exact (map_smul f c _).trans ((congrArg _ h).trans (smul_zero c))
  exact ⟨g, hg, hgf, h1 _ (Submodule.mem_span_singleton_self _)⟩

/-- Every element of degree `n` is the value of a local map of degree `n` at the cochain `1`. -/
private theorem exists_localHom_one_eq {y : X.Total} (hy : y ∈ X.totalGrading n) :
    ∃ f ∈ localHom (ofDiagram (constDiagram R K)) X n, f (oneCochain R K) = y := by
  choose v hv using fun J : K.faces => (K.isRelLowerSet_faces J.2).1
  let f : (ofDiagram (constDiagram R K)).Total →ₗ[R] X.Total := LinearMap.pi fun J =>
    (LinearMap.toSpanSingleton R _ (y J)) ∘ₗ coeffAt R ⟨{v J}, singleton_mem (hv J)⟩
  have hf (x : Cochain (constDiagram R K)) (J : K.faces) :
      f x J = coeffAt R ⟨{v J}, singleton_mem (hv J)⟩ x • y J := rfl
  refine ⟨f, ⟨fun x J hx => ?_, fun d x hx => mem_piGrading_iff.2 fun J => ?_⟩, funext fun J => ?_⟩
  · have h1 : coeffAt R ⟨{v J}, singleton_mem (hv J)⟩ x = 0 :=
      hx _ (singleton_subset_iff.2 (hv J))
    rw [hf x J, h1, zero_smul]
  · rw [hf x J]
    by_cases hd : d = 0
    · subst hd
      rw [zero_add]
      exact Submodule.smul_mem _ _ (mem_piGrading_iff.1 hy J)
    · have h1 : coeffAt R ⟨{v J}, singleton_mem (hv J)⟩ x = 0 :=
        mem_cochains_iff.1 hx ⟨{v J}, singleton_mem (hv J)⟩ (by simpa [dim] using Ne.symm hd)
      rw [h1, zero_smul]
      exact Submodule.zero_mem _
  · have h1 : coeffAt R ⟨{v J}, singleton_mem (hv J)⟩ (oneCochain R K) = 1 :=
      oneCochain_apply (I := ⟨{v J}, singleton_mem (hv J)⟩) (by simp [dim])
    rw [hf _ J, h1, one_smul]

private theorem bracket_one (f : (ofDiagram (constDiagram R K)).Total →ₗ[R] X.Total) :
    bracket _ _ n f (oneCochain R K) = X.D (f (oneCochain R K)) := by
  refine (bracket_apply f _).trans (sub_eq_self.2 ?_)
  exact (congrArg _ ((congrArg f cobd_oneCochain).trans (map_zero f))).trans (zsmul_zero _)

/-- The value of a closed local map at the cochain `1` is a cycle. -/
theorem one_mem_of_mem_closedHom {f : (ofDiagram (constDiagram R K)).Total →ₗ[R] X.Total}
    (hf : f ∈ closedHom (ofDiagram (constDiagram R K)) X n) :
    f (oneCochain R K) ∈ X.totalGrading n ⊓ ker X.D := by
  refine ⟨?_, (bracket_one f).symm.trans (LinearMap.congr_fun hf.2 _)⟩
  have h1 := hf.1.2 0 (oneCochain R K)
    (mem_cochains_iff.2 fun I hI => oneCochain_apply_of_ne hI)
  rwa [zero_add] at h1

variable [Finite K.faces]

/-- **Every cycle is the value of a closed local map** from the constant diagram at the cochain `1`.
-/
theorem exists_closedHom_one_eq {y : X.Total} (hy : y ∈ X.totalGrading n) (h : X.D y = 0) :
    ∃ f ∈ closedHom (ofDiagram (constDiagram R K)) X n, f (oneCochain R K) = y := by
  obtain ⟨f, hf, rfl⟩ := exists_localHom_one_eq hy
  obtain ⟨g, hg, hgf, h1⟩ := exists_bracket_eq_of_one
    ⟨bracket_mem_localHom rfl hf, bracket_bracket rfl f⟩ ((bracket_one f).trans h)
  have h2 : n + 1 - 1 = n := by omega
  refine ⟨f - g, ⟨Submodule.sub_mem _ hf (h2 ▸ hg), ?_⟩, ?_⟩
  · refine (map_sub _ f g).trans (sub_eq_zero.2 (hgf.symm.trans ?_))
    rw [h2]
  · exact (congrArg (f (oneCochain R K) - ·) h1).trans (sub_zero _)

/-- **A closed local map from the constant diagram is a boundary if and only if its value** at the
cochain `1` is a boundary. -/
theorem mem_boundaryHom_iff_one {f : (ofDiagram (constDiagram R K)).Total →ₗ[R] X.Total}
    (hf : f ∈ closedHom (ofDiagram (constDiagram R K)) X n) :
    f ∈ boundaryHom (ofDiagram (constDiagram R K)) X n ↔
      ∃ y ∈ X.totalGrading (n - 1), X.D y = f (oneCochain R K) := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    have h1 := hg.2 0 (oneCochain R K) (mem_cochains_iff.2 fun I hI => oneCochain_apply_of_ne hI)
    rw [zero_add] at h1
    exact ⟨_, h1, (bracket_one g).symm⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨g, hg, rfl⟩ := exists_localHom_one_eq hy
    have h1 : bracket _ X (n - 1) g ∈ boundaryHom (ofDiagram (constDiagram R K)) X n := ⟨g, hg, rfl⟩
    obtain ⟨g', hg', h2, -⟩ := exists_bracket_eq_of_one
      (Submodule.sub_mem _ hf (boundaryHom_le_closedHom h1))
      (sub_eq_zero.2 (h.symm.trans (bracket_one g).symm))
    rw [← sub_add_cancel f (bracket _ X (n - 1) g)]
    exact Submodule.add_mem _ ⟨g', hg', h2⟩ h1

end Constant

/-! ### The cohomology of the total complex -/

/-- Two surjective linear maps with the same kernel. -/
private noncomputable def equivOfKerEq {A B C : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : A →ₗ[R] C}
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : ∀ x, f x = 0 ↔ g x = 0) :
    B ≃ₗ[R] C :=
  (f.quotKerEquivOfSurjective hf).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (Submodule.ext fun x => mem_ker.trans ((h x).trans mem_ker.symm))
      ≪≫ₗ g.quotKerEquivOfSurjective hg

omit [LinearOrder ι] in
private theorem equivOfKerEq_apply {A B C : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : A →ₗ[R] C}
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : ∀ x, f x = 0 ↔ g x = 0) (x : A) :
    equivOfKerEq hf hg h (f x) = g x := by
  have h1 : (f.quotKerEquivOfSurjective hf).symm (f x) = Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  rw [equivOfKerEq, LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1]
  rfl

section Total

variable {K : PreAbstractSimplicialComplex ι}
  (M : CochainComplex (K.faces ⥤ ModuleCat.{u} R) ℤ) (n : ℤ)

/-- The class in the cohomology of the total complex of an element `x` of degree `n` with `D x = 0`.
-/
noncomputable def totalClass : ↥((ofComplex M).totalGrading n ⊓ ker (ofComplex M).D) →ₗ[R]
    (totalFunctor.obj M.asFunctor).homology n :=
  gradedComplexClass (hD := hasDegree_totalCobd_prodD M.asFunctor)
    (hDD := totalCobd_prodD_mul_self M.asFunctor) n

theorem totalClass_surjective : Function.Surjective (totalClass M n) :=
  surjective_gradedComplexClass

variable {M n} in
theorem totalClass_eq_zero_iff {x : ↥((ofComplex M).totalGrading n ⊓ ker (ofComplex M).D)} :
    totalClass M n x = 0 ↔ ∃ y ∈ (ofComplex M).totalGrading (n - 1), (ofComplex M).D y = x :=
  gradedComplexClass_eq_zero_iff

variable [Finite K.faces]

/-- The value of a closed local map at the cochain `1`, as a cycle of the total complex. -/
private noncomputable def oneCycle : closedHom (ofDiagram (constDiagram R K)) (ofComplex M) n →ₗ[R]
    ↥((ofComplex M).totalGrading n ⊓ ker (ofComplex M).D) where
  toFun f := ⟨f.1 (oneCochain R K), one_mem_of_mem_closedHom f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The class of this cycle in the cohomology of the total complex. -/
private noncomputable def oneClass : closedHom (ofDiagram (constDiagram R K)) (ofComplex M) n →ₗ[R]
    (totalFunctor.obj M.asFunctor).homology n :=
  totalClass M n ∘ₗ oneCycle M n

private theorem oneClass_surjective : Function.Surjective (oneClass (R := R) M n) := fun z => by
  obtain ⟨y, hy⟩ := totalClass_surjective M n z
  obtain ⟨f, hf, h⟩ := exists_closedHom_one_eq (X := ofComplex M) y.2.1 y.2.2
  exact ⟨⟨f, hf⟩, (congrArg (totalClass M n) (Subtype.ext h)).trans hy⟩

private theorem oneClass_eq_zero_iff
    {f : closedHom (ofDiagram (constDiagram R K)) (ofComplex M) n} :
    oneClass M n f = 0 ↔ f.1 ∈ boundaryHom _ (ofComplex M) n :=
  totalClass_eq_zero_iff.trans (mem_boundaryHom_iff_one f.2).symm

variable [HasDerivedCategory.{v} (K.faces ⥤ ModuleCat.{u} R)]

/-- The class of a closed local map from the constant diagram to a complex of diagrams `M`, as a
shifted morphism from the constant diagram to `M`. -/
noncomputable def constHomClass : closedHom (ofDiagram (constDiagram R K)) (ofComplex M) n →ₗ[R]
    ShiftedHom ((DerivedCategory.singleFunctor _ 0).obj (constDiagram R K))
      (DerivedCategory.Q.obj M) n :=
  (Linear.homCongr R (derivedObjectDiagramIso (constDiagram R K)).symm
    ((shiftFunctor _ n).mapIso (derivedObjectIso M).symm)).toLinearMap ∘ₗ
      homClass (ofDiagram (constDiagram R K)) (ofComplex M) n

theorem constHomClass_apply (f : closedHom (ofDiagram (constDiagram R K)) (ofComplex M) n) :
    constHomClass M n f = (derivedObjectDiagramIso (constDiagram R K)).hom ≫
      homClass (ofDiagram (constDiagram R K)) (ofComplex M) n f ≫ (derivedObjectIso M).inv⟦n⟧' :=
  (Linear.homCongr_apply R _ _ _).trans (Category.assoc _ _ _)

end Total

section TotalEquiv

variable {K : PreAbstractSimplicialComplex ι} [Finite K.faces]
  [HasDerivedCategory.{v} (K.faces ⥤ ModuleCat.{u} R)]
  (M : CochainComplex (K.faces ⥤ ModuleCat.{u} R) ℤ) (a : ℤ) [M.IsStrictlyGE a]
  [∀ (q : ℤ) (J : K.faces), Injective ((M.X q).obj J)] (n : ℤ)

include a in
private theorem constHomClass_surjective : Function.Surjective (constHomClass (R := R) M n) :=
  (Linear.homCongr R _ _).surjective.comp
    (homClass_surjective 0 0 a (homotopyEquivalent_ofDiagram _) (.refl _) n)

include a in
private theorem constHomClass_eq_zero_iff
    {f : closedHom (ofDiagram (constDiagram R K)) (ofComplex M) n} :
    constHomClass M n f = 0 ↔ f.1 ∈ boundaryHom _ (ofComplex M) n :=
  (map_eq_zero_iff _ (Linear.homCongr R _ _).injective).trans
    (homClass_eq_zero_iff 0 0 a (homotopyEquivalent_ofDiagram _) (.refl _) f)

/-- **The cohomology of the total complex** is the group of the shifted morphisms from the constant
diagram `R`. Here `M` is a complex of diagrams of injective modules that is bounded below. -/
noncomputable def totalHomologyEquiv : (totalFunctor.obj M.asFunctor).homology n ≃ₗ[R]
    ShiftedHom ((DerivedCategory.singleFunctor _ 0).obj (constDiagram R K))
      (DerivedCategory.Q.obj M) n :=
  equivOfKerEq (oneClass_surjective M n) (constHomClass_surjective M a n) fun _ =>
    (oneClass_eq_zero_iff M n).trans (constHomClass_eq_zero_iff M a n).symm

/-- The isomorphism `totalHomologyEquiv` maps the class of the value of a closed local map `f` at
the cochain `1` to the class of `f`. By `FaceDiagram.LocalFamily.exists_closedHom_one_eq` every
cohomology class is of this form. -/
theorem totalHomologyEquiv_class (f : closedHom (ofDiagram (constDiagram R K)) (ofComplex M) n) :
    totalHomologyEquiv M a n (totalClass M n ⟨f.1 (oneCochain R K),
      one_mem_of_mem_closedHom f.2⟩) = constHomClass M n f :=
  equivOfKerEq_apply (oneClass_surjective M n) (constHomClass_surjective M a n) _ f

end TotalEquiv

end LocalFamily

end FaceDiagram
