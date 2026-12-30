/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.AcyclicSheaf
import Geomlib.Sheaves.CocycleClass
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Complexes of acyclic objects and complexes of sheaves

Let `A` be a bounded below cochain complex in an abelian category with enough injectives, and let
all objects `Aᵖ` be acyclic for an object `P`. Then the shifted morphisms from `P` to `A` in the
derived category are the cocycles `P ⟶ Aⁿ` modulo the coboundaries. For the sheaf `P_V` of an open
set `V` this says that the cohomology of `V` with coefficients in a complex `A` of sheaves is the
cohomology of the complex of the sections on `V`. The proof compares `A` with a complex of injective
objects. It is the proof for a resolution; no spectral sequence is needed.

## Main definitions

* `CochainComplex.HomComplex.Cocycle.map`: the image of a cocycle under an additive functor.
* `DerivedCategory.homClass f`: the class of a morphism `f : P ⟶ Aⁿ` with `f ≫ d = 0`.
* `ModuleSheaf.sectionD`, `ModuleSheaf.closedSections`: the differential of a complex of sheaves on
  the sections on `V`, and the closed sections.
* `ModuleSheaf.sectionClass V n`: the class of a closed section of degree `n` on `V`, as a linear
  map.
* `ModuleSheaf.cochainApply z V`: the action of a cochain on the sections on `V`.

## Main results

* `CochainComplex.exists_comp_d_eq_of_acyclic`: if `K` is an exact, bounded below complex of objects
  that are acyclic for `P`, then `Hom(P, K)` is exact.
* `DerivedCategory.exists_homClass_eq` and `DerivedCategory.homClass_eq_zero_iff`: the theorem of
  the first paragraph.
* `ModuleSheaf.sectionClass_surjective` and `ModuleSheaf.sectionClass_eq_zero_iff`: the theorem for
  the sheaves `P_V`.
* `ModuleSheaf.sectionClass_res`, `ModuleSheaf.sectionClass_cochainApply`: the class is compatible
  with the restriction to smaller open sets and with the action of cocycles, without a sign. There
  is no condition on the complexes.
* `ModuleSheaf.quasiIso_sections`: a quasi-isomorphism between bounded below complexes of acyclic
  sheaves is a quasi-isomorphism on the sections.
* `ModuleSheaf.quasiIso_of_local`: a local criterion for quasi-isomorphisms of complexes of sheaves,
  and `ModuleSheaf.quasiIso_mkHomFromSingle_of_local`: the case of a resolution of one sheaf.
* `CochainComplex.HomComplex.Cocycle.derivedClass_map`: the class of the image of a cocycle under an
  exact functor is the image of its class.
-/

open CategoryTheory Limits TopologicalSpace Opposite Abelian DerivedCategory
open CochainComplex.HomComplex

universe w w' v u

/-! ### Exact complexes of acyclic objects -/

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {P : C} {K : CochainComplex C ℤ}

/-- The short exact sequence `0 → Zᵖ → Kᵖ → Zᵖ⁺¹ → 0` of an exact complex. -/
private theorem shortExact_cycles (hK : K.Acyclic) (p q : ℤ) (hq : p + 1 = q) :
    (ShortComplex.mk (K.iCycles p) (K.toCycles p q)
      (by rw [← cancel_mono (K.iCycles q)]; simp)).ShortExact := by
  have hp : (ComplexShape.up ℤ).prev q = p := by simp [← hq]
  let φ : ShortComplex.mk (K.iCycles p) (K.toCycles p q)
      (by rw [← cancel_mono (K.iCycles q)]; simp) ⟶
        ShortComplex.mk (K.iCycles p) (K.d p q) (K.iCycles_d p q) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := K.iCycles q }
  have h1 : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have h2 : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have h3 : Mono φ.τ₃ := inferInstanceAs (Mono (K.iCycles q))
  exact
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
        (ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel p q (by simp [hq])))
      epi_g := by
        subst hp
        exact (hK q).epi_toCycles }

variable [HasExt.{w'} C]

/-- The cycles of an exact, bounded below complex of acyclic objects are acyclic. -/
private theorem isExtAcyclic_cycles (hK : K.Acyclic) (a : ℤ) [K.IsStrictlyGE a]
    (h : ∀ p, IsExtAcyclic.{w'} P (K.X p)) (p : ℤ) : IsExtAcyclic.{w'} P (K.cycles p) := by
  rcases lt_or_ge p a with hp | hp
  · have h1 : IsZero (K.cycles p) := (K.isZero_of_isStrictlyGE a p hp).of_mono (K.iCycles p)
    have := h1.injective
    exact .of_injective _ _
  · induction p, hp using Int.leInduction with
    | base =>
      have h1 : IsZero (K.cycles (a - 1)) :=
        (K.isZero_of_isStrictlyGE a (a - 1)).of_mono (K.iCycles (a - 1))
      have := h1.injective
      exact .quotient (shortExact_cycles hK (a - 1) a (by simp)) (.of_injective _ _) (h _)
    | succ p hp ih => exact .quotient (shortExact_cycles hK p (p + 1) rfl) ih (h p)

/-- **If `K` is an exact, bounded below complex of acyclic objects, then `Hom(P, K)` is exact.** -/
theorem exists_comp_d_eq_of_acyclic (hK : K.Acyclic) (a : ℤ) [K.IsStrictlyGE a]
    (h : ∀ p, IsExtAcyclic.{w'} P (K.X p)) {p q r : ℤ} (hq : p + 1 = q) (hr : q + 1 = r)
    (f : P ⟶ K.X q) (hf : f ≫ K.d q r = 0) : ∃ g : P ⟶ K.X p, g ≫ K.d p q = f := by
  obtain ⟨g, hg⟩ := (isExtAcyclic_cycles hK a h p).exists_comp_eq (shortExact_cycles hK p q hq)
    (K.liftCycles f r (by simp [hr]) hf)
  refine ⟨g, ?_⟩
  have h1 := congrArg (· ≫ K.iCycles q) hg
  simpa using h1

variable {A J : CochainComplex C ℤ} (j : A ⟶ J) [Mono j] [QuasiIso j] (a : ℤ) [J.IsStrictlyGE a]
  (hA : ∀ p, IsExtAcyclic.{w'} P (A.X p)) (hJ : ∀ p, IsExtAcyclic.{w'} P (J.X p))

include a hA hJ

/-- An element of `Hom(P, J)` with a differential that comes from `A` comes itself from `A`, up to a
coboundary. -/
private theorem exists_eq_add_of_comp_d_eq {p q r : ℤ} (hq : p + 1 = q) (hr : q + 1 = r)
    (y : P ⟶ J.X q) (z : P ⟶ A.X r) (hy : y ≫ J.d q r = z ≫ j.f r) :
    ∃ (s : P ⟶ A.X q) (b : P ⟶ J.X p), s ≫ A.d q r = z ∧ y = s ≫ j.f q + b ≫ J.d p q := by
  let S : ShortComplex (CochainComplex C ℤ) := .mk j (cokernel.π j) (cokernel.condition j)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel j }
  have hS' (p : ℤ) := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS p
  have hK : S.X₃.Acyclic := hS.acyclic_X₃ ‹_›
  have h3 (p : ℤ) : IsExtAcyclic.{w'} P (S.X₃.X p) := .quotient (hS' p) (hA p) (hJ p)
  have : S.X₃.IsStrictlyGE a := (isStrictlyGE_iff _ _).2 fun i hi =>
    have := (hS' i).epi_g
    (J.isZero_of_isStrictlyGE a i hi).of_epi (S.g.f i)
  have h0 : j.f r ≫ S.g.f r = 0 := (S.map (HomologicalComplex.eval C _ r)).zero
  obtain ⟨c, hc⟩ := exists_comp_d_eq_of_acyclic hK a h3 hq hr (y ≫ S.g.f q) (by
    rw [Category.assoc, S.g.comm, reassoc_of% hy, h0, comp_zero])
  obtain ⟨b, rfl⟩ := (hA p).exists_comp_eq (hS' p) c
  have := (hS' q).mono_f
  have h4 : (y - b ≫ J.d p q) ≫ S.g.f q = 0 := by
    rw [Preadditive.sub_comp, ← hc, sub_eq_zero, Category.assoc, Category.assoc]
    exact congrArg (b ≫ ·) (S.g.comm p q)
  let s : P ⟶ A.X q := (hS' q).exact.lift _ h4
  have hs : s ≫ j.f q = y - b ≫ J.d p q := (hS' q).exact.lift_f _ h4
  refine ⟨s, b, ?_, by rw [hs, sub_add_cancel]⟩
  have := (hS' r).mono_f
  refine (cancel_mono ((S.map (HomologicalComplex.eval C _ r)).f)).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (j.comm q r).symm).trans ?_)
  rw [reassoc_of% hs, Preadditive.sub_comp, hy, Category.assoc, J.d_comp_d, comp_zero, sub_zero]
  rfl

end CochainComplex

/-! ### The classes of the cocycles -/

namespace CochainComplex.HomComplex.Cocycle

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

theorem derivedClass_postcomp {K L N : CochainComplex C ℤ} {n : ℤ} (z : Cocycle K L n) (φ : L ⟶ N) :
    derivedClass (z.postcomp φ) = derivedClass z ≫ (Q.map φ)⟦n⟧' := by
  rw [← ShiftedHom.comp_mk₀ _ (0 : ℤ) rfl, ← derivedClass_ofHom, ← derivedClass_comp (add_zero n)]
  congr 1

section Map

universe v' u' w''

variable {D : Type u'} [Category.{v'} D] [Abelian D] {K L : CochainComplex C ℤ} {n : ℤ}

omit [HasDerivedCategory.{w} C] in
/-- The image of a cocycle under an additive functor. -/
noncomputable def map (z : Cocycle K L n) (Φ : C ⥤ D) [Φ.Additive] :
    Cocycle ((Φ.mapHomologicalComplex (.up ℤ)).obj K) ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n :=
  .mk (z.1.map Φ) (n + 1) rfl (by
    rw [δ_map, z.δ_eq_zero]
    exact Cochain.ext _ _ fun p q h => Φ.map_zero _ _)

omit [HasDerivedCategory.{w} C] in
theorem map_v (z : Cocycle K L n) (Φ : C ⥤ D) [Φ.Additive] {p q : ℤ} (h : p + n = q) :
    (z.map Φ).1.v p q h = Φ.map (z.1.v p q h) := rfl

omit [HasDerivedCategory.{w} C] in
private theorem equivHomShift_symm_map (z : Cocycle K L n) (Φ : C ⥤ D) [Φ.Additive] :
    (equivHomShift.symm (z.map Φ) : ShiftedHom _ _ n) = ShiftedHom.map
      (equivHomShift.symm z : ShiftedHom K L n) (Φ.mapHomologicalComplex (.up ℤ)) := by
  ext p
  simp [equivHomShift_symm_apply, ShiftedHom.map,
    Cochain.rightShift_v _ _ _ (zero_add n) p p (add_zero p) (p + n) rfl]
  rfl

/-- **The class of the image of a cocycle under an exact functor is the image of the class**, up to
the isomorphisms `Φ (Q K) ≅ Q (Φ K)`. -/
theorem derivedClass_map [HasDerivedCategory.{w''} D] (z : Cocycle K L n) (Φ : C ⥤ D) [Φ.Additive]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] :
    Φ.mapDerivedCategoryFactors.hom.app K ≫ (z.map Φ).derivedClass =
      z.derivedClass.map Φ.mapDerivedCategory ≫ (Φ.mapDerivedCategoryFactors.hom.app L)⟦n⟧' := by
  have h := ShiftedHom.map_naturality (equivHomShift.symm z : ShiftedHom K L n)
    Φ.mapDerivedCategoryFactors.hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map,
    ← equivHomShift_symm_map] at h
  exact h.symm

end Map

variable [HasExt.{w'} C] [EnoughInjectives C] {P : C} {A : CochainComplex C ℤ} (a : ℤ)
  [A.IsStrictlyGE a] {n : ℤ}

include a

/-- Let `A` be bounded below, and let the objects `A.X p` be acyclic for `P`. **Every shifted
morphism from `P` to `A` in the derived category is the class of a cocycle.** -/
theorem derivedClass_surjective_of_isExtAcyclic (hA : ∀ p, IsExtAcyclic.{w'} P (A.X p)) :
    Function.Surjective
      (derivedClass : Cocycle ((CochainComplex.singleFunctor C 0).obj P) A n → _) := by
  intro x
  obtain ⟨J, j, _, _, hJ, _⟩ := Plus.modelCategoryQuillen.exists_mono_quasiIso_injective A (a - 1) a
  have := isKInjective_of_injective J (a - 1)
  obtain ⟨z, hz⟩ := derivedClass_surjective (x ≫ (Q.map j)⟦n⟧')
  obtain ⟨y, hy, rfl⟩ := fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  obtain ⟨s, b, hs, rfl⟩ := exists_eq_add_of_comp_d_eq j (a - 1) hA (fun p => .of_injective _ _)
    (sub_add_cancel n 1) rfl y 0 (by rw [hy, zero_comp])
  refine ⟨fromSingleMk s (zero_add n) (n + 1) rfl hs, ?_⟩
  rw [← cancel_mono ((Q.map j)⟦n⟧'), ← hz, ← derivedClass_postcomp, ← fromSingleMk_postcomp,
    fromSingleMk_add _ _ _ _ _ (by rw [Category.assoc, j.comm, reassoc_of% hs, zero_comp])
      (by rw [Category.assoc, J.d_comp_d, comp_zero]), derivedClass_add, left_eq_add]
  exact derivedClass_eq_zero ((fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (n - 1)
    (sub_add_cancel n 1)).2 ⟨b, rfl⟩)

/-- **Only the coboundaries have the class zero.** -/
theorem derivedClass_eq_zero_iff_of_isExtAcyclic (hA : ∀ p, IsExtAcyclic.{w'} P (A.X p))
    {z : Cocycle ((CochainComplex.singleFunctor C 0).obj P) A n} :
    derivedClass z = 0 ↔ z ∈ coboundaries _ _ n := by
  refine ⟨fun h => ?_, derivedClass_eq_zero⟩
  obtain ⟨J, j, _, _, hJ, _⟩ := Plus.modelCategoryQuillen.exists_mono_quasiIso_injective A (a - 1) a
  have := isKInjective_of_injective J (a - 1)
  obtain ⟨s, hs, rfl⟩ := fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  have h1 : derivedClass ((fromSingleMk s (zero_add n) (n + 1) rfl hs).postcomp j) = 0 := by
    rw [derivedClass_postcomp, h, zero_comp]
  rw [derivedClass_eq_zero_iff, ← fromSingleMk_postcomp,
    fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (n - 1) (sub_add_cancel n 1)] at h1
  obtain ⟨b, hb⟩ := h1
  obtain ⟨t, -, ht, -⟩ := exists_eq_add_of_comp_d_eq j (a - 1) hA (fun p => .of_injective _ _)
    (sub_add_cancel (n - 1) 1) (sub_add_cancel n 1) b s hb
  exact (fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (n - 1) (sub_add_cancel n 1)).2 ⟨t, ht⟩

end CochainComplex.HomComplex.Cocycle

/-! ### The classes of the morphisms `P ⟶ Aⁿ` -/

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] {P : C}
  {A B : CochainComplex C ℤ} {n : ℤ}

/-- **The class of a morphism** `f : P ⟶ Aⁿ` with `f ≫ d = 0`: the shifted morphism from `P` to `A`
in the derived category that is given by the cocycle `f`. -/
noncomputable def homClass (f : P ⟶ A.X n) (hf : f ≫ A.d n (n + 1) = 0) :
    ShiftedHom ((singleFunctor C 0).obj P) (Q.obj A) n :=
  (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf).derivedClass

theorem homClass_add (f g : P ⟶ A.X n) (hf : f ≫ A.d n (n + 1) = 0) (hg : g ≫ A.d n (n + 1) = 0) :
    homClass (f + g) (by rw [Preadditive.add_comp, hf, hg, add_zero]) =
      homClass f hf + homClass g hg :=
  (congrArg _ (Cocycle.fromSingleMk_add f g _ _ _ hf hg)).trans (Cocycle.derivedClass_add _ _)

theorem homClass_smul {R : Type*} [CommRing R] [Linear R C] (c : R) (f : P ⟶ A.X n)
    (hf : f ≫ A.d n (n + 1) = 0) :
    homClass (c • f) (by rw [Linear.smul_comp, hf, smul_zero]) = c • homClass f hf :=
  (congrArg _ (Cocycle.fromSingleMk_smul c f _ _ _ hf)).trans (Cocycle.derivedClass_smul _ _)

/-- The class of a coboundary is zero. There is no condition on `P` and on the complex. -/
theorem homClass_eq_zero {f : P ⟶ A.X n} (hf : f ≫ A.d n (n + 1) = 0) (g : P ⟶ A.X (n - 1))
    (h : g ≫ A.d (n - 1) n = f) : homClass f hf = 0 :=
  Cocycle.derivedClass_eq_zero
    ((Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ _ (sub_add_cancel n 1)).2 ⟨g, h⟩)

theorem homClass_precomp {P' : C} (g : P' ⟶ P) (f : P ⟶ A.X n) (hf : f ≫ A.d n (n + 1) = 0) :
    homClass (g ≫ f) (by rw [Category.assoc, hf, comp_zero]) =
      (singleFunctor C 0).map g ≫ homClass f hf :=
  (congrArg _ (Cocycle.fromSingleMk_precomp g f _ _ _ hf)).trans (Cocycle.derivedClass_precomp _ _)

theorem homClass_postcomp (f : P ⟶ A.X n) (hf : f ≫ A.d n (n + 1) = 0) (φ : A ⟶ B) :
    homClass (f ≫ φ.f n) (by rw [Category.assoc, φ.comm, reassoc_of% hf, zero_comp]) =
      homClass f hf ≫ (Q.map φ)⟦n⟧' :=
  (congrArg _ (Cocycle.fromSingleMk_postcomp f _ _ _ hf φ)).trans
    (Cocycle.derivedClass_postcomp _ _)

/-- The class of a morphism to the complex that consists of one object `G` is the morphism
itself. -/
theorem homClass_single {G : C} (f : P ⟶ G) :
    homClass (A := (CochainComplex.singleFunctor C 0).obj G) (n := 0)
      (f ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 G).inv)
      ((HomologicalComplex.isZero_single_obj_X _ _ _ _ one_ne_zero).eq_of_tgt _ _) =
      ShiftedHom.mk₀ 0 rfl ((singleFunctor C 0).map f) := by
  refine Eq.trans ?_ (Cocycle.derivedClass_ofHom ((CochainComplex.singleFunctor C 0).map f))
  refine congrArg Cocycle.derivedClass (Cocycle.ext (Cochain.ext _ _ fun q q' h => ?_))
  obtain rfl : q = q' := (add_zero q).symm.trans h
  rcases eq_or_ne q 0 with rfl | hq
  · refine (Cochain.fromSingleMk_v _ _).trans (Eq.trans ?_ (Cochain.ofHom_v _ _).symm)
    exact (HomologicalComplex.single_map_f_self (.up ℤ) 0 f).symm
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hq).eq_of_src _ _

omit [HasDerivedCategory.{w} C] in
theorem comp_v_comp_d_eq_zero {d m : ℤ} (h : n + d = m) (z : Cocycle A B d) (f : P ⟶ A.X n)
    (hf : f ≫ A.d n (n + 1) = 0) : (f ≫ z.1.v n m h) ≫ B.d m (m + 1) = 0 := by
  have h1 := Cochain.congr_v (z.δ_eq_zero (d + 1)) n (m + 1) (by lia)
  rw [δ_v d (d + 1) rfl _ _ _ _ m (n + 1) (by lia) rfl, Cochain.zero_v] at h1
  rw [Category.assoc, eq_neg_of_add_eq_zero_left h1, Preadditive.comp_neg, Linear.comp_units_smul,
    reassoc_of% hf, zero_comp, smul_zero, neg_zero]

/-- The composition with the class of a cocycle, without a sign. -/
theorem homClass_comp_derivedClass {d m : ℤ} (h : n + d = m) (z : Cocycle A B d) (f : P ⟶ A.X n)
    (hf : f ≫ A.d n (n + 1) = 0) :
    homClass (f ≫ z.1.v n m h) (comp_v_comp_d_eq_zero h z f hf) =
      (homClass f hf).comp z.derivedClass ((add_comm d n).trans h) := by
  have h1 : Cocycle.fromSingleMk (f ≫ z.1.v n m h) (zero_add m) (m + 1) rfl
      (comp_v_comp_d_eq_zero h z f hf) =
        (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf).comp z h := by
    ext1
    refine (Cochain.fromSingleEquiv (zero_add m)).injective ?_
    simp [Cochain.fromSingleEquiv, Cochain.comp_v _ _ h 0 n m (zero_add n) h]
  exact (congrArg _ h1).trans (Cocycle.derivedClass_comp h _ z)

section Acyclic

variable [HasExt.{w'} C] [EnoughInjectives C] (a : ℤ) [A.IsStrictlyGE a]
  (hA : ∀ p, IsExtAcyclic.{w'} P (A.X p))

include a hA

/-- If `A` is bounded below and the objects `A.X p` are acyclic for `P`, then every shifted morphism
from `P` to `A` is the class of a morphism `P ⟶ Aⁿ`. -/
theorem exists_homClass_eq (x : ShiftedHom ((singleFunctor C 0).obj P) (Q.obj A) n) :
    ∃ (f : P ⟶ A.X n) (hf : f ≫ A.d n (n + 1) = 0), homClass f hf = x := by
  obtain ⟨z, rfl⟩ := Cocycle.derivedClass_surjective_of_isExtAcyclic a hA x
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  exact ⟨f, hf, rfl⟩

/-- In the same situation the class is zero only for the morphisms `g ≫ d`. -/
theorem homClass_eq_zero_iff {f : P ⟶ A.X n} (hf : f ≫ A.d n (n + 1) = 0) :
    homClass f hf = 0 ↔ ∃ g : P ⟶ A.X (n - 1), g ≫ A.d (n - 1) n = f :=
  (Cocycle.derivedClass_eq_zero_iff_of_isExtAcyclic a hA).trans
    (Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ _ (sub_add_cancel n 1))

end Acyclic

end DerivedCategory

/-! ### Quasi-isomorphisms of complexes of modules -/

/-- A morphism of complexes of modules is a quasi-isomorphism if every cycle of the target is the
image of a cycle up to a boundary, and every cycle whose image is a boundary is a boundary. -/
theorem CochainComplex.quasiIso_of_forall_exists {R : Type u} [Ring R]
    {K L : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L)
    (h₁ : ∀ n (y : L.X n), L.d n (n + 1) y = 0 →
      ∃ x : K.X n, K.d n (n + 1) x = 0 ∧ ∃ u, y = φ.f n x + L.d (n - 1) n u)
    (h₂ : ∀ n (x : K.X n), K.d n (n + 1) x = 0 → (∃ u, φ.f n x = L.d (n - 1) n u) →
      ∃ u, x = K.d (n - 1) n u) : QuasiIso φ := by
  have hi (D : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) : Function.Injective (D.iCycles n) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hc (D : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) (y : D.cycles n) :
      D.d n (n + 1) (D.iCycles n y) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  have ht (D : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) (u : D.X (n - 1)) :
      D.iCycles n (D.toCycles (n - 1) n u) = D.d (n - 1) n u := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_i]
  have hm (n : ℤ) (y : K.cycles n) :
      L.iCycles n (HomologicalComplex.cyclesMap φ n y) = φ.f n (K.iCycles n y) := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply]
  have hπ (n : ℤ) (y : K.cycles n) : HomologicalComplex.homologyMap φ n (K.homologyπ n y) =
      L.homologyπ n (HomologicalComplex.cyclesMap φ n y) := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  have hl (n : ℤ) (y : K.X n) (hy : K.d n (n + 1) y = 0) : ∃ y', K.iCycles n y' = y :=
    (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_f_is_kernel
      (.mk _ _ (K.iCycles_d n (n + 1))) (K.cyclesIsKernel n (n + 1) (by simp))) y hy
  have hb (D : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) (y : D.cycles n) :
      D.homologyπ n y = 0 ↔ ∃ u, D.iCycles n y = D.d (n - 1) n u := by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨u, hu⟩ := (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
        (.mk _ _ (D.toCycles_comp_homologyπ (n - 1) n))
          (D.homologyIsCokernel (n - 1) n (by simp))) y h
      exact ⟨u, (congrArg _ hu.symm).trans (ht D n u)⟩
    · rintro ⟨u, hu⟩
      rw [hi D n (hu.trans (ht D n u).symm), ← ModuleCat.comp_apply,
        HomologicalComplex.toCycles_comp_homologyπ]
      rfl
  refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap φ n).2 ?_⟩
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun c => ?_⟩
  · refine (injective_iff_map_eq_zero (HomologicalComplex.homologyMap φ n).hom).2 fun c h => ?_
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).1 inferInstance c
    obtain ⟨u, hu⟩ := (hb L n _).1 ((hπ n y).symm.trans h)
    exact (hb K n y).2 (h₂ n _ (hc K n y) ⟨u, (hm n y).symm.trans hu⟩)
  · obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).1 inferInstance c
    obtain ⟨x, hx, u, hu⟩ := h₁ n _ (hc L n y)
    obtain ⟨x, rfl⟩ := hl n x hx
    refine ⟨K.homologyπ n x, (hπ n x).trans (sub_eq_zero.1 ?_)⟩
    rw [← map_sub]
    refine (hb L n _).2 ⟨-u, ?_⟩
    rw [map_sub, hm, hu, map_neg]
    abel

/-! ### Sections of complexes of sheaves -/

namespace ModuleSheaf

section Local

variable {k : Type u} [Ring k] {X : TopCat.{u}} (A B : CochainComplex (ModuleSheaf k X) ℤ)

/-- The differential of a complex of sheaves on the sections on `V`. -/
noncomputable def sectionD (V : Opens X) (p q : ℤ) :
    (A.X p).obj.obj (op V) →ₗ[k] (A.X q).obj.obj (op V) :=
  ((A.d p q).hom.app (op V)).hom

/-- The closed sections of degree `n` on `V`. -/
noncomputable def closedSections (V : Opens X) (n : ℤ) : Submodule k ((A.X n).obj.obj (op V)) :=
  LinearMap.ker (sectionD A V n (n + 1))

variable {A B}

theorem sectionD_res {U V : Opens X} (h : U ≤ V) (p q : ℤ) (s : (A.X p).obj.obj (op V)) :
    sectionD A U p q ((A.X p).res h s) = (A.X q).res h (sectionD A V p q s) :=
  app_res (A.d p q) h s

theorem sectionD_sectionD (V : Opens X) (p q r : ℤ) (s : (A.X p).obj.obj (op V)) :
    sectionD A V q r (sectionD A V p q s) = 0 :=
  (ConcreteCategory.comp_apply _ _ _).symm.trans
    (congrArg (fun φ : A.X p ⟶ A.X r => φ.hom.app (op V) s) (A.d_comp_d p q r))

theorem sectionD_mem_closedSections (V : Opens X) (p n : ℤ) (s : (A.X p).obj.obj (op V)) :
    sectionD A V p n s ∈ closedSections A V n := sectionD_sectionD V p n (n + 1) s

theorem res_mem_closedSections {U V : Opens X} (h : U ≤ V) {n : ℤ}
    {s : (A.X n).obj.obj (op V)} (hs : s ∈ closedSections A V n) :
    (A.X n).res h s ∈ closedSections A U n :=
  (sectionD_res h _ _ s).trans ((congrArg _ hs).trans (map_zero _))

theorem app_sectionD (φ : A ⟶ B) (V : Opens X) (p q : ℤ) (s : (A.X p).obj.obj (op V)) :
    (φ.f q).hom.app (op V) (sectionD A V p q s) = sectionD B V p q ((φ.f p).hom.app (op V) s) :=
  (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((congrArg (fun ψ : A.X p ⟶ B.X q => ψ.hom.app (op V) s) (φ.comm p q).symm).trans
      (ConcreteCategory.comp_apply _ _ _))

section Germ

variable (K L : ModuleSheaf k X) {x : X} {V : Opens X}

/-- The germ of a section. -/
private noncomputable def germ (hx : x ∈ V) (s : K.obj.obj (op V)) : (stalk k x).obj K :=
  K.presheaf.germ V x hx s

private theorem exists_germ_eq (t : (stalk k x).obj K) :
    ∃ (V : Opens X) (hx : x ∈ V) (s : K.obj.obj (op V)), germ K hx s = t :=
  K.presheaf.exists_germ_eq t

private theorem exists_germ_eq_of_mem (hx : x ∈ V) (t : (stalk k x).obj K) :
    ∃ (U : Opens X) (_ : U ≤ V) (hx : x ∈ U) (s : K.obj.obj (op U)), germ K hx s = t := by
  obtain ⟨U, hU, hxU, s, hs⟩ := K.presheaf.exists_le_germ_eq t hx
  exact ⟨U, hU, hxU, s, hs⟩

variable {K L}

private theorem germ_res {U : Opens X} (h : U ≤ V) (hx : x ∈ U) (s : K.obj.obj (op V)) :
    germ K hx (K.res h s) = germ K (h hx) s :=
  K.presheaf.germ_res_apply (homOfLE h) x hx s

private theorem exists_res_eq_res (hx : x ∈ V) {s t : K.obj.obj (op V)}
    (h : germ K hx s = germ K hx t) :
    ∃ (U : Opens X) (hU : U ≤ V), x ∈ U ∧ K.res hU s = K.res hU t := by
  obtain ⟨W, hxW, i, i', hW⟩ := K.presheaf.germ_eq x hx hx s t h
  exact ⟨W, leOfHom i, hxW, hW⟩

private theorem stalk_map_germ (φ : K ⟶ L) (hx : x ∈ V) (s : K.obj.obj (op V)) :
    (stalk k x).map φ (germ K hx s) = germ L hx (φ.hom.app (op V) s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply V x hx φ.hom s

/-- Near `x` a section with a closed germ is closed. -/
private theorem exists_res_mem_closedSections {n : ℤ} (hx : x ∈ V) (s : (A.X n).obj.obj (op V))
    (h : (stalk k x).map (A.d n (n + 1)) (germ _ hx s) = 0) :
    ∃ (U : Opens X) (hU : U ≤ V), x ∈ U ∧ (A.X n).res hU s ∈ closedSections A U n := by
  have h1 : germ (A.X (n + 1)) hx (sectionD A V n (n + 1) s) = germ _ hx 0 := by
    refine (stalk_map_germ (A.d n (n + 1)) hx s).symm.trans (h.trans ?_)
    exact (map_zero ((A.X (n + 1)).presheaf.germ V x hx).hom).symm
  obtain ⟨U, hU, hxU, h2⟩ := exists_res_eq_res hx h1
  exact ⟨U, hU, hxU, (sectionD_res hU _ _ s).trans (h2.trans (map_zero _))⟩

end Germ

/-- **A local criterion**: a morphism of complexes of sheaves is a quasi-isomorphism if, near every
point, every closed section of `B` is the image of a closed section of `A` up to an exact one, and
every closed section of `A` with an exact image is exact. -/
theorem quasiIso_of_local (φ : A ⟶ B)
    (h₁ : ∀ (n : ℤ) (V : Opens X), ∀ x ∈ V, ∀ b ∈ closedSections B V n,
      ∃ (U : Opens X) (h : U ≤ V), x ∈ U ∧ ∃ a ∈ closedSections A U n, ∃ c,
        (B.X n).res h b = (φ.f n).hom.app (op U) a + sectionD B U (n - 1) n c)
    (h₂ : ∀ (n : ℤ) (V : Opens X), ∀ x ∈ V, ∀ a ∈ closedSections A V n,
      (∃ c, (φ.f n).hom.app (op V) a = sectionD B V (n - 1) n c) →
        ∃ (U : Opens X) (h : U ≤ V), x ∈ U ∧ ∃ c, (A.X n).res h a = sectionD A U (n - 1) n c) :
    QuasiIso φ := by
  have hS : JointlyReflectIsomorphisms (stalk k : X → _) :=
    ⟨fun f h => (isIso_iff_stalk f).2 h⟩
  refine (hS.quasiIso_iff φ).2 fun x => CochainComplex.quasiIso_of_forall_exists _ ?_ ?_
  · intro n y hy
    obtain ⟨V, hx, b, rfl⟩ := exists_germ_eq (B.X n) y
    obtain ⟨V', hV', hx', hb⟩ := exists_res_mem_closedSections hx b hy
    obtain ⟨U, hU, hxU, a, ha, c, hc⟩ := h₁ n V' x hx' _ hb
    refine ⟨germ (A.X n) hxU a, ?_, germ (B.X (n - 1)) hxU c, ?_⟩
    · refine (stalk_map_germ (A.d n (n + 1)) hxU a).trans ?_
      exact (congrArg _ ha).trans (map_zero ((A.X (n + 1)).presheaf.germ U x hxU).hom)
    · rw [← germ_res hV' hx' b, ← germ_res hU hxU, hc]
      refine (map_add ((B.X n).presheaf.germ U x hxU).hom _ _).trans ?_
      exact congrArg₂ (· + ·) (stalk_map_germ (φ.f n) hxU a).symm
        (stalk_map_germ (B.d (n - 1) n) hxU c).symm
  · rintro n y hy ⟨u, hu⟩
    obtain ⟨V, hx, a, rfl⟩ := exists_germ_eq (A.X n) y
    obtain ⟨V', hV', hx', ha⟩ := exists_res_mem_closedSections hx a hy
    obtain ⟨W, hW, hxW, c, rfl⟩ := exists_germ_eq_of_mem (B.X (n - 1)) hx' u
    have h1 : germ (B.X n) hxW ((φ.f n).hom.app (op W) ((A.X n).res (hW.trans hV') a)) =
        germ (B.X n) hxW (sectionD B W (n - 1) n c) := by
      refine (stalk_map_germ (φ.f n) hxW _).symm.trans ?_
      rw [germ_res]
      exact hu.trans (stalk_map_germ (B.d (n - 1) n) hxW c)
    obtain ⟨W', hW', hxW', h2⟩ := exists_res_eq_res hxW h1
    obtain ⟨U, hU, hxU, c', hc'⟩ := h₂ n W' x hxW' _
      (res_mem_closedSections (hW'.trans hW) ha) ⟨(B.X (n - 1)).res hW' c, by
        rw [sectionD_res, ← h2, ← app_res, res_res, res_res]⟩
    refine ⟨germ (A.X (n - 1)) hxU c', ?_⟩
    refine Eq.trans ?_ (stalk_map_germ (A.d (n - 1) n) hxU c').symm
    rw [← germ_res (hU.trans (hW'.trans (hW.trans hV'))) hxU a]
    refine congrArg (germ (A.X n) hxU) (Eq.trans ?_ hc')
    rw [res_res, res_res]

/-- **A local criterion for resolutions.** Let `φ : K ⟶ A⁰` be a morphism with `φ ≫ d = 0`, and let
the complex `A` be zero in the negative degrees. If, near every point, a section of `K` with the
image zero is zero, a closed section of `A` of degree 0 is in the image of `φ`, and a closed section
of positive degree is exact, then `φ` is a quasi-isomorphism from `K` to `A`. -/
theorem quasiIso_mkHomFromSingle_of_local {K : ModuleSheaf k X} (φ : K ⟶ A.X 0)
    (hφ : ∀ n, (ComplexShape.up ℤ).Rel 0 n → φ ≫ A.d 0 n = 0) (hA : ∀ n < 0, IsZero (A.X n))
    (h₀ : ∀ (V : Opens X), ∀ x ∈ V, ∀ s : K.obj.obj (op V), φ.hom.app (op V) s = 0 →
      ∃ (U : Opens X) (h : U ≤ V), x ∈ U ∧ K.res h s = 0)
    (h₁ : ∀ (V : Opens X), ∀ x ∈ V, ∀ b ∈ closedSections A V 0,
      ∃ (U : Opens X) (h : U ≤ V), x ∈ U ∧ ∃ s, (A.X 0).res h b = φ.hom.app (op U) s)
    (h₂ : ∀ n > 0, ∀ (V : Opens X), ∀ x ∈ V, ∀ b ∈ closedSections A V n,
      ∃ (U : Opens X) (h : U ≤ V), x ∈ U ∧ ∃ c, (A.X n).res h b = sectionD A U (n - 1) n c) :
    QuasiIso (HomologicalComplex.mkHomFromSingle φ hφ) := by
  let e : ((HomologicalComplex.single (ModuleSheaf k X) (.up ℤ) 0).obj K).X 0 ≅ K :=
    HomologicalComplex.singleObjXSelf _ _ _
  have hK {n : ℤ} (hn : n ≠ 0) :
      IsZero (((HomologicalComplex.single (ModuleSheaf k X) (.up ℤ) 0).obj K).X n) :=
    HomologicalComplex.isZero_single_obj_X _ _ _ _ hn
  have he {V : Opens X} (s) : e.inv.hom.app (op V) (e.hom.hom.app (op V) s) = s :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans (congrArg (fun ψ :
      ((HomologicalComplex.single (ModuleSheaf k X) (.up ℤ) 0).obj K).X 0 ⟶ _ =>
        ψ.hom.app (op V) s) e.hom_inv_id)
  have hf {V : Opens X} (s) : ((HomologicalComplex.mkHomFromSingle φ hφ).f 0).hom.app (op V) s =
      φ.hom.app (op V) (e.hom.hom.app (op V) s) :=
    (congrArg (fun ψ : ((HomologicalComplex.single (ModuleSheaf k X) (.up ℤ) 0).obj K).X 0 ⟶ _ =>
      ψ.hom.app (op V) s) (HomologicalComplex.mkHomFromSingle_f φ hφ)).trans
        (ConcreteCategory.comp_apply _ _ _)
  have he' {V : Opens X} (s) : e.hom.hom.app (op V) (e.inv.hom.app (op V) s) = s :=
    (ConcreteCategory.comp_apply _ _ _).symm.trans
      (congrArg (fun ψ : K ⟶ K => ψ.hom.app (op V) s) e.inv_hom_id)
  refine quasiIso_of_local _ (fun n V x hx b hb => ?_) fun n V x hx a ha ⟨c, hc⟩ => ?_
  · rcases lt_trichotomy n 0 with hn | rfl | hn
    · exact ⟨V, le_rfl, hx, 0, zero_mem _, 0, section_eq_of_isZero (hA n hn) _ _⟩
    · obtain ⟨U, hU, hxU, s, hs⟩ := h₁ V x hx b hb
      refine ⟨U, hU, hxU, e.inv.hom.app (op U) s, section_eq_of_isZero (hK one_ne_zero) _ _, 0, ?_⟩
      rw [map_zero, add_zero, hf, he', hs]
    · obtain ⟨U, hU, hxU, c, hc⟩ := h₂ n hn V x hx b hb
      exact ⟨U, hU, hxU, 0, zero_mem _, c, by rw [map_zero, zero_add, hc]⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [section_eq_of_isZero (hA (0 - 1) (by lia)) c 0, map_zero, hf] at hc
      obtain ⟨U, hU, hxU, h⟩ := h₀ V x hx _ hc
      refine ⟨U, hU, hxU, 0, ?_⟩
      rw [map_zero, ← he a, ← app_res, h, map_zero]
    · exact ⟨V, le_rfl, hx, 0, section_eq_of_isZero (hK hn) _ _⟩

end Local

section Class

variable {k : Type u} [CommRing k] {X : TopCat.{u}} {A B : CochainComplex (ModuleSheaf k X) ℤ}
  {V : Opens X} {n : ℤ}

/-- The morphism from `P_V` to a sheaf that is given by the image of a section. -/
private theorem freeHomEquiv_symm_app {K L : ModuleSheaf k X} (φ : K ⟶ L) (s : K.obj.obj (op V)) :
    freeHomEquiv.symm (φ.hom.app (op V) s) = freeHomEquiv.symm s ≫ φ := by
  refine (AddEquiv.symm_apply_eq _).2 ((freeHomEquiv_comp _ _).trans ?_).symm
  rw [AddEquiv.apply_symm_apply]

private theorem mem_closedSections_iff {s : (A.X n).obj.obj (op V)} :
    s ∈ closedSections A V n ↔ freeHomEquiv.symm s ≫ A.d n (n + 1) = 0 := by
  rw [← freeHomEquiv_symm_app, AddEquiv.symm_apply_eq, map_zero]
  rfl

private theorem freeHomEquiv_symm_comp_d (s : closedSections A V n) :
    freeHomEquiv.symm s.1 ≫ A.d n (n + 1) = 0 := mem_closedSections_iff.1 s.2

variable [HasDerivedCategory.{w} (ModuleSheaf k X)]

variable (V n) in
/-- **The class of a closed section** of degree `n` on `V`: an element of the cohomology of `V` with
coefficients in the complex `A`, that is, a shifted morphism from `P_V` to `A`. -/
noncomputable def sectionClass : closedSections A V n →ₗ[k]
    ShiftedHom ((singleFunctor (ModuleSheaf k X) 0).obj ((free k X).obj V)) (Q.obj A) n where
  toFun s := homClass (freeHomEquiv.symm s.1) (freeHomEquiv_symm_comp_d s)
  map_add' s t := by
    refine Eq.trans ?_ (homClass_add _ _ _ _)
    congr 1
    exact map_add freeHomEquiv.symm s.1 t.1
  map_smul' c s := by
    refine Eq.trans ?_ (homClass_smul _ _ _)
    congr 1
    exact (AddEquiv.symm_apply_eq _).2 (congrArg (c • ·) (freeHomEquiv.apply_symm_apply s.1).symm)

theorem sectionClass_apply (s : closedSections A V n) : sectionClass V n s =
    homClass (freeHomEquiv.symm s.1) (freeHomEquiv_symm_comp_d s) := rfl

/-- The class of an exact section is zero. There is no condition on the complex. -/
theorem sectionClass_eq_zero {s : closedSections A V n} (t : (A.X (n - 1)).obj.obj (op V))
    (h : sectionD A V (n - 1) n t = s.1) : sectionClass V n s = 0 :=
  homClass_eq_zero _ (freeHomEquiv.symm t) ((freeHomEquiv_symm_app (A.d (n - 1) n) t).symm.trans
    (congrArg _ h))

/-- The class is compatible with the restriction to smaller open sets. There is no condition on the
complex. -/
theorem sectionClass_res {U : Opens X} (h : U ≤ V) (s : closedSections A V n) :
    sectionClass U n ⟨(A.X n).res h s.1, res_mem_closedSections h s.2⟩ =
      (singleFunctor (ModuleSheaf k X) 0).map ((free k X).map (homOfLE h)) ≫
        sectionClass V n s := by
  rw [sectionClass_apply, sectionClass_apply, ← homClass_precomp]
  congr 1
  refine (AddEquiv.symm_apply_eq _).2 ((freeHomEquiv_map_comp (homOfLE h) _).trans ?_).symm
  rw [AddEquiv.apply_symm_apply]
  rfl

/-- The application of a cochain of degree `d` to a section. -/
noncomputable def cochainApply {d : ℤ} (z : Cochain A B d) (V : Opens X) (p q : ℤ) (h : p + d = q) :
    (A.X p).obj.obj (op V) →ₗ[k] (B.X q).obj.obj (op V) :=
  ((z.v p q h).hom.app (op V)).hom

omit [HasDerivedCategory.{w} (ModuleSheaf k X)] in
private theorem freeHomEquiv_symm_cochainApply {d m : ℤ} (h : n + d = m) (z : Cochain A B d)
    (s : (A.X n).obj.obj (op V)) :
    freeHomEquiv.symm (cochainApply z V n m h s) = freeHomEquiv.symm s ≫ z.v n m h :=
  freeHomEquiv_symm_app (z.v n m h) s

omit [HasDerivedCategory.{w} (ModuleSheaf k X)] in
/-- A cocycle maps closed sections to closed sections. -/
theorem cochainApply_mem_closedSections {d m : ℤ} (h : n + d = m) (z : Cocycle A B d)
    {s : (A.X n).obj.obj (op V)} (hs : s ∈ closedSections A V n) :
    cochainApply z.1 V n m h s ∈ closedSections B V m := by
  rw [mem_closedSections_iff, freeHomEquiv_symm_cochainApply]
  exact comp_v_comp_d_eq_zero h z _ (mem_closedSections_iff.1 hs)

/-- **The action on sections.** A cocycle `z` of degree `d` from `A` to `B` acts on the closed
sections, and the class of `z s` is the class of `s` composed with the class of `z`. There is no
condition, and no sign. -/
theorem sectionClass_cochainApply {d m : ℤ} (h : n + d = m) (z : Cocycle A B d)
    (s : closedSections A V n) :
    sectionClass V m ⟨cochainApply z.1 V n m h s.1, cochainApply_mem_closedSections h z s.2⟩ =
      (sectionClass V n s).comp z.derivedClass ((add_comm d n).trans h) := by
  rw [sectionClass_apply, sectionClass_apply, ← homClass_comp_derivedClass h]
  congr 1
  exact freeHomEquiv_symm_cochainApply h z.1 s.1

omit [HasDerivedCategory.{w} (ModuleSheaf k X)] in
theorem app_mem_closedSections (φ : A ⟶ B) {s : (A.X n).obj.obj (op V)}
    (hs : s ∈ closedSections A V n) : (φ.f n).hom.app (op V) s ∈ closedSections B V n :=
  (app_sectionD φ V n (n + 1) s).symm.trans ((congrArg _ hs).trans (map_zero _))

/-- The class is natural in the complex. -/
theorem sectionClass_app (φ : A ⟶ B) (s : closedSections A V n) :
    sectionClass V n ⟨(φ.f n).hom.app (op V) s.1, app_mem_closedSections φ s.2⟩ =
      sectionClass V n s ≫ (Q.map φ)⟦n⟧' := by
  rw [sectionClass_apply, sectionClass_apply, ← homClass_postcomp]
  congr 1
  exact freeHomEquiv_symm_app (φ.f n) s.1

section Acyclic

variable (a : ℤ) [A.IsStrictlyGE a] (hA : ∀ p, IsExtAcyclic.{u} ((free k X).obj V) (A.X p))

include a hA

/-- **The cohomology of `V` with coefficients in `A`** is the cohomology of the complex of the
sections on `V`, if `A` is bounded below and consists of acyclic sheaves. -/
theorem sectionClass_surjective : Function.Surjective (sectionClass (A := A) V n) := by
  intro x
  obtain ⟨f, hf, rfl⟩ := exists_homClass_eq a hA x
  have h1 := freeHomEquiv.symm_apply_apply f
  refine ⟨⟨freeHomEquiv f, mem_closedSections_iff.2 (by rw [h1, hf])⟩, ?_⟩
  rw [sectionClass_apply]
  congr 1

/-- The closed sections with the class zero are the exact ones. -/
theorem sectionClass_eq_zero_iff {s : closedSections A V n} :
    sectionClass V n s = 0 ↔ ∃ t, sectionD A V (n - 1) n t = s.1 := by
  rw [sectionClass_apply, homClass_eq_zero_iff a hA]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨freeHomEquiv g, (freeHomEquiv_comp g (A.d (n - 1) n)).symm.trans ?_⟩
    rw [hg, AddEquiv.apply_symm_apply]
  · rintro ⟨t, ht⟩
    exact ⟨freeHomEquiv.symm t, (freeHomEquiv_symm_app (A.d (n - 1) n) t).symm.trans
      (congrArg _ ht)⟩

end Acyclic

section QuasiIso

variable (a b : ℤ) [A.IsStrictlyGE a] [B.IsStrictlyGE b]
  (hA : ∀ p, IsExtAcyclic.{u} ((free k X).obj V) (A.X p))
  (hB : ∀ p, IsExtAcyclic.{u} ((free k X).obj V) (B.X p)) (φ : A ⟶ B) [QuasiIso φ]

include a b hA hB

omit [HasDerivedCategory.{w} (ModuleSheaf k X)] in
/-- Let `φ` be a quasi-isomorphism between bounded below complexes of acyclic sheaves. Every closed
section of `B` on `V` is the image of a closed section of `A` on `V` up to an exact one. -/
theorem exists_eq_app_add_sectionD {y : (B.X n).obj.obj (op V)} (hy : y ∈ closedSections B V n) :
    ∃ x ∈ closedSections A V n, ∃ c, y = (φ.f n).hom.app (op V) x + sectionD B V (n - 1) n c := by
  let := HasDerivedCategory.standard (ModuleSheaf k X)
  let y' : closedSections B V n := ⟨y, hy⟩
  obtain ⟨x, hx⟩ := sectionClass_surjective a hA (sectionClass V n y' ≫ (inv (Q.map φ))⟦n⟧')
  have h1 : sectionClass V n (y' - ⟨_, app_mem_closedSections φ x.2⟩) = 0 := by
    rw [map_sub, sectionClass_app, hx, Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id]
    simp
  obtain ⟨t, ht⟩ := (sectionClass_eq_zero_iff b hB).1 h1
  exact ⟨x.1, x.2, t, (sub_eq_iff_eq_add'.1 ht.symm)⟩

omit [HasDerivedCategory.{w} (ModuleSheaf k X)] in
/-- Let `φ` be a quasi-isomorphism between bounded below complexes of acyclic sheaves. A closed
section of `A` on `V` is exact on `V` if its image is exact on `V`. -/
theorem exists_eq_sectionD_of_app {x : (A.X n).obj.obj (op V)} (hx : x ∈ closedSections A V n)
    (h : ∃ c, (φ.f n).hom.app (op V) x = sectionD B V (n - 1) n c) :
    ∃ c, x = sectionD A V (n - 1) n c := by
  let := HasDerivedCategory.standard (ModuleSheaf k X)
  obtain ⟨u, hu⟩ := h
  let x' : closedSections A V n := ⟨x, hx⟩
  have h1 : sectionClass V n ⟨_, app_mem_closedSections φ x'.2⟩ = 0 :=
    (sectionClass_eq_zero_iff b hB).2 ⟨u, hu.symm⟩
  rw [sectionClass_app, Preadditive.IsIso.comp_right_eq_zero] at h1
  obtain ⟨t, ht⟩ := (sectionClass_eq_zero_iff a hA).1 h1
  exact ⟨t, ht.symm⟩

omit [HasDerivedCategory.{w} (ModuleSheaf k X)] in
/-- A quasi-isomorphism between bounded below complexes of acyclic sheaves is a quasi-isomorphism on
the sections on `V`. -/
theorem quasiIso_sections :
    QuasiIso ((((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj
      (op V)).mapHomologicalComplex (.up ℤ)).map φ) :=
  CochainComplex.quasiIso_of_forall_exists _
    (fun _ _ hy => exists_eq_app_add_sectionD a b hA hB φ hy)
    fun _ _ hx h => exists_eq_sectionD_of_app a b hA hB φ hx h

end QuasiIso

end Class

end ModuleSheaf
