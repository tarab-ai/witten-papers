/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalFamilyClass
import Geomlib.Sheaves.DiagramDevissage

/-!
# The values of a family with a local differential

A family `X` of graded modules with a local differential, see `Geomlib.Sheaves.LocalFamily`, has an
object of the derived category of diagrams, `X.derivedObject`. Its value at a set `L` is the
complex `X L` with the diagonal part `X L → X L` of the differential, and the class of a closed
local map `f` acts on the values through the diagonal part `X L → Y L` of `f`. The components
`X I → Y L` with `I < L` are not seen by the values.

The object is given by the complex of diagrams whose value at `L` is the module of the local maps
from `corep R L` to `X`. The comparison is the evaluation: a local map `g` is mapped to the
component of `g 1` at `L`. It is a surjective morphism of complexes with an exact kernel.

If the differential is strictly local, its diagonal part is zero, and the cohomology of the value at
`L` is the graded module `X L` itself.

## Main definitions

* `FaceDiagram.LocalFamily.valueComplex X L`: the complex `X L`.
* `FaceDiagram.LocalFamily.evalValue X L`: the evaluation, from the value at `L` of the resolution
  of `X` to `X L`.
* `FaceDiagram.LocalFamily.derivedValueIso X L`: the isomorphism between the value at `L` of the
  object of `X` and the complex `X L`.
* `FaceDiagram.LocalFamily.valueCohomologyEquiv`: the cohomology of the value at `L`, for a strictly
  local differential.

## Main results

* `FaceDiagram.LocalFamily.quasiIso_evalValue`: the evaluation is a quasi-isomorphism, for every
  family on a finite set `S`.
* `FaceDiagram.LocalFamily.homClass_map_derivedEvaluation`: the class of a closed local map acts on
  the values through its diagonal part.
* `FaceDiagram.LocalFamily.shiftMap_valueCohomologyEquiv`: the action on the cohomology of the
  values, for strictly local differentials. There is no sign with respect to
  `FaceDiagram.LocalFamily.valueCohomologyEquiv`.
-/

open CategoryTheory LinearMap Finset

universe w₁ w₂ u

section ZeroDifferential

open CochainComplex DerivedCategory HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w₁} C]

/-- The cohomology of a complex with the differential zero. -/
noncomputable def CochainComplex.isoHomologyOfZero {K : CochainComplex C ℤ}
    (hK : ∀ i j, K.d i j = 0) (q : ℤ) : K.X q ≅ (homologyFunctor C q).obj (Q.obj K) :=
  (K.iCyclesIso q (q + 1) (by simp) (hK _ _)).symm ≪≫
    K.isoHomologyπ (q - 1) q (by simp) (hK _ _) ≪≫ (homologyFunctorFactors C q).symm.app K

omit [HasDerivedCategory.{w₁} C] in
/-- The components of the morphism of complexes of a cocycle. No sign occurs. -/
private theorem CochainComplex.equivHomShift_symm_f {K L : CochainComplex C ℤ} {n : ℤ}
    (z : HomComplex.Cocycle K L n) (p : ℤ) :
    (HomComplex.Cocycle.equivHomShift.symm z).f p = z.1.v p (p + n) rfl := by
  simp [HomComplex.Cocycle.equivHomShift_symm_apply,
    HomComplex.Cochain.rightShift_v _ _ _ (zero_add n) p p (add_zero p) (p + n) rfl]

/-- The action of a cocycle on the cohomology, for complexes with the differential zero. No sign
occurs. -/
theorem CochainComplex.isoHomologyOfZero_shiftMap {K L : CochainComplex C ℤ}
    (hK : ∀ i j, K.d i j = 0) (hL : ∀ i j, L.d i j = 0) {n : ℤ} (z : HomComplex.Cocycle K L n)
    {q q' : ℤ} (h : n + q = q') : (isoHomologyOfZero hK q).hom ≫
      (homologyFunctor C 0).shiftMap z.derivedClass q q' h =
        z.1.v q q' ((add_comm q n).trans h) ≫ (isoHomologyOfZero hL q').hom := by
  have h1 := shiftMap_homologyFunctor_map_Q (HomComplex.Cocycle.equivHomShift.symm z) q q' h
  have h2 (M : CochainComplex C ℤ) (hM : ∀ i j, M.d i j = 0) (i : ℤ) :
      (isoHomologyOfZero hM i).hom =
        M.liftCycles (𝟙 _) (i + 1) (by simp) (by rw [hM, Limits.comp_zero]) ≫
          M.homologyπ i ≫ (homologyFunctorFactors C i).inv.app M := by
    refine congrArg (· ≫ _) ((cancel_mono (M.iCycles i)).1 ?_)
    rw [liftCycles_i]
    exact M.iCyclesIso_inv_hom_id i (i + 1) (by simp) (hM _ _)
  have h3 : K.liftCycles (𝟙 _) (q + 1) (by simp) (by rw [hK, Limits.comp_zero]) ≫ K.homologyπ q ≫
      (HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftMap
        (HomComplex.Cocycle.equivHomShift.symm z) q q' h = z.1.v q q' ((add_comm q n).trans h) ≫
          L.liftCycles (𝟙 _) (q' + 1) (by simp) (by rw [hL, Limits.comp_zero]) ≫
            L.homologyπ q' := by
    rw [Functor.shiftMap]
    change K.liftCycles _ _ _ _ ≫ K.homologyπ q ≫ homologyMap _ q ≫ _ = _
    rw [homologyπ_naturality_assoc, liftCycles_comp_cyclesMap_assoc,
      liftCycles_shift_homologyπ_assoc _ _ _ _ _ q' h (q' + 1) (by simp), Iso.inv_hom_id_app]
    obtain rfl : q' = q + n := by omega
    refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
    rw [comp_liftCycles_assoc]
    refine congrArg (· ≫ _) ((cancel_mono (L.iCycles _)).1 ?_)
    rw [liftCycles_i, liftCycles_i, Category.id_comp, Category.comp_id]
    refine Eq.trans ?_ (CochainComplex.equivHomShift_symm_f z q)
    exact Category.comp_id _
  refine (congrArg _ h1).trans ?_
  rw [h2, h2]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  refine Eq.trans ?_ ((congrArg (· ≫ (homologyFunctorFactors C q').inv.app L) h3).trans ?_) <;>
    simp only [Category.assoc]

end ZeroDifferential

namespace FaceDiagram

variable {ι : Type u} {S : Set (Finset ι)} {R : Type u} [CommRing R]

namespace LocalFamily

section Family

variable [LinearOrder ι] (X : LocalFamily S R) (L : S)

/-- The diagonal part `X L → X L` of the differential is a differential. -/
theorem diagMap_D_mul_self (x : X.obj L) :
    diagMap X.D L (diagMap X.D L x) = 0 := by
  have h1 := X.isLocal_D.diagMap_comp X.isLocal_D L
  rw [show X.D ∘ₗ X.D = 0 from X.D_mul_self] at h1
  exact (LinearMap.congr_fun h1 x).symm

theorem hasDegree_diagMap_D :
    HasDegree (X.grading L) (X.grading L) 1 (diagMap X.D L) :=
  X.hasDegree_D.diagMap L

variable {X} {Y Z : LocalFamily S R} {n : ℤ}

theorem hasDegree_diagMap {f : X.Total →ₗ[R] Y.Total} (hf : f ∈ localHom X Y n)
    (L : S) : HasDegree (X.grading L) (Y.grading L) n (diagMap f L) :=
  hf.2.diagMap L

/-- The diagonal part of `D f - (-1) ^ n f D`. -/
theorem diagMap_bracket {f : X.Total →ₗ[R] Y.Total} (hf : f ∈ localHom X Y n)
    (L : S) (x : X.obj L) : diagMap (bracket X Y n f) L x =
      diagMap Y.D L (diagMap f L x) - (n.negOnePow : ℤ) • diagMap f L (diagMap X.D L x) := by
  have h1 := LinearMap.congr_fun (Y.isLocal_D.diagMap_comp hf.1 L) x
  have h2 := LinearMap.congr_fun (hf.1.diagMap_comp X.isLocal_D L) x
  exact congrArg₂ (fun a b => a - (n.negOnePow : ℤ) • b) h1 h2

end Family

/-! ### The complex of the values at a set -/

section Value

variable [LinearOrder ι]

/-- **The complex** `X L`, with the diagonal part `X L → X L` of the differential. -/
noncomputable def valueComplex (X : LocalFamily S R) (L : S) :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X n := .of R (X.grading L n)
  d n m := if h : n + 1 = m then ModuleCat.ofHom ((diagMap X.D L).restrict
    fun x hx => h ▸ X.hasDegree_diagMap_D L n x hx) else 0
  shape _ _ h := dite_eq_right h
  d_comp_d' i j k (hij : i + 1 = j) (hjk : j + 1 = k) := by
    rw [dite_eq_left hij, dite_eq_left hjk]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (X.diagMap_D_mul_self L x.1))

theorem valueComplex_d_apply (X : LocalFamily S R) (L : S) {n m : ℤ} (h : n + 1 = m)
    (x : X.grading L n) : (show X.grading L m from (X.valueComplex L).d n m x).1 =
      diagMap X.D L x.1 := by
  subst h
  rw [show (X.valueComplex L).d n (n + 1) = _ from dite_eq_left rfl]
  rfl

theorem valueComplex_d_eq_zero {X : LocalFamily S R} (hX : IsStrictlyLocal X.D) (L : S) (n m : ℤ) :
    (X.valueComplex L).d n m = 0 := by
  by_cases h : n + 1 = m
  · ext x
    refine Subtype.ext ((X.valueComplex_d_apply L h x).trans ?_)
    rw [(X.isLocal_D.isStrictlyLocal_iff.1 hX) L]
    rfl
  · exact (X.valueComplex L).shape _ _ h

end Value

section Evaluation

variable [LinearOrder ι] [S.OrdConnected] {X Y Z : LocalFamily S R} {n : ℤ}

/-- The generator of `corep R L`, as a cochain with the only component `1` at `L`. -/
private noncomputable def gen (L : S) : (ofDiagram (corep R L)).Total :=
  Pi.single L (corepOne le_rfl)

private theorem gen_apply_of_lt {L I : S} (h : I < L) : gen (R := R) L I = 0 :=
  Pi.single_eq_of_ne h.ne _

private theorem gen_mem (L : S) :
    gen L ∈ (ofDiagram (corep R L)).totalGrading (dim L.1) := by
  refine mem_cochains_iff.2 fun J hJ => Pi.single_eq_of_ne ?_ _
  rintro rfl
  exact hJ rfl

/-- The component at `L` of `f 1`, for a local map `f` from `corep R L`. -/
private noncomputable def evalAt (X : LocalFamily S R) (L : S) (n : ℤ) :
    localHom (ofDiagram (corep R L)) X n →ₗ[R] X.grading L n :=
  ((LinearMap.proj L ∘ₗ LinearMap.applyₗ (gen L)) ∘ₗ Submodule.subtype _).codRestrict _ fun f => by
    have h1 := mem_piGrading_iff.1 (f.2.2 _ _ (gen_mem L)) L
    rwa [add_sub_cancel_left] at h1

private theorem evalAt_coe {L : S} (f : localHom (ofDiagram (corep R L)) X n) :
    (evalAt X L n f).1 = f.1 (gen L) L := rfl

/-- The components `I < L` of `f 1` are zero. -/
private theorem apply_gen_of_lt {L I : S} {f : (ofDiagram (corep R L)).Total →ₗ[R] X.Total}
    (hf : f ∈ localHom (ofDiagram (corep R L)) X n) (h : I < L) : f (gen L) I = 0 :=
  hf.1 _ I fun _ hJ => gen_apply_of_lt (hJ.trans_lt h)

/-- A local map acts through its diagonal part. -/
private theorem evalAt_comp {a b c : ℤ} (h : a + b = c) {L : S}
    (g : localHom X Y b) (f : localHom (ofDiagram (corep R L)) X a) :
    (evalAt Y L c ⟨g.1 ∘ₗ f.1, comp_mem_localHom h g.2 f.2⟩).1 =
      diagMap g.1 L (evalAt X L a f).1 :=
  g.2.1.apply_eq_diagMap fun _ hI => apply_gen_of_lt f.2 hI

private theorem evalAt_bracket {m : ℤ} (h : n + 1 = m) {L : S}
    (f : localHom (ofDiagram (corep R L)) X n) :
    (evalAt X L m ⟨bracket _ _ n f.1, bracket_mem_localHom h f.2⟩).1 =
      diagMap X.D L (evalAt X L n f).1 := by
  have h1 : f.1 ((ofDiagram (corep R L)).D (gen L)) L = 0 := by
    refine f.2.1 _ L fun I hI => isStrictlyLocal_cobd _ I fun J hJ => ?_
    exact gen_apply_of_lt (hJ.trans_le hI)
  have h2 : X.D (f.1 (gen L)) L = diagMap X.D L (f.1 (gen L) L) :=
    X.isLocal_D.apply_eq_diagMap fun _ hI => apply_gen_of_lt f.2 hI
  change X.D (f.1 (gen L)) L - (n.negOnePow : ℤ) • f.1 ((ofDiagram (corep R L)).D (gen L)) L = _
  rw [h1, h2, smul_zero, sub_zero]
  rfl

/-- **The evaluation** at `L`, from the value at `L` of the complex of diagrams of a family `X` to
the complex `X L`. A local map `f` from `corep R L` to `X` is mapped to the component of `f 1` at
`L`. -/
noncomputable def evalValue (X : LocalFamily S R) (L : S) :
    (((evaluation S (ModuleCat.{u} R)).obj L).mapHomologicalComplex (.up ℤ)).obj X.resolution ⟶
      X.valueComplex L where
  f n := ModuleCat.ofHom (evalAt X L n)
  comm' n m (h : n + 1 = m) := by
    ext f
    refine Subtype.ext ((X.valueComplex_d_apply L h _).trans ?_)
    refine (evalAt_bracket h f).symm.trans ?_
    change _ = (evalAt X L m ((X.resolution.d n m).app L f)).1
    rw [resolution_d h]
    rfl

/-! ### The evaluation is a quasi-isomorphism -/

/-- The component at `L` of a cochain with values in `corep R L`. -/
private noncomputable def coeff (L : S) : (ofDiagram (corep R L)).Total →ₗ[R] R :=
  (corepSubmodule R L L).subtype ∘ₗ LinearMap.proj (φ := fun I : S => (corep R L).obj I) L

private theorem coeff_eq_zero {L : S} {x : (ofDiagram (corep R L)).Total} (h : x L = 0) :
    coeff L x = 0 :=
  (congrArg (corepSubmodule R L L).subtype h).trans (map_zero _)

private theorem coeff_gen (L : S) : coeff (R := R) L (gen L) = 1 :=
  congrArg (corepSubmodule R L L).subtype
    (Pi.single_eq_same (M := fun I : S => (corep R L).obj I) L (corepOne le_rfl))

/-- For every element of `X L` there is a local map with this value. -/
private theorem evalAt_surjective (L : S) : Function.Surjective (evalAt X L n) := by
  intro y
  let f : (ofDiagram (corep R L)).Total →ₗ[R] X.Total :=
    LinearMap.single R X.obj L ∘ₗ LinearMap.toSpanSingleton R (X.obj L) y.1 ∘ₗ coeff L
  have h0 (x) : f x = Pi.single L (coeff L x • y.1) := rfl
  have h1 : f ∈ localHom (ofDiagram (corep R L)) X n := by
    refine ⟨fun x J hx => ?_, fun q x hx => ?_⟩
    · rw [h0]
      by_cases hJ : J = L
      · subst hJ
        rw [coeff_eq_zero (hx J le_rfl), zero_smul, Pi.single_zero]
        rfl
      · exact Pi.single_eq_of_ne hJ _
    · rw [h0]
      by_cases hq : dim L.1 = q
      · refine single_mem_piGrading ?_ (Submodule.smul_mem _ _ y.2)
        rw [← hq, add_comm]
      · rw [coeff_eq_zero (mem_cochains_iff.1 hx L hq), zero_smul, Pi.single_zero]
        exact Submodule.zero_mem _
  refine ⟨⟨f, h1⟩, Subtype.ext ?_⟩
  rw [evalAt_coe]
  refine (congrFun (h0 (gen L)) L).trans ?_
  rw [Pi.single_eq_same, coeff_gen, one_smul]

/-! The part of a family at the sets `I > L`. It is used only for the next theorem. -/

section Above

open Classical in
/-- The projection to the components `I > L`. -/
private noncomputable def aboveProj (X : LocalFamily S R) (L : S) : Module.End R X.Total :=
  diagonal fun I => if L < I then LinearMap.id else 0

omit [S.OrdConnected] in
private theorem aboveProj_of_lt {L I : S} (h : L < I) (x : X.Total) : aboveProj X L x I = x I := by
  rw [aboveProj, diagonal_apply, ite_eq_left h]
  rfl

omit [S.OrdConnected] in
private theorem aboveProj_of_not_lt {L I : S} (h : ¬ L < I) (x : X.Total) :
    aboveProj X L x I = 0 := by
  rw [aboveProj, diagonal_apply, ite_eq_right h]
  rfl

omit [S.OrdConnected] in
private theorem isLocal_aboveProj (L : S) : IsLocal (aboveProj X L) := isLocal_diagonal _

omit [S.OrdConnected] in
private theorem D_aboveProj_of_not_lt {L I : S} (h : ¬ L < I) (x : X.Total) :
    X.D (aboveProj X L x) I = 0 :=
  X.isLocal_D _ I fun _ hJ => aboveProj_of_not_lt (fun h' => h (h'.trans_le hJ)) x

omit [S.OrdConnected] in
private theorem aboveProj_eq_self {L : S} {x : X.Total} (h : ∀ I, ¬ L < I → x I = 0) :
    aboveProj X L x = x := by
  funext I
  by_cases hI : L < I
  · exact aboveProj_of_lt hI x
  · rw [aboveProj_of_not_lt hI, h I hI]

open Classical in
/-- The family with the modules `X I` for `I > L`: at the other sets the submodules of the grading
are zero, and the differential is zero on the components at these sets. -/
private noncomputable abbrev above (X : LocalFamily S R) (L : S) : LocalFamily S R where
  obj := X.obj
  grading I n := if L < I then X.grading I n else ⊥
  D := X.D ∘ₗ aboveProj X L
  isLocal_D := X.isLocal_D.comp (isLocal_aboveProj L)
  hasDegree_D n x hx := by
    have h1 (I) (hI : ¬ L < I) : x I = 0 := by
      have h2 := mem_piGrading_iff.1 hx I
      rwa [ite_eq_right hI, Submodule.mem_bot] at h2
    have h3 : x ∈ X.totalGrading n := mem_piGrading_iff.2 fun I => by
      by_cases hI : L < I
      · have h2 := mem_piGrading_iff.1 hx I
        rwa [ite_eq_left hI] at h2
      · rw [h1 I hI]
        exact Submodule.zero_mem _
    refine mem_piGrading_iff.2 fun I => ?_
    by_cases hI : L < I
    · rw [ite_eq_left hI, LinearMap.comp_apply, aboveProj_eq_self h1]
      exact mem_piGrading_iff.1 (X.hasDegree_D n x h3) I
    · rw [ite_eq_right hI, LinearMap.comp_apply, D_aboveProj_of_not_lt hI]
      exact Submodule.zero_mem _
  D_mul_self := LinearMap.ext fun x => by
    change X.D (aboveProj X L (X.D (aboveProj X L x))) = 0
    rw [aboveProj_eq_self fun I hI => D_aboveProj_of_not_lt hI x, X.D_D]

omit [S.OrdConnected] in
private theorem above_grading_of_lt {L I : S} (h : L < I) (n : ℤ) :
    (above X L).grading I n = X.grading I n := ite_eq_left h

/-- A closed local map from `corep R L` whose component at `L` is zero is `[D, g]` for a local map
`g` whose component at `L` is zero. -/
private theorem exists_bracket_eq_of_corep [Finite S] {L : S} {m : ℤ} (hm : m + 1 = n)
    {f : (ofDiagram (corep R L)).Total →ₗ[R] X.Total}
    (hf : f ∈ closedHom (ofDiagram (corep R L)) X n) (hL : ∀ x, f x L = 0) :
    ∃ g ∈ localHom (ofDiagram (corep R L)) X m,
      bracket (ofDiagram (corep R L)) X m g = f ∧ ∀ x, g x L = 0 := by
  have h0 (x) (I : S) (hI : ¬ L < I) : f x I = 0 := by
    by_cases hIL : I = L
    · rw [hIL, hL]
    · exact hf.1.1 x I fun J hJ => corep_eq_zero (fun h => hI ((h.trans hJ).lt_of_ne' hIL)) _
  have h1 : f ∈ closedHom (ofDiagram (corep R L)) (above X L) n := by
    refine ⟨⟨hf.1.1, fun q x hx => mem_piGrading_iff.2 fun I => ?_⟩, LinearMap.ext fun x => ?_⟩
    · by_cases hI : L < I
      · rw [above_grading_of_lt hI]
        exact mem_piGrading_iff.1 (hf.1.2 q x hx) I
      · rw [h0 x I hI]
        exact Submodule.zero_mem _
    · refine Eq.trans ?_ (LinearMap.congr_fun hf.2 x)
      exact congrArg (fun y => X.D y - (n.negOnePow : ℤ) • f ((ofDiagram (corep R L)).D x))
        (aboveProj_eq_self (h0 x))
  obtain ⟨g, hg, hgf⟩ := (mem_boundaryHom_iff hm).1 (mem_boundaryHom_of_corep h1 hL)
  refine ⟨aboveProj X L ∘ₗ g, ⟨(isLocal_aboveProj L).comp hg.1, fun q x hx => ?_⟩, ?_,
    fun x => aboveProj_of_not_lt (lt_irrefl L) _⟩
  · refine mem_piGrading_iff.2 fun I => ?_
    by_cases hI : L < I
    · rw [LinearMap.comp_apply, aboveProj_of_lt hI, ← above_grading_of_lt hI]
      exact mem_piGrading_iff.1 (hg.2 q x hx) I
    · rw [LinearMap.comp_apply, aboveProj_of_not_lt hI]
      exact Submodule.zero_mem _
  · refine LinearMap.ext fun x => funext fun I => ?_
    change X.D (aboveProj X L (g x)) I -
      (m.negOnePow : ℤ) • aboveProj X L (g ((ofDiagram (corep R L)).D x)) I = _
    by_cases hI : L < I
    · rw [aboveProj_of_lt hI]
      exact congrFun (LinearMap.congr_fun hgf x) I
    · rw [aboveProj_of_not_lt hI, D_aboveProj_of_not_lt hI, h0 x I hI, smul_zero, sub_zero]

end Above

/-- A morphism of complexes of modules is a quasi-isomorphism if it is surjective and its kernel is
exact. -/
private theorem quasiIso_of_surjective {R : Type u} [Ring R]
    {C C' : CochainComplex (ModuleCat.{u} R) ℤ} (φ : C ⟶ C')
    (hs : ∀ n, Function.Surjective (φ.f n))
    (hk : ∀ m n (y : C.X n), m + 1 = n → C.d n (n + 1) y = 0 → φ.f n y = 0 →
      ∃ z, φ.f m z = 0 ∧ C.d m n z = y) : QuasiIso φ := by
  have hφ (n m : ℤ) (y : C.X n) : φ.f m (C.d n m y) = C'.d n m (φ.f n y) := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, φ.comm]
  have hi (D : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) : Function.Injective (D.iCycles n) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have ht (D : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) (u : D.X (n - 1)) :
      D.iCycles n (D.toCycles (n - 1) n u) = D.d (n - 1) n u := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_i]
  have hm (n : ℤ) (y : C.cycles n) :
      C'.iCycles n (HomologicalComplex.cyclesMap φ n y) = φ.f n (C.iCycles n y) := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply]
  have hπ (n : ℤ) (y : C.cycles n) : HomologicalComplex.homologyMap φ n (C.homologyπ n y) =
      C'.homologyπ n (HomologicalComplex.cyclesMap φ n y) := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  -- the elements of the cycles, and those with the class zero
  have hl (n : ℤ) (y : C.X n) (hy : C.d n (n + 1) y = 0) : ∃ y', C.iCycles n y' = y :=
    (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_f_is_kernel
      (.mk _ _ (C.iCycles_d n (n + 1))) (C.cyclesIsKernel n (n + 1) (by simp))) y hy
  have hb (D : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) (y : D.cycles n) :
      D.homologyπ n y = 0 ↔ ∃ u, D.toCycles (n - 1) n u = y := by
    refine ⟨(ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
      (.mk _ _ (D.toCycles_comp_homologyπ (n - 1) n))
        (D.homologyIsCokernel (n - 1) n (by simp))) y, ?_⟩
    rintro ⟨u, rfl⟩
    rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
    rfl
  refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap φ n).2 ?_⟩
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun c => ?_⟩
  · refine (injective_iff_map_eq_zero (HomologicalComplex.homologyMap φ n).hom).2 fun c h => ?_
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).1 inferInstance c
    obtain ⟨u', hu'⟩ := (hb C' n _).1 ((hπ n y).symm.trans h)
    obtain ⟨u, rfl⟩ := hs _ u'
    let y' := y - C.toCycles (n - 1) n u
    obtain ⟨z, -, hz⟩ := hk (n - 1) n (C.iCycles n y') (sub_add_cancel n 1)
      (by rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]; rfl)
      (by rw [map_sub, map_sub, ht, hφ, ← ht, hu', hm, sub_self])
    refine (hb C n y).2 ⟨z + u, hi C n ?_⟩
    rw [map_add, map_add, ht, hz, map_sub, sub_add_cancel]
  · obtain ⟨y', rfl⟩ := (ModuleCat.epi_iff_surjective (C'.homologyπ n)).1 inferInstance c
    obtain ⟨y, hy⟩ := hs n (C'.iCycles n y')
    obtain ⟨z, hz, hz'⟩ := hk n (n + 1) (C.d n (n + 1) y) rfl
      (by rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]; rfl)
      (by rw [hφ, hy, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]; rfl)
    obtain ⟨x, hx⟩ := hl n (y - z) (by rw [map_sub, hz', sub_self])
    refine ⟨C.homologyπ n x, (hπ n x).trans (congrArg _ (hi C' n ?_))⟩
    rw [hm, hx, map_sub, hz, hy, sub_zero]

/-- **The evaluation is a quasi-isomorphism**, for every family. -/
theorem quasiIso_evalValue [Finite S] (X : LocalFamily S R) (L : S) : QuasiIso (X.evalValue L) := by
  refine quasiIso_of_surjective _ (fun n => evalAt_surjective L) fun m n f hm hf hfL => ?_
  obtain ⟨f, rfl⟩ : ∃ f' : localHom (ofDiagram (corep R L)) X n, f' = f := ⟨f, rfl⟩
  have h1 : f.1 ∈ closedHom (ofDiagram (corep R L)) X n := by
    refine ⟨f.2, ?_⟩
    have h2 : (X.resolution.d n (n + 1)).app L f = 0 := hf
    rw [resolution_d rfl] at h2
    exact congrArg Subtype.val h2
  have h3 (x) : f.1 x L = 0 := by
    have h4 : diagMap f.1 L (corepOne le_rfl) = 0 := congrArg Subtype.val hfL
    have h5 : f.1 x L = diagMap f.1 L (x L) := f.2.1.apply_eq_diagMap fun I hI =>
      corep_eq_zero (not_le_of_gt hI) _
    rw [h5]
    refine (congrArg _ (corep_eq_smul_corepOne le_rfl (x L))).trans ?_
    exact ((diagMap f.1 L).map_smul _ _).trans ((congrArg _ h4).trans (smul_zero _))
  obtain ⟨g, hg, hgf, hgL⟩ := exists_bracket_eq_of_corep hm h1 h3
  refine ⟨(⟨g, hg⟩ : localHom (ofDiagram (corep R L)) X m), Subtype.ext (hgL _), ?_⟩
  change (X.resolution.d m n).app L _ = _
  rw [resolution_d hm]
  exact Subtype.ext hgf

/-! ### The values in the derived category -/

open CochainComplex DerivedCategory

section Cocycle

/-- The diagonal part of a closed local map of degree `n`, as a cocycle. -/
noncomputable def valueCocycle (f : closedHom X Y n) (L : S) :
    HomComplex.Cocycle (X.valueComplex L) (Y.valueComplex L) n :=
  .mk (.mk fun p q h => ModuleCat.ofHom ((diagMap f.1 L).restrict fun x hx =>
    h ▸ hasDegree_diagMap f.2.1 L p x hx)) (n + 1) rfl <| by
    ext p q hpq x
    rw [HomComplex.δ_v n (n + 1) rfl _ p q hpq (q - 1) (p + 1) rfl rfl]
    have h1 := (diagMap_bracket f.2.1 L x.1).symm.trans
      (congrArg (fun g => diagMap g L x.1) f.2.2)
    refine Subtype.ext ?_
    refine Eq.trans ?_ h1
    refine (congrArg₂ (fun a b => a + ((n + 1).negOnePow : ℤ) • b)
      (Y.valueComplex_d_apply L (sub_add_cancel q 1) _)
        (congrArg (diagMap f.1 L) (X.valueComplex_d_apply L rfl x))).trans ?_
    rw [Int.negOnePow_succ, Units.val_neg, neg_smul, ← sub_eq_add_neg]
    rfl

omit [S.OrdConnected] in
theorem valueCocycle_v_apply (f : closedHom X Y n) (L : S) {p q : ℤ} (h : p + n = q)
    (x : X.grading L p) : (show Y.grading L q from (valueCocycle f L).1.v p q h x).1 =
      diagMap f.1 L x.1 := by
  subst h
  rfl

end Cocycle

section Derived

variable [HasDerivedCategory.{w₁} (S ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{w₂} (ModuleCat.{u} R)]
  [Finite S]

/-- **The value at** `L` **of the object of the derived category** of a family `X` is the complex
`X L`. -/
noncomputable def derivedValueIso (X : LocalFamily S R) (L : S) :
    (derivedEvaluation (ModuleCat.{u} R) L).obj X.derivedObject ≅ Q.obj (X.valueComplex L) :=
  have := X.quasiIso_evalValue L
  ((evaluation S (ModuleCat.{u} R)).obj L).mapDerivedCategoryFactors.app X.resolution ≪≫
    asIso (Q.map (X.evalValue L))

/-- **The class of a closed local map acts on the values through its diagonal part.** -/
theorem homClass_map_derivedEvaluation (f : closedHom X Y n) (L : S) :
    (homClass X Y n f).map (derivedEvaluation (ModuleCat.{u} R) L) ≫
        (Y.derivedValueIso L).hom⟦n⟧' =
      (X.derivedValueIso L).hom ≫ (valueCocycle f L).derivedClass := by
  let G := (evaluation S (ModuleCat.{u} R)).obj L
  let φ : ShiftedHom X.resolution Y.resolution n :=
    HomComplex.Cocycle.equivHomShift.symm (postCocycle X Y n f)
  let ψ : ShiftedHom (X.valueComplex L) (Y.valueComplex L) n :=
    HomComplex.Cocycle.equivHomShift.symm (valueCocycle f L)
  have h1 : φ.map (G.mapHomologicalComplex (.up ℤ)) ≫ (Y.evalValue L)⟦n⟧' = X.evalValue L ≫ ψ := by
    ext p x
    refine Subtype.ext ?_
    have h2 := CochainComplex.equivHomShift_symm_f (postCocycle X Y n f) p
    have h3 := CochainComplex.equivHomShift_symm_f (valueCocycle f L) p
    trans (evalAt Y L (p + n) (((postCocycle X Y n f).1.v p (p + n) rfl).app L x)).1
    · exact congrArg (fun a => (evalAt Y L (p + n) (a.app L x)).1) h2
    · refine (evalAt_comp rfl ⟨f.1, f.2.1⟩ x).trans ?_
      exact (congrArg (fun a => (show Y.grading L (p + n) from a (evalAt X L p x)).1) h3).symm
  have h2 := ShiftedHom.map_naturality φ G.mapDerivedCategoryFactors.hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map] at h2
  have h3 : (φ.map (G.mapHomologicalComplex (.up ℤ))).map Q ≫ (Q.map (Y.evalValue L))⟦n⟧' =
      Q.map (X.evalValue L) ≫ ψ.map Q := by
    have h4 := (ShiftedHom.map_comp (φ.map (G.mapHomologicalComplex (.up ℤ)))
      (.mk₀ 0 rfl (Y.evalValue L)) (zero_add n) Q).symm.trans ((congrArg (ShiftedHom.map · Q)
        ((ShiftedHom.comp_mk₀ _ 0 rfl _).trans (h1.trans
          (ShiftedHom.mk₀_comp 0 rfl _ _).symm))).trans
            (ShiftedHom.map_comp (.mk₀ 0 rfl (X.evalValue L)) ψ (add_zero n) Q))
    rw [ShiftedHom.map_mk₀, ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at h4
    exact h4
  change (φ.map Q).map _ ≫ (G.mapDerivedCategoryFactors.hom.app Y.resolution ≫
    Q.map (Y.evalValue L))⟦n⟧' = _
  rw [Functor.map_comp]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h3).trans (Category.assoc _ _ _).symm)

/-- **The cohomology of the value at** `L`, for a family with a strictly local differential: it is
the graded module `X L`. -/
noncomputable def valueCohomologyEquiv (hX : IsStrictlyLocal X.D) (L : S) (q : ℤ) :
    X.grading L q ≃ₗ[R] (homologyFunctor (ModuleCat.{u} R) q).obj
      ((derivedEvaluation (ModuleCat.{u} R) L).obj X.derivedObject) :=
  (isoHomologyOfZero (X.valueComplex_d_eq_zero hX L) q ≪≫
    (homologyFunctor (ModuleCat.{u} R) q).mapIso (X.derivedValueIso L).symm).toLinearEquiv

/-- **The action of the class of a closed local map** `f` **on the cohomology of the values** is its
diagonal part `X L → Y L`. No sign occurs with respect to `valueCohomologyEquiv`. -/
theorem shiftMap_valueCohomologyEquiv (hX : IsStrictlyLocal X.D) (hY : IsStrictlyLocal Y.D)
    (f : closedHom X Y n) (L : S) {q q' : ℤ} (h : n + q = q') (x : X.grading L q) :
    (homologyFunctor (ModuleCat.{u} R) 0).shiftMap
      ((homClass X Y n f).map (derivedEvaluation (ModuleCat.{u} R) L)) q q' h
        (valueCohomologyEquiv hX L q x) = valueCohomologyEquiv hY L q' ⟨diagMap f.1 L x.1,
          ((add_comm q n).trans h) ▸ hasDegree_diagMap f.2.1 L q x.1 x.2⟩ := by
  have h1 : (X.derivedValueIso L).inv ≫
      (homClass X Y n f).map (derivedEvaluation (ModuleCat.{u} R) L) =
        (valueCocycle f L).derivedClass ≫ (Y.derivedValueIso L).inv⟦n⟧' := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← homClass_map_derivedEvaluation, Category.assoc,
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have h2 := congrArg (fun a => (homologyFunctor (ModuleCat.{u} R) 0).shiftMap a q q' h) h1
  rw [Functor.shiftMap_comp', Functor.shiftMap_comp] at h2
  have h3 := congrArg (· ≫ ((homologyFunctor (ModuleCat.{u} R) 0).shift q').map
    (Y.derivedValueIso L).inv) (isoHomologyOfZero_shiftMap (X.valueComplex_d_eq_zero hX L)
      (Y.valueComplex_d_eq_zero hY L) (valueCocycle f L) h)
  have h4 := (congrArg ((isoHomologyOfZero (X.valueComplex_d_eq_zero hX L) q).hom ≫ ·) h2).trans
    ((Category.assoc _ _ _).symm.trans (h3.trans (Category.assoc _ _ _)))
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h4) x).trans ?_
  refine congrArg (valueCohomologyEquiv hY L q') (Subtype.ext ?_)
  exact valueCocycle_v_apply f L _ x

end Derived

end Evaluation

end LocalFamily

end FaceDiagram
