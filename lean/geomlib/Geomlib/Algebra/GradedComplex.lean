/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.HasDegree
import Geomlib.Algebra.Perturbation
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The cochain complex of a differential of degree one

Let `V` be a module with submodules `𝒱 n`, `n : ℤ`, and let `D` be an endomorphism of `V` with
`D * D = 0` that maps `𝒱 n` to `𝒱 (n + 1)`. Then the `𝒱 n` form a cochain complex of modules. We
compare its homology with the quotient `ker D / im D`.

## Main definitions

* `LinearMap.gradedComplex 𝒱 D hD hDD`: the cochain complex `… → 𝒱 n → 𝒱 (n + 1) → …`.
* `LinearMap.gradedComplexMap`: the morphism of complexes given by a linear map of degree `0` that
  commutes with the differentials.
* `LinearMap.gradedComplexHomotopy`: the homotopy given by a linear map of degree `-1`.
* `LinearMap.gradedComplexClass`: the class in the homology of an element `x` with `D x = 0`.
* `LinearMap.gradedComplexHomologyEquivOfSurjective`: computation of the homology by a surjective
  linear map from the elements `x` with `D x = 0`, whose kernel are the boundaries.
* `LinearMap.gradedComplexHomologyEquiv`: the homology in degree `n` is the part of degree `n` of
  `ker D / im D`.
* `LinearMap.piGrading`: the grading of a product of graded modules with shifts.

## Main results

* `LinearMap.exactAt_gradedComplex_iff`, `LinearMap.quasiIsoAt_gradedComplexMap_iff`: exactness and
  quasi-isomorphisms in terms of elements.
* `LinearMap.shortExact_gradedComplex`: a sequence of such complexes that is exact in every degree
  is a short exact sequence of complexes.
-/

open CategoryTheory

universe w u

namespace LinearMap

variable {R : Type u} [Ring R] {V V' V'' : Type w} [AddCommGroup V] [Module R V]
  [AddCommGroup V'] [Module R V'] [AddCommGroup V''] [Module R V'']
  {𝒱 : ℤ → Submodule R V} {𝒱' : ℤ → Submodule R V'} {𝒱'' : ℤ → Submodule R V''}
  {D : Module.End R V} {D' : Module.End R V'} {D'' : Module.End R V''}

/-! ### Maps between the submodules -/

theorem HasDegree.apply_mem {f : V →ₗ[R] V'} {m p q : ℤ} (hf : HasDegree 𝒱 𝒱' m f)
    (h : p + m = q) {x : V} (hx : x ∈ 𝒱 p) : f x ∈ 𝒱' q :=
  h ▸ hf p x hx

/-- A linear map of degree `m`, as a linear map `𝒱 p → 𝒱' q` for `p + m = q`. -/
def HasDegree.restrict {f : V →ₗ[R] V'} {m p q : ℤ} (hf : HasDegree 𝒱 𝒱' m f) (h : p + m = q) :
    𝒱 p →ₗ[R] 𝒱' q :=
  f.restrict fun _ hx => hf.apply_mem h hx

@[simp]
theorem HasDegree.coe_restrict_apply {f : V →ₗ[R] V'} {m p q : ℤ} (hf : HasDegree 𝒱 𝒱' m f)
    (h : p + m = q) (x : 𝒱 p) : (hf.restrict h x : V') = f x :=
  rfl

/-! ### The complex -/

variable (𝒱 D) in
/-- **The cochain complex** `… → 𝒱 n → 𝒱 (n + 1) → …` of a differential `D` of degree `1`. -/
@[implicit_reducible]
noncomputable def gradedComplex (hD : HasDegree 𝒱 𝒱 1 D) (hDD : D * D = 0) :
    CochainComplex (ModuleCat.{w} R) ℤ where
  X n := .of R (𝒱 n)
  d i j := if h : i + 1 = j then ModuleCat.ofHom (hD.restrict h) else 0
  shape _ _ h := dite_eq_right h
  d_comp_d' i j k (hij : i + 1 = j) (hjk : j + 1 = k) := by
    rw [dite_eq_left hij, dite_eq_left hjk]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hDD x))

variable {hD : HasDegree 𝒱 𝒱 1 D} {hDD : D * D = 0} {hD' : HasDegree 𝒱' 𝒱' 1 D'}
  {hDD' : D' * D' = 0} {hD'' : HasDegree 𝒱'' 𝒱'' 1 D''} {hDD'' : D'' * D'' = 0}

theorem gradedComplex_X (n : ℤ) : (gradedComplex 𝒱 D hD hDD).X n = .of R (𝒱 n) :=
  rfl

theorem gradedComplex_d {i j : ℤ} (h : i + 1 = j) :
    (gradedComplex 𝒱 D hD hDD).d i j = ModuleCat.ofHom (hD.restrict h) :=
  dite_eq_left h

/-- The homology is zero in degree `n` if and only if every element `x` of degree `n` with `D x = 0`
is `D y` for an element `y` of degree `n - 1`. -/
theorem exactAt_gradedComplex_iff {n : ℤ} : (gradedComplex 𝒱 D hD hDD).ExactAt n ↔
    ∀ x ∈ 𝒱 n, D x = 0 → ∃ y ∈ 𝒱 (n - 1), D y = x := by
  have h1 : (gradedComplex 𝒱 D hD hDD).ExactAt n ↔ ∀ x : 𝒱 n, hD.restrict rfl x = 0 →
      ∃ y : 𝒱 (n - 1), hD.restrict (sub_add_cancel n 1) y = x := by
    rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff, HomologicalComplex.shortComplexFunctor'_obj_f,
      HomologicalComplex.shortComplexFunctor'_obj_g, gradedComplex_d (sub_add_cancel n 1),
      gradedComplex_d rfl]
    rfl
  rw [h1]
  constructor
  · intro h x hx h0
    obtain ⟨y, hy⟩ := h ⟨x, hx⟩ (Subtype.ext h0)
    exact ⟨y, y.2, congrArg Subtype.val hy⟩
  · intro h x h0
    obtain ⟨y, hy, hyx⟩ := h x x.2 (congrArg Subtype.val h0)
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩

/-! ### Morphisms -/

/-- A linear map of degree `0` that commutes with the differentials is a morphism of complexes. -/
noncomputable def gradedComplexMap (f : V →ₗ[R] V') (hf : HasDegree 𝒱 𝒱' 0 f)
    (h : f ∘ₗ D = D' ∘ₗ f) : gradedComplex 𝒱 D hD hDD ⟶ gradedComplex 𝒱' D' hD' hDD' where
  f n := ModuleCat.ofHom (hf.restrict (add_zero n))
  comm' i j hij := by
    rw [gradedComplex_d hij, gradedComplex_d hij]
    exact ModuleCat.hom_ext (LinearMap.ext fun (x : 𝒱 i) =>
      Subtype.ext (LinearMap.congr_fun h (x : V)).symm)

section Map

variable {f : V →ₗ[R] V'} {hf : HasDegree 𝒱 𝒱' 0 f} {h : f ∘ₗ D = D' ∘ₗ f}
  {g : V' →ₗ[R] V''} {hg : HasDegree 𝒱' 𝒱'' 0 g} {h' : g ∘ₗ D' = D'' ∘ₗ g}

theorem gradedComplexMap_f (n : ℤ) :
    (gradedComplexMap f hf h : gradedComplex 𝒱 D hD hDD ⟶ gradedComplex 𝒱' D' hD' hDD').f n =
      ModuleCat.ofHom (hf.restrict (add_zero n)) :=
  rfl

theorem gradedComplexMap_id :
    (gradedComplexMap LinearMap.id .id rfl : gradedComplex 𝒱 D hD hDD ⟶ gradedComplex 𝒱 D hD hDD) =
      𝟙 _ :=
  rfl

theorem gradedComplexMap_comp :
    (gradedComplexMap f hf h : gradedComplex 𝒱 D hD hDD ⟶ gradedComplex 𝒱' D' hD' hDD') ≫
      (gradedComplexMap g hg h' : _ ⟶ gradedComplex 𝒱'' D'' hD'' hDD'') =
      gradedComplexMap (g ∘ₗ f) (hg.comp' hf (add_zero 0))
        (by rw [comp_assoc, h, ← comp_assoc, h', comp_assoc]) :=
  rfl

/-- A sequence of complexes `𝒱 → 𝒱' → 𝒱''` that is exact in every degree, with an injective first
and a surjective second map, is a short exact sequence. -/
theorem shortExact_gradedComplex (h0 : ∀ n, ∀ x ∈ 𝒱 n, g (f x) = 0)
    (h1 : ∀ n, ∀ x ∈ 𝒱 n, f x = 0 → x = 0)
    (h2 : ∀ n, ∀ x ∈ 𝒱' n, g x = 0 → ∃ y ∈ 𝒱 n, f y = x)
    (h3 : ∀ n, ∀ x ∈ 𝒱'' n, ∃ y ∈ 𝒱' n, g y = x) :
    (ShortComplex.mk
      (gradedComplexMap f hf h : gradedComplex 𝒱 D hD hDD ⟶ gradedComplex 𝒱' D' hD' hDD')
      (gradedComplexMap g hg h' : _ ⟶ gradedComplex 𝒱'' D'' hD'' hDD'')
      (by
        ext n (x : 𝒱 n)
        exact Subtype.ext (h0 n x x.2))).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun (x : 𝒱' n) => ?_
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := h2 n x x.2 (congrArg Subtype.val hx)
      exact ⟨(⟨y, hy⟩ : 𝒱 n), Subtype.ext hyx⟩
    · rintro ⟨(y : 𝒱 n), rfl⟩
      exact Subtype.ext (h0 n y y.2)
  · refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 ?_)
    exact fun (x : 𝒱 n) hx => Subtype.ext (h1 n x x.2 (congrArg Subtype.val hx))
  · refine (ModuleCat.epi_iff_surjective _).2 fun (x : 𝒱'' n) => ?_
    obtain ⟨y, hy, hyx⟩ := h3 n x x.2
    exact ⟨(⟨y, hy⟩ : 𝒱' n), Subtype.ext hyx⟩

/-- The homotopy between the morphisms given by `f` and `f'`, for a linear map `k` of degree `-1`
with `f - f' = D' k + k D`. -/
noncomputable def gradedComplexHomotopy {f' : V →ₗ[R] V'} {hf' : HasDegree 𝒱 𝒱' 0 f'}
    {hh : f' ∘ₗ D = D' ∘ₗ f'} (k : V →ₗ[R] V') (hk : HasDegree 𝒱 𝒱' (-1) k)
    (hfk : f - f' = D' ∘ₗ k + k ∘ₗ D) :
    Homotopy (gradedComplexMap f hf h : gradedComplex 𝒱 D hD hDD ⟶ gradedComplex 𝒱' D' hD' hDD')
      (gradedComplexMap f' hf' hh) where
  hom i j := if h : i + -1 = j then ModuleCat.ofHom (hk.restrict h) else 0
  zero i j hij := dite_eq_right fun h => hij (by simp [← h])
  comm n := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n from sub_add_cancel n 1),
      gradedComplex_d rfl, gradedComplex_d (sub_add_cancel n 1),
      dite_eq_left (add_neg_cancel_right n 1), dite_eq_left (sub_eq_add_neg n 1).symm]
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : 𝒱 n) => Subtype.ext ?_)
    exact (sub_eq_iff_eq_add.1 (LinearMap.congr_fun hfk (x : V))).trans
      (congrArg (· + f' x) (add_comm _ _))

end Map

/-! ### Classes in the homology -/

section Homology

variable {n : ℤ}

private noncomputable def toCyclesAux (n : ℤ) :
    ModuleCat.of R ↥(𝒱 n ⊓ ker D) ⟶ (gradedComplex 𝒱 D hD hDD).cycles n :=
  (gradedComplex 𝒱 D hD hDD).liftCycles
    (ModuleCat.ofHom (Submodule.inclusion inf_le_left)) (n + 1) (by simp) (by
      rw [gradedComplex_d rfl]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext x.2.2))

private theorem iCycles_toCyclesAux (x : ↥(𝒱 n ⊓ ker D)) :
    (gradedComplex 𝒱 D hD hDD).iCycles n (toCyclesAux n x) = (⟨x, x.2.1⟩ : 𝒱 n) := by
  rw [← ModuleCat.comp_apply, toCyclesAux, HomologicalComplex.liftCycles_i]
  rfl

private theorem iCycles_injective :
    Function.Injective ((gradedComplex 𝒱 D hD hDD).iCycles n) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

variable (n) in
/-- The class in the homology of an element `x` of degree `n` with `D x = 0`. -/
noncomputable def gradedComplexClass :
    ↥(𝒱 n ⊓ ker D) →ₗ[R] (gradedComplex 𝒱 D hD hDD).homology n :=
  (toCyclesAux n ≫ (gradedComplex 𝒱 D hD hDD).homologyπ n).hom

private theorem gradedComplexClass_apply (x : ↥(𝒱 n ⊓ ker D)) :
    (gradedComplexClass n x : (gradedComplex 𝒱 D hD hDD).homology n) =
      (gradedComplex 𝒱 D hD hDD).homologyπ n (toCyclesAux n x) :=
  rfl

/-- Every element of the homology is the class of an element `x` of degree `n` with `D x = 0`. -/
theorem surjective_gradedComplexClass :
    Function.Surjective (gradedComplexClass n : _ →ₗ[R] (gradedComplex 𝒱 D hD hDD).homology n) := by
  intro y
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((gradedComplex 𝒱 D hD hDD).homologyπ n)) y
  obtain ⟨x, hx⟩ : ∃ x : 𝒱 n, x = (gradedComplex 𝒱 D hD hDD).iCycles n z := ⟨_, rfl⟩
  have h : (gradedComplex 𝒱 D hD hDD).d n (n + 1) x = 0 := by
    rw [hx, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  rw [gradedComplex_d rfl] at h
  refine ⟨⟨x, x.2, congrArg Subtype.val h⟩, ?_⟩
  rw [gradedComplexClass_apply]
  exact congrArg _ (iCycles_injective ((iCycles_toCyclesAux _).trans hx))

/-- The class of `x` is zero if and only if `x = D y` for an element `y` of degree `n - 1`. -/
theorem gradedComplexClass_eq_zero_iff {x : ↥(𝒱 n ⊓ ker D)} :
    (gradedComplexClass n x : (gradedComplex 𝒱 D hD hDD).homology n) = 0 ↔
      ∃ y ∈ 𝒱 (n - 1), D y = x := by
  have h1 := (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ ((gradedComplex 𝒱 D hD hDD).toCycles_comp_homologyπ (n - 1) n))
    ((gradedComplex 𝒱 D hD hDD).homologyIsCokernel (n - 1) n (by simp)))
  have h2 (y : 𝒱 (n - 1)) : (gradedComplex 𝒱 D hD hDD).iCycles n
      ((gradedComplex 𝒱 D hD hDD).toCycles (n - 1) n y) =
        hD.restrict (sub_add_cancel n 1) y := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_i, gradedComplex_d (sub_add_cancel n 1)]
    rfl
  rw [gradedComplexClass_apply]
  constructor
  · intro h
    obtain ⟨(y : 𝒱 (n - 1)), hy⟩ := h1 _ h
    refine ⟨y, y.2, ?_⟩
    have h3 := congrArg ((gradedComplex 𝒱 D hD hDD).iCycles n) hy
    exact congrArg Subtype.val ((h2 y).symm.trans (h3.trans (iCycles_toCyclesAux x)))
  · rintro ⟨y, hy, hyx⟩
    have h3 : (gradedComplex 𝒱 D hD hDD).toCycles (n - 1) n (⟨y, hy⟩ : 𝒱 (n - 1)) =
        toCyclesAux n x :=
      iCycles_injective ((h2 _).trans ((Subtype.ext hyx).trans (iCycles_toCyclesAux x).symm))
    rw [← h3, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
    rfl

/-- The map induced in the homology maps the class of `x` to the class of `f x`. -/
theorem homologyMap_gradedComplexClass {f : V →ₗ[R] V'} {hf : HasDegree 𝒱 𝒱' 0 f}
    {h : f ∘ₗ D = D' ∘ₗ f} (x : ↥(𝒱 n ⊓ ker D)) :
    HomologicalComplex.homologyMap (gradedComplexMap f hf h :
      gradedComplex 𝒱 D hD hDD ⟶ gradedComplex 𝒱' D' hD' hDD') n (gradedComplexClass n x) =
      gradedComplexClass n ⟨f x, hf.apply_mem (add_zero n) x.2.1,
        (LinearMap.congr_fun h x).symm.trans ((congrArg f x.2.2).trans (map_zero f))⟩ := by
  rw [gradedComplexClass_apply, gradedComplexClass_apply, ← ModuleCat.comp_apply,
    HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  refine congrArg _ (iCycles_injective ?_)
  rw [iCycles_toCyclesAux, ← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i,
    ModuleCat.comp_apply, iCycles_toCyclesAux]
  rfl

/-- A morphism `f` induces a bijection on the homology in degree `n` if and only if every `x` with
`D x = 0` for which `f x` is a boundary is a boundary, and every `y` with `D' y = 0` is `f x` up to
a boundary, for an `x` with `D x = 0`. -/
theorem quasiIsoAt_gradedComplexMap_iff {f : V →ₗ[R] V'} {hf : HasDegree 𝒱 𝒱' 0 f}
    {h : f ∘ₗ D = D' ∘ₗ f} : QuasiIsoAt (gradedComplexMap f hf h :
      gradedComplex 𝒱 D hD hDD ⟶ gradedComplex 𝒱' D' hD' hDD') n ↔
      (∀ x ∈ 𝒱 n, D x = 0 → (∃ y ∈ 𝒱' (n - 1), D' y = f x) → ∃ y ∈ 𝒱 (n - 1), D y = x) ∧
        ∀ y ∈ 𝒱' n, D' y = 0 → ∃ x ∈ 𝒱 n, D x = 0 ∧ ∃ z ∈ 𝒱' (n - 1), D' z = f x - y := by
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  refine and_congr ((injective_iff_map_eq_zero _).trans ⟨fun H x hx h0 hy => ?_, fun H y hy => ?_⟩)
    ⟨fun H y hy h0 => ?_, fun H y => ?_⟩
  · refine (gradedComplexClass_eq_zero_iff (x := ⟨x, hx, h0⟩)).1 (H _ ?_)
    rw [homologyMap_gradedComplexClass]
    exact gradedComplexClass_eq_zero_iff.2 hy
  · obtain ⟨x, rfl⟩ := surjective_gradedComplexClass y
    rw [homologyMap_gradedComplexClass, gradedComplexClass_eq_zero_iff] at hy
    exact gradedComplexClass_eq_zero_iff.2 (H x x.2.1 x.2.2 hy)
  · obtain ⟨z, hz⟩ := H (gradedComplexClass n ⟨y, hy, h0⟩)
    obtain ⟨x, rfl⟩ := surjective_gradedComplexClass z
    rw [homologyMap_gradedComplexClass, ← sub_eq_zero, ← map_sub,
      gradedComplexClass_eq_zero_iff] at hz
    exact ⟨x, x.2.1, x.2.2, hz⟩
  · obtain ⟨y, rfl⟩ := surjective_gradedComplexClass y
    obtain ⟨x, hx, h0, hz⟩ := H y y.2.1 y.2.2
    refine ⟨gradedComplexClass n ⟨x, hx, h0⟩, ?_⟩
    rw [homologyMap_gradedComplexClass, ← sub_eq_zero, ← map_sub, gradedComplexClass_eq_zero_iff]
    exact hz

/-- **Computation of the homology.** Let `g` be a surjective linear map from the elements `x` of
degree `n` with `D x = 0` to a module `W`, with `g x = 0` if and only if `x` is a boundary. Then `g`
induces an isomorphism of the homology in degree `n` with `W`. -/
noncomputable def gradedComplexHomologyEquivOfSurjective {W : Type*} [AddCommGroup W] [Module R W]
    (g : ↥(𝒱 n ⊓ ker D) →ₗ[R] W) (hg : Function.Surjective g)
    (h : ∀ x, g x = 0 ↔ ∃ y ∈ 𝒱 (n - 1), D y = x) :
    (gradedComplex 𝒱 D hD hDD).homology n ≃ₗ[R] W :=
  ((gradedComplexClass n).quotKerEquivOfSurjective surjective_gradedComplexClass).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (Submodule.ext fun x =>
      gradedComplexClass_eq_zero_iff.trans (h x).symm) ≪≫ₗ g.quotKerEquivOfSurjective hg

theorem gradedComplexHomologyEquivOfSurjective_class {W : Type*} [AddCommGroup W] [Module R W]
    (g : ↥(𝒱 n ⊓ ker D) →ₗ[R] W) (hg : Function.Surjective g)
    (h : ∀ x, g x = 0 ↔ ∃ y ∈ 𝒱 (n - 1), D y = x) (x : ↥(𝒱 n ⊓ ker D)) :
    gradedComplexHomologyEquivOfSurjective g hg h (gradedComplexClass n x :
      (gradedComplex 𝒱 D hD hDD).homology n) = g x := by
  have h1 : ((gradedComplexClass n).quotKerEquivOfSurjective surjective_gradedComplexClass).symm
      (gradedComplexClass n x : (gradedComplex 𝒱 D hD hDD).homology n) =
        Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [gradedComplexHomologyEquivOfSurjective, LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1]
  rfl

open Module.End (Homology homologyGrading mem_homologyGrading_iff)

/-- The class in the part of degree `n` of `ker D / im D`. -/
private def toHomologyGrading (n : ℤ) : ↥(𝒱 n ⊓ ker D) →ₗ[R] homologyGrading 𝒱 D n :=
  (Homology.mk D ∘ₗ Submodule.inclusion inf_le_right).codRestrict _ fun x => ⟨_, x.2.1, rfl⟩

private theorem toHomologyGrading_eq_zero_iff {x : ↥(𝒱 n ⊓ ker D)} :
    toHomologyGrading n x = 0 ↔ (x : V) ∈ range D :=
  Subtype.ext_iff.trans (Homology.mk_eq_zero_iff (D := D) (x := ⟨(x : V), x.2.2⟩))

private theorem surjective_toHomologyGrading :
    Function.Surjective (toHomologyGrading n : _ →ₗ[R] homologyGrading 𝒱 D n) := by
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx, x.2⟩, rfl⟩

variable (h : ∀ x ∈ 𝒱 n, x ∈ range D → ∃ y ∈ 𝒱 (n - 1), D y = x)

/-- The homology in degree `n` is the part of degree `n` of the quotient `ker D / im D`. The
hypothesis says that an element `x` of degree `n` of the image of `D` is `D y` with an element `y`
of degree `n - 1`. -/
noncomputable def gradedComplexHomologyEquiv :
    (gradedComplex 𝒱 D hD hDD).homology n ≃ₗ[R] homologyGrading 𝒱 D n :=
  gradedComplexHomologyEquivOfSurjective (toHomologyGrading n) surjective_toHomologyGrading
    fun x => toHomologyGrading_eq_zero_iff.trans ⟨h x x.2.1, fun ⟨y, _, hy⟩ => ⟨y, hy⟩⟩

theorem gradedComplexHomologyEquiv_class (x : ↥(𝒱 n ⊓ ker D)) :
    (gradedComplexHomologyEquiv h (gradedComplexClass n x :
      (gradedComplex 𝒱 D hD hDD).homology n) : Homology D) = Homology.mk D ⟨x, x.2.2⟩ := by
  rw [gradedComplexHomologyEquiv, gradedComplexHomologyEquivOfSurjective_class]
  rfl

/-- The hypothesis of `LinearMap.gradedComplexHomologyEquiv` holds if `V` is the direct sum of the
submodules `𝒱 n`. -/
theorem HasDegree.exists_mem_of_mem_range [DirectSum.Decomposition 𝒱] (hD : HasDegree 𝒱 𝒱 1 D) :
    ∀ x ∈ 𝒱 n, x ∈ range D → ∃ y ∈ 𝒱 (n - 1), D y = x := by
  rintro _ hx ⟨y, rfl⟩
  refine ⟨DirectSum.decompose 𝒱 y (n - 1), Subtype.prop _, ?_⟩
  rw [← hD.decompose_apply y (n - 1), sub_add_cancel, DirectSum.decompose_of_mem_same 𝒱 hx]

end Homology

/-! ### Products of graded modules -/

section Pi

variable {R : Type*} [Ring R] {K : Type*} {T : K → Type*} [∀ I, AddCommGroup (T I)]
  [∀ I, Module R (T I)]

/-- The family of submodules of `V` that is `V` in degree `0` and `0` in the other degrees. -/
def concentrated (R : Type*) [Ring R] (V : Type*) [AddCommGroup V] [Module R V] (q : ℤ) :
    Submodule R V :=
  if q = 0 then ⊤ else ⊥

theorem mem_concentrated_iff {V : Type*} [AddCommGroup V] [Module R V] {q : ℤ} {x : V} :
    x ∈ concentrated R V q ↔ (q ≠ 0 → x = 0) := by
  unfold concentrated
  split_ifs with h <;> simp [h]

/-- The module `V` is the direct sum of the submodules `concentrated R V (q + c)`, of which only the
one for `q = -c` is not zero. -/
theorem isInternal_concentrated_add {V : Type*} [AddCommGroup V] [Module R V] (c : ℤ) :
    DirectSum.IsInternal fun q => concentrated R V (q + c) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun q => ?_) ?_
  · by_cases h : q + c = 0
    · refine disjoint_bot_right.mono_right (iSup₂_le fun m hm => ?_)
      rw [concentrated, ite_eq_right (by omega)]
    · rw [concentrated, ite_eq_right h]
      exact disjoint_bot_left
  · refine eq_top_iff.2 (le_iSup_of_le (-c) ?_)
    rw [neg_add_cancel, concentrated, ite_eq_left rfl]

theorem isInternal_concentrated {V : Type*} [AddCommGroup V] [Module R V] :
    DirectSum.IsInternal (concentrated R V) := by
  simpa only [add_zero] using isInternal_concentrated_add (R := R) (V := V) 0

/-- The grading of a product `∀ I, T I` of graded modules with shifts `p I`: a family `x` has the
degree `n` if every component `x I` has the degree `n - p I`. -/
def piGrading {Γ : Type*} [Sub Γ] (p : K → Γ) (𝒯 : ∀ I, Γ → Submodule R (T I)) (n : Γ) :
    Submodule R (∀ I, T I) :=
  Submodule.pi Set.univ fun I => 𝒯 I (n - p I)

theorem mem_piGrading_iff {Γ : Type*} [Sub Γ] {p : K → Γ} {𝒯 : ∀ I, Γ → Submodule R (T I)} {n : Γ}
    {x : ∀ I, T I} : x ∈ piGrading p 𝒯 n ↔ ∀ I, x I ∈ 𝒯 I (n - p I) := by
  simp [piGrading, Submodule.mem_pi]

end Pi

end LinearMap
