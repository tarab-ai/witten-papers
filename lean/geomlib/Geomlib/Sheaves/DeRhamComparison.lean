/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.DeRhamSheaf
import Geomlib.Sheaves.LocalSystem
import Geomlib.Sheaves.OpenRestriction

/-!
# De Rham's theorem

Let `M` be a manifold without boundary, of finite dimension, and let `F` be a complete normed space
over `𝕜 = ℝ` or `ℂ`. The complex of the sheaves of the smooth forms with values in `F` is a
resolution of the constant sheaf `F`. If `M` is Hausdorff and has a countable basis of the topology,
then the sheaves of this complex have no cohomology on open sets. So the closed modulo the exact
forms on an open set `O` are the cohomology of `O` with coefficients in the constant sheaf `F`.

The cohomology of `O` in degree `n` with coefficients in a sheaf `K` is here the space of the
shifted morphisms from `P_O` to `K` of degree `n` in the derived category, where `P_O` is the sheaf
`(ModuleSheaf.free 𝕜 _).obj O`, whose morphisms to `K` are the sections of `K` on `O`.

## Main definitions

* `DeRhamSheaf.augmentation I M F 𝕜`: the morphism from the constant sheaf `F` to the complex of the
  smooth forms, and `DeRhamSheaf.augmentationIso I M F 𝕜`: the isomorphism in the derived category
  that it gives.
* `DeRhamSheaf.closedFormClass O n`: the class of a closed form on `O` in the cohomology of `O` with
  coefficients in the constant sheaf `F`.
* `DeRhamSheaf.deRhamMap O n`: the same as a map on de Rham's cohomology of `O`.
* `DeRhamSheaf.deRhamEquiv I M F 𝕜 n`: for `O = M`, the equivalence between de Rham's cohomology of
  `M` and the space of the shifted morphisms `𝕜 ⟶ F⟦n⟧` between the constant sheaves.

## Main results

* `DeRhamSheaf.quasiIso_augmentation`: Poincaré's lemma for sheaves. The manifold need not be
  Hausdorff.
* `DeRhamSheaf.bijective_deRhamMap`: de Rham's theorem for the open subsets of `M`.
* `DeRhamSheaf.deRhamMap_restrict`: de Rham's map is compatible with the restriction to smaller open
  sets.
* `DeRhamSheaf.deRhamEquiv_apply`: the equivalence for `O = M` in terms of de Rham's map and of the
  isomorphism `ModuleSheaf.freeTopIso` between `P_M` and the constant sheaf `𝕜`.

The example of the circle is in `Geomlib.Sheaves.DeRhamComparisonExamples`.
-/

open CategoryTheory Limits TopologicalSpace Opposite Set Abelian DerivedCategory
open scoped Topology

universe u v w

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace ModuleSheaf

/-- Every section of a constant sheaf is constant near every point. -/
theorem exists_res_eq_constSection {k : Type u} [Ring k] {X : TopCat.{u}} (W : ModuleCat.{u} k)
    {V : Opens X} (s : ((const k X).obj W).obj.obj (op V)) {x : X} (hx : x ∈ V) :
    ∃ (U : Opens X) (hU : U ≤ V), x ∈ U ∧ ∃ w : W,
      ((const k X).obj W).res hU s = ((const k X).obj W).res le_top (constSection W X w) := by
  obtain ⟨w, hw⟩ := (bijective_constSection_germ W x).2 (((const k X).obj W).presheaf.germ V x hx s)
  obtain ⟨U, hxU, i, j, h⟩ := ((const k X).obj W).presheaf.germ_eq x _ _ _ _ hw
  exact ⟨U, leOfHom j, hxU, w, h.symm⟩

/-- A morphism from a constant sheaf is determined by its values on the constant sections. -/
theorem const_hom_ext {k : Type u} [Ring k] {X : TopCat.{u}} {W : ModuleCat.{u} k}
    {G : ModuleSheaf k X} {φ ψ : (const k X).obj W ⟶ G} (h : ∀ w : W,
      φ.hom.app (op ⊤) (constSection W X w) = ψ.hom.app (op ⊤) (constSection W X w)) : φ = ψ := by
  refine ((constAdj k X).homEquiv _ _).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext w
  exact h w

end ModuleSheaf

namespace DeRhamSheaf

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] {F : Type u} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {𝕜 : Type u} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {n : ℕ}

/-! ### The augmentation -/

variable (I M) in
/-- A constant function is smooth as a form of degree 0. -/
theorem contMDiffFormOn_const (v : F) (V : Set M) :
    ContMDiffFormOn I ∞ (mzeroForm I fun _ : M => v) V :=
  ((contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).2 contMDiffOn_const).mono (subset_univ V)

variable (I M F 𝕜) in
/-- The constant functions, as a map from `F` to the forms of degree `0` on `M`. -/
noncomputable def constants : F →ₗ[𝕜] sections I M F 𝕜 0 ⊤ where
  toFun v := mk 𝕜 (contMDiffFormOn_const I M v (⊤ : Opens M))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (I M F 𝕜) in
/-- The map from the constant sheaf to the sheaf of the forms of degree `0`. -/
noncomputable def constToSheaf :
    (ModuleSheaf.const 𝕜 (TopCat.of M)).obj (.of 𝕜 F) ⟶ sheaf I M F 𝕜 0 :=
  ((ModuleSheaf.constAdj 𝕜 (TopCat.of M)).homEquiv _ _).symm (ModuleCat.ofHom (constants I M F 𝕜))

/-- The constant section `v` goes to the constant function `v`. -/
theorem constToSheaf_constSection (v : F) :
    (constToSheaf I M F 𝕜).hom.app (op ⊤) (ModuleSheaf.constSection (.of 𝕜 F) (TopCat.of M) v) =
      mk 𝕜 (contMDiffFormOn_const I M v (⊤ : Opens M)) := by
  have h := ((ModuleSheaf.constAdj 𝕜 (TopCat.of M)).homEquiv_unit _ _
    (constToSheaf I M F 𝕜)).symm.trans (Equiv.apply_symm_apply _ _)
  exact congrArg (fun φ : ModuleCat.of 𝕜 F ⟶ (sheaf I M F 𝕜 0).obj.obj (op ⊤) => φ v) h

/-- The same for the restriction of the constant section `v` to `U`. -/
theorem constToSheaf_res_constSection (v : F) (U : Opens M) :
    (constToSheaf I M F 𝕜 ≫ (complexXIso I M F 𝕜 0).inv).hom.app (op U)
      (((ModuleSheaf.const 𝕜 (TopCat.of M)).obj (.of 𝕜 F)).res le_top
        (ModuleSheaf.constSection (.of 𝕜 F) (TopCat.of M) v)) =
      complexMk 𝕜 (contMDiffFormOn_const I M v (U : Set M)) := by
  refine (ModuleSheaf.app_res _ _ _).trans ((congrArg _ ?_).trans
    (res_complexMk (le_top : U ≤ ⊤) (contMDiffFormOn_const I M v (⊤ : Opens M))))
  exact (ConcreteCategory.comp_apply _ _ _).trans (congrArg _ (constToSheaf_constSection v))

/-- A constant function is closed as a form of degree 0. -/
theorem mextDeriv_const (v : F) (x : M) : mextDeriv I (mzeroForm I fun _ : M => v) x = 0 :=
  (mzeroForm_mem_closedForms (𝕜 := ℝ) (hO := isOpen_univ) fun _ _ => .of_forall fun _ => rfl).2 x
    trivial

private theorem sectionD_complexMk_const (v : F) (U : Opens M) :
    ModuleSheaf.sectionD (complex I M F 𝕜) U 0 1
      (complexMk 𝕜 (contMDiffFormOn_const I M v (U : Set M))) = 0 :=
  (sectionD_complexMk _).trans (complexMk_eq_zero_iff.2 fun x _ => mextDeriv_const v x)

private theorem constToSheaf_comp_d : (constToSheaf I M F 𝕜 ≫ (complexXIso I M F 𝕜 0).inv) ≫
    (complex I M F 𝕜).d 0 1 = 0 := by
  refine ModuleSheaf.const_hom_ext fun v => ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ((congrArg _ ?_).trans
    (sectionD_complexMk_const (I := I) (𝕜 := 𝕜) v ⊤))
  exact (ConcreteCategory.comp_apply _ _ _).trans (congrArg _ (constToSheaf_constSection v))

variable (I M F 𝕜) in
/-- **The augmentation**: the constant functions are closed forms. -/
noncomputable def augmentation :
    (CochainComplex.singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).obj
      ((ModuleSheaf.const 𝕜 (TopCat.of M)).obj (.of 𝕜 F)) ⟶ complex I M F 𝕜 :=
  HomologicalComplex.mkHomFromSingle (constToSheaf I M F 𝕜 ≫ (complexXIso I M F 𝕜 0).inv)
    fun k hk => by
      obtain rfl : (0 : ℤ) + 1 = k := hk
      exact constToSheaf_comp_d

/-- **Poincaré's lemma for sheaves: the complex of the smooth forms is a resolution of the constant
sheaf.** -/
instance quasiIso_augmentation [FiniteDimensional ℝ E] [CompleteSpace F] :
    QuasiIso (augmentation I M F 𝕜) := by
  refine ModuleSheaf.quasiIso_mkHomFromSingle_of_local _ _ (fun n => isZero_complex_of_neg)
    (fun V x hx s hs => ?_) (fun V x hx b hb => ?_) fun n hn V x hx b hb => ?_
  · -- a section of the constant sheaf with the image zero is zero
    obtain ⟨U, hU, hxU, v, hv⟩ := ModuleSheaf.exists_res_eq_constSection (X := TopCat.of M) _ s hx
    have h1 : complexMk 𝕜 (contMDiffFormOn_const I M v (U : Set M)) = 0 := by
      rw [← constToSheaf_res_constSection, ← hv, ModuleSheaf.app_res, hs, map_zero]
    obtain rfl : v = 0 := DFunLike.congr_fun (complexMk_eq_zero_iff.1 h1 x hxU) 0
    exact ⟨U, hU, hxU, hv.trans ((congrArg _ (map_zero _)).trans (map_zero _))⟩
  · -- a closed form of degree 0 is constant near every point
    obtain ⟨ω, hω, rfl⟩ := exists_complexMk_eq (n := 0) b
    obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem (V.isOpen.mem_nhds hx)
      (eventually_eq_of_mem_closedForms (complexMk_mem_closedSections_iff.1 hb) hx))
    refine ⟨⟨U, hUo⟩, fun y hy => (hU hy).1, hxU, _,
      (res_complexMk _ hω).trans (Eq.trans ?_ (constToSheaf_res_constSection (ω x 0) _).symm)⟩
    refine complexMk_eq_complexMk_iff.2 fun y hy => ContinuousAlternatingMap.ext fun w => ?_
    exact (congrArg (ω y) (Subsingleton.elim _ _)).trans (hU hy).2
  · -- a closed form of positive degree is exact near every point
    obtain ⟨n, rfl⟩ : ∃ m : ℕ, n = (m + 1 : ℕ) := ⟨(n - 1).toNat, by lia⟩
    obtain ⟨ω, hω, rfl⟩ := exists_complexMk_eq b
    obtain ⟨U, hUo, hxU, hUV, -, h⟩ := exists_isOpen_forall_closedForms V.isOpen hx
      (I := I) (F := F) (𝕜 := 𝕜)
    obtain ⟨α, h1, h2⟩ := ((h n).le
      (closedForms_mono hUo hUV (complexMk_mem_closedSections_iff.1 hb)) :)
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by lia]
    refine ⟨⟨U, hUo⟩, hUV, hxU, complexMk 𝕜 (V := ⟨U, hUo⟩) h1,
      (res_complexMk _ hω).trans (Eq.trans ?_ (sectionD_complexMk _).symm)⟩
    exact complexMk_eq_complexMk_iff.2 fun y hy => (h2 y hy).symm

/-! ### De Rham's map -/

/-- A closed form on `O` as a closed section of the complex of sheaves. -/
noncomputable def closedSection (O : Opens M) (n : ℕ) : closedForms I F n 𝕜 O.isOpen →ₗ[𝕜]
    ModuleSheaf.closedSections (complex I M F 𝕜) O n where
  toFun ω := ⟨complexMk 𝕜 ω.2.1, complexMk_mem_closedSections_iff.2 ω.2⟩
  map_add' ω η := Subtype.ext (map_add ((complexXIso I M F 𝕜 n).inv.hom.app (op O)).hom
    (mk 𝕜 ω.2.1) (mk 𝕜 η.2.1))
  map_smul' c ω := Subtype.ext (map_smul ((complexXIso I M F 𝕜 n).inv.hom.app (op O)).hom
    c (mk 𝕜 ω.2.1))

/-- Every closed section of the complex is given by a closed form. -/
theorem closedSection_surjective (O : Opens M) (n : ℕ) :
    Function.Surjective (closedSection (I := I) (F := F) (𝕜 := 𝕜) O n) := by
  rintro ⟨s, hs⟩
  obtain ⟨ω, hω, rfl⟩ := exists_complexMk_eq s
  exact ⟨⟨ω, complexMk_mem_closedSections_iff.1 hs⟩, rfl⟩

/-- The section of a closed form is exact in the complex of sheaves if and only if the form is
exact. -/
theorem exists_sectionD_eq_closedSection_iff {O : Opens M} {ω : closedForms I F n 𝕜 O.isOpen} :
    (∃ t, ModuleSheaf.sectionD (complex I M F 𝕜) O (n - 1) n t = (closedSection O n ω).1) ↔
      ω.1 ∈ exactForms I F 𝕜 O.isOpen n := by
  cases n with
  | zero =>
    refine Iff.trans ?_ (complexMk_eq_zero_iff (𝕜 := 𝕜) (h := ω.2.1))
    refine ⟨fun ⟨t, ht⟩ => ht.symm.trans ((congrArg _ (ModuleSheaf.section_eq_of_isZero
      (isZero_complex_of_neg (by lia)) t 0)).trans (map_zero _)), fun h => ⟨0, ?_⟩⟩
    exact (map_zero _).trans h.symm
  | succ n =>
    rw [mem_exactForms_succ_iff, show ((n + 1 : ℕ) : ℤ) - 1 = n by lia]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨α, hα, rfl⟩ := exists_complexMk_eq t
      exact ⟨α, hα, complexMk_eq_complexMk_iff.1 ((sectionD_complexMk hα).symm.trans ht)⟩
    · rintro ⟨α, hα, h⟩
      exact ⟨complexMk 𝕜 hα, (sectionD_complexMk hα).trans (complexMk_eq_complexMk_iff.2 h)⟩

section Class

variable [FiniteDimensional ℝ E] [CompleteSpace F]
  [HasDerivedCategory.{w} (ModuleSheaf 𝕜 (TopCat.of M))]

variable (I M F 𝕜) in
/-- The constant sheaf `F` is isomorphic to the complex of the smooth forms in the derived
category. -/
noncomputable def augmentationIso : (singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).obj
    ((ModuleSheaf.const 𝕜 (TopCat.of M)).obj (.of 𝕜 F)) ≅ Q.obj (complex I M F 𝕜) :=
  (asIso (Q.map (augmentation I M F 𝕜)) :
    Q.obj ((CochainComplex.singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).obj
      ((ModuleSheaf.const 𝕜 (TopCat.of M)).obj (.of 𝕜 F))) ≅ _)

/-- The complex of the smooth forms in the place of the constant sheaf `F`, as coefficients. -/
private noncomputable def coefficients (A : DerivedCategory (ModuleSheaf 𝕜 (TopCat.of M))) (n : ℤ) :
    ShiftedHom A (Q.obj (complex I M F 𝕜)) n ≃ₗ[𝕜]
      ShiftedHom A ((singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).obj
        ((ModuleSheaf.const 𝕜 (TopCat.of M)).obj (.of 𝕜 F))) n :=
  Linear.homCongr 𝕜 (.refl _) ((shiftFunctor _ n).mapIso (augmentationIso I M F 𝕜).symm)

/-- **The class of a closed form** on `O` in the cohomology of `O` with coefficients in the constant
sheaf `F`: a shifted morphism from `P_O` to `F`. -/
noncomputable def closedFormClass (O : Opens M) (n : ℕ) : closedForms I F n 𝕜 O.isOpen →ₗ[𝕜]
    ShiftedHom ((singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).obj ((ModuleSheaf.free 𝕜 _).obj O))
      ((singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).obj
        ((ModuleSheaf.const 𝕜 (TopCat.of M)).obj (.of 𝕜 F))) (n : ℤ) :=
  (coefficients _ n).toLinearMap ∘ₗ
    ModuleSheaf.sectionClass (X := TopCat.of M) (A := complex I M F 𝕜) O n ∘ₗ closedSection O n

theorem closedFormClass_apply (O : Opens M) (ω : closedForms I F n 𝕜 O.isOpen) :
    closedFormClass O n ω =
      ModuleSheaf.sectionClass (X := TopCat.of M) (A := complex I M F 𝕜) O n (closedSection O n ω) ≫
        (augmentationIso I M F 𝕜).inv⟦(n : ℤ)⟧' :=
  congrArg (· ≫ (augmentationIso I M F 𝕜).inv⟦(n : ℤ)⟧') (Category.id_comp
    (ModuleSheaf.sectionClass (X := TopCat.of M) (A := complex I M F 𝕜) O n (closedSection O n ω)))

/-- The class of an exact form is zero. There is no condition on the topology of the manifold. -/
theorem closedFormClass_eq_zero {O : Opens M} {ω : closedForms I F n 𝕜 O.isOpen}
    (h : ω.1 ∈ exactForms I F 𝕜 O.isOpen n) : closedFormClass O n ω = 0 := by
  obtain ⟨t, ht⟩ := exists_sectionD_eq_closedSection_iff.2 h
  have h1 := ModuleSheaf.sectionClass_eq_zero (X := TopCat.of M) (s := closedSection O n ω) t ht
  exact (congrArg (coefficients _ n) h1).trans (map_zero (coefficients _ n))

section Split

variable [T2Space M] [SigmaCompactSpace M]

/-- The class of a closed form is zero if and only if the form is exact. -/
theorem closedFormClass_eq_zero_iff {O : Opens M} {ω : closedForms I F n 𝕜 O.isOpen} :
    closedFormClass O n ω = 0 ↔ ω.1 ∈ exactForms I F 𝕜 O.isOpen n :=
  ((coefficients _ n).map_eq_zero_iff).trans ((ModuleSheaf.sectionClass_eq_zero_iff
    (X := TopCat.of M) (s := closedSection O n ω) 0 fun p => isExtAcyclic_complex O p).trans
      exists_sectionD_eq_closedSection_iff)

/-- Every element of the cohomology is the class of a closed form. -/
theorem closedFormClass_surjective (O : Opens M) (n : ℕ) :
    Function.Surjective (closedFormClass (I := I) (F := F) (𝕜 := 𝕜) O n) :=
  (coefficients _ n).surjective.comp ((ModuleSheaf.sectionClass_surjective (X := TopCat.of M)
    (A := complex I M F 𝕜) 0 fun p => isExtAcyclic_complex O p).comp (closedSection_surjective O n))

end Split

/-- **De Rham's map**: the class of `ω` modulo exact forms goes to the class of `ω` in the
cohomology with coefficients in the constant sheaf. -/
noncomputable def deRhamMap (O : Opens M) (n : ℕ) : DeRhamCohomologyOn I F n 𝕜 O.isOpen →ₗ[𝕜]
    ShiftedHom ((singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).obj ((ModuleSheaf.free 𝕜 _).obj O))
      ((singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).obj
        ((ModuleSheaf.const 𝕜 (TopCat.of M)).obj (.of 𝕜 F))) (n : ℤ) :=
  Submodule.liftQ _ (closedFormClass O n) fun _ h => closedFormClass_eq_zero h

theorem deRhamMap_mk (O : Opens M) (ω : closedForms I F n 𝕜 O.isOpen) :
    deRhamMap O n (.mk ω) = closedFormClass O n ω := rfl

/-- **De Rham's theorem.** Let `M` be a Hausdorff manifold without boundary, of finite dimension and
with a countable basis of the topology, `O` an open subset and `F` a complete normed space over
`𝕜 = ℝ` or `ℂ`. The closed modulo the exact smooth forms on `O` of degree `n` with values in `F` are
the cohomology of `O` in degree `n` with coefficients in the constant sheaf `F`. -/
theorem bijective_deRhamMap [T2Space M] [SigmaCompactSpace M] (O : Opens M) (n : ℕ) :
    Function.Bijective (deRhamMap (I := I) (F := F) (𝕜 := 𝕜) O n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun x => ?_⟩
  · obtain ⟨ω, rfl⟩ := DeRhamCohomologyOn.mk_surjective c
    exact DeRhamCohomologyOn.mk_eq_zero_iff.2 (closedFormClass_eq_zero_iff.1
      ((deRhamMap_mk O ω).symm.trans hc))
  · obtain ⟨ω, rfl⟩ := closedFormClass_surjective (I := I) (F := F) (𝕜 := 𝕜) O n x
    exact ⟨.mk ω, deRhamMap_mk O ω⟩

/-- **De Rham's map is compatible with the restriction** to smaller open sets. -/
theorem deRhamMap_restrict {U O : Opens M} (h : U ≤ O) (c : DeRhamCohomologyOn I F n 𝕜 O.isOpen) :
    deRhamMap U n (DeRhamCohomologyOn.restrict (hU := U.isOpen) h c) =
      (singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).map
        ((ModuleSheaf.free 𝕜 _).map (homOfLE h : U ⟶ O)) ≫ deRhamMap O n c := by
  obtain ⟨ω, rfl⟩ := DeRhamCohomologyOn.mk_surjective c
  let i := (singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).map
    ((ModuleSheaf.free 𝕜 _).map (homOfLE h : U ⟶ O))
  refine (closedFormClass_apply U ⟨ω.1, closedForms_mono U.isOpen h ω.2⟩).trans (Eq.trans ?_
    (congrArg (i ≫ ·) (closedFormClass_apply O ω)).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) (Eq.trans ?_ (ModuleSheaf.sectionClass_res h (closedSection O n ω)))
  exact congrArg _ (Subtype.ext (res_complexMk h ω.2.1).symm)

section Equiv

variable [T2Space M] [SigmaCompactSpace M]

variable (I M F 𝕜 n) in
/-- **De Rham's theorem for the whole manifold**: the cohomology of the smooth forms on `M` is the
space of the shifted morphisms `𝕜 ⟶ F⟦n⟧` between the constant sheaves. For an open subset `O` apply
this to the manifold `O`. -/
noncomputable def deRhamEquiv : DeRhamCohomology I M F n 𝕜 ≃ₗ[𝕜]
    ShiftedHom ((singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).obj
        ((ModuleSheaf.const 𝕜 (TopCat.of M)).obj (.of 𝕜 𝕜)))
      ((singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).obj
        ((ModuleSheaf.const 𝕜 (TopCat.of M)).obj (.of 𝕜 F))) (n : ℤ) :=
  (LinearEquiv.ofBijective (deRhamMap (I := I) (F := F) (𝕜 := 𝕜) ⊤ n)
    (bijective_deRhamMap ⊤ n)).trans (Linear.homCongr 𝕜
      ((singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).mapIso
        (ModuleSheaf.freeTopIso 𝕜 (TopCat.of M))) (.refl _))

/-- The equivalence is de Rham's map for the open set `M`, composed with the isomorphism between
`P_M` and the constant sheaf `𝕜`. -/
theorem deRhamEquiv_apply (c : DeRhamCohomology I M F n 𝕜) : deRhamEquiv I M F 𝕜 n c =
    (singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).map
      (ModuleSheaf.freeTopIso 𝕜 (TopCat.of M)).inv ≫ deRhamMap ⊤ n c :=
  Category.comp_id ((singleFunctor (ModuleSheaf 𝕜 (TopCat.of M)) 0).map
    (ModuleSheaf.freeTopIso 𝕜 (TopCat.of M)).inv ≫ deRhamMap ⊤ n c)

end Equiv

end Class

end DeRhamSheaf
