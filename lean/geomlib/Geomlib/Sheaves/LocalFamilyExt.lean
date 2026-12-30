/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalFamilyClass
import Mathlib.Data.Int.Interval

/-!
# The morphisms of the derived category as classes of local maps

Let `S` be a finite set of finite sets, `M` a bounded complex of diagrams on `S` and `M'` a complex
of diagrams of injective modules that is bounded below. Then the shifted morphisms from `M` to `M'`
in the derived category of the diagrams are the closed local maps from `M` to `M'` modulo the
boundaries, see `Geomlib.Sheaves.LocalFamilyClass`. The same is true for families that are homotopy
equivalent to `M` and `M'`.

The proof uses the resolution of the family `M'`. Its terms are injective diagrams, and the
morphisms from a diagram `N` to its term of degree `n` are the local maps of degree `n` from `N` to
`M'`.

## Main definitions

* `FaceDiagram.LocalFamily.toResolution f`: the morphism from a diagram to the resolution of a
  family that a local map gives.
* `FaceDiagram.LocalFamily.endEquiv`: the isomorphism from the cohomology algebra of the local
  endomorphisms to the algebra of the shifted endomorphisms.

## Main results

* `FaceDiagram.LocalFamily.bijective_toResolution`: all morphisms from a diagram to the resolution
  come from local maps.
* `FaceDiagram.LocalFamily.injective_resolution_X`,
  `FaceDiagram.LocalFamily.isKInjective_resolution`: the resolution of a complex of diagrams of
  injective modules.
* `FaceDiagram.LocalFamily.homClass_surjective`: every shifted morphism is the class of a closed
  local map.
* `FaceDiagram.LocalFamily.homClass_eq_zero_iff`: the closed local maps with the class zero are the
  boundaries.
-/

open CategoryTheory LinearMap Finset DirectSum

universe v u

namespace FaceDiagram

variable {ι : Type u} [LinearOrder ι] {S : Set (Finset ι)} [S.OrdConnected] {R : Type u}
  [CommRing R]

namespace LocalFamily

variable {X Y Z : LocalFamily S R} {n : ℤ}

/-! ### Morphisms to the resolution -/

section Hom

variable {N : S ⥤ ModuleCat.{u} R}

/-- The morphism from a diagram `N` to the resolution of `Y` that a local map from `N` to `Y`
gives. It maps `m ∈ N L` to the composition of `f` with the morphism `corep R L ⟶ N`, `1 ↦ m`. -/
noncomputable def toResolution (f : localHom (ofDiagram N) Y n) : N ⟶ resolutionX Y n where
  app L := ModuleCat.ofHom
    { toFun m := (⟨f.1 ∘ₗ cochainMap (corepHom L m),
        comp_mem_localHom (zero_add n) f.2 (cochainMap_mem_closedHom _).1⟩ :
          localHom (ofDiagram (corep R L)) Y n)
      map_add' m m' := by
        refine Subtype.ext ?_
        rw [show corepHom L (m + m') = corepHom L m + corepHom L m' from
          map_add (corepEquiv L).symm m m']
        exact LinearMap.ext fun x => map_add f.1 _ _
      map_smul' c m := by
        refine Subtype.ext ?_
        rw [show corepHom L (c • m) = c • corepHom L m from map_smul (corepEquiv L).symm c m]
        exact LinearMap.ext fun x => map_smul f.1 c _ }
  naturality L L' h := by
    ext m
    exact Subtype.ext (congrArg (fun φ => f.1 ∘ₗ cochainMap φ) (corepHom_map (leOfHom h) m))

/-- The value of a morphism to the resolution at `m`, as a linear map. -/
private noncomputable def resolutionVal (ψ : N ⟶ resolutionX Y n) (I : S) :
    N.obj I →ₗ[R] (Cochain (corep R I) →ₗ[R] Y.Total) :=
  (show localHom (ofDiagram (corep R I)) Y n →ₗ[R] (Cochain (corep R I) →ₗ[R] Y.Total) from
    (localHom (ofDiagram (corep R I)) Y n).subtype) ∘ₗ (ψ.app I).hom

private theorem resolutionVal_mem (ψ : N ⟶ resolutionX Y n) (I : S) (m : N.obj I) :
    resolutionVal ψ I m ∈ localHom (ofDiagram (corep R I)) Y n :=
  (show localHom (ofDiagram (corep R I)) Y n from ψ.app I m).2

private theorem resolutionVal_map (ψ : N ⟶ resolutionX Y n) {L I : S} (h : L ≤ I) (m : N.obj L) :
    resolutionVal ψ I (N.map (homOfLE h) m) =
      resolutionVal ψ L m ∘ₗ cochainMap (corepMap h) := by
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ψ.naturality (homOfLE h))) m
  exact congrArg Subtype.val h1

private theorem resolutionVal_ext {ψ ψ' : N ⟶ resolutionX Y n}
    (h : ∀ L m, resolutionVal ψ L m = resolutionVal ψ' L m) : ψ = ψ' := by
  ext L m
  exact Subtype.ext (h L m)

/-- The local map of a morphism to the resolution. -/
private noncomputable def ofResolution [Fintype S] [DecidableEq S] (ψ : N ⟶ resolutionX Y n) :
    Cochain N →ₗ[R] Y.Total :=
  ∑ I : S, LinearMap.applyₗ (Pi.single I (corepOne le_rfl) : Cochain (corep R I)) ∘ₗ
    resolutionVal ψ I ∘ₗ LinearMap.proj (φ := fun I : S => N.obj I) I

private theorem ofResolution_apply [Fintype S] [DecidableEq S] (ψ : N ⟶ resolutionX Y n)
    (x : Cochain N) : ofResolution ψ x =
      ∑ I : S, resolutionVal ψ I (x I) (Pi.single I (corepOne le_rfl) : Cochain (corep R I)) := by
  rw [ofResolution, LinearMap.sum_apply]
  rfl

private theorem ofResolution_single [Fintype S] [DecidableEq S] (ψ : N ⟶ resolutionX Y n) (I : S)
    (m : N.obj I) : ofResolution ψ (Pi.single I m) =
      resolutionVal ψ I m (Pi.single I (corepOne le_rfl) : Cochain (corep R I)) := by
  rw [ofResolution_apply, sum_eq_single_of_mem I (mem_univ I), Pi.single_eq_same]
  intro J _ hJ
  rw [Pi.single_eq_of_ne hJ, map_zero, LinearMap.zero_apply]

private theorem ofResolution_mem [Fintype S] [DecidableEq S] (ψ : N ⟶ resolutionX Y n) :
    ofResolution ψ ∈ localHom (ofDiagram N) Y n := by
  refine ⟨fun x J hx => ?_, fun m x hx => ?_⟩
  · refine (congrFun (ofResolution_apply ψ x) J).trans ?_
    rw [Finset.sum_apply]
    refine sum_eq_zero fun I _ => ?_
    by_cases hI : I ≤ J
    · rw [show x I = 0 from hx I hI]
      exact congrFun (LinearMap.congr_fun (map_zero (resolutionVal ψ I)) _) J
    · exact (resolutionVal_mem ψ I (x I)).1 _ J fun I' h1 =>
        Pi.single_eq_of_ne (by rintro rfl; exact hI h1) _
  · refine (congrArg (· ∈ Y.totalGrading (m + n)) (ofResolution_apply ψ x)).mpr ?_
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : dim I.1 = m
    · subst hI
      refine (resolutionVal_mem ψ I (x I)).2 _ _ (mem_cochains_iff.2 fun J hJ => ?_)
      exact Pi.single_eq_of_ne (fun h => hJ (congrArg (fun J : S => dim J.1) h)) _
    · rw [show x I = 0 from mem_cochains_iff.1 hx I hI]
      refine (congrArg (· ∈ Y.totalGrading (m + n))
        (LinearMap.congr_fun (map_zero (resolutionVal ψ I)) _)).mpr (Submodule.zero_mem _)

/-- **The morphisms from a diagram to the resolution of** `Y` are the local maps to `Y`. -/
theorem bijective_toResolution [Finite S] :
    Function.Bijective (toResolution : localHom (ofDiagram N) Y n → (N ⟶ resolutionX Y n)) := by
  classical
  have := Fintype.ofFinite S
  have h1 (f : localHom (ofDiagram N) Y n) {L I : S} (h : L ≤ I) (m : N.obj L) :
      resolutionVal (toResolution f) L m (Pi.single I (corepOne h) : Cochain (corep R L)) =
        f.1 (Pi.single I (N.map (homOfLE h) m) : Cochain N) :=
    congrArg f.1 (cochainMap_corepHom_single h m)
  refine ⟨fun f g h => Subtype.ext (LinearMap.pi_ext fun I m => ?_), fun ψ =>
    ⟨⟨ofResolution ψ, ofResolution_mem ψ⟩, resolutionVal_ext fun L m =>
      LinearMap.pi_ext' fun I => corep_hom_ext fun hI => ?_⟩⟩
  · have h2 (f : localHom (ofDiagram N) Y n) : f.1 (Pi.single I m : Cochain N) =
        resolutionVal (toResolution f) I m (Pi.single I (corepOne le_rfl) : Cochain (corep R I)) :=
      ((h1 f le_rfl m).trans
        (congrArg (fun φ => f.1 (Pi.single I (φ.hom m) : Cochain N)) (N.map_id I))).symm
    exact (h2 f).trans ((congrArg (fun φ => resolutionVal φ I m
      (Pi.single I (corepOne le_rfl) : Cochain (corep R I))) h).trans (h2 g).symm)
  · refine (h1 _ hI m).trans ((ofResolution_single ψ I _).trans ?_)
    rw [resolutionVal_map ψ hI]
    refine congrArg (resolutionVal ψ L m) (funext fun J => ?_)
    rw [cochainMap_apply]
    change _ = (Pi.single I (corepOne hI) : Cochain (corep R L)) J
    rcases eq_or_ne J I with rfl | hJ
    · rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne hJ, Pi.single_eq_of_ne hJ, map_zero]

end Hom

section Complexes

variable {M M' : CochainComplex (S ⥤ ModuleCat.{u} R) ℤ}

/-- An element of the total module of a complex of diagrams is determined by its projections. -/
theorem ofComplex_ext {x y : (ofComplex M).Total}
    (h : ∀ q, complexProj M q x = complexProj M q y) : x = y := by
  refine funext fun I => funext fun q => ?_
  refine (complexIncl_complexProj_apply_self q x I).symm.trans ?_
  rw [h q]
  exact complexIncl_complexProj_apply_self q y I

/-- Local maps to the terms of a complex give a local map to the complex. -/
theorem exists_complexProj_comp_eq (f : ∀ q, localHom X (ofDiagram (M.X q)) (n - q)) :
    ∃ g ∈ localHom X (ofComplex M) n, ∀ q, complexProj M q ∘ₗ g = (f q).1 := by
  have h1 (q : ℤ) : complexIncl M q ∘ₗ (f q).1 ∈ localHom X (ofComplex M) n :=
    comp_mem_localHom (sub_add_cancel n q) (complexIncl_mem q) (f q).2
  let g : X.Total →ₗ[R] (ofComplex M).Total := LinearMap.pi fun I =>
    (LinearMap.pi fun q => (LinearMap.proj (φ := fun q => (M.X q).obj I) q) ∘ₗ
      (LinearMap.proj I : (ofComplex M).Total →ₗ[R] _) ∘ₗ complexIncl M q ∘ₗ (f q).1 :
        X.Total →ₗ[R] ∀ q, (M.X q).obj I)
  have h2 (x : X.Total) (I : S) (q : ℤ) : (g x I : ∀ q, (M.X q).obj I) q =
      (complexIncl M q ((f q).1 x) I : ∀ q, (M.X q).obj I) q := rfl
  refine ⟨g, ⟨fun x J hx => funext fun q => ?_, fun d x hx => mem_piGrading_iff.2 fun J =>
    mem_prodGrading_iff.2 fun q hq => ?_⟩, fun q => LinearMap.ext fun x => funext fun I => ?_⟩
  · exact (h2 x J q).trans (congrFun ((h1 q).1 x J hx) q)
  · exact (h2 x J q).trans
      (mem_prodGrading_iff.1 (mem_piGrading_iff.1 ((h1 q).2 d x hx) J) q hq)
  · refine (complexProj_apply q (g x) I).trans ((congrArg _ (h2 x I q)).trans ?_)
    exact (complexProj_apply q _ I).symm.trans (congrFun (complexProj_complexIncl q _) I)

/-- A complex of diagrams in the degrees from `a` to `b` is the sum of its terms. -/
theorem sum_complexIncl_complexProj (a b : ℤ) [M.IsStrictlyGE a] [M.IsStrictlyLE b]
    (x : (ofComplex M).Total) : ∑ p ∈ Icc a b, complexIncl M p (complexProj M p x) = x := by
  refine funext fun I => funext fun q => ?_
  refine (congrFun (Finset.sum_apply I _ _) q).trans ?_
  refine (Finset.sum_apply (M := fun q => (M.X q).obj I) q _ _).trans ?_
  by_cases hq : q ∈ Icc a b
  · refine (sum_eq_single_of_mem q hq fun p _ hp => ?_).trans
      (complexIncl_complexProj_apply_self q x I)
    exact complexIncl_apply_of_ne hp.symm _ I
  · have h1 : Limits.IsZero (M.X q) := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hq
      exact hq.elim (M.isZero_of_isStrictlyGE a q ·) (M.isZero_of_isStrictlyLE b q ·)
    exact (ModuleCat.subsingleton_of_isZero (h1.obj I)).elim _ _

/-- Local maps from the terms of a bounded complex give a local map from the complex. -/
theorem exists_comp_complexIncl_eq (a b : ℤ) [M.IsStrictlyGE a] [M.IsStrictlyLE b]
    (f : ∀ p q, p + n = q → localHom (ofDiagram (M.X p)) Y q) :
    ∃ g ∈ localHom (ofComplex M) Y n, ∀ p q h, g ∘ₗ complexIncl M p = (f p q h).1 := by
  refine ⟨∑ p ∈ Icc a b, (f p _ rfl).1 ∘ₗ complexProj M p, Submodule.sum_mem _ fun p _ =>
    comp_mem_localHom (neg_add_cancel_left p n) (f p _ rfl).2 (complexProj_mem p), ?_⟩
  rintro p _ rfl
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.sum_apply]
  have h0 {p' : ℤ} (hp : p' ≠ p) : complexProj M p' (complexIncl M p x) = 0 := by
    refine funext fun I => ?_
    rw [complexProj_apply, complexIncl_apply_of_ne hp]
    exact zsmul_zero _
  by_cases hp : p ∈ Icc a b
  · refine (sum_eq_single_of_mem p hp fun p' _ hp' => ?_).trans ?_
    · rw [LinearMap.comp_apply, h0 hp', map_zero]
    · rw [LinearMap.comp_apply, complexProj_complexIncl]
  · have h1 : Limits.IsZero (M.X p) := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hp
      exact hp.elim (M.isZero_of_isStrictlyGE a p ·) (M.isZero_of_isStrictlyLE b p ·)
    have h2 : x = 0 := funext fun I =>
      (ModuleCat.subsingleton_of_isZero (h1.obj I)).elim _ _
    rw [h2, map_zero]
    exact (sum_eq_zero fun p' _ => map_zero _).trans (map_zero _).symm

/-! ### The terms of the resolution -/

theorem comp_toResolution {N N' : S ⥤ ModuleCat.{u} R} (φ : N' ⟶ N)
    (f : localHom (ofDiagram N) Y n) : φ ≫ toResolution f = toResolution
      ⟨f.1 ∘ₗ cochainMap φ, comp_mem_localHom (zero_add n) f.2 (cochainMap_mem_closedHom φ).1⟩ := by
  ext L m
  exact Subtype.ext (congrArg (fun ψ => f.1 ∘ₗ cochainMap ψ) (corepHom_comp m φ).symm)

/-- **The terms of the resolution** of a complex of diagrams of injective modules are injective. -/
theorem injective_resolution_X [Finite S] (M : CochainComplex (S ⥤ ModuleCat.{u} R) ℤ)
    [∀ (q : ℤ) (J : S), Injective ((M.X q).obj J)] (n : ℤ) :
    Injective ((ofComplex M).resolution.X n) where
  factors {N N'} g i _ := by
    obtain ⟨f, rfl⟩ := bijective_toResolution.2 (g : N ⟶ resolutionX (ofComplex M) n)
    have h1 (q : ℤ) : complexProj M q ∘ₗ f.1 ∈ localMaps N (M.X q) (n - q) := by
      rw [← localHom_ofDiagram]
      exact comp_mem_localHom (sub_eq_add_neg n q).symm (complexProj_mem q) f.2
    choose f' hf' using fun q => exists_localPrecomp_eq i ⟨_, h1 q⟩
    obtain ⟨g, hg, hgf⟩ := exists_complexProj_comp_eq (M := M) (X := ofDiagram N') (n := n)
      fun q => ⟨(f' q).1, (localHom_ofDiagram N' (M.X q)).symm ▸ (f' q).2⟩
    refine ⟨toResolution ⟨g, hg⟩, (comp_toResolution i _).trans (congrArg _ (Subtype.ext ?_))⟩
    refine LinearMap.ext fun x => ofComplex_ext fun q => ?_
    exact (LinearMap.congr_fun (hgf q) (cochainMap i x)).trans
      (LinearMap.congr_fun (congrArg Subtype.val (hf' q)) x)

instance isStrictlyGE_resolution [Finite S] (M : CochainComplex (S ⥤ ModuleCat.{u} R) ℤ) (a : ℤ)
    [M.IsStrictlyGE a] : (ofComplex M).resolution.IsStrictlyGE a := by
  classical
  have := Fintype.ofFinite S
  refine (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn => Functor.isZero _ fun L =>
    @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun f g => ?_⟩
  suffices h : ∀ f : localHom (ofDiagram (corep R L)) (ofComplex M) n, f = 0 from
    (h f).trans (h g).symm
  intro f
  refine Subtype.ext (LinearMap.pi_ext fun I c => funext fun J => funext fun q => ?_)
  by_cases hq : q < a
  · exact (ModuleCat.subsingleton_of_isZero ((M.isZero_of_isStrictlyGE a q hq).obj J)).elim _ _
  by_cases hIJ : I ≤ J
  · have h1 : (Pi.single I c : Cochain (corep R L)) ∈
        (ofDiagram (corep R L)).totalGrading (dim I.1) := mem_cochains_iff.2 fun I' hI' =>
      Pi.single_eq_of_ne (fun h => hI' (congrArg (fun J : S => dim J.1) h)) _
    have h2 : dim I.1 ≤ dim J.1 := by
      have := card_le_card (show I.1 ⊆ J.1 from hIJ)
      unfold dim
      omega
    exact mem_prodGrading_iff.1 (mem_piGrading_iff.1 (f.2.2 _ _ h1) J) q (by omega)
  · exact congrFun (f.2.1 _ J fun I' hI' => Pi.single_eq_of_ne (by rintro rfl; exact hIJ hI') _) q

/-- **The resolution of a complex of diagrams of injective modules**, bounded below, is
K-injective. -/
theorem isKInjective_resolution [Finite S] (M : CochainComplex (S ⥤ ModuleCat.{u} R) ℤ) (a : ℤ)
    [M.IsStrictlyGE a] [∀ (q : ℤ) (J : S), Injective ((M.X q).obj J)] :
    (ofComplex M).resolution.IsKInjective :=
  have := injective_resolution_X M
  CochainComplex.isKInjective_of_injective _ a

/-! ### Local maps and cochains with values in the resolution -/

section Cochains

open CochainComplex

variable (Y n M) in
/-- A local map from a complex of diagrams `M` to `Y`, as a cochain from `M` to the resolution of
`Y`. -/
private noncomputable def toCochain :
    localHom (ofComplex M) Y n →ₗ[R] HomComplex.Cochain M Y.resolution n where
  toFun f := (HomComplex.Cochain.ofHom (resolutionι M)).comp (postCochain _ Y n f) (zero_add n)
  map_add' f g := by rw [map_add, HomComplex.Cochain.comp_add]
  map_smul' c f := by rw [map_smul, HomComplex.Cochain.comp_smul, RingHom.id_apply]

private theorem toCochain_v (f : localHom (ofComplex M) Y n) {p q : ℤ} (h : p + n = q) :
    (toCochain Y n M f).v p q h = toResolution (⟨f.1 ∘ₗ complexIncl M p,
      comp_mem_localHom h f.2 (complexIncl_mem p)⟩ : localHom (ofDiagram (M.X p)) Y q) := by
  refine (HomComplex.Cochain.zero_cochain_comp_v _ _ p q h).trans ?_
  rw [HomComplex.Cochain.ofHom_v]
  ext L m
  rfl

private theorem δ_toCochain {m : ℤ} (h : n + 1 = m) (f : localHom (ofComplex M) Y n) :
    HomComplex.δ n m (toCochain Y n M f) = toCochain Y m M ⟨_, bracket_mem_localHom h f.2⟩ := by
  refine (HomComplex.δ_ofHom_comp _ _ m).trans ?_
  rw [δ_postCochain h]
  rfl

private theorem δ_toCochain_eq_zero (f : closedHom (ofComplex M) Y n) :
    HomComplex.δ n (n + 1) (toCochain Y n M ⟨f.1, f.2.1⟩) = 0 := by
  rw [δ_toCochain rfl]
  exact (congrArg _ (Subtype.ext (show bracket _ Y n f.1 = 0 from f.2.2))).trans (map_zero _)

private theorem toCochain_bijective [Finite S] (a b : ℤ) [M.IsStrictlyGE a] [M.IsStrictlyLE b] :
    Function.Bijective (toCochain Y n M) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (LinearMap.ext fun x => ?_),
    fun z => ?_⟩
  · have h1 (p : ℤ) : f.1 ∘ₗ complexIncl M p = 0 := by
      have h2 := (toCochain_v f (p := p) rfl).symm.trans
        (congrArg (fun z => HomComplex.Cochain.v z p _ rfl) hf)
      refine congrArg Subtype.val (bijective_toResolution.1 (a₂ := 0) (h2.trans ?_))
      ext L m
      rfl
    refine (congrArg f.1 (sum_complexIncl_complexProj a b x)).symm.trans
      ((map_sum f.1 _ _).trans ?_)
    exact sum_eq_zero fun p _ => LinearMap.congr_fun (h1 p) _
  · choose f hf using fun p q h => bijective_toResolution.2
      (z.v p q h : M.X p ⟶ resolutionX Y q)
    obtain ⟨g, hg, hgf⟩ := exists_comp_complexIncl_eq a b f
    refine ⟨⟨g, hg⟩, ?_⟩
    ext p q h : 1
    refine (toCochain_v _ h).trans (Eq.trans ?_ (hf p q h))
    exact congrArg _ (Subtype.ext (hgf p q h))

end Cochains

/-! ### All morphisms come from local maps -/

section Main

open CochainComplex

variable [HasDerivedCategory.{v} (S ⥤ ModuleCat.{u} R)]

/-- The class of a closed local map from a complex of diagrams, composed with the comparison. -/
private theorem map_resolutionι_comp_homClass (f : closedHom (ofComplex M) Y n)
    (h : HomComplex.δ n (n + 1) (toCochain Y n M ⟨f.1, f.2.1⟩) = 0) :
    DerivedCategory.Q.map (resolutionι M) ≫ homClass (ofComplex M) Y n f =
      (HomComplex.Cocycle.mk (toCochain Y n M ⟨f.1, f.2.1⟩) (n + 1) rfl h).derivedClass := by
  refine (HomComplex.Cocycle.derivedClass_precomp _ _).symm.trans (congrArg _ (Subtype.ext ?_))
  rfl

variable [Finite S]

private theorem homClass_surjective_of_isKInjective (a b : ℤ) [M.IsStrictlyGE a]
    [M.IsStrictlyLE b] [Y.resolution.IsKInjective] :
    Function.Surjective (homClass (ofComplex M) Y n) := fun α => by
  obtain ⟨z, hz⟩ := HomComplex.Cocycle.derivedClass_surjective
    (DerivedCategory.Q.map (resolutionι M) ≫ α)
  obtain ⟨f, hf⟩ := (toCochain_bijective (Y := Y) (n := n) a b).2 z.1
  have h1 : toCochain Y (n + 1) M ⟨_, bracket_mem_localHom rfl f.2⟩ = 0 := by
    rw [← δ_toCochain rfl, hf]
    exact z.δ_eq_zero (n + 1)
  have h2 : f.1 ∈ closedHom (ofComplex M) Y n :=
    ⟨f.2, congrArg Subtype.val ((toCochain_bijective a b).1 (h1.trans (map_zero _).symm))⟩
  refine ⟨⟨f.1, h2⟩, ?_⟩
  refine (cancel_epi (DerivedCategory.Q.map (resolutionι M))).1 (Eq.trans ?_ hz)
  refine (map_resolutionι_comp_homClass ⟨f.1, h2⟩ (δ_toCochain_eq_zero ⟨f.1, h2⟩)).trans ?_
  exact congrArg _ (Subtype.ext hf)

private theorem mem_boundaryHom_of_isKInjective (a b : ℤ) [M.IsStrictlyGE a]
    [M.IsStrictlyLE b] [Y.resolution.IsKInjective] {f : closedHom (ofComplex M) Y n}
    (hf : homClass (ofComplex M) Y n f = 0) : f.1 ∈ boundaryHom (ofComplex M) Y n := by
  have h1 := ((map_resolutionι_comp_homClass f (δ_toCochain_eq_zero f)).symm.trans
    (congrArg (DerivedCategory.Q.map (resolutionι M) ≫ ·) hf)).trans Limits.comp_zero
  obtain ⟨z, hz⟩ := (HomComplex.mem_coboundaries_iff _ (n - 1) (sub_add_cancel n 1)).1
    (HomComplex.Cocycle.derivedClass_eq_zero_iff.1 h1)
  obtain ⟨g, rfl⟩ := (toCochain_bijective a b).2 z
  rw [δ_toCochain (sub_add_cancel n 1)] at hz
  exact (mem_boundaryHom_iff (sub_add_cancel n 1)).2
    ⟨g, g.2, congrArg Subtype.val ((toCochain_bijective a b).1 hz)⟩

end Main

end Complexes

/-! ### Homotopy equivalent families -/

section Transport

variable [HasDerivedCategory.{v} (S ⥤ ModuleCat.{u} R)] {X₀ Y₀ : LocalFamily S R}

/-- The surjectivity of the class for `X₀` and `Y₀` gives the surjectivity for homotopy equivalent
families. -/
private theorem homClass_surjective_of_homotopyEquivalent (hX : HomotopyEquivalent X X₀)
    (hY : HomotopyEquivalent Y Y₀) (h : Function.Surjective (homClass X₀ Y₀ n)) :
    Function.Surjective (homClass X Y n) := fun α => by
  obtain ⟨f, hf, g, hg, k, hk, k', hk', e⟩ := hX
  obtain ⟨f', hf', g', hg', l, hl, l', hl', e'⟩ := hY
  let u : closedHom X X₀ 0 := ⟨f, mem_closedHom_zero hf e.comm⟩
  let v : closedHom Y₀ Y 0 := ⟨g', mem_closedHom_zero hg' e'.comm'⟩
  obtain ⟨z, hz⟩ := h ((isoOfHomotopyEquiv e hf hg hk hk').inv ≫ α ≫
    (isoOfHomotopyEquiv e' hf' hg' hl hl').hom⟦n⟧')
  refine ⟨⟨v.1 ∘ₗ z.1 ∘ₗ u.1, comp_mem_closedHom (add_zero n) v.2
    (comp_mem_closedHom (zero_add n) z.2 u.2)⟩, ?_⟩
  rw [homClass_comp (zero_add n) v ⟨z.1 ∘ₗ u.1, comp_mem_closedHom (zero_add n) z.2 u.2⟩,
    homClass_comp (add_zero n) z u, homClass_eq_hom e hf hg hk hk',
    homClass_eq_inv e' hf' hg' hl hl', hz, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  simp [← Functor.map_comp]

/-- If only boundaries have the class zero for `X₀` and `Y₀`, the same is true for homotopy
equivalent families. -/
private theorem mem_boundaryHom_of_homotopyEquivalent (hX : HomotopyEquivalent X X₀)
    (hY : HomotopyEquivalent Y Y₀)
    (h : ∀ f : closedHom X₀ Y₀ n, homClass X₀ Y₀ n f = 0 → f.1 ∈ boundaryHom X₀ Y₀ n)
    {z : closedHom X Y n} (hz : homClass X Y n z = 0) : z.1 ∈ boundaryHom X Y n := by
  obtain ⟨f, hf, g, hg, k, hk, k', hk', e⟩ := hX
  obtain ⟨f', hf', g', hg', l, hl, l', hl', e'⟩ := hY
  let u : closedHom X₀ X 0 := ⟨g, mem_closedHom_zero hg e.comm'⟩
  let v : closedHom Y Y₀ 0 := ⟨f', mem_closedHom_zero hf' e'.comm⟩
  have h1 : (v.1 ∘ₗ z.1 ∘ₗ u.1) ∈ boundaryHom X₀ Y₀ n := by
    refine h ⟨_, comp_mem_closedHom (add_zero n) v.2 (comp_mem_closedHom (zero_add n) z.2 u.2)⟩ ?_
    rw [homClass_comp (zero_add n) v ⟨z.1 ∘ₗ u.1, comp_mem_closedHom (zero_add n) z.2 u.2⟩,
      homClass_comp (add_zero n) z u, hz, ShiftedHom.comp_zero, ShiftedHom.zero_comp]
  have h2 : g' ∘ₗ (v.1 ∘ₗ z.1 ∘ₗ u.1) ∘ₗ f ∈ boundaryHom X Y n :=
    comp_mem_boundaryHom' (add_zero n) (mem_closedHom_zero hg' e'.comm')
      (comp_mem_boundaryHom (zero_add n) h1 (mem_closedHom_zero hf e.comm))
  have h3 := comp_mem_boundaryHom (add_zero n) (e'.one_sub_mem_boundaryHom hl) z.2
  have h4 := comp_mem_boundaryHom' (zero_add n) (comp_mem_closedHom (add_zero n)
    (comp_mem_closedHom (add_zero 0) (mem_closedHom_zero hg' e'.comm') v.2) z.2)
      (e.one_sub_mem_boundaryHom hk)
  convert Submodule.add_mem _ h2 (Submodule.add_mem _ h3 h4) using 1
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub, u, v]
  abel

end Transport

/-! ### All morphisms come from local maps -/

section Main

variable [HasDerivedCategory.{v} (S ⥤ ModuleCat.{u} R)] [Finite S]
  {M M' : CochainComplex (S ⥤ ModuleCat.{u} R) ℤ} [∀ (q : ℤ) (J : S), Injective ((M'.X q).obj J)]

/-- **Every morphism in the derived category is the class of a local map.** Here `X` and `Y` are
homotopy equivalent to complexes of diagrams `M` and `M'`, for example equal to them. `M` is
bounded, `M'` is bounded below and consists of injective modules. -/
theorem homClass_surjective (a b a' : ℤ) [M.IsStrictlyGE a] [M.IsStrictlyLE b]
    [M'.IsStrictlyGE a'] (hX : HomotopyEquivalent X (ofComplex M))
    (hY : HomotopyEquivalent Y (ofComplex M')) (n : ℤ) :
    Function.Surjective (homClass X Y n) :=
  have := isKInjective_resolution M' a'
  homClass_surjective_of_homotopyEquivalent hX hY (homClass_surjective_of_isKInjective a b)

/-- **The local maps with the class zero are the boundaries.** -/
theorem homClass_eq_zero_iff (a b a' : ℤ) [M.IsStrictlyGE a] [M.IsStrictlyLE b]
    [M'.IsStrictlyGE a'] (hX : HomotopyEquivalent X (ofComplex M))
    (hY : HomotopyEquivalent Y (ofComplex M')) {n : ℤ} (f : closedHom X Y n) :
    homClass X Y n f = 0 ↔ f.1 ∈ boundaryHom X Y n :=
  have := isKInjective_resolution M' a'
  ⟨mem_boundaryHom_of_homotopyEquivalent hX hY fun _ =>
    mem_boundaryHom_of_isKInjective a b, homClass_eq_zero⟩

private theorem endClass_surjective (a b : ℤ) [M'.IsStrictlyGE a] [M'.IsStrictlyLE b]
    (hX : HomotopyEquivalent X (ofComplex M')) : Function.Surjective (endClass X) := fun x => by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n x =>
    obtain ⟨f, hf⟩ := homClass_surjective a b a hX hX n x
    exact ⟨DirectSum.of _ n f, (endClass_of f).trans (congrArg ShiftedEnd.of hf)⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩

omit [Finite S] in
private theorem endClass_apply (x : ⨁ n, closedEnd X n) (n : ℤ) :
    (endClass X x : ⨁ n, ShiftedHom X.derivedObject X.derivedObject n) n =
      homClass X X n (x n) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m f =>
    rw [endClass_of]
    by_cases h : m = n
    · subst h
      rw [DirectSum.of_eq_same]
      exact DirectSum.of_eq_same _ _
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
      exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, hx, hy]
    exact (map_add _ _ _).symm

/-- The endomorphisms with the class zero are the elements of the ideal of the boundaries. -/
theorem endClass_eq_zero_iff (a b : ℤ) [M'.IsStrictlyGE a] [M'.IsStrictlyLE b]
    (hX : HomotopyEquivalent X (ofComplex M')) {x : ⨁ n, closedEnd X n} :
    endClass X x = 0 ↔ x ∈ boundaryIdeal X := by
  refine ⟨fun h n => (homClass_eq_zero_iff a b a hX hX (x n)).1 ?_, endClass_eq_zero⟩
  rw [← endClass_apply, h]
  rfl

/-- **The algebra of the shifted endomorphisms** is the cohomology algebra of the local
endomorphisms. Here `M'` is bounded, and `X` is homotopy equivalent to it, for example a minimal
model of it. -/
noncomputable def endEquiv (a b : ℤ) [M'.IsStrictlyGE a] [M'.IsStrictlyLE b]
    (hX : HomotopyEquivalent X (ofComplex M')) :
    EndCohomology X ≃ₐ[R] ShiftedEnd X.derivedObject :=
  .ofBijective (Ideal.Quotient.liftₐ (boundaryIdeal X) (endClass X) fun _ => endClass_eq_zero)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((endClass_eq_zero_iff a b hX).1 hx), fun y =>
        let ⟨x, hx⟩ := endClass_surjective a b hX y
        ⟨Ideal.Quotient.mk _ x, hx⟩⟩

theorem endEquiv_mk (a b : ℤ) [M'.IsStrictlyGE a] [M'.IsStrictlyLE b]
    (hX : HomotopyEquivalent X (ofComplex M')) (x : ⨁ n, closedEnd X n) :
    endEquiv a b hX (Ideal.Quotient.mk _ x) = endClass X x :=
  rfl

end Main

end LocalFamily

end FaceDiagram
