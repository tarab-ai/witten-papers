/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalComplex
import Geomlib.Sheaves.VertexInsertion
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Extensions of diagrams and local maps

Let `S` be a finite set of finite sets that contains with `I ⊆ J` also all sets between `I` and `J`,
for example a finite simplicial complex. Let `M` and `M'` be diagrams of modules on `S`, and let the
modules `M' J` be injective, which is no condition over a field. Then the group `Ext M M' n` in the
abelian category of the diagrams is the cohomology in degree `n` of the complex of the local maps
from `M` to `M'`.

For the proof an injective resolution of `M'` is constructed. The diagram `corep R L` with the value
`R` at the sets `I ≥ L` represents the evaluation at `L`. The resolution has in degree `n` the
diagram that maps `L` to the module of the local maps of degree `n` from `corep R L` to `M'`. The
morphisms from `M` to this diagram are the local maps of degree `n` from `M` to `M'`.

## Main definitions

* `FaceDiagram.corep R L`: the diagram that represents the evaluation at `L`.
* `FaceDiagram.corepEquiv`: the morphisms from `corep R L` to `M` are the elements of `M L`.
* `FaceDiagram.resolutionComplex M'`: the resolution of `M'`.
* `FaceDiagram.localExtClass M M' n`: the class in `Ext M M' n` of a local map of degree `n` with
  differential `0`.

## Main results

* `FaceDiagram.resolutionHomEquiv`: the morphisms to the resolution are the local maps.
* `FaceDiagram.exists_localCobd_eq`: the complex of the local maps from `corep R L` to `M'` is exact
  in all degrees different from `0`.
* `FaceDiagram.localInjectiveResolution`: the injective resolution of `M'`.
* `FaceDiagram.localComplexHomologyEquiv`: the cohomology of the complex of the local maps is `Ext`.
* `FaceDiagram.acyclic_corep`: the cohomology of `corep R L` is zero if `S` has a greatest element
  different from `L`.

Examples are in `Geomlib.Sheaves.LocalExtExamples` and in `Geomlib.Sheaves.CechExt`.
-/

open CategoryTheory LinearMap Finset

universe u v w

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X Y : C}

/-- The case of degree `0` of `CategoryTheory.InjectiveResolution.extMk_eq_zero_iff`. -/
theorem extMk_eq_zero_iff_of_zero (T : InjectiveResolution Y) (f : X ⟶ T.cocomplex.X 0)
    (hf : f ≫ T.cocomplex.d 0 1 = 0) : T.extMk f 1 rfl hf = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← T.extEquivCohomologyClass.apply_eq_iff_eq, extEquivCohomologyClass_extMk,
      extEquivCohomologyClass_zero, CochainComplex.HomComplex.CohomologyClass.mk_eq_zero_iff,
      CochainComplex.HomComplex.Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (-1)
        (by lia)] at h
    obtain ⟨g, hg⟩ := h
    rw [(T.cochainComplex.isZero_of_isStrictlyGE 0 (-1) (by lia)).eq_zero_of_tgt g,
      Limits.zero_comp] at hg
    rwa [eq_comm, Preadditive.IsIso.comp_right_eq_zero] at hg
  · subst h
    exact extMk_zero _ _ _

variable {R : Type*} [CommRing R] [Linear R C]

variable (R X) in
/-- `CategoryTheory.InjectiveResolution.extMk` as a linear map: the class in `Ext X Y n` of a
morphism `f` from `X` to the object of degree `n` of an injective resolution of `Y`, with
`f ≫ d = 0`. -/
noncomputable def extClass (T : InjectiveResolution Y) (n : ℕ) :
    ker (Linear.rightComp R X (T.cocomplex.d n (n + 1))) →ₗ[R] Abelian.Ext X Y n where
  toFun f := T.extMk f.1 (n + 1) rfl f.2
  map_add' f g := (T.add_extMk f.1 g.1 (n + 1) rfl f.2 g.2).symm
  map_smul' c f := (T.smul_extMk c f.1 (n + 1) rfl f.2).symm

theorem extClass_surjective (T : InjectiveResolution Y) (n : ℕ) :
    Function.Surjective (T.extClass X R n) := fun α =>
  let ⟨f, hf, h⟩ := T.extMk_surjective α (n + 1) rfl
  ⟨⟨f, hf⟩, h⟩

theorem extClass_zero_eq_zero_iff (T : InjectiveResolution Y)
    (f : ker (Linear.rightComp R X (T.cocomplex.d 0 (0 + 1)))) :
    T.extClass X R 0 f = 0 ↔ f.1 = 0 :=
  T.extMk_eq_zero_iff_of_zero f.1 f.2

theorem extClass_succ_eq_zero_iff (T : InjectiveResolution Y) (n : ℕ)
    (f : ker (Linear.rightComp R X (T.cocomplex.d (n + 1) (n + 1 + 1)))) :
    T.extClass X R (n + 1) f = 0 ↔ ∃ g : X ⟶ T.cocomplex.X n, g ≫ T.cocomplex.d n (n + 1) = f.1 :=
  T.extMk_eq_zero_iff f.1 (n + 1 + 1) rfl f.2 n rfl

end CategoryTheory.InjectiveResolution

namespace FaceDiagram

/-! ### The diagrams that represent the evaluation -/

section Corep

variable {ι : Type u} {R : Type u} [CommRing R] {S : Set (Finset ι)} {M N : S ⥤ ModuleCat.{u} R}

variable (R) in
/-- The submodule of `R` that is `R` if `L ≤ I`, and `0` otherwise. -/
def corepSubmodule (L I : S) : Submodule R R where
  carrier := {c | ¬ L ≤ I → c = 0}
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  zero_mem' _ := rfl
  smul_mem' c x hx h := by rw [hx h, smul_zero]

variable (R) in
/-- The diagram with the value `R` at the sets `I` with `L ≤ I`, and `0` at the other sets. The
restrictions are the identity or zero. It represents the evaluation at `L`, see
`FaceDiagram.corepEquiv`. -/
def corep (L : S) : S ⥤ ModuleCat.{u} R where
  obj I := .of R (corepSubmodule R L I)
  map {_ _} h := ModuleCat.ofHom (Submodule.inclusion fun _ hc hJ =>
    hc fun hI => hJ (hI.trans (leOfHom h)))

/-- The element `1` of the diagram `corep R L` at a set `I ≥ L`. -/
def corepOne {L I : S} (h : L ≤ I) : (corep R L).obj I :=
  (⟨1, fun h' => absurd h h'⟩ : corepSubmodule R L I)

theorem corep_map_corepOne {L I J : S} (h : L ≤ I) (h' : I ≤ J) :
    (corep R L).map (homOfLE h') (corepOne h) = corepOne (h.trans h') :=
  rfl

theorem corep_eq_smul_corepOne {L I : S} (h : L ≤ I) (c : (corep R L).obj I) :
    c = (Subtype.val (show corepSubmodule R L I from c)) • corepOne h :=
  Subtype.ext (mul_one _).symm

theorem corep_eq_zero {L I : S} (h : ¬ L ≤ I) (c : (corep R L).obj I) : c = 0 :=
  Subtype.ext ((show corepSubmodule R L I from c).2 h)

/-- Two linear maps on the value of `corep R L` at `I` are equal if they agree on the element `1`.
-/
theorem corep_hom_ext {L I : S} {N : Type*} [AddCommGroup N] [Module R N]
    {f g : (corep R L).obj I →ₗ[R] N} (h : ∀ h : L ≤ I, f (corepOne h) = g (corepOne h)) :
    f = g := by
  refine LinearMap.ext fun c => ?_
  by_cases hI : L ≤ I
  · rw [corep_eq_smul_corepOne hI c, map_smul, map_smul, h hI]
  · rw [corep_eq_zero hI c, map_zero, map_zero]

open Classical in
private noncomputable def corepHomApp (L : S) (m : M.obj L) (I : S) :
    (corep R L).obj I →ₗ[R] M.obj I :=
  (LinearMap.toSpanSingleton R (M.obj I) (if h : L ≤ I then M.map (homOfLE h) m else 0)) ∘ₗ
    (corepSubmodule R L I).subtype

private theorem corepHomApp_corepOne {L I : S} (h : L ≤ I) (m : M.obj L) :
    corepHomApp L m I (corepOne h) = M.map (homOfLE h) m := by
  refine (one_smul R _).trans ?_
  rw [dite_eq_left h]

/-- The morphism from `corep R L` to a diagram `M` that maps `1` to the element `m` of `M L`. -/
noncomputable def corepHom (L : S) (m : M.obj L) : corep R L ⟶ M where
  app I := ModuleCat.ofHom (corepHomApp L m I)
  naturality I J h := by
    refine ModuleCat.hom_ext (corep_hom_ext fun hL => ?_)
    refine (corepHomApp_corepOne (hL.trans (leOfHom h)) m).trans ?_
    refine Eq.trans ?_ (congrArg (M.map h) (corepHomApp_corepOne hL m)).symm
    rw [← ModuleCat.comp_apply, ← M.map_comp]
    rfl

theorem corepHom_app_corepOne {L I : S} (h : L ≤ I) (m : M.obj L) :
    (corepHom L m).app I (corepOne h) = M.map (homOfLE h) m :=
  corepHomApp_corepOne h m

/-- Two morphisms from `corep R L` are equal if they agree on the element `1` at `L`. -/
theorem corep_ext {L : S} {φ ψ : corep R L ⟶ M}
    (h : φ.app L (corepOne le_rfl) = ψ.app L (corepOne le_rfl)) : φ = ψ := by
  ext1
  funext I
  refine ModuleCat.hom_ext (corep_hom_ext fun hL => ?_)
  have h1 (χ : corep R L ⟶ M) :
      χ.app I (corepOne hL) = M.map (homOfLE hL) (χ.app L (corepOne le_rfl)) := by
    rw [← corep_map_corepOne le_rfl hL, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      χ.naturality]
  exact (h1 φ).trans ((congrArg _ h).trans (h1 ψ).symm)

theorem corepHom_app_self {L : S} (m : M.obj L) :
    (corepHom L m).app L (corepOne le_rfl) = m :=
  (corepHom_app_corepOne le_rfl m).trans (congrArg (fun f => f.hom m) (M.map_id L))

/-- **The diagram** `corep R L` **represents the evaluation at** `L`. -/
noncomputable def corepEquiv (L : S) : (corep R L ⟶ M) ≃ₗ[R] M.obj L where
  toFun φ := φ.app L (corepOne le_rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := corepHom L m
  left_inv _ := corep_ext (corepHom_app_self _)
  right_inv m := corepHom_app_self m

/-- The morphism between the representing diagrams for `L ≤ L'`. -/
def corepMap {L L' : S} (h : L ≤ L') : corep R L' ⟶ corep R L where
  app _ := ModuleCat.ofHom (Submodule.inclusion fun _ hc hI => hc fun hI' => hI (h.trans hI'))
  naturality _ _ _ := rfl

/-- The diagrams `corep R L` are projective: the morphisms to `M` are the elements of `M L`. -/
instance (L : S) : Projective (corep R L) where
  factors {E X} f e _ := by
    have h : Function.Surjective (e.app L) :=
      (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app e).1 ‹_› L)
    obtain ⟨m, hm⟩ := h (f.app L (corepOne le_rfl))
    refine ⟨corepHom L m, corep_ext ?_⟩
    exact (congrArg (e.app L) (corepHom_app_self m)).trans hm

theorem corepHom_comp {N : S ⥤ ModuleCat.{u} R} {L : S} (m : M.obj L) (φ : M ⟶ N) :
    corepHom L m ≫ φ = corepHom L (φ.app L m) :=
  corep_ext ((congrArg (φ.app L) (corepHom_app_self m)).trans (corepHom_app_self _).symm)

theorem corepHom_map {L L' : S} (h : L ≤ L') (m : M.obj L) :
    corepHom L' (M.map (homOfLE h) m) = corepMap h ≫ corepHom L m :=
  corep_ext ((corepHom_app_self _).trans (corepHom_app_corepOne h m).symm)

end Corep

/-- Over a semisimple ring, for example a field, all modules are injective. So the hypothesis on the
diagram `M'` in the theorems below is satisfied. -/
theorem injective_of_isSemisimpleRing {R : Type u} [Ring R] [IsSemisimpleRing R]
    (V : ModuleCat.{u} R) : Injective V :=
  have := Module.injective_of_isSemisimpleRing R V
  Module.injective_object_of_injective_module R V

/-! ### The resolution -/

section Resolution

variable {ι : Type u} [LinearOrder ι] {R : Type u} [CommRing R] {S : Set (Finset ι)}
  {M N M' : S ⥤ ModuleCat.{u} R} {r s : ℤ}

variable (M' r) in
/-- The restriction of the local maps along a morphism of diagrams. -/
def localPrecomp (φ : N ⟶ M) : localMaps M M' r →ₗ[R] localMaps N M' r :=
  (LinearMap.lcomp R (Cochain M') (cochainMap φ)).restrict fun _ hf =>
    zero_add r ▸ comp_mem_localMaps hf (cochainMap_mem_localMaps φ)

omit [LinearOrder ι] in
theorem coe_localPrecomp (φ : N ⟶ M) (f : localMaps M M' r) :
    (localPrecomp M' r φ f : Cochain N →ₗ[R] Cochain M') = f.1 ∘ₗ cochainMap φ :=
  rfl

variable (M') in
/-- The diagram of the local maps of degree `r` from `corep R L` to `M'`. -/
def resolutionObj (r : ℤ) : S ⥤ ModuleCat.{u} R where
  obj L := .of R (localMaps (corep R L) M' r)
  map h := ModuleCat.ofHom (localPrecomp M' r (corepMap (leOfHom h)))

variable (M') in
/-- The differential of the resolution. -/
noncomputable def resolutionD (r s : ℤ) (h : r + 1 = s) :
    resolutionObj M' r ⟶ resolutionObj M' s where
  app _ := ModuleCat.ofHom (hasDegree_localCobd.restrict h)
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ =>
    Subtype.ext (localCobd_comp_cochainMap _ _))

theorem resolutionD_comp [S.OrdConnected] (r s t : ℤ) (h : r + 1 = s) (h' : s + 1 = t) :
    resolutionD M' r s h ≫ resolutionD M' s t h' = 0 := by
  ext L f
  exact Subtype.ext (LinearMap.congr_fun localCobd_mul_self f.1)

/-- The morphism from `M` to the diagram of the local maps that a local map from `M` gives. -/
noncomputable def resolutionHom (f : localMaps M M' r) : M ⟶ resolutionObj M' r where
  app L := ModuleCat.ofHom
    { toFun m := localPrecomp M' r (corepHom L m) f
      map_add' m m' := by
        rw [show corepHom L (m + m') = corepHom L m + corepHom L m' from
          map_add (corepEquiv L).symm m m']
        exact Subtype.ext (LinearMap.ext fun x => map_add f.1 _ _)
      map_smul' c m := by
        rw [show corepHom L (c • m) = c • corepHom L m from map_smul (corepEquiv L).symm c m]
        exact Subtype.ext (LinearMap.ext fun x => map_smul f.1 _ _) }
  naturality L L' h := ModuleCat.hom_ext (LinearMap.ext fun m =>
    congrArg (fun φ => localPrecomp M' r φ f) (corepHom_map (leOfHom h) m))

theorem resolutionHom_comp_resolutionD (f : localMaps M M' r) (s : ℤ) (h : r + 1 = s) :
    resolutionHom f ≫ resolutionD M' r s h = resolutionHom (hasDegree_localCobd.restrict h f) := by
  ext L m
  exact Subtype.ext (localCobd_comp_cochainMap _ _)

omit [LinearOrder ι] in
/-- Local maps on a finite product are determined by the images of the families with one component
different from zero. -/
theorem localMaps_ext [Finite S] [DecidableEq S] {f g : Cochain M →ₗ[R] Cochain M'}
    (h : ∀ I (m : M.obj I), f (Pi.single I m) = g (Pi.single I m)) : f = g :=
  LinearMap.pi_ext h

section Inverse

variable [DecidableEq S]

omit [LinearOrder ι] in
theorem cochainMap_corepHom_single {L I : S} (h : L ≤ I) (m : M.obj L) :
    cochainMap (corepHom L m) (Pi.single I (corepOne h)) = Pi.single I (M.map (homOfLE h) m) := by
  funext J
  rw [cochainMap_apply]
  rcases eq_or_ne J I with rfl | hJ
  · rw [Pi.single_eq_same, Pi.single_eq_same, corepHom_app_corepOne]
  · rw [Pi.single_eq_of_ne hJ, Pi.single_eq_of_ne hJ, map_zero]

/-- The value of a morphism to the resolution, as a linear map between the cochains. -/
private noncomputable def resolutionVal (ψ : M ⟶ resolutionObj M' r) (I : S) :
    M.obj I →ₗ[R] (Cochain (corep R I) →ₗ[R] Cochain M') :=
  (localMaps (corep R I) M' r).subtype ∘ₗ (ψ.app I).hom

omit [LinearOrder ι] [DecidableEq S] in
private theorem resolutionVal_mem (ψ : M ⟶ resolutionObj M' r) (I : S) (m : M.obj I) :
    resolutionVal ψ I m ∈ localMaps (corep R I) M' r :=
  (show localMaps (corep R I) M' r from ψ.app I m).2

omit [LinearOrder ι] [DecidableEq S] in
private theorem resolutionVal_map (ψ : M ⟶ resolutionObj M' r) {L I : S} (h : L ≤ I)
    (m : M.obj L) : resolutionVal ψ I (M.map (homOfLE h) m) =
      resolutionVal ψ L m ∘ₗ cochainMap (corepMap h) := by
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ψ.naturality (homOfLE h))) m
  exact congrArg Subtype.val h1

omit [LinearOrder ι] [DecidableEq S] in
private theorem resolutionVal_ext {ψ ψ' : M ⟶ resolutionObj M' r}
    (h : ∀ L m, resolutionVal ψ L m = resolutionVal ψ' L m) : ψ = ψ' := by
  ext L m
  exact Subtype.ext (h L m)

omit [LinearOrder ι] in
private theorem resolutionVal_resolutionHom_single (f : localMaps M M' r) {L I : S} (h : L ≤ I)
    (m : M.obj L) : resolutionVal (resolutionHom f) L m (Pi.single I (corepOne h)) =
      f.1 (Pi.single I (M.map (homOfLE h) m)) :=
  congrArg f.1 (cochainMap_corepHom_single h m)

private noncomputable def resolutionInvAux [Fintype S] (ψ : M ⟶ resolutionObj M' r) :
    Cochain M →ₗ[R] Cochain M' :=
  ∑ I : S, LinearMap.applyₗ (Pi.single I (corepOne le_rfl) : Cochain (corep R I)) ∘ₗ
    resolutionVal ψ I ∘ₗ LinearMap.proj (φ := fun I : S => M.obj I) I

omit [LinearOrder ι] in
private theorem resolutionInvAux_apply [Fintype S] (ψ : M ⟶ resolutionObj M' r) (x : Cochain M) :
    resolutionInvAux ψ x = ∑ I : S, resolutionVal ψ I (x I) (Pi.single I (corepOne le_rfl)) := by
  rw [resolutionInvAux, LinearMap.sum_apply]
  rfl

omit [LinearOrder ι] in
private theorem resolutionInvAux_single [Fintype S] (ψ : M ⟶ resolutionObj M' r) (I : S)
    (m : M.obj I) : resolutionInvAux ψ (Pi.single I m) =
      resolutionVal ψ I m (Pi.single I (corepOne le_rfl)) := by
  rw [resolutionInvAux_apply, sum_eq_single_of_mem I (mem_univ I), Pi.single_eq_same]
  intro J _ hJ
  rw [Pi.single_eq_of_ne hJ, map_zero, LinearMap.zero_apply]

omit [LinearOrder ι] in
private theorem resolutionInvAux_mem [Fintype S] (ψ : M ⟶ resolutionObj M' r) :
    resolutionInvAux ψ ∈ localMaps M M' r := by
  intro x J hx
  rw [resolutionInvAux_apply, Finset.sum_apply]
  refine sum_eq_zero fun I _ => ?_
  by_cases hI : I ≤ J ∧ dim J.1 = dim I.1 + r
  · rw [hx I hI.1 hI.2, map_zero, LinearMap.zero_apply, Pi.zero_apply]
  · refine resolutionVal_mem ψ I (x I) _ J fun I' h1 h2 => Pi.single_eq_of_ne ?_ _
    rintro rfl
    exact hI ⟨h1, h2⟩

omit [LinearOrder ι] in
private theorem resolutionHom_resolutionInvAux [Fintype S] (ψ : M ⟶ resolutionObj M' r) :
    resolutionHom ⟨resolutionInvAux ψ, resolutionInvAux_mem ψ⟩ = ψ := by
  refine resolutionVal_ext fun L m => LinearMap.pi_ext' fun I => corep_hom_ext fun hI => ?_
  refine (resolutionVal_resolutionHom_single _ hI m).trans ?_
  refine (resolutionInvAux_single ψ I _).trans ?_
  rw [resolutionVal_map ψ hI]
  refine congrArg (resolutionVal ψ L m) (funext fun J => ?_)
  rw [cochainMap_apply]
  change _ = (Pi.single I (corepOne hI) : Cochain (corep R L)) J
  rcases eq_or_ne J I with rfl | hJ
  · rw [Pi.single_eq_same, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hJ, Pi.single_eq_of_ne hJ, map_zero]

end Inverse

omit [LinearOrder ι] in
theorem bijective_resolutionHom [Finite S] :
    Function.Bijective (resolutionHom : localMaps M M' r → (M ⟶ resolutionObj M' r)) := by
  classical
  have := Fintype.ofFinite S
  refine ⟨fun f g h => Subtype.ext (localMaps_ext fun I m => ?_), fun ψ =>
    ⟨_, resolutionHom_resolutionInvAux ψ⟩⟩
  have h1 (f : localMaps M M' r) : f.1 (Pi.single I m) =
      resolutionVal (resolutionHom f) I m (Pi.single I (corepOne le_rfl)) := by
    rw [resolutionVal_resolutionHom_single]
    exact congrArg (fun φ => f.1 (Pi.single I (φ.hom m))) (M.map_id I).symm
  exact (h1 f).trans ((congrArg (fun φ => resolutionVal φ I m (Pi.single I (corepOne le_rfl)))
    h).trans (h1 g).symm)

variable (M M' r) in
/-- **The morphisms from** `M` **to the diagram** `resolutionObj M' r` are the local maps of degree
`r` from `M` to `M'`. -/
noncomputable def resolutionHomEquiv [Finite S] :
    localMaps M M' r ≃ₗ[R] (M ⟶ resolutionObj M' r) :=
  LinearEquiv.ofBijective
    { toFun := resolutionHom
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } bijective_resolutionHom

omit [LinearOrder ι] in
/-- The correspondence between local maps and morphisms to the resolution is natural. -/
theorem comp_resolutionHom (φ : N ⟶ M) (f : localMaps M M' r) :
    φ ≫ resolutionHom f = resolutionHom (localPrecomp M' r φ f) := by
  ext L m
  have h : corepHom L (φ.app L m) = corepHom L m ≫ φ :=
    corep_ext ((corepHom_app_self _).trans (congrArg (φ.app L) (corepHom_app_self m)).symm)
  exact congrArg (fun χ => localPrecomp M' r χ f) h

omit [LinearOrder ι] in
/-- Local maps with values in injective modules extend along monomorphisms. -/
theorem exists_localPrecomp_eq [Finite S] [∀ J, Injective (M'.obj J)] (φ : N ⟶ M) [Mono φ]
    (f : localMaps N M' r) : ∃ f' : localMaps M M' r, localPrecomp M' r φ f' = f := by
  classical
  have := Fintype.ofFinite S
  -- the components of `f` and their extensions
  let c (I J : S) : N.obj I ⟶ M'.obj J :=
    ModuleCat.ofHom (LinearMap.proj J ∘ₗ f.1 ∘ₗ LinearMap.single R (fun I : S => N.obj I) I)
  have hφ (I : S) : Mono (φ.app I) := (NatTrans.mono_iff_mono_app φ).1 ‹_› I
  let g (I J : S) : M.obj I ⟶ M'.obj J := Injective.factorThru (c I J) (φ.app I)
  have hg (I J : S) (m : N.obj I) : g I J (φ.app I m) = f.1 (Pi.single I m) J :=
    congrArg (fun h => h.hom m) (Injective.comp_factorThru (c I J) (φ.app I))
  let f' : Cochain M →ₗ[R] Cochain M' := LinearMap.pi fun J => ∑ I : S,
    if I ≤ J ∧ dim J.1 = dim I.1 + r then
      (g I J).hom ∘ₗ LinearMap.proj (φ := fun I : S => M.obj I) I else 0
  have hf' (x : Cochain M) (J : S) : f' x J =
      ∑ I : S, if I ≤ J ∧ dim J.1 = dim I.1 + r then g I J (x I) else 0 := by
    rw [LinearMap.pi_apply, LinearMap.sum_apply]
    refine sum_congr rfl fun I _ => ?_
    split_ifs <;> rfl
  refine ⟨⟨f', fun x J hx => ?_⟩, Subtype.ext (localMaps_ext fun I m => funext fun J => ?_)⟩
  · rw [hf']
    refine sum_eq_zero fun I _ => ?_
    split_ifs with h
    · rw [hx I h.1 h.2, map_zero]
    · rfl
  · refine (hf' _ J).trans ?_
    rw [sum_eq_single_of_mem I (mem_univ I)]
    · rw [cochainMap_apply, Pi.single_eq_same, hg]
      split_ifs with h
      · rfl
      · have h1 : f.1 (Pi.single I m) J = 0 := f.2 _ J fun I' h1 h2 => by
          rw [Pi.single_eq_of_ne]
          rintro rfl
          exact h ⟨h1, h2⟩
        exact h1.symm
    · intro I' _ hI'
      rw [cochainMap_apply, Pi.single_eq_of_ne hI', map_zero, map_zero, ite_self]

omit [LinearOrder ι] in
/-- The diagrams `resolutionObj M' r` are injective if all modules `M' J` are injective. -/
theorem injective_resolutionObj [Finite S] [∀ J, Injective (M'.obj J)] (r : ℤ) :
    Injective (resolutionObj M' r) where
  factors {X Y} g i _ := by
    obtain ⟨f, rfl⟩ := bijective_resolutionHom.2 g
    obtain ⟨f', rfl⟩ := exists_localPrecomp_eq i f
    exact ⟨resolutionHom f', comp_resolutionHom i f'⟩

/-! ### Exactness -/

/-- The part of degree `q` of the linear maps from the cochains of `N` to the module `V`, for the
component `J` of a local map: the value depends only on the components at the sets `I ≤ J` with
`dim I = -q`. -/
def compGrading (N : S ⥤ ModuleCat.{u} R) (V : Type*) [AddCommGroup V] [Module R V] (J : S)
    (q : ℤ) : Submodule R (Cochain N →ₗ[R] V) where
  carrier := {φ | ∀ x, (∀ I ≤ J, dim I.1 = -q → x I = 0) → φ x = 0}
  add_mem' hf hg x hx := by rw [LinearMap.add_apply, hf x hx, hg x hx, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c f hf x hx := by rw [LinearMap.smul_apply, hf x hx, smul_zero]

variable (N M') in
/-- The differential of the local maps in components. -/
noncomputable def compCobd :
    Module.End R (∀ J : S, Cochain N →ₗ[R] M'.obj J) where
  toFun f J := LinearMap.proj J ∘ₗ localCobd N M' (LinearMap.pi f)
  map_add' f g := by
    funext J
    rw [show LinearMap.pi (f + g) = LinearMap.pi f + LinearMap.pi g from rfl, map_add]
    rfl
  map_smul' c f := by
    funext J
    rw [show LinearMap.pi (c • f) = c • LinearMap.pi f from rfl, map_smul]
    rfl

theorem compCobd_apply (f : ∀ J : S, Cochain N →ₗ[R] M'.obj J) (J : S) (x : Cochain N) :
    compCobd N M' f J x = cobd M' (fun I => f I x) J -
      (-1 : ℤ) ^ (#J.1 + 1) • f J (dimSign N (cobd N x)) :=
  rfl

theorem isLocal_compCobd : IsLocal (compCobd N M') := fun f J hf => by
  refine LinearMap.ext fun x => ?_
  rw [compCobd_apply, hf J le_rfl, LinearMap.zero_apply, smul_zero, sub_zero, LinearMap.zero_apply]
  refine cobd_mem_localMaps _ J fun I hI _ => ?_
  rw [hf I hI, LinearMap.zero_apply]

theorem diagMap_compCobd [DecidableEq S] (J : S) (φ : Cochain N →ₗ[R] M'.obj J)
    (x : Cochain N) : diagMap (compCobd N M') J φ x =
      -((-1 : ℤ) ^ (#J.1 + 1) • φ (dimSign N (cobd N x))) := by
  rw [diagMap_apply, compCobd_apply, Pi.single_eq_same, sub_eq_neg_self]
  refine isStrictlyLocal_cobd _ J fun I hI => ?_
  rw [Pi.single_eq_of_ne hI.ne, LinearMap.zero_apply]

omit [LinearOrder ι] in
private theorem dimSign_dimSign (x : Cochain N) : dimSign N (dimSign N x) = x :=
  LinearMap.congr_fun dimSign_mul_self x

/-- A linear map `φ` that is closed for the diagonal part of the differential is zero on the
coboundaries. -/
theorem apply_cobd_eq_zero [DecidableEq S] {J : S} {φ : Cochain N →ₗ[R] M'.obj J}
    (h0 : diagMap (compCobd N M') J φ = 0) (y : Cochain N) : φ (cobd _ y) = 0 := by
  have h1 := LinearMap.congr_fun h0 (dimSign _ y)
  rw [diagMap_compCobd, LinearMap.zero_apply, neg_eq_zero] at h1
  have h2 : dimSign _ (cobd _ (dimSign N y)) = -cobd _ y := by
    refine (LinearMap.congr_fun dimSign_mul_cobd (dimSign _ y)).trans ?_
    rw [LinearMap.neg_apply, mul_apply_eq_comp, dimSign_dimSign]
  rw [h2, map_neg, smul_neg, neg_eq_zero] at h1
  have h3 := congrArg (((-1 : ℤ) ^ (#J.1 + 1)) • ·) h1
  simpa only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, smul_zero] using h3

/-- If `φ = φ ∘ h ∘ δ` with a linear map `h` that lowers the dimension by `1`, then `φ` is a
boundary for the diagonal part of the differential. -/
theorem exists_diagMap_compCobd_eq [DecidableEq S] {J : S} {q : ℤ} {φ : Cochain N →ₗ[R] M'.obj J}
    (hφ : φ ∈ compGrading N (M'.obj J) J q) (h : Module.End R (Cochain N))
    (hh : ∀ z (n : ℤ), (∀ I ≤ J, dim I.1 = n + 1 → z I = 0) → ∀ I ≤ J, dim I.1 = n → h z I = 0)
    (hφh : ∀ x, φ (h (cobd _ x)) = φ x) :
    ∃ ψ ∈ compGrading N (M'.obj J) J (q - 1), diagMap (compCobd N M') J ψ = φ := by
  refine ⟨-((-1 : ℤ) ^ (#J.1 + 1) • φ ∘ₗ h ∘ₗ dimSign _), fun x hx => ?_, LinearMap.ext fun x => ?_⟩
  · have h5 : φ (h (dimSign _ x)) = 0 := hφ _ (hh _ _ fun I hI hd => by
      rw [dimSign_apply, hx I hI (by rw [hd]; ring), smul_zero])
    rw [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, h5,
      smul_zero, neg_zero]
  · rw [← hφh x, diagMap_compCobd, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, dimSign_dimSign, smul_neg, neg_neg, smul_smul, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_smul]

/-- **A contracting homotopy of the cochains of** `corep R L`, on the components that are contained
in a set `J` with a vertex `v ∈ J` outside `L`: the insertion of `v`. -/
theorem exists_homotopy_corep [S.OrdConnected] {L J : S} {v : ι} (hvJ : v ∈ J.1)
    (hvL : v ∉ L.1) : ∃ h : Module.End R (Cochain (corep R L)),
      (∀ z, ∀ I ≤ J, (cobd _ (h z) + h (cobd _ z)) I = z I) ∧
        (∀ z (n : ℤ), (∀ I ≤ J, dim I.1 = n + 1 → z I = 0) → ∀ I ≤ J, dim I.1 = n → h z I = 0) ∧
          HasDegree (cochains (corep R L)) (cochains (corep R L)) (-1) h := by
  have hv {I : S} (hI : insert v I.1 ∈ S) (h : L ≤ ⟨insert v I.1, hI⟩) : L ≤ I := fun i hi =>
    (mem_insert.1 (h hi)).resolve_left fun h' => hvL (h' ▸ hi)
  let ρ (I : S) (hI : insert v I.1 ∈ S) :
      (corep R L).obj ⟨insert v I.1, hI⟩ →ₗ[R] (corep R L).obj I :=
    Submodule.inclusion fun _ hc h => hc fun h' => h (hv hI h')
  refine ⟨insertVertex ρ, fun z I hI => ?_, fun z n hz I hI hd => ?_, hasDegree_insertVertex⟩
  · by_cases hL : L ≤ I
    · have hS : insert v I.1 ∈ S := Set.OrdConnected.out ‹_› I.2 J.2
        ⟨subset_insert v I.1, insert_subset hvJ hI⟩
      refine (cobd_insertVertex_add (fun _ _ _ _ _ _ => rfl) z I hS fun i hi hi' => ?_).trans rfl
      by_cases hA : insert v (I.1.erase i) ∈ S
      · rw [res_apply (I := ⟨_, hA⟩) (insert_subset_insert v (erase_subset i I.1)),
          corep_eq_zero (fun h => ?_) (z _), map_zero, map_zero]
        have h1 : L.1 ⊆ I.1.erase i := fun j hj =>
          (mem_insert.1 (h hj)).resolve_left fun h' => hvL (h' ▸ hj)
        exact hi' (Set.OrdConnected.out ‹_› L.2 I.2 ⟨h1, erase_subset i I.1⟩)
      · rw [res_eq_zero _ hA, LinearMap.zero_apply, map_zero]
    · exact (corep_eq_zero hL _).trans (corep_eq_zero hL _).symm
  · by_cases h : v ∉ I.1 ∧ insert v I.1 ∈ S
    · rw [insertVertex_apply z h.1 h.2, hz, map_zero, smul_zero]
      · exact insert_subset hvJ hI
      · rw [← hd, ← dim_erase (mem_insert_self v I.1), erase_insert h.1]
    · rw [insertVertex, LinearMap.pi_apply, dite_eq_right h, LinearMap.zero_apply]

/-- If `S` has a greatest element `J`, the cohomology of `corep R L` for `L ≠ J` is zero. -/
theorem acyclic_corep [S.OrdConnected] {L J : S} (hJ : ∀ I, I ≤ J) (h : L ≠ J) :
    (cechFunctor.obj (corep R L)).Acyclic := by
  obtain ⟨v, hvJ, hvL⟩ : ∃ v ∈ J.1, v ∉ L.1 :=
    not_subset.1 fun h' => h (le_antisymm (hJ L) h')
  obtain ⟨h, h1, h2, -⟩ := exists_homotopy_corep (R := R) hvJ hvL
  refine fun p => exactAt_cechFunctor_iff.2 fun x hx h0 => ⟨h x, ?_, ?_⟩
  · exact mem_cochains_iff.2 fun I hI =>
      h2 x _ (fun I' _ hI' => mem_cochains_iff.1 hx I' (by omega)) I (hJ I) rfl
  · funext I
    have h3 := h1 x I (hJ I)
    rwa [h0, map_zero, add_zero] at h3

private theorem isExactAt_compCobd [S.OrdConnected] [DecidableEq S] (L J : S) {q : ℤ}
    (hJ : J = L → -q ≠ dim L.1) :
    IsExactAt (compGrading (corep R L) (M'.obj J) J) (diagMap (compCobd (corep R L) M') J) 1 q := by
  intro φ hφ h0
  by_cases hL : L ≤ J
  swap
  · -- all components at the sets `I ≤ J` are zero
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    exact LinearMap.ext fun x =>
      (hφ x fun I hI _ => corep_eq_zero (fun h => hL (h.trans hI)) _).symm
  by_cases hJL : J = L
  · -- only the set `L` remains, and it has another dimension
    subst hJL
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    refine LinearMap.ext fun x => (hφ x fun I hI hd => corep_eq_zero (fun h => ?_) _).symm
    exact hJ rfl (hd ▸ congrArg (fun I : S => dim I.1) (le_antisymm hI h))
  -- a vertex `v` of `J` outside `L`
  obtain ⟨v, hvJ, hvL⟩ : ∃ v ∈ J.1, v ∉ L.1 :=
    not_subset.1 fun h => hJL (le_antisymm h hL)
  obtain ⟨h, h1, h2, -⟩ := exists_homotopy_corep (R := R) hvJ hvL
  refine exists_diagMap_compCobd_eq hφ h h2 fun x => ?_
  have h5 : φ (x - (cobd _ (h x) + h (cobd _ x))) = 0 := hφ _ fun I hI _ => by
    rw [Pi.sub_apply, h1 x I hI, sub_self]
  rwa [map_sub, map_add, apply_cobd_eq_zero h0, zero_add, sub_eq_zero, eq_comm] at h5

omit [LinearOrder ι] in
theorem mem_piGrading_compGrading_iff {n : ℤ} {f : ∀ J : S, Cochain N →ₗ[R] M'.obj J} :
    f ∈ piGrading (fun J : S => dim J.1) (fun J => compGrading N (M'.obj J) J) n ↔
      LinearMap.pi f ∈ localMaps N M' n := by
  rw [mem_piGrading_iff]
  have h (I J : S) : dim I.1 = -(n - dim J.1) ↔ dim J.1 = dim I.1 + n := by omega
  constructor
  · exact fun h1 x J hx => h1 J x fun I hI hd => hx I hI ((h I J).1 hd)
  · exact fun h1 J x hx => h1 x J fun I hI hd => hx I hI ((h I J).2 hd)

theorem compCobd_mul_self [S.OrdConnected] : compCobd N M' * compCobd N M' = 0 :=
  LinearMap.ext fun f => funext fun J => LinearMap.ext fun x =>
    congrFun (LinearMap.congr_fun (LinearMap.congr_fun localCobd_mul_self (LinearMap.pi f)) x) J

theorem hasDegree_compCobd : HasDegree
    (piGrading (fun J : S => dim J.1) fun J => compGrading N (M'.obj J) J)
    (piGrading (fun J : S => dim J.1) fun J => compGrading N (M'.obj J) J) 1 (compCobd N M') :=
  fun n _ hf =>
    mem_piGrading_compGrading_iff.2 (hasDegree_localCobd n _ (mem_piGrading_compGrading_iff.1 hf))

/-- **The complex of the local maps from** `corep R L` **is exact** in the degrees different from
zero. -/
theorem exists_localCobd_eq [Finite S] [S.OrdConnected] {L : S} {n : ℤ} (hn : n ≠ 0)
    {f : Cochain (corep R L) →ₗ[R] Cochain M'} (hf : f ∈ localMaps (corep R L) M' n)
    (h0 : localCobd (corep R L) M' f = 0) :
    ∃ g ∈ localMaps (corep R L) M' (n - 1), localCobd (corep R L) M' g = f := by
  classical
  obtain ⟨g, hg, hgf⟩ := isLocal_compCobd.isExactAt compCobd_mul_self hasDegree_compCobd (n := n)
    (fun J => isExactAt_compCobd L J fun hJ h => hn (by rw [hJ] at h; omega))
    (fun J => LinearMap.proj (φ := fun J : S => M'.obj J) J ∘ₗ f)
    (mem_piGrading_compGrading_iff.2 hf)
    (funext fun J => LinearMap.ext fun x => congrFun (LinearMap.congr_fun h0 x) J)
  exact ⟨LinearMap.pi g, mem_piGrading_compGrading_iff.1 hg,
    LinearMap.ext fun x => funext fun J => LinearMap.congr_fun (congrFun hgf J) x⟩

variable (M') in
/-- The morphism from `M'` to the first diagram of the resolution. It maps `m` to the local map that
is given by the morphism `corep R L ⟶ M'` with `1 ↦ m`. -/
noncomputable def resolutionι : M' ⟶ resolutionObj M' 0 :=
  resolutionHom ⟨LinearMap.id, cochainMap_mem_localMaps (𝟙 M')⟩

theorem resolutionι_comp (h : (0 : ℤ) + 1 = s) :
    resolutionι M' ≫ resolutionD M' 0 s h = 0 := by
  ext L m
  refine Subtype.ext ?_
  change localCobd (corep R L) M' (cochainMap (corepHom L m)) = 0
  exact localCobd_cochainMap _

theorem resolutionι_injective (L : S) : Function.Injective ((resolutionι M').app L) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
  have h1 : cochainMap (corepHom L m) = 0 := congrArg Subtype.val hm
  have h2 := congrFun (LinearMap.congr_fun h1 (Pi.single L (corepOne le_rfl))) L
  rw [cochainMap_apply, Pi.single_eq_same, corepHom_app_self] at h2
  exact h2

theorem exists_resolutionι_eq [S.OrdConnected] {L : S} (f : (resolutionObj M' 0).obj L)
    (h : (0 : ℤ) + 1 = s) (hf : (resolutionD M' 0 s h).app L f = 0) :
    ∃ m, (resolutionι M').app L m = f := by
  obtain ⟨φ, hφ⟩ := exists_eq_cochainMap (show localMaps (corep R L) M' 0 from f).2
    (congrArg Subtype.val hf)
  refine ⟨φ.app L (corepOne le_rfl), Subtype.ext (Eq.trans ?_ hφ.symm)⟩
  exact congrArg cochainMap (corep_ext (corepHom_app_self _))

theorem exists_resolutionD_eq [Finite S] [S.OrdConnected] {L : S} {q t : ℤ} (hr : r ≠ 0)
    (h : q + 1 = r) (h' : r + 1 = t) (f : (resolutionObj M' r).obj L)
    (hf : (resolutionD M' r t h').app L f = 0) :
    ∃ g, (resolutionD M' q r h).app L g = f := by
  obtain ⟨g, hg, hgf⟩ := exists_localCobd_eq hr (show localMaps (corep R L) M' r from f).2
    (congrArg Subtype.val hf)
  obtain rfl : q = r - 1 := by omega
  exact ⟨(⟨g, hg⟩ : localMaps (corep R L) M' (r - 1)), Subtype.ext hgf⟩

omit [LinearOrder ι] in
/-- A short complex of diagrams is exact if it is exact at every set, in terms of elements. -/
theorem exact_of_forall_exists {X : ShortComplex (S ⥤ ModuleCat.{u} R)}
    (h : ∀ L (x : X.X₂.obj L), X.g.app L x = 0 → ∃ y, X.f.app L y = x) : X.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  intro L
  have h1 : (X.map ((evaluation S (ModuleCat.{u} R)).obj L)).Exact :=
    (ShortComplex.moduleCat_exact_iff _).2 (h L)
  exact ((ShortComplex.exact_iff_isZero_homology _).1 h1).of_iso
    (X.mapHomologyIso ((evaluation S (ModuleCat.{u} R)).obj L)).symm

variable (M') in
/-- **The resolution of a diagram** `M'`. In degree `n` it has the value at `L` the module of the
local maps of degree `n` from `corep R L` to `M'`. -/
@[implicit_reducible]
noncomputable def resolutionComplex [S.OrdConnected] : CochainComplex (S ⥤ ModuleCat.{u} R) ℕ where
  X n := resolutionObj M' n
  d i j := if h : i + 1 = j then resolutionD M' i j (by exact_mod_cast h) else 0
  shape _ _ h := dite_eq_right h
  d_comp_d' i j k (hij : i + 1 = j) (hjk : j + 1 = k) := by
    rw [dite_eq_left hij, dite_eq_left hjk]
    exact resolutionD_comp _ _ _ _ _

theorem resolutionComplex_d [S.OrdConnected] {i j : ℕ} (h : i + 1 = j) :
    (resolutionComplex M').d i j = resolutionD M' i j (by exact_mod_cast h) :=
  dite_eq_left h

private theorem resolutionι_comp_d [S.OrdConnected] :
    (resolutionι M' : M' ⟶ (resolutionComplex M').X 0) ≫ (resolutionComplex M').d 0 1 = 0 := by
  rw [resolutionComplex_d rfl]
  exact resolutionι_comp _

private theorem exact_resolutionComplex_zero [S.OrdConnected] :
    (ShortComplex.mk _ _ (resolutionι_comp_d (M' := M'))).Exact := by
  refine exact_of_forall_exists fun L f hf => exists_resolutionι_eq (s := 1) f rfl ?_
  refine Eq.trans ?_ hf
  exact congrArg (fun φ : (resolutionComplex M').X 0 ⟶ (resolutionComplex M').X 1 =>
    (φ.app L).hom f) (resolutionComplex_d rfl).symm

theorem exactAt_resolutionComplex [Finite S] [S.OrdConnected] (n : ℕ) :
    (resolutionComplex M').ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
  refine exact_of_forall_exists fun L f hf => ?_
  have h (i j : ℕ) (h : i + 1 = j) (g : (resolutionObj M' i).obj L) :
      ((resolutionComplex M').d i j).app L g =
        (resolutionD M' i j (by exact_mod_cast h)).app L g :=
    congrArg (fun φ : (resolutionComplex M').X i ⟶ (resolutionComplex M').X j =>
      (φ.app L).hom g) (resolutionComplex_d h)
  obtain ⟨g, hg⟩ := exists_resolutionD_eq (Nat.cast_ne_zero.2 n.succ_ne_zero)
    (Nat.cast_succ n).symm _ f ((h (n + 1) (n + 1 + 1) rfl f).symm.trans hf)
  exact ⟨g, (h n (n + 1) rfl g).trans hg⟩

variable (M') in
/-- **The injective resolution of a diagram** of injective modules on a finite set `S`. -/
noncomputable def localInjectiveResolution [Finite S] [S.OrdConnected]
    [∀ J, Injective (M'.obj J)] : InjectiveResolution M' where
  cocomplex := resolutionComplex M'
  injective n := injective_resolutionObj n
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨resolutionι M', resolutionι_comp_d⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · have h : Mono (resolutionι M') := (NatTrans.mono_iff_mono_app _).2 fun L =>
          (ModuleCat.mono_iff_injective _).2 (resolutionι_injective L)
        exact (ShortComplex.exact_and_mono_f_iff_of_iso (S₂ := ShortComplex.mk _ _
          (resolutionι_comp_d (M' := M'))) (ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
            (Iso.refl _) (by simp) (by simp))).2 ⟨exact_resolutionComplex_zero, h⟩
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact exactAt_resolutionComplex n
      · exact CochainComplex.exactAt_succ_single_obj _ _⟩

/-! ### The extensions of diagrams -/

theorem resolutionHom_comp_resolutionComplex_d [S.OrdConnected] {n m : ℕ} (h : n + 1 = m)
    (f : localMaps M M' n) :
    (resolutionHom f : M ⟶ (resolutionComplex M').X n) ≫ (resolutionComplex M').d n m =
      resolutionHom (hasDegree_localCobd.restrict (by exact_mod_cast h) f) := by
  rw [resolutionComplex_d h]
  exact resolutionHom_comp_resolutionD f m _

theorem resolutionHom_comp_d_eq_zero_iff [Finite S] [S.OrdConnected] {n m : ℕ} (h : n + 1 = m)
    (f : localMaps M M' n) :
    (resolutionHom f : M ⟶ (resolutionComplex M').X n) ≫ (resolutionComplex M').d n m = 0 ↔
      localCobd M M' f = 0 := by
  rw [resolutionHom_comp_resolutionComplex_d h]
  exact (map_eq_zero_iff (resolutionHomEquiv M M' m) (resolutionHomEquiv M M' m).injective).trans
    Subtype.ext_iff

variable [Finite S] [S.OrdConnected] {n : ℕ}

variable (M M' n) in
/-- The closed local maps of degree `n`, as morphisms to the resolution. -/
noncomputable def localCocycleHom : ↥(localMaps M M' n ⊓ ker (localCobd M M')) →ₗ[R]
    ker (Linear.rightComp R M ((resolutionComplex M').d n (n + 1))) :=
  ((resolutionHomEquiv M M' n).toLinearMap ∘ₗ Submodule.inclusion inf_le_left).codRestrict _
    fun f => (resolutionHom_comp_d_eq_zero_iff rfl _).2 f.2.2

theorem coe_localCocycleHom (f : ↥(localMaps M M' n ⊓ ker (localCobd M M'))) :
    (localCocycleHom M M' n f).1 = resolutionHom (⟨f, f.2.1⟩ : localMaps M M' n) :=
  rfl

theorem localCocycleHom_surjective : Function.Surjective (localCocycleHom M M' n) := fun g => by
  obtain ⟨f, hf⟩ := bijective_resolutionHom.2 (g.1 : M ⟶ resolutionObj M' n)
  refine ⟨⟨f.1, f.2, (resolutionHom_comp_d_eq_zero_iff rfl f).1 ?_⟩, Subtype.ext hf⟩
  exact (congrArg (· ≫ (resolutionComplex M').d n (n + 1)) hf).trans g.2

variable [∀ J, Injective (M'.obj J)] [HasExt.{w} (S ⥤ ModuleCat.{u} R)]

variable (M M' n) in
/-- The class in `Ext` of a closed local map of degree `n`. -/
noncomputable def localExtClass :
    ↥(localMaps M M' n ⊓ ker (localCobd M M')) →ₗ[R] Abelian.Ext M M' n :=
  (localInjectiveResolution M').extClass M R n ∘ₗ localCocycleHom M M' n

theorem localExtClass_surjective : Function.Surjective (localExtClass M M' n) :=
  ((localInjectiveResolution M').extClass_surjective n).comp localCocycleHom_surjective

theorem localExtClass_eq_zero_iff (f : ↥(localMaps M M' n ⊓ ker (localCobd M M'))) :
    localExtClass M M' n f = 0 ↔ ∃ g ∈ localMaps M M' (n - 1), localCobd M M' g = f := by
  cases n with
  | zero =>
    refine ((localInjectiveResolution M').extClass_zero_eq_zero_iff _).trans ?_
    have h : resolutionHom (⟨f, f.2.1⟩ : localMaps M M' (0 : ℕ)) = 0 ↔ f.1 = 0 :=
      (map_eq_zero_iff (resolutionHomEquiv M M' _) (resolutionHomEquiv M M' _).injective).trans
        Subtype.ext_iff
    refine h.trans ⟨fun h => ⟨0, Submodule.zero_mem _, (map_zero _).trans h.symm⟩, ?_⟩
    rintro ⟨g, hg, hgf⟩
    rw [localMaps_eq_bot (by simp), Submodule.mem_bot] at hg
    rw [← hgf, hg, map_zero]
  | succ n =>
    refine ((localInjectiveResolution M').extClass_succ_eq_zero_iff n _).trans ?_
    have h (g : localMaps M M' n) : (resolutionHom g : M ⟶ (resolutionComplex M').X n) ≫
        (resolutionComplex M').d n (n + 1) =
          resolutionHom (⟨f, f.2.1⟩ : localMaps M M' (n + 1 : ℕ)) ↔ localCobd M M' g = f := by
      rw [resolutionHom_comp_resolutionComplex_d rfl]
      exact bijective_resolutionHom.1.eq_iff.trans Subtype.ext_iff
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by simp]
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨g, rfl⟩ := bijective_resolutionHom.2 (g : M ⟶ resolutionObj M' n)
      exact ⟨g, g.2, (h g).1 hg⟩
    · rintro ⟨g, hg, hgf⟩
      exact ⟨resolutionHom ⟨g, hg⟩, (h ⟨g, hg⟩).2 hgf⟩

variable (M M' n) in
/-- **The extensions of diagrams.** For a finite set `S` and a diagram `M'` of injective modules the
group `Ext M M' n` is the cohomology of the complex of the local maps. -/
noncomputable def localComplexHomologyEquiv :
    (localComplex M M').homology n ≃ₗ[R] Abelian.Ext M M' n :=
  gradedComplexHomologyEquivOfSurjective (localExtClass M M' n) localExtClass_surjective
    localExtClass_eq_zero_iff

end Resolution

end FaceDiagram
