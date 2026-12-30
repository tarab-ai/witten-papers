/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalExt

/-!
# The cohomology of a simplicial complex as a group of extensions

Let `K` be a finite simplicial complex and let `M'` be a diagram of injective modules on the faces
of `K`. The cohomology of `K` with coefficients in `M'` in degree `n` is the group `Ext R M' n`,
where `R` stands for the constant diagram.

By `FaceDiagram.localComplexHomologyEquiv` the group `Ext` is the cohomology of the complex of the
local maps from the constant diagram to `M'`. This complex is larger than the complex of the
cochains of `M'`. The value at the cochain `1` of degree `0` is a map from the first to the second,
and this map is a quasi-isomorphism.

## Main definitions

* `FaceDiagram.constDiagram R K`: the constant diagram.
* `FaceDiagram.oneCochain R K`: the cochain with the value `1` at every vertex.
* `FaceDiagram.evalOneComplex M'`: the value at `oneCochain`, as a map of complexes.

## Main results

* `FaceDiagram.exists_homotopy_const`: on the faces of a given face, a homotopy between the identity
  of the cochains with constant coefficients and a projection to the multiples of `oneCochain`.
* `FaceDiagram.isQuasiIsoAt_evalOne`: this map is a quasi-isomorphism. Here the modules `M' J` are
  arbitrary.
* `FaceDiagram.cechHomologyEquivExt`: the cohomology as a group of extensions.
* `FaceDiagram.Triangle.ext_one_diagram`, `FaceDiagram.Triangle.subsingleton_ext_diagram`: the
  boundary of a triangle.
-/

open CategoryTheory LinearMap Finset

universe u w

namespace FaceDiagram

/-! ### The cohomology of a simplicial complex -/

section Constant

variable {ι : Type u} [LinearOrder ι] {R : Type u} [CommRing R] {K : PreAbstractSimplicialComplex ι}
  {M' : K.faces ⥤ ModuleCat.{u} R}

variable (R K) in
/-- The constant diagram with the value `R` on the faces of a simplicial complex. -/
abbrev constDiagram : K.faces ⥤ ModuleCat.{u} R := (Functor.const _).obj (.of R R)

variable (R K) in
/-- The cochain of degree `0` with the value `1` at every vertex. -/
noncomputable def oneCochain : Cochain (constDiagram R K) :=
  degreeProj _ 0 fun _ => (1 : R)

omit [LinearOrder ι] in
theorem oneCochain_apply {I : K.faces} (h : dim I.1 = 0) : oneCochain R K I = (1 : R) :=
  degreeProj_apply h

omit [LinearOrder ι] in
theorem oneCochain_apply_of_ne {I : K.faces} (h : dim I.1 ≠ 0) : oneCochain R K I = 0 :=
  degreeProj_apply_of_ne h

variable (R) in
/-- The component of a cochain with constant coefficients at the face `I`. -/
def coeffAt (I : K.faces) : Cochain (constDiagram R K) →ₗ[R] R :=
  LinearMap.proj (φ := fun I : K.faces => (constDiagram R K).obj I) I

theorem cobd_oneCochain : cobd _ (oneCochain R K) = 0 :=
  (degreeProj_section_mem (M := constDiagram R K) ⟨fun _ => (1 : R), fun _ => rfl⟩).2

/-- For a vertex `v` of the face `J` there is a homotopy, on the faces of `J`, between the identity
of the cochains with constant coefficients and the map `z ↦ z {v} • oneCochain`. It has the degree
`-1` and is zero at `oneCochain`, and in each dimension its values on the faces of `J` depend only
on the values of `z` on the faces of `J`. -/
theorem exists_homotopy_const {J : K.faces} {v : ι} (hv : v ∈ J.1) (hS : {v} ∈ K.faces) :
    ∃ h : Module.End R (Cochain (constDiagram R K)),
      (∀ z, ∀ I ≤ J, (cobd _ (h z) + h (cobd _ z)) I =
        z I - coeffAt R ⟨{v}, hS⟩ z • oneCochain R K I) ∧
        (∀ z (n : ℤ), (∀ I ≤ J, dim I.1 = n + 1 → z I = 0) → ∀ I ≤ J, dim I.1 = n → h z I = 0) ∧
          HasDegree (cochains (constDiagram R K)) (cochains (constDiagram R K)) (-1) h ∧
            h (oneCochain R K) = 0 := by
  have hne (I : K.faces) : I.1.Nonempty := (K.isRelLowerSet_faces I.2).1
  let ρ (I : K.faces) (hI : insert v I.1 ∈ K.faces) :
      (constDiagram R K).obj ⟨insert v I.1, hI⟩ →ₗ[R] (constDiagram R K).obj I := LinearMap.id
  have h1 : insertVertex ρ (oneCochain R K) = 0 := by
    funext I
    by_cases h : v ∉ I.1 ∧ insert v I.1 ∈ K.faces
    · rw [insertVertex_apply _ h.1 h.2, oneCochain_apply_of_ne, map_zero, smul_zero, Pi.zero_apply]
      have := (hne I).card_pos
      rw [dim, card_insert_of_notMem h.1]
      omega
    · rw [insertVertex, LinearMap.pi_apply, dite_eq_right h, LinearMap.zero_apply, Pi.zero_apply]
  refine ⟨insertVertex ρ, fun z I hI => ?_, fun z n hz I hI hd => ?_, hasDegree_insertVertex, h1⟩
  · have hS' : insert v I.1 ∈ K.faces :=
      (K.isRelLowerSet_faces J.2).2 (insert_subset hv hI) (insert_nonempty v I.1)
    set y : Cochain (constDiagram R K) :=
      z - coeffAt R ⟨{v}, hS⟩ z • oneCochain R K with hy
    have h2 : insertVertex ρ y = insertVertex ρ z := by
      rw [hy, map_sub, map_smul, h1, smul_zero, sub_zero]
    have h3 : cobd _ y = cobd _ z := by
      rw [hy, map_sub, map_smul, cobd_oneCochain, smul_zero, sub_zero]
    rw [← h2, ← h3]
    refine (cobd_insertVertex_add (fun _ _ _ _ _ _ => rfl) y I hS' fun i hi hi' => ?_).trans rfl
    have h4 : I.1.erase i = ∅ := by
      by_contra h
      exact hi' ((K.isRelLowerSet_faces I.2).2 (erase_subset i I.1) (ne_empty_iff_nonempty.1 h))
    have h5 : y ⟨{v}, hS⟩ = 0 := by
      rw [hy, Pi.sub_apply, Pi.smul_apply, oneCochain_apply (by simp [dim])]
      exact sub_eq_zero.2 (mul_one (coeffAt R ⟨{v}, hS⟩ z)).symm
    rw [h4, insert_empty_eq, res_apply (I := ⟨{v}, hS⟩) (singleton_subset_iff.2
      (mem_insert_self v I.1)), h5, map_zero, map_zero]
  · by_cases h : v ∉ I.1 ∧ insert v I.1 ∈ K.faces
    · rw [insertVertex_apply z h.1 h.2, hz, map_zero, smul_zero]
      · exact insert_subset hv hI
      · rw [← hd, ← dim_erase (mem_insert_self v I.1), erase_insert h.1]
    · rw [insertVertex, LinearMap.pi_apply, dite_eq_right h, LinearMap.zero_apply]

variable (M') in
/-- The value of a map of cochains at `oneCochain`. -/
noncomputable def evalOne :
    (Cochain (constDiagram R K) →ₗ[R] Cochain M') →ₗ[R] Cochain M' :=
  LinearMap.applyₗ (oneCochain R K)

omit [LinearOrder ι] in
theorem hasDegree_evalOne :
    HasDegree (localMaps (constDiagram R K) M') (cochains M') 0 (evalOne M') := fun n f hf =>
  mem_cochains_iff.2 fun J hJ => hf _ J fun I _ hd => oneCochain_apply_of_ne fun h =>
    hJ (by rw [hd, h, add_comm])

theorem evalOne_comp_localCobd :
    evalOne M' ∘ₗ localCobd (constDiagram R K) M' = cobd M' ∘ₗ evalOne M' :=
  LinearMap.ext fun f => by
    change localCobd _ M' f (oneCochain R K) = cobd M' (f (oneCochain R K))
    rw [localCobd_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      cobd_oneCochain, map_zero, sub_zero]

theorem isQuasiIsoAt_evalOne [Finite K.faces] (n : ℤ) :
    IsQuasiIsoAt (localMaps (constDiagram R K) M') (cochains M') (localCobd _ M') (cobd M')
      (evalOne M') 1 n := by
  classical
  -- the components: `φ ↦ φ oneCochain`, from the linear maps to `M' J` in degree `-dim`, to `M' J`
  -- in degree `0`
  let 𝒯 (J : K.faces) (q : ℤ) : Submodule R (M'.obj J) := if q = 0 then ⊤ else ⊥
  have h𝒯 : piGrading (fun J : K.faces => dim J.1) 𝒯 = cochains M' := by
    funext n
    refine Submodule.ext fun m => ?_
    rw [mem_piGrading_iff, mem_cochains_iff]
    refine forall_congr' fun J => ?_
    by_cases h : dim J.1 = n
    · simp [𝒯, h]
    · simp [𝒯, h, sub_eq_zero, Ne.symm h]
  let f : (∀ J : K.faces, Cochain (constDiagram R K) →ₗ[R] M'.obj J) →ₗ[R] ∀ J, M'.obj J :=
    diagonal fun J => LinearMap.applyₗ (oneCochain R K)
  have key : IsQuasiIsoAt (piGrading (fun J : K.faces => dim J.1) fun J =>
      compGrading (constDiagram R K) (M'.obj J) J) (piGrading (fun J : K.faces => dim J.1) 𝒯)
        (compCobd _ M') (cobd M') f 1 n := by
    refine isLocal_compCobd.isQuasiIsoAt isStrictlyLocal_cobd.isLocal (isLocal_diagonal _)
      compCobd_mul_self (cobd_mul_self M') ?_ hasDegree_compCobd ?_ ?_ (fun J q => ?_) n
    · exact LinearMap.ext fun g => LinearMap.congr_fun evalOne_comp_localCobd (LinearMap.pi g)
    · rw [h𝒯]
      exact hasDegree_cobd
    · rw [h𝒯]
      exact fun n g hg => hasDegree_evalOne n _ (mem_piGrading_compGrading_iff.1 hg)
    · rw [diagMap_diagonal, show diagMap (cobd M') J = 0 from
        (isStrictlyLocal_cobd.isLocal.isStrictlyLocal_iff.1 isStrictlyLocal_cobd) J]
      obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces J.2).1
      have hS : {v} ∈ K.faces :=
        (K.isRelLowerSet_faces J.2).2 (singleton_subset_iff.2 hv) (singleton_nonempty v)
      refine ⟨fun φ hφ h0 ⟨m, _, hm⟩ => ?_, fun m hm _ => ?_⟩
      · obtain ⟨h, h1, h2, -⟩ := exists_homotopy_const (R := R) hv hS
        refine exists_diagMap_compCobd_eq hφ h h2 fun x => ?_
        have h3 : φ (oneCochain R K) = 0 := hm.symm
        have h4 : φ (x - coeffAt R ⟨{v}, hS⟩ x • oneCochain R K -
            (cobd _ (h x) + h (cobd _ x))) = 0 := hφ _ fun I hI _ => by
          rw [Pi.sub_apply, h1 x I hI]
          exact sub_self _
        rwa [map_sub, map_sub, map_smul, h3, smul_zero, sub_zero, map_add, apply_cobd_eq_zero h0,
          zero_add, sub_eq_zero, eq_comm] at h4
      · by_cases hq : q = 0
        · refine ⟨LinearMap.toSpanSingleton R (M'.obj J) m ∘ₗ coeffAt R ⟨{v}, hS⟩,
            fun x hx => ?_, LinearMap.ext fun x => ?_, 0, Submodule.zero_mem _, ?_⟩
          · have h1 : coeffAt R ⟨{v}, hS⟩ x = 0 :=
              hx ⟨{v}, hS⟩ (singleton_subset_iff.2 hv) (by simp [dim, hq])
            rw [LinearMap.comp_apply, h1, map_zero]
          · have h1 : coeffAt R ⟨{v}, hS⟩ (dimSign _ (cobd _ x)) = 0 := by
              refine (dimSign_apply _ _).trans ?_
              rw [cobd_singleton, smul_zero]
            rw [diagMap_compCobd, LinearMap.comp_apply, h1, map_zero, smul_zero, neg_zero,
              LinearMap.zero_apply]
          · have h1 : coeffAt R ⟨{v}, hS⟩ (oneCochain R K) = 1 :=
              oneCochain_apply (I := ⟨{v}, hS⟩) (by simp [dim])
            refine (map_zero _).trans (sub_eq_zero.2 ?_).symm
            rw [LinearMap.applyₗ_apply_apply, LinearMap.comp_apply, h1,
              LinearMap.toSpanSingleton_apply, one_smul]
        · refine ⟨0, Submodule.zero_mem _, map_zero _, 0, Submodule.zero_mem _, ?_⟩
          have h0 : m = 0 := by simpa [𝒯, hq] using hm
          rw [h0, map_zero, map_zero, sub_zero]
  rw [h𝒯] at key
  refine ⟨fun g hg h0 hy => ?_, fun m hm h0 => ?_⟩
  · obtain ⟨g', hg', h1⟩ := key.1 (fun J => LinearMap.proj (φ := fun J => M'.obj J) J ∘ₗ g)
      (mem_piGrading_compGrading_iff.2 hg)
      (funext fun J => LinearMap.ext fun x => congrFun (LinearMap.congr_fun h0 x) J) hy
    exact ⟨LinearMap.pi g', mem_piGrading_compGrading_iff.1 hg',
      LinearMap.ext fun x => funext fun J => LinearMap.congr_fun (congrFun h1 J) x⟩
  · obtain ⟨g, hg, h1, z, hz, h2⟩ := key.2 m hm h0
    exact ⟨LinearMap.pi g, mem_piGrading_compGrading_iff.1 hg,
      LinearMap.ext fun x => funext fun J => LinearMap.congr_fun (congrFun h1 J) x, z, hz, h2⟩

variable (M') in
/-- The value at `oneCochain` as a map of complexes, from the local maps to the cochains. -/
noncomputable def evalOneComplex : localComplex (constDiagram R K) M' ⟶ cechFunctor.obj M' :=
  gradedComplexMap (hDD := localCobd_mul_self) (hDD' := cobd_mul_self M') (evalOne M')
    hasDegree_evalOne evalOne_comp_localCobd

instance [Finite K.faces] : QuasiIso (evalOneComplex M') :=
  ⟨fun n => (quasiIsoAt_gradedComplexMap_iff (h := evalOne_comp_localCobd)
    (hDD := localCobd_mul_self) (hDD' := cobd_mul_self M')).2 (isQuasiIsoAt_evalOne n)⟩

variable (M') in
/-- **The cohomology of a finite simplicial complex** with coefficients in a diagram `M'` of
injective modules is the group of the extensions of the constant diagram by `M'`. -/
noncomputable def cechHomologyEquivExt [Finite K.faces] [∀ J, Injective (M'.obj J)]
    [HasExt.{w} (K.faces ⥤ ModuleCat.{u} R)] (n : ℕ) :
    (cechFunctor.obj M').homology n ≃ₗ[R] Abelian.Ext (constDiagram R K) M' n :=
  (asIso (HomologicalComplex.homologyMap (evalOneComplex M') n)).symm.toLinearEquiv ≪≫ₗ
    localComplexHomologyEquiv _ _ n

end Constant

/-! ### The boundary of a triangle -/

namespace Triangle

instance (t : ℚ) (J : boundary.faces) : Injective ((diagram t).obj J) :=
  injective_of_isSemisimpleRing _

variable [HasExt.{w} (boundary.faces ⥤ ModuleCat.{0} ℚ)]

/-- The constant diagram on the boundary of a triangle has a non-trivial extension by itself, and
up to a factor only one. -/
theorem ext_one_diagram :
    Nonempty (Abelian.Ext (constDiagram ℚ boundary) (diagram 1) 1 ≃ₗ[ℚ] ℚ) :=
  homology_one_diagram.map fun e => (cechHomologyEquivExt (diagram 1) 1).symm ≪≫ₗ e

/-- There are no extensions of the constant diagram by the twisted diagram, in all degrees. -/
theorem subsingleton_ext_diagram {t : ℚ} (ht : t ≠ 1) (n : ℕ) :
    Subsingleton (Abelian.Ext (constDiagram ℚ boundary) (diagram t) n) := by
  have h := ModuleCat.subsingleton_of_isZero (acyclic_diagram ht n).isZero_homology
  exact (cechHomologyEquivExt (diagram t) n).symm.injective.subsingleton

end Triangle

end FaceDiagram
