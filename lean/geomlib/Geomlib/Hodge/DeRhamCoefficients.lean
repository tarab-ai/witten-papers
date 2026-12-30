/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DeRham
import Geomlib.Manifold.Star.Coefficients
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# De Rham cohomology: change of the coefficients

A continuous linear map `T : F → F'` maps the form `ω` with values in `F` to the form `T ω` with
values in `F'`, and `d(T ω) = T dω`. So it induces a map of the cohomology with coefficients in `F`
to the cohomology with coefficients in `F'`.

* `DeRhamCohomologyOn.mapCoeff T`: this map. It is a functor of the coefficients
  (`DeRhamCohomologyOn.mapCoeff_id`, `DeRhamCohomologyOn.mapCoeff_comp`) and commutes with pullbacks
  (`DeRhamCohomologyOn.map_mapCoeff`) and restrictions (`DeRhamCohomologyOn.restrict_mapCoeff`).
* `DeRhamCohomologyOn.equivCoeff L`: the isomorphism for a linear homeomorphism `L`. In particular
  the cohomology does not depend on the norm of `F`, up to isomorphism.
* `DeRhamCohomologyOn.complexEquiv`: the cohomology with complex coefficients is the sum of two
  copies of the cohomology with real coefficients: the real and the imaginary part.
* `DeRhamCohomologyOn.finrank_complex`: **the complex dimension of the cohomology with complex
  coefficients is the real dimension of the cohomology with real coefficients.**
-/

open Set Module
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {F F' F'' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F''] {n : ℕ} {O U : Set M}
  {hO : IsOpen O} {hU : IsOpen U}
  {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [NormedSpace 𝕜 F'] [NormedSpace 𝕜 F'']

/-! ### Forms -/

section forms

variable [SMulCommClass ℝ 𝕜 F] [SMulCommClass ℝ 𝕜 F']
  {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

theorem clm_comp_mem_closedForms (T : F →L[ℝ] F') (h : ω ∈ closedForms I F n 𝕜 hO) :
    (fun x => T.compContinuousAlternatingMap (ω x)) ∈ closedForms I F' n 𝕜 hO :=
  ⟨h.1.clm_comp T, fun x hx => by
    rw [mextDeriv_clm_comp (h.1.mdifferentiableFormAt hO (by simp) hx), h.2 x hx]
    exact ContinuousAlternatingMap.ext fun _ => map_zero T⟩

theorem clm_comp_mem_exactForms (T : F →L[ℝ] F') : ∀ {n : ℕ}
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}, ω ∈ exactForms I F 𝕜 hO n →
      (fun x => T.compContinuousAlternatingMap (ω x)) ∈ exactForms I F' 𝕜 hO n
  | 0, ω, (h : ∀ x ∈ O, ω x = 0) => fun x hx =>
    (congrArg T.compContinuousAlternatingMap (h x hx)).trans
      (ContinuousAlternatingMap.ext fun _ => map_zero T)
  | _ + 1, _, ⟨_, h1, h2⟩ => ⟨_, h1.clm_comp T, fun x hx =>
      (mextDeriv_clm_comp (h1.mdifferentiableFormAt hO (by simp) hx) T).trans
        (congrArg T.compContinuousAlternatingMap (h2 x hx))⟩

end forms

/-! ### The map of the cohomology -/

namespace DeRhamCohomologyOn

section functor

variable [IsScalarTower ℝ 𝕜 F] [IsScalarTower ℝ 𝕜 F'] [IsScalarTower ℝ 𝕜 F'']

/-- **The map of the cohomology that a map of the coefficients induces**: the class of `ω` is mapped
to the class of `T ω`. -/
noncomputable def mapCoeff (T : F →L[𝕜] F') :
    DeRhamCohomologyOn I F n 𝕜 hO →ₗ[𝕜] DeRhamCohomologyOn I F' n 𝕜 hO :=
  Submodule.mapQ _ _
    { toFun := fun ω => ⟨fun x => (T.restrictScalars ℝ).compContinuousAlternatingMap (ω.1 x),
        clm_comp_mem_closedForms (T.restrictScalars ℝ) ω.2⟩
      map_add' := fun a b => Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v =>
        map_add T (a.1 x v) (b.1 x v))
      map_smul' := fun c a => Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v =>
        map_smul T c (a.1 x v)) }
    fun _ hω => clm_comp_mem_exactForms (T.restrictScalars ℝ) hω

theorem mapCoeff_mk (T : F →L[𝕜] F') (ω : closedForms I F n 𝕜 hO) : mapCoeff T (mk ω) =
    mk ⟨fun x => (T.restrictScalars ℝ).compContinuousAlternatingMap (ω.1 x),
      clm_comp_mem_closedForms (T.restrictScalars ℝ) ω.2⟩ := rfl

@[simp]
theorem mapCoeff_id (c : DeRhamCohomologyOn I F n 𝕜 hO) :
    mapCoeff (ContinuousLinearMap.id 𝕜 F) c = c := by
  obtain ⟨ω, rfl⟩ := mk_surjective c
  rfl

theorem mapCoeff_comp (T' : F' →L[𝕜] F'') (T : F →L[𝕜] F') (c : DeRhamCohomologyOn I F n 𝕜 hO) :
    mapCoeff (T'.comp T) c = mapCoeff T' (mapCoeff T c) := by
  obtain ⟨ω, rfl⟩ := mk_surjective c
  rfl

/-- The map of the coefficients commutes with pullbacks. -/
theorem map_mapCoeff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N] {V : Set N} {hV : IsOpen V}
    {f : M → N} (hf : ContMDiffOn I J ∞ f U) (hfUV : MapsTo f U V) (T : F →L[𝕜] F')
    (c : DeRhamCohomologyOn J F n 𝕜 hV) :
    map (hU := hU) hf hfUV (mapCoeff T c) = mapCoeff T (map hf hfUV c) := by
  obtain ⟨ω, rfl⟩ := mk_surjective c
  rfl

/-- The map of the coefficients commutes with the restriction to a smaller open set. -/
theorem restrict_mapCoeff (h : U ⊆ O) (T : F →L[𝕜] F') (c : DeRhamCohomologyOn I F n 𝕜 hO) :
    restrict (hU := hU) h (mapCoeff T c) = mapCoeff T (restrict h c) := by
  obtain ⟨ω, rfl⟩ := mk_surjective c
  rfl

/-- **Isomorphic coefficients give isomorphic cohomology.** -/
noncomputable def equivCoeff (L : F ≃L[𝕜] F') :
    DeRhamCohomologyOn I F n 𝕜 hO ≃ₗ[𝕜] DeRhamCohomologyOn I F' n 𝕜 hO :=
  .ofLinearMap (mapCoeff L) (mapCoeff L.symm)
    (LinearMap.ext fun c => by
      rw [LinearMap.comp_apply, ← mapCoeff_comp, L.coe_comp_coe_symm, mapCoeff_id]
      rfl)
    (LinearMap.ext fun c => by
      rw [LinearMap.comp_apply, ← mapCoeff_comp, L.coe_symm_comp_coe, mapCoeff_id]
      rfl)

theorem equivCoeff_apply (L : F ≃L[𝕜] F') (c : DeRhamCohomologyOn I F n 𝕜 hO) :
    equivCoeff L c = mapCoeff (L : F →L[𝕜] F') c := rfl

end functor

/-! ### Real and complex coefficients -/

variable (I n) in
/-- **The cohomology with complex coefficients is the sum of two copies of the cohomology with real
coefficients**, as a real vector space: the class of `ω` is mapped to the classes of its real and of
its imaginary part. -/
noncomputable def complexEquiv (hO : IsOpen O) : DeRhamCohomologyOn I ℂ n ℝ hO ≃ₗ[ℝ]
    DeRhamCohomologyOn I ℝ n ℝ hO × DeRhamCohomologyOn I ℝ n ℝ hO :=
  .ofLinearMap ((mapCoeff Complex.reCLM).prod (mapCoeff Complex.imCLM))
    ((mapCoeff Complex.ofRealCLM).coprod (mapCoeff (Complex.I • Complex.ofRealCLM)))
    (by
      refine LinearMap.ext ?_
      rintro ⟨a, b⟩
      obtain ⟨a, rfl⟩ := mk_surjective a
      obtain ⟨b, rfl⟩ := mk_surjective b
      refine Prod.ext ?_ ?_
      · refine congrArg mk (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
        change ((a.1 x v : ℂ) + Complex.I * (b.1 x v : ℂ)).re = a.1 x v
        simp
      · refine congrArg mk (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
        change ((a.1 x v : ℂ) + Complex.I * (b.1 x v : ℂ)).im = b.1 x v
        simp)
    (LinearMap.ext fun a => by
      obtain ⟨a, rfl⟩ := mk_surjective a
      refine congrArg mk (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
      change ((a.1 x v).re : ℂ) + Complex.I * ((a.1 x v).im : ℂ) = a.1 x v
      rw [mul_comm, Complex.re_add_im])

theorem complexEquiv_apply (c : DeRhamCohomologyOn I ℂ n ℝ hO) :
    complexEquiv I n hO c = (mapCoeff Complex.reCLM c, mapCoeff Complex.imCLM c) := rfl

variable (I n) in
/-- The closed forms with complex values modulo the exact ones, as a real and as a complex vector
space: the identity. -/
noncomputable def realEquivComplex (hO : IsOpen O) :
    DeRhamCohomologyOn I ℂ n ℝ hO ≃ₗ[ℝ] DeRhamCohomologyOn I ℂ n ℂ hO :=
  have h1 : ∀ {n : ℕ} {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] ℂ},
      ω ∈ exactForms I ℂ ℝ hO n ↔ ω ∈ exactForms I ℂ ℂ hO n
    | 0, _ => Iff.rfl
    | _ + 1, _ => Iff.rfl
  let L : closedForms I ℂ n ℝ hO →ₗ[ℝ] DeRhamCohomologyOn I ℂ n ℂ hO :=
    { toFun := fun ω => mk ⟨ω.1, ω.2.1, ω.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← Complex.coe_smul, ← map_smul]
        exact congrArg mk (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v =>
          (Complex.coe_smul c (a.1 x v)).symm)) }
  .ofBijective (Submodule.liftQ _ L fun _ hω =>
      LinearMap.mem_ker.2 (mk_eq_zero_iff.2 (h1.1 hω))) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c h => ?_, fun c => ?_⟩
    · obtain ⟨ω, rfl⟩ := mk_surjective c
      exact mk_eq_zero_iff.2 (h1.2 (mk_eq_zero_iff.1 h))
    · obtain ⟨ω, rfl⟩ := mk_surjective c
      exact ⟨mk ⟨ω.1, ω.2.1, ω.2.2⟩, rfl⟩

/-- **The complex dimension of the cohomology with complex coefficients is the real dimension of the
cohomology with real coefficients.** (`finrank` is 0 in the case of infinite dimension.) -/
theorem finrank_complex (hO : IsOpen O) :
    finrank ℂ (DeRhamCohomologyOn I ℂ n ℂ hO) = finrank ℝ (DeRhamCohomologyOn I ℝ n ℝ hO) := by
  have h1 := (realEquivComplex I n hO).finrank_eq
  have h2 := (complexEquiv I n hO).finrank_eq
  have h3 := finrank_real_of_complex (DeRhamCohomologyOn I ℂ n ℂ hO)
  by_cases h : Module.Finite ℝ (DeRhamCohomologyOn I ℝ n ℝ hO)
  · rw [finrank_prod] at h2
    omega
  · have h4 : ¬ Module.Finite ℝ
        (DeRhamCohomologyOn I ℝ n ℝ hO × DeRhamCohomologyOn I ℝ n ℝ hO) := fun h4 =>
      h (Module.Finite.of_surjective (LinearMap.fst ℝ (DeRhamCohomologyOn I ℝ n ℝ hO)
        (DeRhamCohomologyOn I ℝ n ℝ hO)) LinearMap.fst_surjective)
    rw [finrank_of_not_finite h4] at h2
    rw [finrank_of_not_finite h]
    omega

end DeRhamCohomologyOn
