/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.RiemannSurfaceExamples
import Geomlib.Hodge.SerreDualityMathlib

/-!
# Examples for Serre duality of vector bundles

Let `M` be a compact connected Riemann surface with `g = dim H⁰(K)`.

* `HodgeExamples.tangentHomPair`: **a bundle of any rank that is not trivial by definition**:
  `Hom(T, ℂ^κ)`, where `T` is the tangent bundle. It is a sum of copies of `K`. Its partner is the
  trivial bundle `ℂ^κ`.
* `HodgeExamples.exists_dbar_tangentHom_eq_iff`: for a form `β` with values in `Hom(T, ℂ^κ)` the
  equation `∂̄f = β` has a solution if and only if `card κ` integrals are zero.
* The dimensions of `H⁰` and `H¹` are `g · card κ` and `card κ` for this bundle, and `card κ` and
  `g · card κ` for the trivial bundle. For the trivial bundle and `g = 0` every equation `∂̄f = β`
  has a solution; for `Hom(T, ℂ^κ)` this is wrong.
* The space of the holomorphic vector fields on `M` has finite dimension, and `H¹(T)` has the
  dimension of the space of holomorphic quadratic differentials.
-/

open Set Filter Module RiemannSurface Bundle
open scoped Manifold

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace HodgeExamples

variable (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
  (κ : Type*) [Fintype κ] [DecidableEq κ]

/-- **The pair `Hom(T, ℂ^κ)`, `ℂ^κ`** with the pairing `P(A, u)(v) = ∑ (A v)ₖ uₖ`. -/
noncomputable def tangentHomPair :
    SerrePair ((tangentLine M).hom (trivialBundle M κ)) (trivialBundle M κ) :=
  .ofPairing (fun x => LinearMap.mk₂ ℂ (fun A u => Fintype.linearCombination ℂ u ∘ₗ A)
      (fun A A' u => LinearMap.comp_add _ _ _)
      (fun c A u => LinearMap.comp_smul _ _ _)
      (fun A u u' => LinearMap.ext fun v => by
        simp [Fintype.linearCombination_apply, mul_add, Finset.sum_add_distrib])
      (fun c A u => LinearMap.ext fun v => by
        simp [Fintype.linearCombination_apply, Finset.mul_sum, mul_left_comm]))
    (fun x q k => by
      refine (mdifferentiableAt_const
        (c := if q.1 = k then (1 : ℂ) else 0)).congr_of_eventuallyEq ?_
      filter_upwards [(tangentLine M).baseSet_mem_nhds ((tangentLine M).mem_baseSet x)] with z hz
      have h1 := ((tangentLine M).frame x).coeff_vec_apply hz q.2 0
      rw [ite_eq_left (Subsingleton.elim _ _)] at h1
      have h2 : ((((tangentLine M).hom (trivialBundle M κ)).frame x).vec q z)
          (((tangentLine M).frame x).vec 0 z) = Pi.single q.1 1 :=
        (congrArg (· • (Pi.single q.1 (1 : ℂ) : κ → ℂ)) h1).trans (one_smul _ _)
      refine (congrArg (Fintype.linearCombination ℂ (Pi.single k (1 : ℂ) : κ → ℂ)) h2).trans ?_
      simp [Pi.single_apply])
    (fun x A h => LinearMap.ext fun v => funext fun k => by
      have h1 := LinearMap.congr_fun (h (Pi.single k 1)) v
      simpa [Fintype.linearCombination_apply, Pi.single_apply] using h1)
    (fun x u h => funext fun k => by
      have h1 := LinearMap.congr_fun (h ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (Pi.single k 1)))
        (1 : ℂ)
      have h2 : Fintype.linearCombination ℂ u ((1 : ℂ) • (Pi.single k 1 : κ → ℂ)) = 0 := h1
      simpa using h2)

variable {M κ}

/-- The pairing of a form with values in `Hom(T, ℂ^κ)` with the `k`-th vector of the basis. -/
theorem tangentHomPair_apply (x : M) (A : TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] κ → ℂ) (u : κ → ℂ)
    (v : TangentSpace 𝓘(ℂ, ℂ) x) : (tangentHomPair M κ).pair x A u v = ∑ k, A v k * u k := rfl

variable [CompactSpace M] [T2Space M]

section connected

variable [ConnectedSpace M]

omit [T2Space M] in
/-- The holomorphic sections of the trivial bundle are constant. -/
theorem exists_eq_const_of_mem_sections {F : M → κ → ℂ} (h : F ∈ (trivialBundle M κ).sections) :
    ∃ u : κ → ℂ, F = fun _ => u := by
  choose u hu using fun k =>
    (mem_sections_trivialBundle.1 h k).exists_eq_const_of_compactSpace
  exact ⟨u, funext fun x => funext fun k => congrFun (hu k) x⟩

omit [T2Space M] in
/-- `dim H⁰(ℂ^κ) = card κ`. -/
theorem finrank_sections_trivialBundle :
    finrank ℂ (trivialBundle M κ).sections = Fintype.card κ := by
  let L : (κ → ℂ) →ₗ[ℂ] (trivialBundle M κ).sections :=
    { toFun := fun u => ⟨fun _ => u, mem_sections_trivialBundle.2 fun _ => mdifferentiable_const⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : Function.Bijective L := by
    refine ⟨fun u u' h => ?_, fun F => ?_⟩
    · obtain ⟨x⟩ : Nonempty M := inferInstance
      exact congrFun (congrArg Subtype.val h) x
    · obtain ⟨u, hu⟩ := exists_eq_const_of_mem_sections F.2
      exact ⟨u, Subtype.ext hu.symm⟩
  rw [← (LinearEquiv.ofBijective L h).finrank_eq, finrank_fintype_fun_eq_card]

/-- **`dim H¹(Hom(T, ℂ^κ)) = card κ`**, for every genus. -/
theorem finrank_cohomologyOne_tangentHom :
    finrank ℂ ((tangentLine M).hom (trivialBundle M κ)).CohomologyOne = Fintype.card κ :=
  (tangentHomPair M κ).finrank_cohomologyOne.trans finrank_sections_trivialBundle

/-- **`∂̄f = β` with values in `Hom(T, ℂ^κ)`** has a smooth solution if and only if the integrals of
the components of `β` are zero. These are `card κ` conditions. -/
theorem exists_dbar_tangentHom_eq_iff
    {β : ZeroOneForm fun x : M => TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] κ → ℂ}
    (hβ : ((tangentLine M).hom (trivialBundle M κ)).IsSmoothForm β) :
    (∃ f, ((tangentLine M).hom (trivialBundle M κ)).IsSmooth f ∧
      ((tangentLine M).hom (trivialBundle M κ)).dbar f = β) ↔
        ∀ k, integral ((tangentHomPair M κ).wedge β fun _ => Pi.single k 1) = 0 := by
  rw [(tangentHomPair M κ).exists_dbar_eq_iff hβ]
  have hk (u : κ → ℂ) : (fun _ : M => u) ∈ (trivialBundle M κ).sections :=
    mem_sections_trivialBundle.2 fun _ => mdifferentiable_const
  refine ⟨fun h k => h _ (hk _), fun h w hw => ?_⟩
  obtain ⟨u, rfl⟩ := exists_eq_const_of_mem_sections hw
  have h1 : (⟨fun _ => u, hk u⟩ : (trivialBundle M κ).sections) =
      ∑ k, u k • ⟨fun _ => Pi.single k 1, hk _⟩ := Subtype.ext <| by
    ext x k
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 := congrArg ((tangentHomPair M κ).integralPairing ⟨β, hβ⟩) h1
  rw [map_sum] at h2
  refine h2.trans (Finset.sum_eq_zero fun k _ => ?_)
  rw [map_smul]
  exact (congrArg (u k • ·) (h k)).trans (smul_zero _)

end connected

variable (M κ) in
/-- The holomorphic sections of `Hom(T, ℂ^κ)` are the families of holomorphic 1-forms. -/
noncomputable def tangentHomSections :
    ((tangentLine M).hom (trivialBundle M κ)).sections ≃ₗ[ℂ] κ → (cotangentLine M).sections where
  toFun A k := ⟨fun x => (LinearMap.proj k : (κ → ℂ) →ₗ[ℂ] ℂ) ∘ₗ A.1 x,
    HolomorphicBundle.mem_sections_iff_coord.2 fun x i =>
      HolomorphicBundle.mem_sections_iff_coord.1 A.2 x (k, i)⟩
  invFun u := ⟨fun x => LinearMap.pi fun k => (u k).1 x, HolomorphicBundle.mem_sections_iff_coord.2
    fun x q => HolomorphicBundle.mem_sections_iff_coord.1 (u q.1).2 x q.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `dim H⁰(Hom(T, ℂ^κ)) = card κ · g`. -/
theorem finrank_sections_tangentHom :
    finrank ℂ ((tangentLine M).hom (trivialBundle M κ)).sections =
      Fintype.card κ * finrank ℂ (holomorphicOneForms M) := by
  rw [(tangentHomSections M κ).finrank_eq, finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
    (cotangentSectionsEquiv M).finrank_eq, Finset.card_univ]

/-- **`dim H¹(ℂ^κ) = card κ · g`** for the trivial bundle. -/
theorem finrank_cohomologyOne_trivialBundle :
    finrank ℂ (trivialBundle M κ).CohomologyOne =
      Fintype.card κ * finrank ℂ (holomorphicOneForms M) :=
  (tangentHomPair M κ).symm.finrank_cohomologyOne.trans finrank_sections_tangentHom

/-- On a complex torus `H¹(ℂ²)` has dimension 2. -/
example (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    finrank ℂ (trivialBundle (ComplexTorus Λ) (Fin 2)).CohomologyOne = 2 := by
  rw [finrank_cohomologyOne_trivialBundle, finrank_holomorphicOneForms_complexTorus,
    Fintype.card_fin, mul_one]

/-- **A bundle that is not trivial.** If `M` has no holomorphic 1-form except zero, then every
equation `∂̄f = β` with values in `ℂ²` has a solution, but not every one with values in
`Hom(T, ℂ²)`. -/
theorem exists_dbar_trivialBundle_and_not_tangentHom [ConnectedSpace M]
    (h : finrank ℂ (holomorphicOneForms M) = 0) :
    (∀ β, (trivialBundle M (Fin 2)).IsSmoothForm β →
      ∃ f, (trivialBundle M (Fin 2)).IsSmooth f ∧ (trivialBundle M (Fin 2)).dbar f = β) ∧
    ∃ β, ((tangentLine M).hom (trivialBundle M (Fin 2))).IsSmoothForm β ∧
      ¬∃ f, ((tangentLine M).hom (trivialBundle M (Fin 2))).IsSmooth f ∧
        ((tangentLine M).hom (trivialBundle M (Fin 2))).dbar f = β := by
  constructor
  · intro β hβ
    have h1 : finrank ℂ (trivialBundle M (Fin 2)).CohomologyOne = 0 := by
      rw [finrank_cohomologyOne_trivialBundle, h, mul_zero]
    have := finrank_zero_iff.1 h1
    have h2 : (Submodule.Quotient.mk ⟨β, hβ⟩ : (trivialBundle M (Fin 2)).CohomologyOne) = 0 :=
      Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).1 h2
  · by_contra! h1
    have h2 := finrank_cohomologyOne_tangentHom (M := M) (κ := Fin 2)
    rw [finrank_zero_iff.2 ⟨fun a b => ?_⟩, Fintype.card_fin] at h2
    · exact two_ne_zero h2.symm
    · have h3 (c : ((tangentLine M).hom (trivialBundle M (Fin 2))).CohomologyOne) : c = 0 := by
        obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ c
        exact (Submodule.Quotient.mk_eq_zero _).2 (h1 β.1 β.2)
      rw [h3 a, h3 b]

/-! ### The tangent bundle -/

variable (M) in
/-- **The space of the holomorphic vector fields on a compact Riemann surface has finite
dimension.** -/
theorem finiteDimensional_holomorphicVectorFields :
    haveI := isManifold_omega M
    FiniteDimensional ℂ Cₛ^1⟮𝓘(ℂ, ℂ); ℂ, (TangentSpace 𝓘(ℂ, ℂ) : M → Type _)⟯ :=
  haveI := isManifold_omega M
  finiteDimensional_contMDiffSection ℂ _ one_ne_zero

variable (M) in
/-- **`dim H¹(T) = dim H⁰(K²)`**, the dimension of the space of the holomorphic quadratic
differentials. -/
theorem finrank_cohomologyOne_tangentLine :
    finrank ℂ (tangentLine M).CohomologyOne = finrank ℂ (quadraticLine M).sections :=
  (SerrePair.tangentQuadratic M).finrank_cohomologyOne

end HodgeExamples
