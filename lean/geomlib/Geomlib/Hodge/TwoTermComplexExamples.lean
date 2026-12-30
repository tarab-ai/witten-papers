/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.LineBundle
import Geomlib.Hodge.RiemannSurfaceExamples
import Geomlib.Hodge.TwoTermComplex
import Geomlib.Manifold.TraceFree

/-!
# Examples for the cohomology of a homomorphism of holomorphic vector bundles

Let `M` be a compact Riemann surface.

* `HodgeExamples.mulOneForm`: **the product with a holomorphic 1-form** `η`, a homomorphism
  `O → K`. It is its own transpose. On a connected surface of genus `g` its first cohomology has the
  dimension `2g - 2` for `η ≠ 0` and `2g` for `η = 0`
  (`HodgeExamples.finrank_cohomologyOne_mulOneForm`). On the torus these numbers are 0 and 2.
* `HodgeExamples.commutatorHom`: **the commutator** `A ↦ [A, φ]` with a holomorphic section `φ` of
  `End₀(V) ⊗ K`, for a holomorphic vector bundle `V`. Its transpose is `-[·, φ]`. The form
  `∫ tr (α ∧ ψ') - ∫ tr (α' ∧ ψ)` on the first cohomology is not degenerate
  (`HodgeExamples.exists_dbar_eq_commutator_eq_iff`). This is the symplectic form on the tangent
  space of the moduli space of Higgs bundles. The pairs here satisfy `∂̄ψ = [α, φ]`; with the usual
  equation `∂̄ψ + [α, φ] = 0` one has to replace `α` by `-α`, and the form changes its sign.
* `HodgeExamples.finrank_cohomologyTwo_commutatorHom`: the second cohomology has the dimension of
  the space of the holomorphic sections of `End₀(V)` that commute with `φ`.
* `HodgeExamples.finrank_kernel_commutatorHom_diagonal`: for the trivial bundle of rank 2 and
  `φ = η ⊗ diag(1, -1)`, `η ≠ 0`, the kernel of the commutator has dimension 1, and so has the
  second cohomology.
-/

open Set Filter Module RiemannSurface
open scoped Manifold Topology

namespace HodgeExamples

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]

/-! ### The product with a holomorphic 1-form -/

/-- **The product with a holomorphic 1-form `η`**, a holomorphic homomorphism from the trivial line
bundle to the cotangent bundle. It is its own transpose. -/
noncomputable def mulOneForm {η : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ}
    (hη : η ∈ (cotangentLine M).sections) :
    DualHom (SerrePair.trivialCotangent (M := M)) SerrePair.trivialCotangent.symm :=
  have h : (fun x => LinearMap.toSpanSingleton ℂ (TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ) (η x)) ∈
      ((trivialLine M).hom (cotangentLine M)).sections := by
    refine HolomorphicBundle.mem_sections_hom_iff.2 fun x i k => ?_
    refine (HolomorphicBundle.mem_sections_iff_coord.1 hη x k).congr_of_eventuallyEq
      (.of_forall fun z => ?_)
    exact congrArg (((cotangentLine M).frame x).coeff z · k) (one_smul ℂ (η z))
  { hom := fun x => LinearMap.toSpanSingleton ℂ _ (η x)
    hom' := fun x => LinearMap.toSpanSingleton ℂ _ (η x)
    holomorphic := h
    holomorphic' := h
    pair_hom := fun x v w => smul_comm w v (η x) }

variable [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {η : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ}

omit [T2Space M] in
/-- The kernel of the product with `η` has dimension 0 for `η ≠ 0` and 1 for `η = 0`. -/
theorem finrank_kernel_mulOneForm [Decidable (η = 0)] (hη : η ∈ (cotangentLine M).sections) :
    finrank ℂ (mulOneForm hη).kernel = if η = 0 then 1 else 0 := by
  split_ifs with h
  · have h1 : (mulOneForm hη).kernel = (trivialLine M).sections := by
      ext f
      refine ⟨fun h2 => h2.1, fun h2 => ⟨h2, fun x => ?_⟩⟩
      change f x • η x = 0
      rw [h, Pi.zero_apply, smul_zero]
    rw [h1, finrank_sections_trivialLine]
  · have h1 : (mulOneForm hη).kernel = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
      obtain ⟨c, rfl⟩ := (mem_sections_trivialLine.1 hf.1).exists_eq_const_of_compactSpace
      obtain ⟨x, hx⟩ := Function.ne_iff.1 h
      have h2 : c • η x = 0 := hf.2 x
      exact funext fun _ => (smul_eq_zero.1 h2).resolve_right hx
    rw [h1, finrank_bot]

/-- **The first cohomology of the product with a holomorphic 1-form** `η` has the dimension
`2g - 2` for `η ≠ 0`, and `2g` for `η = 0`. -/
theorem finrank_cohomologyOne_mulOneForm [Decidable (η = 0)]
    (hη : η ∈ (cotangentLine M).sections) :
    (finrank ℂ (mulOneForm hη).CohomologyOne : ℤ) =
      2 * finrank ℂ (holomorphicOneForms M) - if η = 0 then 0 else 2 := by
  have h1 := (mulOneForm hη).finrank_cohomologyOne
  have h2 : finrank ℂ (mulOneForm hη).symm.kernel = if η = 0 then 1 else 0 :=
    finrank_kernel_mulOneForm hη
  rw [h2, finrank_kernel_mulOneForm, finrank_sections_trivialLine,
    (cotangentSectionsEquiv M).finrank_eq] at h1
  rw [h1]
  split_ifs <;> push_cast <;> ring

/-- The second cohomology has the dimension of the kernel. -/
example (hη : η ∈ (cotangentLine M).sections) (h : η ≠ 0) :
    finrank ℂ (mulOneForm hη).CohomologyTwo = 0 := by
  classical
  rw [DualHom.finrank_cohomologyTwo]
  exact (finrank_kernel_mulOneForm hη).trans (ite_eq_right h)

section torus

variable (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- On the torus there is a holomorphic 1-form `η ≠ 0`, and the first cohomology of the product with
it is zero; for the zero form it has dimension 2. -/
example : (∃ (η : ∀ x : ComplexTorus Λ, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ)
      (hη : η ∈ (cotangentLine (ComplexTorus Λ)).sections), η ≠ 0 ∧
        finrank ℂ (mulOneForm hη).CohomologyOne = 0) ∧
    finrank ℂ (mulOneForm (zero_mem (cotangentLine (ComplexTorus Λ)).sections)).CohomologyOne =
      2 := by
  classical
  constructor
  · have h1 : (cotangentLine (ComplexTorus Λ)).sections ≠ ⊥ := fun h => by
      have h2 := (cotangentSectionsEquiv (ComplexTorus Λ)).finrank_eq
      rw [h, finrank_bot, finrank_holomorphicOneForms_complexTorus] at h2
      exact zero_ne_one h2
    obtain ⟨η, hη, h2⟩ := (Submodule.ne_bot_iff _).1 h1
    refine ⟨η, hη, h2, ?_⟩
    have h3 := finrank_cohomologyOne_mulOneForm hη
    rw [finrank_holomorphicOneForms_complexTorus, ite_eq_right h2] at h3
    lia
  · have h3 := finrank_cohomologyOne_mulOneForm (zero_mem (cotangentLine (ComplexTorus Λ)).sections)
    rw [finrank_holomorphicOneForms_complexTorus, ite_eq_left rfl] at h3
    lia

end torus

/-! ### The commutator with a section of `End₀(V) ⊗ K` -/

section commutator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : M → Type*} [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] {𝓥 : HolomorphicBundle ι V} {i₀ : ι}
  {φ : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] TraceFree V x}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- **The commutator `A ↦ [A, φ]`** with a holomorphic section `φ` of `End₀(V) ⊗ K`, a holomorphic
homomorphism `End₀(V) → End₀(V) ⊗ K`. Its transpose with respect to `tr (A φ)` is `-[·, φ]`. -/
noncomputable def commutatorHom (hφ : φ ∈ ((tangentLine M).hom (𝓥.traceFree i₀)).sections) :
    DualHom (SerrePair.traceFree 𝓥 i₀) (SerrePair.traceFree 𝓥 i₀).symm where
  hom x := traceFreeCommutator (φ x)
  hom' x := -traceFreeCommutator (φ x)
  holomorphic := traceFreeCommutator_mem_sections hφ
  holomorphic' := neg_mem (traceFreeCommutator_mem_sections hφ)
  pair_hom x A B := (tracePairing_commutator (φ x) A B).trans (map_neg _ _).symm

omit [ConnectedSpace M] in
/-- **The form `∫ tr (α ∧ ψ') - ∫ tr (α' ∧ ψ)` is not degenerate** on the first cohomology of the
commutator with `φ`. Let `α` be a smooth `(0,1)`-form with values in `End₀(V)` and `ψ` a smooth
section of `End₀(V) ⊗ K`. There is a smooth section `χ` of `End₀(V)` with `∂̄χ = α` and `[χ, φ] = ψ`
if and only if the form is zero for all pairs `(α', ψ')` with `∂̄ψ' = [α', φ]`. -/
theorem exists_dbar_eq_commutator_eq_iff
    (hφ : φ ∈ ((tangentLine M).hom (𝓥.traceFree i₀)).sections)
    {α : ZeroOneForm fun x => TraceFree V x}
    {ψ : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] TraceFree V x}
    (hα : (𝓥.traceFree i₀).IsSmoothForm α)
    (hψ : ((tangentLine M).hom (𝓥.traceFree i₀)).IsSmooth ψ) :
    (∃ χ, (𝓥.traceFree i₀).IsSmooth χ ∧ (𝓥.traceFree i₀).dbar χ = α ∧
        ∀ x, traceFreeCommutator (φ x) (χ x) = ψ x) ↔
      ∀ α' ψ', (𝓥.traceFree i₀).IsSmoothForm α' →
        ((tangentLine M).hom (𝓥.traceFree i₀)).IsSmooth ψ' →
        (∀ x, ((tangentLine M).hom (𝓥.traceFree i₀)).dbar ψ' x =
          (traceFreeCommutator (φ x)).comp (α' x)) →
        integral ((SerrePair.traceFree 𝓥 i₀).wedge α ψ') -
          integral ((SerrePair.traceFree 𝓥 i₀).wedge α' ψ) = 0 := by
  have key (α' : ZeroOneForm fun x => TraceFree V x) :
      integral ((SerrePair.traceFree 𝓥 i₀).wedge ((-1 : ℂ) • α') ψ) =
        -integral ((SerrePair.traceFree 𝓥 i₀).wedge α' ψ) := by
    rw [SerrePair.integral_wedge_smul_left, neg_one_mul]
  refine ((commutatorHom hφ).exists_dbar_eq_hom_eq_iff hα hψ).trans ⟨fun h α' ψ' h1 h2 h3 => ?_,
    fun h α' ψ' h1 h2 h3 => ?_⟩
  · have h4 := h ((-1 : ℂ) • α') ψ' (h1.const_smul _) h2 fun x => (h3 x).trans
      (LinearMap.ext fun v => by simp [commutatorHom])
    rw [SerrePair.symm_symm, key] at h4
    exact h4
  · have h4 := h ((-1 : ℂ) • α') ψ' (h1.const_smul _) h2 fun x => (h3 x).trans
      (LinearMap.ext fun v => by simp [commutatorHom])
    rw [key, sub_neg_eq_add] at h4
    exact h4

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The commutator and its transpose have the same kernel, the holomorphic sections of `End₀(V)`
that commute with `φ`. -/
theorem kernel_symm_commutatorHom (hφ : φ ∈ ((tangentLine M).hom (𝓥.traceFree i₀)).sections) :
    (commutatorHom hφ).symm.kernel = (commutatorHom hφ).kernel := by
  ext A
  have h1 (x : M) : (commutatorHom hφ).symm.hom x (A x) = -(commutatorHom hφ).hom x (A x) := rfl
  rw [DualHom.mem_kernel, DualHom.mem_kernel]
  simp only [h1, neg_eq_zero]

omit [ConnectedSpace M] in
/-- **The second cohomology of the commutator with `φ`** has the dimension of the space of the
holomorphic sections of `End₀(V)` that commute with `φ`. -/
theorem finrank_cohomologyTwo_commutatorHom
    (hφ : φ ∈ ((tangentLine M).hom (𝓥.traceFree i₀)).sections) :
    finrank ℂ (commutatorHom hφ).CohomologyTwo = finrank ℂ (commutatorHom hφ).kernel := by
  rw [DualHom.finrank_cohomologyTwo, kernel_symm_commutatorHom]

end commutator

/-! ### A diagonal section of `End₀(V) ⊗ K` for the trivial bundle of rank 2 -/

section diagonal

/-- The endomorphism of `ℂ²` with the matrix `diag(1, -1)`. -/
noncomputable def diagonalElement : LinearMap.ker (LinearMap.trace ℂ (Fin 2 → ℂ)) :=
  ⟨Matrix.mulVecLin !![1, 0; 0, -1], by
    rw [LinearMap.mem_ker, Matrix.trace_mulVecLin_eq]; simp [Matrix.trace_fin_two]⟩

private theorem diagonalElement_apply (v : Fin 2 → ℂ) :
    diagonalElement.1 v = ![v 0, -v 1] := by
  ext i
  fin_cases i <;> simp [diagonalElement, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The section `η ⊗ diag(1, -1)` of `End₀(V) ⊗ K` for the trivial bundle `V` of rank 2. -/
theorem diagonal_mem_sections (hη : η ∈ (cotangentLine M).sections) :
    (fun x => (η x).smulRight diagonalElement) ∈
      ((tangentLine M).hom ((trivialBundle M (Fin 2)).traceFree 0)).sections := by
  refine HolomorphicBundle.mem_sections_hom_iff.2 fun x i k => ?_
  refine ((HolomorphicBundle.mem_sections_iff_coord.1 hη x i).mul (mdifferentiableAt_const
    (c := diagonalElement.1 (Pi.single k.1.2 1) k.1.1))).congr_of_eventuallyEq
      (.of_forall fun z => ?_)
  rfl

omit [T2Space M] in
/-- **The kernel of the commutator with `η ⊗ diag(1, -1)`** consists of the constant multiples of
`diag(1, -1)`, if `η` is not the zero form. So the second cohomology has dimension 1, by
`finrank_cohomologyTwo_commutatorHom`. -/
theorem finrank_kernel_commutatorHom_diagonal (hη : η ∈ (cotangentLine M).sections) (h : η ≠ 0) :
    finrank ℂ (commutatorHom (diagonal_mem_sections hη)).kernel = 1 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hx
  have h0 : (fun _ => diagonalElement) ∈ (commutatorHom (diagonal_mem_sections hη)).kernel := by
    refine ⟨(HolomorphicBundle.mem_sections_traceFree_iff _ _).2
      (HolomorphicBundle.mem_sections_hom_iff.2 fun _ i k => mdifferentiableAt_const
        (c := diagonalElement.1 (Pi.single i 1) k)), fun y => LinearMap.ext fun w => Subtype.ext ?_⟩
    refine (traceFreeCommutator_apply _ _ _).trans ?_
    change diagonalElement.1 * (η y w • diagonalElement.1) -
      (η y w • diagonalElement.1) * diagonalElement.1 = 0
    rw [mul_smul_comm, smul_mul_assoc, sub_self]
  refine finrank_eq_one_iff'.2 ⟨⟨_, h0⟩, fun h1 => ?_, fun ⟨A, hA⟩ => ?_⟩
  · have h2 := congrArg (fun B => B.1 x) h1
    have h3 := congrFun (LinearMap.congr_fun (congrArg Subtype.val h2) (Pi.single 0 1)) 0
    change diagonalElement.1 (Pi.single 0 1) 0 = 0 at h3
    rw [diagonalElement_apply] at h3
    simp at h3
  -- the entries of `A` are constant functions
  have h1 (i j : Fin 2) : ∃ c : ℂ, ∀ y, (A y).1 (Pi.single j 1) i = c := by
    have h2 : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) fun y => (A y).1 (Pi.single j 1) i := fun y =>
      HolomorphicBundle.mem_sections_hom_iff.1
        ((HolomorphicBundle.mem_sections_traceFree_iff _ _).1 hA.1) y j i
    obtain ⟨c, hc⟩ := h2.exists_eq_const_of_compactSpace
    exact ⟨c, congrFun hc⟩
  choose c hc using h1
  -- in the point `x` the matrix commutes with `diag(1, -1)`
  have h2 (u : Fin 2 → ℂ) : (A x).1 (diagonalElement.1 u) = diagonalElement.1 ((A x).1 u) := by
    have h3 := congrArg Subtype.val (LinearMap.congr_fun (hA.2 x) v)
    change (A x).1 * (η x v • diagonalElement.1) - (η x v • diagonalElement.1) * (A x).1 = 0 at h3
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_eq_zero, sub_eq_zero] at h3
    exact LinearMap.congr_fun (h3.resolve_left hv) u
  have h3 : c 1 0 = 0 := by
    have h4 := congrFun (h2 (Pi.single 0 1)) 1
    rw [diagonalElement_apply, diagonalElement_apply, show ![(Pi.single 0 1 : Fin 2 → ℂ) 0,
      -(Pi.single 0 1 : Fin 2 → ℂ) 1] = Pi.single 0 1 by ext i; fin_cases i <;> simp] at h4
    have h5 : c 1 0 = -c 1 0 := by simpa [hc] using h4
    linear_combination h5 / 2
  have h4 : c 0 1 = 0 := by
    have h4 := congrFun (h2 (Pi.single 1 1)) 0
    rw [diagonalElement_apply, diagonalElement_apply, show ![(Pi.single 1 1 : Fin 2 → ℂ) 0,
      -(Pi.single 1 1 : Fin 2 → ℂ) 1] = -Pi.single 1 1 by ext i; fin_cases i <;> simp,
      map_neg] at h4
    have h5 : -c 0 1 = c 0 1 := by simpa [hc] using h4
    linear_combination -h5 / 2
  have h5 : c 0 0 + c 1 1 = 0 := by
    have h6 := LinearMap.mem_ker.1 (A x).2
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)), Matrix.trace_fin_two] at h6
    simpa [LinearMap.toMatrix_apply, hc] using h6
  refine ⟨c 0 0, Subtype.ext (funext fun y => Subtype.ext (LinearMap.pi_ext' fun j =>
    LinearMap.ext_ring (funext fun i => ?_)))⟩
  change c 0 0 * diagonalElement.1 (Pi.single j 1) i = (A y).1 (Pi.single j 1) i
  rw [hc, diagonalElement_apply]
  fin_cases i <;> fin_cases j <;> simp [h3, h4]
  linear_combination -h5

/-- The pairing of `diag(1, -1)` with `η ⊗ diag(1, -1)` is `2η`. -/
example (x : M) (v : TangentSpace 𝓘(ℂ, ℂ) x) :
    tracePairing (fun _ : M => Fin 2 → ℂ) x diagonalElement
      ((η x).smulRight diagonalElement) v = 2 * η x v := by
  rw [tracePairing_apply, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)),
    Matrix.trace_fin_two]
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  change diagonalElement.1 (η x v • diagonalElement.1 (Pi.single 0 1)) 0 +
    diagonalElement.1 (η x v • diagonalElement.1 (Pi.single 1 1)) 1 = _
  simp only [map_smul, diagonalElement_apply]
  simp
  ring

end diagonal

end HodgeExamples
