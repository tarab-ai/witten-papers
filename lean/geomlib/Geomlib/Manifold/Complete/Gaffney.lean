/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.Core

/-!
# Gaffney's theorem

On a complete manifold the formula `∫ ⟨dω, θ⟩ dμ = ∫ ⟨ω, δθ⟩ dμ` holds for all forms `ω` and `θ` in
`L²(μ)` that have a weak exterior derivative and a weak codifferential in `L²(μ)`. No condition at
infinity is needed. The weak codifferential and the Hilbert space adjoint of `d` are the same
operator.

This follows from `LpForm.extDerivMin_eq_extDeriv`, since the weak codifferential is always the
adjoint of the minimal exterior derivative (`LpForm.mem_graph_adjoint_extDerivMin_iff`).

## Main statements

* `LpForm.mem_graph_codiff_iff`: on a complete manifold the domain of `δ` consists of all forms in
  `L²` with a weak codifferential in `L²`.
* `MHasWeakExtDeriv.integral_formInner_eq`: the formula, for forms.
* The same with `_of_hasSmallCutoffs`, for manifolds with small cut-offs. These are the theorems to
  use if the type `M` already has a distance that is not the Riemannian distance; see the section
  "Which distance" in `Geomlib.Manifold.Complete.Core`.

## References

* M. P. Gaffney, *A special Stokes's theorem for complete Riemannian manifolds*, Ann. of Math. 60
  (1954), 140-145.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal LinearPMap

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}

section cutoffs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {μ : Measure M}

/-- **Gaffney's theorem, for manifolds with small cut-offs**: the graph of the codifferential
consists of all pairs `(v, w)` in `L²(μ)` such that `w` is the weak codifferential of `v`. -/
theorem LpForm.mem_graph_codiff_iff_of_hasSmallCutoffs {𝕜 : Type*} [RCLike 𝕜]
    [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (h : HasSmallCutoffs I M)
    (hμ : IsLocallyHaarOn I univ μ) {v : LpForm I F (n + 1) 2 μ} {w : LpForm I F n 2 μ} :
    (v, w) ∈ (codiff I F n μ univ 𝕜).graph ↔ MHasWeakCodiff I univ μ v w := by
  have h1 := extDerivMin_eq_extDeriv_of_hasSmallCutoffs (F := F) (n := n) (p := 2) (𝕜 := 𝕜) h hμ
    ENNReal.ofNat_ne_top
  rw [← mem_graph_adjoint_extDerivMin_iff (𝕜 := 𝕜) hμ, h1, codiff]

/-- **Gaffney's theorem, for manifolds with small cut-offs**: `∫ ⟨dω, θ⟩ dμ = ∫ ⟨ω, δθ⟩ dμ` for all
forms `ω` and `θ` in `L²(μ)` with `dω` and `δθ` in `L²(μ)`. -/
theorem MHasWeakExtDeriv.integral_formInner_eq_of_hasSmallCutoffs (𝕜 : Type*) [RCLike 𝕜]
    [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (h : HasSmallCutoffs I M)
    (hμ : IsLocallyHaarOn I univ μ) {ω ξ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {η θ : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hd : MHasWeakExtDeriv I univ ω η)
    (hδ : MHasWeakCodiff I univ μ θ ξ) (hω : MemLpForm I ω 2 μ) (hη : MemLpForm I η 2 μ)
    (hθ : MemLpForm I θ 2 μ) (hξ : MemLpForm I ξ 2 μ) :
    ∫ x, formInner 𝕜 (η x) (θ x) ∂μ = ∫ x, formInner 𝕜 (ω x) (ξ x) ∂μ := by
  have h1 : (hθ.toLp, hξ.toLp) ∈ (LpForm.codiff I F n μ univ 𝕜).graph := by
    rw [LpForm.mem_graph_codiff_iff_of_hasSmallCutoffs h hμ]
    exact hδ.congr_ae ((LpForm.coeFn_toLp hθ).mono fun x hx _ => hx.symm)
      ((LpForm.coeFn_toLp hξ).mono fun x hx _ => hx.symm)
  obtain ⟨v, hv, hv'⟩ := (LinearPMap.mem_graph_iff _).1 h1
  obtain ⟨u, hu, hu'⟩ := (LinearPMap.mem_graph_iff _).1
    (LpForm.toLp_mem_graph_extDeriv (𝕜 := 𝕜) hμ hd hω hη)
  have h2 := congrArg (starRingEnd 𝕜) (LpForm.inner_codiff_left hμ v u)
  rw [inner_conj_symm, inner_conj_symm, hv, hv', hu, hu', LpForm.inner_toLp,
    LpForm.inner_toLp] at h2
  exact h2.symm

end cutoffs

section complete

variable {M : Type*} [EMetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [CompleteSpace M]
  {μ : Measure M}

/-- **Gaffney's theorem.** On a complete manifold the graph of the codifferential, the Hilbert space
adjoint of the exterior derivative on `L²(μ)`, consists of all pairs `(v, w)` in `L²(μ)` such that
`w` is the weak codifferential of `v`. Complete means `CompleteSpace M` for the Riemannian distance,
as in `LpForm.extDerivMin_eq_extDeriv`. -/
theorem LpForm.mem_graph_codiff_iff {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] (hμ : IsLocallyHaarOn I univ μ) {v : LpForm I F (n + 1) 2 μ}
    {w : LpForm I F n 2 μ} :
    (v, w) ∈ (codiff I F n μ univ 𝕜).graph ↔ MHasWeakCodiff I univ μ v w :=
  mem_graph_codiff_iff_of_hasSmallCutoffs hasSmallCutoffs_of_completeSpace hμ

/-- **Gaffney's theorem.** On a complete manifold `∫ ⟨dω, θ⟩ dμ = ∫ ⟨ω, δθ⟩ dμ` for all forms `ω`
and `θ` in `L²(μ)` with `dω` and `δθ` in `L²(μ)`, both in the weak sense. The forms need not have
compact support. Complete means `CompleteSpace M` for the Riemannian distance. -/
theorem MHasWeakExtDeriv.integral_formInner_eq (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] (hμ : IsLocallyHaarOn I univ μ)
    {ω ξ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {η θ : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hd : MHasWeakExtDeriv I univ ω η)
    (hδ : MHasWeakCodiff I univ μ θ ξ) (hω : MemLpForm I ω 2 μ) (hη : MemLpForm I η 2 μ)
    (hθ : MemLpForm I θ 2 μ) (hξ : MemLpForm I ξ 2 μ) :
    ∫ x, formInner 𝕜 (η x) (θ x) ∂μ = ∫ x, formInner 𝕜 (ω x) (ξ x) ∂μ :=
  hd.integral_formInner_eq_of_hasSmallCutoffs 𝕜 hasSmallCutoffs_of_completeSpace hμ hδ hω hη hθ hξ

end complete
