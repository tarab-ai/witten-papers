/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Fibrewise
import Geomlib.Operators.FirstOrderClosed

/-!
# Differential operators of first order and maps of the fibres

Bounded maps `A : F → G` and `A' : F' → G'` of the spaces of values which intertwine the symbols and
the potentials of two operators intertwine the closed operators in `L²`. The main application is a
pair of subspaces `M` of `F` and `N` of `F'` such that the symbol and the potential map `M` to `N`
and `Mᗮ` to `Nᗮ`. Then the functions with values in `M` and `N` reduce the closed operator, and the
part of the operator is the operator with the restricted symbol and the restricted potential.

## Main definitions

* `FirstOrder.ofSymbolAt`: the operator with a given principal symbol.
* `FirstOrder.Intertwines`: maps which intertwine the symbols and the potentials.
* `FirstOrder.compress`: the operator on functions with values in a subspace.
* `FirstOrder.mapL2`: the operator with the same symbol and potential, for functions with values in
  an `L²` space.
* `FirstOrder.ReducedBy`: the symbol and the potential respect two orthogonal decompositions.

## Main statements

* `FirstOrder.Intertwines.mem_graph_closedOp`: intertwining maps act on the closed operators.
* `FirstOrder.ReducedBy.reduces_closedOp`: functions with values in `M` and `N` reduce the operator.
* `FirstOrder.ReducedBy.mem_graph_closedOp_compress_iff`: the part of the operator.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace

variable {𝕜 E F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']

namespace FirstOrder

omit [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] in
private theorem starProjection_comm {M : Submodule 𝕜 F} {N : Submodule 𝕜 F'}
    [M.HasOrthogonalProjection] [N.HasOrthogonalProjection] {L : F →L[𝕜] F'}
    (h1 : ∀ v ∈ M, L v ∈ N) (h2 : ∀ v ∈ Mᗮ, L v ∈ Nᗮ) (v : F) :
    L (M.starProjection v) = N.starProjection (L v) := by
  refine (Submodule.eq_starProjection_of_mem_orthogonal (h1 _ (M.starProjection_apply_mem v))
    ?_).symm
  rw [← map_sub]
  exact h2 _ (Submodule.sub_starProjection_mem_orthogonal v)

private theorem compLpL_compLpL_eq {X H K : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    {A : H →L[𝕜] K} {B : K →L[𝕜] H} (h : ∀ v, B (A v) = v) (f : Lp H 2 μ) :
    B.compLpL 2 μ (A.compLpL 2 μ f) = f := by
  refine Lp.ext ?_
  filter_upwards [B.coeFn_compLpL (A.compLpL 2 μ f), A.coeFn_compLpL f] with x e1 e2
  rw [e1, e2, h]

variable {D : FirstOrder 𝕜 E F F'}

/-! ### Operators with a given symbol -/

variable [FiniteDimensional ℝ E]

variable {G G' : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [NormedSpace ℝ G]
  [IsScalarTower ℝ 𝕜 G] [NormedAddCommGroup G'] [InnerProductSpace 𝕜 G']

/-- The operator with the principal symbol `σ` and the potential `V`. The symbol is linear in the
covector over the real numbers; since `F'` is a vector space over `𝕜`, this is expressed as
linearity along the inclusion of `ℝ` in `𝕜`. -/
noncomputable def ofSymbolAt (σ : (E →L[ℝ] ℝ) →ₛₗ[algebraMap ℝ 𝕜] F →L[𝕜] F')
    (V : E → F →L[𝕜] F') :
    FirstOrder 𝕜 E F F' where
  symbol := ∑ i, σ (coordCLM (Module.finBasis ℝ E) i) ∘L evalAt 𝕜 E F (Module.finBasis ℝ E i)
  potential := V

@[simp]
theorem symbolAt_ofSymbolAt (σ : (E →L[ℝ] ℝ) →ₛₗ[algebraMap ℝ 𝕜] F →L[𝕜] F')
    (V : E → F →L[𝕜] F') (ξ : E →L[ℝ] ℝ) : (ofSymbolAt σ V).symbolAt ξ = σ ξ := by
  set b := Module.finBasis ℝ E
  have h4 : ξ = ∑ i, ξ (b i) • coordCLM b i := by
    conv_lhs => rw [← sum_smulRight_coordCLM b ξ]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext x
    simp [mul_comm]
  conv_rhs => rw [h4, map_sum]
  ext v
  rw [symbolAt_apply]
  change (∑ i, σ (coordCLM b i) ∘L evalAt 𝕜 E F (b i)) _ = _
  rw [_root_.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply, evalAt_apply, ContinuousLinearMap.smulRight_apply,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, map_smulₛₗ, RCLike.algebraMap_eq_ofReal]
  rfl

theorem ofSymbolAt_potential (σ : (E →L[ℝ] ℝ) →ₛₗ[algebraMap ℝ 𝕜] F →L[𝕜] F')
    (V : E → F →L[𝕜] F') : (ofSymbolAt σ V).potential = V := rfl

/-! ### Intertwining maps -/

/-- The bounded maps `A` and `A'` intertwine the symbols and the potentials of `D` and `D₁`, so that
`D₁ (A φ) = A' (D φ)` for functions `φ`. -/
structure Intertwines (D : FirstOrder 𝕜 E F F') (D₁ : FirstOrder 𝕜 E G G') (A : F →L[𝕜] G)
    (A' : F' →L[𝕜] G') : Prop where
  symbolAt_apply : ∀ (ξ : E →L[ℝ] ℝ) (v : F), D₁.symbolAt ξ (A v) = A' (D.symbolAt ξ v)
  potential_apply : ∀ (x : E) (v : F), D₁.potential x (A v) = A' (D.potential x v)

variable {D₁ : FirstOrder 𝕜 E G G'} {A : F →L[𝕜] G} {A' : F' →L[𝕜] G'}

theorem Intertwines.apply_comp (h : D.Intertwines D₁ A A') {φ : E → F} (hφ : Differentiable ℝ φ) :
    D₁.apply (fun x => A (φ x)) = fun x => A' (D.apply φ x) := by
  funext x
  have h1 : fderiv ℝ (fun x => A (φ x)) x = (A.restrictScalars ℝ) ∘L fderiv ℝ φ x :=
    ((A.restrictScalars ℝ).hasFDerivAt.comp x (hφ x).hasFDerivAt).fderiv
  rw [apply_apply, apply_apply, h1, h.potential_apply, map_add,
    symbol_eq_sum _ (Module.finBasis ℝ E), symbol_eq_sum _ (Module.finBasis ℝ E), map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => h.symbolAt_apply _ _

omit [FiniteDimensional ℝ E] in
/-- If `A` is invertible with the inverse `B`, and `A'` has the left inverse `B'`, then `B` and `B'`
intertwine the operators in the other direction. -/
theorem Intertwines.symm (h : D.Intertwines D₁ A A') {B : G →L[𝕜] F} {B' : G' →L[𝕜] F'}
    (hAB : ∀ v, A (B v) = v) (hBA' : ∀ w, B' (A' w) = w) : D₁.Intertwines D B B' :=
  ⟨fun ξ v => by rw [← hBA' (D.symbolAt ξ (B v)), ← h.symbolAt_apply, hAB],
    fun x v => by rw [← hBA' (D.potential x (B v)), ← h.potential_apply, hAB]⟩

variable (D) in
/-- The operator `D` followed by a bounded map of the values. -/
noncomputable def postcomp (L : F' →L[𝕜] G') : FirstOrder 𝕜 E F G' where
  symbol := L ∘L D.symbol
  potential x := L ∘L D.potential x

/-! ### Functions with values in a subspace -/

section compress

variable (M : Submodule 𝕜 F) (N : Submodule 𝕜 F') [N.HasOrthogonalProjection]

variable (D) in
/-- The compression of `D` to functions with values in `M`: the symbol and the potential are
restricted to `M` and projected to `N`. If they map `M` to `N`, this is the restriction. -/
noncomputable def compress : FirstOrder 𝕜 E M N :=
  ofSymbolAt
    { toFun := fun ξ => N.orthogonalProjectionOnto ∘L D.symbolAt ξ ∘L M.subtypeL
      map_add' := fun ξ η => by
        ext v
        simp
      map_smul' := fun c ξ => by
        ext v
        simp }
    fun x => N.orthogonalProjectionOnto ∘L D.potential x ∘L M.subtypeL

theorem symbolAt_compress (ξ : E →L[ℝ] ℝ) : (D.compress M N).symbolAt ξ =
    N.orthogonalProjectionOnto ∘L D.symbolAt ξ ∘L M.subtypeL :=
  symbolAt_ofSymbolAt _ _ ξ

theorem compress_potential (x : E) : (D.compress M N).potential x =
    N.orthogonalProjectionOnto ∘L D.potential x ∘L M.subtypeL := rfl

variable (D) in
/-- The symbol and the potential of `D` map `M` to `N` and `Mᗮ` to `Nᗮ`. -/
structure ReducedBy (M : Submodule 𝕜 F) (N : Submodule 𝕜 F') : Prop where
  symbolAt_mem : ∀ (ξ : E →L[ℝ] ℝ), ∀ v ∈ M, D.symbolAt ξ v ∈ N
  symbolAt_mem_orthogonal : ∀ (ξ : E →L[ℝ] ℝ), ∀ v ∈ Mᗮ, D.symbolAt ξ v ∈ Nᗮ
  potential_mem : ∀ (x : E), ∀ v ∈ M, D.potential x v ∈ N
  potential_mem_orthogonal : ∀ (x : E), ∀ v ∈ Mᗮ, D.potential x v ∈ Nᗮ

variable {M N}

omit [N.HasOrthogonalProjection] in
/-- It is enough that `D` maps `M` to `N` and that its formal adjoint maps `N` to `M`. -/
theorem ReducedBy.of_formalAdjoint [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [CompleteSpace F]
    [CompleteSpace F'] (h1 : ∀ ξ, ∀ v ∈ M, D.symbolAt ξ v ∈ N)
    (h2 : ∀ x, ∀ v ∈ M, D.potential x v ∈ N)
    (h3 : ∀ ξ, ∀ v ∈ N, D.formalAdjoint.symbolAt ξ v ∈ M)
    (h4 : ∀ x, ∀ v ∈ N, D.formalAdjoint.potential x v ∈ M) : D.ReducedBy M N := by
  refine ⟨h1, fun ξ v hv z hz => ?_, h2, fun x v hv z hz => ?_⟩
  · rw [← ContinuousLinearMap.adjoint_inner_left]
    refine hv _ ?_
    have h5 := h3 ξ z hz
    rw [symbolAt_formalAdjoint, neg_apply] at h5
    exact neg_mem_iff.1 h5
  · rw [← ContinuousLinearMap.adjoint_inner_left]
    exact hv _ (h4 x z hz)

omit [N.HasOrthogonalProjection] [FiniteDimensional ℝ E] in
theorem ReducedBy.orthogonal [M.HasOrthogonalProjection] [N.HasOrthogonalProjection]
    (h : D.ReducedBy M N) : D.ReducedBy Mᗮ Nᗮ := by
  refine ⟨h.symbolAt_mem_orthogonal, fun ξ v hv => ?_, h.potential_mem_orthogonal,
    fun x v hv => ?_⟩
  · rw [Submodule.orthogonal_orthogonal] at hv ⊢
    exact h.symbolAt_mem ξ v hv
  · rw [Submodule.orthogonal_orthogonal] at hv ⊢
    exact h.potential_mem x v hv

theorem ReducedBy.intertwines_subtypeL (h : D.ReducedBy M N) :
    (D.compress M N).Intertwines D M.subtypeL N.subtypeL := by
  refine ⟨fun ξ v => ?_, fun x v => ?_⟩
  · rw [symbolAt_compress]
    exact (Submodule.starProjection_eq_self_iff.2 (h.symbolAt_mem ξ v v.2)).symm
  · rw [compress_potential]
    exact (Submodule.starProjection_eq_self_iff.2 (h.potential_mem x v v.2)).symm

omit [FiniteDimensional ℝ E] in
theorem ReducedBy.intertwines_starProjection [M.HasOrthogonalProjection] (h : D.ReducedBy M N) :
    D.Intertwines D M.starProjection N.starProjection :=
  ⟨fun ξ v => starProjection_comm (h.symbolAt_mem ξ) (h.symbolAt_mem_orthogonal ξ) v,
    fun x v => starProjection_comm (h.potential_mem x) (h.potential_mem_orthogonal x) v⟩

theorem ReducedBy.intertwines_orthogonalProjectionOnto [M.HasOrthogonalProjection]
    (h : D.ReducedBy M N) :
    D.Intertwines (D.compress M N) M.orthogonalProjectionOnto N.orthogonalProjectionOnto := by
  refine ⟨fun ξ v => Subtype.ext ?_, fun x v => Subtype.ext ?_⟩
  · rw [symbolAt_compress]
    change N.starProjection (D.symbolAt ξ (M.starProjection v)) = N.starProjection _
    rw [h.intertwines_starProjection.symbolAt_apply]
    exact Submodule.starProjection_eq_self_iff.2 (N.starProjection_apply_mem _)
  · change N.starProjection (D.potential x (M.starProjection v)) = N.starProjection _
    rw [h.intertwines_starProjection.potential_apply]
    exact Submodule.starProjection_eq_self_iff.2 (N.starProjection_apply_mem _)

end compress

/-! ### The closed operators -/

section closed

variable [MeasurableSpace E] {μ : Measure E}

omit [FiniteDimensional ℝ E] in
/-- A potential which depends linearly on a locally bounded one is locally bounded. -/
theorem IsLocallyBounded.of_potential_eq (hD : D.IsLocallyBounded μ)
    (L : (F →L[𝕜] F') →L[𝕜] G →L[𝕜] G') (h : ∀ x, D₁.potential x = L (D.potential x)) :
    D₁.IsLocallyBounded μ := by
  have h0 : D₁.potential = fun x => L (D.potential x) := funext h
  refine ⟨h0 ▸ L.continuous.comp_aestronglyMeasurable hD.aestronglyMeasurable, fun K hK => ?_⟩
  obtain ⟨C, hC⟩ := hD.exists_bound K hK
  refine ⟨‖L‖ * C, fun x hx => ?_⟩
  rw [h]
  exact L.le_opNorm_of_le (hC x hx)

theorem IsLocallyBounded.compress (hD : D.IsLocallyBounded μ) (M : Submodule 𝕜 F)
    (N : Submodule 𝕜 F') [N.HasOrthogonalProjection] : (D.compress M N).IsLocallyBounded μ :=
  hD.of_potential_eq ((ContinuousLinearMap.compL 𝕜 M F' N N.orthogonalProjectionOnto) ∘L
    ((ContinuousLinearMap.compL 𝕜 M F F').flip M.subtypeL)) fun _ => rfl

variable [BorelSpace E] [μ.IsAddHaarMeasure] [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F']
  [CompleteSpace F] [CompleteSpace F'] [NormedSpace ℝ G'] [IsScalarTower ℝ 𝕜 G'] [CompleteSpace G]
  [CompleteSpace G']

/-- Intertwining maps act on the graphs of the closed operators. -/
theorem Intertwines.mem_graph_closedOp (h : D.Intertwines D₁ A A') (hD : D.IsLocallyBounded μ)
    (hD₁ : D₁.IsLocallyBounded μ) {u : Lp F 2 μ} {w : Lp F' 2 μ}
    (huw : (u, w) ∈ (D.closedOp μ).graph) :
    (A.compLpL 2 μ u, A'.compLpL 2 μ w) ∈ (D₁.closedOp μ).graph := by
  have hc : IsClosed ((D₁.closedOp μ).graph : Set (Lp G 2 μ × Lp G' 2 μ)) := isClosed_closedOp hD₁
  refine closedOp_induction hD (P := fun u w =>
    (A.compLpL 2 μ u, A'.compLpL 2 μ w) ∈ (D₁.closedOp μ).graph) (hc.preimage (by fun_prop))
      (fun u w φ hφ hφc h1 h2 => ?_) huw
  refine LinearPMap.le_graph_of_le (LinearPMap.le_closure _) ?_
  rw [graph_testOp]
  refine ⟨fun x => A (φ x), (A.restrictScalars ℝ).contDiff.comp hφ, hφc.comp_left (map_zero A),
    ?_, ?_⟩
  · filter_upwards [A.coeFn_compLpL u, h1] with x e1 e2
    rw [e1, e2]
  · rw [h.apply_comp (hφ.differentiable (by simp))]
    filter_upwards [A'.coeFn_compLpL w, h2] with x e1 e2
    rw [e1, e2]


theorem Intertwines.compLpL_mem_ker (h : D.Intertwines D₁ A A') (hD : D.IsLocallyBounded μ)
    (hD₁ : D₁.IsLocallyBounded μ) {u : Lp F 2 μ} (hu : u ∈ (D.closedOp μ).ker) :
    A.compLpL 2 μ u ∈ (D₁.closedOp μ).ker := by
  rw [LinearPMap.mem_ker_iff_mem_graph] at hu ⊢
  have h1 := h.mem_graph_closedOp hD hD₁ hu
  rwa [map_zero] at h1

/-- Operators which are intertwined in both directions have kernels of the same dimension. -/
theorem Intertwines.finrank_ker_eq (h : D.Intertwines D₁ A A') {B : G →L[𝕜] F} {B' : G' →L[𝕜] F'}
    (h' : D₁.Intertwines D B B') (hAB : ∀ v, A (B v) = v) (hBA : ∀ v, B (A v) = v)
    (hD : D.IsLocallyBounded μ) (hD₁ : D₁.IsLocallyBounded μ) :
    Module.finrank 𝕜 (D.closedOp μ).ker = Module.finrank 𝕜 (D₁.closedOp μ).ker :=
  LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap
    ((A.compLpL 2 μ : Lp F 2 μ →L[𝕜] Lp G 2 μ).toLinearMap.restrict
      fun _ hu => h.compLpL_mem_ker hD hD₁ hu)
    ((B.compLpL 2 μ : Lp G 2 μ →L[𝕜] Lp F 2 μ).toLinearMap.restrict
      fun _ hu => h'.compLpL_mem_ker hD₁ hD hu)
    (LinearMap.ext fun u => Subtype.ext (compLpL_compLpL_eq hAB u.1))
    (LinearMap.ext fun u => Subtype.ext (compLpL_compLpL_eq hBA u.1)))

variable {M : Submodule 𝕜 F} {N : Submodule 𝕜 F'} [CompleteSpace M] [CompleteSpace N]

/-- **Reduction by subspaces of the fibres**: if the symbol and the potential respect the
decompositions `F = M ⊕ Mᗮ` and `F' = N ⊕ Nᗮ`, then the functions with values in `M` and in `N`
reduce the closed operator. -/
theorem ReducedBy.reduces_closedOp (h : D.ReducedBy M N) (hD : D.IsLocallyBounded μ) :
    (D.closedOp μ).Reduces (M.fibrewise μ) (N.fibrewise μ) := by
  intro u w huw
  rw [Submodule.starProjection_fibrewise, Submodule.starProjection_fibrewise]
  exact h.intertwines_starProjection.mem_graph_closedOp hD hD huw

/-- The part of the closed operator on functions with values in `M` is the closed operator with the
restricted symbol and the restricted potential. -/
theorem ReducedBy.mem_graph_closedOp_compress_iff (h : D.ReducedBy M N) (hD : D.IsLocallyBounded μ)
    {f : Lp M 2 μ} {g : Lp N 2 μ} : (f, g) ∈ ((D.compress M N).closedOp μ).graph ↔
      (M.subtypeL.compLpL 2 μ f, N.subtypeL.compLpL 2 μ g) ∈ (D.closedOp μ).graph := by
  refine ⟨h.intertwines_subtypeL.mem_graph_closedOp (hD.compress M N) hD, fun h1 => ?_⟩
  have h2 := h.intertwines_orthogonalProjectionOnto.mem_graph_closedOp hD (hD.compress M N) h1
  rwa [compLpL_compLpL_eq M.orthogonalProjectionOnto_mem_subspace_eq_self,
    compLpL_compLpL_eq N.orthogonalProjectionOnto_mem_subspace_eq_self] at h2

end closed

/-! ### Functions with values in an `L²` space -/

section mapL2

variable {Y : Type*} [MeasurableSpace Y]

variable (D) (ν : Measure Y)

/-- The operator with the same symbol and the same potential as `D`, for functions with values in
`L²(Y; F)`. -/
noncomputable def mapL2 : FirstOrder 𝕜 E (Lp F 2 ν) (Lp F' 2 ν) :=
  ofSymbolAt
    { toFun := fun ξ => (D.symbolAt ξ).compLpL 2 ν
      map_add' := fun ξ η => by rw [symbolAt_add, ContinuousLinearMap.add_compLpL]
      map_smul' := fun c ξ => by
        rw [symbolAt_smul, ContinuousLinearMap.smul_compLpL, RCLike.algebraMap_eq_ofReal] }
    fun x => (D.potential x).compLpL 2 ν

theorem symbolAt_mapL2 (ξ : E →L[ℝ] ℝ) :
    (D.mapL2 ν).symbolAt ξ = (D.symbolAt ξ).compLpL 2 ν :=
  symbolAt_ofSymbolAt _ _ ξ

theorem mapL2_potential (x : E) :
    (D.mapL2 ν).potential x = (D.potential x).compLpL 2 ν := rfl

theorem formalAdjoint_mapL2 [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [CompleteSpace F]
    [CompleteSpace F'] :
    (D.mapL2 ν).formalAdjoint = D.formalAdjoint.mapL2 ν := by
  refine ext_symbolAt (fun ξ => ?_) (funext fun x => ?_)
  · rw [symbolAt_formalAdjoint, symbolAt_mapL2, symbolAt_mapL2, symbolAt_formalAdjoint,
      ContinuousLinearMap.adjoint_compLpL]
    have h := ContinuousLinearMap.smul_compLpL (μ := ν) (p := 2) (-1 : 𝕜)
      (ContinuousLinearMap.adjoint (D.symbolAt ξ))
    simpa only [neg_smul, one_smul] using h.symm
  · rw [formalAdjoint_potential, mapL2_potential, mapL2_potential, formalAdjoint_potential,
      ContinuousLinearMap.adjoint_compLpL]

variable {D} in
theorem IsLocallyBounded.mapL2 [MeasurableSpace E] {μ : Measure E} (hD : D.IsLocallyBounded μ) :
    (D.mapL2 ν).IsLocallyBounded μ :=
  hD.of_potential_eq ((ContinuousLinearMap.id 𝕜 (F →L[𝕜] F')).compLpL₂ 2 ν) fun _ => rfl

/-- The symbol of `D.mapL2` acts pointwise. -/
theorem coeFn_mapL2_symbol {T : E →L[ℝ] Lp F 2 ν}
    {T₀ : Y → E →L[ℝ] F} (h : ∀ v, T v =ᵐ[ν] fun y => T₀ y v) :
    (D.mapL2 ν).symbol T =ᵐ[ν] fun y => D.symbol (T₀ y) := by
  set b := Module.finBasis ℝ E
  rw [symbol_eq_sum _ b]
  have h1 : ∀ i, ((D.mapL2 ν).symbolAt (coordCLM b i) (T (b i)) : Lp F' 2 ν) =ᵐ[ν]
      fun y => D.symbolAt (coordCLM b i) (T₀ y (b i)) := fun i => by
    rw [symbolAt_mapL2]
    filter_upwards [(D.symbolAt (coordCLM b i)).coeFn_compLpL (T (b i)), h (b i)] with y e1 e2
    rw [e1, e2]
  filter_upwards [ae_all_iff.2 h1, Lp.coeFn_finsetSum Finset.univ
    fun i => (D.mapL2 ν).symbolAt (coordCLM b i) (T (b i))] with y e1 e2
  rw [e2, Finset.sum_apply, symbol_eq_sum _ b]
  exact Finset.sum_congr rfl fun i _ => e1 i

end mapL2

end FirstOrder
