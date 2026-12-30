/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.FirstOrderSum
import Geomlib.Operators.ProductFirstOrder

/-!
# The effective operator on the ground states in one group of variables

Let `D = D₁ + D₂` on `E₁ × E₂`, where `D₁` acts in the first and `D₂` in the second variable, and
suppose that the two anticommute, so that `‖D φ‖² = ‖D₁ φ‖² + ‖D₂ φ‖²`. Let `D₂` have the spectral
gap `δ` as an operator in `L²(E₂)`, and let the symbol and the potential of `D₁` map the kernel of
`D₂` into the kernel of the adjoint, and respect the orthogonal complements. Then the functions `u`
such that `u (x, ·)` belongs to the kernel of `D₂` for almost every `x` reduce the operator `D`. On
these functions `D` is an operator of first order on `E₁`, for functions with values in the kernel
of `D₂`: the effective operator. On the complement `D` is bounded below by `δ`. In particular the
kernel of `D` is the kernel of the effective operator.

## Main definitions

* `MeasureTheory.Lp.fibres`: the functions `u` on a product such that `u (x, ·) ∈ M` for almost
  every `x`.
* `MeasureTheory.Lp.ofFibre`: the isometry from `L²(E₁; M)` onto this space.

The effective operator is the compression `(D₁.mapL2 μ₂).compress M N`, for the kernels `M` and `N`
of `D₂` and of its adjoint.

## Main statements

* `FirstOrder.reducedBy_ker`, `FirstOrder.reducedBy_ker_of_intertwines`: the hypothesis on `D₁`
  follows from anticommutation relations.
* `FirstOrder.reduces_fibres`, `FirstOrder.norm_sub_starProjection_fibres_le`.
* `FirstOrder.ofFibre_mem_graph_iff`: the part of `D` is the effective operator.
* `FirstOrder.ker_closedOp_add_eq`: the kernel.

Examples are in `Geomlib.Operators.ProductExample` and `Geomlib.Operators.AnticommutingExample`.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace

/-! ### Functions with values in a subspace of `L²` -/

namespace MeasureTheory.Lp

variable {X Y 𝕜 F : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SigmaFinite μ] [SigmaFinite ν] [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F]

variable (μ) in
/-- The functions `u` on the product such that `u (x, ·)` belongs to `M` for almost every `x`. -/
noncomputable def fibres (M : Submodule 𝕜 (Lp F 2 ν)) : Submodule 𝕜 (Lp F 2 (μ.prod ν)) :=
  (M.fibrewise μ).comap (curry 𝕜 F μ ν).toLinearEquiv.toLinearMap

variable {M : Submodule 𝕜 (Lp F 2 ν)}

theorem mem_fibres_iff {u : Lp F 2 (μ.prod ν)} :
    u ∈ fibres μ M ↔ curry 𝕜 F μ ν u ∈ M.fibrewise μ := Iff.rfl

theorem mem_fibres_iff_ae {u : Lp F 2 (μ.prod ν)} :
    u ∈ fibres μ M ↔ ∀ᵐ x ∂μ, curry 𝕜 F μ ν u x ∈ M := Iff.rfl

variable [CompleteSpace M]

instance : CompleteSpace (fibres μ M) := by
  have h2 : IsClosed (M.fibrewise μ : Set (Lp (Lp F 2 ν) 2 μ)) := Submodule.isClosed_fibrewise
  have h3 : IsClosed (fibres μ M : Set (Lp F 2 (μ.prod ν))) :=
    h2.preimage (curry 𝕜 F μ ν).continuous
  exact h3.completeSpace_coe

theorem curry_starProjection_fibres (u : Lp F 2 (μ.prod ν)) :
    curry 𝕜 F μ ν ((fibres μ M).starProjection u) =
      (M.fibrewise μ).starProjection (curry 𝕜 F μ ν u) := by
  have h0 : curry 𝕜 F μ ν ((fibres μ M).starProjection u) ∈ M.fibrewise μ :=
    (fibres μ M).starProjection_apply_mem u
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero h0 fun w hw => ?_).symm
  have h1 : (curry 𝕜 F μ ν).symm w ∈ fibres μ M := by
    rwa [mem_fibres_iff, LinearIsometryEquiv.apply_symm_apply]
  rw [← map_sub, ← (curry 𝕜 F μ ν).apply_symm_apply w, LinearIsometryEquiv.inner_map_map]
  exact Submodule.inner_left_of_mem_orthogonal h1 (Submodule.sub_starProjection_mem_orthogonal u)

variable (μ M) in
/-- The functions with values in `M` as functions on the product. -/
noncomputable def ofFibre : Lp M 2 μ →ₗᵢ[𝕜] Lp F 2 (μ.prod ν) where
  toLinearMap := (curry 𝕜 F μ ν).symm.toLinearEquiv.toLinearMap ∘ₗ
    (M.subtypeL.compLpL 2 μ : Lp M 2 μ →L[𝕜] Lp (Lp F 2 ν) 2 μ).toLinearMap
  norm_map' f := by
    change ‖(curry 𝕜 F μ ν).symm (M.subtypeL.compLpL 2 μ f)‖ = ‖f‖
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.norm_compLp_of_isometry M.subtypeₗᵢ.isometry f

omit [CompleteSpace M] in
theorem curry_ofFibre (f : Lp M 2 μ) :
    curry 𝕜 F μ ν (ofFibre μ M f) = M.subtypeL.compLpL 2 μ f :=
  (curry 𝕜 F μ ν).apply_symm_apply _

omit [CompleteSpace M] in
theorem ofFibre_mem_fibres (f : Lp M 2 μ) : ofFibre μ M f ∈ fibres μ M := by
  rw [mem_fibres_iff, curry_ofFibre]
  filter_upwards [M.subtypeL.coeFn_compLpL f] with x hx
  rw [hx]
  exact (f x).2

theorem exists_ofFibre_eq {u : Lp F 2 (μ.prod ν)} (hu : u ∈ fibres μ M) :
    ∃ f, ofFibre μ M f = u := by
  refine ⟨M.orthogonalProjectionOnto.compLpL 2 μ (curry 𝕜 F μ ν u), ?_⟩
  refine (curry 𝕜 F μ ν).injective ?_
  rw [curry_ofFibre]
  refine Lp.ext ?_
  filter_upwards [M.subtypeL.coeFn_compLpL (M.orthogonalProjectionOnto.compLpL 2 μ
    (curry 𝕜 F μ ν u)), M.orthogonalProjectionOnto.coeFn_compLpL (curry 𝕜 F μ ν u),
    mem_fibres_iff_ae.1 hu] with x h1 h2 h3
  rw [h1, h2]
  exact Submodule.starProjection_eq_self_iff.2 h3

end MeasureTheory.Lp

/-! ### The effective operator -/

namespace FirstOrder

variable {𝕜 E₁ E₂ F F' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F']
  [CompleteSpace F] [CompleteSpace F'] [MeasurableSpace E₁] [MeasurableSpace E₂]
  {μ₁ : Measure E₁} {μ₂ : Measure E₂} [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
  [BorelSpace E₁] [BorelSpace E₂] [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure]
  {D₁ : FirstOrder 𝕜 E₁ F F'} {D₂ : FirstOrder 𝕜 E₂ F F'}

omit [MeasurableSpace E₁] [BorelSpace E₁] in
/-- **A criterion for the reduction by the kernel of `D₂`.** Let `a` be the symbol of `D₁` at a
covector or the potential of `D₁` at a point. If there are bounded maps `b` and `b'` with
`D₂* a = b D₂` and `D₂ a* = b' D₂*`, then `a` maps the kernel of `D₂` in `L²` to the kernel of the
adjoint, and `a*` maps this kernel to the kernel of `D₂`, so that `a` respects the orthogonal
complements. -/
theorem reducedBy_ker_of_intertwines (hD₂ : D₂.IsLocallyBounded μ₂)
    (h1 : ∀ ξ, ∃ b, D₂.Intertwines D₂.formalAdjoint (D₁.symbolAt ξ) b)
    (h2 : ∀ ξ, ∃ b, D₂.formalAdjoint.Intertwines D₂ (D₁.symbolAt ξ).adjoint b)
    (h3 : ∀ x, ∃ b, D₂.Intertwines D₂.formalAdjoint (D₁.potential x) b)
    (h4 : ∀ x, ∃ b, D₂.formalAdjoint.Intertwines D₂ (D₁.potential x).adjoint b) :
    (D₁.mapL2 μ₂).ReducedBy (D₂.closedOp μ₂).ker (D₂.formalAdjoint.closedOp μ₂).ker := by
  refine .of_formalAdjoint (fun ξ v hv => ?_) (fun x v hv => ?_) (fun ξ v hv => ?_) fun x v hv => ?_
  · obtain ⟨b, h⟩ := h1 ξ
    rw [symbolAt_mapL2]
    exact h.compLpL_mem_ker hD₂ hD₂.formalAdjoint hv
  · obtain ⟨b, h⟩ := h3 x
    exact h.compLpL_mem_ker hD₂ hD₂.formalAdjoint hv
  · obtain ⟨b, h⟩ := h2 ξ
    rw [symbolAt_formalAdjoint, symbolAt_mapL2, ContinuousLinearMap.adjoint_compLpL]
    exact neg_mem (h.compLpL_mem_ker hD₂.formalAdjoint hD₂ hv)
  · obtain ⟨b, h⟩ := h4 x
    rw [formalAdjoint_potential, mapL2_potential, ContinuousLinearMap.adjoint_compLpL]
    exact h.compLpL_mem_ker hD₂.formalAdjoint hD₂ hv

omit [MeasurableSpace E₁] [BorelSpace E₁] in
/-- **Anticommutation relations.** Let `D₁` and `D₂` anticommute, `D₁* D₂ + D₂* D₁ = 0` and
`D₁ D₂* + D₂ D₁* = 0`. The symbol of the formal adjoint of `D₁` is `-σ*`, so the parts of order one
of `D₁` give `D₂* σ = σ* D₂` and `D₂ σ* = σ D₂*` for every symbol `σ` of `D₁`, and the part of order
zero gives `D₂* V = -V* D₂` and `D₂ V* = -V D₂*` for the potential `V` of `D₁` at every point. Under
these relations the kernels of `D₂` and of its adjoint reduce the symbols and the potentials of
`D₁`. -/
theorem reducedBy_ker (hD₂ : D₂.IsLocallyBounded μ₂)
    (h1 : ∀ ξ, D₂.Intertwines D₂.formalAdjoint (D₁.symbolAt ξ) (D₁.symbolAt ξ).adjoint)
    (h2 : ∀ ξ, D₂.formalAdjoint.Intertwines D₂ (D₁.symbolAt ξ).adjoint (D₁.symbolAt ξ))
    (h3 : ∀ x, D₂.Intertwines D₂.formalAdjoint (D₁.potential x) (-(D₁.potential x).adjoint))
    (h4 : ∀ x, D₂.formalAdjoint.Intertwines D₂ (D₁.potential x).adjoint (-(D₁.potential x))) :
    (D₁.mapL2 μ₂).ReducedBy (D₂.closedOp μ₂).ker (D₂.formalAdjoint.closedOp μ₂).ker :=
  reducedBy_ker_of_intertwines hD₂ (fun ξ => ⟨_, h1 ξ⟩) (fun ξ => ⟨_, h2 ξ⟩) (fun x => ⟨_, h3 x⟩)
    fun x => ⟨_, h4 x⟩

/-- The values of `D₂` are orthogonal to the kernel of the adjoint. -/
private theorem starProjection_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {N : Submodule 𝕜 (Lp F' 2 μ₂)} [CompleteSpace N] (hD₂ : D₂.IsLocallyBounded μ₂)
    (hN : N ≤ (D₂.formalAdjoint.closedOp μ₂).ker) {u : Lp (Lp F 2 μ₂) 2 μ}
    {w : Lp (Lp F' 2 μ₂) 2 μ} (h : (u, w) ∈ ((D₂.closedOp μ₂).fibrewise μ).graph) :
    (N.fibrewise μ).starProjection w = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_fibrewise]
  refine (LinearPMap.mem_graph_fibrewise_iff.1 h).mono fun x hx n hn => ?_
  have h1 := inner_eq_inner_of_mem_graph hD₂ hx (LinearPMap.mem_ker_iff_mem_graph.1 (hN hn))
  rw [← inner_conj_symm, h1, inner_zero_right, map_zero]

/-- The two parts of the operator, in terms of functions with values in `L²(E₂)`. -/
theorem mem_graph_closedOp_add_iff_curry (hD₁ : D₁.IsLocallyBounded μ₁)
    (hD₂ : D₂.IsLocallyBounded μ₂)
    (h : IsOrthogonal (D₁.liftFst E₂) (D₂.liftSnd E₁) (μ₁.prod μ₂)) {u : Lp F 2 (μ₁.prod μ₂)}
    {w : Lp F' 2 (μ₁.prod μ₂)} :
    (u, w) ∈ ((D₁.liftFst E₂ + D₂.liftSnd E₁).closedOp (μ₁.prod μ₂)).graph ↔
      ∃ w₁ w₂ : Lp F' 2 (μ₁.prod μ₂),
        (Lp.curry 𝕜 F μ₁ μ₂ u, Lp.curry 𝕜 F' μ₁ μ₂ w₁) ∈ ((D₁.mapL2 μ₂).closedOp μ₁).graph ∧
        (Lp.curry 𝕜 F μ₁ μ₂ u, Lp.curry 𝕜 F' μ₁ μ₂ w₂) ∈ ((D₂.closedOp μ₂).fibrewise μ₁).graph ∧
        w = w₁ + w₂ ∧ ‖w‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 := by
  have := FiniteDimensional.proper_real E₁
  have := FiniteDimensional.proper_real E₂
  rw [mem_graph_closedOp_add_iff hD₁.liftFst hD₂.liftSnd h]
  simp only [mem_graph_closedOp_liftFst_iff hD₁, mem_graph_closedOp_liftSnd_iff hD₂]

variable {M : Submodule 𝕜 (Lp F 2 μ₂)} {N : Submodule 𝕜 (Lp F' 2 μ₂)} [CompleteSpace M]
  [CompleteSpace N]

/-- **Reduction to the ground states** in the second variable: the functions `u` with
`u (x, ·) ∈ M` for almost every `x`, for a subspace `M` of the kernel of `D₂`, reduce the operator
`D₁ + D₂`. -/
theorem reduces_fibres (hD₁ : D₁.IsLocallyBounded μ₁) (hD₂ : D₂.IsLocallyBounded μ₂)
    (h : IsOrthogonal (D₁.liftFst E₂) (D₂.liftSnd E₁) (μ₁.prod μ₂))
    (hM : M ≤ (D₂.closedOp μ₂).ker) (hN : N ≤ (D₂.formalAdjoint.closedOp μ₂).ker)
    (hr : (D₁.mapL2 μ₂).ReducedBy M N) :
    ((D₁.liftFst E₂ + D₂.liftSnd E₁).closedOp (μ₁.prod μ₂)).Reduces (Lp.fibres μ₁ M)
      (Lp.fibres μ₁ N) := by
  intro u w huw
  obtain ⟨w₁, w₂, h1, h2, rfl, -⟩ := (mem_graph_closedOp_add_iff_curry hD₁ hD₂ h).1 huw
  have h3 := hr.reduces_closedOp (hD₁.mapL2 μ₂) h1
  have h4 := starProjection_eq_zero hD₂ hN h2
  rw [← Lp.curry_starProjection_fibres, ← Lp.curry_starProjection_fibres] at h3
  rw [← Lp.curry_starProjection_fibres, LinearIsometryEquiv.map_eq_zero_iff] at h4
  have := FiniteDimensional.proper_real E₁
  have := FiniteDimensional.proper_real E₂
  rw [map_add, h4]
  refine add_mem_graph_closedOp hD₁.liftFst hD₂.liftSnd
    ((mem_graph_closedOp_liftFst_iff hD₁).1 h3) ((mem_graph_closedOp_liftSnd_iff hD₂).1 ?_)
  rw [map_zero, ← LinearPMap.mem_ker_iff_mem_graph, LinearPMap.ker_fibrewise]
  exact Submodule.fibrewise_mono hM ((Lp.fibres μ₁ M).starProjection_apply_mem u)

/-- **The spectral gap on the complement**: if `D₂` has the gap `δ`, then `D₁ + D₂` is bounded below
by `δ` on the functions which are orthogonal to the ground states of `D₂`. -/
theorem norm_sub_starProjection_fibres_le (hD₁ : D₁.IsLocallyBounded μ₁)
    (hD₂ : D₂.IsLocallyBounded μ₂)
    (h : IsOrthogonal (D₁.liftFst E₂) (D₂.liftSnd E₁) (μ₁.prod μ₂))
    (hM : M = (D₂.closedOp μ₂).ker) (hN : N ≤ (D₂.formalAdjoint.closedOp μ₂).ker)
    (hr : (D₁.mapL2 μ₂).ReducedBy M N) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ v : (D₂.closedOp μ₂).domain, (v : Lp F 2 μ₂) ∈ Mᗮ →
      δ * ‖(v : Lp F 2 μ₂)‖ ≤ ‖D₂.closedOp μ₂ v‖) {u : Lp F 2 (μ₁.prod μ₂)}
    {w : Lp F' 2 (μ₁.prod μ₂)}
    (huw : (u, w) ∈ ((D₁.liftFst E₂ + D₂.liftSnd E₁).closedOp (μ₁.prod μ₂)).graph) :
    δ * ‖u - (Lp.fibres μ₁ M).starProjection u‖ ≤ ‖w - (Lp.fibres μ₁ N).starProjection w‖ := by
  have h1 := reduces_fibres hD₁ hD₂ h hM.le hN hr
  have h2 : (u - (Lp.fibres μ₁ M).starProjection u, w - (Lp.fibres μ₁ N).starProjection w) ∈
      ((D₁.liftFst E₂ + D₂.liftSnd E₁).closedOp (μ₁.prod μ₂)).graph :=
    Submodule.sub_mem _ huw (h1 huw)
  set v := u - (Lp.fibres μ₁ M).starProjection u with hv
  obtain ⟨w₁, w₂, -, h3, -, h4⟩ := (mem_graph_closedOp_add_iff_curry hD₁ hD₂ h).1 h2
  have h5 : ‖w₂‖ ≤ ‖w - (Lp.fibres μ₁ N).starProjection w‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖w₂‖ ^ 2 ≤ ‖(w - (Lp.fibres μ₁ N).starProjection w)‖ ^ 2
    rw [h4]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine le_trans ?_ h5
  have h6 : (M.fibrewise μ₁).starProjection (Lp.curry 𝕜 F μ₁ μ₂ v) = 0 := by
    rw [← Lp.curry_starProjection_fibres, LinearIsometryEquiv.map_eq_zero_iff,
      Submodule.starProjection_apply_eq_zero_iff]
    exact Submodule.sub_starProjection_mem_orthogonal u
  obtain ⟨z, h7, h8⟩ := (LinearPMap.mem_graph_iff _).1 h3
  dsimp only at h7 h8
  subst hM
  have h9 := LinearPMap.norm_sub_starProjection_ker_fibrewise_le hδ hgap z
  rw [h7, h8, h6, sub_zero, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h9
  exact h9

/-- **The effective operator**: on the functions with values in a subspace `M` of the kernel of `D₂`
the operator `D₁ + D₂` is the operator of first order on `E₁` with the symbol and the potential of
`D₁`, restricted to `M`. -/
theorem ofFibre_mem_graph_iff (hD₁ : D₁.IsLocallyBounded μ₁) (hD₂ : D₂.IsLocallyBounded μ₂)
    (h : IsOrthogonal (D₁.liftFst E₂) (D₂.liftSnd E₁) (μ₁.prod μ₂))
    (hM : M ≤ (D₂.closedOp μ₂).ker) (hr : (D₁.mapL2 μ₂).ReducedBy M N) {f : Lp M 2 μ₁}
    {g : Lp N 2 μ₁} : (Lp.ofFibre μ₁ M f, Lp.ofFibre μ₁ N g) ∈
        ((D₁.liftFst E₂ + D₂.liftSnd E₁).closedOp (μ₁.prod μ₂)).graph ↔
      (f, g) ∈ (((D₁.mapL2 μ₂).compress M N).closedOp μ₁).graph := by
  have h0 : (Lp.curry 𝕜 F μ₁ μ₂ (Lp.ofFibre μ₁ M f), (0 : Lp (Lp F' 2 μ₂) 2 μ₁)) ∈
      ((D₂.closedOp μ₂).fibrewise μ₁).graph := by
    rw [← LinearPMap.mem_ker_iff_mem_graph, LinearPMap.ker_fibrewise]
    exact Submodule.fibrewise_mono hM (Lp.ofFibre_mem_fibres f)
  rw [hr.mem_graph_closedOp_compress_iff (hD₁.mapL2 μ₂), ← Lp.curry_ofFibre, ← Lp.curry_ofFibre]
  constructor
  · intro h1
    obtain ⟨w₁, w₂, h2, h3, h4, -⟩ := (mem_graph_closedOp_add_iff_curry hD₁ hD₂ h).1 h1
    have h5 := LinearPMap.mem_graph_snd_inj _ h3 h0 rfl
    rw [LinearIsometryEquiv.map_eq_zero_iff] at h5
    rw [h4, h5, add_zero]
    exact h2
  · intro h1
    have := FiniteDimensional.proper_real E₁
    have := FiniteDimensional.proper_real E₂
    rw [← map_zero (Lp.curry 𝕜 F' μ₁ μ₂)] at h0
    have h2 := add_mem_graph_closedOp hD₁.liftFst hD₂.liftSnd
      ((mem_graph_closedOp_liftFst_iff hD₁).1 h1) ((mem_graph_closedOp_liftSnd_iff hD₂).1 h0)
    rwa [add_zero] at h2

/-- **The kernel** of `D₁ + D₂` is the kernel of the effective operator. -/
theorem ker_closedOp_add_eq (hD₁ : D₁.IsLocallyBounded μ₁) (hD₂ : D₂.IsLocallyBounded μ₂)
    (h : IsOrthogonal (D₁.liftFst E₂) (D₂.liftSnd E₁) (μ₁.prod μ₂))
    (hM : M = (D₂.closedOp μ₂).ker) (hN : N ≤ (D₂.formalAdjoint.closedOp μ₂).ker)
    (hr : (D₁.mapL2 μ₂).ReducedBy M N) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ v : (D₂.closedOp μ₂).domain, (v : Lp F 2 μ₂) ∈ Mᗮ →
      δ * ‖(v : Lp F 2 μ₂)‖ ≤ ‖D₂.closedOp μ₂ v‖) :
    ((D₁.liftFst E₂ + D₂.liftSnd E₁).closedOp (μ₁.prod μ₂)).ker =
      (((D₁.mapL2 μ₂).compress M N).closedOp μ₁).ker.map (Lp.ofFibre μ₁ M).toLinearMap := by
  ext u
  rw [LinearPMap.mem_ker_iff_mem_graph, Submodule.mem_map]
  constructor
  · intro hu
    have h1 := norm_sub_starProjection_fibres_le hD₁ hD₂ h hM hN hr hδ hgap hu
    rw [map_zero, sub_zero, norm_zero] at h1
    have h2 : u - (Lp.fibres μ₁ M).starProjection u = 0 :=
      norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hδ)
    have h3 : u ∈ Lp.fibres μ₁ M := by
      rw [sub_eq_zero.1 h2]
      exact Submodule.starProjection_apply_mem _ _
    obtain ⟨f, rfl⟩ := Lp.exists_ofFibre_eq h3
    refine ⟨f, ?_, rfl⟩
    rw [← map_zero (Lp.ofFibre μ₁ N)] at hu
    exact LinearPMap.mem_ker_iff_mem_graph.2 ((ofFibre_mem_graph_iff hD₁ hD₂ h hM.le hr).1 hu)
  · rintro ⟨f, hf, rfl⟩
    have h1 := (ofFibre_mem_graph_iff hD₁ hD₂ h hM.le hr).2 (LinearPMap.mem_ker_iff_mem_graph.1 hf)
    rwa [map_zero] at h1

/-- The dimension of the kernel of `D₁ + D₂` is that of the effective operator. -/
theorem finrank_ker_closedOp_add_eq (hD₁ : D₁.IsLocallyBounded μ₁) (hD₂ : D₂.IsLocallyBounded μ₂)
    (h : IsOrthogonal (D₁.liftFst E₂) (D₂.liftSnd E₁) (μ₁.prod μ₂))
    (hM : M = (D₂.closedOp μ₂).ker) (hN : N ≤ (D₂.formalAdjoint.closedOp μ₂).ker)
    (hr : (D₁.mapL2 μ₂).ReducedBy M N) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ v : (D₂.closedOp μ₂).domain, (v : Lp F 2 μ₂) ∈ Mᗮ →
      δ * ‖(v : Lp F 2 μ₂)‖ ≤ ‖D₂.closedOp μ₂ v‖) :
    Module.finrank 𝕜 ((D₁.liftFst E₂ + D₂.liftSnd E₁).closedOp (μ₁.prod μ₂)).ker =
      Module.finrank 𝕜 (((D₁.mapL2 μ₂).compress M N).closedOp μ₁).ker := by
  rw [ker_closedOp_add_eq hD₁ hD₂ h hM hN hr hδ hgap]
  exact (Submodule.equivMapOfInjective _ (Lp.ofFibre μ₁ M).injective _).symm.finrank_eq

end FirstOrder
