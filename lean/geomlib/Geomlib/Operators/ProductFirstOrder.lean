/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Curry
import Geomlib.Operators.Fibrewise
import Geomlib.Operators.FirstOrderFibre
import Geomlib.Operators.Slice

/-!
# Differential operators in one group of variables

Let `D₁` and `D₂` be differential operators of first order on `E₁` and on `E₂`. Both act on
functions on `E₁ × E₂`: this is `D₁.liftFst` and `D₂.liftSnd`. In the picture where a function on
`E₁ × E₂` is a function on `E₁` with values in `L²(E₂)`, the closed operator of `D₂.liftSnd` acts
pointwise, and the closed operator of `D₁.liftFst` is a differential operator for functions with
values in the Hilbert space `L²(E₂)`.

## Main definitions

* `FirstOrder.lift`, `FirstOrder.liftFst`, `FirstOrder.liftSnd`: operators in some of the variables.

## Main statements

* `FirstOrder.mem_graph_closedOp_liftSnd_iff`: `D₂.liftSnd` acts pointwise.
* `FirstOrder.mem_graph_closedOp_liftFst_iff`: `D₁.liftFst` as an operator for functions with values
  in `L²`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace

/-! ### Unitary maps between graphs -/

namespace LinearPMap

variable {𝕜 H H' K K' : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K] [NormedAddCommGroup K']
  [InnerProductSpace 𝕜 K'] {S : H →ₗ.[𝕜] K} {T : H' →ₗ.[𝕜] K'}

/-- If two unitary maps map the graph of `S` into the graph of `T` and the graph of `S†` into the
graph of `T†`, then `S` and `T` are unitarily equivalent. -/
theorem mem_graph_iff_of_adjoint (hS : S.IsClosed) (hSd : Dense (S.domain : Set H))
    (hTd : Dense (T.domain : Set H')) (C : H ≃ₗᵢ[𝕜] H') (C' : K ≃ₗᵢ[𝕜] K')
    (h : ∀ u w, (u, w) ∈ S.graph → (C u, C' w) ∈ T.graph)
    (h' : ∀ y z, (y, z) ∈ S†.graph → (C' y, C z) ∈ T†.graph) {u : H} {w : K} :
    (C u, C' w) ∈ T.graph ↔ (u, w) ∈ S.graph := by
  refine ⟨fun h1 => ?_, h u w⟩
  have h2 : S†† = S := (adjoint_adjoint hS.isClosable hSd).trans (eq_of_eq_graph (by
    rw [← hS.isClosable.graph_closure_eq_closure_graph]
    exact _root_.IsClosed.submodule_topologicalClosure_eq hS))
  rw [← h2, mem_graph_adjoint_iff (adjoint_dense hS.isClosable hSd)]
  intro y
  have h3 := h' _ _ (S†.mem_graph y)
  rw [mem_graph_adjoint_iff hTd] at h3
  obtain ⟨x, h4, h5⟩ := (mem_graph_iff _).1 h1
  have h6 := h3 x
  rw [h4, h5, C'.inner_map_map, C.inner_map_map] at h6
  rw [← inner_conj_symm, ← h6, inner_conj_symm]

end LinearPMap

/-! ### Operators in some of the variables -/

variable {𝕜 E E₁ E₂ F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']

namespace FirstOrder

/-- The operator on `E` which arises from the operator `D` on `E₁` by an injection `A : E₁ → E` and
a projection `B : E → E₁`: it differentiates in the directions of the range of `A`, and the
potential at `x` is the potential of `D` at `B x`. -/
noncomputable def lift (D : FirstOrder 𝕜 E₁ F F') (A : E₁ →L[ℝ] E) (B : E → E₁) :
    FirstOrder 𝕜 E F F' where
  symbol := D.symbol ∘L LinearMap.mkContinuous
    { toFun := fun T : E →L[ℝ] F => T ∘L A
      map_add' := fun _ _ => ContinuousLinearMap.add_comp _ _ _
      map_smul' := fun _ _ => ContinuousLinearMap.smul_comp _ _ _ } ‖A‖
    fun T => (T.opNorm_comp_le A).trans_eq (mul_comm _ _)
  potential x := D.potential (B x)

/-- The operator `D` on `E₁`, acting in the first variable of functions on `E₁ × E₂`. -/
noncomputable def liftFst (E₂ : Type*) [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (D : FirstOrder 𝕜 E₁ F F') : FirstOrder 𝕜 (E₁ × E₂) F F' :=
  D.lift (ContinuousLinearMap.inl ℝ E₁ E₂) Prod.fst

/-- The operator `D` on `E₂`, acting in the second variable of functions on `E₁ × E₂`. -/
noncomputable def liftSnd (E₁ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (D : FirstOrder 𝕜 E₂ F F') : FirstOrder 𝕜 (E₁ × E₂) F F' :=
  D.lift (ContinuousLinearMap.inr ℝ E₁ E₂) Prod.snd

section lift

variable {D : FirstOrder 𝕜 E₁ F F'} {A : E₁ →L[ℝ] E} {B : E → E₁}

theorem lift_symbol_apply (T : E →L[ℝ] F) : (D.lift A B).symbol T = D.symbol (T ∘L A) := rfl

theorem lift_potential (x : E) : (D.lift A B).potential x = D.potential (B x) := rfl

theorem symbolAt_lift (ξ : E →L[ℝ] ℝ) : (D.lift A B).symbolAt ξ = D.symbolAt (ξ ∘L A) := rfl

theorem formalAdjoint_lift [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁] [NormedSpace ℝ F']
    [IsScalarTower ℝ 𝕜 F'] [CompleteSpace F] [CompleteSpace F'] :
    (D.lift A B).formalAdjoint = D.formalAdjoint.lift A B :=
  ext_symbolAt (fun ξ => by
    rw [symbolAt_formalAdjoint, symbolAt_lift, symbolAt_lift, symbolAt_formalAdjoint]) rfl

end lift

variable [MeasurableSpace E₁] [MeasurableSpace E₂] {μ₁ : Measure E₁} {μ₂ : Measure E₂}

theorem IsLocallyBounded.liftFst {D : FirstOrder 𝕜 E₁ F F'}
    (hD : D.IsLocallyBounded μ₁) : (D.liftFst E₂).IsLocallyBounded (μ₁.prod μ₂) := by
  refine ⟨hD.aestronglyMeasurable.comp_fst, fun K hK => ?_⟩
  obtain ⟨C, hC⟩ := hD.exists_bound _ (hK.image continuous_fst)
  exact ⟨C, fun x hx => hC x.1 ⟨x, hx, rfl⟩⟩

theorem IsLocallyBounded.liftSnd {D : FirstOrder 𝕜 E₂ F F'}
    (hD : D.IsLocallyBounded μ₂) : (D.liftSnd E₁).IsLocallyBounded (μ₁.prod μ₂) := by
  refine ⟨hD.aestronglyMeasurable.comp_snd, fun K hK => ?_⟩
  obtain ⟨C, hC⟩ := hD.exists_bound _ (hK.image continuous_snd)
  exact ⟨C, fun x hx => hC x.2 ⟨x, hx, rfl⟩⟩

omit [MeasurableSpace E₁] [MeasurableSpace E₂] in
theorem liftSnd_apply {D : FirstOrder 𝕜 E₂ F F'} {φ : E₁ × E₂ → F} (hφ : ContDiff ℝ 1 φ) (x : E₁)
    (y : E₂) : (D.liftSnd E₁).apply φ (x, y) = D.apply (fun y => φ (x, y)) y := by
  rw [apply_apply, apply_apply, (hasFDerivAt_section_right hφ x y).fderiv]
  rfl

omit [MeasurableSpace E₁] [MeasurableSpace E₂] in
theorem liftFst_apply {D : FirstOrder 𝕜 E₁ F F'} {φ : E₁ × E₂ → F} (hφ : ContDiff ℝ 1 φ) (x : E₁)
    (y : E₂) : (D.liftFst E₂).apply φ (x, y) = D.apply (fun x => φ (x, y)) x := by
  rw [apply_apply, apply_apply, (hasFDerivAt_section hφ x y).fderiv]
  rfl

omit [MeasurableSpace E₁] in
theorem coeFn_mapL2_apply_slice [FiniteDimensional ℝ E₁] [BorelSpace E₂]
    [IsFiniteMeasureOnCompacts μ₂] (D : FirstOrder 𝕜 E₁ F F') {φ : E₁ × E₂ → F}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (x : E₁) :
    (D.mapL2 μ₂).apply (slice μ₂ φ) x =ᵐ[μ₂] fun y => (D.liftFst E₂).apply φ (x, y) := by
  have h1 := coeFn_mapL2_symbol D μ₂ (T := fderiv ℝ (slice μ₂ φ) x)
    (T₀ := fun y => fderiv ℝ φ (x, y) ∘L ContinuousLinearMap.inl ℝ E₁ E₂)
    (coeFn_fderiv_slice hφ hc x)
  filter_upwards [h1, (D.potential x).coeFn_compLpL (slice μ₂ φ x),
    coeFn_slice (ν := μ₂) hφ.continuous hc x, Lp.coeFn_add
      ((D.mapL2 μ₂).symbol (fderiv ℝ (slice μ₂ φ) x)) ((D.potential x).compLpL 2 μ₂ (slice μ₂ φ x))]
    with y e1 e2 e3 e4
  rw [apply_apply, mapL2_potential, e4, Pi.add_apply, e1, e2, e3]
  rfl

/-! ### The operator in the second variable acts pointwise -/

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] [BorelSpace E₁] [BorelSpace E₂]
  [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure]
  [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [CompleteSpace F] [CompleteSpace F']

private theorem mem_graph_fibrewise_of_mem {D : FirstOrder 𝕜 E₂ F F'} (hD : D.IsLocallyBounded μ₂)
    {u : Lp F 2 (μ₁.prod μ₂)} {w : Lp F' 2 (μ₁.prod μ₂)}
    (h : (u, w) ∈ ((D.liftSnd E₁).closedOp (μ₁.prod μ₂)).graph) :
    (Lp.curry 𝕜 F μ₁ μ₂ u, Lp.curry 𝕜 F' μ₁ μ₂ w) ∈ ((D.closedOp μ₂).fibrewise μ₁).graph := by
  have := FiniteDimensional.proper_real E₁
  have := FiniteDimensional.proper_real E₂
  have hc : IsClosed (((D.closedOp μ₂).fibrewise μ₁).graph :
      Set (Lp (Lp F 2 μ₂) 2 μ₁ × Lp (Lp F' 2 μ₂) 2 μ₁)) := (isClosed_closedOp hD).fibrewise
  refine closedOp_induction (D := D.liftSnd E₁) hD.liftSnd (P := fun u w =>
    (Lp.curry 𝕜 F μ₁ μ₂ u, Lp.curry 𝕜 F' μ₁ μ₂ w) ∈ ((D.closedOp μ₂).fibrewise μ₁).graph)
      (hc.preimage (by fun_prop)) (fun u w φ hφ hφc h1 h2 => ?_) h
  rw [LinearPMap.mem_graph_fibrewise_iff]
  filter_upwards [Lp.coeFn_curry_of_ae_eq (𝕜 := 𝕜) h1, Lp.coeFn_curry_of_ae_eq (𝕜 := 𝕜) h2]
    with x e1 e2
  refine LinearPMap.le_graph_of_le (LinearPMap.le_closure _) ?_
  rw [graph_testOp]
  refine ⟨fun y => φ (x, y), hφ.comp (contDiff_prodMk_right x),
    HasCompactSupport.intro (hφc.image continuous_snd) fun y hy => ?_, e1, ?_⟩
  · by_contra h
    exact hy ⟨(x, y), subset_tsupport φ h, rfl⟩
  · filter_upwards [e2] with y e3
    rw [e3, liftSnd_apply (hφ.of_le (by simp))]

/-- **An operator in the second variable** acts pointwise: under `L²(E₁ × E₂) = L²(E₁; L²(E₂))` the
closed operator of `D.liftSnd` is the closed operator of `D`, applied to `u (x, ·)` for almost
every `x`. -/
theorem mem_graph_closedOp_liftSnd_iff {D : FirstOrder 𝕜 E₂ F F'} (hD : D.IsLocallyBounded μ₂)
    {u : Lp F 2 (μ₁.prod μ₂)} {w : Lp F' 2 (μ₁.prod μ₂)} :
    (Lp.curry 𝕜 F μ₁ μ₂ u, Lp.curry 𝕜 F' μ₁ μ₂ w) ∈ ((D.closedOp μ₂).fibrewise μ₁).graph ↔
      (u, w) ∈ ((D.liftSnd E₁).closedOp (μ₁.prod μ₂)).graph := by
  have := FiniteDimensional.proper_real E₁
  have := FiniteDimensional.proper_real E₂
  have h1 : (D.closedOp μ₂).IsClosed := isClosed_closedOp hD
  have h2 : Dense ((D.closedOp μ₂).domain : Set (Lp F 2 μ₂)) := dense_domain_closedOp hD
  have hD' : (D.liftSnd E₁).IsLocallyBounded (μ₁.prod μ₂) := hD.liftSnd
  have h3 : ((D.liftSnd E₁).closedOp (μ₁.prod μ₂)).IsClosed := isClosed_closedOp hD'
  have h4 : Dense (((D.liftSnd E₁).closedOp (μ₁.prod μ₂)).domain : Set (Lp F 2 (μ₁.prod μ₂))) :=
    dense_domain_closedOp hD'
  have h5 : Dense (((D.closedOp μ₂).fibrewise μ₁).domain : Set (Lp (Lp F 2 μ₂) 2 μ₁)) :=
    LinearPMap.dense_domain_fibrewise h1 h2
  have h6 : ((D.liftSnd E₁).closedOp (μ₁.prod μ₂)).adjoint =
      (D.formalAdjoint.liftSnd E₁).closedOp (μ₁.prod μ₂) :=
    (adjoint_closedOp hD').trans (congrArg (closedOp · _) formalAdjoint_lift)
  have h7 : ((D.closedOp μ₂).fibrewise μ₁).adjoint = (D.formalAdjoint.closedOp μ₂).fibrewise μ₁ :=
    (LinearPMap.adjoint_fibrewise h1 h2).trans (congrArg (·.fibrewise μ₁) (adjoint_closedOp hD))
  refine LinearPMap.mem_graph_iff_of_adjoint h3 h4 h5 (Lp.curry 𝕜 F μ₁ μ₂) (Lp.curry 𝕜 F' μ₁ μ₂)
    (fun u w h => mem_graph_fibrewise_of_mem hD h) fun y z h => ?_
  rw [h6] at h
  rw [h7]
  exact mem_graph_fibrewise_of_mem hD.formalAdjoint h

/-! ### The operator in the first variable -/

private theorem mem_graph_mapL2_of_mem {D : FirstOrder 𝕜 E₁ F F'} (hD : D.IsLocallyBounded μ₁)
    {u : Lp F 2 (μ₁.prod μ₂)} {w : Lp F' 2 (μ₁.prod μ₂)}
    (h : (u, w) ∈ ((D.liftFst E₂).closedOp (μ₁.prod μ₂)).graph) :
    (Lp.curry 𝕜 F μ₁ μ₂ u, Lp.curry 𝕜 F' μ₁ μ₂ w) ∈ ((D.mapL2 μ₂).closedOp μ₁).graph := by
  have := FiniteDimensional.proper_real E₁
  have := FiniteDimensional.proper_real E₂
  have hD₁ : (D.mapL2 μ₂).IsLocallyBounded μ₁ := hD.mapL2 μ₂
  have hc : IsClosed (((D.mapL2 μ₂).closedOp μ₁).graph :
      Set (Lp (Lp F 2 μ₂) 2 μ₁ × Lp (Lp F' 2 μ₂) 2 μ₁)) := isClosed_closedOp hD₁
  refine closedOp_induction (D := D.liftFst E₂) hD.liftFst (P := fun u w =>
    (Lp.curry 𝕜 F μ₁ μ₂ u, Lp.curry 𝕜 F' μ₁ μ₂ w) ∈ ((D.mapL2 μ₂).closedOp μ₁).graph)
      (hc.preimage (by fun_prop)) (fun u w φ hφ hφc h1 h2 => ?_) h
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  refine mem_graph_closedOp_of_hasWeakFDeriv hD₁
    (HasWeakFDeriv.of_contDiff (contDiff_slice (ν := μ₂) hφ1 hφc)) ?_ ?_
  · filter_upwards [Lp.coeFn_curry_of_ae_eq (𝕜 := 𝕜) h1] with x e1
    exact Lp.ext (e1.trans (coeFn_slice hφ.continuous hφc x).symm)
  · filter_upwards [Lp.coeFn_curry_of_ae_eq (𝕜 := 𝕜) h2] with x e1
    exact Lp.ext (e1.trans (coeFn_mapL2_apply_slice D hφ1 hφc x).symm)

/-- **An operator in the first variable** is an operator of first order for functions with values in
the Hilbert space `L²(E₂)`: under `L²(E₁ × E₂) = L²(E₁; L²(E₂))` the closed operator of `D.liftFst`
is the closed operator of `D.mapL2`. -/
theorem mem_graph_closedOp_liftFst_iff {D : FirstOrder 𝕜 E₁ F F'} (hD : D.IsLocallyBounded μ₁)
    {u : Lp F 2 (μ₁.prod μ₂)} {w : Lp F' 2 (μ₁.prod μ₂)} :
    (Lp.curry 𝕜 F μ₁ μ₂ u, Lp.curry 𝕜 F' μ₁ μ₂ w) ∈ ((D.mapL2 μ₂).closedOp μ₁).graph ↔
      (u, w) ∈ ((D.liftFst E₂).closedOp (μ₁.prod μ₂)).graph := by
  have := FiniteDimensional.proper_real E₁
  have := FiniteDimensional.proper_real E₂
  have hD₁ : (D.mapL2 μ₂).IsLocallyBounded μ₁ := hD.mapL2 μ₂
  have hD' : (D.liftFst E₂).IsLocallyBounded (μ₁.prod μ₂) := hD.liftFst
  have h3 : ((D.liftFst E₂).closedOp (μ₁.prod μ₂)).IsClosed := isClosed_closedOp hD'
  have h4 : Dense (((D.liftFst E₂).closedOp (μ₁.prod μ₂)).domain : Set (Lp F 2 (μ₁.prod μ₂))) :=
    dense_domain_closedOp hD'
  have h5 : Dense (((D.mapL2 μ₂).closedOp μ₁).domain : Set (Lp (Lp F 2 μ₂) 2 μ₁)) :=
    dense_domain_closedOp hD₁
  have h6 : ((D.liftFst E₂).closedOp (μ₁.prod μ₂)).adjoint =
      (D.formalAdjoint.liftFst E₂).closedOp (μ₁.prod μ₂) :=
    (adjoint_closedOp hD').trans (congrArg (closedOp · _) formalAdjoint_lift)
  have h7 : ((D.mapL2 μ₂).closedOp μ₁).adjoint = (D.formalAdjoint.mapL2 μ₂).closedOp μ₁ :=
    (adjoint_closedOp hD₁).trans (congrArg (closedOp · _) (formalAdjoint_mapL2 D μ₂))
  refine LinearPMap.mem_graph_iff_of_adjoint h3 h4 h5 (Lp.curry 𝕜 F μ₁ μ₂) (Lp.curry 𝕜 F' μ₁ μ₂)
    (fun u w h => mem_graph_mapL2_of_mem hD h) fun y z h => ?_
  rw [h6] at h
  rw [h7]
  exact mem_graph_mapL2_of_mem hD.formalAdjoint h

end FirstOrder
