/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.ExtDeriv
import Geomlib.Manifold.L2.Local
import Geomlib.Manifold.Star.Coefficients

/-!
# `L^p` forms with values in a Hilbert space

The values of the forms in `LpForm I F n p μ` may be in a Hilbert space `F` of infinite dimension,
for example in a space of `L²` forms on a second manifold. A bounded linear map of the values acts
on `L^p`, and the weak exterior derivative can be tested with the scalar forms `⟨w, θ⟩`, `w ∈ F`.

## Main definitions

* `LpForm.mapValues T θ`: the form `T ∘ θ`, for a bounded linear map `T : F →L[𝕜] G`.
* `LpForm.slice θ w`: the scalar form `⟨w, θ⟩`, conjugate linear in `w`.

## Main results

* `LpForm.norm_mapValues_le`: `‖T ∘ θ‖ ≤ ‖T‖ ‖θ‖`.
* `LpForm.inner_mapValues_left`: the adjoint of `θ ↦ T ∘ θ` in `L²` is given by the adjoint of `T`.
* `LpForm.norm_sq_mapValues_add`: Pythagoras' theorem for maps with orthogonal ranges.
* `LpForm.slice_mapValues`: the slices of `T ∘ θ` are `⟨T† w, θ⟩`.
* `HasWeakExtDeriv.of_forall_clm`: the weak exterior derivative can be tested with a family of
  linear maps of the values that separates the points.
* `LpForm.mhasWeakExtDeriv_iff_slice`: **`d θ = η` if and only if `d ⟨w, θ⟩ = ⟨w, η⟩` for all
  `w ∈ F`.**
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ENNReal InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- **The weak exterior derivative can be tested with linear maps of the values.** The maps `T i`
must separate the points of `F`; their number is arbitrary. -/
theorem HasWeakExtDeriv.of_forall_clm {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {n : ℕ} {U : Set E} {ω : E → E [⋀^Fin n]→L[ℝ] F} {η : E → E [⋀^Fin (n + 1)]→L[ℝ] F}
    {μ : Measure E} [μ.IsAddHaarMeasure] (hU : IsOpen U) (hω : LocallyIntegrableOn ω U μ)
    (hη : LocallyIntegrableOn η U μ) {ι : Type*} {T : ι → F →L[ℝ] G}
    (hT : ∀ y, (∀ i, T i y = 0) → y = 0)
    (h : ∀ i, HasWeakExtDeriv U (fun x => (T i).compContinuousAlternatingMap (ω x))
      (fun x => (T i).compContinuousAlternatingMap (η x)) μ) : HasWeakExtDeriv U ω η μ := by
  refine ⟨hU, hω, hη, fun φ hφ => ?_⟩
  let A := fun i => ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin (n + 1)) (T i)
  have h1 (i : ι) : A i (∫ x, φ x • η x ∂μ + ∫ x, oneWedge (fderiv ℝ φ x) (ω x) ∂μ) = 0 := by
    rw [map_add, ← ContinuousLinearMap.integral_comp_comm _ (integrable_smul hη hφ),
      ← ContinuousLinearMap.integral_comp_comm _ (integrable_oneWedge hω hφ),
      ← eq_neg_iff_add_eq_zero]
    refine Eq.trans ?_ (((h i).integral_smul_eq φ hφ).trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ext v
      simp [A]
    · congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ext v
      simp [A, ContinuousAlternatingMap.oneWedge_apply]
  rw [eq_neg_iff_add_eq_zero]
  ext v
  exact hT _ fun i => congrArg (fun α : E [⋀^Fin (n + 1)]→L[ℝ] G => α v) (h1 i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [BorelSpace M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F G G' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G] [NormedAddCommGroup G'] [InnerProductSpace ℝ G'] {n : ℕ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {μ : Measure M} {O : Set M} {𝕜 : Type*} [RCLike 𝕜]

namespace LpForm

section map

variable [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G]
  [NormedSpace 𝕜 G'] [IsScalarTower ℝ 𝕜 G']

private theorem eLpNorm_clm_comp_le (T : F →L[ℝ] G) (θ : LpForm I F n p μ) :
    ‖(θ.memLpForm.clm_comp T).toLp‖ ≤ ‖T‖ * ‖θ‖ := by
  rw [norm_toLp, norm_def, ← ENNReal.toReal_ofReal (norm_nonneg T), ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    θ.memLpForm.memLp_formNorm.eLpNorm_ne_top) ?_
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (θ.memLpForm.clm_comp T).memLp_formNorm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_) p
  simpa [abs_of_nonneg (formNorm_nonneg _)] using formNorm_clm_comp_le T (θ x)

/-- **The form `T ∘ θ`**: a bounded linear map of the values acts on `L^p`. -/
noncomputable def mapValues (T : F →L[𝕜] G) : LpForm I F n p μ →L[𝕜] LpForm I G n p μ :=
  LinearMap.mkContinuous
    { toFun := fun θ => (θ.memLpForm.clm_comp (T.restrictScalars ℝ)).toLp
      map_add' := fun θ θ' => by
        rw [← toLp_add, MemLpForm.toLp_eq_toLp_iff]
        filter_upwards [coeFn_add θ θ'] with x hx
        rw [hx]
        ext v
        simp
      map_smul' := fun c θ => by
        rw [RingHom.id_apply, ← toLp_const_smul, MemLpForm.toLp_eq_toLp_iff]
        filter_upwards [coeFn_smul c θ] with x hx
        rw [hx]
        ext v
        simp } ‖T‖ fun θ => eLpNorm_clm_comp_le (T.restrictScalars ℝ) θ

theorem coeFn_mapValues (T : F →L[𝕜] G) (θ : LpForm I F n p μ) : ∀ᵐ x ∂μ,
    mapValues T θ x = (T.restrictScalars ℝ).compContinuousAlternatingMap (θ x) := coeFn_toLp _

theorem norm_mapValues_le (T : F →L[𝕜] G) (θ : LpForm I F n p μ) :
    ‖mapValues T θ‖ ≤ ‖T‖ * ‖θ‖ :=
  (mapValues T).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _) θ

theorem mapValues_comp (T' : G →L[𝕜] G') (T : F →L[𝕜] G) (θ : LpForm I F n p μ) :
    mapValues (T' ∘L T) θ = mapValues T' (mapValues T θ) := by
  refine ext ?_
  filter_upwards [coeFn_mapValues (T' ∘L T) θ, coeFn_mapValues T' (mapValues T θ),
    coeFn_mapValues T θ] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

theorem mapValues_id (θ : LpForm I F n p μ) : mapValues (ContinuousLinearMap.id 𝕜 F) θ = θ := by
  refine ext ?_
  filter_upwards [coeFn_mapValues (ContinuousLinearMap.id 𝕜 F) θ] with x h1
  rw [h1]
  rfl

theorem mapValues_add_apply (T T' : F →L[𝕜] G) (θ : LpForm I F n p μ) :
    mapValues (T + T') θ = mapValues T θ + mapValues T' θ := by
  refine ext ?_
  filter_upwards [coeFn_mapValues (T + T') θ, coeFn_mapValues T θ, coeFn_mapValues T' θ,
    coeFn_add (mapValues T θ) (mapValues T' θ)] with x h1 h2 h3 h4
  rw [h1, h4, h2, h3]
  rfl

theorem mapValues_smul_apply (c : 𝕜) (T : F →L[𝕜] G) (θ : LpForm I F n p μ) :
    mapValues (c • T) θ = c • mapValues T θ := by
  refine ext ?_
  filter_upwards [coeFn_mapValues (c • T) θ, coeFn_mapValues T θ,
    coeFn_smul c (mapValues T θ)] with x h1 h2 h4
  rw [h1, h4, h2]
  rfl

theorem mapValues_sub_apply (T T' : F →L[𝕜] G) (θ : LpForm I F n p μ) :
    mapValues (T - T') θ = mapValues T θ - mapValues T' θ := by
  rw [sub_eq_add_neg, mapValues_add_apply, ← neg_one_smul 𝕜 T', mapValues_smul_apply,
    neg_one_smul, ← sub_eq_add_neg]

theorem norm_mapValues_linearIsometry (T : F →ₗᵢ[𝕜] G) (θ : LpForm I F n p μ) :
    ‖mapValues T.toContinuousLinearMap θ‖ = ‖θ‖ := by
  let T' : F →ₗᵢ[ℝ] G := ⟨T.toLinearMap.restrictScalars ℝ, T.norm_map⟩
  rw [norm_def, norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  filter_upwards [coeFn_mapValues T.toContinuousLinearMap θ] with x hx
  rw [hx]
  exact formNorm_linearIsometry_comp T' (θ x)

theorem mapValues_sum_apply {ι : Type*} (s : Finset ι) (T : ι → F →L[𝕜] G) (θ : LpForm I F n p μ) :
    mapValues (∑ i ∈ s, T i) θ = ∑ i ∈ s, mapValues (T i) θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul 𝕜 (0 : F →L[𝕜] G), mapValues_smul_apply,
      zero_smul]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mapValues_add_apply, ih]

/-- An isometry of the values gives an isometry of the spaces of forms. -/
noncomputable def mapValuesEquiv (T : F ≃ₗᵢ[𝕜] G) : LpForm I F n p μ ≃ₗᵢ[𝕜] LpForm I G n p μ where
  toFun := mapValues (T.toContinuousLinearEquiv : F →L[𝕜] G)
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := mapValues (T.symm.toContinuousLinearEquiv : G →L[𝕜] F)
  left_inv θ := by
    have h : (T.symm.toContinuousLinearEquiv : G →L[𝕜] F) ∘L T.toContinuousLinearEquiv =
        ContinuousLinearMap.id 𝕜 F := ContinuousLinearMap.ext T.symm_apply_apply
    rw [← mapValues_comp, h, mapValues_id]
  right_inv θ := by
    have h : (T.toContinuousLinearEquiv : F →L[𝕜] G) ∘L T.symm.toContinuousLinearEquiv =
        ContinuousLinearMap.id 𝕜 G := ContinuousLinearMap.ext T.apply_symm_apply
    rw [← mapValues_comp, h, mapValues_id]
  norm_map' θ := norm_mapValues_linearIsometry T.toLinearIsometry θ

theorem mapValuesEquiv_apply (T : F ≃ₗᵢ[𝕜] G) (θ : LpForm I F n p μ) :
    mapValuesEquiv T θ = mapValues (T.toContinuousLinearEquiv : F →L[𝕜] G) θ := rfl

end map

section slice

variable [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [InnerProductSpace 𝕜 G]
  [IsScalarTower ℝ 𝕜 G]

variable (𝕜) in
/-- **The slices** `w ↦ ⟨w, θ⟩` of a form with values in `F`. They are scalar forms. -/
noncomputable def slice (θ : LpForm I F n p μ) : F →ₗ⋆[𝕜] LpForm I 𝕜 n p μ where
  toFun w := mapValues (innerSL 𝕜 w) θ
  map_add' w w' := by rw [map_add, mapValues_add_apply]
  map_smul' c w := by rw [map_smulₛₗ, mapValues_smul_apply]

theorem slice_apply (θ : LpForm I F n p μ) (w : F) :
    slice 𝕜 θ w = mapValues (innerSL 𝕜 w) θ := rfl

theorem coeFn_slice (θ : LpForm I F n p μ) (w : F) :
    ∀ᵐ x ∂μ, ∀ v, slice 𝕜 θ w x v = ⟪w, θ x v⟫_𝕜 := by
  filter_upwards [coeFn_mapValues (innerSL 𝕜 w) θ] with x hx v
  rw [slice_apply, hx]
  rfl

theorem norm_slice_le (θ : LpForm I F n p μ) (w : F) : ‖slice 𝕜 θ w‖ ≤ ‖w‖ * ‖θ‖ :=
  (norm_mapValues_le _ _).trans_eq (by rw [innerSL_apply_norm])

theorem continuous_slice (θ : LpForm I F n p μ) : Continuous (slice 𝕜 θ) :=
  AddMonoidHomClass.continuous_of_bound _ ‖θ‖ fun w =>
    (norm_slice_le θ w).trans_eq (mul_comm _ _)

/-- The slices of the form `e ⊗ y`, for a scalar form `e` and a vector `y`. -/
theorem slice_mapValues_toSpanSingleton (e : LpForm I 𝕜 n p μ) (y w : F) :
    slice 𝕜 (mapValues (ContinuousLinearMap.toSpanSingleton 𝕜 y) e) w = ⟪w, y⟫_𝕜 • e := by
  refine ext ?_
  filter_upwards [coeFn_slice (𝕜 := 𝕜) (mapValues (ContinuousLinearMap.toSpanSingleton 𝕜 y) e) w,
    coeFn_mapValues (ContinuousLinearMap.toSpanSingleton 𝕜 y) e, coeFn_smul ⟪w, y⟫_𝕜 e]
    with x h1 h2 h3
  ext v
  rw [h1, h2, h3]
  simp [inner_smul_right, mul_comm]

/-- **The slices of `T ∘ θ`** are those of `θ` at the vectors `T† w`. -/
theorem slice_mapValues [CompleteSpace F] [CompleteSpace G] (T : F →L[𝕜] G) (θ : LpForm I F n p μ)
    (w : G) : slice 𝕜 (mapValues T θ) w = slice 𝕜 θ (ContinuousLinearMap.adjoint T w) := by
  refine ext ?_
  filter_upwards [coeFn_slice (𝕜 := 𝕜) (mapValues T θ) w, coeFn_mapValues T θ,
    coeFn_slice (𝕜 := 𝕜) θ (ContinuousLinearMap.adjoint T w)] with x h1 h2 h3
  ext v
  rw [h1, h2, h3, ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- The adjoint of the map `θ ↦ T ∘ θ` of `L²` forms is given by the adjoint of `T`. -/
theorem inner_mapValues_left [CompleteSpace F] [CompleteSpace G] (T : F →L[𝕜] G)
    (u : LpForm I F n 2 μ) (v : LpForm I G n 2 μ) :
    inner 𝕜 (mapValues T u) v = inner 𝕜 u (mapValues (ContinuousLinearMap.adjoint T) v) := by
  rw [inner_def, inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mapValues T u, coeFn_mapValues (ContinuousLinearMap.adjoint T) v]
    with x h1 h2
  rw [h1, h2]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  exact (ContinuousLinearMap.adjoint_inner_right T _ _).symm

/-- Pythagoras for the values: if the ranges of `S` and `T` are orthogonal, then so are the forms
`S ∘ u` and `T ∘ v`. -/
theorem norm_sq_mapValues_add [CompleteSpace F] [CompleteSpace G'] [InnerProductSpace 𝕜 G']
    [IsScalarTower ℝ 𝕜 G'] {S : F →L[𝕜] G'} {T : G →L[𝕜] G'}
    (h : ∀ x y, ⟪S x, T y⟫_𝕜 = 0) (u : LpForm I F n 2 μ) (v : LpForm I G n 2 μ) :
    ‖mapValues S u + mapValues T v‖ ^ 2 = ‖mapValues S u‖ ^ 2 + ‖mapValues T v‖ ^ 2 := by
  have h1 : ContinuousLinearMap.adjoint S ∘L T = 0 := by
    refine ContinuousLinearMap.ext fun y => ext_inner_left 𝕜 fun x => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, h]
    exact (inner_zero_right x).symm
  have h2 : ⟪mapValues S u, mapValues T v⟫_𝕜 = 0 := by
    rw [inner_mapValues_left, ← mapValues_comp, h1, ← zero_smul 𝕜 (0 : G →L[𝕜] F),
      mapValues_smul_apply, zero_smul, inner_zero_right]
  rw [@norm_add_sq 𝕜, h2, map_zero, mul_zero, add_zero]

variable [CompleteSpace F]

/-- **The weak exterior derivative of a form with values in a Hilbert space can be tested with its
slices**: `d θ = η` if and only if `d ⟨w, θ⟩ = ⟨w, η⟩` for all vectors `w`. -/
theorem mhasWeakExtDeriv_iff_slice [MeasurableSpace E] [BorelSpace E] (hμ : IsLocallyHaarOn I O μ)
    (θ : LpForm I F n p μ) (η : LpForm I F (n + 1) p μ) : MHasWeakExtDeriv I O θ η ↔
      ∀ w : F, MHasWeakExtDeriv I O (slice 𝕜 θ w) (slice 𝕜 η w) := by
  have h1 (w : F) : MHasWeakExtDeriv I O (slice 𝕜 θ w) (slice 𝕜 η w) ↔ MHasWeakExtDeriv I O
      (fun x => ((innerSL 𝕜 w).restrictScalars ℝ).compContinuousAlternatingMap (θ x))
      fun x => ((innerSL 𝕜 w).restrictScalars ℝ).compContinuousAlternatingMap (η x) :=
    ⟨fun h => h.congr_ae hμ subset_rfl ((coeFn_mapValues (innerSL 𝕜 w) θ).mono fun _ hx _ => hx)
        ((coeFn_mapValues (innerSL 𝕜 w) η).mono fun _ hx _ => hx),
      fun h => h.congr_ae hμ subset_rfl
        ((coeFn_mapValues (innerSL 𝕜 w) θ).mono fun _ hx _ => hx.symm)
        ((coeFn_mapValues (innerSL 𝕜 w) η).mono fun _ hx _ => hx.symm)⟩
  simp only [h1]
  refine ⟨fun h w => h.clm_comp _, fun h => ⟨hμ.isOpen, fun e he => ?_⟩⟩
  refine HasWeakExtDeriv.of_forall_clm (isOpen_chartSet e hμ.isOpen)
    ((θ.memLpForm.locMemLpFormOn O).locallyIntegrableOn_formInChart Fact.out hμ he)
    ((η.memLpForm.locMemLpFormOn O).locallyIntegrableOn_formInChart Fact.out hμ he)
    (T := fun w : F => (innerSL 𝕜 w).restrictScalars ℝ)
    (fun y hy => inner_self_eq_zero (𝕜 := 𝕜).1 (hy y)) fun w => (h w).inChart e he

end slice

end LpForm
