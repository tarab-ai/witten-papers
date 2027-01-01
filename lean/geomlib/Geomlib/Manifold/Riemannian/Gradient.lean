/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Curvature
import Geomlib.Manifold.Riemannian.SmoothMetric

/-!
# The gradient of a function on a Riemannian manifold

The gradient `gradAt I f` represents the derivative of `f` by the metric. In a chart it is
`g⁻¹ df`, so it is of class `C^k` if the metric is of class `C^k` and `f` of class `C^{k+1}`.

## Main definitions

* `fieldInChart I e X`: the expression of the vector field `X` in the chart `e`, a function on the
  model space.

## Main statements

* `inner_gradAt`, `norm_gradAt`: the inner product with the gradient, and its norm.
* `ContMDiff.contDiffOn_fieldInChart`, `IsSmoothChart.contMDiffOn_of_fieldInChart`: a vector field
  is smooth if and only if its expressions in charts are smooth.
* `ContMDiff.gradAt`: the gradient of a smooth function is smooth.
* `ContMDiff.continuous_norm_gradAt`: its norm is continuous.
-/

open Set Filter Module Bundle
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : OpenPartialHomeomorph M E} {k : WithTop ℕ∞}

/-! ### Vector fields in a chart -/

variable (I) in
/-- The expression of the vector field `X` in the chart `e`. -/
def fieldInChart (e : OpenPartialHomeomorph M E) (X : ∀ x : M, TangentSpace I x) (y : E) : E :=
  mfderiv I 𝓘(ℝ, E) e (e.symm y) (X (e.symm y))

/-- The vector field is recovered from its expression in the chart. -/
theorem IsSmoothChart.chartDerivSymm_fieldInChart (he : IsSmoothChart I e)
    (X : ∀ x : M, TangentSpace I x) {y : E} (hy : y ∈ e.target) :
    chartDerivSymm I e y (fieldInChart I e X y) = X (e.symm y) := by
  have h := (he.mfderivEquiv (e.map_target hy)).symm_apply_apply (X (e.symm y))
  rw [he.mfderivEquiv_symm_apply, e.right_inv hy] at h
  exact h

/-- The expression in a chart of a vector field of class `C^k` is of class `C^k`. -/
theorem ContMDiff.contDiffOn_fieldInChart [IsManifold I ∞ M] {X : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent k (fun x => (⟨x, X x⟩ : TangentBundle I M)))
    (he : IsSmoothChart I e) (hk : k ≤ ∞) : ContDiffOn ℝ k (fieldInChart I e X) e.target := by
  have hk1 : k + 1 ≤ ∞ := by
    have h1 : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
    rw [← h1]
    gcongr
  have h := he.contMDiffOn.contMDiffOn_tangentMapWithin hk1 e.open_source.uniqueMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, E) I.tangent k
      (fun y => (⟨e.symm y, X (e.symm y)⟩ : TangentBundle I M)) e.target :=
    hX.comp_contMDiffOn (he.contMDiffOn_symm.of_le hk)
  have h3 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent k
      (fun y => (⟨y, fieldInChart (E := E) I e X y⟩ : TangentBundle 𝓘(ℝ, E) E)) e.target := by
    refine (h.comp h2 fun y hy => e.map_target hy).congr fun y hy => ?_
    simp only [Function.comp, tangentMapWithin, fieldInChart]
    rw [mfderivWithin_of_isOpen e.open_source (e.map_target hy), e.right_inv hy]
  exact contMDiffOn_vectorSpace_iff_contDiffOn.1 h3

/-- A vector field is of class `C^k` on a chart if its expression in the chart is. -/
theorem IsSmoothChart.contMDiffOn_of_fieldInChart [IsManifold I ∞ M] (he : IsSmoothChart I e)
    {X : ∀ x : M, TangentSpace I x} (hX : ContDiffOn ℝ k (fieldInChart I e X) e.target)
    (hk : k ≤ ∞) :
    ContMDiffOn I I.tangent k (fun x => (⟨x, X x⟩ : TangentBundle I M)) e.source := by
  have hk1 : k + 1 ≤ ∞ := by
    have h1 : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
    rw [← h1]
    gcongr
  have h := he.contMDiffOn_symm.contMDiffOn_tangentMapWithin hk1 e.open_target.uniqueMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent k
      (fun y => (⟨y, fieldInChart (E := E) I e X y⟩ : TangentBundle 𝓘(ℝ, E) E)) e.target :=
    contMDiffOn_vectorSpace_iff_contDiffOn.2 hX
  refine ((h.comp h2 fun y hy => hy).comp (he.contMDiffOn.of_le hk) fun x hx =>
    e.map_source hx).congr fun x hx => ?_
  simp only [Function.comp, tangentMapWithin]
  rw [mfderivWithin_of_isOpen e.open_target (e.map_source hx)]
  have h3 := he.chartDerivSymm_fieldInChart X (e.map_source hx)
  rw [← e.left_inv hx]
  rw [e.right_inv (e.map_source hx)]
  exact congrArg (fun v => (⟨e.symm (e x), v⟩ : TangentBundle I M)) h3.symm

/-! ### The gradient -/

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]

section

variable [IsManifold I 2 M] {f : M → ℝ} {x : M}

/-- `⟪grad f, v⟫ = df(v)`. -/
theorem inner_gradAt (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    inner ℝ (gradAt I f x) v = mvfderiv I f x v :=
  InnerProductSpace.toDual_symm_apply

theorem norm_gradAt : ‖gradAt I f x‖ = ‖mvfderiv I f x‖ :=
  (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm.norm_map (mvfderiv I f x)

end

variable [IsManifold I ∞ M] {f : M → ℝ}

/-- The gradient in a chart is `g⁻¹ df`. -/
theorem IsSmoothChart.metricInChart_fieldInChart_gradAt (he : IsSmoothChart I e) {y : E}
    (hy : y ∈ e.target) :
    metricInChart I e y (fieldInChart I e (gradAt I f) y) = fderiv ℝ (f ∘ e.symm) y := by
  ext w
  rw [metricInChart_apply, he.chartDerivSymm_fieldInChart _ hy, inner_gradAt,
    fderiv_comp_chart_symm he f hy]
  rfl

omit [IsManifold I ∞ M] in
/-- The metric in a chart, as a linear map to the dual space, is invertible. -/
theorem IsSmoothChart.isInvertible_metricInChart (he : IsSmoothChart I e) {y : E}
    (hy : y ∈ e.target) : (metricInChart I e y).IsInvertible := by
  have h1 : Function.Injective (metricInChart I e y) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    by_contra h0
    exact (metricInChart_pos he hy h0).ne' (by rw [hu]; rfl)
  have h2 : finrank ℝ E = finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (metricInChart I e y).toLinearMap h1
    h2).toContinuousLinearEquiv, by ext; rfl⟩

/-- The expression of the gradient in a chart is of class `C^k`. -/
theorem IsContDiffMetric.contDiffOn_fieldInChart_gradAt (hg : IsContDiffMetric I M k)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (he : IsSmoothChart I e) (hk : k ≤ ∞) :
    ContDiffOn ℝ k (fieldInChart I e (gradAt I f)) e.target := by
  have h1 : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn he.contMDiffOn_symm)
  have h2 : ContDiffOn ℝ k (fderiv ℝ (f ∘ e.symm)) e.target :=
    (h1.fderiv_of_isOpen e.open_target (m := ∞) le_rfl).of_le hk
  have h3 : ContDiffOn ℝ k (fun y => (metricInChart I e y).inverse) e.target := fun y hy =>
    ((he.isInvertible_metricInChart hy).contDiffAt_map_inverse).comp_contDiffWithinAt y
      (hg e he y hy)
  refine (h3.clm_apply h2).congr fun y hy => ?_
  rw [← he.metricInChart_fieldInChart_gradAt hy]
  exact ((he.isInvertible_metricInChart hy).inverse_apply_eq.2 rfl).symm

/-- **The gradient of a smooth function is a vector field of class `C^k`**, if the metric is of
class `C^k`. -/
theorem IsContDiffMetric.contMDiff_gradAt [BoundarylessManifold I M] (hg : IsContDiffMetric I M k)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hk : k ≤ ∞) :
    ContMDiff I I.tangent k (fun x => (⟨x, gradAt I f x⟩ : TangentBundle I M)) := fun x =>
  have he := isSmoothChart_interiorChartAt (I := I) x
  (he.contMDiffOn_of_fieldInChart (hg.contDiffOn_fieldInChart_gradAt hf he hk) hk).contMDiffAt
    ((interiorChartAt I x).open_source.mem_nhds (mem_interiorChartAt_source x))

/-- **The gradient of a smooth function is a smooth vector field.** -/
theorem ContMDiff.gradAt [BoundarylessManifold I M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff I I.tangent ∞ (fun x => (⟨x, gradAt I f x⟩ : TangentBundle I M)) :=
  (isContDiffMetric_of_isContMDiffRiemannianBundle le_rfl).contMDiff_gradAt hf le_rfl

/-- The norm of the gradient of a smooth function is continuous. -/
theorem ContMDiff.continuous_norm_gradAt [BoundarylessManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : Continuous fun x => ‖_root_.gradAt I f x‖ := by
  have h1 := (isContDiffMetric_zero.contMDiff_gradAt (I := I) hf (by simp)).continuous
  have h2 : Continuous fun x => (inner ℝ (_root_.gradAt I f x) (_root_.gradAt I f x) : ℝ) :=
    h1.inner_bundle (F := E) (E := fun x : M => TangentSpace I x) (b := id) h1
  refine h2.sqrt.congr fun x => ?_
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
