/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Frame
import Geomlib.Manifold.Riemannian.Volume
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Metrics of class `C^k` in charts

* `IsContDiffMetric I M k`: in every smooth chart the metric is of class `C^k`.
* `isContDiffMetric_zero`: a continuous metric in the sense of Mathlib is of class `C^0`.
* `isContDiffMetric_of_isContMDiffRiemannianBundle`: a `C^k` metric in the sense of Mathlib is of
  class `C^k` in charts.
* `IsContDiffMetric.contDiffOn_chartDensity`: then the density `√det g_y` is of class `C^k`.
-/

open Set Module Bundle
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : OpenPartialHomeomorph M E} [RiemannianBundle (fun x : M => TangentSpace I x)]
  {k l : WithTop ℕ∞}

variable (I M) in
/-- **The metric is of class `C^k`** in every smooth chart. Nothing is claimed at points of the
boundary, since a smooth chart in the sense of `IsSmoothChart` contains none. By
`isContDiffMetric_of_charts` one chart near every point is enough. -/
def IsContDiffMetric (k : WithTop ℕ∞) : Prop :=
  ∀ e : OpenPartialHomeomorph M E, IsSmoothChart I e →
    ContDiffOn ℝ k (metricInChart I e) e.target

theorem IsContDiffMetric.of_le (h : IsContDiffMetric I M k) (hl : l ≤ k) : IsContDiffMetric I M l :=
  fun e he => (h e he).of_le hl

variable [FiniteDimensional ℝ E]

theorem isContDiffMetric_zero [IsManifold I ∞ M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] : IsContDiffMetric I M 0 :=
  fun _ he => contDiffOn_zero.2 (continuousOn_metricInChart he)

omit [RiemannianBundle (fun x : M => TangentSpace I x)] [FiniteDimensional ℝ E] in
/-- The coordinate vector fields of a smooth chart are smooth. -/
theorem IsSmoothChart.contMDiffOn_chartDerivSymm [IsManifold I ∞ M] (he : IsSmoothChart I e)
    (hk : k ≤ ∞) (u : E) : ContMDiffOn 𝓘(ℝ, E) I.tangent k
      (fun y => (⟨e.symm y, chartDerivSymm I e y u⟩ : TangentBundle I M)) e.target := by
  have hk1 : k + 1 ≤ ∞ := by
    have h1 : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
    rw [← h1]
    gcongr
  have h := he.contMDiffOn_symm.contMDiffOn_tangentMapWithin hk1 e.open_target.uniqueMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent k
      (fun y : E => (⟨y, u⟩ : TangentBundle 𝓘(ℝ, E) E)) e.target :=
    contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const
  refine (h.comp h2 fun y hy => hy).congr fun y hy => ?_
  simp only [Function.comp, tangentMapWithin, chartDerivSymm]
  rw [mfderivWithin_of_isOpen e.open_target hy]
  rfl

/-- **A `C^k` metric in the sense of Mathlib is of class `C^k` in every smooth chart.** -/
theorem isContDiffMetric_of_isContMDiffRiemannianBundle [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I k E (fun x : M => TangentSpace I x)] (hk : k ≤ ∞) :
    IsContDiffMetric I M k := by
  intro e he
  refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun w => ?_
  refine ContMDiffOn.contDiffOn ?_
  exact ContMDiffOn.inner_bundle (F := E) (E := fun x : M => TangentSpace I x) (b := e.symm)
    (he.contMDiffOn_chartDerivSymm hk u) (he.contMDiffOn_chartDerivSymm hk w)

/-- The density `√det g_y` of a `C^k` metric is of class `C^k`. -/
theorem IsContDiffMetric.contDiffOn_chartDensity (h : IsContDiffMetric I M k)
    (he : IsSmoothChart I e) : ContDiffOn ℝ k (chartDensity I e) e.target := by
  have h1 : ContDiffOn ℝ k (fun y => (Matrix.of fun i j =>
      metricInChart I e y (finBasis ℝ E i) (finBasis ℝ E j)).det) e.target := by
    simp only [Matrix.det_apply, Matrix.of_apply]
    exact ContDiffOn.sum fun σ _ => (contDiffOn_prod fun i _ =>
      ((h e he).clm_apply contDiffOn_const).clm_apply contDiffOn_const).const_smul _
  refine h1.sqrt fun y hy => ?_
  exact (Real.sqrt_pos.1 (chartDensity_pos he hy)).ne'
