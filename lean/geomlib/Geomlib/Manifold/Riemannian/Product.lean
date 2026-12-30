/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Construct
import Geomlib.Manifold.Riemannian.Frame
import Geomlib.Manifold.Riemannian.Volume

/-!
# Products of Riemannian manifolds

Let `N` and `M` be Riemannian manifolds. The tangent space of `N × M` at `(y, x)` is, as a vector
space, the product of the tangent spaces of `N` at `y` and of `M` at `x`. **The product metric** on
it is defined by

`⟪(b, a), (b', a')⟫ = ⟪b, b'⟫ + ⟪a, a'⟫`,

so `‖(b, a)‖² = ‖b‖² + ‖a‖²`. It is not the norm that Mathlib puts on a product of normed spaces,
which is the maximum of the two norms; that norm does not come from an inner product. The model
space `E' × E` of `N × M` has the maximum norm of Mathlib, but this norm is only used for its
topology. The metric of `N × M` is therefore not found by an instance: a metric on `N × M` is given,
and `IsProdMetric` is the hypothesis that it is the product metric.

## Main definitions

* `IsProdMetric J N I M`: the metric of `N × M` is the product metric.
* `MeasurableFrame.prod`: the product of two measurable orthonormal frames.

## Main statements

* `isProdMetric_iff_mfderiv`: the product metric is the orthogonal sum of the two metrics at every
  point: the derivatives of the inclusions `N → N × M` and `M → N × M` are isometries with
  orthogonal images.
* `exists_isProdMetric`: the product metric exists and is continuous.
* `IsProdMetric.riemannianVolume_prod`: **the volume of the product metric is the product of the two
  volumes**, without a factor. The manifolds are second countable and the metrics continuous, so the
  two volumes are σ-finite and the product measure is the usual one.
* `IsLocallyHaarOn.prod`: the product of two locally Haar measures is a locally Haar measure.
* `IsSmoothChart.mfderivEquiv_prod`, `IsProdMetric.metricInChart_prod`: the derivative and the
  metric in a product of charts.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Measures in products of charts -/

section measure

variable {X X' Y Y' : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace X']
  [MeasurableSpace X'] [TopologicalSpace Y] [MeasurableSpace Y]
  [TopologicalSpace Y'] [MeasurableSpace Y']

/-- The product of two measures in the product of two charts. -/
theorem OpenPartialHomeomorph.chartMeasure_prod [BorelSpace X] [BorelSpace X'] [BorelSpace Y]
    [BorelSpace Y'] (e' : OpenPartialHomeomorph X' Y') (e : OpenPartialHomeomorph X Y)
    (ν : Measure X') (μ : Measure X) [SFinite ν] [SFinite μ] :
    (e'.prod e).chartMeasure (ν.prod μ) = (e'.chartMeasure ν).prod (e.chartMeasure μ) := by
  rw [chartMeasure, chartMeasure, chartMeasure, Measure.map_prod_map_of_aemeasurable _ _
    (e'.aemeasurable_restrict ν) (e.aemeasurable_restrict μ), Measure.prod_restrict]
  rfl

omit [TopologicalSpace X] [TopologicalSpace X'] in
/-- Products of comparable measures are comparable. -/
theorem ComparableOn.prod {ν ν' : Measure X'} {μ μ' : Measure X} [SFinite ν] [SFinite ν']
    [SFinite μ] [SFinite μ'] {K' : Set X'} {K : Set X} (h' : ComparableOn ν ν' K')
    (h : ComparableOn μ μ' K) : ComparableOn (ν.prod μ) (ν'.prod μ') (K' ×ˢ K) := by
  obtain ⟨C', h1, h2⟩ := h'
  obtain ⟨C, h3, h4⟩ := h
  refine ⟨C' * C, ?_, ?_⟩ <;> rw [← Measure.prod_restrict, ← Measure.prod_restrict]
  · refine (Measure.prod_mono h1 h3).trans_eq ?_
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  · refine (Measure.prod_mono h2 h4).trans_eq ?_
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

end measure

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {g : OpenPartialHomeomorph N E'} {e : OpenPartialHomeomorph M E}

/-! ### Derivatives of products of charts -/

namespace IsSmoothChart

/-- The derivative of a product of charts. -/
theorem mfderivEquiv_prod (hg : IsSmoothChart J g) (he : IsSmoothChart I e) {z : N × M}
    (hz : z ∈ (g.prod e).source) (v : TangentSpace (J.prod I) z) :
    (hg.prod he).mfderivEquiv hz v =
      (hg.mfderivEquiv (x := z.1) hz.1 v.1, he.mfderivEquiv (x := z.2) hz.2 v.2) := by
  have h := ((hg.prod he).mdifferentiableAt hz).hasMFDerivAt
  have h1 := hasMFDerivAt_unique ((hasFDerivAt_fst (𝕜 := ℝ)).hasMFDerivAt.comp z h)
    ((hg.mdifferentiableAt hz.1).hasMFDerivAt.comp z (hasMFDerivAt_fst z))
  have h2 := hasMFDerivAt_unique ((hasFDerivAt_snd (𝕜 := ℝ)).hasMFDerivAt.comp z h)
    ((he.mdifferentiableAt hz.2).hasMFDerivAt.comp z (hasMFDerivAt_snd z))
  exact Prod.ext (congrArg (fun T : E' × E →L[ℝ] E' => T v) h1)
    (congrArg (fun T : E' × E →L[ℝ] E => T v) h2)

/-- The derivative of the inverse of a product of charts. -/
theorem chartDerivSymm_prod (hg : IsSmoothChart J g) (he : IsSmoothChart I e) {y : E' × E}
    (hy : y ∈ (g.prod e).target) (v : E' × E) : chartDerivSymm (J.prod I) (g.prod e) y v =
      (chartDerivSymm J g y.1 v.1, chartDerivSymm I e y.2 v.2) := by
  have h := ((hg.mdifferentiableAt_symm (y := y.1) hy.1).hasMFDerivAt.comp y
      (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).hasMFDerivAt).prodMk
    ((he.mdifferentiableAt_symm (y := y.2) hy.2).hasMFDerivAt.comp y
      (hasFDerivAt_snd (𝕜 := ℝ) (p := y)).hasMFDerivAt)
  exact congrArg (fun T : E' × E →L[ℝ] E' × E => T v) h.mfderiv

end IsSmoothChart

/-- The product of locally Haar measures. -/
theorem IsLocallyHaarOn.prod [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [MeasurableSpace N] [BorelSpace N] [IsManifold J ∞ N] [BoundarylessManifold J N]
    [SecondCountableTopology N] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [SecondCountableTopology M] {ν : Measure N} {μ : Measure M} {O : Set N} {B : Set M}
    (hν : IsLocallyHaarOn J O ν) (hμ : IsLocallyHaarOn I B μ) :
    IsLocallyHaarOn (J.prod I) (O ×ˢ B) (ν.prod μ) := by
  have := hν.sigmaFinite
  have := hμ.sigmaFinite
  refine .of_charts (hν.isOpen.prod hμ.isOpen) ?_ fun z hz => ?_
  · refine measure_mono_null (t := Oᶜ ×ˢ univ ∪ univ ×ˢ Bᶜ) (fun z hz => ?_) ?_
    · by_cases h : z.1 ∈ O
      · exact .inr ⟨mem_univ _, fun h' => hz ⟨h, h'⟩⟩
      · exact .inl ⟨h, mem_univ _⟩
    · refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, hν.measure_compl, zero_mul]
      · rw [Measure.prod_prod, hμ.measure_compl, mul_zero]
  · have h1 := isSmoothChart_interiorChartAt (I := J) z.1
    have h2 := isSmoothChart_interiorChartAt (I := I) z.2
    have h3 := mem_interiorChartAt_source (I := J) z.1
    have h4 := mem_interiorChartAt_source (I := I) z.2
    obtain ⟨K', hK', -, -, -, hc'⟩ :=
      hν.exists_comparableOn h1 (mem_chartSet_of_mem h3 hz.1) univ_mem
    obtain ⟨K, hK, -, -, -, hc⟩ :=
      hμ.exists_comparableOn h2 (mem_chartSet_of_mem h4 hz.2) univ_mem
    refine ⟨_, h1.prod h2, ⟨h3, h4⟩, K' ×ˢ K, prod_mem_nhds hK' hK, ?_⟩
    rw [OpenPartialHomeomorph.chartMeasure_prod]
    have : SFinite (OpenPartialHomeomorph.chartMeasure (interiorChartAt J z.1) ν) := by
      rw [OpenPartialHomeomorph.chartMeasure]; infer_instance
    have : SFinite (OpenPartialHomeomorph.chartMeasure (interiorChartAt I z.2) μ) := by
      rw [OpenPartialHomeomorph.chartMeasure]; infer_instance
    exact (hc'.prod hc).trans (.of_isAddHaar _ _ _)

/-! ### The product metric -/

section metric

variable [RiemannianBundle (fun y : N => TangentSpace J y)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

variable (J N I M) in
/-- **The metric of `N × M` is the product of the metrics of `N` and `M`.** -/
def IsProdMetric [RiemannianBundle (fun z : N × M => TangentSpace (J.prod I) z)] : Prop :=
  ∀ (y : N) (x : M) (b b' : TangentSpace J y) (a a' : TangentSpace I x),
    inner ℝ (show TangentSpace (J.prod I) (y, x) from ((b, a) : E' × E))
      (show TangentSpace (J.prod I) (y, x) from ((b', a') : E' × E)) =
        inner ℝ b b' + inner ℝ a a'

section

variable [RiemannianBundle (fun z : N × M => TangentSpace (J.prod I) z)]

/-- **The product metric is the orthogonal sum of the two metrics at every point**: the derivatives
of the two inclusions `y' ↦ (y', x)` and `x' ↦ (y, x')` are isometries, and their images are
orthogonal. -/
theorem isProdMetric_iff_mfderiv : IsProdMetric J N I M ↔ ∀ (y : N) (x : M),
    (∀ b, ‖mfderiv J (J.prod I) (fun y' : N => (y', x)) y b‖ = ‖b‖) ∧
    (∀ a, ‖mfderiv I (J.prod I) (fun x' : M => (y, x')) x a‖ = ‖a‖) ∧
    ∀ b a, inner ℝ (mfderiv J (J.prod I) (fun y' : N => (y', x)) y b)
      (mfderiv I (J.prod I) (fun x' : M => (y, x')) x a) = 0 := by
  constructor
  · intro h y x
    simp only [mfderiv_prod_left, mfderiv_prod_right]
    refine ⟨fun b => ?_, fun a => ?_, fun b a => ?_⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      refine (h y x b b 0 0).trans ?_
      rw [inner_zero_left, add_zero]
    · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      refine (h y x 0 0 a a).trans ?_
      rw [inner_zero_left, zero_add]
    · refine (h y x b 0 0 a).trans ?_
      rw [inner_zero_left, inner_zero_right, add_zero]
  · intro h y x b b' a a'
    obtain ⟨h1, h2, h3⟩ := h y x
    simp only [mfderiv_prod_left, mfderiv_prod_right] at h1 h2 h3
    let j : TangentSpace J y →ₗᵢ[ℝ] TangentSpace (J.prod I) (y, x) :=
      ⟨(ContinuousLinearMap.inl ℝ (TangentSpace J y) (TangentSpace I x)).toLinearMap, h1⟩
    let i : TangentSpace I x →ₗᵢ[ℝ] TangentSpace (J.prod I) (y, x) :=
      ⟨(ContinuousLinearMap.inr ℝ (TangentSpace J y) (TangentSpace I x)).toLinearMap, h2⟩
    have h4 (b : TangentSpace J y) (a : TangentSpace I x) :
        (show TangentSpace (J.prod I) (y, x) from ((b, a) : E' × E)) = j b + i a :=
      Prod.ext (add_zero b).symm (zero_add a).symm
    have h5 (b : TangentSpace J y) (a : TangentSpace I x) : inner ℝ (j b) (i a) = 0 := h3 b a
    have h6 : inner ℝ (i a) (j b') = 0 := (real_inner_comm _ _).trans (h5 b' a)
    rw [h4, h4, inner_add_left, inner_add_right, inner_add_right, h5, h6, j.inner_map_map,
      i.inner_map_map, add_zero, zero_add]

/-- The square of the norm for a product metric. The norm is not the norm of the product `E' × E`
in Mathlib, which is the maximum. -/
theorem IsProdMetric.norm_sq (h : IsProdMetric J N I M) (z : N × M)
    (v : TangentSpace (J.prod I) z) : ‖v‖ ^ 2 =
      ‖(show TangentSpace J z.1 from v.1)‖ ^ 2 + ‖(show TangentSpace I z.2 from v.2)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact h z.1 z.2 v.1 v.1 v.2 v.2

/-- The product metric in a product of charts. -/
theorem IsProdMetric.metricInChart_prod (h : IsProdMetric J N I M) (hg : IsSmoothChart J g)
    (he : IsSmoothChart I e) {y : E' × E} (hy : y ∈ (g.prod e).target) (u w : E' × E) :
    metricInChart (J.prod I) (g.prod e) y u w =
      metricInChart J g y.1 u.1 w.1 + metricInChart I e y.2 u.2 w.2 := by
  rw [metricInChart_apply, metricInChart_apply, metricInChart_apply,
    hg.chartDerivSymm_prod he hy, hg.chartDerivSymm_prod he hy]
  exact h _ _ _ _ _ _

end

variable (J N I M) in
/-- **The product metric exists**, and it is continuous. -/
theorem exists_isProdMetric [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E] [IsManifold J ∞ N]
    [BoundarylessManifold J N] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [IsContinuousRiemannianBundle E' (fun y : N => TangentSpace J y)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] :
    ∃ _ : RiemannianBundle (fun z : N × M => TangentSpace (J.prod I) z), IsProdMetric J N I M ∧
      IsContinuousRiemannianBundle (E' × E) (fun z : N × M => TangentSpace (J.prod I) z) := by
  let b (z : N × M) : E' × E →L[ℝ] E' × E →L[ℝ] ℝ :=
    (innerSL ℝ (E := TangentSpace J z.1)).bilinearComp (ContinuousLinearMap.fst ℝ E' E)
      (ContinuousLinearMap.fst ℝ E' E) +
    (innerSL ℝ (E := TangentSpace I z.2)).bilinearComp (ContinuousLinearMap.snd ℝ E' E)
      (ContinuousLinearMap.snd ℝ E' E)
  have hb (z : N × M) (u w : E' × E) : b z u w =
      inner ℝ (show TangentSpace J z.1 from u.1) (show TangentSpace J z.1 from w.1) +
        inner ℝ (show TangentSpace I z.2 from u.2) (show TangentSpace I z.2 from w.2) := rfl
  have hpos (z : N × M) (v : E' × E) (hv : v ≠ 0) : 0 < b z v v := by
    rw [hb]
    by_cases h : v.1 = 0
    · refine add_pos_of_nonneg_of_pos real_inner_self_nonneg (real_inner_self_pos.2 fun h' => ?_)
      exact hv (Prod.ext h h')
    · exact add_pos_of_pos_of_nonneg (real_inner_self_pos.2 h) real_inner_self_nonneg
  let G : RiemannianMetric (fun z : N × M => TangentSpace (J.prod I) z) :=
    { inner := b
      symm := fun z v w => (hb z v w).trans ((congrArg₂ (· + ·) (real_inner_comm _ _)
        (real_inner_comm _ _)).trans (hb z w v).symm)
      pos := hpos
      continuousAt := fun z => ((b z).continuous.clm_apply continuous_id).continuousAt
      isVonNBounded := fun z => ContinuousLinearMap.isVonNBounded_of_pos (b z) (hpos z) }
  let g : RiemannianBundle (fun z : N × M => TangentSpace (J.prod I) z) := ⟨G⟩
  have hg : IsProdMetric J N I M := fun y x b b' a a' => rfl
  refine ⟨g, hg, isContinuousRiemannianBundle_of_charts fun z => ?_⟩
  have h1 := isSmoothChart_interiorChartAt (I := J) z.1
  have h2 := isSmoothChart_interiorChartAt (I := I) z.2
  have hz : z ∈ ((interiorChartAt J z.1).prod (interiorChartAt I z.2)).source :=
    ⟨mem_interiorChartAt_source (I := J) z.1, mem_interiorChartAt_source (I := I) z.2⟩
  refine ⟨_, h1.prod h2, hz, ?_⟩
  have ho := ((interiorChartAt J z.1).prod (interiorChartAt I z.2)).open_target
  refine Eventually.mono (ho.mem_nhds (OpenPartialHomeomorph.map_source _ hz)) fun y hy => ?_
  refine ContinuousOn.continuousAt ?_ (ho.mem_nhds hy)
  refine continuousOn_clm_apply.2 fun u => continuousOn_clm_apply.2 fun w => ?_
  refine ContinuousOn.congr (f := fun y : E' × E =>
    metricInChart J (interiorChartAt J z.1) y.1 u.1 w.1 +
      metricInChart I (interiorChartAt I z.2) y.2 u.2 w.2) ?_
    fun y hy => hg.metricInChart_prod h1 h2 hy u w
  have h3 : MapsTo Prod.fst ((interiorChartAt J z.1).prod (interiorChartAt I z.2)).target
    (interiorChartAt J z.1).target := fun y hy => hy.1
  have h4 : MapsTo Prod.snd ((interiorChartAt J z.1).prod (interiorChartAt I z.2)).target
    (interiorChartAt I z.2).target := fun y hy => hy.2
  exact ((continuousOn_metricInChart_apply h1 u.1 w.1).comp continuousOn_fst h3).add
    ((continuousOn_metricInChart_apply h2 u.2 w.2).comp continuousOn_snd h4)

/-! ### The volume of the product metric -/

/-- The Gram density of an orthogonal sum is the product of the two densities. -/
theorem ContinuousLinearMap.gramDensity_prod {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {g : E' × E →L[ℝ] E' × E →L[ℝ] ℝ} {g₁ : E' →L[ℝ] E' →L[ℝ] ℝ}
    {g₂ : E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ u w, g u w = g₁ u.1 w.1 + g₂ u.2 w.2)
    (b' : Basis ι' ℝ E') (b : Basis ι ℝ E) (h0 : 0 < g₁.gramDensity b') :
    g.gramDensity (b'.prod b) = g₁.gramDensity b' * g₂.gramDensity b := by
  have h : (Matrix.of fun k l => g (b'.prod b k) (b'.prod b l)) =
      Matrix.fromBlocks (Matrix.of fun k l => g₁ (b' k) (b' l)) 0 0
        (Matrix.of fun k l => g₂ (b k) (b l)) := by
    ext k l
    rcases k with k | k <;> rcases l with l | l <;> simp [hg]
  rw [gramDensity, h, Matrix.det_fromBlocks_zero₂₁, Real.sqrt_mul (Real.sqrt_pos.1 h0).le]
  rfl

variable [RiemannianBundle (fun z : N × M => TangentSpace (J.prod I) z)]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [SecondCountableTopology N]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E' (fun y : N => TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- **The volume of the product metric is the product of the two volumes.** -/
theorem IsProdMetric.riemannianVolume_prod (h : IsProdMetric J N I M) :
    riemannianVolume (J.prod I) (N × M) = (riemannianVolume J N).prod (riemannianVolume I M) := by
  refine (eq_riemannianVolume_of_charts fun z => ?_).symm
  have h1 := isSmoothChart_interiorChartAt (I := J) z.1
  have h2 := isSmoothChart_interiorChartAt (I := I) z.2
  refine ⟨_, h1.prod h2, ⟨mem_interiorChartAt_source (I := J) z.1,
    mem_interiorChartAt_source (I := I) z.2⟩, ?_⟩
  set g := interiorChartAt J z.1
  set e := interiorChartAt I z.2
  let b' := finBasis ℝ E'
  let b := finBasis ℝ E
  -- the densities on the product of the two targets
  have h3 : ((b'.prod b).addHaar.withDensity fun y => ENNReal.ofReal
        ((metricInChart (J.prod I) (g.prod e) y).gramDensity (b'.prod b))).restrict
          (g.target ×ˢ e.target) =
      ((b'.addHaar.withDensity fun y => ENNReal.ofReal (chartDensity J g y)).prod
        (b.addHaar.withDensity fun y => ENNReal.ofReal (chartDensity I e y))).restrict
          (g.target ×ˢ e.target) := by
    have hm := g.open_target.measurableSet.prod e.open_target.measurableSet
    rw [← Measure.prod_restrict, restrict_withDensity g.open_target.measurableSet,
      restrict_withDensity e.open_target.measurableSet, restrict_withDensity hm,
      prod_withDensity₀ (aemeasurable_chartDensity h1 _) (aemeasurable_chartDensity h2 _),
      Measure.prod_restrict, Module.Basis.prod_addHaar]
    refine withDensity_congr_ae ((ae_restrict_mem hm).mono fun y hy => ?_)
    have h4 := ContinuousLinearMap.gramDensity_prod (h.metricInChart_prod h1 h2 hy) b' b
      (chartDensity_pos h1 hy.1)
    simp only [h4]
    exact ENNReal.ofReal_mul (chartDensity_nonneg _ _)
  rw [chartVolume_eq (g.prod e) (b'.prod b), OpenPartialHomeomorph.prod_symm]
  have h4 := congrArg (Measure.map (g.symm.prod e.symm)) h3
  refine Eq.trans ?_ h4.symm
  refine Eq.trans ?_ (OpenPartialHomeomorph.chartMeasure_prod g.symm e.symm _ _).symm
  refine (Measure.prod_restrict _ _).symm.trans ?_
  rw [riemannianVolume_restrict_source h1, riemannianVolume_restrict_source h2]
  rfl

end metric

/-! ### Measurable frames -/

section frame

variable [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- A field of orthonormal frames is measurable in every chart if it is measurable in the charts of
some covering. -/
noncomputable def MeasurableFrame.ofCover [SecondCountableTopology M]
    (iso : ∀ x : M, EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I x)
    (h : ∀ x : M, ∃ (e : OpenPartialHomeomorph M E) (he : IsSmoothChart I e), x ∈ e.source ∧
      Measurable fun x : e.source => ((he.mfderivEquiv x.2 : TangentSpace I (x : M) →L[ℝ] E) ∘L
        ((iso x).toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I (x : M)))) :
    MeasurableFrame I M where
  iso := iso
  measurable_inChart e he S hS := by
    classical
    choose c hc hxc hm using h
    obtain ⟨t, ht, hcov⟩ := TopologicalSpace.countable_cover_nhds fun x =>
      (c x).open_source.mem_nhds (hxc x)
    let D (x : e.source) : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E :=
      (he.mfderivEquiv x.2 : TangentSpace I (x : M) →L[ℝ] E) ∘L
        ((iso x).toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I (x : M))
    have h1 (p : M) : MeasurableSet {x : e.source | (x : M) ∈ (c p).source ∧ D x ∈ S} := by
      let T (x : M) : E →L[ℝ] E := (e.source ∩ (c p).source).piecewise
        (fun x => fderiv ℝ (e ∘ (c p).symm) (c p x)) (fun _ => 0) x
      have hT : Measurable T := by
        refine ContinuousOn.measurable_piecewise ?_ continuousOn_const
          (e.open_source.inter (c p).open_source).measurableSet
        exact ((he.contDiffOn_transition (hc p)).continuousOn_fderiv_of_isOpen
          (isOpen_chartSet _ e.open_source) (by simp)).comp
            ((c p).continuousOn.mono inter_subset_right) fun x hx => mem_chartSet_of_mem hx.2 hx.1
      have h2 := (continuous_fst.clm_comp continuous_snd).measurable.comp
        ((hT.comp measurable_subtypeVal).prodMk (hm p))
      have h3 := MeasurableSet.subtype_image (c p).open_source.measurableSet
        ((e.open_source.measurableSet.preimage measurable_subtypeVal).inter (h2 hS))
      convert h3.preimage (measurable_subtypeVal (p := (· ∈ e.source))) using 1
      have h4 (x : M) (hx : x ∈ e.source) (hx' : x ∈ (c p).source) : D ⟨x, hx⟩ = T x ∘L
          (((hc p).mfderivEquiv hx' : TangentSpace I x →L[ℝ] E) ∘L
            ((iso x).toContinuousLinearEquiv :
              EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I x)) := by
        refine ContinuousLinearMap.ext fun u => ?_
        have h5 : T x = fderiv ℝ (e ∘ (c p).symm) (c p x) := piecewise_eq_of_mem _ _ _ ⟨hx, hx'⟩
        rw [h5]
        exact DFunLike.congr_fun (mvfderiv_eq_fderiv_comp (hc p) e hx') (iso x u)
      ext ⟨x, hx⟩
      constructor
      · rintro ⟨hx', h5⟩
        exact ⟨⟨x, hx'⟩, ⟨hx, (congrArg (· ∈ S) (h4 x hx hx')).mp h5⟩, rfl⟩
      · rintro ⟨⟨x', hx'⟩, ⟨-, h5⟩, rfl⟩
        exact ⟨hx', (congrArg (· ∈ S) (h4 x' hx hx')).mpr h5⟩
    convert MeasurableSet.biUnion ht fun p _ => h1 p using 1
    ext x
    simp only [mem_iUnion, exists_prop]
    refine ⟨fun hx => ?_, fun ⟨p, _, _, h5⟩ => h5⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hcov.ge (mem_univ (x : M)))
    exact ⟨p, hp, hxp, hx⟩

variable (E' E) in
/-- The Euclidean space of the dimension of `E' × E` is the orthogonal sum of two Euclidean spaces
of the dimensions of `E'` and `E`. -/
theorem exists_euclidean_prod [FiniteDimensional ℝ E'] : Nonempty
    (EuclideanSpace ℝ (Fin (finrank ℝ (E' × E))) ≃ₗᵢ[ℝ] WithLp 2
      (EuclideanSpace ℝ (Fin (finrank ℝ E')) × EuclideanSpace ℝ (Fin (finrank ℝ E)))) := by
  have h : finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin (finrank ℝ E')) ×
      EuclideanSpace ℝ (Fin (finrank ℝ E)))) = finrank ℝ (E' × E) := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_prod,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  exact ⟨((stdOrthonormalBasis ℝ _).reindex (finCongr h)).repr.symm⟩

variable [FiniteDimensional ℝ E'] [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun y : N => TangentSpace J y)]
  [RiemannianBundle (fun z : N × M => TangentSpace (J.prod I) z)]

/-- **The product of two measurable frames.** The isometry `K` splits the Euclidean space of the
dimension of `N × M` into two parts. -/
noncomputable def MeasurableFrame.prod [IsManifold J ∞ N] [SecondCountableTopology N]
    [IsManifold I ∞ M] [SecondCountableTopology M]
    [BoundarylessManifold J N] [BoundarylessManifold I M] (hg : IsProdMetric J N I M)
    (K : EuclideanSpace ℝ (Fin (finrank ℝ (E' × E))) ≃ₗᵢ[ℝ] WithLp 2
      (EuclideanSpace ℝ (Fin (finrank ℝ E')) × EuclideanSpace ℝ (Fin (finrank ℝ E))))
    (L' : MeasurableFrame J N) (L : MeasurableFrame I M) : MeasurableFrame (J.prod I) (N × M) :=
  .ofCover (fun z =>
    { (K.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ _)).trans
        ((L'.iso z.1).toLinearEquiv.prodCongr (L.iso z.2).toLinearEquiv) with
      norm_map' := fun u => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        refine (hg.norm_sq z _).trans ?_
        rw [← K.norm_map u, WithLp.prod_norm_sq_eq_of_L2]
        exact congrArg₂ (· ^ 2 + · ^ 2) ((L'.iso z.1).norm_map _) ((L.iso z.2).norm_map _) })
    fun z => by
      have h1 := isSmoothChart_interiorChartAt (I := J) z.1
      have h2 := isSmoothChart_interiorChartAt (I := I) z.2
      refine ⟨_, h1.prod h2, ⟨mem_interiorChartAt_source (I := J) z.1,
        mem_interiorChartAt_source (I := I) z.2⟩, ?_⟩
      set g := interiorChartAt J z.1
      set e := interiorChartAt I z.2
      let p₁ (x : (g.prod e).source) : g.source := ⟨x.1.1, x.2.1⟩
      let p₂ (x : (g.prod e).source) : e.source := ⟨x.1.2, x.2.2⟩
      have hp₁ : Measurable p₁ := (measurable_fst.comp measurable_subtypeVal).subtype_mk
      have hp₂ : Measurable p₂ := (measurable_snd.comp measurable_subtypeVal).subtype_mk
      have h3 := ((L'.measurable_inChart g h1).comp hp₁).prodMk
        ((L.measurable_inChart e h2).comp hp₂)
      let K' : EuclideanSpace ℝ (Fin (finrank ℝ (E' × E))) →L[ℝ]
          EuclideanSpace ℝ (Fin (finrank ℝ E')) × EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
        ((K.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _) :
          EuclideanSpace ℝ (Fin (finrank ℝ (E' × E))) ≃L[ℝ] _) : _ →L[ℝ] _)
      have h4 : Continuous fun T : (EuclideanSpace ℝ (Fin (finrank ℝ E')) →L[ℝ] E') ×
          (EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) => (T.1.prodMap T.2) ∘L K' :=
        (continuous_fst.prod_mapL ℝ continuous_snd).clm_comp continuous_const
      convert h4.measurable.comp h3 using 1
      funext x
      exact ContinuousLinearMap.ext fun u => h1.mfderivEquiv_prod h2 x.2 _

end frame
