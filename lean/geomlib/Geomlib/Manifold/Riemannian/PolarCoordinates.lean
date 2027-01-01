/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.GeodesicExamples
import Geomlib.Manifold.Riemannian.HausdorffVolume
import Geomlib.Manifold.Riemannian.SecondCountable
import Geomlib.MeasureTheory.SpherePolar

/-!
# Geodesic polar coordinates

`e` is a smooth map from the tangent space at `p` to the manifold, usually the exponential map.

## Main definitions

* `segmentDomain`: the vectors `w` such that the geodesic `t ↦ e (t w)` is minimal on an interval
  that is longer than `[0, 1]`: the domain inside the cut locus.
* `HasCutLocus`: `e` is an injective local diffeomorphism of `segmentDomain e`, and the rest of the
  manifold has the measure `0`.
* `polarDensity`, `polarMeasure`, `rayMean`: the volume in polar coordinates, and means over the
  distance spheres.
* `GeodesicPolarCoordinates n`: the statement of the textbook theorem on the exponential map, the
  cut locus and the equation of Riccati, for all complete manifolds of dimension `n`.

## Main statements

* `continuous_jacobianAt`: the Jacobian of a smooth map is continuous.
* `lintegral_image_jacobianAt`: the formula for the change of variables.
* `lintegral_image_le_lintegral_abs_det_fderiv_mul`, `vol_image_le_lintegral_jacobianAt`: the change
  of variables with `≤` for maps that need not be injective.
* `IsExpAt.dist_le`, `IsExpAt.dist_eq`, `IsExpAt.smul_mem_segmentDomain`: a geodesic has constant
  speed, the distance to `p` is the norm inside the cut locus, and this domain is star-shaped.
* `HasCutLocus.integral_eq_segmentDomain`, `HasCutLocus.integral_polar`,
  `HasCutLocus.integral_dist_mul`: integrals inside the cut locus and in polar coordinates.
* `segmentDomain_vectorSpace`, `hasCutLocus_vectorSpace`: a Euclidean space.
-/

open Set Filter Module Bundle MeasureTheory Metric MetricMeasure
open scoped Manifold Topology ContDiff ENNReal NNReal

noncomputable section

universe w

/-! ### The change of variables with `≤` -/

/-- **Integrals over an image**, with `≤` for a map that need not be injective. The function `g`
need not be measurable. -/
theorem lintegral_image_le_lintegral_abs_det_fderiv_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {s : Set E} {f : E → E} {f' : E → E →L[ℝ] E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (g : E → ℝ≥0∞) :
    ∫⁻ x in f '' s, g x ∂μ ≤ ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * g (f x) ∂μ := by
  have hf : ContinuousOn f s := fun x hx => (hf' x hx).continuousWithinAt
  have hd : AEMeasurable (fun x => ENNReal.ofReal |(f' x).det|) (μ.restrict s) :=
    aemeasurable_ofReal_abs_det_fderivWithin μ hs hf'
  have hfm : AEMeasurable f ((μ.restrict s).withDensity fun x => ENNReal.ofReal |(f' x).det|) :=
    (hf.aemeasurable hs).mono_ac (withDensity_absolutelyContinuous _ _)
  have h1 : μ.restrict (f '' s) ≤
      ((μ.restrict s).withDensity fun x => ENNReal.ofReal |(f' x).det|).map f := by
    refine Measure.le_iff.2 fun B hB => ?_
    have h2 : B ∩ f '' s = f '' (s ∩ f ⁻¹' B) := by rw [inter_comm, image_inter_preimage]
    rw [Measure.restrict_apply hB, h2, Measure.map_apply_of_aemeasurable hfm hB,
      withDensity_apply', Measure.restrict_restrict' hs, inter_comm (f ⁻¹' B)]
    exact addHaar_image_le_lintegral_abs_det_fderiv μ (hf.measurableSet_inter_preimage hs hB)
      fun x hx => (hf' x hx.1).mono inter_subset_left
  calc ∫⁻ x in f '' s, g x ∂μ
      ≤ ∫⁻ x, g x ∂((μ.restrict s).withDensity fun x => ENNReal.ofReal |(f' x).det|).map f :=
        lintegral_mono' h1 le_rfl
    _ ≤ ∫⁻ x, g (f x) ∂(μ.restrict s).withDensity fun x => ENNReal.ofReal |(f' x).det| :=
        lintegral_map_le _ hfm
    _ = _ := lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hd
        (.of_forall fun _ => ENNReal.ofReal_lt_top) _

/-! ### The Jacobian in a chart -/

section jacobian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  {p : M} {e : TangentSpace (𝓡 n) p → M}
  (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p)
  {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

omit [IsManifold (𝓡 n) ∞ M] in
theorem jacobianAt_nonneg (e : TangentSpace (𝓡 n) p → M) (w : TangentSpace (𝓡 n) p) :
    0 ≤ jacobianAt (𝓡 n) e w := Real.sqrt_nonneg _

/-- The orthonormal basis of the Euclidean space that `ι` maps to the basis in the definition of the
Jacobian. -/
private def jacBasis : OrthonormalBasis (Fin (finrank ℝ (TangentSpace (𝓡 n) p))) ℝ
    (EuclideanSpace ℝ (Fin n)) :=
  (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)).map ι.symm

variable {ι}

omit [IsManifold (𝓡 n) ∞ M] in
/-- A smooth map from a tangent space, in a smooth chart. -/
theorem contDiffAt_chart_comp
    (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e) (hc : IsSmoothChart (𝓡 n) c)
    {w : EuclideanSpace ℝ (Fin n)} (hw : e (ι w) ∈ c.source) :
    ContDiffAt ℝ ∞ (c ∘ e ∘ ι) w := by
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, TangentSpace (𝓡 n) p) ∞ ι w :=
    ι.toContinuousLinearEquiv.contDiff.contMDiff w
  exact ((hc.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hw)).comp w
    ((he (ι w)).comp w h1)).contDiffAt

omit [IsManifold (𝓡 n) ∞ M] in
/-- **The Jacobian in a chart**: the determinant of the derivative times the density of the
metric. -/
theorem jacobianAt_eq
    (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e) (hc : IsSmoothChart (𝓡 n) c)
    {w : EuclideanSpace ℝ (Fin n)} (hw : e (ι w) ∈ c.source) :
    jacobianAt (𝓡 n) e (ι w) = |(fderiv ℝ (c ∘ e ∘ ι) w).det| *
      (metricInChart (𝓡 n) c (c (e (ι w)))).gramDensity (jacBasis ι).toBasis := by
  rw [← ContinuousLinearMap.gramDensity_comp, jacobianAt, ContinuousLinearMap.gramDensity]
  congr 2
  ext i j
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, TangentSpace (𝓡 n) p) ι w :=
    ι.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (ι w) :=
    he.mdifferentiableAt (by simp)
  have key : ∀ u : EuclideanSpace ℝ (Fin n), fderiv ℝ (c ∘ e ∘ ι) w u =
      hc.mfderivEquiv hw (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (ι w) (ι u)) := by
    intro u
    have h3 := mfderiv_comp w (hc.mdifferentiableAt hw) (h2.comp w h1)
    have h4 := mfderiv_comp w h2 h1
    rw [h4, mfderiv_eq_fderiv] at h3
    have h5 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, TangentSpace (𝓡 n) p) ι w :
        EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) p) =
        (ι.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) p) := by
      rw [mfderiv_eq_fderiv]
      exact ι.toContinuousLinearEquiv.fderiv
    rw [h5] at h3
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u) h3
  rw [Matrix.of_apply, Matrix.of_apply, metricInChart_apply_chart hc hw, key, key,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  simp [jacBasis]

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
  fun x : M => TangentSpace (𝓡 n) x]

/-- The Jacobian of a smooth map is continuous. -/
theorem continuous_jacobianAt (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e) :
    Continuous (jacobianAt (𝓡 n) e) := by
  let ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).equiv
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)) (Equiv.refl _)
  have key : Continuous fun w => jacobianAt (𝓡 n) e (ι w) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    have hx := mem_interiorChartAt_source (I := 𝓡 n) (e (ι w))
    have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) (e (ι w))
    set c := interiorChartAt (𝓡 n) (e (ι w))
    have hψ : Continuous (e ∘ ι) := he.continuous.comp ι.continuous
    have h1 : ContinuousAt (fun w => |(fderiv ℝ (c ∘ e ∘ ι) w).det| *
        (metricInChart (𝓡 n) c (c (e (ι w)))).gramDensity (jacBasis ι).toBasis) w := by
      refine ContinuousAt.mul (ContinuousAt.abs ?_) ?_
      · exact ContinuousLinearMap.continuous_det.continuousAt.comp
          ((contDiffAt_chart_comp he hc hx).continuousAt_fderiv (by simp))
      · have h2 := (ContinuousLinearMap.continuousOn_gramDensity
          (continuousOn_metricInChart_apply hc) (jacBasis ι).toBasis).continuousAt
            (c.open_target.mem_nhds (c.map_source hx))
        exact h2.comp (f := fun w => c (e (ι w)))
          ((c.continuousAt hx).comp (f := e ∘ ι) hψ.continuousAt)
    refine h1.congr ?_
    filter_upwards [hψ.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)] with y hy
    exact (jacobianAt_eq he hc hy).symm
  have h2 : jacobianAt (𝓡 n) e = (fun w => jacobianAt (𝓡 n) e (ι w)) ∘ ι.symm := by
    funext w
    simp
  rw [h2]
  exact key.comp ι.symm.continuous

omit [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) fun x : M => TangentSpace (𝓡 n) x] in
/-- A measurable set is divided into countably many measurable pieces that a continuous map to the
manifold maps to one chart each. -/
private theorem exists_disjoint_charts [SecondCountableTopology M]
    {ψ : EuclideanSpace ℝ (Fin n) → M} (hψ : Continuous ψ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    ∃ (c : ℕ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
      (B : ℕ → Set (EuclideanSpace ℝ (Fin n))), (∀ k, IsSmoothChart (𝓡 n) (c k)) ∧
      (∀ k, MeasurableSet (B k)) ∧ Pairwise (Function.onFun Disjoint B) ∧ ⋃ k, B k = S ∧
      ∀ k, B k ⊆ ψ ⁻¹' (c k).source := by
  obtain ⟨s, hs, hsU⟩ := exists_countable_cover_interiorChartAt (I := 𝓡 n) (M := M)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have h0 : IsEmpty M := by
      rw [biUnion_empty] at hsU
      exact univ_eq_empty_iff.1 hsU.symm
    exact h0.elim (ψ 0)
  obtain ⟨x, rfl⟩ := hs.exists_eq_range hne
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k =>
    ψ ⁻¹' (interiorChartAt (𝓡 n) (x k)).source
  have hA : ∀ k, MeasurableSet (A k) := fun k =>
    ((interiorChartAt (𝓡 n) (x k)).open_source.preimage hψ).measurableSet
  refine ⟨fun k => interiorChartAt (𝓡 n) (x k), fun k => S ∩ disjointed A k,
    fun k => isSmoothChart_interiorChartAt (x k), fun k => hS.inter (.disjointed hA k),
    fun i j hij => ((disjoint_disjointed A) hij).mono inter_subset_right inter_subset_right, ?_,
    fun k => inter_subset_right.trans (disjointed_subset A k)⟩
  rw [← inter_iUnion, iUnion_disjointed, inter_eq_left]
  intro w _
  have h1 : ψ w ∈ ⋃ x' ∈ range x, (interiorChartAt (𝓡 n) x').source := hsU ▸ mem_univ _
  simpa [A] using h1

/-- **The formula for the change of variables** for a smooth map `e` from a tangent space to the
manifold that is injective on the measurable set `S`; `e` may have critical points. -/
theorem lintegral_image_jacobianAt [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) (hi : InjOn (e ∘ ι) S)
    (f : M → ℝ≥0∞) : ∫⁻ x in (e ∘ ι) '' S, f x ∂riemannianVolume (𝓡 n) M =
      ∫⁻ w in S, ENNReal.ofReal (jacobianAt (𝓡 n) e (ι w)) * f (e (ι w)) := by
  have hψ : Continuous (e ∘ ι) := he.continuous.comp ι.continuous
  have him : ∀ {A : Set (EuclideanSpace ℝ (Fin n))}, MeasurableSet A → A ⊆ S →
      MeasurableSet ((e ∘ ι) '' A) := fun hA hAS =>
    hA.image_of_continuousOn_injOn hψ.continuousOn (hi.mono hAS)
  -- a part of `S` that is mapped to one chart
  have key : ∀ {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}, IsSmoothChart (𝓡 n) c →
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → A ⊆ S →
      A ⊆ (e ∘ ι) ⁻¹' c.source → ∫⁻ x in (e ∘ ι) '' A, f x ∂riemannianVolume (𝓡 n) M =
        ∫⁻ w in A, ENNReal.ofReal (jacobianAt (𝓡 n) e (ι w)) * f (e (ι w)) := by
    intro c hc A hA hAS hAc
    have h1 : (e ∘ ι) '' A ⊆ c.source := image_subset_iff.2 hAc
    have h2 : ∫⁻ x in (e ∘ ι) '' A, f x ∂riemannianVolume (𝓡 n) M =
        ∫⁻ x in c.source, ((e ∘ ι) '' A).indicator f x ∂riemannianVolume (𝓡 n) M := by
      rw [lintegral_indicator (him hA hAS), Measure.restrict_restrict (him hA hAS),
        inter_eq_self_of_subset_left h1]
    have h3 : (c ∘ e ∘ ι) '' A ⊆ c.target := by
      rintro _ ⟨w, hw, rfl⟩
      exact c.map_source (hAc hw)
    have hi' : InjOn (c ∘ e ∘ ι) A := fun a ha b hb hab =>
      hi (hAS ha) (hAS hb) (c.injOn (hAc ha) (hAc hb) hab)
    have h4 : MeasurableSet ((c ∘ e ∘ ι) '' A) := by
      refine hA.image_of_continuousOn_injOn (fun w hw => ?_) hi'
      exact ((contDiffAt_chart_comp he hc (hAc hw)).continuousAt).continuousWithinAt
    rw [h2, setLIntegral_riemannianVolume_basis hc (jacBasis ι).toBasis,
      OrthonormalBasis.addHaar_eq_volume]
    have h5 : ∀ y ∈ c.target, ENNReal.ofReal ((metricInChart (𝓡 n) c y).gramDensity
        (jacBasis ι).toBasis) * ((e ∘ ι) '' A).indicator f (c.symm y) =
        ((c ∘ e ∘ ι) '' A).indicator (fun y => ENNReal.ofReal ((metricInChart (𝓡 n) c
          y).gramDensity (jacBasis ι).toBasis) * f (c.symm y)) y := by
      intro y hy
      by_cases h : y ∈ (c ∘ e ∘ ι) '' A
      · obtain ⟨w, hw, rfl⟩ := h
        have h6 : c.symm ((c ∘ e ∘ ι) w) = (e ∘ ι) w := c.left_inv (hAc hw)
        rw [indicator_of_mem (mem_image_of_mem _ hw), h6, indicator_of_mem
          (mem_image_of_mem _ hw)]
      · rw [indicator_of_notMem h, indicator_of_notMem, mul_zero]
        rintro ⟨w, hw, hwy⟩
        exact h ⟨w, hw, by rw [Function.comp_apply, hwy, c.right_inv hy]⟩
    rw [setLIntegral_congr_fun c.open_target.measurableSet h5, lintegral_indicator h4,
      Measure.restrict_restrict h4, inter_eq_self_of_subset_left h3,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA (fun w hw =>
        ((contDiffAt_chart_comp he hc (hAc hw)).differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt) hi']
    refine setLIntegral_congr_fun hA fun w hw => ?_
    have h6 : c.symm ((c ∘ e ∘ ι) w) = e (ι w) := c.left_inv (hAc hw)
    rw [h6, jacobianAt_eq he hc (hAc hw), ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
    rfl
  -- a countable cover by charts, and the disjoint parts of `S`
  obtain ⟨c, B, hc, hB, hBd, hBS, hBc⟩ := exists_disjoint_charts hψ hS
  have hBS' : ∀ k, B k ⊆ S := fun k => hBS ▸ subset_iUnion B k
  have hId : Pairwise (Function.onFun Disjoint fun k => (e ∘ ι) '' B k) := fun i j hij =>
    disjoint_image_image fun a ha b hb hab =>
      disjoint_left.1 (hBd hij) ha (hi (hBS' i ha) (hBS' j hb) hab ▸ hb)
  conv_lhs => rw [← hBS, image_iUnion, lintegral_iUnion (fun k => him (hB k) (hBS' k)) hId]
  conv_rhs => rw [← hBS, lintegral_iUnion hB hBd]
  exact tsum_congr fun k => key (hc k) _ (hB k) (hBS' k) (hBc k)

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
  fun x : M => TangentSpace (𝓡 n) x] in
/-- The volume of a subset of a chart is at most the integral of the density over its image in the
chart; the subset need not be measurable. -/
private theorem riemannianVolume_le_setLIntegral [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (hc : IsSmoothChart (𝓡 n) c) {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] (b : OrthonormalBasis ι' ℝ (EuclideanSpace ℝ (Fin n))) {N : Set M}
    (hN : N ⊆ c.source) : riemannianVolume (𝓡 n) M N ≤
      ∫⁻ y in c '' N, ENNReal.ofReal ((metricInChart (𝓡 n) c y).gramDensity b.toBasis) := by
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity fun y =>
    ENNReal.ofReal ((metricInChart (𝓡 n) c y).gramDensity b.toBasis) with hμ
  set G := toMeasurable μ (c '' N)
  have hG : MeasurableSet (c.source ∩ c ⁻¹' G) := ContinuousOn.measurableSet_inter_preimage
    c.continuousOn c.open_source.measurableSet (measurableSet_toMeasurable _ _)
  calc riemannianVolume (𝓡 n) M N
      ≤ riemannianVolume (𝓡 n) M (c.source ∩ c ⁻¹' G) := measure_mono fun x hx =>
        ⟨hN hx, subset_toMeasurable μ _ (mem_image_of_mem c hx)⟩
    _ = μ (c.symm.source ∩ c.symm ⁻¹' (c.source ∩ c ⁻¹' G)) := by
        rw [← Measure.restrict_eq_self (riemannianVolume (𝓡 n) M) inter_subset_left,
          riemannianVolume_restrict_source hc, chartVolume_eq c b.toBasis,
          OpenPartialHomeomorph.chartMeasure_apply hG, b.addHaar_eq_volume]
    _ ≤ μ G := measure_mono fun y hy => by
        have := hy.2.2
        rwa [mem_preimage, c.right_inv hy.1] at this
    _ = _ := by rw [measure_toMeasurable, hμ, withDensity_apply']

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
  fun x : M => TangentSpace (𝓡 n) x] in
/-- **The change of variables with `≤`** for a smooth map `e` from a tangent space to the manifold
that need not be injective. -/
theorem riemannianVolume_image_le_lintegral_jacobianAt [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    riemannianVolume (𝓡 n) M ((e ∘ ι) '' S) ≤
      ∫⁻ w in S, ENNReal.ofReal (jacobianAt (𝓡 n) e (ι w)) := by
  obtain ⟨c, B, hc, hB, hBd, hBS, hBc⟩ :=
    exists_disjoint_charts (he.continuous.comp ι.continuous) hS
  conv_lhs => rw [← hBS, image_iUnion]
  conv_rhs => rw [← hBS, lintegral_iUnion hB hBd]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun k => ?_)
  have h1 := riemannianVolume_le_setLIntegral (hc k) (jacBasis ι) (image_subset_iff.2 (hBc k))
  rw [← image_comp] at h1
  refine h1.trans ?_
  refine (lintegral_image_le_lintegral_abs_det_fderiv_mul volume (hB k) (fun w hw =>
    ((contDiffAt_chart_comp he (hc k) (hBc k hw)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) _).trans_eq (setLIntegral_congr_fun (hB k) ?_)
  intro w hw
  beta_reduce
  rw [jacobianAt_eq he (hc k) (hBc k hw), ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

end jacobian

/-! ### The interior of the cut locus -/

section cut

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

/-- The vectors `w` for which the geodesic `t ↦ e (t w)` is minimal on `[0, s]` for some `s > 1`:
the domain inside the cut locus. -/
def segmentDomain {p : M} (e : TangentSpace (𝓡 n) p → M) : Set (TangentSpace (𝓡 n) p) :=
  {w | ∃ s : ℝ, 1 < s ∧ dist p (e (s • w)) = s * ‖w‖}

/-- **The cut locus**: `e` is an injective local diffeomorphism of `segmentDomain e`, and the rest
of the manifold has the measure `0`. -/
structure HasCutLocus [MeasurableSpace M] [BorelSpace M] {p : M} (e : TangentSpace (𝓡 n) p → M) :
    Prop where
  isOpen : IsOpen (segmentDomain e)
  injOn : InjOn e (segmentDomain e)
  jacobian_pos : ∀ w ∈ segmentDomain e, 0 < jacobianAt (𝓡 n) e w
  measure_compl : vol n M (e '' segmentDomain e)ᶜ = 0

variable {p : M} {e : TangentSpace (𝓡 n) p → M}

/-- The geodesic `t ↦ e (t v)` has the speed `|v|`. -/
theorem IsExpAt.norm_velocity (he : IsExpAt (𝓡 n) p e) (v : TangentSpace (𝓡 n) p) (t : ℝ) :
    ‖velocity (𝓡 n) (fun t : ℝ => e (t • v)) t‖ = ‖v‖ := by
  rw [(he.isGeodesic v).norm_velocity_eq t 0]
  have h0 : e ((0 : ℝ) • v) = p := by rw [zero_smul, he.map_zero]
  have h1 := TangentSpace.inner_congr_point (I := 𝓡 n) h0
    (velocity (𝓡 n) (fun t : ℝ => e (t • v)) 0) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) 0)
  have h2 : inner ℝ (E := TangentSpace (𝓡 n) p) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) 0)
      (velocity (𝓡 n) (fun t : ℝ => e (t • v)) 0) = inner ℝ v v :=
    congrArg (fun u : EuclideanSpace ℝ (Fin n) => inner ℝ (E := TangentSpace (𝓡 n) p) u u)
      (he.velocity_zero v)
  rw [h2] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (((real_inner_self_eq_norm_sq _).symm.trans h1).trans (real_inner_self_eq_norm_sq _))

variable [IsRiemannianManifold (𝓡 n) M]

/-- The geodesic `t ↦ e (t v)` does not enlarge distances by more than the factor `|v|`. -/
theorem IsExpAt.dist_le (he : IsExpAt (𝓡 n) p e) (v : TangentSpace (𝓡 n) p) {a b : ℝ}
    (hab : a ≤ b) : dist (e (a • v)) (e (b • v)) ≤ (b - a) * ‖v‖ := by
  have hγ := (he.isGeodesic v).1
  have h1 : edist (e (a • v)) (e (b • v)) ≤ ENNReal.ofReal ((b - a) * ‖v‖) := by
    rw [IsRiemannianManifold.out (I := 𝓡 n)]
    refine (Manifold.riemannianEDist_le_pathELength (γ := fun t : ℝ => e (t • v))
      (hγ.of_le (by simp)).contMDiffOn rfl rfl hab).trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have h2 : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => e (t • v)) t 1‖ₑ =
        ENNReal.ofReal ‖v‖ := fun t => by
      rw [← ofReal_norm]
      exact congrArg ENNReal.ofReal (he.norm_velocity v t)
    simp only [h2]
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, mul_comm,
      ← ENNReal.ofReal_mul (sub_nonneg.2 hab)]
  rw [edist_dist] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 hab) (norm_nonneg _))).1 h1

theorem IsExpAt.dist_le_norm (he : IsExpAt (𝓡 n) p e) (w : TangentSpace (𝓡 n) p) :
    dist p (e w) ≤ ‖w‖ := by
  simpa [he.map_zero] using he.dist_le w zero_le_one

/-- If the geodesic is minimal on `[0, s]`, it is minimal on `[0, t]` for `t ≤ s`. -/
theorem IsExpAt.dist_eq_of_le (he : IsExpAt (𝓡 n) p e) {w : TangentSpace (𝓡 n) p} {s t : ℝ}
    (h0 : 0 ≤ t) (hts : t ≤ s) (h : dist p (e (s • w)) = s * ‖w‖) :
    dist p (e (t • w)) = t * ‖w‖ := by
  refine le_antisymm ?_ ?_
  · have h1 := he.dist_le_norm (t • w)
    rwa [norm_smul, Real.norm_of_nonneg h0] at h1
  · have h1 := dist_triangle p (e (t • w)) (e (s • w))
    have h2 := he.dist_le w hts
    linarith

/-- Inside the cut locus the distance to `p` is the norm. -/
theorem IsExpAt.dist_eq (he : IsExpAt (𝓡 n) p e) {w : TangentSpace (𝓡 n) p}
    (hw : w ∈ segmentDomain e) : dist p (e w) = ‖w‖ := by
  obtain ⟨s, hs, h⟩ := hw
  simpa using he.dist_eq_of_le zero_le_one hs.le h

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] in
theorem zero_mem_segmentDomain (h0 : e 0 = p) : (0 : TangentSpace (𝓡 n) p) ∈ segmentDomain e :=
  ⟨2, one_lt_two, by simp [h0]⟩

/-- **The domain inside the cut locus is star-shaped.** -/
theorem IsExpAt.smul_mem_segmentDomain (he : IsExpAt (𝓡 n) p e) {w : TangentSpace (𝓡 n) p}
    (hw : w ∈ segmentDomain e) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : c • w ∈ segmentDomain e := by
  obtain ⟨s, hs, h⟩ := hw
  have hs0 : 0 < s := one_pos.trans hs
  refine ⟨s, hs, ?_⟩
  rw [smul_smul, norm_smul, Real.norm_of_nonneg h0, ← mul_assoc]
  exact he.dist_eq_of_le (by positivity) (mul_le_of_le_one_right hs0.le h1) h

/-! ### Integrals in polar coordinates -/

variable [MeasurableSpace M] [BorelSpace M]

/-- **The volume in the coordinates of the exponential map**, inside the cut locus. -/
theorem HasCutLocus.lintegral_eq (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p) (f : M → ℝ≥0∞) :
    ∫⁻ x, f x ∂vol n M = ∫⁻ w in ι ⁻¹' segmentDomain e,
      ENNReal.ofReal (jacobianAt (𝓡 n) e (ι w)) * f (e (ι w)) := by
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  have hS : MeasurableSet (ι ⁻¹' segmentDomain e) :=
    (hc.isOpen.preimage ι.continuous).measurableSet
  have h1 : (e ∘ ι) '' (ι ⁻¹' segmentDomain e) = e '' segmentDomain e := by
    rw [image_comp, image_preimage_eq _ ι.surjective]
  have h2 : (vol n M).restrict (e '' segmentDomain e) = vol n M :=
    Measure.restrict_eq_self_of_ae_mem hc.measure_compl
  have h3 := lintegral_image_jacobianAt he.contMDiff hS
    (hc.injOn.comp ι.injective.injOn fun _ hw => hw) f
  rwa [h1, ← vol_eq_riemannianVolume, h2] at h3

/-- **The change of variables with `≤`** for a smooth map that need not be injective. -/
theorem vol_image_le_lintegral_jacobianAt [SecondCountableTopology M]
    (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) :
    vol n M ((e ∘ ι) '' B) ≤ ∫⁻ x in B, ENNReal.ofReal (jacobianAt (𝓡 n) e (ι x)) := by
  rw [vol_eq_riemannianVolume]
  exact riemannianVolume_image_le_lintegral_jacobianAt he hB

/-- The function `t^{n-1} J(t v)` on `sphere × ℝ`, and `0` from the cut point on. -/
def polarDensity (e : TangentSpace (𝓡 n) p → M)
    (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p)
    (z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ) : ℝ :=
  z.2 ^ (n - 1) * (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (z.2 • ι z.1)

omit [IsRiemannianManifold (𝓡 n) M] in
theorem HasCutLocus.measurable_indicator (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p) :
    Measurable fun w : EuclideanSpace ℝ (Fin n) =>
      (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (ι w) :=
  Measurable.indicator (f := fun w => jacobianAt (𝓡 n) e (ι w)) (s := ι ⁻¹' segmentDomain e)
    ((continuous_jacobianAt he.contMDiff).comp ι.continuous).measurable
    (hc.isOpen.preimage ι.continuous).measurableSet

omit [IsRiemannianManifold (𝓡 n) M] in
theorem HasCutLocus.measurable_polarDensity (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p) :
    Measurable (polarDensity e ι) := by
  have h1 : Continuous fun z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ =>
      z.2 • (z.1 : EuclideanSpace ℝ (Fin n)) := by fun_prop
  have h2 := (hc.measurable_indicator he ι).comp h1.measurable
  simp only [Function.comp_def, map_smul] at h2
  exact (measurable_snd.pow_const _).mul h2

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M]
  [BorelSpace M] in
theorem polarDensity_nonneg (e : TangentSpace (𝓡 n) p → M)
    (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p)
    {z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ} (hz : 0 ≤ z.2) : 0 ≤ polarDensity e ι z :=
  mul_nonneg (pow_nonneg hz _) (indicator_nonneg (fun _ _ => jacobianAt_nonneg e _) _)

/-- **The volume in polar coordinates**, as a measure on `sphere × ℝ`. -/
def polarMeasure (e : TangentSpace (𝓡 n) p → M)
    (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p) :
    Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
    (volume.restrict (Ioi 0))).withDensity fun z => ENNReal.ofReal (polarDensity e ι z)

/-- The map `(v, t) ↦ e (t v)`. -/
def polarMap (e : TangentSpace (𝓡 n) p → M)
    (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p)
    (z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ) : M := e (z.2 • ι z.1)

omit [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold (𝓡 n) M] in
theorem IsExpAt.continuous_polarMap (he : IsExpAt (𝓡 n) p e)
    (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p) : Continuous (polarMap e ι) := by
  have h1 : Continuous fun z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ =>
      z.2 • (z.1 : EuclideanSpace ℝ (Fin n)) := by fun_prop
  have h2 := he.contMDiff.continuous.comp (ι.continuous.comp h1)
  simp only [Function.comp_def, map_smul] at h2
  exact h2

/-- **The volume in polar coordinates.** -/
theorem HasCutLocus.map_polarMeasure (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e) (hn : 0 < n)
    (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p) :
    (polarMeasure e ι).map (polarMap e ι) = vol n M := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [finrank_euclideanSpace_fin])
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm := (he.continuous_polarMap ι).measurable
  have hfm : Measurable fun z => f (polarMap e ι z) := hf.comp hm
  have hS : MeasurableSet (ι ⁻¹' segmentDomain e) :=
    (hc.isOpen.preimage ι.continuous).measurableSet
  rw [lintegral_map hf hm, polarMeasure, lintegral_withDensity_eq_lintegral_mul₀
    (hc.measurable_polarDensity he ι).ennreal_ofReal.aemeasurable hfm.aemeasurable,
    hc.lintegral_eq he ι f, ← lintegral_indicator hS]
  have hF : Measurable ((ι ⁻¹' segmentDomain e).indicator fun w =>
      ENNReal.ofReal (jacobianAt (𝓡 n) e (ι w)) * f (e (ι w))) := by
    refine Measurable.indicator (.mul ?_ ?_) hS
    · exact ((continuous_jacobianAt he.contMDiff).comp ι.continuous).measurable.ennreal_ofReal
    · exact hf.comp (he.contMDiff.continuous.comp ι.continuous).measurable
  rw [lintegral_eq_lintegral_sphere_prod volume hF, finrank_euclideanSpace_fin]
  have h0 : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
      (volume.restrict (Ioi (0 : ℝ))), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  refine lintegral_congr_ae ?_
  filter_upwards [h0] with z hz
  simp only [Pi.mul_apply, polarDensity, polarMap]
  rw [ENNReal.ofReal_mul (pow_nonneg hz.le _), mul_assoc]
  congr 1
  by_cases h : z.2 • ι z.1 ∈ segmentDomain e
  · rw [indicator_of_mem h, indicator_of_mem (by simpa using h), map_smul]
  · rw [indicator_of_notMem h, indicator_of_notMem (by simpa using h), ENNReal.ofReal_zero,
      zero_mul]

/-- Integrals in polar coordinates, for functions with values in `[0, ∞]`. -/
theorem HasCutLocus.lintegral_polar (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e) (hn : 0 < n)
    (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p) {f : M → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, f x ∂vol n M =
      ∫⁻ v, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (polarDensity e ι (v, t)) *
        f (polarMap e ι (v, t))) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hm := (he.continuous_polarMap ι).measurable
  have hfm : Measurable fun z => f (polarMap e ι z) := hf.comp hm
  have hd := (hc.measurable_polarDensity he ι).ennreal_ofReal
  rw [← hc.map_polarMeasure he hn ι, lintegral_map hf hm, polarMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ hd.aemeasurable hfm.aemeasurable,
    lintegral_prod _ (hd.mul hfm).aemeasurable]
  rfl

section real

variable (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e) (hn : 0 < n)
  (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p)

include hc he hn in
/-- A function is integrable if and only if it is integrable in polar coordinates. -/
theorem HasCutLocus.integrable_polar_iff {f : M → ℝ} (hf : AEStronglyMeasurable f (vol n M)) :
    Integrable f (vol n M) ↔ Integrable (fun z => polarDensity e ι z * f (polarMap e ι z))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod (volume.restrict (Ioi 0))) := by
  have hm := (he.continuous_polarMap ι).measurable
  have hd := (hc.measurable_polarDensity he ι).ennreal_ofReal
  have h0 : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
      (volume.restrict (Ioi (0 : ℝ))), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  rw [← hc.map_polarMeasure he hn ι] at hf ⊢
  rw [integrable_map_measure hf hm.aemeasurable, polarMeasure,
    integrable_withDensity_iff_integrable_smul' hd (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [h0] with z hz
  rw [ENNReal.toReal_ofReal (polarDensity_nonneg e ι hz.le), smul_eq_mul]
  rfl

include hc he hn in
/-- **Integrals in polar coordinates.** -/
theorem HasCutLocus.integral_polar {f : M → ℝ} (hf : Integrable f (vol n M)) :
    ∫ x, f x ∂vol n M = ∫ z, polarDensity e ι z * f (polarMap e ι z)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod (volume.restrict (Ioi 0)) := by
  have hm := (he.continuous_polarMap ι).measurable
  have hd := (hc.measurable_polarDensity he ι).ennreal_ofReal
  have h0 : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
      (volume.restrict (Ioi (0 : ℝ))), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have h1 := hf.aestronglyMeasurable
  rw [← hc.map_polarMeasure he hn ι] at h1
  conv_lhs => rw [← hc.map_polarMeasure he hn ι]
  rw [integral_map hm.aemeasurable h1, polarMeasure,
    integral_withDensity_eq_integral_toReal_smul hd (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [h0] with z hz
  rw [ENNReal.toReal_ofReal (polarDensity_nonneg e ι hz.le), smul_eq_mul]

include hc he in
/-- **Integration inside the cut locus.** -/
theorem HasCutLocus.integral_eq_segmentDomain {f : M → ℝ} (hf : Integrable f (vol n M)) :
    ∫ x, f x ∂vol n M = ∫ w : EuclideanSpace ℝ (Fin n),
      (segmentDomain e).indicator (fun w => f (e w) * jacobianAt (𝓡 n) e w) (ι w) := by
  have hS : MeasurableSet (ι ⁻¹' segmentDomain e) :=
    (hc.isOpen.preimage ι.continuous).measurableSet
  have hψ : Measurable (e ∘ ι) := (he.contMDiff.continuous.comp ι.continuous).measurable
  have hJ : Measurable fun w => ENNReal.ofReal (jacobianAt (𝓡 n) e (ι w)) :=
    ((continuous_jacobianAt he.contMDiff).comp ι.continuous).measurable.ennreal_ofReal
  have h1 : (((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (ι ⁻¹' segmentDomain e)).withDensity fun w => ENNReal.ofReal (jacobianAt (𝓡 n) e (ι w))).map
        (e ∘ ι) = vol n M := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have h2 : Measurable fun w => f ((e ∘ ι) w) := hf.comp hψ
    rw [lintegral_map hf hψ, lintegral_withDensity_eq_lintegral_mul₀ hJ.aemeasurable
      h2.aemeasurable, hc.lintegral_eq he ι f]
    rfl
  have h3 := hf.aestronglyMeasurable
  rw [← h1] at h3
  conv_lhs => rw [← h1]
  rw [integral_map hψ.aemeasurable h3, integral_withDensity_eq_integral_toReal_smul hJ
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_indicator hS]
  refine integral_congr_ae (.of_forall fun w => ?_)
  by_cases h : ι w ∈ segmentDomain e
  · beta_reduce
    rw [indicator_of_mem h, indicator_of_mem (show w ∈ ι ⁻¹' segmentDomain e from h),
      ENNReal.toReal_ofReal (jacobianAt_nonneg e _), smul_eq_mul, mul_comm]
    rfl
  · beta_reduce
    rw [indicator_of_notMem h, indicator_of_notMem (show w ∉ ι ⁻¹' segmentDomain e from h)]

/-- **The mean over the sphere of radius `t`**, with the density of the volume: the mean over the
unit vectors `v` of `f(e(t v)) J(t v)`, where the function is `0` from the cut point on. -/
def rayMean (e : TangentSpace (𝓡 n) p → M)
    (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p) (f : M → ℝ) (t : ℝ) : ℝ :=
  ⨍ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    (segmentDomain e).indicator (fun w => f (e w) * jacobianAt (𝓡 n) e w) (t • ι v)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

theorem toSphere_real_univ (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ = n * omega n := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, omega]

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M]
  [BorelSpace M] in
theorem integral_sphere_eq (hn : 0 < n) (f : M → ℝ) (t : ℝ) :
    ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (segmentDomain e).indicator (fun w => f (e w) * jacobianAt (𝓡 n) e w) (t • ι v)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      n * omega n * rayMean e ι f t := by
  have h1 : (n : ℝ) * omega n ≠ 0 := (mul_pos (by exact_mod_cast hn) (omega_pos n)).ne'
  rw [rayMean, average_eq, toSphere_real_univ, smul_eq_mul, mul_inv_cancel_left₀ h1]

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M]
  [BorelSpace M] in
theorem rayMean_nonneg {f : M → ℝ} (hf : ∀ x, 0 ≤ f x) (t : ℝ) : 0 ≤ rayMean e ι f t := by
  rw [rayMean, average_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun v =>
    indicator_nonneg (fun w _ => mul_nonneg (hf _) (jacobianAt_nonneg e _)) _)

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M]
  [BorelSpace M] in
theorem rayMean_const_mul (c : ℝ) (f : M → ℝ) (t : ℝ) :
    rayMean e ι (fun x => c * f x) t = c * rayMean e ι f t := by
  rw [rayMean, rayMean, average_eq, average_eq, smul_eq_mul, smul_eq_mul, mul_left_comm,
    ← integral_const_mul c]
  congr 1
  refine integral_congr_ae (.of_forall fun v => ?_)
  beta_reduce
  by_cases hd : t • ι v ∈ segmentDomain e
  · rw [indicator_of_mem hd, indicator_of_mem hd, mul_assoc]
  · rw [indicator_of_notMem hd, indicator_of_notMem hd, mul_zero]

omit [MeasurableSpace M] [BorelSpace M] in
include he in
theorem polarDensity_mul_eq (φ : ℝ → ℝ) (f : M → ℝ)
    {z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ} (hz : 0 < z.2) :
    polarDensity e ι z * (φ (dist (polarMap e ι z) p) * f (polarMap e ι z)) =
      z.2 ^ (n - 1) * φ z.2 *
        (segmentDomain e).indicator (fun w => f (e w) * jacobianAt (𝓡 n) e w) (z.2 • ι z.1) := by
  rw [polarDensity, polarMap]
  by_cases h : z.2 • ι z.1 ∈ segmentDomain e
  · have h1 : ‖(z.1 : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    rw [indicator_of_mem h, indicator_of_mem h, dist_comm, he.dist_eq h, norm_smul,
      ι.norm_map, h1, mul_one, Real.norm_of_nonneg hz.le]
    ring
  · rw [indicator_of_notMem h, indicator_of_notMem h]
    ring

include hc he hn in
/-- **Integrals over the distance spheres.** -/
theorem HasCutLocus.integral_dist_mul {φ : ℝ → ℝ} {f : M → ℝ}
    (hf : Integrable (fun x => φ (dist x p) * f x) (vol n M)) :
    IntegrableOn (fun t => t ^ (n - 1) * φ t * rayMean e ι f t) (Ioi 0) ∧
      ∫ x, φ (dist x p) * f x ∂vol n M =
        n * omega n * ∫ t in Ioi 0, t ^ (n - 1) * φ t * rayMean e ι f t := by
  have hω : (n : ℝ) * omega n ≠ 0 := (mul_pos (by exact_mod_cast hn) (omega_pos n)).ne'
  have h0 : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
      (volume.restrict (Ioi (0 : ℝ))), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have h1 := (hc.integrable_polar_iff he hn ι hf.aestronglyMeasurable).1 hf
  have h2 := h1.congr (h0.mono fun z hz => polarDensity_mul_eq he ι φ f hz)
  have h3 : ∀ t : ℝ, ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, t ^ (n - 1) * φ t *
      (segmentDomain e).indicator (fun w => f (e w) * jacobianAt (𝓡 n) e w) (t • ι v)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      n * omega n * (t ^ (n - 1) * φ t * rayMean e ι f t) := fun t => by
    rw [integral_const_mul, integral_sphere_eq ι hn]
    ring
  constructor
  · have h4 := h2.integral_prod_right
    simp only [h3] at h4
    refine (h4.const_mul (n * omega n)⁻¹).congr (.of_forall fun t => ?_)
    exact inv_mul_cancel_left₀ hω _
  · rw [hc.integral_polar he hn ι hf, integral_congr_ae (h0.mono fun z hz =>
      polarDensity_mul_eq he ι φ f hz), integral_prod_symm _ h2]
    simp only [h3]
    rw [integral_const_mul]

end real

end cut

/-! ### The statement of the theorem -/

/-- **Geodesic polar coordinates** (Gauss, Hopf and Rinow, Jacobi, Riccati). On a complete connected
Riemannian manifold every point `p` has an exponential map; the cut locus has measure `0`; along
`t ↦ e(t v)`, `|v| = 1`, as long as there is no conjugate point, the Riccati equation holds.

The proof is `geodesicPolarCoordinates` in `Geomlib.Manifold.Riemannian.GeodesicPolar`. Textbooks:
M. P. do Carmo, *Riemannian Geometry*, Birkhäuser 1992, Chapters 3, 5, 7 and 13;
P. Petersen, *Riemannian Geometry*, 3rd ed., Springer 2016, Chapters 5 and 6;
T. Sakai, *Riemannian Geometry*, AMS 1996, Chapters II to IV. -/
def GeodesicPolarCoordinates (n : ℕ) : Prop :=
  ∀ (M : Type w) [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] (p : M),
    ∃ e : TangentSpace (𝓡 n) p → M, IsExpAt (𝓡 n) p e ∧ HasCutLocus e ∧
      ∀ v : TangentSpace (𝓡 n) p, ‖v‖ = 1 → ∀ T > 0,
        (∀ t ∈ Ioo 0 T, 0 < jacobianAt (𝓡 n) e (t • v)) →
        ∃ (P : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (e (t • v)))
          (S : ℝ → Matrix (Fin n) (Fin n) ℝ), IsRiccati (𝓡 n) e v T P S

/-! ### Example: the Euclidean space -/

section vectorSpace

variable {n : ℕ} (p : EuclideanSpace ℝ (Fin n))

/-- A Euclidean space has no cut points. -/
theorem segmentDomain_vectorSpace : segmentDomain (n := n) (expVectorSpace p) = univ := by
  refine eq_univ_of_forall fun w => ⟨2, one_lt_two, ?_⟩
  rw [expVectorSpace, dist_self_add_right, LinearIsometry.norm_map, norm_smul]
  norm_num

/-- The exponential map of a Euclidean space satisfies the definition of the cut locus. -/
theorem hasCutLocus_vectorSpace : HasCutLocus (n := n) (expVectorSpace p) where
  isOpen := by rw [segmentDomain_vectorSpace]; exact isOpen_univ
  injOn a _ b _ hab := (tangentIsometry p).injective (add_left_cancel hab)
  jacobian_pos w _ := by rw [jacobianAt_vectorSpace]; exact one_pos
  measure_compl := by
    have h : expVectorSpace p '' univ = univ := by
      refine eq_univ_of_forall fun x => ⟨(NormedSpace.fromTangentSpace p).symm (x - p),
        mem_univ _, ?_⟩
      exact add_sub_cancel p x
    rw [segmentDomain_vectorSpace, h, compl_univ, measure_empty]

end vectorSpace

end
