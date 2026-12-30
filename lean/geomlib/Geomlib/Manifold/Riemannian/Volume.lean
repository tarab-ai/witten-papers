/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.MeasureGluing
import Geomlib.Manifold.LocallyHaar
import Geomlib.Manifold.Riemannian.MetricInChart
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The volume of a continuous Riemannian metric

In a chart the volume is `√det g_y dy`, where `g_y` is the matrix of the metric for a basis of the
model space `E` and `dy` the Haar measure that gives the parallelepiped of the basis the measure
`1`. The measures in the charts agree where two charts overlap, and `riemannianVolume I M` is the
measure that is glued from them. No orientation is needed. The metric need not be continuous for the
definition; for the main properties it is.

## Main statements

* `ContinuousLinearMap.gramDensity`: `g.gramDensity b = √det (g (b i) (b j))`, for a bilinear form
  `g` and a basis `b`.
* `chartDensity I e y`, `chartVolume I e`: the volume in the smooth chart `e`.
* `chartVolume_restrict_inter`: the volumes in two charts agree on the intersection.
* `riemannianVolume I M`, with `riemannianVolume_restrict_source`: on the source of every smooth
  chart `e` it is `chartVolume I e`; `eq_riemannianVolume_iff` says that this determines it.
* `isLocallyHaarOn_riemannianVolume`: the volume is comparable with Haar measure in every chart.
* `riemannianVolume_eq_volume`: on a Euclidean space it is Mathlib's `volume`.
* `setLIntegral_riemannianVolume`, `setIntegral_riemannianVolume`: integrals in a chart; with
  `_basis` for any basis of the model space.
* `map_riemannianVolume`: a diffeomorphism that preserves the metric preserves the volume.
-/

open Set Filter MeasureTheory Module
open scoped Manifold Topology NNReal ENNReal

/-! ### The Gram density of a bilinear form -/

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The square root of the determinant of the matrix of the bilinear form `g` in the basis `b`. If
`g` is an inner product, this is the volume of the parallelepiped spanned by `b`. -/
noncomputable def gramDensity (g : E →L[ℝ] E →L[ℝ] ℝ) (b : ι → E) : ℝ :=
  √(Matrix.of fun i j => g (b i) (b j)).det

theorem gramDensity_nonneg (g : E →L[ℝ] E →L[ℝ] ℝ) (b : ι → E) : 0 ≤ g.gramDensity b :=
  Real.sqrt_nonneg _

/-- The Gram density of a positive definite form is positive. -/
theorem gramDensity_pos {g : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ u w, g u w = g w u)
    (hp : ∀ u, u ≠ 0 → 0 < g u u) (b : Basis ι ℝ E) : 0 < g.gramDensity b := by
  refine Real.sqrt_pos.2 (Matrix.PosDef.det_pos (Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_))
  · ext i j
    simp [hs]
  · intro x hx
    have h1 : ∑ i, x i • b i ≠ 0 := fun h => hx <| funext fun i =>
      Fintype.linearIndependent_iff.1 b.linearIndependent x h i
    have h2 : star x ⬝ᵥ (Matrix.of fun i j => g (b i) (b j)).mulVec x =
        g (∑ i, x i • b i) (∑ i, x i • b i) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply, map_sum,
        map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    exact hp _ h1

/-- **The Gram density under a linear map**: it is multiplied by the absolute value of the
determinant. -/
theorem gramDensity_comp (g : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E) (b : Basis ι ℝ E) :
    g.gramDensity (fun i => T (b i)) = |T.det| * g.gramDensity b := by
  have hT : ∀ i, T (b i) = ∑ k, LinearMap.toMatrix b b T k i • b k := by
    intro i
    simp only [LinearMap.toMatrix_apply, b.sum_repr]
    rfl
  have h1 : (Matrix.of fun i j => g (T (b i)) (T (b j))) =
      (LinearMap.toMatrix b b T).transpose * (Matrix.of fun i j => g (b i) (b j)) *
        LinearMap.toMatrix b b T := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hT, map_sum, map_smul,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h2 : (LinearMap.toMatrix b b T).det = T.det := LinearMap.det_toMatrix b _
  rw [gramDensity, h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h2, gramDensity,
    ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  ring

/-- The Gram density does not depend on the order of the vectors. -/
theorem gramDensity_comp_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (g : E →L[ℝ] E →L[ℝ] ℝ) (b : ι → E) (σ : ι' ≃ ι) :
    g.gramDensity (b ∘ σ) = g.gramDensity b :=
  congrArg Real.sqrt (Matrix.det_submatrix_equiv_self σ (Matrix.of fun i j => g (b i) (b j)))

theorem continuousOn_gramDensity {X : Type*} [TopologicalSpace X] {s : Set X}
    {g : X → E →L[ℝ] E →L[ℝ] ℝ} (hg : ∀ u w, ContinuousOn (fun y => g y u w) s) (b : ι → E) :
    ContinuousOn (fun y => (g y).gramDensity b) s := by
  refine ContinuousOn.sqrt ?_
  have h1 : ContinuousOn (fun y => Matrix.of fun i j => g y (b i) (b j)) s :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => hg _ _
  exact (Continuous.matrix_det continuous_id).comp_continuousOn h1

variable [MeasurableSpace E] [BorelSpace E]

private theorem withDensity_gramDensity_eq_aux (g : E → E →L[ℝ] E →L[ℝ] ℝ) (b b' : Basis ι ℝ E) :
    b'.addHaar.withDensity (fun y => ENNReal.ofReal ((g y).gramDensity b')) =
      b.addHaar.withDensity fun y => ENNReal.ofReal ((g y).gramDensity b) := by
  have := b.finiteDimensional_of_finite
  let T : E ≃L[ℝ] E := (b.equiv b' (Equiv.refl ι)).toContinuousLinearEquiv
  have hT : ∀ i, T (b i) = b' i := fun i => by simp [T]
  have hdet : (T : E →L[ℝ] E).det ≠ 0 := (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  have h1 : b'.addHaar = ENNReal.ofReal |((T : E →L[ℝ] E).det)⁻¹| • b.addHaar := by
    have h2 : b' = b.map T.toLinearEquiv := by
      ext i
      simp [T]
    conv_lhs => rw [h2, ← Basis.map_addHaar b T]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar b.addHaar hdet
  have h3 : (fun y => ENNReal.ofReal ((g y).gramDensity b')) =
      ENNReal.ofReal |(T : E →L[ℝ] E).det| •
        fun y => ENNReal.ofReal ((g y).gramDensity b) := by
    funext y
    have h4 := gramDensity_comp (g y) (T : E →L[ℝ] E) b
    simp only [ContinuousLinearEquiv.coe_coe, hT] at h4
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (abs_nonneg _), ← h4]
  rw [h3, h1, withDensity_smul_measure, withDensity_smul' _ _ ENNReal.ofReal_ne_top, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, inv_mul_cancel₀ hdet, abs_one,
    ENNReal.ofReal_one, one_smul]

/-- **The density `√det g dy` does not depend on the basis** that is used for the determinant and
for the measure `dy`. -/
theorem withDensity_gramDensity_eq {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (b : Basis ι ℝ E) (b' : Basis ι' ℝ E) :
    b'.addHaar.withDensity (fun y => ENNReal.ofReal ((g y).gramDensity b')) =
      b.addHaar.withDensity fun y => ENNReal.ofReal ((g y).gramDensity b) := by
  let σ : ι' ≃ ι := b'.indexEquiv b
  have h : ∀ y, (g y).gramDensity b' = (g y).gramDensity (b'.reindex σ) := fun y => by
    rw [Basis.coe_reindex, gramDensity_comp_equiv]
  simp only [h]
  rw [← Basis.addHaar_reindex b' σ]
  exact withDensity_gramDensity_eq_aux g b _

end ContinuousLinearMap

/-! ### The volume in a chart -/

open Bundle

open OpenPartialHomeomorph (chartMeasure chartMeasure_apply)

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] {e e' : OpenPartialHomeomorph M E}
  [FiniteDimensional ℝ E]

variable (I) in
/-- The density `√det g_y` of the volume in the chart `e`, for the basis `finBasis ℝ E`. -/
noncomputable def chartDensity (e : OpenPartialHomeomorph M E) (y : E) : ℝ :=
  (metricInChart I e y).gramDensity (finBasis ℝ E)

theorem chartDensity_nonneg (e : OpenPartialHomeomorph M E) (y : E) : 0 ≤ chartDensity I e y :=
  ContinuousLinearMap.gramDensity_nonneg _ _

/-- **The change of the density**: `√det g' = |det DT| √det g ∘ T` for the transition map `T`. -/
theorem chartDensity_transition (he : IsSmoothChart I e) (he' : IsSmoothChart I e') {y : E}
    (hy : y ∈ chartSet e' e.source) :
    chartDensity I e' y =
      |(fderiv ℝ (e ∘ e'.symm) y).det| * chartDensity I e ((e ∘ e'.symm) y) := by
  rw [chartDensity, chartDensity, ← ContinuousLinearMap.gramDensity_comp]
  simp only [ContinuousLinearMap.gramDensity, metricInChart_transition he he' hy]

theorem chartDensity_pos (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target) :
    0 < chartDensity I e y :=
  ContinuousLinearMap.gramDensity_pos (metricInChart_comm e y)
    (fun _ hu => metricInChart_pos he hy hu) _

theorem continuousOn_chartDensity [IsManifold I ∞ M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] (he : IsSmoothChart I e) :
    ContinuousOn (chartDensity I e) e.target :=
  ContinuousLinearMap.continuousOn_gramDensity (continuousOn_metricInChart_apply he) _

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]

omit [MeasurableSpace M] in
theorem aemeasurable_chartDensity [IsManifold I ∞ M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] (he : IsSmoothChart I e)
    (ν : Measure E) :
    AEMeasurable (fun y => ENNReal.ofReal (chartDensity I e y)) (ν.restrict e.target) :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    ((continuousOn_chartDensity he).aemeasurable e.open_target.measurableSet)

variable (I) in
/-- The volume in the chart `e`, a measure on `M`: the image of `√det g_y dy` under `e.symm`. -/
noncomputable def chartVolume (e : OpenPartialHomeomorph M E) : Measure M :=
  chartMeasure e.symm
    ((finBasis ℝ E).addHaar.withDensity fun y => ENNReal.ofReal (chartDensity I e y))

/-- **Every basis of `E` may be used** for the density and the measure `dy`. -/
theorem chartVolume_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OpenPartialHomeomorph M E)
    (b : Basis ι ℝ E) :
    chartVolume I e = chartMeasure e.symm
      (b.addHaar.withDensity fun y => ENNReal.ofReal ((metricInChart I e y).gramDensity b)) := by
  rw [ContinuousLinearMap.withDensity_gramDensity_eq _ (finBasis ℝ E) b]
  rfl

variable [BorelSpace M]

theorem chartVolume_apply (e : OpenPartialHomeomorph M E) {s : Set M} (hs : MeasurableSet s) :
    chartVolume I e s =
      ∫⁻ y in e.target ∩ e.symm ⁻¹' s, ENNReal.ofReal (chartDensity I e y)
        ∂(finBasis ℝ E).addHaar := by
  rw [chartVolume, chartMeasure_apply hs, withDensity_apply]
  · rfl
  · exact ContinuousOn.measurableSet_inter_preimage e.continuousOn_symm
      e.open_target.measurableSet hs

theorem chartVolume_restrict_source (e : OpenPartialHomeomorph M E) :
    (chartVolume I e).restrict e.source = chartVolume I e := by
  ext s hs
  rw [Measure.restrict_apply hs, chartVolume_apply e hs,
    chartVolume_apply e (hs.inter e.open_source.measurableSet)]
  congr 2
  ext y
  simp only [mem_inter_iff, mem_preimage]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, e.map_target h.1⟩⟩

/-- **The volumes in two smooth charts agree on the intersection of the charts.** -/
theorem chartVolume_restrict_inter (he : IsSmoothChart I e) (he' : IsSmoothChart I e') :
    (chartVolume I e).restrict (e.source ∩ e'.source) =
      (chartVolume I e').restrict (e.source ∩ e'.source) := by
  ext s hs
  have hS : MeasurableSet (e.source ∩ e'.source) :=
    (e.open_source.inter e'.open_source).measurableSet
  have hsS := hs.inter hS
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, chartVolume_apply e hsS,
    chartVolume_apply e' hsS]
  set A := e'.target ∩ e'.symm ⁻¹' (s ∩ (e.source ∩ e'.source)) with hA
  have hAm : MeasurableSet A := ContinuousOn.measurableSet_inter_preimage e'.continuousOn_symm
    e'.open_target.measurableSet hsS
  have hAs : A ⊆ chartSet e' e.source := fun y hy => ⟨hy.1, hy.2.2.1⟩
  have hO := isOpen_chartSet e' e.open_source
  have himg : e.target ∩ e.symm ⁻¹' (s ∩ (e.source ∩ e'.source)) = (e ∘ e'.symm) '' A := by
    ext z
    constructor
    · rintro ⟨hz, hzs, -, hz'⟩
      exact ⟨e' (e.symm z), ⟨e'.map_source hz', by
        rw [mem_preimage, e'.left_inv hz']
        exact ⟨hzs, e.map_target hz, hz'⟩⟩, by simp [e'.left_inv hz', e.right_inv hz]⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e.map_source hy.2.2.1, ?_⟩
      rw [mem_preimage, Function.comp_apply, e.left_inv hy.2.2.1]
      exact hy.2
  rw [himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul _ hAm (fun y hy =>
    (((he.contDiffOn_transition he').contDiffAt (hO.mem_nhds (hAs hy))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) (injOn_transition.mono hAs)]
  refine setLIntegral_congr_fun hAm fun y hy => ?_
  rw [chartDensity_transition he he' (hAs hy), ENNReal.ofReal_mul (abs_nonneg _)]

/-! ### The volume of a manifold -/

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]

private theorem existsUnique_volume : ∃! μ : Measure M,
    ∀ e : {e : OpenPartialHomeomorph M E // IsSmoothChart I e},
      μ.restrict e.1.source = (chartVolume I e.1).restrict e.1.source :=
  existsUnique_measure_restrict_eq (fun e => e.1.open_source)
    (iUnion_eq_univ_iff.2 fun x => ⟨⟨_, isSmoothChart_interiorChartAt x⟩,
      mem_interiorChartAt_source (I := I) x⟩) _
    fun e e' => chartVolume_restrict_inter e.2 e'.2

variable (I M) in
/-- **The volume of a continuous Riemannian metric** on `M`: the measure that is `√det g_y dy` in
every smooth chart. -/
noncomputable def riemannianVolume : Measure M := (existsUnique_volume (I := I) (M := M)).choose

/-- **The volume in a chart.** -/
theorem riemannianVolume_restrict_source (he : IsSmoothChart I e) :
    (riemannianVolume I M).restrict e.source = chartVolume I e := by
  rw [← chartVolume_restrict_source e]
  exact (existsUnique_volume (I := I) (M := M)).choose_spec.1 ⟨e, he⟩

/-- The volume is determined by its restrictions to charts near every point. -/
theorem eq_riemannianVolume_of_charts {μ : Measure M}
    (h : ∀ x : M, ∃ e : OpenPartialHomeomorph M E, IsSmoothChart I e ∧ x ∈ e.source ∧
      μ.restrict e.source = chartVolume I e) : μ = riemannianVolume I M := by
  choose e he hx hμ using h
  exact Measure.eq_of_forall_restrict_eq (fun x => (e x).open_source)
    (iUnion_eq_univ_iff.2 fun x => ⟨x, hx x⟩) fun x => by
      rw [hμ, riemannianVolume_restrict_source (he x)]

/-- **The characterisation of the volume.** -/
theorem eq_riemannianVolume_iff {μ : Measure M} :
    μ = riemannianVolume I M ↔ ∀ e : OpenPartialHomeomorph M E, IsSmoothChart I e →
      μ.restrict e.source = chartVolume I e :=
  ⟨fun h e he => by rw [h, riemannianVolume_restrict_source he], fun h =>
    eq_riemannianVolume_of_charts fun x => ⟨_, isSmoothChart_interiorChartAt x,
      mem_interiorChartAt_source x, h _ (isSmoothChart_interiorChartAt x)⟩⟩

theorem riemannianVolume_apply_of_subset (he : IsSmoothChart I e) {s : Set M}
    (hs : MeasurableSet s) (hse : s ⊆ e.source) : riemannianVolume I M s =
      ∫⁻ y in e.target ∩ e.symm ⁻¹' s, ENNReal.ofReal (chartDensity I e y)
        ∂(finBasis ℝ E).addHaar := by
  rw [← chartVolume_apply e hs, ← riemannianVolume_restrict_source he,
    Measure.restrict_eq_self _ hse]

/-- **The volume, transported to the chart**, is `√det g_y dy` on the target of the chart. -/
theorem chartMeasure_riemannianVolume (he : IsSmoothChart I e) :
    chartMeasure e (riemannianVolume I M) = ((finBasis ℝ E).addHaar.restrict e.target).withDensity
      fun y => ENNReal.ofReal (chartDensity I e y) := by
  ext s hs
  have h1 : MeasurableSet (e.source ∩ e ⁻¹' s) :=
    ContinuousOn.measurableSet_inter_preimage e.continuousOn e.open_source.measurableSet hs
  rw [chartMeasure_apply hs, riemannianVolume_apply_of_subset he h1 inter_subset_left,
    withDensity_apply _ hs, Measure.restrict_restrict hs]
  congr 2
  ext y
  simp only [mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨hy, -, hys⟩
    rw [e.right_inv hy] at hys
    exact ⟨hys, hy⟩
  · rintro ⟨hys, hy⟩
    exact ⟨hy, e.map_target hy, by rwa [e.right_inv hy]⟩

/-- **The volume is comparable with Haar measure in every smooth chart**, if the metric is
continuous. -/
theorem isLocallyHaarOn_riemannianVolume
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] :
    IsLocallyHaarOn I univ (riemannianVolume I M) := by
  refine ⟨isOpen_univ, by simp, fun e he K hK hKc => ?_⟩
  rw [chartSet_univ] at hK
  have h1 := ((isLocallyHaarOn_univ_of_isAddHaar (finBasis ℝ E).addHaar).restrict e.open_target
    (subset_univ _)).withDensity (ρ := fun y => (chartDensity I e y).toNNReal)
    (continuous_real_toNNReal.comp_continuousOn (continuousOn_chartDensity he))
    fun y hy => Real.toNNReal_pos.2 (chartDensity_pos he hy)
  have h2 := h1.comparable _ IsSmoothChart.refl K (by rwa [chartSet_refl]) hKc
  have h3 : ∀ ν : Measure E, chartMeasure (OpenPartialHomeomorph.refl E) ν = ν := by
    intro ν
    ext s hs
    rw [chartMeasure_apply hs]
    simp
  rw [h3] at h2
  rwa [chartMeasure_riemannianVolume he]

/-- On a Euclidean space the metric in the identity chart is the inner product. -/
theorem metricInChart_refl {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (y u w : V) :
    metricInChart 𝓘(ℝ, V) (OpenPartialHomeomorph.refl V) y u w = inner ℝ u w := by
  have h : ∀ u : V, chartDerivSymm 𝓘(ℝ, V) (OpenPartialHomeomorph.refl V) y u = u := by
    intro u
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (id : V → V) y u = u
    rw [mfderiv_id]
    rfl
  rw [metricInChart_apply, h, h]
  rfl

/-- **On a Euclidean space the Riemannian volume is Mathlib's `volume`.** -/
theorem riemannianVolume_eq_volume {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    riemannianVolume 𝓘(ℝ, V) V = volume := by
  refine (eq_riemannianVolume_of_charts fun x =>
    ⟨OpenPartialHomeomorph.refl V, IsSmoothChart.refl, mem_univ x, ?_⟩).symm
  let b := stdOrthonormalBasis ℝ V
  have h1 : ∀ y, (metricInChart 𝓘(ℝ, V) (OpenPartialHomeomorph.refl V) y).gramDensity
      b.toBasis = 1 := by
    intro y
    have h2 : (Matrix.of fun i j => metricInChart 𝓘(ℝ, V) (OpenPartialHomeomorph.refl V) y
        (b.toBasis i) (b.toBasis j)) = 1 := by
      ext i j
      rw [Matrix.of_apply, metricInChart_refl, b.coe_toBasis, Matrix.one_apply]
      exact orthonormal_iff_ite.1 b.orthonormal i j
    rw [ContinuousLinearMap.gramDensity, h2, Matrix.det_one, Real.sqrt_one]
  rw [chartVolume_eq _ b.toBasis, b.addHaar_eq_volume]
  simp only [h1, ENNReal.ofReal_one]
  ext s hs
  rw [chartMeasure_apply hs]
  simp

/-! ### Integrals in a chart -/

section integral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  [SecondCountableTopology M] in
private theorem aemeasurable_gramDensity (he : IsSmoothChart I e) (b : Basis ι ℝ E)
    (ν : Measure E) : AEMeasurable
      (fun y => ENNReal.ofReal ((metricInChart I e y).gramDensity b)) (ν.restrict e.target) :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    ((ContinuousLinearMap.continuousOn_gramDensity (continuousOn_metricInChart_apply he) b
      ).aemeasurable e.open_target.measurableSet)

/-- **Integrals in a chart, for any basis `b` of the model space**: `∫ f dvol` over the chart is
`∫ √det g_y f(e.symm y) dy`, where the matrix of `g_y` is formed with `b` and `dy` is the Haar
measure for which the parallelepiped of `b` has the measure `1`. If `b` is an orthonormal basis of a
Euclidean space, then `dy` is `volume` (`OrthonormalBasis.addHaar_eq_volume`). -/
theorem setLIntegral_riemannianVolume_basis (he : IsSmoothChart I e) (b : Basis ι ℝ E)
    (f : M → ℝ≥0∞) : ∫⁻ x in e.source, f x ∂riemannianVolume I M =
      ∫⁻ y in e.target, ENNReal.ofReal ((metricInChart I e y).gramDensity b) * f (e.symm y)
        ∂b.addHaar := by
  rw [riemannianVolume_restrict_source he, chartVolume_eq e b,
    OpenPartialHomeomorph.lintegral_chartMeasure]
  exact setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _
    (aemeasurable_gramDensity he b _) _ e.open_target.measurableSet
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)

/-- **Integrals in a chart**: `∫ f dvol = ∫ √det g_y f(e.symm y) dy` over the chart, for every
function with values in `[0, ∞]`. -/
theorem setLIntegral_riemannianVolume (he : IsSmoothChart I e) (f : M → ℝ≥0∞) :
    ∫⁻ x in e.source, f x ∂riemannianVolume I M =
      ∫⁻ y in e.target, ENNReal.ofReal (chartDensity I e y) * f (e.symm y)
        ∂(finBasis ℝ E).addHaar :=
  setLIntegral_riemannianVolume_basis he _ f

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Integrals in a chart, for any basis `b` of the model space** and for functions with values in
a normed space; see `setLIntegral_riemannianVolume_basis`. -/
theorem setIntegral_riemannianVolume_basis (he : IsSmoothChart I e) (b : Basis ι ℝ E)
    (f : M → G) : ∫ x in e.source, f x ∂riemannianVolume I M =
      ∫ y in e.target, (metricInChart I e y).gramDensity b • f (e.symm y) ∂b.addHaar := by
  rw [riemannianVolume_restrict_source he, chartVolume_eq e b,
    OpenPartialHomeomorph.integral_chartMeasure]
  refine (setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (aemeasurable_gramDensity he b _) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
    e.open_target.measurableSet).trans ?_
  simp only [ENNReal.toReal_ofReal (ContinuousLinearMap.gramDensity_nonneg _ b)]

/-- **Integrals in a chart**: `∫ f dvol = ∫ √det g_y f(e.symm y) dy` over the chart, for every
function with values in a normed space. -/
theorem setIntegral_riemannianVolume (he : IsSmoothChart I e) (f : M → G) :
    ∫ x in e.source, f x ∂riemannianVolume I M =
      ∫ y in e.target, chartDensity I e y • f (e.symm y) ∂(finBasis ℝ E).addHaar :=
  setIntegral_riemannianVolume_basis he _ f

/-- Integrability over a chart, for any basis `b` of the model space. -/
theorem integrableOn_riemannianVolume_iff_basis (he : IsSmoothChart I e) (b : Basis ι ℝ E)
    (f : M → G) : IntegrableOn f e.source (riemannianVolume I M) ↔
      IntegrableOn (fun y => (metricInChart I e y).gramDensity b • f (e.symm y)) e.target
        b.addHaar := by
  rw [IntegrableOn, riemannianVolume_restrict_source he, chartVolume_eq e b,
    OpenPartialHomeomorph.integrable_chartMeasure_iff, IntegrableOn]
  change Integrable _ (Measure.restrict _ e.target) ↔ _
  rw [restrict_withDensity e.open_target.measurableSet, integrable_withDensity_iff_integrable_smul₀'
    (aemeasurable_gramDensity he b _) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (ContinuousLinearMap.gramDensity_nonneg _ b)]
  rfl

theorem integrableOn_riemannianVolume_iff (he : IsSmoothChart I e) (f : M → G) :
    IntegrableOn f e.source (riemannianVolume I M) ↔
      IntegrableOn (fun y => chartDensity I e y • f (e.symm y)) e.target
        (finBasis ℝ E).addHaar :=
  integrableOn_riemannianVolume_iff_basis he _ f

end integral

section instances

variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

instance isLocallyFiniteMeasure_riemannianVolume :
    IsLocallyFiniteMeasure (riemannianVolume I M) :=
  isLocallyHaarOn_riemannianVolume.isLocallyFiniteMeasure

instance sigmaFinite_riemannianVolume : SigmaFinite (riemannianVolume I M) :=
  isLocallyHaarOn_riemannianVolume.sigmaFinite

instance isOpenPosMeasure_riemannianVolume :
    (riemannianVolume I M).IsOpenPosMeasure :=
  ⟨fun U hU hne => (isLocallyHaarOn_riemannianVolume.measure_pos hU (by simpa using hne)).ne'⟩

end instances

/-! ### Isometries -/

section isometry

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [RiemannianBundle (fun x : N => TangentSpace J x)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [FiniteDimensional ℝ E'] in
/-- A map that preserves the metric gives the same metric in charts, up to the derivative of its
expression in the charts. -/
theorem metricInChart_of_isometry {g : OpenPartialHomeomorph N E'} (he : IsSmoothChart I e)
    (hg : IsSmoothChart J g) {f : M → N} {y : E} (hy : y ∈ e.target)
    (hf : MDifferentiableAt I J f (e.symm y)) (hfy : f (e.symm y) ∈ g.source)
    (hiso : ∀ v : TangentSpace I (e.symm y), ‖mfderiv I J f (e.symm y) v‖ = ‖v‖) (u w : E) :
    metricInChart I e y u w = metricInChart J g ((g ∘ f ∘ e.symm) y)
      (fderiv ℝ (g ∘ f ∘ e.symm) y u) (fderiv ℝ (g ∘ f ∘ e.symm) y w) := by
  let L : TangentSpace I (e.symm y) →ₗᵢ[ℝ] TangentSpace J (f (e.symm y)) :=
    ⟨(mfderiv I J f (e.symm y)).toLinearMap, hiso⟩
  rw [metricInChart_apply, metricInChart_apply]
  refine (L.inner_map_map _ _).symm.trans ?_
  refine (TangentSpace.inner_congr_point (I := J) (g.left_inv hfy).symm
    (mfderiv I J f (e.symm y) (chartDerivSymm I e y u) : E')
    (mfderiv I J f (e.symm y) (chartDerivSymm I e y w) : E')).trans ?_
  exact congrArg₂ (inner ℝ (E := TangentSpace J (g.symm ((g ∘ f ∘ e.symm) y))))
    (mfderiv_chartDerivSymm he hg hy hf hfy u) (mfderiv_chartDerivSymm he hg hy hf hfy w)

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [SecondCountableTopology N]

/-- **A diffeomorphism that preserves the metric preserves the volume.** -/
theorem map_riemannianVolume (f : M ≃ₘ^∞⟮I, J⟯ N)
    (hf : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ = ‖v‖) :
    (riemannianVolume I M).map f = riemannianVolume J N := by
  refine eq_riemannianVolume_of_charts fun x => ?_
  have hx := mem_interiorChartAt_source (I := J) x
  have hg := isSmoothChart_interiorChartAt (I := J) x
  set g := interiorChartAt J x
  refine ⟨g, hg, hx, ?_⟩
  -- the chart `L ∘ g ∘ f` of `M`, where `L` identifies the two model spaces
  let L : E' ≃L[ℝ] E := (f.mfderivToContinuousLinearEquiv (by simp) (f.symm x)).symm
  let e : OpenPartialHomeomorph M E := g.compDiffeomorphL f L
  have hes : ∀ y, e.symm y = f.symm (g.symm (L.symm y)) := fun _ => rfl
  have hesrc : ∀ x, x ∈ e.source ↔ f x ∈ g.source := fun x => mem_source_compDiffeomorphL
  have hetgt : ∀ y, y ∈ e.target ↔ L.symm y ∈ g.target := fun y => mem_target_compDiffeomorphL
  have he : IsSmoothChart I e := hg.compDiffeomorphL f L
  -- the density in the chart `e`, for the basis that corresponds to the basis of `E'`
  let c := finBasis ℝ E'
  let b := c.map L.toLinearEquiv
  have hD : ∀ z ∈ g.target, (metricInChart I e (L z)).gramDensity b = chartDensity J g z := by
    intro z hz
    have hy : L z ∈ e.target := (hetgt _).2 (by simpa using hz)
    have h1 : f (e.symm (L z)) = g.symm z := by simp [hes]
    have h2 : g ∘ f ∘ e.symm =ᶠ[𝓝 (L z)] L.symm := by
      filter_upwards [e.open_target.mem_nhds hy] with y hy using comp_compDiffeomorphL_symm hy
    have h3 : (g ∘ f ∘ e.symm) (L z) = z := by simpa using h2.eq_of_nhds
    have h4 : ∀ u, fderiv ℝ (g ∘ f ∘ e.symm) (L z) (L u) = u := fun u => by
      rw [h2.fderiv_eq, L.symm.fderiv]
      simp
    have h5 : ∀ i, b i = L (c i) := fun i => by simp [b]
    have h6 : ∀ i j, metricInChart I e (L z) (b i) (b j) = metricInChart J g z (c i) (c j) := by
      intro i j
      rw [metricInChart_of_isometry he hg hy (f.mdifferentiable (by simp) _)
        (h1 ▸ g.map_target hz) (hf _), h5, h5, h4, h4, h3]
    rw [chartDensity, ContinuousLinearMap.gramDensity, ContinuousLinearMap.gramDensity]
    simp only [h6]
    rfl
  ext s hs
  have hS : MeasurableSet (f ⁻¹' (s ∩ g.source)) :=
    f.continuous.measurable (hs.inter g.open_source.measurableSet)
  have hA : MeasurableSet (e.target ∩ e.symm ⁻¹' (f ⁻¹' (s ∩ g.source))) :=
    ContinuousOn.measurableSet_inter_preimage e.continuousOn_symm e.open_target.measurableSet hS
  have hAL : L ⁻¹' (e.target ∩ e.symm ⁻¹' (f ⁻¹' (s ∩ g.source))) = g.target ∩ g.symm ⁻¹' s := by
    ext z
    simp only [mem_preimage, mem_inter_iff, hetgt, hes, L.symm_apply_apply,
      f.apply_symm_apply]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, g.map_target h.1⟩⟩
  have hLm : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  calc ((riemannianVolume I M).map f).restrict g.source s
      = riemannianVolume I M (f ⁻¹' (s ∩ g.source)) := by
        rw [Measure.restrict_apply hs, Measure.map_apply f.continuous.measurable
          (hs.inter g.open_source.measurableSet)]
    _ = chartVolume I e (f ⁻¹' (s ∩ g.source)) := by
        rw [← riemannianVolume_restrict_source he, Measure.restrict_eq_self]
        exact fun x hx => (hesrc x).2 hx.2
    _ = ∫⁻ y in e.target ∩ e.symm ⁻¹' (f ⁻¹' (s ∩ g.source)),
          ENNReal.ofReal ((metricInChart I e y).gramDensity b) ∂c.addHaar.map L := by
        rw [chartVolume_eq e b, chartMeasure_apply hS, Basis.map_addHaar c L]
        exact withDensity_apply _ hA
    _ = ∫⁻ z in g.target ∩ g.symm ⁻¹' s,
          ENNReal.ofReal ((metricInChart I e (L z)).gramDensity b) ∂c.addHaar := by
        rw [hLm.restrict_map, hLm.lintegral_map, hAL]
    _ = chartVolume J g s := by
        rw [chartVolume_apply g hs]
        refine setLIntegral_congr_fun (ContinuousOn.measurableSet_inter_preimage
          g.continuousOn_symm g.open_target.measurableSet hs) fun z hz => ?_
        rw [hD z hz.1]

end isometry
