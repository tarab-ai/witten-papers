/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Closed
import Geomlib.Manifold.Lipschitz

/-!
# Measures on a manifold that are comparable with Haar measure in charts

`IsLocallyHaarOn I O μ` says that the measure `μ` on `M` lives on the open set `O`, and that in
every smooth chart it is comparable with Haar measure, with constants on every compact subset. The
volume of a continuous Riemannian metric is an example, and so are its multiples by continuous
positive functions. A Dirac measure is not, in positive dimension
(`IsLocallyHaarOn.measure_singleton`).

## Main definitions

* `OpenPartialHomeomorph.chartMeasure e μ`: the measure `μ` in the chart `e`.
* `IsLocallyHaarOn I O μ`.

## Main statements

* `IsLocallyHaarOn.of_charts`: one chart near every point of `O` is enough.
* `IsLocallyHaarOn.ae_chart_iff`, `IsLocallyHaarOn.ae_iff_forall_chart`: `μ`-almost everywhere
  on `M` means almost everywhere in the charts.
* `IsLocallyHaarOn.measure_lt_top_of_isCompact`, `IsLocallyHaarOn.sigmaFinite`.
* `IsLocallyHaarOn.restrict`, `IsLocallyHaarOn.withDensity`, `isLocallyHaarOn_univ_of_isAddHaar`.
* `MHasWeakExtDeriv.congr_ae`, `MHasWeakExtDeriv.unique_ae`: for such a measure, changes on null
  sets do not matter, and the weak exterior derivative is unique almost everywhere.
* `MHasWeakExtDeriv.of_tendsto_eLpNorm`: the weak exterior derivative is closed for local `L^p`
  convergence in charts.
-/

open Set Filter MeasureTheory
open scoped Manifold Topology NNReal ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### A measure in a chart -/

theorem ContinuousOn.measurableSet_inter_preimage {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : X → Y} {s : Set X} (hf : ContinuousOn f s) (hs : MeasurableSet s)
    {t : Set Y} (ht : MeasurableSet t) : MeasurableSet (s ∩ f ⁻¹' t) := by
  have h1 := hs.subtype_image ((continuousOn_iff_continuous_domRestrict.1 hf).measurable ht)
  convert h1
  ext x
  simp [and_comm]

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] (e : OpenPartialHomeomorph X Y) (μ : Measure X)

/-- A chart is measurable on its source. -/
theorem aemeasurable_restrict : AEMeasurable e (μ.restrict e.source) :=
  e.continuousOn.aemeasurable e.open_source.measurableSet

/-- The measure `μ` in the chart `e`: the image of the restriction of `μ` to the source. -/
noncomputable def chartMeasure : Measure Y := (μ.restrict e.source).map e

variable {e μ}

theorem chartMeasure_apply {s : Set Y} (hs : MeasurableSet s) :
    e.chartMeasure μ s = μ (e.source ∩ e ⁻¹' s) := by
  have h1 : MeasurableSet (e.source ∩ e ⁻¹' s) :=
    ContinuousOn.measurableSet_inter_preimage e.continuousOn e.open_source.measurableSet hs
  rw [chartMeasure, Measure.map_apply_of_aemeasurable (e.aemeasurable_restrict μ) hs,
    Measure.restrict_apply' e.open_source.measurableSet, inter_comm]

section embedding

variable (e μ)

/-- The restriction of a chart to its source is a measurable embedding. -/
theorem measurableEmbedding_domRestrict : MeasurableEmbedding (e.source.domRestrict e) :=
  e.isOpenEmbedding_restrict.measurableEmbedding

theorem chartMeasure_eq_map_comap :
    e.chartMeasure μ = (μ.comap ((↑) : e.source → X)).map (e.source.domRestrict e) := by
  have h : e.source.domRestrict e = e ∘ ((↑) : e.source → X) := rfl
  have h1 : (μ.comap ((↑) : e.source → X)).map (↑) = μ.restrict e.source :=
    map_comap_subtypeVal e.open_source.measurableSet μ
  rw [chartMeasure, h, ← h1, AEMeasurable.map_map_of_aemeasurable _
    measurable_subtypeVal.aemeasurable]
  rw [h1]
  exact e.aemeasurable_restrict μ

/-- **Integrals in a chart**, for every function with values in `[0, ∞]`. -/
theorem lintegral_chartMeasure (f : Y → ℝ≥0∞) :
    ∫⁻ y, f y ∂e.chartMeasure μ = ∫⁻ x in e.source, f (e x) ∂μ := by
  rw [chartMeasure_eq_map_comap, e.measurableEmbedding_domRestrict.lintegral_map,
    ← lintegral_subtype_comap e.open_source.measurableSet]
  rfl

variable {G : Type*} [NormedAddCommGroup G]

theorem aestronglyMeasurable_chartMeasure_iff (f : Y → G) :
    AEStronglyMeasurable f (e.chartMeasure μ) ↔
      AEStronglyMeasurable (fun x => f (e x)) (μ.restrict e.source) := by
  rw [chartMeasure_eq_map_comap, e.measurableEmbedding_domRestrict.aestronglyMeasurable_map_iff,
    ← map_comap_subtypeVal e.open_source.measurableSet,
    (MeasurableEmbedding.subtypeVal e.open_source.measurableSet).aestronglyMeasurable_map_iff]
  rfl

theorem integrable_chartMeasure_iff (f : Y → G) :
    Integrable f (e.chartMeasure μ) ↔ IntegrableOn (fun x => f (e x)) e.source μ := by
  rw [chartMeasure_eq_map_comap, e.measurableEmbedding_domRestrict.integrable_map_iff,
    IntegrableOn, ← map_comap_subtypeVal e.open_source.measurableSet,
    (MeasurableEmbedding.subtypeVal e.open_source.measurableSet).integrable_map_iff]
  rfl

theorem integral_chartMeasure [NormedSpace ℝ G] (f : Y → G) :
    ∫ y, f y ∂e.chartMeasure μ = ∫ x in e.source, f (e x) ∂μ := by
  rw [chartMeasure_eq_map_comap, e.measurableEmbedding_domRestrict.integral_map,
    ← integral_subtype_comap e.open_source.measurableSet]
  rfl

end embedding

/-- Null sets in the chart are the images of null sets. There is no measurability hypothesis. -/
theorem ae_chartMeasure_iff {P : Y → Prop} :
    (∀ᵐ y ∂e.chartMeasure μ, P y) ↔ ∀ᵐ x ∂μ, x ∈ e.source → P (e x) := by
  constructor
  · intro h
    exact (ae_restrict_iff' e.open_source.measurableSet).1
      (ae_of_ae_map (e.aemeasurable_restrict μ) h)
  · intro h
    obtain ⟨t, hts, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    -- the image of `t ∩ e.source` is a Borel set and a null set
    have hm : MeasurableSet (e.target ∩ e.symm ⁻¹' t) :=
      ContinuousOn.measurableSet_inter_preimage e.continuousOn_symm e.open_target.measurableSet htm
    have h1 : e.chartMeasure μ (e.target ∩ e.symm ⁻¹' t) = 0 := by
      rw [chartMeasure_apply hm]
      refine measure_mono_null (fun x hx => ?_) ht0
      have := hx.2.2
      rwa [mem_preimage, e.left_inv hx.1] at this
    have h2 : e.chartMeasure μ e.targetᶜ = 0 := by
      rw [chartMeasure_apply e.open_target.measurableSet.compl]
      convert measure_empty (μ := μ)
      exact eq_empty_of_forall_notMem fun x hx => hx.2 (e.map_source hx.1)
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) (measure_union_null h1 h2)
    by_cases hyt : y ∈ e.target
    · refine Or.inl ⟨hyt, hts ?_⟩
      simp only [mem_ofPred_eq, Classical.not_imp]
      exact ⟨e.map_target hyt, by rwa [e.right_inv hyt]⟩
    · exact Or.inr hyt

end OpenPartialHomeomorph

open OpenPartialHomeomorph (chartMeasure chartMeasure_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

section jacobian

variable [FiniteDimensional ℝ E]

/-- Near a point where the derivative is bijective, a map of class `C^1` changes Haar measure by a
factor that is bounded above and below. -/
theorem ContDiffAt.exists_addHaar_image_le {T : E → E} {y : E} (hT : ContDiffAt ℝ 1 T y)
    (hbij : Function.Bijective (fderiv ℝ T y)) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∃ N ∈ 𝓝 y, ∀ A ⊆ N, MeasurableSet A → InjOn T A →
      μ (T '' A) ≤ C * μ A ∧ μ A ≤ C * μ (T '' A) := by
  have hdet : (fderiv ℝ T y).det ≠ 0 := by
    have h1 : IsUnit ((fderiv ℝ T y : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
      (Module.End.isUnit_iff _).2 hbij
    exact ((LinearMap.isUnit_iff_isUnit_det _).1 h1).ne_zero
  have hcont : ContinuousAt (fun z => |(fderiv ℝ T z).det|) y :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hT.continuousAt_fderiv one_ne_zero)).abs
  have hpos : 0 < |(fderiv ℝ T y).det| := abs_pos.2 hdet
  set a := |(fderiv ℝ T y).det| with ha
  have hd : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 1 T z := hT.eventually (by simp)
  have hN : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ T z ∧ a / 2 < |(fderiv ℝ T z).det| ∧
      |(fderiv ℝ T z).det| < 2 * a := by
    filter_upwards [hd, hcont.eventually (lt_mem_nhds (half_lt_self hpos)),
      hcont.eventually (gt_mem_nhds (by linarith : a < 2 * a))] with z h1 h2 h3
    exact ⟨h1.differentiableAt one_ne_zero, h2, h3⟩
  refine ⟨Real.toNNReal (2 * a) + Real.toNNReal (a / 2)⁻¹, _, hN, fun A hA hAm hinj => ?_⟩
  have key := lintegral_abs_det_fderiv_eq_addHaar_image μ hAm
    (fun x hx => (hA hx).1.hasFDerivAt.hasFDerivWithinAt) hinj
  constructor
  · calc μ (T '' A) = ∫⁻ x in A, ENNReal.ofReal |(fderiv ℝ T x).det| ∂μ := key.symm
      _ ≤ ∫⁻ _ in A, ENNReal.ofReal (2 * a) ∂μ :=
        setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal (hA hx).2.2.le
      _ = ENNReal.ofReal (2 * a) * μ A := setLIntegral_const _ _
      _ ≤ _ := by
        gcongr
        exact ENNReal.coe_le_coe.2 le_self_add
  · have h1 : ENNReal.ofReal (a / 2) * μ A ≤ μ (T '' A) := by
      rw [← key, ← setLIntegral_const]
      exact setLIntegral_mono' hAm fun x hx => ENNReal.ofReal_le_ofReal (hA hx).2.1.le
    have h2 : ENNReal.ofReal (a / 2)⁻¹ * ENNReal.ofReal (a / 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
        ENNReal.ofReal_one]
    calc μ A = ENNReal.ofReal (a / 2)⁻¹ * (ENNReal.ofReal (a / 2) * μ A) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ ENNReal.ofReal (a / 2)⁻¹ * μ (T '' A) := by gcongr
      _ ≤ _ := by
        gcongr
        exact ENNReal.coe_le_coe.2 le_add_self

end jacobian

/-! ### Locally comparable measures -/

/-- The measures `μ` and `ν` are comparable on the set `K`: each is at most a constant times the
other. -/
def ComparableOn {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (K : Set X) : Prop :=
  ∃ C : ℝ≥0, μ.restrict K ≤ C • ν.restrict K ∧ ν.restrict K ≤ C • μ.restrict K

namespace ComparableOn

variable {X : Type*} [MeasurableSpace X] {μ ν ρ : Measure X} {K L : Set X}

/-- It is enough to compare the measures of Borel subsets of `K`. -/
theorem of_forall_subset (hK : MeasurableSet K) {C : ℝ≥0} (h : ∀ A ⊆ K, MeasurableSet A →
    μ A ≤ C * ν A ∧ ν A ≤ C * μ A) : ComparableOn μ ν K := by
  refine ⟨C, Measure.le_iff.2 fun s hs => ?_, Measure.le_iff.2 fun s hs => ?_⟩
  · rw [smul_apply, Measure.restrict_apply hs, Measure.restrict_apply hs]
    exact (h (s ∩ K) inter_subset_right (hs.inter hK)).1
  · rw [smul_apply, Measure.restrict_apply hs, Measure.restrict_apply hs]
    exact (h (s ∩ K) inter_subset_right (hs.inter hK)).2

theorem symm (h : ComparableOn μ ν K) : ComparableOn ν μ K :=
  let ⟨C, h1, h2⟩ := h
  ⟨C, h2, h1⟩

theorem refl (μ : Measure X) (K : Set X) : ComparableOn μ μ K := ⟨1, by simp, by simp⟩

theorem mono (h : ComparableOn μ ν L) (hKL : K ⊆ L) (hK : MeasurableSet K) :
    ComparableOn μ ν K := by
  obtain ⟨C, h1, h2⟩ := h
  have key : ∀ {μ ν : Measure X}, μ.restrict L ≤ C • ν.restrict L →
      μ.restrict K ≤ C • ν.restrict K := by
    intro μ ν h
    have h3 := Measure.restrict_mono_measure h K
    rwa [Measure.restrict_smul, Measure.restrict_restrict hK, Measure.restrict_restrict hK,
      inter_eq_left.2 hKL] at h3
  exact ⟨C, key h1, key h2⟩

theorem trans (h : ComparableOn μ ν K) (h' : ComparableOn ν ρ K) : ComparableOn μ ρ K := by
  obtain ⟨C, h1, h2⟩ := h
  obtain ⟨D, h3, h4⟩ := h'
  refine ⟨C * D, h1.trans ?_, h4.trans ?_⟩
  · rw [mul_smul]
    gcongr
  · rw [mul_comm, mul_smul]
    gcongr

theorem union (h : ComparableOn μ ν K) (h' : ComparableOn μ ν L) : ComparableOn μ ν (K ∪ L) := by
  obtain ⟨C, h1, h2⟩ := h
  obtain ⟨D, h3, h4⟩ := h'
  have key : ∀ {μ ν : Measure X}, μ.restrict K ≤ C • ν.restrict K →
      μ.restrict L ≤ D • ν.restrict L →
        μ.restrict (K ∪ L) ≤ (C + D) • ν.restrict (K ∪ L) := by
    intro μ ν h h'
    calc μ.restrict (K ∪ L) ≤ μ.restrict K + μ.restrict L := Measure.restrict_union_le _ _
      _ ≤ C • ν.restrict K + D • ν.restrict L := add_le_add h h'
      _ ≤ C • ν.restrict (K ∪ L) + D • ν.restrict (K ∪ L) := by
        gcongr
        · exact subset_union_left
        · exact subset_union_right
      _ = _ := (add_smul _ _ _).symm
  exact ⟨C + D, key h1 h3, key h2 h4⟩

theorem empty (μ ν : Measure X) : ComparableOn μ ν ∅ := ⟨0, by simp, by simp⟩

/-- Comparability near every point of a compact set gives comparability on the set. -/
theorem of_isCompact [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X] (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ N ∈ 𝓝 x, ComparableOn μ ν N) : ComparableOn μ ν K := by
  suffices ∃ L, K ⊆ L ∧ MeasurableSet L ∧ ComparableOn μ ν L by
    obtain ⟨L, h1, -, h3⟩ := this
    exact h3.mono h1 hK.measurableSet
  refine hK.induction_on (p := fun S => ∃ L, S ⊆ L ∧ MeasurableSet L ∧ ComparableOn μ ν L)
    ⟨∅, subset_rfl, MeasurableSet.empty, empty _ _⟩
    (fun S T hST ⟨L, h1, h2, h3⟩ => ⟨L, hST.trans h1, h2, h3⟩)
    (fun S T ⟨L, h1, h2, h3⟩ ⟨L', h1', h2', h3'⟩ =>
      ⟨L ∪ L', union_subset_union h1 h1', h2.union h2', h3.union h3'⟩) fun x hx => ?_
  obtain ⟨N, hN, hc⟩ := h x hx
  obtain ⟨O, hON, hO, hxO⟩ := mem_nhds_iff.1 hN
  exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), O, subset_rfl, hO.measurableSet,
    hc.mono hON hO.measurableSet⟩

theorem measure_eq_zero_iff (h : ComparableOn μ ν K) {s : Set X} (hs : s ⊆ K) :
    μ s = 0 ↔ ν s = 0 := by
  have key : ∀ {μ ν : Measure X} {C : ℝ≥0}, μ.restrict K ≤ C • ν.restrict K → ν s = 0 →
      μ s = 0 := by
    intro μ ν C h h0
    have h1 := h s
    rw [smul_apply, Measure.restrict_eq_self _ hs, Measure.restrict_eq_self _ hs, h0,
      smul_zero] at h1
    exact le_antisymm h1 bot_le
  obtain ⟨C, h1, h2⟩ := h
  exact ⟨key h2, key h1⟩

theorem measure_lt_top (h : ComparableOn μ ν K) (hK : ν K < ⊤) : μ K < ⊤ := by
  obtain ⟨C, h1, -⟩ := h
  have h2 := h1 K
  rw [smul_apply, Measure.restrict_apply_self, Measure.restrict_apply_self] at h2
  exact h2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hK)

end ComparableOn

/-! ### Measures that are locally comparable with Haar measure -/

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] {O O' U : Set M} {μ : Measure M}
  {e e' : OpenPartialHomeomorph M E} {x : M}

section

variable [FiniteDimensional ℝ E]

variable (I) in
/-- The measure `μ` on `M` is concentrated on the open set `O`, and in every smooth chart it is
comparable with Haar measure on every compact subset of the chart inside `O`. This is meant for
smooth manifolds without boundary. -/
structure IsLocallyHaarOn (O : Set M) (μ : Measure M) : Prop where
  isOpen : IsOpen O
  measure_compl : μ Oᶜ = 0
  comparable : ∀ e : OpenPartialHomeomorph M E, IsSmoothChart I e → ∀ K ⊆ chartSet e O,
    IsCompact K → ComparableOn (chartMeasure e μ) Measure.addHaar K

variable [BorelSpace M]

/-- Comparability with Haar measure near a point does not depend on the chart. -/
theorem ComparableOn.of_chart (he : IsSmoothChart I e) (he' : IsSmoothChart I e')
    (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (h : ∃ N ∈ 𝓝 (e x), ComparableOn (chartMeasure e μ) Measure.addHaar N) :
    ∃ N ∈ 𝓝 (e' x), ComparableOn (chartMeasure e' μ) Measure.addHaar N := by
  have := FiniteDimensional.proper_real E
  obtain ⟨N, hN, hc⟩ := h
  have hO := (isOpen_chartSet e' e.open_source).mem_nhds (mem_chartSet_of_mem hx' hx)
  have hT : ContDiffAt ℝ 1 (e ∘ e'.symm) (e' x) :=
    ((he.contDiffOn_transition he').contDiffAt hO).of_le (by simp)
  obtain ⟨C, N', hN', hC⟩ := hT.exists_addHaar_image_le
    (he.bijective_fderiv_transition he' (mem_chartSet_of_mem hx' hx)) Measure.addHaar
  have hpt : (e ∘ e'.symm) (e' x) = e x := by simp [e'.left_inv hx']
  have hpre : (e ∘ e'.symm) ⁻¹' N ∈ 𝓝 (e' x) :=
    hT.continuousAt.preimage_mem_nhds (by rwa [hpt])
  obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hN' hO) hpre)
  refine ⟨V, hV.mem_nhds hxV, ?_⟩
  obtain ⟨D, h1, h2⟩ := hc
  refine ComparableOn.of_forall_subset hV.measurableSet (C := D * C + C * D) fun A hA hAm => ?_
  have hAV : ∀ a ∈ A, a ∈ N' ∧ a ∈ chartSet e' e.source ∧ (e ∘ e'.symm) a ∈ N := fun a ha =>
    ⟨(hVsub (hA ha)).1.1, (hVsub (hA ha)).1.2, (hVsub (hA ha)).2⟩
  have hinj : InjOn (e ∘ e'.symm) A := injOn_transition.mono fun a ha => (hAV a ha).2.1
  have hBm : MeasurableSet ((e ∘ e'.symm) '' A) :=
    hAm.image_of_continuousOn_injOn
      ((he.contDiffOn_transition he').continuousOn.mono fun a ha => (hAV a ha).2.1) hinj
  have hBN : (e ∘ e'.symm) '' A ⊆ N := image_subset_iff.2 fun a ha => (hAV a ha).2.2
  obtain ⟨h3, h4⟩ := hC A (fun a ha => (hAV a ha).1) hAm hinj
  -- the two chart measures agree: both are the measure of the same set in `M`
  have key : chartMeasure e' μ A = chartMeasure e μ ((e ∘ e'.symm) '' A) := by
    rw [chartMeasure_apply hAm, chartMeasure_apply hBm]
    congr 1
    ext z
    constructor
    · rintro ⟨hz, hzA⟩
      have hz1 := (hAV _ hzA).2.1.2
      rw [mem_preimage, e'.left_inv hz] at hz1
      exact ⟨hz1, e' z, hzA, by simp [e'.left_inv hz]⟩
    · rintro ⟨hz, a, ha, haz⟩
      have ha1 := (hAV a ha).2.1
      have h5 : e'.symm a = z := e.injOn ha1.2 hz haz
      refine ⟨h5 ▸ e'.map_target ha1.1, ?_⟩
      rw [mem_preimage, ← h5, e'.right_inv ha1.1]
      exact ha
  have h1' := h1 ((e ∘ e'.symm) '' A)
  have h2' := h2 ((e ∘ e'.symm) '' A)
  rw [smul_apply, Measure.restrict_eq_self _ hBN, Measure.restrict_eq_self _ hBN] at h1' h2'
  rw [key]
  constructor
  · calc _ ≤ (D : ℝ≥0∞) * Measure.addHaar ((e ∘ e'.symm) '' A) := h1'
      _ ≤ D * (C * Measure.addHaar A) := by gcongr
      _ = ((D * C : ℝ≥0) : ℝ≥0∞) * Measure.addHaar A := by rw [ENNReal.coe_mul, mul_assoc]
      _ ≤ _ := by
        gcongr
        exact le_self_add
  · calc _ ≤ (C : ℝ≥0∞) * Measure.addHaar ((e ∘ e'.symm) '' A) := h4
      _ ≤ C * (D * chartMeasure e μ ((e ∘ e'.symm) '' A)) := by
        gcongr
        exact h2'
      _ = ((C * D : ℝ≥0) : ℝ≥0∞) * chartMeasure e μ ((e ∘ e'.symm) '' A) := by
        rw [ENNReal.coe_mul, mul_assoc]
      _ ≤ _ := by
        gcongr
        exact le_add_self

namespace IsLocallyHaarOn

/-- **One chart near every point of `O` is enough.** -/
theorem of_charts (hO : IsOpen O) (h0 : μ Oᶜ = 0)
    (h : ∀ x ∈ O, ∃ e : OpenPartialHomeomorph M E, IsSmoothChart I e ∧ x ∈ e.source ∧
      ∃ N ∈ 𝓝 (e x), ComparableOn (chartMeasure e μ) Measure.addHaar N) :
    IsLocallyHaarOn I O μ := by
  refine ⟨hO, h0, fun e' he' K hK hKc => ComparableOn.of_isCompact hKc fun y hy => ?_⟩
  obtain ⟨e, he, hx, hN⟩ := h (e'.symm y) (hK hy).2
  have h1 := ComparableOn.of_chart he he' hx (e'.map_target (hK hy).1) hN
  rwa [e'.right_inv (hK hy).1] at h1

omit [BorelSpace M] in
/-- Every point of a smooth chart inside `O` has a neighbourhood on which `μ` and Haar measure are
comparable; the neighbourhood may be chosen inside a given one. -/
theorem exists_comparableOn (h : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e) {y : E}
    (hy : y ∈ chartSet e O) {N : Set E} (hN : N ∈ 𝓝 y) :
    ∃ K ∈ 𝓝 y, K ⊆ N ∧ IsCompact K ∧ K ⊆ chartSet e O ∧
      ComparableOn (chartMeasure e μ) Measure.addHaar K := by
  have := FiniteDimensional.proper_real E
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds
    (inter_mem hN ((isOpen_chartSet e h.isOpen).mem_nhds hy))
  exact ⟨K, hK, hKs.trans inter_subset_left, hKc, hKs.trans inter_subset_right,
    h.comparable e he K (hKs.trans inter_subset_right) hKc⟩

/-- **Almost everywhere in a chart.** The property `P` need not be measurable. -/
theorem ae_chart_iff (h : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e) {P : M → Prop} :
    (∀ᵐ x ∂μ, x ∈ e.source → P x) ↔
      ∀ᵐ y ∂(Measure.addHaar : Measure E), y ∈ chartSet e O → P (e.symm y) := by
  have := FiniteDimensional.proper_real E
  -- on the chart inside `O` the two measures have the same null sets
  have key : ∀ {S : Set E}, S ⊆ chartSet e O →
      (chartMeasure e μ S = 0 ↔ (Measure.addHaar : Measure E) S = 0) := by
    intro S hS
    constructor <;> intro h0 <;> refine measure_null_of_locally_null _ fun y hy => ?_ <;>
      obtain ⟨K, hK, -, -, -, hKc⟩ := h.exists_comparableOn he (hS hy) univ_mem
    · exact ⟨S ∩ K, inter_mem_nhdsWithin _ hK,
        (hKc.measure_eq_zero_iff inter_subset_right).1 (measure_mono_null inter_subset_left h0)⟩
    · exact ⟨S ∩ K, inter_mem_nhdsWithin _ hK,
        (hKc.measure_eq_zero_iff inter_subset_right).2 (measure_mono_null inter_subset_left h0)⟩
  have h1 : (∀ᵐ x ∂μ, x ∈ e.source → P x) ↔
      ∀ᵐ y ∂chartMeasure e μ, y ∈ chartSet e O → P (e.symm y) := by
    rw [OpenPartialHomeomorph.ae_chartMeasure_iff]
    have hO : ∀ᵐ x ∂μ, x ∈ O := ae_iff.2 h.measure_compl
    refine eventually_congr (hO.mono fun x hxO => ?_)
    refine forall_congr' fun hx => ?_
    rw [e.left_inv hx]
    exact ⟨fun h _ => h, fun h => h (mem_chartSet_of_mem hx hxO)⟩
  rw [h1, ae_iff, ae_iff]
  exact key fun y hy => by
    simp only [mem_ofPred_eq, Classical.not_imp] at hy
    exact hy.1

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]

/-- **Almost everywhere on `M`** means almost everywhere in every smooth chart. -/
theorem ae_iff_forall_chart (h : IsLocallyHaarOn I O μ) {P : M → Prop} :
    (∀ᵐ x ∂μ, P x) ↔ ∀ e : OpenPartialHomeomorph M E, IsSmoothChart I e →
      ∀ᵐ y ∂(Measure.addHaar : Measure E), y ∈ chartSet e O → P (e.symm y) := by
  refine ⟨fun hP e he => (h.ae_chart_iff he).1 (hP.mono fun x hx _ => hx), fun hP => ?_⟩
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x _ => ?_
  have h1 := (h.ae_chart_iff (isSmoothChart_interiorChartAt x)).2
    (hP _ (isSmoothChart_interiorChartAt x))
  refine ⟨_, inter_mem_nhdsWithin _ (interiorChartAt_source_mem_nhds (I := I) x),
    measure_mono_null (fun y hy => ?_) (ae_iff.1 h1)⟩
  simp only [mem_ofPred_eq, Classical.not_imp]
  exact ⟨hy.2, hy.1⟩

omit [SecondCountableTopology M] in
/-- Open sets that meet `O` have positive measure. -/
theorem measure_pos (h : IsLocallyHaarOn I O μ) {W : Set M} (hW : IsOpen W)
    (hne : (W ∩ O).Nonempty) : 0 < μ W := by
  obtain ⟨x, hxW, hxO⟩ := hne
  have hx := mem_interiorChartAt_source (I := I) x
  have he := isSmoothChart_interiorChartAt (I := I) x
  set e := interiorChartAt I x
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 : ∀ᵐ x ∂μ, x ∈ e.source → x ∉ W := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx _ using hx
  have h2 : 0 < (Measure.addHaar : Measure E) (chartSet e (O ∩ W)) :=
    (isOpen_chartSet e (h.isOpen.inter hW)).measure_pos _
      ⟨e x, mem_chartSet_of_mem hx ⟨hxO, hxW⟩⟩
  refine h2.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [(h.ae_chart_iff he).1 h1] with y hy hy'
  exact hy ⟨hy'.1, hy'.2.1⟩ hy'.2.2

omit [SecondCountableTopology M] in
/-- Every point of `O` has a neighbourhood of finite measure. -/
theorem finiteAtFilter_nhds (h : IsLocallyHaarOn I O μ) (hx : x ∈ O) : μ.FiniteAtFilter (𝓝 x) := by
  have hx' := mem_interiorChartAt_source (I := I) x
  have he := isSmoothChart_interiorChartAt (I := I) x
  set e := interiorChartAt I x
  obtain ⟨K, hK, -, hKc, -, hc⟩ := h.exists_comparableOn he (mem_chartSet_of_mem hx' hx) univ_mem
  have := FiniteDimensional.proper_real E
  refine ⟨e.source ∩ e ⁻¹' K, inter_mem (e.open_source.mem_nhds hx')
    ((e.continuousAt hx').preimage_mem_nhds hK), ?_⟩
  rw [← chartMeasure_apply hKc.measurableSet]
  exact hc.measure_lt_top hKc.measure_lt_top

omit [SecondCountableTopology M] in
/-- Compact subsets of `O` have finite measure. -/
theorem measure_lt_top_of_isCompact (h : IsLocallyHaarOn I O μ) {K : Set M} (hK : IsCompact K)
    (hKO : K ⊆ O) : μ K < ⊤ :=
  hK.measure_lt_top_of_nhdsWithin fun _ hx =>
    (h.finiteAtFilter_nhds (hKO hx)).filter_mono nhdsWithin_le_nhds

omit [SecondCountableTopology M] in
theorem isLocallyFiniteMeasure (h : IsLocallyHaarOn I univ μ) : IsLocallyFiniteMeasure μ :=
  ⟨fun x => h.finiteAtFilter_nhds (mem_univ x)⟩

theorem sigmaFinite (h : IsLocallyHaarOn I O μ) : SigmaFinite μ := by
  choose! N hN hNf using fun x (hx : x ∈ O) => h.finiteAtFilter_nhds hx
  obtain ⟨t, htO, ht, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    fun x hx => mem_nhdsWithin_of_mem_nhds (a := x) (s := N x) (t := O) (hN x hx)
  refine Measure.sigmaFinite_of_countable (S := insert Oᶜ (N '' t)) ((ht.image N).insert _) ?_ ?_
  · rintro s (rfl | ⟨x, hx, rfl⟩)
    · rw [h.measure_compl]
      exact ENNReal.zero_lt_top
    · exact hNf x (htO hx)
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ O
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
      exact ⟨N y, Or.inr ⟨y, hy, rfl⟩, hxy⟩
    · exact ⟨Oᶜ, Or.inl rfl, hx⟩

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] in
/-- Restriction to a smaller open set. -/
theorem restrict (h : IsLocallyHaarOn I O μ) (hO' : IsOpen O') (hsub : O' ⊆ O) :
    IsLocallyHaarOn I O' (μ.restrict O') := by
  have := FiniteDimensional.proper_real E
  refine ⟨hO', by rw [Measure.restrict_apply hO'.measurableSet.compl]; simp,
    fun e he K hK hKc => ?_⟩
  have h1 : (chartMeasure e (μ.restrict O')).restrict K = (chartMeasure e μ).restrict K := by
    ext s hs
    have hsK := hs.inter hKc.measurableSet
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, chartMeasure_apply hsK,
      chartMeasure_apply hsK, Measure.restrict_apply' hO'.measurableSet]
    congr 1
    refine inter_eq_left.2 fun x hx => ?_
    have h2 := (hK hx.2.2).2
    rwa [mem_preimage, e.left_inv hx.1] at h2
  have h3 := h.comparable e he K (hK.trans (chartSet_mono e hsub)) hKc
  rwa [ComparableOn, ← h1] at h3

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] in
/-- Multiplication by a continuous positive density. -/
theorem withDensity (h : IsLocallyHaarOn I O μ) {ρ : M → ℝ≥0} (hρ : ContinuousOn ρ O)
    (hpos : ∀ x ∈ O, 0 < ρ x) : IsLocallyHaarOn I O (μ.withDensity fun x => ρ x) := by
  have := FiniteDimensional.proper_real E
  refine ⟨h.isOpen, withDensity_absolutelyContinuous _ _ h.measure_compl, fun e he K hK hKc => ?_⟩
  refine ComparableOn.trans ?_ (h.comparable e he K hK hKc)
  have hc : IsCompact (e.symm '' K) :=
    hKc.image_of_continuousOn (e.continuousOn_symm.mono fun y hy => (hK hy).1)
  have hcO : e.symm '' K ⊆ O := image_subset_iff.2 fun y hy => (hK hy).2
  obtain ⟨b, hb⟩ := hc.bddAbove_image (hρ.mono hcO)
  obtain ⟨b', hb'⟩ := hc.bddAbove_image
    ((hρ.mono hcO).inv₀ fun x hx => (hpos x (hcO hx)).ne')
  refine ComparableOn.of_forall_subset hKc.measurableSet (C := b + b') fun A hA hAm => ?_
  have hBm : MeasurableSet (e.source ∩ e ⁻¹' A) :=
    ContinuousOn.measurableSet_inter_preimage e.continuousOn e.open_source.measurableSet hAm
  have hB : ∀ x ∈ e.source ∩ e ⁻¹' A, x ∈ e.symm '' K := fun x hx =>
    ⟨e x, hA hx.2, e.left_inv hx.1⟩
  rw [chartMeasure_apply hAm, chartMeasure_apply hAm, withDensity_apply _ hBm]
  constructor
  · calc _ ≤ ∫⁻ _ in e.source ∩ e ⁻¹' A, (b : ℝ≥0∞) ∂μ :=
        setLIntegral_mono' hBm fun x hx => ENNReal.coe_le_coe.2 (hb ⟨x, hB x hx, rfl⟩)
      _ = b * μ (e.source ∩ e ⁻¹' A) := setLIntegral_const _ _
      _ ≤ _ := by
        gcongr
        exact le_self_add
  · calc μ (e.source ∩ e ⁻¹' A) = ∫⁻ _ in e.source ∩ e ⁻¹' A, 1 ∂μ := by simp
      _ ≤ ∫⁻ x in e.source ∩ e ⁻¹' A, b' * ρ x ∂μ := by
        refine setLIntegral_mono' hBm fun x hx => ?_
        have h1 : (ρ x)⁻¹ ≤ b' := hb' ⟨x, hB x hx, rfl⟩
        have h2 : 1 ≤ b' * ρ x := by
          rw [← inv_mul_cancel₀ (hpos x (hcO (hB x hx))).ne']
          gcongr
        exact_mod_cast h2
      _ = b' * ∫⁻ x in e.source ∩ e ⁻¹' A, ρ x ∂μ :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
      _ ≤ _ := by
        gcongr
        exact le_add_self

/-- In positive dimension points have measure `0`. So a Dirac measure is not an example. -/
theorem measure_singleton [Nontrivial E] (h : IsLocallyHaarOn I O μ) (x : M) : μ {x} = 0 := by
  have h1 : ∀ᵐ z ∂μ, z ≠ x := by
    refine h.ae_iff_forall_chart.2 fun e _ => ?_
    have h2 : ∀ᵐ y ∂(Measure.addHaar : Measure E), y ≠ e x := by simp [ae_iff]
    filter_upwards [h2] with y hy hyO hyx
    exact hy (by rw [← hyx, e.right_inv hyO.1])
  simpa [ae_iff] using h1

/-- A locally Lipschitz function is differentiable at `μ`-almost every point. -/
theorem ae_mdifferentiableAt (h : IsLocallyHaarOn I O μ) {χ : M → ℝ} (hU : IsOpen U)
    (hχ : MLocallyLipschitzOn I U χ) :
    ∀ᵐ x ∂μ, x ∈ U → MDifferentiableAt I 𝓘(ℝ, ℝ) χ x := by
  refine h.ae_iff_forall_chart.2 fun e he => ?_
  filter_upwards [hχ.ae_mdifferentiableAt hU he] with y hy hyO hyU using hy ⟨hyO.1, hyU⟩

end IsLocallyHaarOn

end

/-- Two Haar measures are comparable on every set. -/
theorem ComparableOn.of_isAddHaar [FiniteDimensional ℝ E] (μ ν : Measure E) [μ.IsAddHaarMeasure]
    [ν.IsAddHaarMeasure] (K : Set E) : ComparableOn μ ν K := by
  have := FiniteDimensional.proper_real E
  set c : ℝ≥0 := Measure.addHaarScalarFactor μ ν
  have hc0 : c ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hc : μ = c • ν := Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨c + c⁻¹, ?_, ?_⟩
  · rw [hc, Measure.restrict_smul]
    gcongr
    exact le_self_add
  · calc ν.restrict K = c⁻¹ • c • ν.restrict K := by
          rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = c⁻¹ • μ.restrict K := by rw [hc, Measure.restrict_smul]
      _ ≤ _ := by
        gcongr
        exact le_add_self

/-- **Example.** Every Haar measure on a vector space is locally comparable with Haar measure. -/
theorem isLocallyHaarOn_univ_of_isAddHaar [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] : IsLocallyHaarOn 𝓘(ℝ, E) univ μ := by
  have := FiniteDimensional.proper_real E
  refine IsLocallyHaarOn.of_charts isOpen_univ (by simp) fun x _ =>
    ⟨_, IsSmoothChart.refl, mem_univ x, univ, univ_mem, ?_⟩
  have h1 : chartMeasure (OpenPartialHomeomorph.refl E) μ = μ := by
    ext s hs
    rw [chartMeasure_apply hs]
    simp
  rw [h1]
  exact ComparableOn.of_isAddHaar _ _ _

/-! ### Consequences for the weak exterior derivative -/

namespace MHasWeakExtDeriv

variable [FiniteDimensional ℝ E] [BorelSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
  {η η' : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}

/-- **Changes on null sets do not matter.** -/
theorem congr_ae (h : MHasWeakExtDeriv I U ω η) (hμ : IsLocallyHaarOn I O μ) (hU : U ⊆ O)
    (h1 : ∀ᵐ x ∂μ, x ∈ U → ω x = ω' x) (h2 : ∀ᵐ x ∂μ, x ∈ U → η x = η' x) :
    MHasWeakExtDeriv I U ω' η' := by
  refine ⟨h.isOpen, fun e he => (h.inChart e he).congr_ae ?_ ?_⟩
  · filter_upwards [(hμ.ae_chart_iff he).1 (h1.mono fun x hx _ => hx)] with y hy hyU
    simp only [formInChart, hy ⟨hyU.1, hU hyU.2⟩ hyU.2]
  · filter_upwards [(hμ.ae_chart_iff he).1 (h2.mono fun x hx _ => hx)] with y hy hyU
    simp only [formInChart, hy ⟨hyU.1, hU hyU.2⟩ hyU.2]

variable [CompleteSpace F]

/-- **The weak exterior derivative is unique almost everywhere.** -/
theorem unique_ae [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
    (h : MHasWeakExtDeriv I U ω η) (h' : MHasWeakExtDeriv I U ω η') (hμ : IsLocallyHaarOn I O μ) :
    ∀ᵐ x ∂μ, x ∈ U → η x = η' x := by
  refine hμ.ae_iff_forall_chart.2 fun e he => ?_
  filter_upwards [h.unique h' he] with y hy hyO hyU
  have h1 := hy ⟨hyO.1, hyU⟩
  rw [← e.right_inv hyO.1] at h1
  exact (formInChart_apply_chart_inj he (e.map_target hyO.1)).1 h1

/-- The weak exterior derivative vanishes where the form vanishes. -/
theorem ae_eq_zero_of_notMem [IsManifold I ∞ M] [BoundarylessManifold I M]
    [SecondCountableTopology M] (h : MHasWeakExtDeriv I O ω η) (hμ : IsLocallyHaarOn I O μ)
    {K : Set M} (hK : IsClosed K) (h0 : ∀ᵐ x ∂μ, x ∉ K → ω x = 0) :
    ∀ᵐ x ∂μ, x ∉ K → η x = 0 := by
  have hU : IsOpen (O \ K) := hμ.isOpen.sdiff hK
  have h1 : MHasWeakExtDeriv I (O \ K) ω fun _ => 0 :=
    (MHasWeakExtDeriv.zero hU).congr_ae hμ sdiff_subset
      (h0.mono fun x hx hx' => (hx hx'.2).symm) (Eventually.of_forall fun _ _ => rfl)
  filter_upwards [(h.mono sdiff_subset hU).unique_ae h1 hμ,
    (ae_iff.2 hμ.measure_compl : ∀ᵐ x ∂μ, x ∈ O)] with x hx hxO hxK using hx ⟨hxO, hxK⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The weak exterior derivative is closed** for `L^p` convergence on compact sets, in one chart
near every point. Nothing is assumed on the limits `ω₀` and `η₀`. -/
theorem of_tendsto_eLpNorm {ι : Type*} {l : Filter ι} [l.NeBot] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ω : ι → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {η : ι → ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    {ω₀ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {η₀ : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    (h : ∀ i, MHasWeakExtDeriv I U (ω i) (η i))
    (hlim : ∀ x ∈ U, ∃ e : OpenPartialHomeomorph M E, IsSmoothChart I e ∧ x ∈ e.source ∧
      ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ ∀ K ⊆ chartSet e V, IsCompact K →
        Tendsto (fun i => eLpNorm (formInChart I e (ω i) - formInChart I e ω₀) p
          (Measure.addHaar.restrict K)) l (𝓝 0) ∧
        Tendsto (fun i => eLpNorm (formInChart I e (η i) - formInChart I e η₀) p
          (Measure.addHaar.restrict K)) l (𝓝 0)) :
    MHasWeakExtDeriv I U ω₀ η₀ := by
  refine of_charts (h (nonempty_of_neBot l).some).isOpen fun x hx => ?_
  obtain ⟨e, he, hxe, V, hVU, hV, hxV, hK⟩ := hlim x hx
  exact ⟨e, he, hxe, V, hV, hxV, HasWeakExtDeriv.of_tendsto_eLpNorm hp
    (fun i => ((h i).mono hVU hV).inChart e he) (fun K hKV hKc => (hK K hKV hKc).1)
      fun K hKV hKc => (hK K hKV hKc).2⟩

end MHasWeakExtDeriv
