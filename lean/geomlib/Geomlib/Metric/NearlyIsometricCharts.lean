/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.HausdorffVolume

/-!
# Metric spaces with nearly isometric charts

`HasNearlyIsometricCharts F X`: for every `K > 1` the metric space `X` has charts with values in the
Euclidean space `F` that are `K`-Lipschitz in both directions. Riemannian manifolds have this
property. It passes to products with the distance `√(d₁² + d₂²)`, and it is enough for statements on
the volume.

## Main statements

* `hasNearlyIsometricCharts_of_isRiemannianManifold`: Riemannian manifolds have such charts.
* `HasNearlyIsometricCharts.isLocallyFiniteMeasure_vol`,
  `HasNearlyIsometricCharts.isOpenPosMeasure_vol`.
* `HasNearlyIsometricCharts.prod`: the product of two such spaces.
* `HasNearlyIsometricCharts.vol_prod`: **the volume of a product is the product of the volumes**.
-/

open MeasureTheory Set Filter Metric MetricMeasure Module Bundle
open scoped ENNReal NNReal Topology Manifold ContDiff

noncomputable section

variable {F F' : Type*} [NormedAddCommGroup F] [NormedAddCommGroup F'] {X Y : Type*}
  [MetricSpace X] [MetricSpace Y] {K : ℝ≥0}

/-- A chart that is `K`-Lipschitz in both directions. -/
structure IsLipschitzChart (K : ℝ≥0) (e : OpenPartialHomeomorph X F) : Prop where
  lipschitzOnWith : LipschitzOnWith K e e.source
  lipschitzOnWith_symm : LipschitzOnWith K e.symm e.target

variable (F X) in
/-- For every `K > 1` the space `X` has charts with values in `F` that are `K`-Lipschitz in both
directions. -/
def HasNearlyIsometricCharts : Prop :=
  ∀ (x : X) (K : ℝ≥0), 1 < K →
    ∃ e : OpenPartialHomeomorph X F, x ∈ e.source ∧ IsLipschitzChart K e

/-! ### Examples -/

theorem hasNearlyIsometricCharts_self : HasNearlyIsometricCharts F F := fun x _ hK =>
  ⟨.refl F, mem_univ x, ⟨fun a _ b _ => (LipschitzWith.id.weaken hK.le) a b,
    fun a _ b _ => (LipschitzWith.id.weaken hK.le) a b⟩⟩

/-- Riemannian manifolds have nearly isometric charts. -/
theorem hasNearlyIsometricCharts_of_isRiemannianManifold {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H X] [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace I x)]
    [IsContinuousRiemannianBundle E fun x : X => TangentSpace I x] [IsRiemannianManifold I X]
    [BoundarylessManifold I X] : HasNearlyIsometricCharts E X := by
  intro x K hK
  obtain ⟨e, he, hx, -, hL⟩ := exists_chart_lipschitz I x
  obtain ⟨r, ⟨h1, h2, h3⟩, hr⟩ := ((hL K hK).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr
  refine ⟨(e.symm.restrOpen (ball (e x) r) isOpen_ball).symm, ?_, ?_, ?_⟩
  · simp [hx, hr0]
  · refine h2.mono fun y hy => ?_
    have hy' : y ∈ e.source ∧ e y ∈ ball (e x) r := by simpa using hy
    exact ⟨e y, ball_subset_closedBall hy'.2, e.left_inv hy'.1⟩
  · refine h3.mono fun y hy => ?_
    have hy' : y ∈ e.target ∧ y ∈ ball (e x) r := by simpa using hy
    exact ball_subset_closedBall hy'.2

theorem IsClosedRicciNonneg.hasNearlyIsometricCharts {n : ℕ} (h : IsClosedRicciNonneg n X) :
    HasNearlyIsometricCharts (EuclideanSpace ℝ (Fin n)) X := by
  obtain ⟨_, _, _, _, _, _, _, -⟩ := h
  exact hasNearlyIsometricCharts_of_isRiemannianManifold (𝓡 n)

/-- Another Euclidean space for the charts. -/
theorem HasNearlyIsometricCharts.congr [InnerProductSpace ℝ F] [InnerProductSpace ℝ F']
    (h : HasNearlyIsometricCharts F X) (L : F ≃ₗᵢ[ℝ] F') :
    HasNearlyIsometricCharts F' X := by
  intro x K hK
  obtain ⟨e, hx, h1, h2⟩ := h x K hK
  refine ⟨e.trans L.toHomeomorph.toOpenPartialHomeomorph, by simpa using hx, ?_, ?_⟩
  · intro a ha b hb
    have ha' : a ∈ e.source := by simpa using ha
    have hb' : b ∈ e.source := by simpa using hb
    exact (L.isometry.edist_eq _ _).trans_le (h1 ha' hb')
  · intro a ha b hb
    have ha' : L.symm a ∈ e.target := by simpa using ha
    have hb' : L.symm b ∈ e.target := by simpa using hb
    exact (h2 ha' hb').trans_eq (by rw [L.symm.isometry.edist_eq])

/-- A space of positive dimension has more than one point. -/
theorem HasNearlyIsometricCharts.nontrivial [NormedSpace ℝ F] {k : ℕ} [Nonempty X]
    (hX : HasNearlyIsometricCharts F X)
    (hk : finrank ℝ F = k) (hk0 : 0 < k) : Nontrivial X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨e, hx, -⟩ := hX x 2 one_lt_two
  have : Nontrivial F := nontrivial_of_finrank_pos (R := ℝ) (hk ▸ hk0)
  have h1 : ∀ᶠ p in 𝓝[≠] (e x), p ∈ e.target :=
    nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source hx))
  obtain ⟨p, hp, hpx⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨e.symm p, x, fun h => hpx (by rw [← h, e.right_inv hp]; rfl)⟩

/-! ### The product -/

section prod

/-- The product of two charts. -/
def OpenPartialHomeomorph.l2Prod (e : OpenPartialHomeomorph X F) (e' : OpenPartialHomeomorph Y F') :
    OpenPartialHomeomorph (WithLp 2 (X × Y)) (WithLp 2 (F × F')) :=
  (WithLp.homeomorphProd 2 X Y).toOpenPartialHomeomorph.trans
    ((e.prod e').trans (WithLp.homeomorphProd 2 F F').symm.toOpenPartialHomeomorph)

variable {e : OpenPartialHomeomorph X F} {e' : OpenPartialHomeomorph Y F'}

theorem l2Prod_apply (z : WithLp 2 (X × Y)) :
    e.l2Prod e' z = WithLp.toLp 2 (e z.fst, e' z.snd) := rfl

theorem l2Prod_symm_apply (z : WithLp 2 (F × F')) :
    (e.l2Prod e').symm z = WithLp.toLp 2 (e.symm z.fst, e'.symm z.snd) := rfl

theorem mem_l2Prod_source {z : WithLp 2 (X × Y)} :
    z ∈ (e.l2Prod e').source ↔ z.fst ∈ e.source ∧ z.snd ∈ e'.source := by
  simp [OpenPartialHomeomorph.l2Prod]
  rfl

theorem mem_l2Prod_target {z : WithLp 2 (F × F')} :
    z ∈ (e.l2Prod e').target ↔ z.fst ∈ e.target ∧ z.snd ∈ e'.target := by
  simp [OpenPartialHomeomorph.l2Prod]
  rfl

/-- The distance of a product. -/
theorem WithLp.dist_eq_sqrt (z w : WithLp 2 (X × Y)) :
    dist z w = √(dist z.fst w.fst ^ 2 + dist z.snd w.snd ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num), Real.sqrt_eq_rpow]
  norm_num

omit [MetricSpace X] [MetricSpace Y] in
/-- The product of two `K`-Lipschitz maps is `K`-Lipschitz for the distance `√(d₁² + d₂²)`. -/
theorem LipschitzOnWith.l2Prod {X Y Z W : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [MetricSpace W] {f : X → Z} {g : Y → W} {s : Set X} {t : Set Y} (hf : LipschitzOnWith K f s)
    (hg : LipschitzOnWith K g t) :
    LipschitzOnWith K (fun z : WithLp 2 (X × Y) => WithLp.toLp 2 (f z.fst, g z.snd))
      {z | z.fst ∈ s ∧ z.snd ∈ t} := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  rw [WithLp.dist_eq_sqrt, WithLp.dist_eq_sqrt]
  have h1 := hf.dist_le_mul _ ha.1 _ hb.1
  have h2 := hg.dist_le_mul _ ha.2 _ hb.2
  calc √(dist (f a.fst) (f b.fst) ^ 2 + dist (g a.snd) (g b.snd) ^ 2)
      ≤ √((K * dist a.fst b.fst) ^ 2 + (K * dist a.snd b.snd) ^ 2) := by gcongr
    _ = √((K : ℝ) ^ 2 * (dist a.fst b.fst ^ 2 + dist a.snd b.snd ^ 2)) := by ring_nf
    _ = K * √(dist a.fst b.fst ^ 2 + dist a.snd b.snd ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq K.coe_nonneg]

theorem IsLipschitzChart.l2Prod (h : IsLipschitzChart K e) (h' : IsLipschitzChart K e') :
    IsLipschitzChart K (e.l2Prod e') :=
  ⟨(h.lipschitzOnWith.l2Prod h'.lipschitzOnWith).mono fun _ hz => mem_l2Prod_source.1 hz,
    (h.lipschitzOnWith_symm.l2Prod h'.lipschitzOnWith_symm).mono
      fun _ hz => mem_l2Prod_target.1 hz⟩

theorem HasNearlyIsometricCharts.prod (h : HasNearlyIsometricCharts F X)
    (h' : HasNearlyIsometricCharts F' Y) :
    HasNearlyIsometricCharts (WithLp 2 (F × F')) (WithLp 2 (X × Y)) := by
  intro z K hK
  obtain ⟨e, hx, he⟩ := h z.fst K hK
  obtain ⟨e', hy, he'⟩ := h' z.snd K hK
  exact ⟨e.l2Prod e', mem_l2Prod_source.2 ⟨hx, hy⟩, he.l2Prod he'⟩

end prod

/-! ### The volume -/

section volume

variable [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {e : OpenPartialHomeomorph X F}

theorem IsLipschitzChart.vol_le (h : IsLipschitzChart K e) (hn : finrank ℝ F = n) {A : Set X}
    (hA : A ⊆ e.source) : vol n X A ≤ (K : ℝ≥0∞) ^ n * volume (e.target ∩ e.symm ⁻¹' A) := by
  have h1 := (h.lipschitzOnWith_symm.mono
    (inter_subset_left (t := e.symm ⁻¹' A))).euclideanHausdorffMeasure_image_le n
  rw [← hn, InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hn,
    ← e.image_eq_target_inter_inv_preimage hA] at h1
  have h2 : e.symm '' (e '' A) = A := e.symm_image_image_of_subset_source hA
  rwa [h2, e.image_eq_target_inter_inv_preimage hA] at h1

theorem IsLipschitzChart.le_vol (h : IsLipschitzChart K e) (hn : finrank ℝ F = n) {A : Set X}
    (hA : A ⊆ e.source) : volume (e.target ∩ e.symm ⁻¹' A) ≤ (K : ℝ≥0∞) ^ n * vol n X A := by
  have h1 := (h.lipschitzOnWith.mono hA).euclideanHausdorffMeasure_image_le n
  rwa [← hn, InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hn,
    e.image_eq_target_inter_inv_preimage hA] at h1

theorem HasNearlyIsometricCharts.isLocallyFiniteMeasure_vol (h : HasNearlyIsometricCharts F X)
    (hn : finrank ℝ F = n) : IsLocallyFiniteMeasure (vol n X) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨e, hx, he⟩ := h x 2 one_lt_two
  have h1 : e.source ∩ e ⁻¹' ball (e x) 1 ∈ 𝓝 x :=
    inter_mem (e.open_source.mem_nhds hx) (e.continuousAt hx (ball_mem_nhds _ one_pos))
  refine ⟨_, h1, (he.vol_le hn inter_subset_left).trans_lt ?_⟩
  refine ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    ((measure_mono fun y hy => ?_).trans_lt (measure_ball_lt_top (x := e x) (r := 1)))
  have h2 := hy.2.2
  rwa [mem_preimage, e.right_inv hy.1] at h2

theorem HasNearlyIsometricCharts.isFiniteMeasure_vol [CompactSpace X]
    (h : HasNearlyIsometricCharts F X) (hn : finrank ℝ F = n) : IsFiniteMeasure (vol n X) :=
  have := h.isLocallyFiniteMeasure_vol hn
  ⟨isCompact_univ.measure_lt_top⟩

theorem HasNearlyIsometricCharts.isOpenPosMeasure_vol (h : HasNearlyIsometricCharts F X)
    (hn : finrank ℝ F = n) : (vol n X).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hxU⟩ h0 => ?_⟩
  obtain ⟨e, hx, he⟩ := h x 2 one_lt_two
  have h1 := he.le_vol hn (A := e.source ∩ U) inter_subset_left
  rw [measure_mono_null inter_subset_right h0, mul_zero] at h1
  have h2 : IsOpen (e.target ∩ e.symm ⁻¹' (e.source ∩ U)) :=
    e.symm.isOpen_inter_preimage (e.open_source.inter hU)
  refine (h2.measure_pos volume ⟨e x, e.map_source hx, ?_⟩).ne' (le_antisymm h1 bot_le)
  rw [mem_preimage, e.left_inv hx]
  exact ⟨hx, hxU⟩

end volume

/-! ### The volume of a product -/

section vol_prod

variable [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] [MeasurableSpace F'] [BorelSpace F']
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] {k l : ℕ}

/-- The measure on `X` that a chart carries from its target. -/
private def chartMeasure (e : OpenPartialHomeomorph X F) : Measure X :=
  (volume.restrict e.target).map e.symm

private instance (e : OpenPartialHomeomorph X F) : SFinite (chartMeasure e) :=
  inferInstanceAs (SFinite ((volume.restrict e.target).map e.symm))

private theorem aemeasurable_symm (e : OpenPartialHomeomorph X F) :
    AEMeasurable e.symm (volume.restrict e.target) :=
  e.continuousOn_symm.aemeasurable e.open_target.measurableSet

private theorem chartMeasure_apply (e : OpenPartialHomeomorph X F) {A : Set X}
    (hA : MeasurableSet A) : chartMeasure e A = volume (e.target ∩ e.symm ⁻¹' A) := by
  rw [chartMeasure, Measure.map_apply_of_aemeasurable (aemeasurable_symm e) hA, inter_comm,
    Measure.restrict_apply₀' e.open_target.measurableSet.nullMeasurableSet]

private theorem chartMeasure_prod (e : OpenPartialHomeomorph X F) (e' : OpenPartialHomeomorph Y F')
    [SecondCountableTopology X] [SecondCountableTopology Y] {A : Set (WithLp 2 (X × Y))}
    (hA : MeasurableSet A) : (chartMeasure e).prod (chartMeasure e') (WithLp.toLp 2 ⁻¹' A) =
      chartMeasure (e.l2Prod e') A := by
  have h1 : MeasurableSet (WithLp.toLp 2 ⁻¹' A : Set (X × Y)) := WithLp.measurable_toLp 2 _ hA
  have h2 := e.open_target.measurableSet.prod e'.open_target.measurableSet
  rw [chartMeasure, chartMeasure, Measure.map_prod_map_of_aemeasurable _ _ (aemeasurable_symm e)
    (aemeasurable_symm e'), Measure.prod_restrict, Measure.map_apply_of_aemeasurable _ h1,
    Measure.restrict_apply₀' h2.nullMeasurableSet, chartMeasure_apply _ hA, inter_comm,
    ← Measure.volume_eq_prod,
    ← (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod F F').measure_preimage_equiv]
  · congr 1
    ext z
    rw [mem_inter_iff, mem_l2Prod_target]
    rfl
  · rw [← Measure.prod_restrict]
    exact (aemeasurable_symm e).prodMap (aemeasurable_symm e')

variable {e : OpenPartialHomeomorph X F} {e' : OpenPartialHomeomorph Y F'}

private theorem IsLipschitzChart.restrict_le (h : IsLipschitzChart K e) (hk : finrank ℝ F = k) :
    (vol k X).restrict e.source ≤ ((K : ℝ≥0∞) ^ k) • chartMeasure e := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.restrict_apply hA, smul_apply, smul_eq_mul, chartMeasure_apply e hA]
  refine (h.vol_le hk inter_subset_right).trans ?_
  gcongr
  exact inter_subset_left

private theorem IsLipschitzChart.chartMeasure_le (h : IsLipschitzChart K e)
    (hk : finrank ℝ F = k) :
    chartMeasure e ≤ ((K : ℝ≥0∞) ^ k) • (vol k X).restrict e.source := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hA, chartMeasure_apply e hA]
  refine le_trans (measure_mono fun y hy => ?_) (h.le_vol hk inter_subset_right)
  exact ⟨hy.1, hy.2, e.map_target hy.1⟩

private theorem le_of_forall_one_lt {Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {μ ν : Measure Z} (d : ℕ)
    (h : ∀ K : ℝ≥0, 1 < K → ∀ x, ∃ U ∈ 𝓝 x, ∀ A ⊆ U, MeasurableSet A →
      μ A ≤ (K : ℝ≥0∞) ^ d * ν A) : μ ≤ ν := by
  refine Measure.le_iff.2 fun A _ => ?_
  have h1 : Tendsto (fun K : ℝ≥0 => (K : ℝ≥0∞) ^ d * ν A) (𝓝[>] 1)
      (𝓝 (((1 : ℝ≥0) : ℝ≥0∞) ^ d * ν A)) := by
    refine ENNReal.Tendsto.mul_const (Tendsto.mono_left ?_ nhdsWithin_le_nhds) (Or.inl (by simp))
    exact ((ENNReal.continuous_pow _).comp ENNReal.continuous_coe).tendsto _
  rw [ENNReal.coe_one, one_pow, one_mul] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with K hK
  exact Measure.le_of_forall_exists_nhds (ν := (K : ℝ≥0∞) ^ d • ν) (h K hK) A

/-- **The volume of a product is the product of the volumes.** -/
theorem HasNearlyIsometricCharts.vol_prod [SecondCountableTopology X] [SecondCountableTopology Y]
    (h : HasNearlyIsometricCharts F X) (h' : HasNearlyIsometricCharts F' Y)
    (hk : finrank ℝ F = k) (hl : finrank ℝ F' = l) :
    vol (k + l) (WithLp 2 (X × Y)) = ((vol k X).prod (vol l Y)).map (WithLp.toLp 2) := by
  have hf := h.isLocallyFiniteMeasure_vol hk
  have hf' := h'.isLocallyFiniteMeasure_vol hl
  have hkl : finrank ℝ (WithLp 2 (F × F')) = k + l := by
    rw [(WithLp.linearEquiv 2 ℝ (F × F')).finrank_eq, finrank_prod, hk, hl]
  have hm : Measurable (WithLp.toLp 2 : X × Y → WithLp 2 (X × Y)) := WithLp.measurable_toLp 2 _
  -- the restriction to the domain of a product of charts
  have hr : ∀ (e : OpenPartialHomeomorph X F) (e' : OpenPartialHomeomorph Y F')
      (A : Set (WithLp 2 (X × Y))), A ⊆ (e.l2Prod e').source → MeasurableSet A →
      ((vol k X).prod (vol l Y)).map (WithLp.toLp 2) A =
        ((vol k X).restrict e.source).prod ((vol l Y).restrict e'.source)
          (WithLp.toLp 2 ⁻¹' A) := by
    intro e e' A hA hAm
    have h1 : (WithLp.toLp 2 ⁻¹' A : Set (X × Y)) ⊆ e.source ×ˢ e'.source :=
      fun z hz => mem_l2Prod_source.1 (hA hz)
    rw [Measure.map_apply hm hAm, Measure.prod_restrict, Measure.restrict_apply (hm hAm),
      inter_eq_left.2 h1]
  refine le_antisymm (le_of_forall_one_lt ((k + l) + (k + l)) fun K hK z => ?_)
    (le_of_forall_one_lt ((k + l) + (k + l)) fun K hK z => ?_)
  all_goals
    obtain ⟨e, hx, he⟩ := h z.fst K hK
    obtain ⟨e', hy, he'⟩ := h' z.snd K hK
    have hE := he.l2Prod he'
    refine ⟨_, (e.l2Prod e').open_source.mem_nhds (mem_l2Prod_source.2 ⟨hx, hy⟩),
      fun A hA hAm => ?_⟩
    rw [hr e e' A hA hAm, pow_add, mul_assoc]
  · refine (hE.vol_le hkl hA).trans ?_
    rw [← chartMeasure_apply _ hAm, ← chartMeasure_prod e e' hAm]
    gcongr
    refine (Measure.prod_mono (he.chartMeasure_le hk) (he'.chartMeasure_le hl) _).trans_eq ?_
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, smul_apply, smul_eq_mul,
      ← pow_add]
  · refine (Measure.prod_mono (he.restrict_le hk) (he'.restrict_le hl) _).trans ?_
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, smul_apply, smul_eq_mul,
      ← pow_add, chartMeasure_prod e e' hAm, chartMeasure_apply _ hAm]
    gcongr
    exact hE.le_vol hkl hA

/-- The total volume of a product. -/
theorem HasNearlyIsometricCharts.vol_real_univ_prod [SecondCountableTopology X]
    [SecondCountableTopology Y] (h : HasNearlyIsometricCharts F X)
    (h' : HasNearlyIsometricCharts F' Y) (hk : finrank ℝ F = k) (hl : finrank ℝ F' = l) :
    (vol (k + l) (WithLp 2 (X × Y))).real univ = (vol k X).real univ * (vol l Y).real univ := by
  have hf := h.isLocallyFiniteMeasure_vol hk
  have hf' := h'.isLocallyFiniteMeasure_vol hl
  rw [h.vol_prod h' hk hl, measureReal_def, Measure.map_apply (WithLp.measurable_toLp 2 _)
    MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

end vol_prod
