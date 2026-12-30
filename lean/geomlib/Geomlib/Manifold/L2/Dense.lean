/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.Local

/-!
# Test forms are dense in `L^p`

Let `μ` be a measure on `M` that is locally comparable with Haar measure on the open set `O`.

## Main statements

* `IsLocallyHaarOn.exists_eLpNorm_mollify_le`: a form with compact support in a smooth chart is
  approximated by its mollifications in the chart, which are test forms.
* `LpForm.testForms`: the classes of the test forms in `O`, a subspace of `LpForm`.
* `LpForm.dense_testForms`: this subspace is dense for `1 ≤ p < ∞`.
-/

open Set Filter MeasureTheory Module Bundle Metric
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {p : ℝ≥0∞}
  {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} {μ : Measure M} {O U : Set M}
  {e : OpenPartialHomeomorph M E}

/-! ### Mollification in a chart -/

section chart

variable [MeasurableSpace E] [BorelSpace E] {K : Set E}

omit [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- The expression of a form in a chart, if the form vanishes almost everywhere outside a set. -/
theorem formInChart_ae_eq_indicator (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e)
    (hω : ∀ᵐ x ∂μ, x ∉ e.source ∩ e ⁻¹' K → ω x = 0) :
    ∀ᵐ y ∂(Measure.addHaar : Measure E), y ∈ chartSet e O →
      formInChart I e ω y = K.indicator (formInChart I e ω) y := by
  filter_upwards [(hμ.ae_chart_iff he).1 (hω.mono fun x hx _ => hx)] with y hy hyO
  by_cases hyK : y ∈ K
  · rw [indicator_of_mem hyK]
  · rw [indicator_of_notMem hyK, formInChart_eq_zero_iff he hyO.1]
    refine hy hyO fun h => hyK ?_
    have h1 := h.2
    rwa [mem_preimage, e.right_inv hyO.1] at h1

theorem MemLpForm.memLp_indicator_formInChart (h : MemLpForm I ω p μ) (hp : p ≠ 0)
    (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e) (hK : IsCompact K)
    (hKO : K ⊆ chartSet e O) :
    MemLp (K.indicator (formInChart I e ω)) p (Measure.addHaar : Measure E) :=
  (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
    ((h.locMemLpFormOn O).memLp_formInChart hp hμ he hK hKO)

/-- **Mollification in a chart.** Let `ω` be in `L^p(μ)` and zero outside a compact subset `K` of a
chart. The mollification in the chart, with a small radius, is a test form, and its distance to `ω`
in `L^p(μ)` is controlled by the distance in the chart. -/
theorem IsLocallyHaarOn.exists_eLpNorm_mollify_le [T2Space M] (hμ : IsLocallyHaarOn I O μ)
    (he : IsSmoothChart I e) (hK : IsCompact K) {δ : ℝ} (hU : U ⊆ O)
    (hKU : cthickening δ K ⊆ chartSet e U) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, MemLpForm I ω p μ →
      (∀ᵐ x ∂μ, x ∉ e.source ∩ e ⁻¹' K → ω x = 0) →
      ∀ β : ContDiffBump (0 : E), β.rOut ≤ δ →
        IsTestForm I U
          (ofChart I e (β.mollify Measure.addHaar (K.indicator (formInChart I e ω)))) ∧
        eLpNorm (fun x => formNorm (ofChart I e
          (β.mollify Measure.addHaar (K.indicator (formInChart I e ω))) x - ω x)) p μ ≤
          C * eLpNorm (β.mollify Measure.addHaar (K.indicator (formInChart I e ω)) -
            K.indicator (formInChart I e ω)) p Measure.addHaar := by
  have := FiniteDimensional.proper_real E
  have hL : IsCompact (cthickening δ K) := hK.cthickening
  set L := cthickening δ K
  have hKL : K ⊆ L := self_subset_cthickening K
  have hLO : L ⊆ chartSet e O := hKU.trans (chartSet_mono e hU)
  have hLe : L ⊆ e.target := hLO.trans (chartSet_subset_target e O)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨C, -, hC⟩ := hμ.exists_eLpNorm_formInChart_le (F := F) (n := n) he hL hLO p
  refine ⟨C, fun ω hω h0 β hβ => ?_⟩
  have hu := hω.memLp_indicator_formInChart hp0 hμ he hK (hKL.trans hLO)
  set u := K.indicator (formInChart I e ω) with hudef
  have hut : tsupport u ⊆ K := closure_minimal support_indicator_subset hK.isClosed
  have hts : tsupport (β.mollify Measure.addHaar u) ⊆ L :=
    (β.tsupport_mollify_subset u).trans ((cthickening_mono hβ _).trans
      (cthickening_subset_of_subset δ hut))
  have hcs : HasCompactSupport (β.mollify Measure.addHaar u) :=
    hL.of_isClosed_subset (isClosed_tsupport _) hts
  have htest : IsTestForm I U (ofChart I e (β.mollify Measure.addHaar u)) :=
    isTestForm_ofChart he (β.contDiff_mollify (hu.locallyIntegrable hp)) hcs (hts.trans hKU)
  refine ⟨htest, ?_⟩
  set α := ofChart I e (β.mollify Measure.addHaar u) with hα
  have hD := ((htest.mono hU).memLpForm hμ p).sub hω
  have hLm : MeasurableSet (e.source ∩ e ⁻¹' L) :=
    (e.isCompact_source_inter_preimage hL hLe).measurableSet
  -- the difference vanishes outside `L`
  have h1 : eLpNorm (fun x => formNorm (α x - ω x)) p μ =
      eLpNorm (fun x => formNorm (α x - ω x)) p (μ.restrict (e.source ∩ e ⁻¹' L)) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hLm.nullMeasurableSet]
    refine eLpNorm_congr_ae ?_
    filter_upwards [h0] with x hx
    by_cases hxL : x ∈ e.source ∩ e ⁻¹' L
    · rw [indicator_of_mem hxL]
    · have h2 : α x = 0 := eq_zero_of_notMem_formSupport fun h =>
        hxL (formSupport_ofChart_subset he hL hLe hts h)
      rw [indicator_of_notMem hxL, h2, hx fun h => hxL ⟨h.1, hKL h.2⟩, sub_zero, formNorm_zero]
  rw [h1]
  refine (hC _ (hD.aestronglyMeasurable.restrict _)).2.trans ?_
  gcongr
  -- the difference in the chart
  have h2 : eLpNorm (formInChart I e fun x => α x - ω x) p (Measure.addHaar.restrict L) =
      eLpNorm (β.mollify Measure.addHaar u - u) p (Measure.addHaar.restrict L) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (formInChart_ae_eq_indicator hμ he h0),
      ae_restrict_mem hL.measurableSet] with y hy hyL
    rw [formInChart_sub, Pi.sub_apply, hy (hLO hyL), hα, formInChart_ofChart he _ (hLe hyL)]
    rfl
  rw [h2]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

end chart

/-! ### The subspace of test forms -/

namespace LpForm

variable [Fact (1 ≤ p)] (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

variable (I F n p μ O) in
/-- **The classes of the test forms with support in `O`**, as a subspace of `LpForm`. -/
def testForms : Submodule 𝕜 (LpForm I F n p μ) where
  carrier := {u | ∃ α, IsTestForm I O α ∧ ∀ᵐ x ∂μ, u x = α x}
  add_mem' := by
    rintro u v ⟨α, hα, h⟩ ⟨β, hβ, h'⟩
    refine ⟨_, hα.add hβ, ?_⟩
    filter_upwards [coeFn_add u v, h, h'] with x h1 h2 h3
    rw [h1, h2, h3]
  zero_mem' := ⟨_, .zero, coeFn_zero⟩
  smul_mem' := by
    rintro c u ⟨α, hα, h⟩
    refine ⟨_, hα.const_smul c, ?_⟩
    filter_upwards [coeFn_smul c u, h] with x h1 h2
    rw [h1, h2]

theorem mem_testForms_iff {u : LpForm I F n p μ} :
    u ∈ testForms I F n p μ O 𝕜 ↔ ∃ α, IsTestForm I O α ∧ ∀ᵐ x ∂μ, u x = α x := Iff.rfl

theorem toLp_mem_testForms (hω : IsTestForm I O ω) (h : MemLpForm I ω p μ) :
    h.toLp ∈ testForms I F n p μ O 𝕜 := ⟨ω, hω, coeFn_toLp h⟩

variable [CompleteSpace F] [T2Space M] [MeasurableSpace E] [BorelSpace E]

/-- The case of a form with compact support in a chart. -/
private theorem mem_closure_testForms_of_chart (hμ : IsLocallyHaarOn I O μ)
    (hp : p ≠ ⊤) (he : IsSmoothChart I e) {K : Set E} (hK : IsCompact K)
    (hKO : K ⊆ chartSet e O) (h : MemLpForm I ω p μ)
    (h0 : ∀ᵐ x ∂μ, x ∉ e.source ∩ e ⁻¹' K → ω x = 0) :
    h.toLp ∈ closure (testForms I F n p μ O 𝕜 : Set (LpForm I F n p μ)) := by
  have := FiniteDimensional.proper_real E
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open (isOpen_chartSet e hμ.isOpen) hKO
  obtain ⟨C, hC⟩ := hμ.exists_eLpNorm_mollify_le (F := F) (n := n) he hK subset_rfl hKδ hp1
  obtain ⟨β, hβ, -, hβ0⟩ := ContDiffBump.exists_seq (V := E) hδ
  have h1 := fun k => hC ω h h0 (β k) (hβ k)
  have h2 := fun k => (h1 k).1.memLpForm hμ p
  refine mem_closure_of_tendsto (f := fun k => (h2 k).toLp) (b := atTop) ?_
    (Eventually.of_forall fun k => toLp_mem_testForms 𝕜 (h1 k).1 _)
  rw [tendsto_toLp_iff]
  have h3 := ENNReal.Tendsto.const_mul (ContDiffBump.tendsto_eLpNorm_mollify_sub hβ0 hp1 hp
    (h.memLp_indicator_formInChart hp0 hμ he hK hKO)) (Or.inr (ENNReal.coe_ne_top (r := C)))
  rw [mul_zero] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
    fun k => (h1 k).2

/-- **The test forms with support in `O` are dense in `LpForm`**, for `1 ≤ p < ∞` and a measure that
is locally comparable with Haar measure on `O`. -/
theorem dense_testForms (hμ : IsLocallyHaarOn I O μ) (hp : p ≠ ⊤) :
    Dense (testForms I F n p μ O 𝕜 : Set (LpForm I F n p μ)) := by
  intro u
  set S := (testForms I F n p μ O 𝕜).topologicalClosure
  change u ∈ S
  -- countably many compact subsets of charts cover `O`
  have hK : ∀ x : M, ∃ K : Set E, x ∈ O → K ∈ 𝓝 (interiorChartAt I x x) ∧ IsCompact K ∧
      K ⊆ chartSet (interiorChartAt I x) O := by
    intro x
    by_cases hx : x ∈ O
    · obtain ⟨K, h1, -, h2, h3, -⟩ := hμ.exists_comparableOn
        (isSmoothChart_interiorChartAt (I := I) x)
        (mem_chartSet_of_mem (mem_interiorChartAt_source (I := I) x) hx) univ_mem
      exact ⟨K, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose K hK using hK
  let N := fun x => (interiorChartAt I x).source ∩ interiorChartAt I x ⁻¹' K x
  have hN : ∀ x ∈ O, N x ∈ 𝓝 x := fun x hx =>
    inter_mem (interiorChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (hK x hx).1)
  have hNm : ∀ x ∈ O, MeasurableSet (N x) := fun x hx =>
    ((interiorChartAt I x).isCompact_source_inter_preimage (hK x hx).2.1
      ((hK x hx).2.2.trans (chartSet_subset_target _ O))).measurableSet
  obtain ⟨t, htO, ht, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    fun x hx => mem_nhdsWithin_of_mem_nhds (hN x hx)
  have hOae : ∀ᵐ x ∂μ, x ∈ O := ae_iff.2 hμ.measure_compl
  rcases t.eq_empty_or_nonempty with rfl | htne
  · have h0 : u = 0 := LpForm.ext (by
      filter_upwards [hOae] with x hx
      simpa using hcov hx)
    rw [h0]
    exact S.zero_mem
  obtain ⟨f, rfl⟩ := ht.exists_eq_range htne
  have hfO : ∀ k, f k ∈ O := fun k => htO (mem_range_self k)
  -- the form cut off outside the union of the first `k` sets
  let B : ℕ → Set M := fun k => ⋃ j ∈ Finset.range k, N (f j)
  have hBm : ∀ k, MeasurableSet (B k) := fun k =>
    Finset.measurableSet_biUnion _ fun j _ => hNm _ (hfO j)
  have hu := u.memLpForm
  have hBS : ∀ k, (hu.indicator_smul (hBm k)).toLp ∈ S := by
    intro k
    induction k with
    | zero =>
      have h1 : (hu.indicator_smul (hBm 0)).toLp = 0 := (toLp_eq_iff _).2 (by
        filter_upwards [coeFn_zero (I := I) (F := F) (n := n) (p := p) (μ := μ)] with x hx
        simp [B, hx])
      rw [h1]
      exact S.zero_mem
    | succ k ih =>
      have hD : MeasurableSet (N (f k) \ B k) := (hNm _ (hfO k)).diff (hBm k)
      have h1 : (hu.indicator_smul (hBm (k + 1))).toLp =
          (hu.indicator_smul (hBm k)).toLp + (hu.indicator_smul hD).toLp := by
        rw [← toLp_add, MemLpForm.toLp_eq_toLp_iff]
        refine Eventually.of_forall fun x => ?_
        have hB : x ∈ B (k + 1) ↔ x ∈ B k ∨ x ∈ N (f k) := by
          simp only [B, Finset.range_add_one, Finset.set_biUnion_insert, mem_union, or_comm]
        rw [← add_smul]
        congr 1
        by_cases h2 : x ∈ B k <;> by_cases h3 : x ∈ N (f k) <;> simp [hB, h2, h3]
      rw [h1]
      refine S.add_mem ih (mem_closure_testForms_of_chart 𝕜 hμ hp
        (isSmoothChart_interiorChartAt (f k)) (hK _ (hfO k)).2.1 (hK _ (hfO k)).2.2 _ ?_)
      refine Eventually.of_forall fun x (hx : x ∉ N (f k)) => ?_
      rw [indicator_of_notMem fun h : x ∈ N (f k) \ B k => hx h.1, zero_smul]
  refine (testForms I F n p μ O 𝕜).isClosed_topologicalClosure.mem_of_tendsto (b := atTop) ?_
    (Eventually.of_forall hBS)
  refine tendsto_of_dominated hp hu.memLp_formNorm (fun k => ?_) ?_
  · filter_upwards [coeFn_toLp (hu.indicator_smul (hBm k))] with x hx
    rw [hx]
    by_cases h : x ∈ B k
    · rw [indicator_of_mem h, one_smul]
    · rw [indicator_of_notMem h, zero_smul, formNorm_zero]
      exact formNorm_nonneg _
  · filter_upwards [hOae, ae_all_iff.2 fun k => coeFn_toLp (hu.indicator_smul (hBm k))] with
      x hxO hx
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := mem_iUnion₂.1 (hcov hxO)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with k hk
    rw [hx k, indicator_of_mem (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hk, hj⟩), one_smul, sub_self,
      formNorm_zero]

end LpForm
