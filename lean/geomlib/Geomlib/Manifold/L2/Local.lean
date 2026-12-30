/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.MollifyLp
import Geomlib.Manifold.L2.Space

/-!
# The spaces `L^p` of forms, in charts and locally

Let `μ` be a measure on `M` that is locally comparable with Haar measure on the open set `O`. On a
compact subset of a smooth chart inside `O`, the `L^p(μ)` norm of a form, with the pointwise norm of
the metric, is comparable with the `L^p` norm of the expression in the chart, with respect to Haar
measure. So convergence in `L^p(μ)` gives convergence in `L^p` on compact subsets of the charts.

## Main statements

* `IsLocallyHaarOn.exists_eLpNorm_formInChart_le`: the comparison.
* `LpForm.tendsto_eLpNorm_formInChart_sub`: convergence in `LpForm` gives convergence in charts.
* `LocMemLpFormOn I ω p μ O`: the form is in `L^p(μ)` on every compact subset of `O`. For `O` in one
  chart this can be checked in the chart: `LocMemLpFormOn.of_memLp_formInChart`.
* `LpForm.tendsto_of_dominated`: dominated convergence for forms.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Comparable measures have comparable `L^p` norms. The function need not be measurable. -/
theorem ComparableOn.exists_eLpNorm_le {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {K : Set X}
    (h : ComparableOn μ ν K) (G : Type*) [NormedAddCommGroup G] (p : ℝ≥0∞) :
    ∃ C : ℝ≥0, C ≠ 0 ∧ ∀ f : X → G, eLpNorm f p (μ.restrict K) ≤ C * eLpNorm f p (ν.restrict K) ∧
      eLpNorm f p (ν.restrict K) ≤ C * eLpNorm f p (μ.restrict K) := by
  obtain ⟨C, h1, h2⟩ := h
  have hC : ((C + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  have key : ∀ {μ ν : Measure X}, μ.restrict K ≤ C • ν.restrict K → ∀ f : X → G,
      eLpNorm f p (μ.restrict K) ≤
        (((C + 1 : ℝ≥0) : ℝ≥0∞) ^ (1 / p).toReal) * eLpNorm f p (ν.restrict K) := by
    intro μ ν h f
    have h3 : μ.restrict K ≤ ((C + 1 : ℝ≥0) : ℝ≥0∞) • ν.restrict K := by
      refine h.trans ?_
      rw [ENNReal.smul_def]
      gcongr
      exact le_self_add
    refine (eLpNorm_mono_measure f h3).trans ?_
    rw [eLpNorm_smul_measure_of_ne_zero hC, smul_eq_mul]
  refine ⟨(C + 1) ^ (1 / p).toReal, ?_, fun f => ?_⟩
  · exact (NNReal.rpow_pos (by positivity)).ne'
  · rw [ENNReal.coe_rpow_of_ne_zero (by positivity)]
    exact ⟨key h1 f, key h2 f⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {p q : ℝ≥0∞}
  {ω η : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} {O U : Set M} {μ ν : Measure M}
  {e : OpenPartialHomeomorph M E}

/-! ### The derivative of a locally Lipschitz function -/

section lipschitz

variable [IsManifold I ∞ M] [BoundarylessManifold I M] {χ : M → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] in
/-- The derivative of a function vanishes outside its support. -/
theorem mvfderiv_eq_zero_of_notMem_tsupport {x : M} (hx : x ∉ tsupport χ) :
    mvfderiv I χ x = 0 := by
  have hx' := mem_interiorChartAt_source (I := I) x
  have he := isSmoothChart_interiorChartAt (I := I) x
  rw [mvfderiv_eq_fderiv_comp he χ hx']
  set e := interiorChartAt I x
  have h1 : χ ∘ e.symm =ᶠ[𝓝 (e x)] fun _ => 0 := by
    have h2 : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa [e.left_inv hx'] using (e.continuousAt_symm (e.map_source hx')).tendsto
    filter_upwards [h2.eventually ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx)] with y hy
      using image_eq_zero_of_notMem_tsupport (f := χ) hy
  rw [h1.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_comp]

omit [MeasurableSpace M] in
/-- **The derivative of a locally Lipschitz function is bounded on compact sets.** -/
theorem MLocallyLipschitzOn.exists_norm_mvfderiv_le
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (hχ : MLocallyLipschitzOn I O χ) (hO : IsOpen O) {K : Set M} (hK : IsCompact K)
    (hKO : K ⊆ O) : ∃ B : ℝ, ∀ x ∈ K, ‖mvfderiv I χ x‖ ≤ B := by
  have := FiniteDimensional.proper_real E
  refine hK.induction_on (p := fun S => ∃ B : ℝ, ∀ x ∈ S, ‖mvfderiv I χ x‖ ≤ B) ⟨0, by simp⟩
    (fun S T hST ⟨B, hB⟩ => ⟨B, fun x hx => hB x (hST hx)⟩)
    (fun S T ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨B ⊔ B', fun x hx => hx.elim
      (fun h => (hB x h).trans le_sup_left) fun h => (hB' x h).trans le_sup_right⟩)
    fun x hx => ?_
  have hxe := mem_interiorChartAt_source (I := I) x
  have he := isSmoothChart_interiorChartAt (I := I) x
  set e := interiorChartAt I x
  have hy : e x ∈ chartSet e O := mem_chartSet_of_mem hxe (hKO hx)
  obtain ⟨L, N, hN, hL⟩ := hχ e he hy
  rw [(isOpen_chartSet e hO).nhdsWithin_eq hy] at hN
  obtain ⟨N', hN', hN's, hN'c⟩ := local_compact_nhds
    (inter_mem (interior_mem_nhds.2 hN) ((isOpen_chartSet e hO).mem_nhds hy))
  obtain ⟨C, hC, h⟩ := exists_norm_chartDerivSymm_comparison he hN'c
    ((hN's.trans inter_subset_right).trans (chartSet_subset_target e O))
  refine ⟨e.source ∩ e ⁻¹' N', mem_nhdsWithin_of_mem_nhds (inter_mem (e.open_source.mem_nhds hxe)
    ((e.continuousAt hxe).preimage_mem_nhds hN')), L * C, ?_⟩
  rintro z ⟨hz, hzN⟩
  have hzt := e.map_source hz
  have h1 : ‖fderiv ℝ (χ ∘ e.symm) (e z)‖ ≤ L :=
    norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.1 (hN's hzN).1) hL
  have key : ‖mvfderiv I χ (e.symm (e z))‖ ≤ L * C := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    obtain ⟨u, rfl⟩ := (he.bijective_chartDerivSymm hzt).2 v
    have h2 : mvfderiv I χ (e.symm (e z)) (chartDerivSymm I e (e z) u) =
        fderiv ℝ (χ ∘ e.symm) (e z) u := by
      rw [fderiv_comp_chart_symm he χ hzt]
      rfl
    rw [h2]
    calc ‖fderiv ℝ (χ ∘ e.symm) (e z) u‖ ≤ L * ‖u‖ := ContinuousLinearMap.le_of_opNorm_le _ h1 u
      _ ≤ L * (C * ‖chartDerivSymm I e (e z) u‖) := by
        gcongr
        exact (h _ hzN u).2
      _ = _ := (mul_assoc _ _ _).symm
  rwa [e.left_inv hz] at key

end lipschitz

/-! ### Local spaces -/

variable (I) in
/-- **The form `ω` is locally in `L^p` on `O`**: it is in `L^p` on every compact subset of `O`. -/
def LocMemLpFormOn (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (p : ℝ≥0∞) (μ : Measure M)
    (O : Set M) : Prop :=
  ∀ K ⊆ O, IsCompact K → MemLpForm I ω p (μ.restrict K)

theorem MemLpForm.locMemLpFormOn (h : MemLpForm I ω p μ) (O : Set M) :
    LocMemLpFormOn I ω p μ O := fun K _ _ => h.restrict K

/-- Only the measure on `O` matters. -/
theorem locMemLpFormOn_restrict_iff : LocMemLpFormOn I ω p (μ.restrict O) O ↔
    LocMemLpFormOn I ω p μ O :=
  forall₃_congr fun _ hK _ => by rw [Measure.restrict_restrict_of_subset hK]

namespace LocMemLpFormOn

theorem mono (h : LocMemLpFormOn I ω p μ O) (hU : U ⊆ O) : LocMemLpFormOn I ω p μ U :=
  fun K hK => h K (hK.trans hU)

theorem zero : LocMemLpFormOn I (fun x => (0 : TangentSpace I x [⋀^Fin n]→L[ℝ] F)) p μ O :=
  fun _ _ _ => .zero

theorem neg (h : LocMemLpFormOn I ω p μ O) : LocMemLpFormOn I (fun x => -ω x) p μ O :=
  fun K hK hKc => (h K hK hKc).neg

theorem const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (h : LocMemLpFormOn I ω p μ O) (c : 𝕜) : LocMemLpFormOn I (fun x => c • ω x) p μ O :=
  fun K hK hKc => (h K hK hKc).const_smul c

variable [BorelSpace M]

theorem congr_ae [T2Space M] (h : LocMemLpFormOn I ω p μ O) (h' : ∀ᵐ x ∂μ, x ∈ O → ω x = η x) :
    LocMemLpFormOn I η p μ O := fun K hK hKc => (h K hK hKc).congr_ae <| by
  filter_upwards [ae_restrict_of_ae h', ae_restrict_mem hKc.measurableSet] with x hx hxK
  exact hx (hK hxK)

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem add (h : LocMemLpFormOn I ω p μ O) (h' : LocMemLpFormOn I η p μ O) :
    LocMemLpFormOn I (fun x => ω x + η x) p μ O := fun K hK hKc => (h K hK hKc).add (h' K hK hKc)

theorem sub (h : LocMemLpFormOn I ω p μ O) (h' : LocMemLpFormOn I η p μ O) :
    LocMemLpFormOn I (fun x => ω x - η x) p μ O := fun K hK hKc => (h K hK hKc).sub (h' K hK hKc)

/-- The product with a continuous function. -/
theorem smul [T2Space M] (h : LocMemLpFormOn I ω p μ O) {χ : M → ℝ} (hχ : ContinuousOn χ O) :
    LocMemLpFormOn I (fun x => χ x • ω x) p μ O := fun K hK hKc => by
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hχ.mono hK)
  exact (h K hK hKc).bdd_smul ((hχ.mono hK).aestronglyMeasurable hKc.measurableSet)
    (ae_restrict_of_forall_mem hKc.measurableSet hC)

/-- The product `dχ ∧ ω` with the derivative of a locally Lipschitz function. -/
theorem oneWedge_mvfderiv [T2Space M] (h : LocMemLpFormOn I ω p μ O) {χ : M → ℝ}
    (hχ : MLocallyLipschitzOn I O χ) (hO : IsOpen O) :
    LocMemLpFormOn I (fun x => ContinuousAlternatingMap.oneWedge (mvfderiv I χ x) (ω x)) p μ O :=
  fun K hK hKc => by
  obtain ⟨B, hB⟩ := hχ.exists_norm_mvfderiv_le hO hKc hK
  exact (h K hK hKc).oneWedge_mvfderiv (ae_restrict_of_forall_mem hKc.measurableSet hB)

/-- The contraction with the gradient of a locally Lipschitz function. -/
theorem curryLeft_mvfderiv [T2Space M] {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    (h : LocMemLpFormOn I ω p μ O) {χ : M → ℝ} (hχ : MLocallyLipschitzOn I O χ) (hO : IsOpen O) :
    LocMemLpFormOn I (fun x => (ω x).curryLeft (oneFormSharp (mvfderiv I χ x))) p μ O :=
  fun K hK hKc => by
  obtain ⟨B, hB⟩ := hχ.exists_norm_mvfderiv_le hO hKc hK
  exact (h K hK hKc).curryLeft_mvfderiv (ae_restrict_of_forall_mem hKc.measurableSet hB)

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- A form that is locally in `L^p` on `O` and vanishes outside a compact subset of `O` is in
`L^p`. -/
theorem memLpForm [T2Space M] (h : LocMemLpFormOn I ω p μ O) {K : Set M} (hK : IsCompact K)
    (hKO : K ⊆ O) (h0 : ∀ᵐ x ∂μ, x ∉ K → ω x = 0) : MemLpForm I ω p μ := by
  rw [← Measure.restrict_add_restrict_compl (μ := μ) hK.measurableSet]
  refine (h K hKO hK).add_measure (MemLpForm.zero.congr_ae ?_)
  exact ((ae_restrict_iff' hK.measurableSet.compl).2 h0).mono fun x hx => hx.symm

/-- The pointwise inner product of a form that is locally in `L^p` on `O` and a form in `L^q`, with
`1 / p + 1 / q = 1`, that vanishes outside a compact subset of `O`. -/
theorem integrable_formInner [ENNReal.HolderConjugate p q] (𝕜 : Type*) [RCLike 𝕜]
    [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (h : LocMemLpFormOn I ω p μ O)
    (h' : MemLpForm I η q μ) {K : Set M} (hK : IsCompact K) (hKO : K ⊆ O)
    (h0 : ∀ᵐ x ∂μ, x ∉ K → η x = 0) : Integrable (fun x => formInner 𝕜 (η x) (ω x)) μ := by
  have := ENNReal.HolderConjugate.symm (p := p) (q := q)
  refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := K)
    ((h'.restrict K).integrable_formInner 𝕜 (h K hKO hK)) (h0.mono fun x hx hxK => ?_)
  rw [hx hxK, formInner_zero_left]

omit [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- To be locally in `L^p` is a local property. -/
theorem of_locally (h : ∀ x ∈ O, ∃ V ∈ 𝓝 x, LocMemLpFormOn I ω p μ (V ∩ O))
    [LocallyCompactSpace M] (hO : IsOpen O) : LocMemLpFormOn I ω p μ O := by
  intro K hKO hK
  refine hK.induction_on (p := fun S => MemLpForm I ω p (μ.restrict S)) ?_
    (fun S T hST h => h.mono_measure (Measure.restrict_mono hST le_rfl)) (fun S T hS hT => ?_)
    fun x hx => ?_
  · rw [Measure.restrict_empty]
    exact ⟨fun e _ => by simp, by simp⟩
  · exact (hS.add_measure hT).mono_measure (Measure.restrict_union_le S T)
  · obtain ⟨V, hV, hVl⟩ := h x (hKO hx)
    obtain ⟨L, hL, hLV, hLc⟩ := local_compact_nhds (inter_mem hV (hO.mem_nhds (hKO hx)))
    exact ⟨L, mem_nhdsWithin_of_mem_nhds hL, hVl L hLV hLc⟩

end LocMemLpFormOn

variable [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-! ### Convergence -/

namespace LpForm

variable [Fact (1 ≤ p)] {ι : Type*} {l : Filter ι}

theorem ofReal_norm_sub (u v : LpForm I F n p μ) :
    ENNReal.ofReal ‖u - v‖ = eLpNorm (fun x => formNorm (u x - v x)) p μ := by
  have h := u.memLpForm.sub v.memLpForm
  have h1 : u - v = h.toLp := by rw [toLp_sub u.memLpForm v.memLpForm, toLp_coeFn, toLp_coeFn]
  rw [h1, norm_toLp, ENNReal.ofReal_toReal h.memLp_formNorm.eLpNorm_lt_top.ne]

/-- Convergence in `LpForm`, by representatives. -/
theorem tendsto_iff {u : ι → LpForm I F n p μ} {v : LpForm I F n p μ} :
    Tendsto u l (𝓝 v) ↔
      Tendsto (fun i => eLpNorm (fun x => formNorm (u i x - v x)) p μ) l (𝓝 0) := by
  simp only [← ofReal_norm_sub]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ⟨fun h => by simpa using ENNReal.tendsto_ofReal h, fun h => ?_⟩
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- Convergence of the classes of forms. -/
theorem tendsto_toLp_iff {ω : ι → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : ∀ i, MemLpForm I (ω i) p μ) (h' : MemLpForm I η p μ) :
    Tendsto (fun i => (h i).toLp) l (𝓝 h'.toLp) ↔
      Tendsto (fun i => eLpNorm (fun x => formNorm (ω i x - η x)) p μ) l (𝓝 0) := by
  rw [tendsto_iff]
  refine tendsto_congr fun i => eLpNorm_congr_ae ?_
  filter_upwards [coeFn_toLp (h i), coeFn_toLp h'] with x h1 h2
  rw [h1, h2]

/-- **Dominated convergence for forms**, `1 ≤ p < ∞`. -/
theorem tendsto_of_dominated (hp : p ≠ ⊤) {u : ℕ → LpForm I F n p μ} {v : LpForm I F n p μ}
    {b : M → ℝ} (hb : MemLp b p μ) (h : ∀ k, ∀ᵐ x ∂μ, formNorm (u k x) ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => formNorm (u k x - v x)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 v) := by
  rw [tendsto_iff]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have h1 := tendsto_eLpNorm_sub_of_dominated (g := fun _ => (0 : ℝ)) hp0 hp
    (fun k => (((u k).memLpForm.sub v.memLpForm).aestronglyMeasurable).formNorm ℝ)
    (hb.add v.memLpForm.memLp_formNorm) (fun k => ?_) hlim
  · refine h1.congr fun k => congrArg (eLpNorm · p μ) (funext fun x => sub_zero _)
  · filter_upwards [h k] with x hx
    rw [Real.norm_of_nonneg (formNorm_nonneg _), Pi.add_apply]
    exact (formNorm_sub_le _ _).trans (add_le_add_left hx _)

end LpForm

/-! ### Comparison with charts -/

variable [MeasurableSpace E] [BorelSpace E]

/-- **Comparison of `L^p` norms in a chart.** -/
theorem IsLocallyHaarOn.exists_eLpNorm_formInChart_le (h : IsLocallyHaarOn I O μ)
    (he : IsSmoothChart I e) {K : Set E} (hK : IsCompact K) (hKO : K ⊆ chartSet e O)
    (p : ℝ≥0∞) :
    ∃ C : ℝ≥0, C ≠ 0 ∧ ∀ ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
      AEStronglyMeasurableForm I ω (μ.restrict (e.source ∩ e ⁻¹' K)) →
      eLpNorm (formInChart I e ω) p (Measure.addHaar.restrict K) ≤
          C * eLpNorm (fun x => formNorm (ω x)) p (μ.restrict (e.source ∩ e ⁻¹' K)) ∧
        eLpNorm (fun x => formNorm (ω x)) p (μ.restrict (e.source ∩ e ⁻¹' K)) ≤
          C * eLpNorm (formInChart I e ω) p (Measure.addHaar.restrict K) := by
  obtain ⟨C₁, hC₁, h1⟩ := (h.comparable e he K hKO hK).exists_eLpNorm_le (E [⋀^Fin n]→L[ℝ] F) p
  obtain ⟨C₂, hC₂, h2⟩ := exists_formNorm_comparison F n he hK
    (hKO.trans (chartSet_subset_target e O))
  set W := e.source ∩ e ⁻¹' K
  have hW : MeasurableSet W := e.continuousOn.measurableSet_inter_preimage
    e.open_source.measurableSet hK.measurableSet
  have hWs : (μ.restrict W).restrict e.source = μ.restrict W := by
    rw [Measure.restrict_restrict e.open_source.measurableSet, inter_eq_right.2 inter_subset_left]
  have hem : AEMeasurable e (μ.restrict W) := by
    rw [← hWs]
    exact e.aemeasurable_restrict _
  have hmap : (e.chartMeasure μ).restrict K = (μ.restrict W).map e := by
    rw [OpenPartialHomeomorph.chartMeasure,
      Measure.restrict_map_of_aemeasurable (e.aemeasurable_restrict μ) hK.measurableSet,
      Measure.restrict_restrict' e.open_source.measurableSet, inter_comm]
  refine ⟨C₁ * C₂.toNNReal, mul_ne_zero hC₁ (Real.toNNReal_pos.2 hC₂).ne', fun ω hω => ?_⟩
  have hωe : AEStronglyMeasurable (formInChart I e ω) ((μ.restrict W).map e) := by
    have h3 := (e.aestronglyMeasurable_chartMeasure_iff _ _).2 (hω e he)
    rwa [OpenPartialHomeomorph.chartMeasure, hWs] at h3
  have h3 : eLpNorm (formInChart I e ω) p ((e.chartMeasure μ).restrict K) =
      eLpNorm (formInChart I e ω ∘ e) p (μ.restrict W) := by
    rw [hmap, eLpNorm_map_measure hωe hem]
  have h4 : ∀ᵐ x ∂μ.restrict W, ‖formInChart I e ω (e x)‖ ≤ C₂ * formNorm (ω x) ∧
      formNorm (ω x) ≤ C₂ * ‖formInChart I e ω (e x)‖ := by
    filter_upwards [ae_restrict_mem hW] with x hx
    have h5 := h2 (e x) hx.2 ω
    rwa [e.left_inv hx.1] at h5
  have h5 : eLpNorm (formInChart I e ω ∘ e) p (μ.restrict W) ≤
      C₂.toNNReal • eLpNorm (fun x => formNorm (ω x)) p (μ.restrict W) := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (hωe.comp_aemeasurable hem) ?_ p
    filter_upwards [h4] with x hx
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hC₂.le, coe_nnNorm, coe_nnNorm,
      Real.norm_of_nonneg (formNorm_nonneg _)]
    exact hx.1
  have h6 : eLpNorm (fun x => formNorm (ω x)) p (μ.restrict W) ≤
      C₂.toNNReal • eLpNorm (formInChart I e ω ∘ e) p (μ.restrict W) := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (hω.formNorm ℝ) ?_ p
    filter_upwards [h4] with x hx
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hC₂.le, coe_nnNorm, coe_nnNorm,
      Real.norm_of_nonneg (formNorm_nonneg _)]
    exact hx.2
  rw [ENNReal.smul_def, smul_eq_mul] at h5 h6
  obtain ⟨h7, h8⟩ := h1 (formInChart I e ω)
  rw [h3] at h7 h8
  rw [ENNReal.coe_mul]
  constructor
  · rw [mul_assoc]
    exact h8.trans (by gcongr)
  · rw [mul_comm (C₁ : ℝ≥0∞), mul_assoc]
    exact h6.trans (by gcongr)

namespace LocMemLpFormOn

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- On compact sets of finite measure `L^p` is inside `L^q` for `q ≤ p`. -/
theorem mono_exponent [IsManifold I ∞ M] [BoundarylessManifold I M]
    (h : LocMemLpFormOn I ω p μ O) (hμ : IsLocallyHaarOn I O μ) (hq : q ≤ p) :
    LocMemLpFormOn I ω q μ O := fun K hK hKc =>
  have : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_restrict.2 (hμ.measure_lt_top_of_isCompact hKc hK).ne
  ⟨(h K hK hKc).aestronglyMeasurable, (h K hK hKc).memLp_formNorm.mono_exponent hq⟩

/-- **In a chart** a form that is locally in `L^p` is in `L^p` on compact sets, for Haar measure. -/
theorem memLp_formInChart (h : LocMemLpFormOn I ω p μ O) (hp : p ≠ 0)
    (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e) {K : Set E} (hK : IsCompact K)
    (hKO : K ⊆ chartSet e O) : MemLp (formInChart I e ω) p (Measure.addHaar.restrict K) := by
  obtain ⟨C, -, hC⟩ := hμ.exists_eLpNorm_formInChart_le (F := F) (n := n) he hK hKO p
  have h1 := h _ (source_inter_preimage_subset hKO)
    (e.isCompact_source_inter_preimage hK (hKO.trans (chartSet_subset_target e O)))
  rw [memLp_iff_eLpNorm_of_ne_zero hp]
  exact (hC ω h1.aestronglyMeasurable).1.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top h1.memLp_formNorm.eLpNorm_lt_top)

theorem locallyIntegrableOn_formInChart (h : LocMemLpFormOn I ω p μ O) (hp : 1 ≤ p)
    (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e) :
    LocallyIntegrableOn (formInChart I e ω) (chartSet e O) Measure.addHaar := by
  have := FiniteDimensional.proper_real E
  rw [locallyIntegrableOn_iff (isOpen_chartSet e hμ.isOpen).isLocallyClosed]
  intro K hKO hK
  have : IsFiniteMeasure ((Measure.addHaar : Measure E).restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (h.memLp_formInChart (zero_lt_one.trans_le hp).ne' hμ he hK hKO).integrable hp

/-- The converse of `memLp_formInChart`, for an open set `O` in the source of the chart. -/
theorem of_memLp_formInChart (hp : p ≠ 0) (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e)
    (hOe : O ⊆ e.source) (h : ∀ K ⊆ chartSet e O, IsCompact K →
      MemLp (formInChart I e ω) p (Measure.addHaar.restrict K)) : LocMemLpFormOn I ω p μ O := by
  intro K hKO hK
  have hKe := hKO.trans hOe
  have h1 : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKe)
  have h2 : e '' K ⊆ chartSet e O := image_subset_iff.2 fun x hx =>
    mem_chartSet_of_mem (hKe hx) (hKO hx)
  have h3 : e.source ∩ e ⁻¹' (e '' K) = K := by
    rw [inter_comm]
    exact e.injOn.preimage_image_inter hKe
  obtain ⟨C, -, hC⟩ := hμ.exists_eLpNorm_formInChart_le (F := F) (n := n) he h1 h2 p
  rw [h3] at hC
  have h4 := h _ h2 h1
  have hKm : MeasurableSet K := h3 ▸ e.continuousOn.measurableSet_inter_preimage
    e.open_source.measurableSet h1.measurableSet
  have h5 : e.chartMeasure (μ.restrict K) = (e.chartMeasure μ).restrict (e '' K) := by
    ext s hs
    rw [e.chartMeasure_apply hs, Measure.restrict_apply' hKm, Measure.restrict_apply hs,
      e.chartMeasure_apply (hs.inter h1.measurableSet), preimage_inter, inter_left_comm, h3,
      inter_right_comm, inter_eq_right.2 hKe, inter_comm]
  have hm : AEStronglyMeasurableForm I ω (μ.restrict K) := by
    refine .of_charts (ι := Unit) (g := fun _ => e) (fun _ => he)
      ((ae_restrict_mem hKm).mono fun x hx => ⟨(), hKe hx⟩) fun _ => ?_
    obtain ⟨D, h6, -⟩ := hμ.comparable e he _ h2 h1
    refine (e.aestronglyMeasurable_chartMeasure_iff (μ.restrict K) _).1 ?_
    rw [h5]
    exact h4.aestronglyMeasurable.mono_ac
      ((Measure.absolutelyContinuous_of_le h6).trans Measure.smul_absolutelyContinuous)
  exact ⟨hm, (memLp_iff_eLpNorm_of_ne_zero hp).2
    ((hC ω hm).2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h4.eLpNorm_lt_top))⟩

end LocMemLpFormOn

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- A test form is in every space `L^p`. -/
theorem IsTestForm.memLpForm [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (h : IsTestForm I O ω) (hμ : IsLocallyHaarOn I O μ) (p : ℝ≥0∞) : MemLpForm I ω p μ := by
  have hm : AEStronglyMeasurableForm I ω μ :=
    .of_contMDiffFormOn (h.contMDiffFormOn.of_le (by simp)) μ
  refine ⟨hm, ?_⟩
  have hc : ContinuousOn (fun x => formNorm (ω x)) univ :=
    (h.contMDiffFormOn.of_le (by simp)).continuousOn_formNorm ℝ isOpen_univ
  have hK := (isClosed_formSupport ω).measurableSet
  have hfin : IsFiniteMeasure (μ.restrict (formSupport ω)) := isFiniteMeasure_restrict.2
    (hμ.measure_lt_top_of_isCompact h.hasCompactFormSupport h.formSupport_subset).ne
  obtain ⟨C, hC⟩ := h.hasCompactFormSupport.exists_bound_of_continuousOn (hc.mono (subset_univ _))
  have h1 : (fun x => formNorm (ω x)) = (formSupport ω).indicator fun x => formNorm (ω x) := by
    refine (indicator_eq_self.2 fun x hx => ?_).symm
    by_contra h0
    exact hx ((congrArg formNorm (eq_zero_of_notMem_formSupport h0)).trans formNorm_zero)
  rw [h1, memLp_indicator_iff_restrict hK.nullMeasurableSet]
  exact .of_bound (hm.formNorm ℝ).restrict C (ae_restrict_of_forall_mem hK hC)

namespace LpForm

variable [Fact (1 ≤ p)] {ι : Type*} {l : Filter ι}

/-- **Convergence in `L^p` gives convergence in `L^p` in charts**, on compact sets. -/
theorem tendsto_eLpNorm_formInChart_sub {u : ι → LpForm I F n p μ} {v : LpForm I F n p μ}
    (h : Tendsto u l (𝓝 v)) (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e) {K : Set E}
    (hK : IsCompact K) (hKO : K ⊆ chartSet e O) :
    Tendsto (fun i => eLpNorm (formInChart I e (u i) - formInChart I e v) p
      (Measure.addHaar.restrict K)) l (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := hμ.exists_eLpNorm_formInChart_le (F := F) (n := n) he hK hKO p
  have h1 := ENNReal.Tendsto.const_mul (tendsto_iff.1 h) (Or.inr (ENNReal.coe_ne_top (r := C)))
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
    fun i => ?_
  have h2 := (u i).memLpForm.sub v.memLpForm
  refine ((hC _ (h2.aestronglyMeasurable.restrict _)).1).trans ?_
  gcongr
  exact Measure.restrict_le_self

end LpForm
