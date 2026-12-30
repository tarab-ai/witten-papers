/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.ConeBound
import Geomlib.Hodge.Support
import Geomlib.Manifold.WeakFDeriv

/-!
# Coclosed forms with compact support in a convex chart set

Let `e` be a smooth chart and `D` an open convex subset of its target. The cone operator of
`Geomlib.Forms.ConeBound`, carried to the manifold by `e`, is a bounded operator in `L²` over
compact subsets and satisfies the homotopy formula on `e ⁻¹' D`. Its adjoint shows that a coclosed
form of positive degree with compact support in `e ⁻¹' D` is `δψ`, where `ψ` has compact support in
the same set.

## Main statements

* `coneInChart`: the averaged cone operator in a chart; `exists_eLpNorm_coneInChart_le` and
  `exists_clm_coneInChart`: its bounds and the operator in `L²`.
* `MHasWeakExtDeriv.coneInChart`: the homotopy formula `d(T ω) = ω - T(dω)`.
* `MHasWeakExtDeriv.ae_eq_const_add_coneInChart`: the same in degree 0.
* `LpForm.compactCoclosed_eq_compactCoexact_of_convex`: in positive degree every coclosed form with
  compact support is coexact.
* `LpForm.mem_compactCoexact_zero_iff_of_convex`: a function with compact support is coexact if and
  only if its integral is zero.
-/

open Set Filter MeasureTheory Module Bundle Metric
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section ofChart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {e : OpenPartialHomeomorph M E}

theorem ofChart_add_apply (he : IsSmoothChart I e) {α β γ : E → E [⋀^Fin n]→L[ℝ] F} {x : M}
    (h : x ∈ e.source → γ (e x) = α (e x) + β (e x)) :
    ofChart I e γ x = ofChart I e α x + ofChart I e β x := by
  by_cases hx : x ∈ e.source
  · simp only [ofChart_of_mem he _ hx, h hx]
    rfl
  · simp only [ofChart_of_notMem _ hx, add_zero]

theorem ofChart_const_smul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (he : IsSmoothChart I e) (c : 𝕜) (α : E → E [⋀^Fin n]→L[ℝ] F) (x : M) :
    ofChart I e (c • α) x = c • ofChart I e α x := by
  by_cases hx : x ∈ e.source
  · simp only [ofChart_of_mem he _ hx, Pi.smul_apply]
    rfl
  · simp only [ofChart_of_notMem _ hx, smul_zero]

theorem ofChart_congr_apply (he : IsSmoothChart I e) {α β : E → E [⋀^Fin n]→L[ℝ] F} {x : M}
    (h : x ∈ e.source → α (e x) = β (e x)) : ofChart I e α x = ofChart I e β x := by
  by_cases hx : x ∈ e.source
  · simp only [ofChart_of_mem he _ hx, h hx]
  · simp only [ofChart_of_notMem _ hx]

end ofChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {p : ℝ≥0∞}
  {μ : Measure M} {O : Set M} {e : OpenPartialHomeomorph M E} {K L : Set E}

omit [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- Null sets in a compact part of a chart. -/
theorem IsLocallyHaarOn.ae_restrict_chart_iff (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e)
    (hK : IsCompact K) (hKO : K ⊆ chartSet e O) {P : E → Prop} :
    (∀ᵐ y ∂(Measure.addHaar.restrict K), P y) ↔ ∀ᵐ x ∂μ, x ∈ e.source ∩ e ⁻¹' K → P (e x) := by
  rw [ae_restrict_iff' hK.measurableSet]
  have h := hμ.ae_chart_iff he (P := fun x => e x ∈ K → P (e x))
  simp only [mem_inter_iff, mem_preimage, and_imp]
  rw [h]
  refine eventually_congr (Eventually.of_forall fun y => ⟨fun h1 h2 h3 => ?_, fun h1 h2 => ?_⟩)
  · rw [e.right_inv h2.1] at h3 ⊢
    exact h1 h3
  · have h4 := h1 (hKO h2)
    rw [e.right_inv (hKO h2).1] at h4
    exact h4 h2

variable [T2Space M]

omit [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- A form which is measurable on a compact set of a chart is measurable on the manifold. -/
theorem aestronglyMeasurableForm_ofChart (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e)
    (hK : IsCompact K) (hKO : K ⊆ chartSet e O) {α : E → E [⋀^Fin n]→L[ℝ] F}
    (hα : AEStronglyMeasurable α (Measure.addHaar.restrict K)) :
    AEStronglyMeasurableForm I (ofChart I e α) (μ.restrict (e.source ∩ e ⁻¹' K)) := by
  set W := e.source ∩ e ⁻¹' K
  have hKe : K ⊆ e.target := hKO.trans (chartSet_subset_target e O)
  have hW : MeasurableSet W := (e.isCompact_source_inter_preimage hK hKe).measurableSet
  refine .of_charts (ι := Unit) (g := fun _ => e) (fun _ => he) ?_ fun _ => ?_
  · filter_upwards [ae_restrict_mem hW] with x hx using ⟨(), hx.1⟩
  · have h1 : (μ.restrict W).restrict e.source = μ.restrict W := by
      rw [Measure.restrict_restrict e.open_source.measurableSet, inter_eq_right.2 inter_subset_left]
    rw [h1]
    have h2 : AEMeasurable e (μ.restrict W) := by
      rw [← h1]
      exact e.aemeasurable_restrict _
    have h3 : (μ.restrict W).map e ≪ Measure.addHaar.restrict K := by
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
      rw [Measure.map_apply_of_aemeasurable h2 hs]
      have h4 := (hμ.ae_restrict_chart_iff he hK hKO (P := fun y => y ∉ s)).1
        (measure_eq_zero_iff_ae_notMem.1 h0)
      exact measure_eq_zero_iff_ae_notMem.2 ((ae_restrict_iff' hW).2 h4)
    refine ((hα.mono_ac h3).comp_aemeasurable h2).congr ?_
    filter_upwards [ae_restrict_mem hW] with x hx
    rw [formInChart_ofChart he _ (e.map_source hx.1)]
    rfl

private theorem convexJoin_subset_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B D L : Set E} (hc : Convex ℝ D) (hB : B ⊆ D) (hL : L ⊆ D) : convexJoin ℝ B L ⊆ D := by
  intro y hy
  obtain ⟨a, ha, b, hb, hy⟩ := mem_convexJoin.1 hy
  exact hc.segment_subset (hB ha) (hL hb) hy

section cone

variable {ρ : Measure E} [IsProbabilityMeasure ρ] {B D : Set E} {S : ℝ≥0}

variable (I e ρ) in
/-- **The averaged cone operator in a chart.** -/
noncomputable def coneInChart (ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F) (x : M) :
    TangentSpace I x [⋀^Fin n]→L[ℝ] F := ofChart I e (coneForm ρ (formInChart I e ω)) x

/-- **The cone operator in a chart is bounded** from `L^p` to `L^p` on compact sets. -/
theorem exists_eLpNorm_coneInChart_le (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (n : ℕ) (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e) (hp : 1 ≤ p)
    (hρ : ρ ≤ S • (Measure.addHaar : Measure E)) (hBc : IsCompact B)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) (hL : IsCompact L) (hLO : L ⊆ chartSet e O)
    (hLO' : convexJoin ℝ B L ⊆ chartSet e O) :
    ∃ C : ℝ≥0, ∀ ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F,
      MemLpForm I ω p (μ.restrict (e.source ∩ e ⁻¹' convexJoin ℝ B L)) →
      MemLpForm I (coneInChart I e ρ ω) p (μ.restrict (e.source ∩ e ⁻¹' L)) ∧
      eLpNorm (fun x => formNorm (coneInChart I e ρ ω x)) p (μ.restrict (e.source ∩ e ⁻¹' L)) ≤
        C * eLpNorm (fun x => formNorm (ω x)) p
          (μ.restrict (e.source ∩ e ⁻¹' convexJoin ℝ B L)) := by
  have hL' : IsCompact (convexJoin ℝ B L) := hBc.convexJoin hL
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_coneForm_le F n hρ hBc hB hp hL
  obtain ⟨C₂, -, hC₂⟩ := hμ.exists_eLpNorm_formInChart_le (F := F) (n := n + 1) he hL' hLO' p
  obtain ⟨C₃, -, hC₃⟩ := hμ.exists_eLpNorm_formInChart_le (F := F) (n := n) he hL hLO p
  refine ⟨C₃ * (C₁ * C₂), fun ω hω => ?_⟩
  have h1 := (hC₂ ω hω.aestronglyMeasurable).1
  have h2 : MemLp (formInChart I e ω) p (Measure.addHaar.restrict (convexJoin ℝ B L)) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne']
    exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hω.memLp_formNorm.eLpNorm_lt_top)
  have h3 := hC₁ _ h2.aestronglyMeasurable
  have h4 : AEStronglyMeasurable (coneForm ρ (formInChart I e ω)) (Measure.addHaar.restrict L) :=
    aestronglyMeasurable_coneFormOn (isConeBound_Icc hρ L) measurableSet_Icc subset_rfl
      hL.measurableSet hL'.measurableSet hB
      (fun x hx y hy => segment_subset_convexJoin hy hx) h2.aestronglyMeasurable
  have h5 := aestronglyMeasurableForm_ofChart hμ he hL hLO h4
  have h6 := (hC₃ _ h5).2
  have h7 : eLpNorm (fun x => formNorm (coneInChart I e ρ ω x)) p (μ.restrict (e.source ∩ e ⁻¹' L))
      ≤ (C₃ * (C₁ * C₂) : ℝ≥0) * eLpNorm (fun x => formNorm (ω x)) p
          (μ.restrict (e.source ∩ e ⁻¹' convexJoin ℝ B L)) := by
    refine h6.trans ?_
    have h8 : eLpNorm (formInChart I e (ofChart I e (coneForm ρ (formInChart I e ω)))) p
        (Measure.addHaar.restrict L) =
        eLpNorm (coneForm ρ (formInChart I e ω)) p (Measure.addHaar.restrict L) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem hL.measurableSet] with y hy
      exact formInChart_ofChart he _ (hLO hy).1
    rw [h8, ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    gcongr
    exact h3.trans (by gcongr)
  refine ⟨⟨h5, ?_⟩, h7⟩
  rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne']
  exact h7.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hω.memLp_formNorm.eLpNorm_lt_top)

omit [IsProbabilityMeasure ρ] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem coneForm_add_apply {ω ω' : E → E [⋀^Fin (n + 1)]→L[ℝ] F} {x : E}
    (h : Integrable (coneIntegrand ω x) (ρ.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (h' : Integrable (coneIntegrand ω' x) (ρ.prod (volume.restrict (Icc (0 : ℝ) 1)))) :
    coneForm ρ (ω + ω') x = coneForm ρ ω x + coneForm ρ ω' x := by
  rw [coneForm, coneForm, coneForm, coneFormOn, coneFormOn, coneFormOn, ← integral_add h h']
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change p.2 ^ n • ((ω _ + ω' _).curryLeft) _ = p.2 ^ n • _ + p.2 ^ n • _
  rw [← smul_add]
  rfl

omit [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- The values of the cone operator on `L` depend only on the values of the form on the join of `L`
and the carrier `B` of `ρ`. -/
theorem coneInChart_congr_ae (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e)
    (hρ : ρ ≤ S • (Measure.addHaar : Measure E)) (hBc : IsCompact B)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) (hL : IsCompact L) (hLO : L ⊆ chartSet e O)
    (hLO' : convexJoin ℝ B L ⊆ chartSet e O)
    {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    (h : ∀ᵐ x ∂μ, x ∈ e.source ∩ e ⁻¹' convexJoin ℝ B L → ω x = ω' x) :
    ∀ᵐ x ∂μ, x ∈ e.source ∩ e ⁻¹' L → coneInChart I e ρ ω x = coneInChart I e ρ ω' x := by
  have hL' : IsCompact (convexJoin ℝ B L) := hBc.convexJoin hL
  have h1 : formInChart I e ω =ᵐ[Measure.addHaar.restrict (convexJoin ℝ B L)]
      formInChart I e ω' := by
    refine (hμ.ae_restrict_chart_iff he hL' hLO').2 (h.mono fun x hx hx' => ?_)
    exact (formInChart_apply_chart_inj he hx'.1).2 (hx hx')
  have h2 := (hμ.ae_restrict_chart_iff he hL hLO).1 (ae_coneIntegrand_congr (isConeBound_Icc hρ L)
    measurableSet_Icc subset_rfl hL.measurableSet hL'.measurableSet hB
    (fun x hx y hy => segment_subset_convexJoin hy hx) h1)
  filter_upwards [h2] with x hx hx'
  exact ofChart_congr_apply he fun _ => integral_congr_ae (hx hx')

/-- The cone operator maps forms that are locally in `L^p` on a set which is convex in the chart to
forms with this property. -/
theorem LocMemLpFormOn.coneInChart {D : Set E}
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    (h : LocMemLpFormOn I ω p μ (e.source ∩ e ⁻¹' D)) (hμ : IsLocallyHaarOn I O μ)
    (he : IsSmoothChart I e) (hp : 1 ≤ p) (hc : Convex ℝ D) (hDO : D ⊆ chartSet e O)
    (hρ : ρ ≤ S • (Measure.addHaar : Measure E)) (hBc : IsCompact B) (hBD : B ⊆ D)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) :
    LocMemLpFormOn I (_root_.coneInChart I e ρ ω) p μ (e.source ∩ e ⁻¹' D) := by
  intro K hKD hK
  have hL : IsCompact (e '' K) := hK.image_of_continuousOn
    (e.continuousOn.mono fun x hx => (hKD hx).1)
  have hLD : e '' K ⊆ D := image_subset_iff.2 fun x hx => (hKD hx).2
  have hL'D := convexJoin_subset_of_convex hc hBD hLD
  obtain ⟨C, hC⟩ := exists_eLpNorm_coneInChart_le F n hμ he hp hρ hBc hB hL (hLD.trans hDO)
    (hL'D.trans hDO)
  have hW' := e.isCompact_source_inter_preimage (hBc.convexJoin hL)
    ((hL'D.trans hDO).trans (chartSet_subset_target e O))
  have hKL : K ⊆ e.source ∩ e ⁻¹' (e '' K) := fun x hx => ⟨(hKD hx).1, mem_image_of_mem e hx⟩
  exact (hC ω (h _ (inter_subset_inter_right _ (preimage_mono hL'D)) hW')).1.mono_measure
    (Measure.restrict_mono hKL le_rfl)

variable (I e ρ L) in
open Classical in
/-- The cone operator in a chart, with values cut off outside `L`. -/
private noncomputable def coneCut (ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F) (x : M) :
    TangentSpace I x [⋀^Fin n]→L[ℝ] F :=
  if x ∈ e.source ∩ e ⁻¹' L then coneInChart I e ρ ω x else 0

private theorem memLpForm_coneCut (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e)
    (hp : 1 ≤ p) (hρ : ρ ≤ S • (Measure.addHaar : Measure E)) (hBc : IsCompact B)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) (hL : IsCompact L) (hLO : L ⊆ chartSet e O)
    (hLO' : convexJoin ℝ B L ⊆ chartSet e O)
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hω : MemLpForm I ω p μ) :
    MemLpForm I (coneCut I e L ρ ω) p μ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_coneInChart_le F n hμ he hp hρ hBc hB hL hLO hLO'
  refine LocMemLpFormOn.memLpForm (O := e.source ∩ e ⁻¹' L) (fun K hKW hK => ?_)
    (e.isCompact_source_inter_preimage hL (hLO.trans (chartSet_subset_target e O))) subset_rfl
    (Eventually.of_forall fun x hx => ite_eq_right hx)
  refine ((hC ω (hω.restrict _)).1.mono_measure (Measure.restrict_mono hKW le_rfl)).congr_ae ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact (ite_eq_left (hKW hx)).symm

omit [BorelSpace E] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [IsProbabilityMeasure ρ] in
private theorem eLpNorm_coneCut (hL : IsCompact L)
    (hLe : L ⊆ e.target) (ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F) :
    eLpNorm (fun x => formNorm (coneCut I e L ρ ω x)) p μ =
      eLpNorm (fun x => formNorm (coneInChart I e ρ ω x)) p (μ.restrict (e.source ∩ e ⁻¹' L)) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict
    (e.isCompact_source_inter_preimage hL hLe).measurableSet.nullMeasurableSet]
  congr 1
  ext x
  by_cases hx : x ∈ e.source ∩ e ⁻¹' L
  · rw [indicator_of_mem hx, coneCut, ite_eq_left hx]
  · rw [indicator_of_notMem hx, coneCut, ite_eq_right hx, formNorm_zero]

omit [T2Space M] in
private theorem coneCut_add_ae (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e)
    (hp : 1 ≤ p) (hρ : ρ ≤ S • (Measure.addHaar : Measure E)) (hBc : IsCompact B)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) (hL : IsCompact L) (hLO : L ⊆ chartSet e O)
    (hLO' : convexJoin ℝ B L ⊆ chartSet e O)
    {ω ω' ω'' : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hω : MemLpForm I ω p μ)
    (hω' : MemLpForm I ω' p μ) (h : ∀ᵐ x ∂μ, ω'' x = ω x + ω' x) :
    ∀ᵐ x ∂μ, coneCut I e L ρ ω'' x = coneCut I e L ρ ω x + coneCut I e L ρ ω' x := by
  have hL' : IsCompact (convexJoin ℝ B L) := hBc.convexJoin hL
  -- the integrals exist for almost all points
  have hi {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hω : MemLpForm I ω p μ) :
      ∀ᵐ x ∂μ, x ∈ e.source ∩ e ⁻¹' L → Integrable (coneIntegrand (formInChart I e ω) (e x))
        (ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    refine (hμ.ae_restrict_chart_iff he hL hLO).1 (ae_integrable_coneIntegrand hρ hBc hB hL ?_)
    have := isFiniteMeasure_restrict.2 (hL'.measure_lt_top (μ := (Measure.addHaar : Measure E))).ne
    exact ((hω.locMemLpFormOn O).memLp_formInChart
      (zero_lt_one.trans_le hp).ne' hμ he hL' hLO').integrable hp
  filter_upwards [hi hω, hi hω', coneInChart_congr_ae hμ he hρ hBc hB hL hLO hLO'
    (h.mono fun x hx _ => hx)] with x h5 h6 h7
  by_cases hx : x ∈ e.source ∩ e ⁻¹' L
  · have h8 := coneForm_add_apply (h5 hx) (h6 hx)
    rw [← formInChart_add] at h8
    rw [coneCut, coneCut, coneCut, ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, h7 hx]
    exact ofChart_add_apply he fun _ => h8
  · rw [coneCut, coneCut, coneCut, ite_eq_right hx, ite_eq_right hx, ite_eq_right hx, add_zero]

omit [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem coneCut_smul_ae {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e)
    (hρ : ρ ≤ S • (Measure.addHaar : Measure E)) (hBc : IsCompact B)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) (hL : IsCompact L) (hLO : L ⊆ chartSet e O)
    (hLO' : convexJoin ℝ B L ⊆ chartSet e O)
    {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} {c : 𝕜}
    (h : ∀ᵐ x ∂μ, ω' x = c • ω x) :
    ∀ᵐ x ∂μ, coneCut I e L ρ ω' x = c • coneCut I e L ρ ω x := by
  filter_upwards [coneInChart_congr_ae hμ he hρ hBc hB hL hLO hLO'
    (h.mono fun x hx _ => hx)] with x h7
  by_cases hx : x ∈ e.source ∩ e ⁻¹' L
  · rw [coneCut, coneCut, ite_eq_left hx, ite_eq_left hx, h7 hx, coneInChart, coneInChart,
      ← ofChart_const_smul_apply he, ← coneForm_const_smul]
    rfl
  · rw [coneCut, coneCut, ite_eq_right hx, ite_eq_right hx, smul_zero]

/-- **The cone operator in a chart, as a bounded operator** on the space `LpForm`: the values are
kept in a compact part of the chart and replaced by `0` outside. They depend only on the values of
the form in a larger compact part. -/
theorem exists_clm_coneInChart (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [Fact (1 ≤ p)] (n : ℕ) (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e)
    (hρ : ρ ≤ S • (Measure.addHaar : Measure E)) (hBc : IsCompact B)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) (hL : IsCompact L) (hLO : L ⊆ chartSet e O)
    (hLO' : convexJoin ℝ B L ⊆ chartSet e O) :
    ∃ T : LpForm I F (n + 1) p μ →L[𝕜] LpForm I F n p μ,
      (∀ ω, ∀ᵐ x ∂μ, x ∈ e.source ∩ e ⁻¹' L → T ω x = coneInChart I e ρ ω x) ∧
      (∀ ω, ∀ᵐ x ∂μ, x ∉ e.source ∩ e ⁻¹' L → T ω x = 0) ∧
      ∀ ω : LpForm I F (n + 1) p μ,
        (∀ᵐ x ∂μ, x ∈ e.source ∩ e ⁻¹' convexJoin ℝ B L → ω x = 0) → T ω = 0 := by
  have hp1 : 1 ≤ p := Fact.out
  have hL' : IsCompact (convexJoin ℝ B L) := hBc.convexJoin hL
  have hLe := hLO.trans (chartSet_subset_target e O)
  have hW' : MeasurableSet (e.source ∩ e ⁻¹' convexJoin ℝ B L) :=
    (e.isCompact_source_inter_preimage hL' (hLO'.trans (chartSet_subset_target e O))).measurableSet
  obtain ⟨C, hC⟩ := exists_eLpNorm_coneInChart_le F n hμ he hp1 hρ hBc hB hL hLO hLO'
  have hg (ω : LpForm I F (n + 1) p μ) : MemLpForm I (coneCut I e L ρ ω) p μ :=
    memLpForm_coneCut hμ he hp1 hρ hBc hB hL hLO hLO' ω.memLpForm
  have hadd (ω ω' : LpForm I F (n + 1) p μ) : (hg (ω + ω')).toLp = (hg ω).toLp + (hg ω').toLp := by
    rw [← LpForm.toLp_add]
    exact (MemLpForm.toLp_eq_toLp_iff _ _).2 (coneCut_add_ae hμ he hp1 hρ hBc hB hL hLO hLO'
      ω.memLpForm ω'.memLpForm (LpForm.coeFn_add ω ω'))
  have hsmul (c : 𝕜) (ω : LpForm I F (n + 1) p μ) : (hg (c • ω)).toLp = c • (hg ω).toLp := by
    rw [← LpForm.toLp_const_smul]
    exact (MemLpForm.toLp_eq_toLp_iff _ _).2 (coneCut_smul_ae hμ he hρ hBc hB hL hLO hLO'
      (LpForm.coeFn_smul c ω))
  have hbd (ω : LpForm I F (n + 1) p μ) : ‖(hg ω).toLp‖ ≤
      C * (eLpNorm (fun x => formNorm (ω x)) p
        (μ.restrict (e.source ∩ e ⁻¹' convexJoin ℝ B L))).toReal := by
    rw [LpForm.norm_toLp, eLpNorm_coneCut hL hLe, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ω.memLpForm.restrict _).memLp_formNorm.eLpNorm_lt_top.ne) (hC ω (ω.memLpForm.restrict _)).2
  let T : LpForm I F (n + 1) p μ →ₗ[𝕜] LpForm I F n p μ :=
    { toFun := fun ω => (hg ω).toLp, map_add' := hadd, map_smul' := hsmul }
  refine ⟨T.mkContinuous C fun ω => (hbd ω).trans ?_, fun ω => ?_, fun ω => ?_, fun ω h => ?_⟩
  · gcongr
    rw [LpForm.norm_def]
    exact ENNReal.toReal_mono ω.memLpForm.memLp_formNorm.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  · exact (LpForm.coeFn_toLp (hg ω)).mono fun x hx h => hx.trans (ite_eq_left h)
  · exact (LpForm.coeFn_toLp (hg ω)).mono fun x hx h => hx.trans (ite_eq_right h)
  · have h2 : eLpNorm (fun x => formNorm (ω x)) p
        (μ.restrict (e.source ∩ e ⁻¹' convexJoin ℝ B L)) = 0 := by
      rw [eLpNorm_congr_ae (g := fun _ => (0 : ℝ)), eLpNorm_fun_zero]
      filter_upwards [(ae_restrict_iff' hW').2 h] with x hx
      rw [hx, formNorm_zero]
    have h1 := hbd ω
    rw [h2, ENNReal.toReal_zero, mul_zero] at h1
    exact norm_le_zero_iff.1 h1

/-! ### The homotopy formula -/

omit [ChartedSpace H M] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem chartSet_source_inter_preimage (hD : D ⊆ e.target) :
    chartSet e (e.source ∩ e ⁻¹' D) = D := by
  ext y
  refine ⟨fun h => ?_, fun h => ⟨hD h, e.map_target (hD h), ?_⟩⟩
  · have h1 := h.2.2
    rwa [mem_preimage, e.right_inv h.1] at h1
  · rwa [mem_preimage, e.right_inv (hD h)]

variable {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}

omit [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- **The homotopy formula** `d(T ω) = ω - T(dω)` for weak derivatives, on a set which is convex in
a chart. -/
theorem MHasWeakExtDeriv.coneInChart [CompleteSpace F] (he : IsSmoothChart I e)
    (hc : Convex ℝ D) (hD : D ⊆ e.target) (hBc : IsCompact B) (hBD : B ⊆ D) (hB : ∀ᵐ y ∂ρ, y ∈ B)
    (hρ : ρ ≤ S • (Measure.addHaar : Measure E))
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F}
    (h : MHasWeakExtDeriv I (e.source ∩ e ⁻¹' D) ω η) :
    MHasWeakExtDeriv I (e.source ∩ e ⁻¹' D) (_root_.coneInChart I e ρ ω)
      fun x => ω x - _root_.coneInChart I e ρ η x := by
  have h1 := h.inChart e he
  rw [chartSet_source_inter_preimage hD] at h1
  refine .of_charts h.isOpen fun x hx => ⟨e, he, hx.1, _, h.isOpen, hx, ?_⟩
  rw [chartSet_source_inter_preimage hD]
  refine (h1.coneForm hc hBc hBD hB hρ).congr (fun y hy => ?_) fun y hy => ?_
  · exact (formInChart_ofChart he _ (hD hy)).symm
  · rw [formInChart_sub, Pi.sub_apply]
    exact congrArg _ (formInChart_ofChart he _ (hD hy)).symm

omit [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- **The homotopy formula in degree 0**: a function is the sum of its mean value and of the cone
operator applied to its derivative. -/
theorem MHasWeakExtDeriv.ae_eq_const_add_coneInChart [CompleteSpace F]
    (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e)
    (hc : Convex ℝ D) (hD : D ⊆ e.target) (hBc : IsCompact B) (hBD : B ⊆ D) (hB : ∀ᵐ y ∂ρ, y ∈ B)
    (hρ : ρ ≤ S • (Measure.addHaar : Measure E))
    {f : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F}
    (h : MHasWeakExtDeriv I (e.source ∩ e ⁻¹' D) f η) :
    ∃ c : F, ∀ᵐ x ∂μ, x ∈ e.source ∩ e ⁻¹' D →
      f x = mzeroForm I (fun _ => c) x + _root_.coneInChart I e ρ η x := by
  have h1 := h.inChart e he
  rw [chartSet_source_inter_preimage hD] at h1
  have h2 := h1.ae_eq_integral_add_coneForm hc hBc hBD hB hρ
  set c : E [⋀^Fin 0]→L[ℝ] F := ∫ y, formInChart I e f y ∂ρ
  have h3 : ∀ᵐ x ∂μ, x ∈ e.source → e x ∈ D →
      f x = mzeroForm I (fun _ => c (0 : Fin 0 → E)) x + _root_.coneInChart I e ρ η x := by
    refine (hμ.ae_chart_iff he).2 (h2.mono fun y hy hyO hyD => ?_)
    rw [e.right_inv hyO.1] at hyD
    have h4 : formInChart I e f y = formInChart I e (mzeroForm I fun _ => c (0 : Fin 0 → E)) y +
        formInChart I e (_root_.coneInChart I e ρ η) y := by
      refine (hy hyD).trans (congrArg₂ _ ?_ (formInChart_ofChart he _ hyO.1).symm)
      ext w
      exact congrArg c (Subsingleton.elim _ _)
    have h5 := e.map_target hyO.1
    refine (formInChart_apply_chart_inj (ω := f) (ω' := fun x =>
      mzeroForm I (fun _ => c (0 : Fin 0 → E)) x + _root_.coneInChart I e ρ η x) he h5).1 ?_
    rw [e.right_inv hyO.1, h4]
    rfl
  exact ⟨c (0 : Fin 0 → E), h3.mono fun x hx hx' => hx hx'.1 hx'.2⟩

end cone

/-! ### Coclosed forms with compact support in a convex chart set -/

section convex

variable [CompleteSpace F] {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] {D : Set E}

/-- The transposed cone operator. If `⟨T(dα), φ⟩ = ⟨α, φ⟩` for all `α` in the domain of the exterior
derivative, then `φ` is the codifferential of a form with compact support in the chart set. -/
private theorem mem_compactCoexact_of_forall {ρ : Measure E} [IsProbabilityMeasure ρ] {B : Set E}
    {S : ℝ≥0} (hμ : IsLocallyHaarOn I univ μ) (he : IsSmoothChart I e)
    (hc : Convex ℝ D) (hD : D ⊆ e.target) (hBc : IsCompact B) (hBD : B ⊆ D) (hB : ∀ᵐ y ∂ρ, y ∈ B)
    (hρ : ρ ≤ S • (Measure.addHaar : Measure E)) {φ : LpForm I F n 2 μ}
    (hφ : φ ∈ LpForm.compactlySupportedIn I F n 2 μ (e.source ∩ e ⁻¹' D) 𝕜)
    (h : ∀ (α : LpForm I F n 2 μ) (β : LpForm I F (n + 1) 2 μ), MHasWeakExtDeriv I univ α β →
      ∫ x, formInner 𝕜 (coneInChart I e ρ β x) (φ x) ∂μ = ∫ x, formInner 𝕜 (α x) (φ x) ∂μ) :
    φ ∈ LpForm.compactCoexact I F n μ (e.source ∩ e ⁻¹' D) 𝕜 := by
  obtain ⟨K, hK, hKD, hφK⟩ := hφ
  have hL : IsCompact (e '' K) := hK.image_of_continuousOn
    (e.continuousOn.mono fun x hx => (hKD hx).1)
  have hLD : e '' K ⊆ D := image_subset_iff.2 fun x hx => (hKD hx).2
  have hL'D : convexJoin ℝ B (e '' K) ⊆ D := convexJoin_subset_of_convex hc hBD hLD
  have hL' : IsCompact (convexJoin ℝ B (e '' K)) := hBc.convexJoin hL
  have hDu : D ⊆ chartSet e univ := by rwa [chartSet_univ]
  obtain ⟨T, h1, -, h3⟩ := exists_clm_coneInChart (F := F) (p := 2) 𝕜 n hμ he
    hρ hBc hB hL (hLD.trans hDu) (hL'D.trans hDu)
  have hW' := e.isCompact_source_inter_preimage hL' (hL'D.trans hD)
  refine ⟨ContinuousLinearMap.adjoint T φ, ⟨_, hW', inter_subset_inter_right _
    (preimage_mono hL'D), ?_⟩, ?_⟩
  · rw [← compl_compl (e.source ∩ e ⁻¹' convexJoin ℝ B (e '' K)),
      ← LpForm.orthogonal_supportedIn hW'.measurableSet.compl, Submodule.mem_orthogonal]
    intro ω hω
    rw [ContinuousLinearMap.adjoint_inner_right, h3 ω ((LpForm.mem_supportedIn_iff.1 hω).mono
      fun x hx hx' => hx fun h => h hx'), inner_zero_left]
  · refine (LpForm.mem_graph_codiff_iff_inner hμ).2 fun α β hαβ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, LpForm.inner_def, LpForm.inner_def, ← h α β hαβ]
    refine LpForm.integral_formInner_congr_left hφK ((h1 β).mono fun x hx hxK => hx ?_)
    exact ⟨(hKD hxK).1, mem_image_of_mem e hxK⟩

omit [T2Space M] in
/-- A ball in a convex chart set, and a measure on it, for the cone operator. -/
private theorem exists_measure_of_mem {D : Set E} (hD : IsOpen D) {a : E} (ha : a ∈ D) :
    ∃ (ρ : Measure E) (B : Set E) (S : ℝ≥0), IsProbabilityMeasure ρ ∧ IsCompact B ∧ B ⊆ D ∧
      (∀ᵐ y ∂ρ, y ∈ B) ∧ ρ ≤ S • (Measure.addHaar : Measure E) := by
  have := FiniteDimensional.proper_real E
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds ha)
  obtain ⟨ρ, h1, h2, h3⟩ := exists_isProbabilityMeasure_le_smul Measure.addHaar
    (isCompact_closedBall a r) (measure_closedBall_pos Measure.addHaar a hr).ne'
  exact ⟨ρ, _, _, h1, isCompact_closedBall a r, hrD, h2, h3⟩

/-- **Coclosed forms of positive degree with compact support in a set that is convex in a chart are
coexact**, with compact support in the same set. The metric and the measure are arbitrary. -/
theorem LpForm.compactCoclosed_eq_compactCoexact_of_convex (hμ : IsLocallyHaarOn I univ μ)
    (he : IsSmoothChart I e) (hDo : IsOpen D) (hc : Convex ℝ D) (hD : D ⊆ e.target) (n : ℕ) :
    LpForm.compactCoclosed I F μ (e.source ∩ e ⁻¹' D) 𝕜 (n + 1) =
      LpForm.compactCoexact I F (n + 1) μ (e.source ∩ e ⁻¹' D) 𝕜 := by
  refine le_antisymm (fun φ hφ => ?_) (LpForm.compactCoexact_le hμ (n + 1))
  obtain ⟨h1, h2⟩ := LpForm.mem_compactCoclosed_succ_iff.1 hφ
  rcases D.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [preimage_empty, inter_empty, LpForm.compactlySupportedIn_empty] at h1
    rw [(Submodule.mem_bot 𝕜).1 h1]
    exact Submodule.zero_mem _
  obtain ⟨ρ, B, S, hρ1, hBc, hBD, hB, hρ⟩ := exists_measure_of_mem hDo ha
  refine mem_compactCoexact_of_forall hμ he hc hD hBc hBD hB hρ h1 fun α β hαβ => ?_
  have hU : IsOpen (e.source ∩ e ⁻¹' D) := e.isOpen_inter_preimage hDo
  have hDu : D ⊆ chartSet e univ := by rwa [chartSet_univ]
  have h3 := (hαβ.mono (subset_univ _) hU).coneInChart he hc hD hBc hBD hB hρ
  have h4 := (α.memLpForm.locMemLpFormOn _).coneInChart hμ he one_le_two hc hDu hρ hBc hBD hB
  have h5 := (β.memLpForm.locMemLpFormOn _).coneInChart hμ he one_le_two hc hDu hρ hBc hBD hB
  have h6 := h3.integral_formInner_codiff hμ h4 ((α.memLpForm.locMemLpFormOn _).sub h5) h1 h2
  have h7 : ∫ x, formInner 𝕜 (coneInChart I e ρ α x) ((0 : LpForm I F n 2 μ) x) ∂μ = 0 :=
    integral_eq_zero_of_ae (LpForm.coeFn_zero.mono fun x hx => by
      dsimp only
      rw [hx, formInner_zero_right, Pi.zero_apply])
  simp only [formInner_sub_left] at h6
  rw [h7, integral_sub (LpForm.integrable_formInner_of_mem (α.memLpForm.locMemLpFormOn _) h1)
    (LpForm.integrable_formInner_of_mem h5 h1), eq_comm, sub_eq_zero] at h6
  exact h6.symm

/-- **Functions with compact support in a set that is convex in a chart**: `φ` is the codifferential
of a form with compact support in the same set if and only if `∫ φ dμ = 0`. -/
theorem LpForm.mem_compactCoexact_zero_iff_of_convex (hμ : IsLocallyHaarOn I univ μ)
    (he : IsSmoothChart I e) (hDo : IsOpen D) (hc : Convex ℝ D) (hD : D ⊆ e.target)
    {φ : LpForm I F 0 2 μ}
    (hφ : φ ∈ LpForm.compactlySupportedIn I F 0 2 μ (e.source ∩ e ⁻¹' D) 𝕜) :
    φ ∈ LpForm.compactCoexact I F 0 μ (e.source ∩ e ⁻¹' D) 𝕜 ↔ ∫ x, φ x 0 ∂μ = 0 := by
  refine ⟨LpForm.integral_eq_zero_of_mem_compactCoexact hμ, fun h0 => ?_⟩
  rcases D.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [preimage_empty, inter_empty, LpForm.compactlySupportedIn_empty] at hφ
    rw [(Submodule.mem_bot 𝕜).1 hφ]
    exact Submodule.zero_mem _
  obtain ⟨ρ, B, S, hρ1, hBc, hBD, hB, hρ⟩ := exists_measure_of_mem hDo ha
  refine mem_compactCoexact_of_forall hμ he hc hD hBc hBD hB hρ hφ fun α β hαβ => ?_
  have hU : IsOpen (e.source ∩ e ⁻¹' D) := e.isOpen_inter_preimage hDo
  have hDu : D ⊆ chartSet e univ := by rwa [chartSet_univ]
  obtain ⟨c, h1⟩ := (hαβ.mono (subset_univ _) hU).ae_eq_const_add_coneInChart hμ he hc hD hBc hBD
    hB hρ
  have h2 := (β.memLpForm.locMemLpFormOn _).coneInChart hμ he one_le_two hc hDu hρ hBc hBD hB
  have h3 := LpForm.integrable_formInner_of_mem (𝕜 := 𝕜)
    ((LocMemLpFormOn.const hμ c 2).mono (subset_univ _)) hφ
  have h4 := LpForm.integrable_formInner_of_mem h2 hφ
  obtain ⟨K, hK, hKD, hφK⟩ := id hφ
  rw [LpForm.integral_formInner_congr_left hφK (h1.mono fun x hx hxK => hx (hKD hxK))]
  simp only [formInner_add_left]
  rw [integral_add h3 h4, LpForm.integral_formInner_const hμ hφ, h0, inner_zero_right]
  exact (zero_add _).symm

end convex
