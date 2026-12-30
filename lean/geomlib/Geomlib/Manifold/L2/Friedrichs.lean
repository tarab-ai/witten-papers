/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.ExtDeriv

/-!
# Weak and strong exterior derivatives

Let `ω` and `η` be forms in `L^p`, `1 ≤ p < ∞`, which vanish outside a compact set `K`, and let `η`
be the weak exterior derivative of `ω` on an open neighbourhood of `K`. Then there are smooth forms
`α k` with compact support in this neighbourhood such that `α k → ω` and `d (α k) → η` in `L^p`.
No completeness of the metric is needed for this. It says that a form with compact support in the
domain of the maximal operator `LpForm.extDeriv` is in the domain of the minimal operator
`LpForm.extDerivMin`.

## Main statements

* `MHasWeakExtDeriv.mem_closure_testGraph`: the theorem, in terms of the closure of the graph.
* `MHasWeakExtDeriv.exists_isTestForm_seq`: the theorem, in terms of sequences.
* `LpForm.mem_graph_extDerivMin_of_compact`: the consequence for the two operators.

## References

* K. O. Friedrichs, *The identity of weak and strong extensions of differential operators*,
  Trans. Amer. Math. Soc. 55 (1944), 132-151.
-/

open Set Filter MeasureTheory Module Bundle Metric
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ} {p : ℝ≥0∞}
  {μ : Measure M} {O U : Set M} {e : OpenPartialHomeomorph M E}
  {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
  {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}

namespace MHasWeakExtDeriv

omit [T2Space M] [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M] [CompleteSpace F]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- A form with compact support in a chart, extended by zero to the model space, has a weak exterior
derivative on the whole space. -/
theorem hasWeakExtDeriv_indicator (h : MHasWeakExtDeriv I U ω η) (hμ : IsLocallyHaarOn I O μ)
    (hUO : U ⊆ O) (he : IsSmoothChart I e) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ chartSet e U)
    (h1 : ∀ᵐ x ∂μ, x ∉ e.source ∩ e ⁻¹' K → ω x = 0)
    (h2 : ∀ᵐ x ∂μ, x ∉ e.source ∩ e ⁻¹' K → η x = 0) :
    HasWeakExtDeriv univ (K.indicator (formInChart I e ω)) (K.indicator (formInChart I e η))
      Measure.addHaar := by
  refine .of_locally isOpen_univ fun y _ => ?_
  by_cases hy : y ∈ K
  · refine ⟨chartSet e U, hKU hy, (h.inChart e he).congr_ae ?_ ?_⟩
    · filter_upwards [formInChart_ae_eq_indicator hμ he h1] with z hz hzU
        using hz (chartSet_mono e hUO hzU)
    · filter_upwards [formInChart_ae_eq_indicator hμ he h2] with z hz hzU
        using hz (chartSet_mono e hUO hzU)
  · exact ⟨Kᶜ, hy, (HasWeakExtDeriv.zero hK.isClosed.isOpen_compl).congr
      (fun z hz => (indicator_of_notMem hz _).symm) fun z hz => (indicator_of_notMem hz _).symm⟩

variable [Fact (1 ≤ p)] (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- The theorem of Friedrichs for forms with compact support in a chart. -/
private theorem mem_closure_testGraph_of_chart (h : MHasWeakExtDeriv I U ω η)
    (hμ : IsLocallyHaarOn I O μ) (hUO : U ⊆ O) (hp : p ≠ ⊤) (he : IsSmoothChart I e) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ chartSet e U)
    (h1 : ∀ᵐ x ∂μ, x ∉ e.source ∩ e ⁻¹' K → ω x = 0)
    (h2 : ∀ᵐ x ∂μ, x ∉ e.source ∩ e ⁻¹' K → η x = 0) (hω : MemLpForm I ω p μ)
    (hη : MemLpForm I η p μ) :
    (hω.toLp, hη.toLp) ∈ (LpForm.testGraph I F n p μ U 𝕜).topologicalClosure := by
  have := FiniteDimensional.proper_real E
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open (isOpen_chartSet e h.isOpen) hKU
  obtain ⟨C, hC⟩ := hμ.exists_eLpNorm_mollify_le (F := F) (n := n) he hK hUO hKδ hp1
  obtain ⟨C', hC'⟩ := hμ.exists_eLpNorm_mollify_le (F := F) (n := n + 1) he hK hUO hKδ hp1
  obtain ⟨β, hβ, -, hβ0⟩ := ContDiffBump.exists_seq (V := E) hδ
  have hKO := hKU.trans (chartSet_mono e hUO)
  have hu := hω.memLp_indicator_formInChart hp0 hμ he hK hKO
  have hv := hη.memLp_indicator_formInChart hp0 hμ he hK hKO
  have hd := h.hasWeakExtDeriv_indicator hμ hUO he hK hKU h1 h2
  set u := K.indicator (formInChart I e ω)
  set v := K.indicator (formInChart I e η)
  have h3 := fun k => hC ω hω h1 (β k) (hβ k)
  have h4 := fun k => hC' η hη h2 (β k) (hβ k)
  have hmem := fun k => ((h3 k).1.mono hUO).memLpForm hμ p
  have hmem' := fun k => ((h4 k).1.mono hUO).memLpForm hμ p
  have hut : tsupport u ⊆ K := closure_minimal support_indicator_subset hK.isClosed
  -- the exterior derivative of the mollification is the mollification of the exterior derivative
  have hderiv : ∀ k x, mextDeriv I (ofChart I e ((β k).mollify Measure.addHaar u)) x =
      ofChart I e ((β k).mollify Measure.addHaar v) x := by
    intro k x
    rw [mextDeriv_ofChart he ((β k).hasCompactSupport_mollify
      (hK.of_isClosed_subset (isClosed_tsupport _) hut)) ?_ x]
    · exact congrArg (fun α => ofChart I e α x) (funext (hd.extDeriv_mollify (β k)))
    · refine (((β k).tsupport_mollify_subset u).trans ((cthickening_mono (hβ k) _).trans
        (cthickening_subset_of_subset δ hut))).trans (hKδ.trans (chartSet_subset_target e U))
  refine mem_closure_of_tendsto (b := atTop) (f := fun k => ((hmem k).toLp, (hmem' k).toLp))
    (Tendsto.prodMk_nhds ?_ ?_) (Eventually.of_forall fun k => ⟨_, (h3 k).1, LpForm.coeFn_toLp _,
      (LpForm.coeFn_toLp _).mono fun x hx => hx.trans (hderiv k x).symm⟩)
  · rw [LpForm.tendsto_toLp_iff]
    have h5 := ENNReal.Tendsto.const_mul (ContDiffBump.tendsto_eLpNorm_mollify_sub hβ0 hp1 hp hu)
      (Or.inr (ENNReal.coe_ne_top (r := C)))
    rw [mul_zero] at h5
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => bot_le)
      fun k => (h3 k).2
  · rw [LpForm.tendsto_toLp_iff]
    have h5 := ENNReal.Tendsto.const_mul (ContDiffBump.tendsto_eLpNorm_mollify_sub hβ0 hp1 hp hv)
      (Or.inr (ENNReal.coe_ne_top (r := C')))
    rw [mul_zero] at h5
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => bot_le)
      fun k => (h4 k).2

/-- **Weak and strong exterior derivatives (K. O. Friedrichs).** Let `ω` and `η` be in `L^p`,
`1 ≤ p < ∞`, and zero almost everywhere outside a compact subset `K` of the open set `U`, and let
`dω = η` weakly on `U`. Then `(ω, η)` is in the closure of the graph of `d` on the smooth forms with
compact support in `U`. -/
theorem mem_closure_testGraph (h : MHasWeakExtDeriv I U ω η) (hμ : IsLocallyHaarOn I O μ)
    (hUO : U ⊆ O) (hp : p ≠ ⊤) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    (h1 : ∀ᵐ x ∂μ, x ∉ K → ω x = 0) (h2 : ∀ᵐ x ∂μ, x ∉ K → η x = 0) (hω : MemLpForm I ω p μ)
    (hη : MemLpForm I η p μ) :
    (hω.toLp, hη.toLp) ∈ (LpForm.testGraph I F n p μ U 𝕜).topologicalClosure := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := inferInstance
  obtain ⟨t, ψ, hψ, -, hsupp, h0, h1', hsum⟩ :=
    hK.exists_smooth_partition (I := I) h.isOpen hKU
  have hψL : ∀ i, MLocallyLipschitzOn I univ (ψ i) := fun i =>
    .of_contMDiffOn isOpen_univ ((hψ i).contMDiffOn.of_le (by simp))
  have hψ1 : ∀ i x, ‖ψ i x‖ ≤ 1 := fun i x => by
    rw [Real.norm_of_nonneg (h0 i x)]
    exact (Finset.single_le_sum (fun j _ => h0 j x) (Finset.mem_univ i)).trans (h1' x)
  -- the forms `ψ i • ω` and their exterior derivatives
  let ω' := fun (i : t) x => ψ i x • ω x
  let η' := fun (i : t) x => oneWedge (mvfderiv I (ψ i) x) (ω x) + ψ i x • η x
  have hd : ∀ i, MHasWeakExtDeriv I U (ω' i) (η' i) := fun i =>
    h.lipschitz_smul ((hψL i).mono (subset_univ U))
  have hω' : ∀ i, MemLpForm I (ω' i) p μ := fun i =>
    hω.bdd_smul (hψ i).continuous.aestronglyMeasurable (Eventually.of_forall (hψ1 i))
  have hη' : ∀ i, MemLpForm I (η' i) p μ := fun i => by
    obtain ⟨B, hB⟩ := (hψL i).exists_norm_mvfderiv_le isOpen_univ hK (subset_univ K)
    refine .add (hω.of_le_mul (C := B) (hω.aestronglyMeasurable.oneWedge_mvfderiv (ψ i)) ?_)
      (hη.bdd_smul (hψ i).continuous.aestronglyMeasurable (Eventually.of_forall (hψ1 i)))
    filter_upwards [h1] with x hx
    by_cases hxK : x ∈ K
    · exact (formNorm_oneWedge_le ℝ _ _).trans
        (mul_le_mul_of_nonneg_right (hB x hxK) (formNorm_nonneg _))
    · rw [hx hxK, ContinuousAlternatingMap.oneWedge_zero, formNorm_zero, formNorm_zero, mul_zero]
  have hmem : ∀ i, ((hω' i).toLp, (hη' i).toLp) ∈
      (LpForm.testGraph I F n p μ U 𝕜).topologicalClosure := by
    intro i
    have he := isSmoothChart_interiorChartAt (I := I) (i : M)
    set e := interiorChartAt I (i : M)
    have hKi : IsCompact (K ∩ tsupport (ψ i)) := hK.inter_right (isClosed_tsupport _)
    have hKs : K ∩ tsupport (ψ i) ⊆ e.source := fun x hx => (hsupp i hx.2).1
    have hx : ∀ {x}, x ∉ e.source ∩ e ⁻¹' (e '' (K ∩ tsupport (ψ i))) → x ∉ K ∩ tsupport (ψ i) :=
      fun hx h => hx ⟨hKs h, mem_image_of_mem e h⟩
    refine (hd i).mem_closure_testGraph_of_chart 𝕜 hμ hUO hp he
      (hKi.image_of_continuousOn (e.continuousOn.mono hKs)) ?_ ?_ ?_ (hω' i) (hη' i)
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_chartSet_of_mem (hKs hx) (hKU hx.1)
    · filter_upwards [h1] with x h3 h4
      by_cases hxK : x ∈ K
      · have h5 : x ∉ tsupport (ψ i) := fun h => hx h4 ⟨hxK, h⟩
        simp only [ω', image_eq_zero_of_notMem_tsupport h5, zero_smul]
      · simp only [ω', h3 hxK, smul_zero]
    · filter_upwards [h1, h2] with x h3 h3' h4
      by_cases hxK : x ∈ K
      · have h5 : x ∉ tsupport (ψ i) := fun h => hx h4 ⟨hxK, h⟩
        simp only [η', image_eq_zero_of_notMem_tsupport h5, zero_smul, add_zero,
          mvfderiv_eq_zero_of_notMem_tsupport h5, ContinuousAlternatingMap.zero_oneWedge]
      · simp only [η', h3 hxK, h3' hxK, smul_zero, ContinuousAlternatingMap.oneWedge_zero,
          add_zero]
  -- the sum of these forms
  have hsum' : ∀ x ∈ K, ∑ i, ψ i x = 1 := fun x hx => hsum.self_of_nhdsSet x hx
  have hs1 : ∀ᵐ x ∂μ, ∑ i, ω' i x = ω x := by
    filter_upwards [h1] with x hx
    by_cases hxK : x ∈ K
    · rw [← Finset.sum_smul, hsum' x hxK, one_smul]
    · simp only [ω', hx hxK, smul_zero, Finset.sum_const_zero]
  have hs2 : ∀ᵐ x ∂μ, ∑ i, η' i x = η x := by
    have h3 : MHasWeakExtDeriv I U ω fun x => ∑ i, η' i x :=
      (MHasWeakExtDeriv.sum Finset.univ h.isOpen fun i _ => hd i).congr_ae hμ hUO
        (hs1.mono fun x hx _ => hx) (Eventually.of_forall fun _ _ => rfl)
    filter_upwards [h3.unique_ae h hμ, h1, h2] with x h4 h5 h6
    by_cases hxK : x ∈ K
    · exact h4 (hKU hxK)
    · simp only [η', h5 hxK, h6 hxK, smul_zero, ContinuousAlternatingMap.oneWedge_zero,
        add_zero, Finset.sum_const_zero]
  have key : (hω.toLp, hη.toLp) = ∑ i, ((hω' i).toLp, (hη' i).toLp) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, LpForm.toLp_eq_iff]
      filter_upwards [LpForm.coeFn_sum Finset.univ fun i => (hω' i).toLp, hs1,
        ae_all_iff.2 fun i => LpForm.coeFn_toLp (hω' i)] with x h3 h4 h5
      rw [h3, ← h4]
      exact Finset.sum_congr rfl fun i _ => (h5 i).symm
    · rw [Prod.snd_sum, LpForm.toLp_eq_iff]
      filter_upwards [LpForm.coeFn_sum Finset.univ fun i => (hη' i).toLp, hs2,
        ae_all_iff.2 fun i => LpForm.coeFn_toLp (hη' i)] with x h3 h4 h5
      rw [h3, ← h4]
      exact Finset.sum_congr rfl fun i _ => (h5 i).symm
  rw [key]
  exact Submodule.sum_mem _ fun i _ => hmem i

omit [Fact (1 ≤ p)] in
/-- **Weak and strong exterior derivatives, by sequences.** In the situation of
`MHasWeakExtDeriv.mem_closure_testGraph` there are smooth forms `α k` with compact support in `U`
such that `α k → ω` and `d (α k) → η` in `L^p`. To have the supports in one compact subset of an
open set, take for `U` a neighbourhood of `K` with compact closure. -/
theorem exists_isTestForm_seq (h : MHasWeakExtDeriv I U ω η) (hμ : IsLocallyHaarOn I O μ)
    (hUO : U ⊆ O) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    (h1 : ∀ᵐ x ∂μ, x ∉ K → ω x = 0) (h2 : ∀ᵐ x ∂μ, x ∉ K → η x = 0) (hω : MemLpForm I ω p μ)
    (hη : MemLpForm I η p μ) :
    ∃ α : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, (∀ k, IsTestForm I U (α k)) ∧
      Tendsto (fun k => eLpNorm (fun x => formNorm (α k x - ω x)) p μ) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => formNorm (mextDeriv I (α k) x - η x)) p μ)
        atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.1
    (h.mem_closure_testGraph ℝ hμ hUO hp' hK hKU h1 h2 hω hη)
  choose α hα h3 h4 using hz
  refine ⟨α, hα, ?_, ?_⟩
  · refine (LpForm.tendsto_iff.1 ((continuous_fst.tendsto _).comp hlim)).congr fun k => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [h3 k, LpForm.coeFn_toLp hω] with x h5 h6
    exact congrArg formNorm (congrArg₂ _ h5 h6)
  · refine (LpForm.tendsto_iff.1 ((continuous_snd.tendsto _).comp hlim)).congr fun k => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [h4 k, LpForm.coeFn_toLp hη] with x h5 h6
    exact congrArg formNorm (congrArg₂ _ h5 h6)

end MHasWeakExtDeriv

variable [Fact (1 ≤ p)] {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- **The maximal and the minimal exterior derivative agree on forms with compact support** in the
open set `O`. No completeness of the metric is assumed. -/
theorem LpForm.mem_graph_extDerivMin_of_compact (hμ : IsLocallyHaarOn I O μ) (hp : p ≠ ⊤)
    {u : LpForm I F n p μ} {v : LpForm I F (n + 1) p μ}
    (h : (u, v) ∈ (extDeriv I F n p μ O 𝕜).graph) {K : Set M} (hK : IsCompact K) (hKO : K ⊆ O)
    (hu : ∀ᵐ x ∂μ, x ∉ K → u x = 0) : (u, v) ∈ (extDerivMin I F n p μ O 𝕜).graph := by
  rw [mem_graph_extDeriv_iff hμ] at h
  have h2 := h.mem_closure_testGraph 𝕜 hμ subset_rfl hp hK hKO hu
    (h.ae_eq_zero_of_notMem hμ hK.isClosed hu) u.memLpForm v.memLpForm
  rw [graph_extDerivMin hμ]
  rwa [toLp_coeFn, toLp_coeFn] at h2
