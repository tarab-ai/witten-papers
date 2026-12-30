/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.FlatCodiff
import Geomlib.Manifold.Riemannian.FormGram
import Geomlib.Manifold.Star.SmoothCodiff
import Geomlib.Sobolev.Iterated

/-!
# The codifferential in a chart

Let `e` be a smooth chart of a Riemannian manifold and `A : V ≃L[ℝ] E` a linear isomorphism of a
Euclidean space `V` onto the model space. In the chart `A⁻¹ ∘ e` let `ρ` be the density of the
volume and `G_k` the Gram matrix of the inner product on the forms of degree `k`, `formGram`. Then
`δω = ρ⁻¹ G_n⁻¹ δ₀ (ρ G_{n+1} ω)` for a form `ω` of degree `n + 1`, where `δ₀` is the codifferential
of the Euclidean space `V`, `flatCodiff`. The star operator is not used in the statements.

The density `ρ` is `chartDensity`, for the basis `finBasis ℝ E` of the model space. For another
basis it is multiplied by a constant, and this constant cancels in the formula.

## Main definitions and statements

* `weightedFormInChart I e A ω`: the form `ρ G_k ω` on `V`, for `ω` of degree `k`.
* `mhasWeakCodiff_iff_inLinearChart`: `δω = ζ` weakly on `O` if and only if
  `δ₀ (ρ G_{n+1} ω) = ρ G_n ζ` weakly on the image of `O`. The metric need only be continuous.
* `ContMDiffFormOn.formInLinearChart_mcodiff`: the formula for the codifferential `mcodiff` of a
  form of class `C^1`, for a metric of class `C^1`.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : Type*}
  [NormedAddCommGroup F] {n : ℕ} {e : OpenPartialHomeomorph M E} {A : V ≃L[ℝ] E} {O : Set M}

variable (I) in
/-- **The form `ρ G ω`** on `V`, for the expression of `ω` in the chart `A⁻¹ ∘ e`, the density `ρ`
of the volume and the Gram matrix `G` of the inner product on the forms of the degree of `ω`. -/
noncomputable def weightedFormInChart [NormedSpace ℝ F] (e : OpenPartialHomeomorph M E)
    (A : V ≃L[ℝ] E) (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (y : V) :
    V [⋀^Fin n]→L[ℝ] F :=
  chartDensity I e (A y) • formGram I F n e A (A y) (formInLinearChart I e A ω y)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [FiniteDimensional ℝ V] in
theorem ContMDiffFormOn.contDiffOn_formInLinearChart [NormedSpace ℝ F] {k : WithTop ℕ∞}
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (h : ContMDiffFormOn I k ω O)
    (he : IsSmoothChart I e) :
    ContDiffOn ℝ k (formInLinearChart I e A ω) (A ⁻¹' chartSet e O) :=
  ((h e he).comp A.contDiff.contDiffOn fun _ hy => hy).alternating_compContinuousLinearMap
    contDiffOn_const

omit [FiniteDimensional ℝ V] in
theorem ContMDiffFormOn.contDiffOn_weightedFormInChart [NormedSpace ℝ F] {k : WithTop ℕ∞}
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (h : ContMDiffFormOn I k ω O)
    (hg : IsContDiffMetric I M k) (he : IsSmoothChart I e) :
    ContDiffOn ℝ k (weightedFormInChart I e A ω) (A ⁻¹' chartSet e O) := by
  have hm : MapsTo A (A ⁻¹' chartSet e O) e.target := fun y hy => hy.1
  exact ((hg.contDiffOn_chartDensity he).comp A.contDiff.contDiffOn hm).smul
    (((hg.contDiffOn_formGram he).comp A.contDiff.contDiffOn hm).clm_apply
      (h.contDiffOn_formInLinearChart he))

variable [InnerProductSpace ℝ F]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [MeasurableSpace V]
  [BorelSpace V]

omit [FiniteDimensional ℝ E] in
/-- A Haar measure of `E` is the image of a multiple of the volume of `V`. -/
private theorem exists_map_eq (A : V ≃L[ℝ] E) (ν : Measure E) [ν.IsAddHaarMeasure] :
    ∃ c : NNReal, 0 < c ∧ Measure.map A (c • (volume : Measure V)) = ν := by
  have h1 : (Measure.map A.symm ν).IsAddHaarMeasure := A.symm.isAddHaarMeasure_map ν
  refine ⟨Measure.addHaarScalarFactor (Measure.map A.symm ν) volume,
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, ?_⟩
  rw [← Measure.isAddLeftInvariant_eq_smul (Measure.map A.symm ν) volume,
    Measure.map_map A.continuous.measurable A.symm.continuous.measurable]
  simp

/-- **The integral of `⟨β, ω⟩` in the chart**, for `β` that vanishes outside the chart. -/
private theorem exists_integral_formInner_eq (he : IsSmoothChart I e) (A : V ≃L[ℝ] E) :
    ∃ c : ℝ, 0 < c ∧ ∀ {m : ℕ} (β ω : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F),
      (∀ x ∉ e.source, β x = 0) → ∫ x, formInner ℝ (β x) (ω x) ∂riemannianVolume I M =
        c * ∫ y in A ⁻¹' e.target, formInner ℝ (formInLinearChart I e A β y)
          (weightedFormInChart I e A ω y) := by
  obtain ⟨c, hc, h1⟩ := exists_map_eq A (finBasis ℝ E).addHaar
  refine ⟨c, hc, fun β ω hβ => ?_⟩
  let T : V ≃ᵐ E := A.toHomeomorph.toMeasurableEquiv
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.source) fun x hx => by
    rw [hβ x hx, formInner_zero_left], setIntegral_riemannianVolume he, ← h1]
  refine (setIntegral_map_equiv T _ _).trans ?_
  rw [Measure.restrict_smul, integral_smul_nnreal_measure]
  refine congrArg (fun t : ℝ => (c : ℝ) * t) (setIntegral_congr_fun
    (e.open_target.preimage A.continuous).measurableSet fun y hy => ?_)
  rw [weightedFormInChart, formInner_smul_right, formInner_formGram he β ω hy]
  rfl

/-- A continuous field of operators maps locally integrable functions to such functions. -/
private theorem locallyIntegrableOn_clm_apply {G G' : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {D : Set V} (hD : IsOpen D)
    {T : V → G →L[ℝ] G'} (hT : ContinuousOn T D) {f : V → G}
    (hf : LocallyIntegrableOn f D volume) {g : V → G'} (hg : ∀ y ∈ D, T y (f y) = g y) :
    LocallyIntegrableOn g D volume := by
  have := FiniteDimensional.proper_real V
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hK hKc
  have h5 := hf.integrableOn_compact_subset hK hKc
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hT.mono hK)
  refine Integrable.congr (f := fun y => T y (f y)) ?_
    ((ae_restrict_mem hKc.measurableSet).mono fun y hy => hg y (hK hy))
  refine Integrable.mono' (h5.norm.const_mul C) ?_ ?_
  · exact (ContinuousLinearMap.apply ℝ _ : _ →L[ℝ] _).flip.aestronglyMeasurable_comp₂
      ((hT.mono hK).aestronglyMeasurable_of_isCompact hKc hKc.measurableSet)
      h5.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hKc.measurableSet] with y hy
    exact ((T y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _))

/-- Local integrability in the chart. -/
private theorem locallyIntegrableOn_weightedFormInChart_iff (he : IsSmoothChart I e)
    (hO : IsOpen O) (hOe : O ⊆ e.source) {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} :
    LocallyIntegrableOn (weightedFormInChart I e A ω) (A ⁻¹' chartSet e O) volume ↔
      LocMemLpFormOn I ω 1 (riemannianVolume I M) O := by
  have := FiniteDimensional.proper_real V
  have := FiniteDimensional.proper_real E
  have hC : IsOpen (chartSet e O) := isOpen_chartSet e hO
  have hD : IsOpen (A ⁻¹' chartSet e O) := hC.preimage A.continuous
  have hm : MapsTo A (A ⁻¹' chartSet e O) e.target := fun y hy => hy.1
  have hg : IsContDiffMetric I M 0 := isContDiffMetric_zero
  have hρ := (continuousOn_chartDensity he).comp A.continuous.continuousOn hm
  -- first in the chart `e`
  have h1 : LocMemLpFormOn I ω 1 (riemannianVolume I M) O ↔
      LocallyIntegrableOn (formInChart I e ω) (chartSet e O) Measure.addHaar := by
    have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M).restrict hO (subset_univ O)
    have h2 : ∀ K ⊆ O, ((riemannianVolume I M).restrict O).restrict K =
        (riemannianVolume I M).restrict K := fun K hK => by
      rw [Measure.restrict_restrict_of_subset hK]
    have h3 : LocMemLpFormOn I ω 1 (riemannianVolume I M) O ↔
        LocMemLpFormOn I ω 1 ((riemannianVolume I M).restrict O) O :=
      forall₂_congr fun K hK => by rw [h2 K hK]
    rw [h3]
    refine ⟨fun h => h.locallyIntegrableOn_formInChart le_rfl hμ he, fun h => ?_⟩
    exact .of_memLp_formInChart one_ne_zero hμ he hOe fun K hK hKc =>
      memLp_one_iff_integrable.2 (h.integrableOn_compact_subset hK hKc)
  -- then in the chart `A⁻¹ ∘ e`
  have h2 : LocallyIntegrableOn (formInChart I e ω) (chartSet e O) Measure.addHaar ↔
      LocallyIntegrableOn (fun y => formInChart I e ω (A y)) (A ⁻¹' chartSet e O) volume := by
    obtain ⟨c, hc, h3⟩ := exists_map_eq A (Measure.addHaar : Measure E)
    have h4 : ∀ K : Set V, IntegrableOn (formInChart I e ω) (A '' K) Measure.addHaar ↔
        IntegrableOn (fun y => formInChart I e ω (A y)) K volume := fun K => by
      rw [← h3]
      refine A.toHomeomorph.measurableEmbedding.integrableOn_map_iff.trans ?_
      have h6 : A.toHomeomorph ⁻¹' (A '' K) = K := preimage_image_eq _ A.injective
      rw [h6, IntegrableOn, Measure.restrict_smul]
      exact integrable_smul_measure (ENNReal.coe_ne_zero.2 hc.ne') ENNReal.coe_ne_top
    rw [locallyIntegrableOn_iff hC.isLocallyClosed, locallyIntegrableOn_iff hD.isLocallyClosed]
    refine ⟨fun h K hK hKc => (h4 K).1 (h _ (image_subset_iff.2 hK) (hKc.image A.continuous)),
      fun h K hK hKc => ?_⟩
    have h5 : A '' (A ⁻¹' K) = K := image_preimage_eq K A.surjective
    rw [← h5, h4]
    exact h _ (preimage_mono hK) (A.toHomeomorph.isCompact_preimage.2 hKc)
  rw [h1, h2]
  constructor
  · intro h
    refine locallyIntegrableOn_clm_apply hD (T := fun y => (chartDensity I e (A y))⁻¹ •
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (A.symm : E →L[ℝ] V) ∘L
        formGramInv I F n e A (A y))) ?_ h fun y hy => ?_
    · refine ContinuousOn.smul (hρ.inv₀ fun y hy => (chartDensity_pos he (hm hy)).ne') ?_
      exact continuousOn_const.clm_comp ((hg.contDiffOn_formGramInv he).continuousOn.comp
        A.continuous.continuousOn hm)
    · have h3 : ContinuousAlternatingMap.compContinuousLinearMapCLM (A.symm : E →L[ℝ] V)
          (formInLinearChart I e A ω y) = formInChart I e ω (A y) := by
        ext v
        simp [formInLinearChart, Function.comp_def]
      rw [weightedFormInChart, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        _root_.map_smul, formGramInv_formGram he (hm hy), _root_.map_smul, smul_smul, h3,
        inv_mul_cancel₀ (chartDensity_pos he (hm hy)).ne', one_smul]
  · intro h
    exact locallyIntegrableOn_clm_apply hD (T := fun y => chartDensity I e (A y) •
      (formGram I F n e A (A y) ∘L
        ContinuousAlternatingMap.compContinuousLinearMapCLM (A : V →L[ℝ] E)))
      (hρ.smul (((hg.contDiffOn_formGram he).continuousOn.comp A.continuous.continuousOn
        hm).clm_comp continuousOn_const)) h fun _ _ => rfl

/-- A form which is locally in `L^p` on `O` has an expression in the chart `A⁻¹ ∘ e` which is
locally in `L^p` on the image of `O`. -/
theorem LocMemLpFormOn.locMemLpOn_formInLinearChart
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} {p : ENNReal}
    (h : LocMemLpFormOn I ω p (riemannianVolume I M) O) (hp : p ≠ 0) (hO : IsOpen O)
    (he : IsSmoothChart I e) (A : V ≃L[ℝ] E) :
    LocMemLpOn (formInLinearChart I e A ω) p volume (A ⁻¹' chartSet e O) := by
  have h1 := locMemLpFormOn_restrict_iff.2 h
  have h2 : LocMemLpOn (formInChart I e ω) p Measure.addHaar (chartSet e O) := fun K hK hKc =>
    h1.memLp_formInChart hp (isLocallyHaarOn_riemannianVolume.restrict hO (subset_univ O)) he hKc hK
  exact (h2.comp_continuousLinearEquiv A volume).clm_comp
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (A : V →L[ℝ] E))

variable [T2Space M] {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
  {ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

/-- **The weak codifferential in a chart**: `δω = ζ` on `O` if and only if
`δ₀ (ρ G_{n+1} ω) = ρ G_n ζ` on the image of `O` in `V`, where `δ₀` is the codifferential of the
Euclidean space `V`. The metric need only be continuous. Each side contains the local integrability
of the forms. For the condition on `V` see `mhasWeakCodiff_euclidean_iff`. -/
theorem mhasWeakCodiff_iff_inLinearChart (he : IsSmoothChart I e) (A : V ≃L[ℝ] E) (hO : IsOpen O)
    (hOe : O ⊆ e.source) : MHasWeakCodiff I O (riemannianVolume I M) ω ζ ↔
      MHasWeakCodiff 𝓘(ℝ, V) (A ⁻¹' chartSet e O) volume (weightedFormInChart I e A ω)
        (weightedFormInChart I e A ζ) := by
  have hD : IsOpen (A ⁻¹' chartSet e O) := (isOpen_chartSet e hO).preimage A.continuous
  have hS : IsOpen (A ⁻¹' e.target) := e.open_target.preimage A.continuous
  have hDS : A ⁻¹' chartSet e O ⊆ A ⁻¹' e.target := fun y hy => hy.1
  obtain ⟨c, hc, hint⟩ := exists_integral_formInner_eq (F := F) he A
  -- the two formulas agree for a test form on `M` and its expression on `V`
  have key : ∀ (α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (a : V → V [⋀^Fin n]→L[ℝ] F),
      IsTestForm I O α → tsupport a ⊆ A ⁻¹' chartSet e O →
      (∀ y ∈ A ⁻¹' e.target, a y = formInLinearChart I e A α y) →
      (∫ x, formInner ℝ (mextDeriv I α x) (ω x) ∂riemannianVolume I M =
          ∫ x, formInner ℝ (α x) (ζ x) ∂riemannianVolume I M ↔
        ∫ y : V, formInner ℝ (extDeriv a y) (weightedFormInChart I e A ω y) =
          ∫ y : V, formInner ℝ (a y) (weightedFormInChart I e A ζ y)) := by
    intro α a hα has haα
    have h0 : ∀ {m : ℕ} {β : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F}, IsTestForm I O β →
        ∀ x ∉ e.source, β x = 0 := fun hβ x hx =>
      eq_zero_of_notMem_formSupport fun h => hx (hOe (hβ.formSupport_subset h))
    have hda : ∀ y ∈ A ⁻¹' e.target, extDeriv a y = formInLinearChart I e A (mextDeriv I α) y := by
      intro y hy
      have h1 : a =ᶠ[𝓝 y] formPullback A (formInChart I e α) := by
        filter_upwards [hS.mem_nhds hy] with u hu
        rw [haα u hu, formInLinearChart_eq_formPullback]
      have h2 : DifferentiableAt ℝ (formInChart I e α) (A y) :=
        ((hα.contMDiffFormOn e he).contDiffAt ((isOpen_chartSet e isOpen_univ).mem_nhds
          ⟨hy, mem_univ _⟩)).differentiableAt (by simp)
      rw [h1.extDeriv_eq, extDeriv_formPullback h2 A.contDiff.contDiffAt, formPullback, A.fderiv,
        formInLinearChart, formInChart_mextDeriv he α hy]
    have h3 : ∫ y in A ⁻¹' e.target, formInner ℝ (formInLinearChart I e A (mextDeriv I α) y)
        (weightedFormInChart I e A ω y) =
          ∫ y, formInner ℝ (extDeriv a y) (weightedFormInChart I e A ω y) :=
      (setIntegral_congr_fun hS.measurableSet fun y hy => by simp only [hda y hy]).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          rw [image_eq_zero_of_notMem_tsupport fun h =>
            hy (hDS (has (tsupport_extDeriv_subset a h))), formInner_zero_left])
    have h4 : ∫ y in A ⁻¹' e.target, formInner ℝ (formInLinearChart I e A α y)
        (weightedFormInChart I e A ζ y) =
          ∫ y, formInner ℝ (a y) (weightedFormInChart I e A ζ y) :=
      (setIntegral_congr_fun hS.measurableSet fun y hy => by simp only [haα y hy]).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hy (hDS (has h)), formInner_zero_left])
    rw [hint _ ω (h0 hα.mextDeriv), hint _ ζ (h0 hα), h3, h4]
    exact mul_right_inj' hc.ne'
  rw [mhasWeakCodiff_euclidean_iff]
  constructor
  · intro h
    refine ⟨hD, (locallyIntegrableOn_weightedFormInChart_iff he hO hOe).2 h.locMemLpFormOn,
      (locallyIntegrableOn_weightedFormInChart_iff he hO hOe).2 h.locMemLpFormOn_codiff,
      fun a ha hac has => ?_⟩
    -- the test form on `M` with the expression `a`
    let a' : E → E [⋀^Fin n]→L[ℝ] F := formPullback A.symm a
    have h1 : ContDiff ℝ ∞ a' := contDiffOn_univ.1 (ha.contDiffOn.formPullback isOpen_univ
      A.symm.contDiff.contDiffOn (s := ∞) (by simp) (mapsTo_univ _ _))
    have h2 : tsupport a' ⊆ A.symm ⁻¹' tsupport a := by
      refine closure_minimal (fun y hy => subset_tsupport a fun h => hy ?_)
        ((isClosed_tsupport a).preimage A.symm.continuous)
      change (a (A.symm y)).compContinuousLinearMap _ = 0
      rw [h]
      rfl
    have h3 : HasCompactSupport a' :=
      (A.symm.toHomeomorph.isCompact_preimage.2 hac).of_isClosed_subset (isClosed_tsupport _) h2
    have h4 : tsupport a' ⊆ chartSet e O := fun y hy => by
      have h5 := has (h2 hy)
      rwa [mem_preimage, A.apply_symm_apply] at h5
    have hα : IsTestForm I O (ofChart I e a') := isTestForm_ofChart he h1 h3 h4
    refine (key _ a hα has fun y hy => ?_).1 (h.integral_eq _ hα)
    rw [formInLinearChart, formInChart_ofChart he a' hy]
    ext v
    simp [a', formPullback, A.symm.fderiv, Function.comp_def]
  · rintro ⟨-, hω, hζ, h⟩
    refine ⟨hO, (locallyIntegrableOn_weightedFormInChart_iff he hO hOe).1 hω,
      (locallyIntegrableOn_weightedFormInChart_iff he hO hOe).1 hζ, fun α hα => ?_⟩
    -- the expression of `α`, extended by zero
    obtain ⟨h1, h2, h3⟩ := hα.indicator_formInChart he hOe
    set a' := e.target.indicator (formInChart I e α)
    have h4 : tsupport (formPullback A a') ⊆ A ⁻¹' tsupport a' := by
      refine closure_minimal (fun y hy => subset_tsupport a' fun h => hy ?_)
        ((isClosed_tsupport a').preimage A.continuous)
      rw [formPullback, h]
      rfl
    have h5 : tsupport (formPullback A a') ⊆ A ⁻¹' chartSet e O := fun y hy => h3 (h4 hy)
    refine (key α (formPullback A a') hα h5 fun y hy => ?_).2 (h _ ?_ ?_ h5)
    · rw [formPullback, A.fderiv, formInLinearChart]
      exact congrArg (fun c => ContinuousAlternatingMap.compContinuousLinearMap c (A : V →L[ℝ] E))
        (indicator_of_mem (s := e.target) (a := A y) hy _)
    · exact contDiffOn_univ.1 (h1.contDiffOn.formPullback isOpen_univ
        A.contDiff.contDiffOn (s := ∞) (by simp) (mapsTo_univ _ _))
    · exact (A.toHomeomorph.isCompact_preimage.2 h2).of_isClosed_subset (isClosed_tsupport _) h4

/-- **The codifferential in a chart**: `δω = ρ⁻¹ G_n⁻¹ δ₀ (ρ G_{n+1} ω)`, for a form `ω` of degree
`n + 1` and class `C^1` and a metric of class `C^1`. -/
theorem ContMDiffFormOn.formInLinearChart_mcodiff [CompleteSpace F]
    (hω : ContMDiffFormOn I 1 ω O) (hO : IsOpen O) (hg : IsContDiffMetric I M 1)
    (he : IsSmoothChart I e) {y : V} (hy : y ∈ A ⁻¹' chartSet e O) :
    formInLinearChart I e A (_root_.mcodiff I ω) y = (chartDensity I e (A y))⁻¹ •
      formGramInv I F n e A (A y) (flatCodiff (weightedFormInChart I e A ω) y) := by
  have := FiniteDimensional.proper_real V
  let W := O ∩ e.source
  have hW : IsOpen W := hO.inter e.open_source
  have hωW : ContMDiffFormOn I 1 ω W := hω.mono inter_subset_left
  have hyW : y ∈ A ⁻¹' chartSet e W := ⟨hy.1, hy.2, e.map_target hy.1⟩
  have hD : IsOpen (A ⁻¹' chartSet e W) := (isOpen_chartSet e hW).preimage A.continuous
  have h := hωW.mhasWeakCodiff_mcodiff hW hg
  have h1 := (mhasWeakCodiff_iff_inLinearChart he A hW inter_subset_right).1 h
  have h2 := hωW.contDiffOn_weightedFormInChart hg he (A := A)
  have h3 := mhasWeakCodiff_flatCodiff (μ := (volume : Measure V)) hD h2
  rw [← riemannianVolume_eq_volume] at h1 h3
  have h4 := h1.eqOn_of_contMDiffFormOn h3
    ((contMDiffFormOn_iff_contDiffOn hD (by simp)).2
      ((hωW.mcodiff hW hg (r := 0) (by simp) (by simp)).contDiffOn_weightedFormInChart
        (hg.of_le (by simp)) he))
    ((contMDiffFormOn_iff_contDiffOn hD (by simp)).2
      (contDiffOn_zero.2 (continuousOn_flatCodiff hD h2))) y hyW
  have h5 : flatCodiff (weightedFormInChart I e A ω) y =
      weightedFormInChart I e A (_root_.mcodiff I ω) y := h4.symm
  rw [h5, weightedFormInChart, _root_.map_smul, formGramInv_formGram he hy.1, smul_smul,
    inv_mul_cancel₀ (chartDensity_pos he hy.1).ne', one_smul]
