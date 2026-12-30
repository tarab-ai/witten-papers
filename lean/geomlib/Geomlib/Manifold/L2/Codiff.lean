/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.Friedrichs
import Geomlib.Operators.HilbertComplex

/-!
# The codifferential

Let `O` be an open subset of a Riemannian manifold `M` and `μ` a measure on `M` that is locally
comparable with Haar measure on `O`, for example the Riemannian volume. The codifferential `δ` maps
forms of degree `n + 1` to forms of degree `n`. It is formally adjoint to the exterior derivative:
`∫ ⟨dα, ω⟩ dμ = ∫ ⟨α, δω⟩ dμ`. The formula defines it in two ways.

* `MHasWeakCodiff I O μ ω ζ`: the forms `ω` and `ζ` are locally integrable, and the formula with
  `δω = ζ` holds for all smooth forms `α` with compact support in `O`.
* `LpForm.codiff I F n μ O 𝕜`: the Hilbert space adjoint of the maximal exterior derivative
  `LpForm.extDeriv` on `L²(μ)`. The formula holds for all `α` in the domain of `LpForm.extDeriv`.

The second condition is stronger (`LpForm.mhasWeakCodiff_codiff`). The first condition, for forms in
`L²`, describes the adjoint of the minimal exterior derivative
(`LpForm.mem_graph_adjoint_extDerivMin_iff`). No orientation is needed, and `μ` need not be the
Riemannian volume. But `δ` depends on `μ`: for `μ = ρ dvol` with a smooth `ρ > 0` it is the weighted
codifferential `ρ⁻¹ δ₀ (ρ ω)`, where `δ₀` belongs to the volume.

## Main statements

* `LocMemLpFormOn.ae_eq_zero_of_forall_integral`: a locally integrable form which is orthogonal to
  all test forms is zero.
* `MHasWeakCodiff.integral_eq_of_memLpForm`: for `ω` and `ζ` locally in `L²` the formula holds for
  all `α` in `L²` with compact support and a weak exterior derivative in `L²`.
* `MHasWeakCodiff.lipschitz_smul`: the product rule `δ(χ ω) = χ δω - ι_{∇χ} ω`.
* `MHasWeakCodiff.of_locally`: the property is local.
* `LpForm.isClosed_codiff`, `LpForm.dense_domain_codiff`, `LpForm.adjoint_codiff`,
  `LpForm.codiff_mem_ker_codiff`.
* `LpForm.isSelfAdjoint_hodgeLaplacian`: the Hodge Laplacian is self-adjoint.
* `LpForm.mem_graph_hodgeLaplacian_iff`: its domain.

## References

* J. Brüning, M. Lesch, *Hilbert complexes*, J. Funct. Anal. 108 (1992), 88-132.
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ENNReal LinearPMap

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {μ : Measure M} {O U : Set M}

variable (I) in
/-- **The weak codifferential.** The form `ω` of degree `n + 1` has the codifferential `ζ` on the
open set `O`, in the weak sense and with respect to the measure `μ`: both forms are integrable on
the compact subsets of `O`, and `∫ ⟨dα, ω⟩ dμ = ∫ ⟨α, ζ⟩ dμ` for all smooth forms `α` with compact
support in `O`. The real inner product of `F` is used; for the inner product over another field see
`MHasWeakCodiff.integral_formInner_eq`. -/
structure MHasWeakCodiff (O : Set M) (μ : Measure M)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F)
    (ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) : Prop where
  isOpen : IsOpen O
  locMemLpFormOn : LocMemLpFormOn I ω 1 μ O
  locMemLpFormOn_codiff : LocMemLpFormOn I ζ 1 μ O
  integral_eq : ∀ α, IsTestForm I O α →
    ∫ x, formInner ℝ (mextDeriv I α x) (ω x) ∂μ = ∫ x, formInner ℝ (α x) (ζ x) ∂μ

variable [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The inner product of a test form and a locally integrable form is integrable. -/
theorem IsTestForm.integrable_formInner {α ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hα : IsTestForm I O α) (hζ : LocMemLpFormOn I ζ 1 μ O) (hμ : IsLocallyHaarOn I O μ)
    (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] :
    Integrable (fun x => formInner 𝕜 (α x) (ζ x)) μ :=
  hζ.integrable_formInner 𝕜 (hα.memLpForm hμ ⊤) hα.hasCompactFormSupport hα.formSupport_subset
    (Eventually.of_forall fun _ hx => eq_zero_of_notMem_formSupport hx)

/-! ### Rules for the weak codifferential -/

namespace MHasWeakCodiff

variable {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
  {ζ ζ' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem mono (h : MHasWeakCodiff I O μ ω ζ) (hU : IsOpen U) (hUO : U ⊆ O) :
    MHasWeakCodiff I U μ ω ζ :=
  ⟨hU, h.locMemLpFormOn.mono hUO, h.locMemLpFormOn_codiff.mono hUO,
    fun α hα => h.integral_eq α (hα.mono hUO)⟩

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem zero (hO : IsOpen O) :
    MHasWeakCodiff I O μ (fun x => (0 : TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F)) fun _ => 0 :=
  ⟨hO, .zero, .zero, fun α _ => by simp_rw [formInner_zero_right]⟩

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- **`δ δ = 0`** for the weak codifferential. -/
theorem weak_codiff_codiff {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F}
    {ζ : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakCodiff I O μ ω ζ) :
    MHasWeakCodiff I O μ ζ fun _ => 0 := by
  refine ⟨h.isOpen, h.locMemLpFormOn_codiff, .zero, fun α hα => ?_⟩
  have h1 : mextDeriv I (mextDeriv I α) = fun _ => 0 := funext fun x =>
    mextDeriv_mextDeriv hα.contMDiffFormOn isOpen_univ (by simp) (mem_univ x)
  simp_rw [← h.integral_eq _ hα.mextDeriv, h1, formInner_zero_left, formInner_zero_right]

theorem add (h : MHasWeakCodiff I O μ ω ζ) (h' : MHasWeakCodiff I O μ ω' ζ')
    (hμ : IsLocallyHaarOn I O μ) :
    MHasWeakCodiff I O μ (fun x => ω x + ω' x) fun x => ζ x + ζ' x := by
  refine ⟨h.isOpen, h.locMemLpFormOn.add h'.locMemLpFormOn,
    h.locMemLpFormOn_codiff.add h'.locMemLpFormOn_codiff, fun α hα => ?_⟩
  simp only [formInner_add_right]
  rw [integral_add (hα.mextDeriv.integrable_formInner h.locMemLpFormOn hμ ℝ)
      (hα.mextDeriv.integrable_formInner h'.locMemLpFormOn hμ ℝ),
    integral_add (hα.integrable_formInner h.locMemLpFormOn_codiff hμ ℝ)
      (hα.integrable_formInner h'.locMemLpFormOn_codiff hμ ℝ),
    h.integral_eq α hα, h'.integral_eq α hα]

/-- **The defining formula for the inner product of `F` over `𝕜`**, for example `𝕜 = ℂ`. -/
theorem integral_formInner_eq (h : MHasWeakCodiff I O μ ω ζ) (hμ : IsLocallyHaarOn I O μ)
    (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    {α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hα : IsTestForm I O α) :
    ∫ x, formInner 𝕜 (mextDeriv I α x) (ω x) ∂μ = ∫ x, formInner 𝕜 (α x) (ζ x) ∂μ := by
  -- the real parts, for all multiples of `α`
  have key : ∀ c : 𝕜, RCLike.re (starRingEnd 𝕜 c * ∫ x, formInner 𝕜 (mextDeriv I α x) (ω x) ∂μ) =
      RCLike.re (starRingEnd 𝕜 c * ∫ x, formInner 𝕜 (α x) (ζ x) ∂μ) := by
    intro c
    have h1 := h.integral_eq _ (hα.const_smul c)
    simp only [formInner_real_eq_re (𝕜 := 𝕜)] at h1
    rw [integral_re ((hα.const_smul c).mextDeriv.integrable_formInner h.locMemLpFormOn hμ 𝕜),
      integral_re ((hα.const_smul c).integrable_formInner h.locMemLpFormOn_codiff hμ 𝕜)] at h1
    rw [← integral_const_mul, ← integral_const_mul]
    refine Eq.trans ?_ (h1.trans ?_)
    · refine congrArg _ (integral_congr_ae (Eventually.of_forall fun x => ?_))
      dsimp only
      rw [mextDeriv_const_smul, formInner_smul_left]
    · simp only [formInner_smul_left]
  have h2 := key ((∫ x, formInner 𝕜 (mextDeriv I α x) (ω x) ∂μ) - ∫ x, formInner 𝕜 (α x) (ζ x) ∂μ)
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, RCLike.conj_mul, ← RCLike.ofReal_pow,
    RCLike.ofReal_re] at h2
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))

/-- Multiples with scalars in `𝕜`. -/
theorem const_smul (h : MHasWeakCodiff I O μ ω ζ) (hμ : IsLocallyHaarOn I O μ)
    {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (c : 𝕜) :
    MHasWeakCodiff I O μ (fun x => c • ω x) fun x => c • ζ x := by
  refine ⟨h.isOpen, h.locMemLpFormOn.const_smul c, h.locMemLpFormOn_codiff.const_smul c,
    fun α hα => ?_⟩
  have h1 := h.integral_formInner_eq hμ 𝕜 hα
  simp only [formInner_real_eq_re (𝕜 := 𝕜), formInner_smul_right]
  rw [integral_re ((hα.mextDeriv.integrable_formInner h.locMemLpFormOn hμ 𝕜).const_mul c),
    integral_re ((hα.integrable_formInner h.locMemLpFormOn_codiff hμ 𝕜).const_mul c),
    integral_const_mul, integral_const_mul, h1]

theorem neg (h : MHasWeakCodiff I O μ ω ζ) (hμ : IsLocallyHaarOn I O μ) :
    MHasWeakCodiff I O μ (fun x => -ω x) fun x => -ζ x := by
  simpa only [neg_smul, one_smul] using h.const_smul hμ (-1 : ℝ)

theorem sub (h : MHasWeakCodiff I O μ ω ζ) (h' : MHasWeakCodiff I O μ ω' ζ')
    (hμ : IsLocallyHaarOn I O μ) :
    MHasWeakCodiff I O μ (fun x => ω x - ω' x) fun x => ζ x - ζ' x := by
  simpa only [sub_eq_add_neg] using h.add (h'.neg hμ) hμ

end MHasWeakCodiff

/-! ### The fundamental lemma -/

variable [T2Space M]

/-- **The fundamental lemma.** A locally integrable form on `O` that is orthogonal to all smooth
forms with compact support in `O` is zero almost everywhere on `O`. -/
theorem LocMemLpFormOn.ae_eq_zero_of_forall_integral
    {ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hζ : LocMemLpFormOn I ζ 1 μ O)
    (hμ : IsLocallyHaarOn I O μ)
    (h : ∀ α, IsTestForm I O α → ∫ x, formInner ℝ (α x) (ζ x) ∂μ = 0) :
    ∀ᵐ x ∂μ, x ∈ O → ζ x = 0 := by
  have := FiniteDimensional.proper_real E
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := inferInstance
  -- it is enough to prove this near every point
  suffices hloc : ∀ x₀ ∈ O, ∃ N ∈ 𝓝 x₀, ∀ᵐ x ∂μ, x ∈ N → ζ x = 0 by
    rw [ae_iff]
    refine measure_null_of_locally_null _ fun x hx => ?_
    simp only [Classical.not_imp, mem_ofPred_eq] at hx
    obtain ⟨N, hN, h1⟩ := hloc x hx.1
    refine ⟨_, inter_mem_nhdsWithin _ hN, measure_mono_null (fun y hy => ?_) (ae_iff.1 h1)⟩
    simp only [Classical.not_imp, mem_ofPred_eq, mem_inter_iff] at hy ⊢
    exact ⟨hy.2, hy.1.2⟩
  -- the inner product with a test form is zero almost everywhere
  have key : ∀ α, IsTestForm I O α → ∀ᵐ x ∂μ, x ∈ O → formInner ℝ (α x) (ζ x) = 0 := by
    intro α hα
    refine hμ.isOpen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      ((hα.integrable_formInner hζ hμ ℝ).locallyIntegrable.locallyIntegrableOn _) fun g hg _ _ => ?_
    rw [← h _ (hα.smul hg)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact (formInner_smul_left (g x) (α x) (ζ x)).symm
  intro x₀ hx₀
  have hx₀e := mem_interiorChartAt_source (I := I) x₀
  have he := isSmoothChart_interiorChartAt (I := I) x₀
  set e := interiorChartAt I x₀
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_chartSet e hμ.isOpen).mem_nhds (mem_chartSet_of_mem hx₀e hx₀))
  let ψ : ContDiffBump (e x₀) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  -- constant forms in the chart, cut off
  have hβ : ∀ c : E [⋀^Fin n]→L[ℝ] F, IsTestForm I O (ofChart I e fun y => ψ y • c) := by
    intro c
    refine isTestForm_ofChart he (ψ.contDiff.smul contDiff_const) ψ.hasCompactSupport.smul_right ?_
    exact (tsupport_smul_subset_left _ _).trans (ψ.tsupport_eq.trans_subset hrO)
  -- the values of `ζ` in the chart are almost everywhere in a separable set
  let K := e.source ∩ e ⁻¹' Metric.closedBall (e x₀) r
  have hK : IsCompact K := e.isCompact_source_inter_preimage (isCompact_closedBall _ _)
    (hrO.trans (chartSet_subset_target e O))
  have hKO : K ⊆ O := source_inter_preimage_subset hrO
  obtain ⟨t, ⟨c, hc, htc⟩, ht⟩ :=
    ((hζ K hKO hK).aestronglyMeasurable e he).isSeparable_ae_range
  rw [Measure.restrict_restrict e.open_source.measurableSet,
    ae_restrict_iff' (e.open_source.measurableSet.inter hK.measurableSet)] at ht
  have h1 := (ae_ball_iff hc).2 fun a _ => key _ (hβ a)
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x₀) (r / 2),
    (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨hx₀e, Metric.mem_ball_self (half_pos hr)⟩, ?_⟩
  filter_upwards [ht, h1] with x hx1 hx2 hxN
  have hxK : x ∈ K := ⟨hxN.1, Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (half_le_self hr.le) hxN.2)⟩
  have hψ : ψ (e x) = 1 := ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hxN.2)
  let T : E [⋀^Fin n]→L[ℝ] F → TangentSpace I x [⋀^Fin n]→L[ℝ] F := fun a =>
    a.compContinuousLinearMap (he.mfderivEquiv hxN.1 : TangentSpace I x →L[ℝ] E)
  have hT : Continuous T := (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (he.mfderivEquiv hxN.1 : TangentSpace I x →L[ℝ] E)).continuous
  have h2 : ∀ a ∈ c, formInner ℝ (T a) (ζ x) = 0 := by
    intro a ha
    have h3 := hx2 a ha (hKO hxK)
    rw [ofChart_of_mem he _ hxN.1] at h3
    simpa only [hψ, one_smul] using h3
  have h3 : formInner ℝ (T (formInChart I e ζ (e x))) (ζ x) = 0 :=
    closure_minimal (t := {a | formInner ℝ (T a) (ζ x) = 0}) h2
      (isClosed_eq ((continuous_formInner_left (ζ x)).comp hT) continuous_const)
      (htc (hx1 ⟨hxN.1, hxK⟩))
  have h4 : T (formInChart I e ζ (e x)) = ζ x :=
    (ofChart_of_mem he _ hxN.1).symm.trans (ofChart_formInChart he ζ hxN.1)
  rw [h4, formInner_self] at h3
  exact formNorm_eq_zero_iff.1 (by simpa using h3)

namespace MHasWeakCodiff

variable {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
  {ζ ζ' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- Only the values almost everywhere on `O` matter. -/
theorem congr_ae (h : MHasWeakCodiff I O μ ω ζ) (h1 : ∀ᵐ x ∂μ, x ∈ O → ω x = ω' x)
    (h2 : ∀ᵐ x ∂μ, x ∈ O → ζ x = ζ' x) : MHasWeakCodiff I O μ ω' ζ' := by
  refine ⟨h.isOpen, h.locMemLpFormOn.congr_ae h1, h.locMemLpFormOn_codiff.congr_ae h2,
    fun α hα => ?_⟩
  refine Eq.trans (integral_congr_ae ?_) ((h.integral_eq α hα).trans (integral_congr_ae ?_))
  · filter_upwards [h1] with x hx
    by_cases hxO : x ∈ O
    · rw [hx hxO]
    · rw [eq_zero_of_notMem_formSupport fun h' => hxO (hα.mextDeriv.formSupport_subset h'),
        formInner_zero_left, formInner_zero_left]
  · filter_upwards [h2] with x hx
    by_cases hxO : x ∈ O
    · rw [hx hxO]
    · rw [eq_zero_of_notMem_formSupport fun h' => hxO (hα.formSupport_subset h'),
        formInner_zero_left, formInner_zero_left]

/-- **The weak codifferential is unique almost everywhere.** -/
theorem unique_ae (h : MHasWeakCodiff I O μ ω ζ) (h' : MHasWeakCodiff I O μ ω ζ')
    (hμ : IsLocallyHaarOn I O μ) : ∀ᵐ x ∂μ, x ∈ O → ζ x = ζ' x := by
  have h1 := h.sub h' hμ
  have h2 := h1.locMemLpFormOn_codiff.ae_eq_zero_of_forall_integral hμ fun α hα => by
    rw [← h1.integral_eq α hα]
    simp
  exact h2.mono fun x hx hxO => sub_eq_zero.1 (hx hxO)

/-- The weak codifferential vanishes where the form vanishes. -/
theorem ae_eq_zero_of_notMem (h : MHasWeakCodiff I O μ ω ζ) (hμ : IsLocallyHaarOn I O μ) {K : Set M}
    (hK : IsClosed K) (h0 : ∀ᵐ x ∂μ, x ∉ K → ω x = 0) : ∀ᵐ x ∂μ, x ∉ K → ζ x = 0 := by
  have hU : IsOpen (O \ K) := hμ.isOpen.sdiff hK
  have h1 : LocMemLpFormOn I ζ 1 (μ.restrict (O \ K)) (O \ K) := fun L hL hLc =>
    (h.locMemLpFormOn_codiff L (hL.trans sdiff_subset) hLc).mono_measure
      (Measure.restrict_mono_measure Measure.restrict_le_self _)
  have h2 := h1.ae_eq_zero_of_forall_integral (hμ.restrict hU sdiff_subset) fun α hα => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [eq_zero_of_notMem_formSupport fun h' => hx (hα.formSupport_subset h'),
        formInner_zero_left], ← h.integral_eq α (hα.mono sdiff_subset)]
    refine integral_eq_zero_of_ae (h0.mono fun x hx => ?_)
    dsimp only [Pi.zero_apply]
    by_cases hxK : x ∈ K
    · rw [eq_zero_of_notMem_formSupport fun h' => (hα.mextDeriv.formSupport_subset h').2 hxK,
        formInner_zero_left]
    · rw [hx hxK, formInner_zero_right]
  filter_upwards [(ae_restrict_iff' hU.measurableSet).1 h2,
    (ae_iff.2 hμ.measure_compl : ∀ᵐ x ∂μ, x ∈ O)] with x hx hxO hxK
    using hx ⟨hxO, hxK⟩ ⟨hxO, hxK⟩

/-- **The property is local.** -/
theorem of_locally (hμ : IsLocallyHaarOn I O μ)
    (h : ∀ x ∈ O, ∃ V, x ∈ V ∧ MHasWeakCodiff I V μ ω ζ) : MHasWeakCodiff I O μ ω ζ := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := inferInstance
  have h1 : ∀ x ∈ O, ∃ V, x ∈ V ∧ V ⊆ O ∧ MHasWeakCodiff I V μ ω ζ := fun x hx => by
    obtain ⟨V, hxV, hV⟩ := h x hx
    exact ⟨V ∩ O, ⟨hxV, hx⟩, inter_subset_right,
      hV.mono (hV.isOpen.inter hμ.isOpen) inter_subset_left⟩
  choose! V hxV hVO hV using h1
  have hω : LocMemLpFormOn I ω 1 μ O := .of_locally (fun x hx => ⟨V x,
    (hV x hx).isOpen.mem_nhds (hxV x hx), (hV x hx).locMemLpFormOn.mono inter_subset_left⟩)
    hμ.isOpen
  have hζ : LocMemLpFormOn I ζ 1 μ O := .of_locally (fun x hx => ⟨V x,
    (hV x hx).isOpen.mem_nhds (hxV x hx), (hV x hx).locMemLpFormOn_codiff.mono inter_subset_left⟩)
    hμ.isOpen
  refine ⟨hμ.isOpen, hω, hζ, fun α hα => ?_⟩
  obtain ⟨t, ψ, htK, h2, h3, h4, -, -, h5⟩ :=
    hα.hasCompactFormSupport.exists_smooth_partition_of_nhds (I := I) (W := V) fun x hx =>
      (hV x (hα.formSupport_subset hx)).isOpen.mem_nhds (hxV x (hα.formSupport_subset hx))
  -- the statement for each part of `α`
  have hψα : ∀ i : t, IsTestForm I (V i) fun x => ψ i x • α x := fun i =>
    ⟨(hα.smul (h2 i)).contMDiffFormOn, (hα.smul (h2 i)).hasCompactFormSupport,
      ((formSupport_subset_iff (isClosed_tsupport _)).2 fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]).trans (h4 i)⟩
  have hsum : ∀ s : Finset t, IsTestForm I O (fun x => ∑ i ∈ s, ψ i x • α x) ∧
      ∫ x, formInner ℝ (mextDeriv I (fun x => ∑ i ∈ s, ψ i x • α x) x) (ω x) ∂μ =
        ∫ x, formInner ℝ (∑ i ∈ s, ψ i x • α x) (ζ x) ∂μ := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using IsTestForm.zero, ?_⟩
      simp [mextDeriv_zero]
    | insert i s his ih =>
      simp only [Finset.sum_insert his]
      have hi := hα.smul (h2 i)
      refine ⟨hi.add ih.1, ?_⟩
      have h6 : ∀ x, mextDeriv I (fun x => ψ i x • α x + ∑ i ∈ s, ψ i x • α x) x =
          mextDeriv I (fun x => ψ i x • α x) x + mextDeriv I (fun x => ∑ i ∈ s, ψ i x • α x) x :=
        fun x => mextDeriv_add
          (hi.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x))
          (ih.1.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x))
      simp only [h6, formInner_add_left]
      rw [integral_add (hi.mextDeriv.integrable_formInner hω hμ ℝ)
          (ih.1.mextDeriv.integrable_formInner hω hμ ℝ),
        integral_add (hi.integrable_formInner hζ hμ ℝ) (ih.1.integrable_formInner hζ hμ ℝ), ih.2,
        (hV i (hα.formSupport_subset (htK i i.2))).integral_eq _ (hψα i)]
  have h7 : (fun x => ∑ i, ψ i x • α x) = α := by
    funext x
    by_cases hx : x ∈ formSupport α
    · rw [← Finset.sum_smul, h5.self_of_nhdsSet x hx, one_smul]
    · simp only [eq_zero_of_notMem_formSupport hx, smul_zero, Finset.sum_const_zero]
  have h8 := (hsum Finset.univ).2
  rw [h7] at h8
  refine h8.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  exact congrArg (fun a => formInner ℝ a (ζ x)) (congrFun h7 x)

/-! ### More test forms -/

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] in
/-- The integral of the inner product is continuous for convergence in `L²` of forms which vanish
outside one compact set. -/
private theorem tendsto_integral_formInner {m : ℕ} {L : Set M}
    {α : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F}
    {β ω : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F} (hα : ∀ k, MemLpForm I (α k) 2 μ)
    (hβ : MemLpForm I β 2 μ) (hω : MemLpForm I ω 2 (μ.restrict L)) (h1 : ∀ k, ∀ x ∉ L, α k x = 0)
    (h2 : ∀ᵐ x ∂μ, x ∉ L → β x = 0)
    (hlim : Tendsto (fun k => eLpNorm (fun x => formNorm (α k x - β x)) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, formInner ℝ (α k x) (ω x) ∂μ) atTop
      (𝓝 (∫ x, formInner ℝ (β x) (ω x) ∂μ)) := by
  have h3 : ∀ {γ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F} (hγ : MemLpForm I γ 2 μ),
      (∀ᵐ x ∂μ, x ∉ L → γ x = 0) →
        ∫ x, formInner ℝ (γ x) (ω x) ∂μ = inner ℝ (hγ.restrict L).toLp hω.toLp := by
    intro γ hγ h0
    rw [LpForm.inner_toLp]
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero (h0.mono fun x hx hxL => ?_)).symm
    rw [hx hxL, formInner_zero_left]
  rw [h3 hβ h2]
  simp only [fun k => h3 (hα k) (Eventually.of_forall (h1 k))]
  refine Tendsto.inner ((LpForm.tendsto_toLp_iff _ _).2 ?_) tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun k => eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **More test forms.** Let `ω` and its weak codifferential `ζ` be locally in `L²`. Then
`∫ ⟨dα, ω⟩ dμ = ∫ ⟨α, ζ⟩ dμ` for all `α` in `L²` which vanish outside a compact subset of `O` and
have a weak exterior derivative in `L²`. -/
theorem integral_eq_of_memLpForm [CompleteSpace F] (h : MHasWeakCodiff I O μ ω ζ)
    (hμ : IsLocallyHaarOn I O μ) (hω : LocMemLpFormOn I ω 2 μ O) (hζ : LocMemLpFormOn I ζ 2 μ O)
    {α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {β : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hαβ : MHasWeakExtDeriv I O α β)
    (hα : MemLpForm I α 2 μ) (hβ : MemLpForm I β 2 μ) {K : Set M} (hK : IsCompact K) (hKO : K ⊆ O)
    (h0 : ∀ᵐ x ∂μ, x ∉ K → α x = 0) :
    ∫ x, formInner ℝ (β x) (ω x) ∂μ = ∫ x, formInner ℝ (α x) (ζ x) ∂μ := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have h0' := hαβ.ae_eq_zero_of_notMem hμ hK.isClosed h0
  obtain ⟨V, hV, hKV, hVO, hVc⟩ := exists_open_between_and_isCompact_closure hK hμ.isOpen hKO
  obtain ⟨a, ha, h1, h2⟩ := (hαβ.mono (subset_closure.trans hVO) hV).exists_isTestForm_seq hμ
    (subset_closure.trans hVO) one_le_two ENNReal.ofNat_ne_top hK hKV h0 h0' hα hβ
  have haO : ∀ k, IsTestForm I O (a k) := fun k => (ha k).mono (subset_closure.trans hVO)
  have hz : ∀ {m : ℕ} {γ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F}, IsTestForm I V γ →
      ∀ x ∉ closure V, γ x = 0 := fun hγ x hx =>
    eq_zero_of_notMem_formSupport fun h' => hx (subset_closure (hγ.formSupport_subset h'))
  refine tendsto_nhds_unique (tendsto_integral_formInner
    (fun k => (haO k).mextDeriv.memLpForm hμ 2) hβ (hω _ hVO hVc) (fun k => hz (ha k).mextDeriv)
      (h0'.mono fun x hx hxV => hx fun hxK => hxV (subset_closure (hKV hxK))) h2) ?_
  simp only [fun k => h.integral_eq (a k) (haO k)]
  exact tendsto_integral_formInner (fun k => (haO k).memLpForm hμ 2) hα (hζ _ hVO hVc)
    (fun k => hz (ha k)) (h0.mono fun x hx hxV => hx fun hxK => hxV (subset_closure (hKV hxK))) h1

/-- **Product rule**: `δ(χ ω) = χ δω - ι_{∇χ} ω` for a locally Lipschitz function `χ` with gradient
`∇χ`, if `ω` and `δω` are locally in `L²`. -/
theorem lipschitz_smul [CompleteSpace F] (h : MHasWeakCodiff I O μ ω ζ) (hμ : IsLocallyHaarOn I O μ)
    (hω : LocMemLpFormOn I ω 2 μ O) (hζ : LocMemLpFormOn I ζ 2 μ O) {χ : M → ℝ}
    (hχ : MLocallyLipschitzOn I O χ) :
    MHasWeakCodiff I O μ (fun x => χ x • ω x)
      fun x => χ x • ζ x - (ω x).curryLeft (oneFormSharp (mvfderiv I χ x)) := by
  have h1 := h.locMemLpFormOn_codiff.smul hχ.continuousOn
  have h2 := h.locMemLpFormOn.curryLeft_mvfderiv hχ hμ.isOpen
  refine ⟨hμ.isOpen, h.locMemLpFormOn.smul hχ.continuousOn, h1.sub h2, fun α hα => ?_⟩
  have hα2 : LocMemLpFormOn I α 2 μ O := (hα.memLpForm hμ 2).locMemLpFormOn O
  have hdα2 : LocMemLpFormOn I (mextDeriv I α) 2 μ O :=
    (hα.mextDeriv.memLpForm hμ 2).locMemLpFormOn O
  have h3 : MHasWeakExtDeriv I O α (mextDeriv I α) := (MHasWeakExtDeriv.of_contMDiffFormOn
    isOpen_univ (hα.contMDiffFormOn.of_le (by simp))).mono (subset_univ O) hμ.isOpen
  have hα0 : ∀ x ∉ formSupport α, α x = 0 := fun x hx => eq_zero_of_notMem_formSupport hx
  have hdα0 : ∀ x ∉ formSupport α, mextDeriv I α x = 0 := fun x hx =>
    eq_zero_of_notMem_formSupport fun h' => hx (formSupport_mextDeriv_subset α h')
  -- `χ α` is an admissible test form
  have h4 := h.integral_eq_of_memLpForm hμ hω hζ (h3.lipschitz_smul hχ)
    ((hα2.smul hχ.continuousOn).memLpForm hα.hasCompactFormSupport hα.formSupport_subset
      (Eventually.of_forall fun x hx => by rw [hα0 x hx, smul_zero]))
    (((hα2.oneWedge_mvfderiv hχ hμ.isOpen).add (hdα2.smul hχ.continuousOn)).memLpForm
      hα.hasCompactFormSupport hα.formSupport_subset (Eventually.of_forall fun x hx => by
        rw [hα0 x hx, hdα0 x hx, smul_zero, ContinuousAlternatingMap.oneWedge_zero, add_zero]))
    hα.hasCompactFormSupport hα.formSupport_subset
    (Eventually.of_forall fun x hx => by rw [hα0 x hx, smul_zero])
  have h5 : ∀ {m : ℕ} (x : M) (r : ℝ) (a b : TangentSpace I x [⋀^Fin m]→L[ℝ] F),
      formInner ℝ (r • a) b = formInner ℝ a (r • b) := fun x r a b => by
    rw [formInner_smul_left, formInner_smul_right, conj_trivial]
  simp only [formInner_sub_right]
  rw [integral_sub (hα.integrable_formInner h1 hμ ℝ) (hα.integrable_formInner h2 hμ ℝ),
    eq_sub_iff_add_eq, ← integral_add (hα.mextDeriv.integrable_formInner
      (h.locMemLpFormOn.smul hχ.continuousOn) hμ ℝ) (hα.integrable_formInner h2 hμ ℝ)]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (h4.trans
    (integral_congr_ae (Eventually.of_forall fun x => h5 x _ _ _)))
  dsimp only
  rw [formInner_add_left, h5, add_comm,
    formInner_oneWedge fun w => (inner_oneFormSharp (mvfderiv I χ x) w).symm]

end MHasWeakCodiff

/-! ### The adjoint of the exterior derivative on `L²` -/

namespace LpForm

variable [CompleteSpace F] {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

variable (I F n μ O 𝕜) in
/-- **The codifferential on `L²(μ)`**: the adjoint of the maximal exterior derivative. The operator
has this meaning if `μ` is locally comparable with Haar measure on `O` (`IsLocallyHaarOn I O μ`,
assumed in all theorems): then `extDeriv` is densely defined and closed.

The operator depends on `μ`: for a volume with a weight it is the weighted codifferential. It also
depends on the behaviour at the boundary. If `O` is the interior of a compact manifold with smooth
boundary, the forms in the domain have no normal component on the boundary, so that
`LinearPMap.hodgeLaplacian` for `extDeriv` has the *absolute* boundary conditions, and for functions
the Neumann condition. The minimal operator `extDerivMin` instead of `extDeriv` gives the *relative*
ones, for functions the Dirichlet condition. If the metric is complete, the two operators agree
(`LpForm.extDerivMin_eq_extDeriv`). -/
noncomputable def codiff : LpForm I F (n + 1) 2 μ →ₗ.[𝕜] LpForm I F n 2 μ :=
  (extDeriv I F n 2 μ O 𝕜)†

/-- `⟪δv, u⟫ = ⟪v, du⟫`. -/
theorem inner_codiff_left (hμ : IsLocallyHaarOn I O μ) (v : (codiff I F n μ O 𝕜).domain)
    (u : (extDeriv I F n 2 μ O 𝕜).domain) :
    inner 𝕜 (codiff I F n μ O 𝕜 v) (u : LpForm I F n 2 μ) =
      inner 𝕜 (v : LpForm I F (n + 1) 2 μ) (extDeriv I F n 2 μ O 𝕜 u) := by
  have h := LinearPMap.adjoint_isFormalAdjoint (T := extDeriv I F n 2 μ O 𝕜)
    (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)
  exact h v u

/-- **The codifferential is a closed operator.** -/
theorem isClosed_codiff (hμ : IsLocallyHaarOn I O μ) : (codiff I F n μ O 𝕜).IsClosed :=
  LinearPMap.adjoint_isClosed (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)

/-- **The codifferential is densely defined.** -/
theorem dense_domain_codiff (hμ : IsLocallyHaarOn I O μ) :
    Dense ((codiff I F n μ O 𝕜).domain : Set (LpForm I F (n + 1) 2 μ)) :=
  LinearPMap.adjoint_dense (isClosed_extDeriv hμ).isClosable
    (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)

/-- **The adjoint of the codifferential is the exterior derivative.** -/
theorem adjoint_codiff (hμ : IsLocallyHaarOn I O μ) :
    (codiff I F n μ O 𝕜)† = extDeriv I F n 2 μ O 𝕜 :=
  LinearPMap.IsClosed.adjoint_adjoint (isClosed_extDeriv hμ)
    (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)

/-- **`δ ∘ δ = 0`.** -/
theorem codiff_mem_ker_codiff (hμ : IsLocallyHaarOn I O μ)
    (v : (codiff I F (n + 1) μ O 𝕜).domain) :
    codiff I F (n + 1) μ O 𝕜 v ∈ (codiff I F n μ O 𝕜).ker := by
  have h := LinearPMap.mem_ker_adjoint_iff (T := extDeriv I F n 2 μ O 𝕜)
    (y := codiff I F (n + 1) μ O 𝕜 v) (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)
  refine h.2 fun u => ?_
  obtain ⟨w, hw, hw0⟩ := LinearPMap.mem_ker_iff.1 (extDeriv_mem_ker_extDeriv (𝕜 := 𝕜) hμ u)
  have h1 := inner_codiff_left hμ v w
  rw [hw0, inner_zero_right, ← hw] at h1
  exact h1

/-- **The adjoint of the minimal exterior derivative is the weak codifferential**, with the domain
of all forms in `L²` which have a weak codifferential in `L²`. -/
theorem mem_graph_adjoint_extDerivMin_iff (hμ : IsLocallyHaarOn I O μ)
    {v : LpForm I F (n + 1) 2 μ} {w : LpForm I F n 2 μ} :
    (v, w) ∈ (extDerivMin I F n 2 μ O 𝕜)†.graph ↔ MHasWeakCodiff I O μ v w := by
  have hv : LocMemLpFormOn I v 1 μ O := (v.memLpForm.locMemLpFormOn O).mono_exponent hμ one_le_two
  have hw : LocMemLpFormOn I w 1 μ O := (w.memLpForm.locMemLpFormOn O).mono_exponent hμ one_le_two
  have hd := dense_domain_extDerivMin (𝕜 := 𝕜) (F := F) (n := n) hμ (p := 2) ENNReal.ofNat_ne_top
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd, Submodule.mem_adjoint_iff]
  constructor
  · intro h
    refine ⟨hμ.isOpen, hv, hw, fun α hα => ?_⟩
    have h1 : ((hα.memLpForm hμ 2).toLp, (hα.mextDeriv.memLpForm hμ 2).toLp) ∈
        (extDerivMin I F n 2 μ O 𝕜).graph := by
      rw [graph_extDerivMin hμ]
      exact Submodule.le_topologicalClosure _ (toLp_mem_testGraph hμ hα)
    have h2 := sub_eq_zero.1 (h _ _ h1)
    rw [← toLp_coeFn v, ← toLp_coeFn w, inner_toLp, inner_toLp] at h2
    simp only [formInner_real_eq_re (𝕜 := 𝕜)]
    rw [integral_re (hα.mextDeriv.integrable_formInner hv hμ 𝕜),
      integral_re (hα.integrable_formInner hw hμ 𝕜), h2]
  · intro h a b hab
    rw [graph_extDerivMin hμ] at hab
    have h1 : IsClosed {z : LpForm I F n 2 μ × LpForm I F (n + 1) 2 μ |
        inner 𝕜 z.2 v - inner 𝕜 z.1 w = 0} := isClosed_eq
      ((continuous_snd.inner continuous_const).sub (continuous_fst.inner continuous_const))
      continuous_const
    refine closure_minimal ?_ h1 hab
    rintro ⟨a, b⟩ ⟨α, hα, h2, h3⟩
    have h4 : a = (hα.memLpForm hμ 2).toLp :=
      ((toLp_eq_iff _).2 (h2.mono fun x hx => hx.symm)).symm
    have h5 : b = (hα.mextDeriv.memLpForm hμ 2).toLp :=
      ((toLp_eq_iff _).2 (h3.mono fun x hx => hx.symm)).symm
    refine sub_eq_zero.2 ?_
    dsimp only
    rw [h4, h5, ← toLp_coeFn v, ← toLp_coeFn w, inner_toLp, inner_toLp]
    exact h.integral_formInner_eq hμ 𝕜 hα

/-- **The codifferential is a weak codifferential.** -/
theorem mhasWeakCodiff_codiff (hμ : IsLocallyHaarOn I O μ) (v : (codiff I F n μ O 𝕜).domain) :
    MHasWeakCodiff I O μ (v : LpForm I F (n + 1) 2 μ) (codiff I F n μ O 𝕜 v) := by
  have h := LinearPMap.adjoint_mono (dense_domain_extDerivMin (𝕜 := 𝕜) (F := F) (n := n) (p := 2)
    hμ ENNReal.ofNat_ne_top) (extDerivMin_le_extDeriv hμ)
  have h1 := LinearPMap.mem_graph (codiff I F n μ O 𝕜) v
  exact (mem_graph_adjoint_extDerivMin_iff (𝕜 := 𝕜) hμ).1 (LinearPMap.le_graph_of_le h h1)

/-- The values of the closed operator `δ`, by its graph. -/
theorem mhasWeakCodiff_of_mem_graph (hμ : IsLocallyHaarOn I O μ) {v : LpForm I F (n + 1) 2 μ}
    {w : LpForm I F n 2 μ} (h : (v, w) ∈ (codiff I F n μ O 𝕜).graph) :
    MHasWeakCodiff I O μ v w := by
  obtain ⟨y, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 h
  exact mhasWeakCodiff_codiff hμ y

/-- The codifferential is given by the weak codifferential. -/
theorem codiff_eq_of_mhasWeakCodiff (hμ : IsLocallyHaarOn I O μ) (v : (codiff I F n μ O 𝕜).domain)
    {w : LpForm I F n 2 μ} (h : MHasWeakCodiff I O μ (v : LpForm I F (n + 1) 2 μ) w) :
    codiff I F n μ O 𝕜 v = w := LpForm.ext <| by
  filter_upwards [(mhasWeakCodiff_codiff hμ v).unique_ae h hμ, ae_iff.2 hμ.measure_compl]
    with x hx hxO using hx hxO

/-! ### The Laplacian -/

/-- **The Hodge Laplacian** `d δ + δ d` on forms of degree `n + 1` in `L²(μ)` is self-adjoint. Its
domain consists of all `u` in the domains of `d` and `δ` with `du` in the domain of `δ` and `δu` in
the domain of `d`: `LpForm.mem_graph_hodgeLaplacian_iff`. For `d` the maximal operator is taken; no
completeness of the metric is assumed. -/
theorem isSelfAdjoint_hodgeLaplacian (hμ : IsLocallyHaarOn I O μ) :
    IsSelfAdjoint (LinearPMap.hodgeLaplacian (extDeriv I F n 2 μ O 𝕜)
      (extDeriv I F (n + 1) 2 μ O 𝕜)) :=
  LinearPMap.isSelfAdjoint_hodgeLaplacian (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)
    (isClosed_extDeriv hμ).isClosable (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)
    (isClosed_extDeriv hμ) (extDeriv_mem_ker_extDeriv hμ)

/-- **The domain of the Hodge Laplacian and its values.** The equation `(d δ + δ d) u = z` holds if
and only if `u` has the weak exterior derivative `v` and the codifferential `w` in `L²(μ)`, `v` has
the codifferential `z₁` and `w` has the weak exterior derivative `z₂` in `L²(μ)`, and
`z = z₁ + z₂`. -/
theorem mem_graph_hodgeLaplacian_iff (hμ : IsLocallyHaarOn I O μ) {u z : LpForm I F (n + 1) 2 μ} :
    (u, z) ∈ (LinearPMap.hodgeLaplacian (extDeriv I F n 2 μ O 𝕜)
      (extDeriv I F (n + 1) 2 μ O 𝕜)).graph ↔
      ∃ (v : LpForm I F (n + 2) 2 μ) (w : LpForm I F n 2 μ) (z₁ z₂ : LpForm I F (n + 1) 2 μ),
        MHasWeakExtDeriv I O u v ∧ (u, w) ∈ (codiff I F n μ O 𝕜).graph ∧
        (v, z₁) ∈ (codiff I F (n + 1) μ O 𝕜).graph ∧ MHasWeakExtDeriv I O w z₂ ∧ z = z₁ + z₂ := by
  have h := LinearPMap.mem_graph_hodgeLaplacian_iff (A := extDeriv I F n 2 μ O 𝕜)
    (B := extDeriv I F (n + 1) 2 μ O 𝕜) (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)
    (isClosed_extDeriv hμ) (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)
    (isClosed_extDeriv hμ) (extDeriv_mem_ker_extDeriv hμ) (x := u) (z := z)
  simp only [mem_graph_extDeriv_iff hμ] at h
  exact h

/-- The kernel of the Hodge Laplacian consists of the forms `u` with `du = 0` and `δu = 0`. -/
theorem ker_hodgeLaplacian (hμ : IsLocallyHaarOn I O μ) :
    (LinearPMap.hodgeLaplacian (extDeriv I F n 2 μ O 𝕜) (extDeriv I F (n + 1) 2 μ O 𝕜)).ker =
      (extDeriv I F (n + 1) 2 μ O 𝕜).ker ⊓ (codiff I F n μ O 𝕜).ker :=
  LinearPMap.ker_hodgeLaplacian (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)
    (isClosed_extDeriv hμ).isClosable (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)
    (isClosed_extDeriv hμ) (extDeriv_mem_ker_extDeriv hμ)

/-- **The operator `δ d`** is self-adjoint. In degree `0` it is the Laplacian on functions. -/
theorem isSelfAdjoint_adjointCompSelf_extDeriv (hμ : IsLocallyHaarOn I O μ) :
    IsSelfAdjoint (extDeriv I F n 2 μ O 𝕜).adjointCompSelf :=
  LinearPMap.isSelfAdjoint_adjointCompSelf (isClosed_extDeriv hμ)
    (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)

end LpForm
