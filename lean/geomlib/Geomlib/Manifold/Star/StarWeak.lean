/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Pairing
import Geomlib.Manifold.Star.ChartPairing
import Geomlib.Manifold.L2.Codiff

/-!
# The codifferential is `± * d *`

Let `M` be a Riemannian manifold of dimension `d` with a continuous metric, `O` an open subset with
an orientation, and `δ` the weak codifferential for the Riemannian volume, `MHasWeakCodiff`.

## Main statements

* `mhasWeakCodiff_formStar_iff`: for `v` of degree `k` and `η` of degree `k + 1`,
  `δ(*v) = (-1)^(k + 1) *η` if and only if `dv = η`, both in the weak sense.
* `MHasWeakExtDeriv.codiff_formStar`: the direction from `d` to `δ`.
* `mhasWeakCodiff_iff`: for `ω` of degree `n + 1`, `δω = ζ` if and only if
  `d(*ω) = (-1)^(n + 1) *ζ`.
* `MHasWeakCodiff.of_locally_of_subset`: the weak codifferential is local.

For smooth forms see `Geomlib.Manifold.Star.SmoothCodiff`.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*.
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ENNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] {k l n : ℕ} {O U : Set M}
  {e : OpenPartialHomeomorph M E}

omit [FiniteDimensional ℝ E] in
/-- The expression of a test form in a chart that contains its support, extended by zero, is smooth
with compact support. -/
theorem IsTestForm.indicator_formInChart [NormedSpace ℝ F]
    {α : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F}
    (hα : IsTestForm I U α) (he : IsSmoothChart I e) (hU : U ⊆ e.source) :
    ContDiff ℝ ∞ (e.target.indicator (formInChart I e α)) ∧
      HasCompactSupport (e.target.indicator (formInChart I e α)) ∧
        tsupport (e.target.indicator (formInChart I e α)) ⊆ chartSet e U := by
  set a := e.target.indicator (formInChart I e α)
  have hS : formSupport α ⊆ e.source := hα.formSupport_subset.trans hU
  have hK : IsCompact (e '' formSupport α) :=
    IsCompact.image_of_continuousOn hα.hasCompactFormSupport (e.continuousOn.mono hS)
  have h0 : ∀ y ∉ e '' formSupport α, a y = 0 := fun y hy => by
    by_cases hye : y ∈ e.target
    · refine (indicator_of_mem hye _).trans ((formInChart_eq_zero_iff he hye).2 ?_)
      exact eq_zero_of_notMem_formSupport fun h => hy ⟨_, h, e.right_inv hye⟩
    · exact indicator_of_notMem hye _
  have hsub : tsupport a ⊆ e '' formSupport α :=
    closure_minimal (fun y hy => by_contra fun h => hy (h0 y h)) hK.isClosed
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, hK.of_isClosed_subset (isClosed_tsupport a) hsub,
    hsub.trans ?_⟩
  · by_cases hy : y ∈ e.target
    · have h1 : ContDiffAt ℝ ∞ (formInChart I e α) y :=
        (hα.contMDiffFormOn e he).contDiffAt
          ((isOpen_chartSet e isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hy] with z hz using indicator_of_mem hz _
    · have h1 : y ∉ e '' formSupport α := fun h =>
        hy ((image_subset_iff.2 fun x hx => e.map_source (hS hx)) h)
      refine (contDiffAt_const (c := (0 : E [⋀^Fin l]→L[ℝ] F))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h1] with z hz using h0 z hz
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_chartSet_of_mem (hS hx) (hα.formSupport_subset hx)

variable [InnerProductSpace ℝ F] [CompleteSpace F]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {v : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F}
  {η : ∀ x : M, TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] F}

/-! ### Restriction to open sets -/

section restrict

omit [CompleteSpace F]

variable {μ : Measure M} {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
  {ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- Only the restriction of the measure to `O` matters. -/
theorem mhasWeakCodiff_restrict_iff :
    MHasWeakCodiff I O (μ.restrict O) ω ζ ↔ MHasWeakCodiff I O μ ω ζ := by
  have h1 : ∀ K ⊆ O, IsCompact K → (μ.restrict O).restrict K = μ.restrict K := fun K hK hKc => by
    rw [Measure.restrict_restrict hKc.measurableSet, inter_eq_left.2 hK]
  have h2 : ∀ {m : ℕ} {β : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F},
      LocMemLpFormOn I β 1 (μ.restrict O) O ↔ LocMemLpFormOn I β 1 μ O := fun {m β} =>
    forall₃_congr fun K hK hKc => by rw [h1 K hK hKc]
  have h3 : ∀ {m : ℕ} {α : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F}, IsTestForm I O α →
      ∀ β : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F,
        ∫ x in O, formInner ℝ (α x) (β x) ∂μ = ∫ x, formInner ℝ (α x) (β x) ∂μ := fun hα β =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [eq_zero_of_notMem_formSupport fun h => hx (hα.formSupport_subset h),
        formInner_zero_left]
  constructor
  · exact fun h => ⟨h.isOpen, h2.1 h.locMemLpFormOn, h2.1 h.locMemLpFormOn_codiff, fun α hα =>
      (h3 hα.mextDeriv ω).symm.trans ((h.integral_eq α hα).trans (h3 hα ζ))⟩
  · exact fun h => ⟨h.isOpen, h2.2 h.locMemLpFormOn, h2.2 h.locMemLpFormOn_codiff, fun α hα =>
      (h3 hα.mextDeriv ω).trans ((h.integral_eq α hα).trans (h3 hα ζ).symm)⟩

/-- **The property is local**, for an open subset `O` of the set `U` on which the measure is locally
comparable with Haar measure. -/
theorem MHasWeakCodiff.of_locally_of_subset (hμ : IsLocallyHaarOn I U μ) (hO : IsOpen O)
    (hOU : O ⊆ U) (h : ∀ x ∈ O, ∃ V, x ∈ V ∧ MHasWeakCodiff I V μ ω ζ) :
    MHasWeakCodiff I O μ ω ζ := by
  refine mhasWeakCodiff_restrict_iff.1 (.of_locally (hμ.restrict hO hOU) fun x hx => ?_)
  obtain ⟨V, hxV, hV⟩ := h x hx
  have h1 := mhasWeakCodiff_restrict_iff.2 (hV.mono (hV.isOpen.inter hO) inter_subset_left)
  refine ⟨V ∩ O, ⟨hxV, hx⟩, mhasWeakCodiff_restrict_iff.1 ?_⟩
  rwa [Measure.restrict_restrict (hV.isOpen.inter hO).measurableSet,
    inter_eq_left.2 inter_subset_right]

end restrict

/-! ### The theorem in one chart -/

omit [CompleteSpace F] [T2Space M] in
/-- Local integrability in a chart. -/
private theorem locallyIntegrableOn_formInChart {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : LocMemLpFormOn I ω 1 (riemannianVolume I M) U) (hU : IsOpen U) (he : IsSmoothChart I e)
    (ν : Measure E) [ν.IsAddHaarMeasure] :
    LocallyIntegrableOn (formInChart I e ω) (chartSet e U) ν := by
  have h1 : LocMemLpFormOn I ω 1 ((riemannianVolume I M).restrict U) U := fun K hK hKc =>
    (h K hK hKc).mono_measure (Measure.restrict_mono_measure Measure.restrict_le_self _)
  have h2 := h1.locallyIntegrableOn_formInChart le_rfl
    (isLocallyHaarOn_riemannianVolume.restrict hU (subset_univ U)) he
  have h3 : ν = (Measure.addHaarScalarFactor ν Measure.addHaar : NNReal) • Measure.addHaar :=
    Measure.isAddLeftInvariant_eq_smul ν Measure.addHaar
  intro x hx
  obtain ⟨t, ht, hi⟩ := h2 x hx
  refine ⟨t, ht, ?_⟩
  rw [h3, IntegrableOn, Measure.restrict_smul]
  exact Integrable.smul_measure hi ENNReal.coe_ne_top

/-- The statement in one chart, on an open set where the orientation has the constant sign `s`. -/
private theorem mhasWeakCodiff_formStar_iff_inChart (he : IsSmoothChart I e) {s : ℝ}
    (hsq : s = 1 ∨ s = -1) (hW : U ⊆ e.source) (hUo : IsOpen U)
    (hs : ∀ x ∈ U, formInChart I e (riemannianVolumeForm o) (e x) =
      (s * chartDensity I e (e x)) • basisDet E) (ho : IsOrientationOn I o U)
    (hv : LocMemLpFormOn I v 1 (riemannianVolume I M) U)
    (hη : LocMemLpFormOn I η 1 (riemannianVolume I M) U) (hd : l + 1 + k = finrank ℝ E)
    (hd' : l + (k + 1) = finrank ℝ E) :
    MHasWeakCodiff I U (riemannianVolume I M) (formStar o hd v)
      (fun x => (-1 : ℝ) ^ (k + 1) • formStar o hd' η x) ↔
        HasWeakExtDeriv (chartSet e U) (formInChart I e v) (formInChart I e η)
          (finBasis ℝ E).addHaar := by
  have hs0 : s ≠ 0 := by rcases hsq with rfl | rfl <;> norm_num
  -- the two sides of the formula for the codifferential
  have e1 : ∀ α, IsTestForm I U α →
      ∫ x, formInner ℝ (mextDeriv I α x) (formStar o hd v x) ∂riemannianVolume I M =
        s * ∫ y in e.target, starPairing F hd (extDeriv (formInChart I e α) y)
          (formInChart I e v y) ∂(finBasis ℝ E).addHaar := fun α hα => by
    rw [integral_formInner_formStar he hsq hW hs hd fun x hx =>
      eq_zero_of_notMem_formSupport fun h => hx (hα.mextDeriv.formSupport_subset h)]
    refine congrArg (s * ·) (setIntegral_congr_fun e.open_target.measurableSet fun y hy => ?_)
    rw [formInChart_mextDeriv he α hy]
  have e2 : ∀ α, IsTestForm I U α →
      ∫ x, formInner ℝ (α x) ((-1 : ℝ) ^ (k + 1) • formStar o hd' η x) ∂riemannianVolume I M =
        (-1 : ℝ) ^ (k + 1) * (s * ∫ y in e.target, starPairing F hd' (formInChart I e α y)
          (formInChart I e η y) ∂(finBasis ℝ E).addHaar) := fun α hα => by
    simp only [formInner_smul_right]
    rw [integral_const_mul, integral_formInner_formStar he hsq hW hs hd' fun x hx =>
      eq_zero_of_notMem_formSupport fun h => hx (hα.formSupport_subset h)]
  constructor
  · intro h
    have hvi := locallyIntegrableOn_formInChart hv hUo he (finBasis ℝ E).addHaar
    have hηi := locallyIntegrableOn_formInChart hη hUo he (finBasis ℝ E).addHaar
    refine ⟨isOpen_chartSet e hUo, hvi, hηi, fun φ hφ => ?_⟩
    have hφt : ∀ y ∉ e.target, y ∉ tsupport φ := fun y hy h => hy (hφ.tsupport_subset h).1
    have i1 := HasWeakExtDeriv.integrable_smul hηi hφ
    have i2 := HasWeakExtDeriv.integrable_oneWedge hvi hφ
    refine eq_neg_of_add_eq_zero_left (eq_zero_of_forall_starPairing hd' fun a => ?_)
    -- the test form is `φ • a` in the chart
    have hc : HasCompactSupport fun y => φ y • a := hφ.hasCompactSupport.smul_right
    have hφa : tsupport (fun y => φ y • a) ⊆ chartSet e U :=
      (tsupport_smul_subset_left φ _).trans hφ.tsupport_subset
    have hα : IsTestForm I U (ofChart I e fun y => φ y • a) :=
      isTestForm_ofChart he (hφ.contDiff.smul contDiff_const) hc hφa
    have h1 := h.integral_eq _ hα
    have h2 : ∀ y ∈ e.target, formInChart I e (ofChart I e fun y => φ y • a) y = φ y • a :=
      fun y hy => formInChart_ofChart he _ hy
    have h3 : ∀ y ∈ e.target, extDeriv (formInChart I e (ofChart I e fun y => φ y • a)) y =
        oneWedge (fderiv ℝ φ y) a := fun y hy => by
      have h4 : formInChart I e (ofChart I e fun y => φ y • a) =ᶠ[𝓝 y] fun y => φ y • a := by
        filter_upwards [e.open_target.mem_nhds hy] with z hz using h2 z hz
      rw [h4.extDeriv_eq, extDeriv_smul_of_differentiableAt
        (hφ.contDiff.differentiable (by simp) y) (differentiableAt_const a)]
      have h5 : extDeriv (fun _ : E => a) y = 0 := by
        rw [extDeriv, fderiv_fun_const]
        exact _root_.map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F)
      rw [h5, smul_zero, add_zero]
    have j1 : ∫ y in e.target, starPairing F hd (extDeriv (formInChart I e
        (ofChart I e fun y => φ y • a)) y) (formInChart I e v y) ∂(finBasis ℝ E).addHaar =
          (-1 : ℝ) ^ k * starPairing F hd' a
            (∫ y, oneWedge (fderiv ℝ φ y) (formInChart I e v y) ∂(finBasis ℝ E).addHaar) := by
      rw [← ContinuousLinearMap.integral_comp_comm _ i2, ← integral_const_mul]
      refine Eq.trans (setIntegral_congr_fun e.open_target.measurableSet fun y hy => ?_)
        (setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target) fun y hy => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hφt y hy (tsupport_fderiv_subset ℝ h),
            ContinuousAlternatingMap.zero_oneWedge, _root_.map_zero, mul_zero])
      rw [h3 y hy, starPairing_oneWedge hd hd', smul_eq_mul]
    have j2 : ∫ y in e.target, starPairing F hd' (formInChart I e
        (ofChart I e fun y => φ y • a) y) (formInChart I e η y) ∂(finBasis ℝ E).addHaar =
          starPairing F hd' a (∫ y, φ y • formInChart I e η y ∂(finBasis ℝ E).addHaar) := by
      rw [← ContinuousLinearMap.integral_comp_comm _ i1]
      refine Eq.trans (setIntegral_congr_fun e.open_target.measurableSet fun y hy => ?_)
        (setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target) fun y hy => by
          rw [image_eq_zero_of_notMem_tsupport (hφt y hy), zero_smul, _root_.map_zero])
      rw [h2 y hy, _root_.map_smul, _root_.map_smul, _root_.smul_apply]
    rw [e1 _ hα, e2 _ hα, j1, j2] at h1
    rw [_root_.map_add]
    have h6 : s * (-1 : ℝ) ^ k * (starPairing F hd' a (∫ y, φ y • formInChart I e η y
        ∂(finBasis ℝ E).addHaar) + starPairing F hd' a (∫ y, oneWedge (fderiv ℝ φ y)
          (formInChart I e v y) ∂(finBasis ℝ E).addHaar)) = 0 := by
      rw [pow_succ] at h1
      linear_combination h1
    exact (mul_eq_zero.1 h6).resolve_left (mul_ne_zero hs0 (pow_ne_zero _ (by norm_num)))
  · intro h
    refine ⟨hUo, hv.formStar ho hd, (hη.formStar ho hd').const_smul _, fun α hα => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hα.indicator_formInChart he hW
    set a := e.target.indicator (formInChart I e α)
    have h4 := h.integral_bilin_extDeriv (starPairing_oneWedge (F := F) hd hd')
      (h1.of_le (by simp)) h2 h3
    have h5 : ∀ y ∉ e.target, y ∉ tsupport a := fun y hy h => hy (h3 h).1
    have h6 : ∀ y ∈ e.target, a =ᶠ[𝓝 y] formInChart I e α := fun y hy => by
      filter_upwards [e.open_target.mem_nhds hy] with z hz using indicator_of_mem hz _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target) fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport fun h => h5 y hy (tsupport_extDeriv_subset a h),
          _root_.map_zero, _root_.zero_apply],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target) (f := fun y =>
          starPairing F hd' (a y) (formInChart I e η y)) fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (h5 y hy), _root_.map_zero, _root_.zero_apply]] at h4
    have j1 : ∫ y in e.target, starPairing F hd (extDeriv (formInChart I e α) y)
        (formInChart I e v y) ∂(finBasis ℝ E).addHaar = ∫ y in e.target,
          starPairing F hd (extDeriv a y) (formInChart I e v y) ∂(finBasis ℝ E).addHaar :=
      setIntegral_congr_fun e.open_target.measurableSet fun y hy => by
        rw [(h6 y hy).extDeriv_eq]
    have j2 : ∫ y in e.target, starPairing F hd' (formInChart I e α y)
        (formInChart I e η y) ∂(finBasis ℝ E).addHaar = ∫ y in e.target,
          starPairing F hd' (a y) (formInChart I e η y) ∂(finBasis ℝ E).addHaar :=
      setIntegral_congr_fun e.open_target.measurableSet fun y hy => by
        rw [(h6 y hy).eq_of_nhds]
    rw [e1 α hα, e2 α hα, j1, j2, h4, smul_eq_mul, pow_succ]
    ring

/-! ### The theorem -/

/-- **`δ(*v) = (-1)^(k + 1) *η` if and only if `dv = η`**, both in the weak sense, for locally
integrable forms. The metric need only be continuous. -/
theorem mhasWeakCodiff_formStar_iff (ho : IsOrientationOn I o O)
    (hv : LocMemLpFormOn I v 1 (riemannianVolume I M) O)
    (hη : LocMemLpFormOn I η 1 (riemannianVolume I M) O) (hd : l + 1 + k = finrank ℝ E) :
    MHasWeakCodiff I O (riemannianVolume I M) (formStar o hd v)
      (fun x => (-1 : ℝ) ^ (k + 1) • formStar o (by omega) η x) ↔ MHasWeakExtDeriv I O v η := by
  have hd' : l + (k + 1) = finrank ℝ E := by omega
  have key : ∀ x ∈ O, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ O ∧
      (MHasWeakCodiff I W (riemannianVolume I M) (formStar o hd v)
        (fun x => (-1 : ℝ) ^ (k + 1) • formStar o hd' η x) ↔
          HasWeakExtDeriv (chartSet (interiorChartAt I x) W) (formInChart I (interiorChartAt I x) v)
            (formInChart I (interiorChartAt I x) η) (finBasis ℝ E).addHaar) := fun x hx => by
    have he := isSmoothChart_interiorChartAt (I := I) x
    obtain ⟨s, W, hs, hW, hxW, hWO, hWs⟩ :=
      ho.exists_sign he hx (mem_interiorChartAt_source (I := I) x)
    have h1 : W ⊆ O := hWO.trans inter_subset_left
    exact ⟨W, hW, hxW, h1, mhasWeakCodiff_formStar_iff_inChart he hs
      (hWO.trans inter_subset_right) hW hWs (ho.mono h1 hW) (hv.mono h1) (hη.mono h1) hd hd'⟩
  constructor
  · refine fun h => .of_charts ho.isOpen fun x hx => ?_
    obtain ⟨W, hW, hxW, hWO, h1⟩ := key x hx
    exact ⟨_, isSmoothChart_interiorChartAt x, mem_interiorChartAt_source x, W, hW, hxW,
      (h1.1 (h.mono hW hWO)).change_haar _⟩
  · refine fun h => .of_locally_of_subset isLocallyHaarOn_riemannianVolume ho.isOpen
      (subset_univ O) fun x hx => ?_
    obtain ⟨W, hW, hxW, hWO, h1⟩ := key x hx
    exact ⟨W, hxW, h1.2 (((h.mono hWO hW).inChart _
      (isSmoothChart_interiorChartAt x)).change_haar _)⟩

/-- **`δ(*v) = (-1)^(k + 1) *dv`**, both derivatives in the weak sense. -/
theorem MHasWeakExtDeriv.codiff_formStar (h : MHasWeakExtDeriv I O v η)
    (ho : IsOrientationOn I o O) (hv : LocMemLpFormOn I v 1 (riemannianVolume I M) O)
    (hη : LocMemLpFormOn I η 1 (riemannianVolume I M) O) (hd : l + 1 + k = finrank ℝ E) :
    MHasWeakCodiff I O (riemannianVolume I M) (formStar o hd v)
      fun x => (-1 : ℝ) ^ (k + 1) • formStar o (by omega) η x :=
  (mhasWeakCodiff_formStar_iff ho hv hη hd).2 h

/-- **`δω = ζ` if and only if `d(*ω) = (-1)^(n + 1) *ζ`**, for `ω` of degree `n + 1`, both in the
weak sense. With `** = ± 1` this is `δ = (-1)^(n * k + 1) * d *`, where `k = dim M - n - 1`. -/
theorem mhasWeakCodiff_iff {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    {ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (ho : IsOrientationOn I o O)
    (hω : LocMemLpFormOn I ω 1 (riemannianVolume I M) O)
    (hζ : LocMemLpFormOn I ζ 1 (riemannianVolume I M) O) (hd : k + (n + 1) = finrank ℝ E) :
    MHasWeakCodiff I O (riemannianVolume I M) ω ζ ↔ MHasWeakExtDeriv I O (formStar o hd ω)
      fun x => (-1 : ℝ) ^ (n + 1) • formStar o (by omega) ζ x := by
  have hd' : k + 1 + n = finrank ℝ E := by omega
  have hd1 : n + 1 + k = finrank ℝ E := (add_comm _ _).trans hd
  have hd2 : n + (k + 1) = finrank ℝ E := (add_comm _ _).trans hd'
  rw [← mhasWeakCodiff_formStar_iff ho (hω.formStar ho hd)
    ((hζ.formStar ho hd').const_smul _) hd1]
  -- both forms are multiplied by the same sign
  have hsign : (-1 : ℝ) ^ ((n + 1) * k) * (-1 : ℝ) ^ ((n + 1) * k) = 1 := by
    rw [← mul_pow]
    simp
  have e1 : ∀ x, formStar o hd1 (formStar o hd ω) x = (-1 : ℝ) ^ ((n + 1) * k) • ω x := fun x =>
    formStar_formStar _ _ x
  have e2 : ∀ x, (-1 : ℝ) ^ (k + 1) • formStar o hd2
      (fun x => (-1 : ℝ) ^ (n + 1) • formStar o hd' ζ x) x = (-1 : ℝ) ^ ((n + 1) * k) • ζ x :=
    fun x => by
      have h1 : formStar o hd2 (fun x => (-1 : ℝ) ^ (n + 1) • formStar o hd' ζ x) x =
          (-1 : ℝ) ^ (n + 1) • (-1 : ℝ) ^ (n * (k + 1)) • ζ x :=
        (hodgeStar_smul _ _ _ _).trans (congrArg _ (formStar_formStar hd' hd2 x))
      rw [h1, smul_smul, smul_smul]
      congr 1
      rw [← pow_add, ← pow_add]
      refine neg_one_pow_congr ?_
      simp only [Nat.even_add, Nat.even_mul, Nat.even_add_one]
      tauto
  have hμ : IsLocallyHaarOn I O ((riemannianVolume I M).restrict O) :=
    isLocallyHaarOn_riemannianVolume.restrict ho.isOpen (subset_univ O)
  have key : ∀ {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
      {ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F},
      MHasWeakCodiff I O (riemannianVolume I M) ω ζ → MHasWeakCodiff I O (riemannianVolume I M)
        (fun x => (-1 : ℝ) ^ ((n + 1) * k) • ω x) fun x => (-1 : ℝ) ^ ((n + 1) * k) • ζ x :=
    fun h => mhasWeakCodiff_restrict_iff.1
      ((mhasWeakCodiff_restrict_iff.2 h).const_smul hμ ((-1 : ℝ) ^ ((n + 1) * k)))
  rw [show formStar o hd1 (formStar o hd ω) = _ from funext e1]
  simp only [e2]
  refine ⟨key, fun h => ?_⟩
  simpa only [smul_smul, hsign, one_smul] using key h
