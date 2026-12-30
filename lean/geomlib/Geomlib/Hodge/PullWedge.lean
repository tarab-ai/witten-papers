/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Star.WedgePairing
import Geomlib.Analysis.L2Integral
import Geomlib.Hodge.Smooth
import Geomlib.Hodge.Support
import Geomlib.Hodge.ConvexCone
import Geomlib.Manifold.L2.Friedrichs

/-!
# The operator `ω ↦ y^*ω ∧ G` on the `L²` forms

Let `y : O → D` be a smooth map from an open set of a Riemannian manifold `M` to an open set of a
Euclidean space `V`, and `G` a smooth closed scalar form on `O`, with a bound for the density of
`|G|²` over `D`: `∫_O f(y) |G|² ≤ B ∫_D f`. Then `ω ↦ y^*ω ∧ G` is a bounded operator from the `L²`
forms on `D` to those on `O`, and it commutes with the weak exterior derivative, if the support of
`G` is proper over `D`. The map `y` need not be a submersion, and `y^*ω` alone need not be in `L²`.

## Main definitions

* `IsFibreForm I O D y G B C`: the hypotheses.
* `pullWedge I y G ω`: the form `y^*ω ∧ G`.
* `IsFibreForm.pullWedgeLp`: the operator on `L²`.

## Main results

* `IsFibreForm.ae_of_ae`: a property which holds almost everywhere on `D` holds at `y x` for almost
  every `x` with `G x ≠ 0`.
* `IsFibreForm.mono`: the hypotheses for smaller sets.
* `IsFibreForm.coeFn_pullWedgeLp`: the operator is given by the formula almost everywhere.
* `IsFibreForm.norm_pullWedgeLp_le`: the bound for the norm.
* `IsFibreForm.isTestForm_pullWedge`: test forms go to test forms, if they are extended by zero.
* `IsFibreForm.mhasWeakExtDeriv_pullWedgeLp`: `d (y^*ω ∧ G) = y^*dω ∧ G` in the weak sense.
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (wedge castDegree wedgeConst oneWedge)
open scoped Manifold Topology ENNReal NNReal Nat

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ} {O : Set M} {D : Set V} {y : M → V}
  {G : ∀ x : M, TangentSpace I x [⋀^Fin q]→L[ℝ] 𝕜} {B C : ℝ≥0}

/-! ### The form `y^*ω ∧ G` -/

variable (I) in
/-- The form `y^*ω ∧ G` of degree `q + p`, for `ω` of degree `p` and `G` of degree `q`. -/
noncomputable def pullWedge (y : M → V) (G : ∀ x : M, TangentSpace I x [⋀^Fin q]→L[ℝ] 𝕜)
    (ω : V → V [⋀^Fin p]→L[ℝ] 𝕜) : ∀ x : M, TangentSpace I x [⋀^Fin (q + p)]→L[ℝ] 𝕜 :=
  mwedge (mpullbackForm I 𝓘(ℝ, V) y ω) G

section algebra

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [FiniteDimensional ℝ V]

theorem pullWedge_apply (ω : V → V [⋀^Fin p]→L[ℝ] 𝕜) (x : M) : pullWedge I y G ω x =
    wedge (E := E) ((ω (y x)).compContinuousLinearMap (mvfderiv I y x : E →L[ℝ] V)) (G x) := rfl

theorem pullWedge_of_eq_zero {x : M} (h : G x = 0) (ω : V → V [⋀^Fin p]→L[ℝ] 𝕜) :
    pullWedge I y G ω x = 0 := by
  rw [pullWedge_apply, h]
  exact ContinuousAlternatingMap.wedge_zero _

theorem pullWedge_congr {ω ω' : V → V [⋀^Fin p]→L[ℝ] 𝕜} {x : M} (h : ω (y x) = ω' (y x)) :
    pullWedge I y G ω x = pullWedge I y G ω' x := by
  rw [pullWedge_apply, pullWedge_apply, h]

/-- The value of `y^*ω ∧ G` at `x` as a function of the value of `ω` at `y x`. -/
theorem pullWedge_eq (ω : V → V [⋀^Fin p]→L[ℝ] 𝕜) (x : M) {α : V [⋀^Fin p]→L[ℝ] 𝕜}
    (h : ω (y x) = α) : pullWedge I y G ω x =
      wedge (E := E) (α.compContinuousLinearMap (mvfderiv I y x : E →L[ℝ] V)) (G x) := by
  rw [pullWedge_apply, h]

theorem pullWedge_add (ω ω' : V → V [⋀^Fin p]→L[ℝ] 𝕜) (x : M) :
    pullWedge I y G (fun v => ω v + ω' v) x = pullWedge I y G ω x + pullWedge I y G ω' x :=
  ContinuousAlternatingMap.add_wedge (E := E)
    ((ω (y x)).compContinuousLinearMap (mvfderiv I y x : E →L[ℝ] V))
    ((ω' (y x)).compContinuousLinearMap (mvfderiv I y x : E →L[ℝ] V)) (G x)

theorem pullWedge_smul (c : V → 𝕜) (ω : V → V [⋀^Fin p]→L[ℝ] 𝕜) (x : M) :
    pullWedge I y G (fun v => c v • ω v) x = c (y x) • pullWedge I y G ω x :=
  ContinuousAlternatingMap.smul_wedge (E := E) (c (y x))
    ((ω (y x)).compContinuousLinearMap (mvfderiv I y x : E →L[ℝ] V)) (G x)

theorem pullWedge_smul_real (c : V → ℝ) (ω : V → V [⋀^Fin p]→L[ℝ] 𝕜) (x : M) :
    pullWedge I y G (fun v => c v • ω v) x = c (y x) • pullWedge I y G ω x :=
  ContinuousAlternatingMap.smul_wedge_real (E := E) (c (y x))
    ((ω (y x)).compContinuousLinearMap (mvfderiv I y x : E →L[ℝ] V)) (G x)

/-- The product with a linear form on `V`: `y^*(ℓ ∧ ω) ∧ G = y^*ℓ ∧ (y^*ω ∧ G)`. -/
theorem pullWedge_oneWedge (ℓ : V → V →L[ℝ] ℝ) (ω : V → V [⋀^Fin p]→L[ℝ] 𝕜) (x : M) :
    pullWedge I y G (fun v => oneWedge (ℓ v) (ω v)) x =
      oneWedge (ℓ (y x) ∘L mvfderiv I y x) (pullWedge I y G ω x) := by
  let L : E →L[ℝ] V := mvfderiv I y x
  refine (congrArg (fun α => wedge (E := E) α (G x))
    (ContinuousAlternatingMap.oneWedge_compContinuousLinearMap (ℓ (y x)) (ω (y x)) L)).trans ?_
  exact ContinuousAlternatingMap.oneWedge_wedge (E := E) (ℓ (y x) ∘L L)
    ((ω (y x)).compContinuousLinearMap L) (G x)

end algebra

/-- The constant in the bounds for `y^*ω ∧ G`. -/
noncomputable def pullWedgeConst (m q p : ℕ) (C : ℝ) : ℝ :=
  wedgeConst m q p * (√((p ! : ℝ)⁻¹ * (m : ℝ) ^ p) * C ^ p)

theorem pullWedgeConst_nonneg {m q p : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ pullWedgeConst m q p C :=
  mul_nonneg (ContinuousAlternatingMap.wedgeConst_nonneg _ _ _) (by positivity)

/-- `|L^* α| ≤ c ‖L‖^p |α|`. -/
theorem formNorm_compContinuousLinearMap_le {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (L : W →L[ℝ] V) {C : ℝ} (hL : ‖L‖ ≤ C)
    (α : V [⋀^Fin p]→L[ℝ] 𝕜) : formNorm (α.compContinuousLinearMap L) ≤
      √((p ! : ℝ)⁻¹ * (finrank ℝ W : ℝ) ^ p) * C ^ p * formNorm α := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hL
  have h1 : ‖α.compContinuousLinearMap L‖ ≤ C ^ p * formNorm α := by
    refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Fintype.card_fin, mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hL _) (norm_le_formNorm 𝕜 α)
      (norm_nonneg _) (pow_nonneg hC _)
  refine (sq_le_sq₀ (formNorm_nonneg _) (by have := formNorm_nonneg α; positivity)).1 ?_
  refine (formNorm_le _).trans ?_
  rw [mul_assoc (√_), mul_pow, Real.sq_sqrt (by positivity)]
  gcongr

/-- **The bound at a point**: `|y^*ω ∧ G| ≤ c |ω(y)| |G|`. -/
theorem formNorm_pullWedge_le {x : M} (h : ‖mvfderiv I y x‖ ≤ C) (ω : V → V [⋀^Fin p]→L[ℝ] 𝕜) :
    formNorm (pullWedge I y G ω x) ≤
      pullWedgeConst (finrank ℝ E) q p C * formNorm (ω (y x)) * formNorm (G x) := by
  refine (formNorm_mwedge_le _ G x).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (formNorm_nonneg _)
  rw [pullWedgeConst, mul_assoc (wedgeConst _ _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (ContinuousAlternatingMap.wedgeConst_nonneg _ _ _)
  exact formNorm_compContinuousLinearMap_le (W := TangentSpace I x) (mvfderiv I y x) h (ω (y x))

/-! ### The hypotheses -/

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [MeasurableSpace V] [BorelSpace V]

variable (I) in
/-- **The hypotheses for the operator `ω ↦ y^*ω ∧ G`**: `y` is a smooth map from the open set `O` to
the open set `D` with `|dy| ≤ C`, and `G` is a smooth closed form on `O`; the density of `|G|²` over
`D` is at most `B`; and the support of `G` is proper over `D`. -/
structure IsFibreForm (O : Set M) (D : Set V) (y : M → V)
    (G : ∀ x : M, TangentSpace I x [⋀^Fin q]→L[ℝ] 𝕜) (B C : ℝ≥0) : Prop where
  isOpen : IsOpen O
  isOpen_base : IsOpen D
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, V) ∞ y O
  mapsTo : MapsTo y O D
  contMDiffFormOn : ContMDiffFormOn I ∞ G O
  closed : ∀ x ∈ O, mextDeriv I G x = 0
  norm_le : ∀ x ∈ O, ‖mvfderiv I y x‖ ≤ C
  lintegral_le : ∀ f : V → ℝ≥0∞, Measurable f →
    ∫⁻ x in O, f (y x) * ‖formNorm (G x)‖ₑ ^ 2 ∂riemannianVolume I M ≤ B * ∫⁻ v in D, f v
  proper : ∀ K ⊆ D, IsCompact K → ∃ K' ⊆ O, IsCompact K' ∧ ∀ x ∈ O, y x ∈ K → x ∉ K' → G x = 0

namespace IsFibreForm

variable (h : IsFibreForm I O D y G B C)

include h

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem aemeasurable : AEMeasurable y ((riemannianVolume I M).restrict O) :=
  h.contMDiffOn.continuousOn.aemeasurable h.isOpen.measurableSet

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem aestronglyMeasurableForm :
    AEStronglyMeasurableForm I G ((riemannianVolume I M).restrict O) :=
  .of_contMDiffFormOn_of_measure_compl (h.contMDiffFormOn.of_le (by simp)) h.isOpen
    (by simp [Measure.restrict_apply h.isOpen.measurableSet.compl])

/-- **Null sets of `D`**: a property which holds almost everywhere on `D` holds at `y x` for almost
every `x ∈ O` with `G x ≠ 0`. -/
theorem ae_of_ae {P : V → Prop} (hP : ∀ᵐ v ∂(volume : Measure V).restrict D, P v) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict O, G x ≠ 0 → P (y x) := by
  obtain ⟨t, ht, htm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  have h1 := h.lintegral_le (t.indicator 1) (measurable_one.indicator htm)
  have h2 : AEMeasurable (fun x => t.indicator (1 : V → ℝ≥0∞) (y x) * ‖formNorm (G x)‖ₑ ^ 2)
      ((riemannianVolume I M).restrict O) :=
    ((measurable_one.indicator htm).comp_aemeasurable h.aemeasurable).mul
      ((h.aestronglyMeasurableForm.formNorm ℝ).eNorm.pow_const _)
  rw [lintegral_indicator_one htm, h0, mul_zero, nonpos_iff_eq_zero,
    lintegral_eq_zero_iff' h2] at h1
  filter_upwards [h1] with x hx hG
  by_contra hPx
  have h2 : y x ∈ t := ht hPx
  rw [Pi.zero_apply, indicator_of_mem h2, Pi.one_apply, one_mul] at hx
  have h3 : formNorm (G x) = 0 := by simpa using hx
  exact hG (formNorm_eq_zero_iff.1 h3)

/-- Two forms which are equal almost everywhere on `D` give the same form `y^*ω ∧ G`. -/
theorem pullWedge_congr_ae {ω ω' : V → V [⋀^Fin p]→L[ℝ] 𝕜}
    (hω : ∀ᵐ v ∂(volume : Measure V).restrict D, ω v = ω' v) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict O, pullWedge I y G ω x = pullWedge I y G ω' x := by
  filter_upwards [h.ae_of_ae hω] with x hx
  by_cases hG : G x = 0
  · rw [pullWedge_of_eq_zero hG, pullWedge_of_eq_zero hG]
  · exact pullWedge_congr (hx hG)

/-- `y^*ω ∧ G` is measurable for measurable `ω`. -/
theorem aestronglyMeasurableForm_pullWedge {ω : V → V [⋀^Fin p]→L[ℝ] 𝕜}
    (hω : AEStronglyMeasurable ω ((volume : Measure V).restrict D)) :
    AEStronglyMeasurableForm I (pullWedge I y G ω) ((riemannianVolume I M).restrict O) := by
  have h0 : ∀ᵐ x ∂(riemannianVolume I M).restrict O, pullWedge I y G (hω.mk ω) x =
      pullWedge I y G ω x := (h.pullWedge_congr_ae hω.ae_eq_mk).mono fun x hx => hx.symm
  refine AEStronglyMeasurableForm.congr_ae (fun e he => ?_) h0
  have hO := h.isOpen
  have hm : MeasurableSet (e.source ∩ O) := (e.open_source.inter hO).measurableSet
  have e1 : ((riemannianVolume I M).restrict O).restrict e.source =
      (riemannianVolume I M).restrict (e.source ∩ O) :=
    Measure.restrict_restrict e.open_source.measurableSet
  rw [e1]
  -- the three factors
  have h1 : AEStronglyMeasurable (fun x => hω.mk ω (y x))
      ((riemannianVolume I M).restrict (e.source ∩ O)) :=
    hω.stronglyMeasurable_mk.aestronglyMeasurable.comp_aemeasurable
      (h.aemeasurable.mono_measure (Measure.restrict_mono inter_subset_right le_rfl))
  have hc : ContDiffOn ℝ ∞ (y ∘ e.symm) (chartSet e O) := by
    have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (y ∘ e.symm) (chartSet e O) :=
      h.contMDiffOn.comp (he.contMDiffOn_symm.mono (chartSet_subset_target e O)) fun z hz => hz.2
    exact h2.contDiffOn
  have ho : IsOpen (chartSet e O) := isOpen_chartSet e hO
  have hmaps : MapsTo e (e.source ∩ O) (chartSet e O) := fun x hx => mem_chartSet_of_mem hx.1 hx.2
  have h2 : AEStronglyMeasurable (fun x => fderiv ℝ (y ∘ e.symm) (e x))
      ((riemannianVolume I M).restrict (e.source ∩ O)) :=
    ((hc.continuousOn_fderiv_of_isOpen ho (by simp)).comp
      (e.continuousOn.mono inter_subset_left) hmaps).aestronglyMeasurable hm
  have h3 : AEStronglyMeasurable (fun x => formInChart I e G (e x))
      ((riemannianVolume I M).restrict (e.source ∩ O)) :=
    ((h.contMDiffFormOn e he).continuousOn.comp
      (e.continuousOn.mono inter_subset_left) hmaps).aestronglyMeasurable hm
  have h4 :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMap_prod.comp_aestronglyMeasurable
    (h1.prodMk h2)
  have h5 := (ContinuousAlternatingMap.wedgeL E 𝕜 q 𝕜 p).isBoundedBilinearMap.continuous
    |>.comp_aestronglyMeasurable (h4.prodMk h3)
  refine h5.congr ((ae_restrict_iff' hm).2 (Eventually.of_forall fun x hx => ?_))
  have h6 := formInChart_mwedge (I := I) e (mpullbackForm I 𝓘(ℝ, V) y (hω.mk ω)) G (e x)
  refine Eq.trans ?_ h6.symm
  have h7 : MDifferentiableAt I 𝓘(ℝ, V) y (e.symm (e x)) := by
    rw [e.left_inv hx.1]
    exact ((h.contMDiffOn x hx.2).contMDiffAt (hO.mem_nhds hx.2)).mdifferentiableAt (by simp)
  have h8 := formInChart_mpullbackForm (J := 𝓘(ℝ, V)) he IsSmoothChart.refl (hω.mk ω)
    (e.map_source hx.1) h7 (mem_univ _)
  rw [h8]
  change wedge _ _ = wedge _ _
  refine congrArg₂ _ ?_ rfl
  rw [formInChart_refl, formPullback]
  change _ = (hω.mk ω (y (e.symm (e x)))).compContinuousLinearMap _
  rw [e.left_inv hx.1]
  rfl

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- **Restriction to smaller sets** `O₁`, `D₁`. The form `G` vanishes outside a closed set `F`, and
the points of `F ∩ O` over `D₁` are contained in `O₁`; so the support of `G` is proper over `D₁`. -/
theorem mono [T2Space M] {O₁ : Set M} {D₁ : Set V} (hO₁ : IsOpen O₁) (hD₁ : IsOpen D₁) (hO : O₁ ⊆ O)
    (hD : D₁ ⊆ D) (hy : MapsTo y O₁ D₁) {F : Set M} (hF : IsClosed F)
    (hG : ∀ x ∈ O, x ∉ F → G x = 0) (hF₁ : ∀ x ∈ O, y x ∈ D₁ → x ∈ F → x ∈ O₁) :
    IsFibreForm I O₁ D₁ y G B C where
  isOpen := hO₁
  isOpen_base := hD₁
  contMDiffOn := h.contMDiffOn.mono hO
  mapsTo := hy
  contMDiffFormOn := h.contMDiffFormOn.mono hO
  closed x hx := h.closed x (hO hx)
  norm_le x hx := h.norm_le x (hO hx)
  lintegral_le f hf := by
    have h1 := h.lintegral_le (D₁.indicator f) (hf.indicator hD₁.measurableSet)
    rw [setLIntegral_indicator hD₁.measurableSet, inter_eq_left.2 hD] at h1
    refine le_trans ?_ ((lintegral_mono_set hO).trans h1)
    refine le_of_eq (setLIntegral_congr_fun hO₁.measurableSet fun x hx => ?_)
    simp only [indicator_of_mem (hy hx)]
  proper K hK hKc := by
    obtain ⟨K', hK'O, hK', h1⟩ := h.proper K (hK.trans hD) hKc
    have h2 : IsClosed (K' ∩ y ⁻¹' K) := by
      have := (h.contMDiffOn.continuousOn.mono hK'O).preimage_isClosed_of_isClosed hK'.isClosed
        hKc.isClosed
      exact this
    refine ⟨K' ∩ y ⁻¹' K ∩ F, fun x hx => hF₁ x (hK'O hx.1.1) (hK hx.1.2) hx.2,
      hK'.of_isClosed_subset (h2.inter hF) fun x hx => hx.1.1, fun x hx hyx hx' => ?_⟩
    by_cases hxF : x ∈ F
    · exact h1 x (hO hx) hyx fun h3 => hx' ⟨⟨h3, hyx⟩, hxF⟩
    · exact hG x (hO hx) hxF

/-! ### The operator on `L²` -/

/-- **The bound for the norm**: `∫_O |y^*ω ∧ G|² ≤ c² B ∫_D |ω|²`. -/
theorem lintegral_pullWedge_le {ω : V → V [⋀^Fin p]→L[ℝ] 𝕜}
    (hω : AEStronglyMeasurable ω ((volume : Measure V).restrict D)) :
    ∫⁻ x in O, ‖formNorm (pullWedge I y G ω x)‖ₑ ^ 2 ∂riemannianVolume I M ≤
      ENNReal.ofReal (pullWedgeConst (finrank ℝ E) q p C) ^ 2 * B *
        ∫⁻ v in D, ‖(FormFibre.equivL V 𝕜 p).symm (ω v)‖ₑ ^ 2 := by
  set c := pullWedgeConst (finrank ℝ E) q p C
  have hc0 : 0 ≤ c := pullWedgeConst_nonneg C.2
  let f : V → ℝ≥0∞ := fun v => ‖(FormFibre.equivL V 𝕜 p).symm (hω.mk ω v)‖ₑ ^ 2
  have hf : Measurable f := ((FormFibre.equivL V 𝕜 p).symm.continuous.comp_stronglyMeasurable
    hω.stronglyMeasurable_mk).eNorm.pow_const _
  have h1 : ∫⁻ x in O, ‖formNorm (pullWedge I y G ω x)‖ₑ ^ 2 ∂riemannianVolume I M ≤
      ∫⁻ x in O, ENNReal.ofReal c ^ 2 * (f (y x) * ‖formNorm (G x)‖ₑ ^ 2)
        ∂riemannianVolume I M := by
    refine lintegral_mono_ae ?_
    filter_upwards [h.pullWedge_congr_ae hω.ae_eq_mk, ae_restrict_mem h.isOpen.measurableSet]
      with x hx hxO
    have h2 := formNorm_pullWedge_le (G := G) (h.norm_le x hxO) (hω.mk ω)
    rw [hx, ← mul_assoc, ← mul_pow, ← mul_pow]
    refine pow_le_pow_left ?_ 2
    have h3 : formNorm (hω.mk ω (y x)) = ‖(FormFibre.equivL V 𝕜 p).symm (hω.mk ω (y x))‖ :=
      (FormFibre.norm_eq_formNorm ((FormFibre.equivL V 𝕜 p).symm (hω.mk ω (y x)))).symm
    rw [h3] at h2
    rw [Real.eNorm_of_nonneg (formNorm_nonneg _), Real.eNorm_of_nonneg (formNorm_nonneg _),
      ← ofReal_norm, ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  refine h1.trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness), mul_assoc]
  refine mul_le_mul_right ((h.lintegral_le f hf).trans (le_of_eq ?_)) _
  refine congrArg _ (lintegral_congr_ae ?_)
  filter_upwards [hω.ae_eq_mk] with v hv
  rw [hv]

theorem memLpForm_pullWedge {ω : V → V [⋀^Fin p]→L[ℝ] 𝕜}
    (hω : MemLp (fun v => (FormFibre.equivL V 𝕜 p).symm (ω v)) 2
      ((volume : Measure V).restrict D)) :
    MemLpForm I (pullWedge I y G ω) 2 ((riemannianVolume I M).restrict O) ∧
      eLpNorm (fun x => formNorm (pullWedge I y G ω x)) 2 ((riemannianVolume I M).restrict O) ≤
        ENNReal.ofReal (pullWedgeConst (finrank ℝ E) q p C * √B) *
          eLpNorm (fun v => (FormFibre.equivL V 𝕜 p).symm (ω v)) 2
            ((volume : Measure V).restrict D) := by
  have hc : 0 ≤ pullWedgeConst (finrank ℝ E) q p C := pullWedgeConst_nonneg C.2
  have h0 : AEStronglyMeasurable ω ((volume : Measure V).restrict D) := by
    have h1 := (FormFibre.equivL V 𝕜 p).continuous.comp_aestronglyMeasurable
      hω.aestronglyMeasurable
    exact h1.congr (Eventually.of_forall fun v => (FormFibre.equivL V 𝕜 p).apply_symm_apply _)
  have h1 := h.aestronglyMeasurableForm_pullWedge h0
  have h2 : eLpNorm (fun x => formNorm (pullWedge I y G ω x)) 2
      ((riemannianVolume I M).restrict O) ≤
        ENNReal.ofReal (pullWedgeConst (finrank ℝ E) q p C * √B) *
          eLpNorm (fun v => (FormFibre.equivL V 𝕜 p).symm (ω v)) 2
            ((volume : Measure V).restrict D) := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    have h3 : ENNReal.ofReal √(B : ℝ) ^ 2 = B := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt B.coe_nonneg]
      exact ENNReal.ofReal_coe_nnreal
    rw [mul_pow, eLpNorm_two_sq (h1.formNorm ℝ), eLpNorm_two_sq hω.aestronglyMeasurable,
      ENNReal.ofReal_mul hc, mul_pow, h3]
    exact h.lintegral_pullWedge_le h0
  exact ⟨⟨h1, (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h2.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω.eLpNorm_lt_top))⟩, h2⟩

variable (p) in
/-- **The operator `ω ↦ y^*ω ∧ G`** from the `L²` forms of degree `p` on `D` to the `L²` forms of
degree `q + p` on `O`. -/
noncomputable def pullWedgeLp : LpForm 𝓘(ℝ, V) 𝕜 p 2 ((volume : Measure V).restrict D) →L[𝕜]
    LpForm I 𝕜 (q + p) 2 ((riemannianVolume I M).restrict O) :=
  LinearMap.mkContinuous
    { toFun := fun u => (h.memLpForm_pullWedge u.memLp_flat).1.toLp
      map_add' := fun u v => by
        rw [← LpForm.toLp_add, MemLpForm.toLp_eq_toLp_iff]
        filter_upwards [h.pullWedge_congr_ae (LpForm.flat_add u v)] with x hx
        rw [hx]
        exact pullWedge_add _ _ _
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← LpForm.toLp_const_smul, MemLpForm.toLp_eq_toLp_iff]
        filter_upwards [h.pullWedge_congr_ae (LpForm.flat_smul c u)] with x hx
        rw [hx]
        exact pullWedge_smul (fun _ => c) _ _ }
    (pullWedgeConst (finrank ℝ E) q p C * √B) fun u => by
      have hc : 0 ≤ pullWedgeConst (finrank ℝ E) q p C := pullWedgeConst_nonneg C.2
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        u.memLp_flat.eLpNorm_ne_top) (h.memLpForm_pullWedge u.memLp_flat).2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ← LpForm.norm_eq_eLpNorm_flat] at h1
      exact h1

/-- **The operator is given by the formula** almost everywhere. -/
theorem coeFn_pullWedgeLp (u : LpForm 𝓘(ℝ, V) 𝕜 p 2 ((volume : Measure V).restrict D)) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict O, h.pullWedgeLp p u x = pullWedge I y G u.flat x :=
  LpForm.coeFn_toLp _

/-- The operator on the class of a form. -/
theorem coeFn_pullWedgeLp_of_ae (u : LpForm 𝓘(ℝ, V) 𝕜 p 2 ((volume : Measure V).restrict D))
    {ω : V → V [⋀^Fin p]→L[ℝ] 𝕜}
    (hω : ∀ᵐ v ∂(volume : Measure V).restrict D, u.flat v = ω v) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict O, h.pullWedgeLp p u x = pullWedge I y G ω x := by
  filter_upwards [h.coeFn_pullWedgeLp u, h.pullWedge_congr_ae hω] with x h1 h2
  rw [h1, h2]

theorem norm_pullWedgeLp_le :
    ‖h.pullWedgeLp p‖ ≤ pullWedgeConst (finrank ℝ E) q p C * √B :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (pullWedgeConst_nonneg C.2) (Real.sqrt_nonneg _)) _

/-! ### Test forms -/

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- For a smooth form `ω` on `D` the form `y^*ω ∧ G` is smooth, and `d (y^*ω ∧ G) = y^*dω ∧ G`. -/
theorem contMDiffFormOn_pullWedge {ω : V → V [⋀^Fin p]→L[ℝ] 𝕜}
    (hω : ContMDiffFormOn 𝓘(ℝ, V) ∞ ω D) :
    ContMDiffFormOn I ∞ (pullWedge I y G ω) O ∧ ∀ x ∈ O,
      mextDeriv I (pullWedge I y G ω) x = pullWedge I y G (mextDeriv 𝓘(ℝ, V) ω) x := by
  have h1 : ContMDiffFormOn I ∞ (mpullbackForm I 𝓘(ℝ, V) y ω) O :=
    hω.mpullbackForm h.isOpen_base h.isOpen h.contMDiffOn (by simp) le_rfl h.mapsTo
  refine ⟨h1.mwedge h.contMDiffFormOn, fun x hx => ?_⟩
  have h2 := h1.mdifferentiableFormAt h.isOpen (by simp) hx
  have h3 := h.contMDiffFormOn.mdifferentiableFormAt h.isOpen (by simp) hx
  have h4 : mextDeriv I (mpullbackForm I 𝓘(ℝ, V) y ω) x =
      mpullbackForm I 𝓘(ℝ, V) y (mextDeriv 𝓘(ℝ, V) ω) x :=
    mextDeriv_mpullbackForm (hω.mdifferentiableFormAt h.isOpen_base (by simp) (h.mapsTo hx))
      (((h.contMDiffOn x hx).contMDiffAt (h.isOpen.mem_nhds hx)).of_le (by simp))
  refine (mextDeriv_mwedge h2 h3).trans ?_
  have h5 : mwedge (mpullbackForm I 𝓘(ℝ, V) y ω) (mextDeriv I G) x = 0 := by
    rw [mwedge, h.closed x hx]
    exact ContinuousAlternatingMap.wedge_zero _
  have h6 : ∀ {a b : ℕ} (hab : a = b) (ζ : ∀ x : M, TangentSpace I x [⋀^Fin a]→L[ℝ] 𝕜),
      ζ x = 0 → mcastDegree hab ζ x = 0 := by
    rintro a b rfl ζ hζ
    exact hζ
  rw [h6 _ _ h5, smul_zero, add_zero, mwedge, h4]
  rfl

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
open Classical in
/-- **Test forms on `D` give test forms on `O`**, extended by zero, and the exterior derivative
commutes with the operator. -/
theorem isTestForm_pullWedge [T2Space M] {ζ : V → V [⋀^Fin p]→L[ℝ] 𝕜}
    (hζ : IsTestForm 𝓘(ℝ, V) D ζ) :
    IsTestForm I O (fun x => if x ∈ O then pullWedge I y G ζ x else 0) ∧
      ∀ x, mextDeriv I (fun x => if x ∈ O then pullWedge I y G ζ x else 0) x =
        if x ∈ O then pullWedge I y G (mextDeriv 𝓘(ℝ, V) ζ) x else 0 := by
  set α : ∀ x : M, TangentSpace I x [⋀^Fin (q + p)]→L[ℝ] 𝕜 :=
    fun x => if x ∈ O then pullWedge I y G ζ x else 0 with hα
  obtain ⟨h1, h2⟩ := h.contMDiffFormOn_pullWedge (hζ.contMDiffFormOn.mono (subset_univ _))
  obtain ⟨K', hK'O, hK', h3⟩ := h.proper _ hζ.formSupport_subset hζ.hasCompactFormSupport
  have h4 : ∀ x ∉ K', α x = 0 := fun x hx => by
    by_cases hxO : x ∈ O
    · rw [hα]
      simp only [hxO, ite_true]
      by_cases hy : y x ∈ formSupport (I := 𝓘(ℝ, V)) ζ
      · exact pullWedge_of_eq_zero (h3 x hxO hy hx) ζ
      · rw [pullWedge_eq ζ x (eq_zero_of_notMem_formSupport (I := 𝓘(ℝ, V)) hy)]
        exact ContinuousAlternatingMap.zero_wedge _
    · simp only [hα, hxO, ite_false]
  have h5 : ∀ x ∈ O, ∀ᶠ z in 𝓝 x, α z = pullWedge I y G ζ z := fun x hx => by
    filter_upwards [h.isOpen.mem_nhds hx] with z hz
    simp only [hα, hz, ite_true]
  have h6 : ∀ x ∉ O, ∀ᶠ z in 𝓝 x, α z = 0 := fun x hx => by
    filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds fun h => hx (hK'O h)] with z hz
      using h4 z hz
  have h7 : formSupport α ⊆ K' := (formSupport_subset_iff hK'.isClosed).2 h4
  refine ⟨⟨.of_locally le_rfl fun x _ => ?_, hK'.of_isClosed_subset (isClosed_formSupport _) h7,
    h7.trans hK'O⟩, fun x => ?_⟩
  · by_cases hx : x ∈ O
    · exact ⟨O, h.isOpen, hx, h1.congr fun z hz => by simp only [hα, hz, ite_true]⟩
    · exact ⟨K'ᶜ, hK'.isClosed.isOpen_compl, fun h => hx (hK'O h),
        ContMDiffFormOn.zero.congr fun z hz => h4 z hz⟩
  · by_cases hx : x ∈ O
    · simp only [hx, ite_true]
      rw [mextDeriv_congr (h5 x hx), h2 x hx]
    · simp only [hx, ite_false]
      rw [mextDeriv_congr (ω' := fun x => (0 : TangentSpace I x [⋀^Fin (q + p)]→L[ℝ] 𝕜)) (h6 x hx)]
      exact mextDeriv_zero

/-! ### The weak exterior derivative -/

variable [T2Space M]

omit [T2Space M] in
theorem isLocallyHaarOn : IsLocallyHaarOn I O ((riemannianVolume I M).restrict O) :=
  isLocallyHaarOn_riemannianVolume.restrict h.isOpen (subset_univ _)

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M] in
theorem isLocallyHaarOn_base : IsLocallyHaarOn 𝓘(ℝ, V) D ((volume : Measure V).restrict D) :=
  (isLocallyHaarOn_univ_of_isAddHaar volume).restrict h.isOpen_base (subset_univ _)

omit [T2Space M] in
/-- The theorem for forms with compact support in `D`. -/
private theorem mhasWeakExtDeriv_of_isCompact
    {u : LpForm 𝓘(ℝ, V) 𝕜 p 2 ((volume : Measure V).restrict D)}
    {v : LpForm 𝓘(ℝ, V) 𝕜 (p + 1) 2 ((volume : Measure V).restrict D)}
    (huv : MHasWeakExtDeriv 𝓘(ℝ, V) D u v) {K : Set V} (hK : IsCompact K) (hKD : K ⊆ D)
    (h1 : ∀ᵐ x ∂(volume : Measure V).restrict D, x ∉ K → u x = 0)
    (h2 : ∀ᵐ x ∂(volume : Measure V).restrict D, x ∉ K → v x = 0) :
    MHasWeakExtDeriv I O (h.pullWedgeLp p u) (h.pullWedgeLp (p + 1) v) := by
  obtain ⟨α, hα, h3, h4⟩ := huv.exists_isTestForm_seq h.isLocallyHaarOn_base subset_rfl one_le_two
    ENNReal.ofNat_ne_top hK hKD h1 h2 u.memLpForm v.memLpForm
  have m1 := fun k => (hα k).memLpForm h.isLocallyHaarOn_base 2
  have m2 := fun k => (hα k).mextDeriv.memLpForm h.isLocallyHaarOn_base 2
  have h5 : Tendsto (fun k => (m1 k).toLp) atTop (𝓝 u) := by
    rw [← LpForm.toLp_coeFn u, LpForm.tendsto_toLp_iff]
    exact h3
  have h6 : Tendsto (fun k => (m2 k).toLp) atTop (𝓝 v) := by
    rw [← LpForm.toLp_coeFn v, LpForm.tendsto_toLp_iff]
    exact h4
  refine LpForm.mhasWeakExtDeriv_of_tendsto h.isLocallyHaarOn h.isOpen subset_rfl (fun k => ?_)
    (((h.pullWedgeLp p).continuous.tendsto u).comp h5)
    (((h.pullWedgeLp (p + 1)).continuous.tendsto v).comp h6)
  obtain ⟨h7, h8⟩ := h.contMDiffFormOn_pullWedge ((hα k).contMDiffFormOn.mono (subset_univ D))
  have h9 := ((MHasWeakExtDeriv.of_contMDiffFormOn h.isOpen (h7.of_le (by simp))).congr
    (fun _ _ => rfl) h8)
  refine h9.congr_ae h.isLocallyHaarOn subset_rfl ?_ ?_
  · filter_upwards [h.coeFn_pullWedgeLp_of_ae _ (LpForm.coeFn_toLp (m1 k))] with x hx _
      using hx.symm
  · filter_upwards [h.coeFn_pullWedgeLp_of_ae _ (LpForm.coeFn_toLp (m2 k))] with x hx _
      using hx.symm

omit [T2Space M] in
/-- **`d (y^*ω ∧ G) = y^*dω ∧ G`** in the weak sense, for `ω` in `L²` with weak derivative in
`L²`. -/
theorem mhasWeakExtDeriv_pullWedgeLp
    {u : LpForm 𝓘(ℝ, V) 𝕜 p 2 ((volume : Measure V).restrict D)}
    {v : LpForm 𝓘(ℝ, V) 𝕜 (p + 1) 2 ((volume : Measure V).restrict D)}
    (huv : MHasWeakExtDeriv 𝓘(ℝ, V) D u v) :
    MHasWeakExtDeriv I O (h.pullWedgeLp p u) (h.pullWedgeLp (p + 1) v) := by
  refine .of_locally h.isOpen fun x₀ hx₀ => ?_
  obtain ⟨χ, hχ, hc, hs, h1, h01⟩ := (isCompact_singleton (x := y x₀)).exists_cutoff
    (I := 𝓘(ℝ, V)) h.isOpen_base (singleton_subset_iff.2 (h.mapsTo hx₀))
  rw [nhdsSet_singleton] at h1
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 h1
  have m1 : MemLpForm 𝓘(ℝ, V) (fun x => χ x • u x) 2 ((volume : Measure V).restrict D) :=
    u.memLpForm.bdd_smul hχ.continuous.aestronglyMeasurable (C := 1)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (h01 x).1]
        exact (h01 x).2)
  have m2 : MemLpForm 𝓘(ℝ, V) (fun x => oneWedge (mvfderiv 𝓘(ℝ, V) χ x) (u x) + χ x • v x) 2
      ((volume : Measure V).restrict D) :=
    ((u.memLpForm.locMemLpFormOn D).cutoff_oneWedge h.isOpen_base hχ hc hs).add
      (v.memLpForm.bdd_smul hχ.continuous.aestronglyMeasurable (C := 1)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (h01 x).1]
          exact (h01 x).2))
  have h2 : MHasWeakExtDeriv 𝓘(ℝ, V) D m1.toLp m2.toLp :=
    ((huv.cutoff_smul hχ hs).mono (subset_univ D) h.isOpen_base).congr_ae h.isLocallyHaarOn_base
      subset_rfl ((LpForm.coeFn_toLp m1).mono fun x hx _ => hx.symm)
      ((LpForm.coeFn_toLp m2).mono fun x hx _ => hx.symm)
  have h3 : ∀ x ∉ tsupport χ, χ x = 0 ∧ mvfderiv 𝓘(ℝ, V) χ x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, mvfderiv_eq_zero_of_notMem_tsupport hx⟩
  have h4 := h.mhasWeakExtDeriv_of_isCompact h2 hc hs
    ((LpForm.coeFn_toLp m1).mono fun x hx hxK => by rw [hx, (h3 x hxK).1, zero_smul])
    ((LpForm.coeFn_toLp m2).mono fun x hx hxK => by
      rw [hx, (h3 x hxK).1, (h3 x hxK).2, zero_smul, add_zero,
        ContinuousAlternatingMap.zero_oneWedge])
  have h5 : IsOpen (O ∩ y ⁻¹' W) := h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen hWo
  refine ⟨O ∩ y ⁻¹' W, ⟨hx₀, hxW⟩, (h4.mono inter_subset_left h5).congr_ae h.isLocallyHaarOn
    inter_subset_left ?_ ?_⟩
  · filter_upwards [h.coeFn_pullWedgeLp u, h.coeFn_pullWedgeLp_of_ae _ (LpForm.coeFn_toLp m1)]
      with x h6 h7 hx
    rw [h6, h7]
    refine pullWedge_congr ?_
    rw [hW _ hx.2, one_smul]
    rfl
  · filter_upwards [h.coeFn_pullWedgeLp v, h.coeFn_pullWedgeLp_of_ae _ (LpForm.coeFn_toLp m2)]
      with x h6 h7 hx
    rw [h6, h7]
    refine pullWedge_congr ?_
    rw [hW _ hx.2, one_smul, mvfderiv_eq_zero_of_eventually_eq_one
      (eventually_of_mem (hWo.mem_nhds hx.2) hW), ContinuousAlternatingMap.zero_oneWedge, zero_add]
    rfl

end IsFibreForm
