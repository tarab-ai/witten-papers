/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Mollify

/-!
# The weak exterior derivative and Lipschitz functions

* `HasWeakExtDeriv.integral_lipschitz`: in the definition of the weak derivative the test functions
  may be Lipschitz functions with compact support.
* `HasWeakExtDeriv.lipschitz_smul`: **the product rule** `d(χ ω) = dχ ∧ ω + χ dω` for a function `χ`
  which is locally Lipschitz on `U`; `dχ` is the derivative of `χ`, which exists almost everywhere
  by Rademacher's theorem.
-/

open MeasureTheory Set Filter Metric
open ContinuousAlternatingMap (oneWedge oneWedgeL oneWedge_smul smul_oneWedge add_oneWedge
  norm_oneWedge_le)
open scoped Topology NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ} [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {U : Set E} {μ : Measure E} {ω : E → E [⋀^Fin n]→L[ℝ] F} {η : E → E [⋀^Fin (n + 1)]→L[ℝ] F}

/-- **Rademacher's theorem** for a locally Lipschitz function on an open set. -/
theorem LocallyLipschitzOn.ae_differentiableAt [μ.IsAddHaarMeasure] {χ : E → ℝ} (hU : IsOpen U)
    (hχ : LocallyLipschitzOn U χ) : ∀ᵐ x ∂μ, x ∈ U → DifferentiableAt ℝ χ x := by
  have := FiniteDimensional.proper_real E
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  simp only [Classical.not_imp, mem_ofPred_eq] at hx
  obtain ⟨c, s, hs, hcs⟩ := hχ hx.1
  rw [hU.nhdsWithin_eq hx.1] at hs
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hs
  have h1 := (hcs.mono hball).ae_differentiableWithinAt (μ := μ) measurableSet_ball
  rw [ae_restrict_iff' measurableSet_ball, ae_iff] at h1
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds x hr), measure_mono_null (fun y hy => ?_) h1⟩
  simp only [Classical.not_imp, mem_ofPred_eq, mem_inter_iff] at hy ⊢
  exact ⟨hy.2, fun hd => hy.1.2 (hd.differentiableAt (isOpen_ball.mem_nhds hy.2))⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The product of a test function on `U` and a function which is locally Lipschitz on `U` is
Lipschitz. -/
theorem IsTestFunction.exists_lipschitzWith_mul {φ χ : E → ℝ} (hU : IsOpen U)
    (hφ : IsTestFunction U φ) (hχ : LocallyLipschitzOn U χ) :
    ∃ C, LipschitzWith C fun x => φ x * χ x := by
  have := FiniteDimensional.proper_real E
  obtain ⟨δ, hδ, hδU⟩ :=
    hφ.hasCompactSupport.isCompact.exists_cthickening_subset_open hU hφ.tsupport_subset
  set K' := cthickening δ (tsupport φ)
  have hK' : IsCompact K' := hφ.hasCompactSupport.isCompact.cthickening
  obtain ⟨c, hc⟩ := (hχ.mono hδU).exists_lipschitzOnWith_of_compact hK'
  obtain ⟨a, ha⟩ := hφ.contDiff.lipschitzWith_of_hasCompactSupport hφ.hasCompactSupport (by simp)
  obtain ⟨B, hB⟩ := hφ.contDiff.continuous.bounded_above_of_compact_support hφ.hasCompactSupport
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn hc.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hsub : tsupport φ ⊆ K' := self_subset_cthickening _
  have hz : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  -- one point near the support, the other one far from it
  have far : ∀ x ∈ tsupport φ, ∀ y ∉ K', |φ x * χ x| ≤ B * |M| / δ * dist x y := by
    intro x hx y hy
    have h1 : δ < dist x y := by
      by_contra h
      exact hy (mem_cthickening_of_dist_le y x δ _ hx (by rw [dist_comm]; exact not_lt.1 h))
    have h2 : |φ x * χ x| ≤ B * |M| := by
      rw [abs_mul]
      exact mul_le_mul (hB x) ((hM x (hsub hx)).trans (le_abs_self M)) (abs_nonneg _) hB0
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left h1.le (by positivity)
  have hC : 0 ≤ B * c + |M| * a + B * |M| / δ := by positivity
  refine ⟨⟨_, hC⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change dist (φ x * χ x) (φ y * χ y) ≤ (B * c + |M| * a + B * |M| / δ) * dist x y
  have hd := dist_nonneg (x := x) (y := y)
  have p1 : 0 ≤ B * c * dist x y := by positivity
  have p2 : 0 ≤ |M| * a * dist x y := by positivity
  have p3 : 0 ≤ B * |M| / δ * dist x y := by positivity
  rw [Real.dist_eq, add_mul, add_mul]
  by_cases hx : x ∈ K' <;> by_cases hy : y ∈ K'
  · have e : φ x * χ x - φ y * χ y = φ x * (χ x - χ y) + χ y * (φ x - φ y) := by ring
    have h1 : |φ x * (χ x - χ y)| ≤ B * (c * dist x y) := by
      rw [abs_mul]
      exact mul_le_mul (hB x) (hc.dist_le_mul x hx y hy) (abs_nonneg _) hB0
    have h2 : |χ y * (φ x - φ y)| ≤ |M| * (a * dist x y) := by
      rw [abs_mul]
      exact mul_le_mul ((hM y hy).trans (le_abs_self M)) (ha.dist_le_mul x y) (abs_nonneg _)
        (abs_nonneg _)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  · rw [hz y fun h => hy (hsub h), zero_mul, sub_zero]
    by_cases hxs : x ∈ tsupport φ
    · linarith [far x hxs y hy]
    · rw [hz x hxs, zero_mul, abs_zero]; linarith
  · rw [hz x fun h => hx (hsub h), zero_mul, zero_sub, abs_neg]
    by_cases hys : y ∈ tsupport φ
    · have := far y hys x hx
      rw [dist_comm] at this
      linarith
    · rw [hz y hys, zero_mul, abs_zero]; linarith
  · rw [hz x fun h => hx (hsub h), hz y fun h => hy (hsub h)]
    simp only [zero_mul, sub_zero, abs_zero]
    linarith

namespace HasWeakExtDeriv

/-- The test functions may be Lipschitz functions with compact support in `U`. -/
theorem integral_lipschitz [μ.IsAddHaarMeasure] (h : HasWeakExtDeriv U ω η μ) {φ : E → ℝ}
    {C : ℝ≥0} (hφ : LipschitzWith C φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ U) :
    ∫ x, φ x • η x ∂μ = -∫ x, oneWedge (fderiv ℝ φ x) (ω x) ∂μ := by
  obtain ⟨ψ, K, B, hK, hKU, hψ, hψK, hB, hC, hlim, hdlim⟩ :=
    hφ.exists_testFunction_seq μ hc h.isOpen hsub
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  have I1 : Integrable (fun x => B * ‖K.indicator η x‖) μ :=
    ((integrable_indicator_iff hK.measurableSet).2
      (h.locallyIntegrableOn_deriv.integrableOn_compact_subset hKU hK)).norm.const_mul B
  have I2 : Integrable (fun x => (n + 1) * (C * ‖K.indicator ω x‖)) μ :=
    (((integrable_indicator_iff hK.measurableSet).2
      (h.locallyIntegrableOn.integrableOn_compact_subset hKU hK)).norm.const_mul
        (C : ℝ)).const_mul _
  have T1 : Tendsto (fun k => ∫ x, ψ k x • η x ∂μ) atTop (𝓝 (∫ x, φ x • η x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun k => (integrable_smul h.locallyIntegrableOn_deriv (hψ k)).aestronglyMeasurable) I1
      (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => (hlim x).smul_const _)
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, norm_smul]
      exact mul_le_mul_of_nonneg_right (hB k x) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport fun hh => hx (hψK k hh), zero_smul, norm_zero]
      positivity
  have T2 : Tendsto (fun k => ∫ x, oneWedge (fderiv ℝ (ψ k) x) (ω x) ∂μ) atTop
      (𝓝 (∫ x, oneWedge (fderiv ℝ φ x) (ω x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun k => (integrable_oneWedge h.locallyIntegrableOn (hψ k)).aestronglyMeasurable) I2
      (fun k => Eventually.of_forall fun x => ?_) ?_
    · by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        refine (norm_oneWedge_le _ _).trans ?_
        gcongr
        exact hC k x
      · have h0 : fderiv ℝ (ψ k) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hh => hx (hψK k (tsupport_fderiv_subset ℝ hh))
        rw [h0, ContinuousAlternatingMap.zero_oneWedge, norm_zero]
        positivity
    · filter_upwards [hdlim] with x hx
      exact (((oneWedgeL E F n).flip (ω x)).continuous.tendsto _).comp hx
  refine tendsto_nhds_unique T1 (T2.neg.congr fun k => ?_)
  exact (h.integral_smul_eq _ (hψ k)).symm

/-- **Product rule** `d(χ ω) = dχ ∧ ω + χ dω` for a function `χ`, locally Lipschitz on `U`. -/
theorem lipschitz_smul [μ.IsAddHaarMeasure] (h : HasWeakExtDeriv U ω η μ) {χ : E → ℝ}
    (hχ : LocallyLipschitzOn U χ) :
    HasWeakExtDeriv U (fun x => χ x • ω x)
      (fun x => oneWedge (fderiv ℝ χ x) (ω x) + χ x • η x) μ := by
  have hU := h.isOpen
  have hcont : ContinuousOn χ U := hχ.continuousOn
  have L1 : LocallyIntegrableOn (fun x => χ x • ω x) U μ :=
    h.locallyIntegrableOn.bilin_continuousOn (ContinuousLinearMap.lsmul ℝ ℝ) hU hcont
  have L2 : LocallyIntegrableOn (fun x => χ x • η x) U μ :=
    h.locallyIntegrableOn_deriv.bilin_continuousOn (ContinuousLinearMap.lsmul ℝ ℝ) hU hcont
  have L3 : LocallyIntegrableOn (fun x => oneWedge (fderiv ℝ χ x) (ω x)) U μ := by
    intro x hx
    obtain ⟨c, s, hs, hcs⟩ := hχ hx
    obtain ⟨t, ht, hωt⟩ := h.locallyIntegrableOn x hx
    rw [hU.nhdsWithin_eq hx] at hs ht ⊢
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hs ht)
    refine ⟨ball x r, ball_mem_nhds x hr, ?_⟩
    have hωb : IntegrableOn ω (ball x r) μ := hωt.mono_set fun y hy => (hball hy).2
    refine Integrable.mono' ((hωb.norm.const_mul (c : ℝ)).const_mul (n + 1 : ℝ)) ?_ ?_
    · exact (oneWedgeL E F n).aestronglyMeasurable_comp₂
        (measurable_fderiv ℝ χ).aestronglyMeasurable hωb.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      refine (norm_oneWedge_le _ _).trans ?_
      gcongr
      exact norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hy)
        (hcs.mono fun z hz => (hball hz).1)
  refine ⟨hU, L1, L3.add L2, fun φ hφ => ?_⟩
  obtain ⟨C, hC⟩ := hφ.exists_lipschitzWith_mul hU hχ
  have e1 := h.integral_lipschitz hC hφ.hasCompactSupport.mul_right
    (tsupport_mul_subset_left.trans hφ.tsupport_subset)
  have hdiff := hχ.ae_differentiableAt (μ := μ) hU
  have e2 : ∀ᵐ x ∂μ, oneWedge (fderiv ℝ (fun x => φ x * χ x) x) (ω x) =
      φ x • oneWedge (fderiv ℝ χ x) (ω x) + oneWedge (fderiv ℝ φ x) (χ x • ω x) := by
    filter_upwards [hdiff] with x hx
    by_cases hxU : x ∈ U
    · rw [fderiv_fun_mul (hφ.contDiff.differentiable (by simp) x) (hx hxU), add_oneWedge,
        smul_oneWedge, smul_oneWedge, oneWedge_smul]
    · have h1 : x ∉ tsupport φ := fun hh => hxU (hφ.tsupport_subset hh)
      have h2 : fderiv ℝ φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hh => h1 (tsupport_fderiv_subset ℝ hh)
      have h3 : fderiv ℝ (fun x => φ x * χ x) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hh =>
          h1 (tsupport_mul_subset_left (tsupport_fderiv_subset ℝ hh))
      rw [h2, h3, image_eq_zero_of_notMem_tsupport h1]
      simp
  rw [integral_congr_ae e2, integral_add (integrable_smul L3 hφ) (integrable_oneWedge L1 hφ)] at e1
  simp_rw [smul_add, ← mul_smul]
  have I2 := integrable_smul L2 hφ
  simp_rw [← mul_smul] at I2
  rw [integral_add (integrable_smul L3 hφ) I2, e1]
  abel

end HasWeakExtDeriv
