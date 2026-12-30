/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.LocallyHaar
import Geomlib.Manifold.Riemannian.MetricInChart

/-!
# Bounds of the derivative of a locally Lipschitz function

A bound of the derivative of a locally Lipschitz function that holds at almost every point holds at
every point. This is needed for sums and products: at a point where `χ` and `χ'` are not
differentiable, the sum `χ + χ'` can be differentiable, and then its derivative is not the sum of
the derivatives, which are `0` there by convention.

## Main statements

* `LipschitzOnWith.fderiv_apply_le_of_ae`: the statement for one direction, on a vector space.
* `MLocallyLipschitzOn.norm_mvfderiv_le_of_ae`: the statement for the norm of the derivative, on a
  manifold with a continuous Riemannian metric.
* `MLocallyLipschitzOn.norm_mvfderiv_add_le`: the derivative of the sum of two functions whose
  derivatives have norm at most `C` and `C'` has norm at most `C + C'` at every point.
-/

open Set Filter MeasureTheory Metric Bundle
open scoped Manifold Topology NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The derivative of the mollification of a Lipschitz function, in the direction `w`, is at most a
bound `B` of the derivative of the function at almost all points of a larger ball. -/
private theorem LipschitzWith.fderiv_mollify_apply_le {μ : Measure E} [μ.IsAddHaarMeasure]
    {g : E → ℝ} {K : ℝ≥0} {x y w : E} {B r : ℝ} (hg : LipschitzWith K g)
    (hB : ∀ᵐ y ∂μ, y ∈ ball x r → lineDeriv ℝ g y w ≤ B) (β : ContDiffBump (0 : E))
    (hβ : β.rOut < r / 2) (hy : y ∈ ball x (r / 2)) : fderiv ℝ (β.mollify μ g) y w ≤ B := by
  rw [hg.fderiv_mollify_apply, β.mollify_apply]
  have h3 : ∀ᵐ t ∂μ, β.normed μ t • lineDeriv ℝ g (y - t) w ≤ β.normed μ t • B := by
    filter_upwards [(quasiMeasurePreserving_sub_left μ y).ae hB] with t ht
    by_cases h0 : β.normed μ t = 0
    · rw [h0, zero_smul, zero_smul]
    refine mul_le_mul_of_nonneg_left (ht ?_) (β.nonneg_normed t)
    have h5 : t ∈ ball (0 : E) β.rOut := by rw [← β.support_normed_eq (μ := μ)]; exact h0
    rw [mem_ball_zero_iff] at h5
    rw [mem_ball, dist_eq_norm] at hy ⊢
    calc ‖y - t - x‖ = ‖(y - x) - t‖ := by rw [sub_right_comm]
      _ ≤ ‖y - x‖ + ‖t‖ := _root_.norm_sub_le _ _
      _ < r / 2 + r / 2 := add_lt_add hy (h5.trans hβ)
      _ = r := add_halves r
  have h4 : Integrable (fun t => β.normed μ t • lineDeriv ℝ g (y - t) w) μ :=
    β.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      β.continuous_normed (hg.locallyIntegrable_lineDeriv w) y
  refine (integral_mono_ae h4 (β.integrable_normed.smul_const B) h3).trans_eq ?_
  rw [integral_smul_const, β.integral_normed, one_smul]

/-- The increments of a Lipschitz function in the direction `w`, for a bound `B` of the derivative
at almost all points of a ball. -/
private theorem LipschitzWith.sub_le_of_ae {μ : Measure E} [μ.IsAddHaarMeasure]
    {g : E → ℝ} {K : ℝ≥0} {x w : E} {B r τ : ℝ} (hg : LipschitzWith K g)
    (hB : ∀ᵐ y ∂μ, y ∈ ball x r → lineDeriv ℝ g y w ≤ B) (hr : 0 < r) (hτ : 0 < τ)
    (hτx : x + τ • w ∈ ball x (r / 2)) : g (x + τ • w) - g x ≤ τ * B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hδr, hKδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < r / 2 ∧ K * δ ≤ ε / 2 := by
    refine ⟨min (r / 4) (ε / (2 * (K + 1))), by positivity,
      (min_le_left _ _).trans_lt (by linarith), ?_⟩
    calc (K : ℝ) * min (r / 4) (ε / (2 * (K + 1))) ≤ (K + 1) * (ε / (2 * (K + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
      _ = ε / 2 := by field_simp
  let β : ContDiffBump (0 : E) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have h4 : ∀ z, |β.mollify μ g z - g z| ≤ ε / 2 := fun z =>
    (Real.dist_eq _ _).symm.trans_le ((hg.dist_mollify_le β z).trans hKδ)
  have hdiff : Differentiable ℝ (β.mollify μ g) :=
    (β.contDiff_mollify hg.continuous.locallyIntegrable).differentiable (by simp)
  have hφ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => β.mollify μ g (x + t • w))
      (fderiv ℝ (β.mollify μ g) (x + t • w) w) t := fun t => by
    have h6 : HasDerivAt (fun t : ℝ => x + t • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x
    exact (hdiff _).hasFDerivAt.comp_hasDerivAt t h6
  obtain ⟨t, ht, h7⟩ := exists_hasDerivAt_eq_slope _ _ hτ
    (continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt).continuousOn fun t _ => hφ t
  have h8 : x + t • w ∈ ball x (r / 2) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hτx ⊢
    rw [abs_of_pos ht.1]
    rw [abs_of_pos hτ] at hτx
    exact (mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg w)).trans_lt hτx
  have h9 := hg.fderiv_mollify_apply_le hB β hδr h8
  rw [h7, sub_zero, zero_smul, add_zero, div_le_iff₀ hτ] at h9
  have h6 := abs_le.1 (h4 (x + τ • w))
  have h7 := abs_le.1 (h4 x)
  linarith

/-- **A bound of the derivative almost everywhere holds everywhere**, for one direction `w`: let `f`
be Lipschitz near `x`, and let `B` be a bound of the derivative in the direction `w` at almost all
points near `x`. If `f` is differentiable at `x`, then `B` is a bound at `x`. -/
theorem LipschitzOnWith.fderiv_apply_le_of_ae {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ}
    {s : Set E} {K : ℝ≥0} {x w : E} {B : ℝ} (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x)
    (hd : DifferentiableAt ℝ f x) (hB : ∀ᵐ y ∂μ, y ∈ s → fderiv ℝ f y w ≤ B) :
    fderiv ℝ f x w ≤ B := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨g, hg, hfg⟩ := (hf.mono hrs).extend_real
  have hBg : ∀ᵐ y ∂μ, y ∈ ball x r → lineDeriv ℝ g y w ≤ B := by
    filter_upwards [hB, hg.ae_differentiableAt (μ := μ)] with y hy hyd hyr
    have h1 : g =ᶠ[𝓝 y] f := eventually_of_mem (isOpen_ball.mem_nhds hyr) fun z hz => (hfg hz).symm
    rw [hyd.lineDeriv_eq_fderiv, h1.fderiv_eq]
    exact hy (hrs hyr)
  have h2 : ∀ᶠ τ : ℝ in 𝓝 0, x + τ • w ∈ ball x (r / 2) := by
    have h3 : ContinuousAt (fun τ : ℝ => x + τ • w) 0 := by fun_prop
    exact h3.eventually_mem (isOpen_ball.mem_nhds (by simpa using hr))
  refine le_of_tendsto (hd.hasFDerivAt.hasLineDerivAt w).tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with τ hτ h6
  have h7 : x + τ • w ∈ ball x r := ball_subset_ball (by linarith) h6
  rw [hfg h7, hfg (mem_ball_self hr), smul_eq_mul, inv_mul_le_iff₀ hτ]
  exact hg.sub_le_of_ae hBg hr hτ h6

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [BorelSpace M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {μ : Measure M} {O U : Set M} {χ χ' : M → ℝ} {x : M}

namespace MLocallyLipschitzOn

/-- **A bound of the derivative almost everywhere holds everywhere.** At a point where `χ` is not
differentiable its derivative is `0` by convention, so there is something to prove only at the
other points. -/
theorem norm_mvfderiv_le_of_ae (hχ : MLocallyLipschitzOn I U χ) (hμ : IsLocallyHaarOn I O μ)
    (hU : IsOpen U) (hUO : U ⊆ O) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ x ∂μ, x ∈ U → ‖mvfderiv I χ x‖ ≤ C) (hx : x ∈ U) : ‖mvfderiv I χ x‖ ≤ C := by
  set e := interiorChartAt I x with he0
  have hxe : x ∈ e.source := mem_interiorChartAt_source x
  have he : IsSmoothChart I e := isSmoothChart_interiorChartAt x
  by_cases hd : DifferentiableAt ℝ (χ ∘ e.symm) (e x)
  swap
  · rwa [mvfderiv_eq_fderiv_comp he χ hxe, fderiv_zero_of_not_differentiableAt hd,
      ContinuousLinearMap.zero_comp, norm_zero]
  -- it is enough to have a bound from above, for every tangent vector
  suffices key : ∀ v : TangentSpace I x, mvfderiv I χ x v ≤ C * ‖v‖ by
    refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun v => ?_
    rw [Real.norm_eq_abs, abs_le']
    refine ⟨key v, ?_⟩
    rw [← map_neg]
    exact (key (-v)).trans_eq (by rw [norm_neg])
  intro v
  let u : E := he.mfderivEquiv hxe v
  have hv : ‖v‖ = √(metricInChart I e (e x) u u) := by
    rw [metricInChart_apply_chart he hxe, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    exact congrArg (fun w : TangentSpace I x => ‖w‖)
      ((he.mfderivEquiv hxe).symm_apply_apply v).symm
  have h4 : mvfderiv I χ x v = fderiv ℝ (χ ∘ e.symm) (e x) u := by
    rw [mvfderiv_eq_fderiv_comp he χ hxe]
    rfl
  rw [h4]
  refine le_of_forall_gt_imp_ge_of_dense fun B hB => ?_
  have hS : IsOpen (chartSet e U) := isOpen_chartSet e hU
  have hxS : e x ∈ chartSet e U := mem_chartSet_of_mem hxe hx
  have h1 : ∀ᶠ y in 𝓝 (e x), C * √(metricInChart I e y u u) < B := by
    have h2 : ContinuousAt (fun y => C * √(metricInChart I e y u u)) (e x) :=
      continuousAt_const.mul (((continuousOn_metricInChart_apply he u u).continuousAt
        (e.open_target.mem_nhds (e.map_source hxe))).sqrt)
    exact h2.eventually_lt continuousAt_const (by rwa [← hv])
  obtain ⟨K, t, ht, hK⟩ := hχ e he hxS
  rw [hS.nhdsWithin_eq hxS] at ht
  refine (hK.mono (inter_subset_left (t := {y | y ∈ chartSet e U ∧
    C * √(metricInChart I e y u u) < B}))).fderiv_apply_le_of_ae (μ := Measure.addHaar)
    (inter_mem ht ((hS.eventually_mem hxS).and h1)) hd ?_
  filter_upwards [(hμ.ae_chart_iff he).1 (hC.mono fun _ h _ => h)] with y hy hyt
  have hyU := hyt.2.1
  rw [fderiv_comp_chart_symm he χ hyU.1]
  calc mvfderiv I χ (e.symm y) (chartDerivSymm I e y u)
      ≤ ‖mvfderiv I χ (e.symm y)‖ * ‖chartDerivSymm I e y u‖ :=
        (le_abs_self _).trans (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ C * ‖chartDerivSymm I e y u‖ :=
        mul_le_mul_of_nonneg_right (hy ⟨hyU.1, hUO hyU.2⟩ hyU.2) (norm_nonneg _)
    _ = C * √(metricInChart I e y u u) := by
        rw [metricInChart_self, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ B := hyt.2.2.le

/-- **The derivative of a sum** has norm at most `C + C'` at every point, also at the points where
the two functions are not differentiable. -/
theorem norm_mvfderiv_add_le [SecondCountableTopology M] (hχ : MLocallyLipschitzOn I U χ)
    (hχ' : MLocallyLipschitzOn I U χ') (hμ : IsLocallyHaarOn I O μ) (hU : IsOpen U) (hUO : U ⊆ O)
    {C C' : ℝ} (hC : ∀ x ∈ U, ‖mvfderiv I χ x‖ ≤ C) (hC' : ∀ x ∈ U, ‖mvfderiv I χ' x‖ ≤ C')
    (hx : x ∈ U) : ‖mvfderiv I (fun x => χ x + χ' x) x‖ ≤ C + C' := by
  refine (hχ.add hχ').norm_mvfderiv_le_of_ae hμ hU hUO
    (add_nonneg ((norm_nonneg _).trans (hC x hx)) ((norm_nonneg _).trans (hC' x hx))) ?_ hx
  filter_upwards [hμ.ae_mdifferentiableAt hU hχ, hμ.ae_mdifferentiableAt hU hχ'] with y h h' hy
  have h1 : mvfderiv I (fun x => χ x + χ' x) y = mvfderiv I χ y + mvfderiv I χ' y :=
    mfderiv_add (h hy) (h' hy)
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add (hC y hy) (hC' y hy))

end MLocallyLipschitzOn
