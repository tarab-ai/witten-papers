/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.Mollify
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Mollifications converge in `L^1`

For an integrable function `u` with values in a Banach space and bump functions `β_k` whose supports
shrink to `0`, the convolutions `β_k ⋆ u` converge to `u` in `L^1`
(`ContDiffBump.tendsto_lintegral_mollify_sub`).

The proof: convolution with a normed bump function does not increase the `L^1` norm; for a
continuous function with compact support the convergence is uniform; these functions are dense.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Convolution ENNReal

namespace ContDiffBump

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

theorem lintegral_eNorm_normed (β : ContDiffBump (0 : E)) : ∫⁻ x, ‖β.normed μ x‖ₑ ∂μ = 1 := by
  have h := ofReal_integral_norm_eq_lintegral_eNorm (β.integrable_normed (μ := μ))
  rw [← h]
  simp_rw [Real.norm_of_nonneg (β.nonneg_normed _)]
  rw [β.integral_normed, ENNReal.ofReal_one]

/-- Convolution with a normed bump function does not increase the `L^1` norm. -/
theorem lintegral_eNorm_convolution_le (β : ContDiffBump (0 : E)) {u : E → G}
    (hu : AEStronglyMeasurable u μ) :
    ∫⁻ x, ‖(β.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x‖ₑ ∂μ ≤ ∫⁻ x, ‖u x‖ₑ ∂μ := by
  have hm : AEMeasurable (fun p : E × E => ‖β.normed μ p.2‖ₑ * ‖u (p.1 - p.2)‖ₑ) (μ.prod μ) :=
    (β.continuous_normed.measurable.comp measurable_snd).eNorm.aemeasurable.mul
      ((hu.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).eNorm)
  calc ∫⁻ x, ‖(β.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x‖ₑ ∂μ
      ≤ ∫⁻ x, ∫⁻ t, ‖β.normed μ t‖ₑ * ‖u (x - t)‖ₑ ∂μ ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [convolution_def]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
        simp only [ContinuousLinearMap.lsmul_apply, eNorm_smul, le_refl]
    _ = ∫⁻ t, ∫⁻ x, ‖β.normed μ t‖ₑ * ‖u (x - t)‖ₑ ∂μ ∂μ := lintegral_lintegral_swap hm
    _ = ∫⁻ t, ‖β.normed μ t‖ₑ * ∫⁻ x, ‖u x‖ₑ ∂μ ∂μ := by
        refine lintegral_congr fun t => ?_
        rw [lintegral_const_mul' _ _ eNorm_ne_top, lintegral_sub_right_eq_self (fun x => ‖u x‖ₑ) t]
    _ = ∫⁻ x, ‖u x‖ₑ ∂μ := by
        rw [lintegral_mul_const _ β.continuous_normed.measurable.eNorm, lintegral_eNorm_normed,
          one_mul]

/-- Mollification does not increase the `L^1` norm. -/
theorem lintegral_eNorm_mollify_le (β : ContDiffBump (0 : E)) {u : E → G}
    (hu : AEStronglyMeasurable u μ) : ∫⁻ x, ‖β.mollify μ u x‖ₑ ∂μ ≤ ∫⁻ x, ‖u x‖ₑ ∂μ :=
  β.lintegral_eNorm_convolution_le hu

variable [CompleteSpace G]

/-- **Mollifications converge in `L^1`.** -/
theorem tendsto_lintegral_convolution_sub {ι : Type*} {l : Filter ι} {β : ι → ContDiffBump (0 : E)}
    (hβ : Tendsto (fun i => (β i).rOut) l (𝓝 0)) {u : E → G} (hu : Integrable u μ) :
    Tendsto (fun i => ∫⁻ x, ‖((β i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x - u x‖ₑ ∂μ)
      l (𝓝 0) := by
  have := FiniteDimensional.proper_real E
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε4 : ε / 4 ≠ 0 := (ENNReal.div_pos hε.ne' (by simp)).ne'
  obtain ⟨g, hgc, hgu, hg, hgi⟩ := hu.exists_hasCompactSupport_lintegral_sub_le hε4
  -- uniform convergence for `g`
  set K := cthickening 1 (tsupport g)
  have hK : IsCompact K := hgc.isCompact.cthickening
  have hKfin : μ K ≠ ⊤ := hK.measure_lt_top.ne
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * μ K ≤ ε / 4 := by
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨1, one_pos, le_top.trans_eq (ENNReal.top_div_of_ne_top (by simp)).symm⟩
    · refine ⟨(ε / 4 / (μ K + 1)).toReal, ENNReal.toReal_pos ?_ ?_, ?_⟩
      · exact (ENNReal.div_pos hε4 (by simp [hKfin])).ne'
      · exact (ENNReal.div_lt_top (ENNReal.div_lt_top hεt (by simp)).ne (by simp)).ne
      · rw [ENNReal.ofReal_toReal
          (ENNReal.div_lt_top (ENNReal.div_lt_top hεt (by simp)).ne (by simp)).ne]
        calc ε / 4 / (μ K + 1) * μ K ≤ ε / 4 / (μ K + 1) * (μ K + 1) := by
              gcongr
              exact le_self_add
          _ = ε / 4 := ENNReal.div_mul_cancel (by simp) (by simp [hKfin])
  obtain ⟨r, hr, hgr⟩ :=
    Metric.uniformContinuous_iff.1 (hgc.uniformContinuous_of_continuous hg) δ hδ
  have hev : ∀ᶠ i in l, (β i).rOut < min r 1 := hβ.eventually_lt_const (lt_min hr one_pos)
  filter_upwards [hev] with i hi
  set c : (E → G) → E → G := fun w => (β i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w
  have hce : ∀ w : E → G, LocallyIntegrable w μ → ConvolutionExists ((β i).normed μ) w
      (ContinuousLinearMap.lsmul ℝ ℝ) μ := fun w hw =>
    (β i).hasCompactSupport_normed.convolutionExists_left _ (β i).continuous_normed hw
  have hsplit : ∀ x, c u x - u x = c (u - g) x + (c g x - g x) + (g x - u x) := by
    intro x
    have h1 : c u x = c (u - g) x + c g x := by
      have h2 := ConvolutionExistsAt.distrib_add (hce (u - g) (hu.sub hgi).locallyIntegrable x)
        (hce g hgi.locallyIntegrable x)
      rw [sub_add_cancel] at h2
      exact h2
    rw [h1]
    abel
  have b2 : ∫⁻ x, ‖c g x - g x‖ₑ ∂μ ≤ ε / 4 := by
    refine le_trans ?_ hδK
    rw [← setLIntegral_const, ← lintegral_indicator hK.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← dist_eq_norm]
      refine ContDiffBump.dist_normed_convolution_le hg.aestronglyMeasurable fun y hy => (hgr ?_).le
      exact (mem_ball.1 hy).trans (hi.trans_le (min_le_left _ _))
    · have h0 : g x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hh => hx (self_subset_cthickening _ hh)
      have h1 : c g x = 0 := by
        by_contra hne
        obtain ⟨a, ha, b, hb, hab⟩ := support_convolution_subset _ (Function.mem_support.2 hne)
        rw [(β i).support_normed_eq] at ha
        refine hx (mem_cthickening_of_dist_le x b _ _ (subset_tsupport _ hb) ?_)
        rw [← hab]
        simpa [dist_eq_norm] using
          ((mem_ball_zero_iff.1 ha).trans (hi.trans_le (min_le_right _ _))).le
      simp [h0, h1]
  have b1 : ∫⁻ x, ‖c (u - g) x‖ₑ ∂μ ≤ ε / 4 :=
    ((β i).lintegral_eNorm_convolution_le (hu.sub hgi).aestronglyMeasurable).trans hgu
  have b3 : ∫⁻ x, ‖g x - u x‖ₑ ∂μ ≤ ε / 4 := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) hgu
    exact eNorm_sub_rev _ _
  have mg : AEMeasurable (fun x => ‖c g x - g x‖ₑ) μ :=
    (((β i).hasCompactSupport_normed.continuous_convolution_left _ (β i).continuous_normed
      hgi.locallyIntegrable).sub hg).eNorm.aemeasurable
  have mu : AEMeasurable (fun x => ‖g x - u x‖ₑ) μ :=
    (hg.aestronglyMeasurable.sub hu.aestronglyMeasurable).eNorm
  calc ∫⁻ x, ‖c u x - u x‖ₑ ∂μ
      ≤ ∫⁻ x, (‖c (u - g) x‖ₑ + ‖c g x - g x‖ₑ + ‖g x - u x‖ₑ) ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [hsplit x]
        exact (eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _)
    _ = ∫⁻ x, ‖c (u - g) x‖ₑ ∂μ + ∫⁻ x, ‖c g x - g x‖ₑ ∂μ + ∫⁻ x, ‖g x - u x‖ₑ ∂μ := by
        rw [lintegral_add_right' _ mu, lintegral_add_right' _ mg]
    _ ≤ ε / 4 + ε / 4 + ε / 4 := add_le_add (add_le_add b1 b2) b3
    _ ≤ ε / 4 + ε / 4 + ε / 4 + ε / 4 := le_self_add
    _ = ε := by
        rw [ENNReal.div_eq_inv_mul, ← add_mul, ← add_mul, ← add_mul]
        have : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ + 4⁻¹ + 4⁻¹ = 1 := by
          rw [show (4 : ℝ≥0∞)⁻¹ + 4⁻¹ + 4⁻¹ + 4⁻¹ = 4 * 4⁻¹ by ring]
          exact ENNReal.mul_inv_cancel (by simp) (by simp)
        rw [this, one_mul]

/-- **Mollifications converge in `L^1`**, stated for `ContDiffBump.mollify`. -/
theorem tendsto_lintegral_mollify_sub {ι : Type*} {l : Filter ι} {β : ι → ContDiffBump (0 : E)}
    (hβ : Tendsto (fun i => (β i).rOut) l (𝓝 0)) {u : E → G} (hu : Integrable u μ) :
    Tendsto (fun i => ∫⁻ x, ‖(β i).mollify μ u x - u x‖ₑ ∂μ) l (𝓝 0) :=
  tendsto_lintegral_convolution_sub hβ hu

end ContDiffBump
