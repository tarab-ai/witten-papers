/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.MollifyL1
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Mollification in `L^p`

Let `u : E → G` be in `L^p`, `1 ≤ p < ∞`, on a finite-dimensional space `E` with a Haar measure. The
convolution with a normed bump function `β` does not increase the `L^p` norm, and it converges to
`u` in `L^p` if the radii of the bump functions tend to zero. The theorems are stated for Mathlib's
convolution; `β.mollify μ u` is the same function by definition.

## Main results

* `ContDiffBump.eLpNorm_convolution_le`: `‖β ⋆ u‖_p ≤ ‖u‖_p`.
* `ContDiffBump.eLpNorm_convolution_sub_rpow_le`: `‖β ⋆ u - u‖_p ^ p` is at most the mean of
  `‖u (· - t) - u‖_p ^ p` with the weight `β t`.
* `ContDiffBump.tendsto_eLpNorm_convolution_sub`: **mollifications converge in `L^p`.**
* `MeasureTheory.MemLp.tendsto_eLpNorm_comp_sub`: translations are continuous in `L^p`.
* `MeasureTheory.tendsto_eLpNorm_sub_of_dominated`: dominated convergence in `L^p`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Appendix C.5.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Convolution ENNReal

/-- The integral of the `p`-th power of the norm is at most the `p`-th power of the `L^p` norm; it
is equal to it if the function is measurable. -/
theorem lintegral_eNorm_rpow_le_eLpNorm_rpow {α G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (u : α → G) :
    ∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ ≤ eLpNorm u p μ ^ p.toReal := by
  have h0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp).ne' hp'
  by_cases hu : AEStronglyMeasurable u μ
  · rw [eLpNorm_eq_eLpNorm' (one_pos.trans_le hp).ne' hp' hu,
      lintegral_rpow_eNorm_eq_rpow_eLpNorm' h0]
  · rw [eLpNorm_of_not_aestronglyMeasurable hu, ENNReal.top_rpow_of_pos h0]
    exact le_top

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup G]
  {p : ℝ≥0∞} {u : E → G}

/-- **Translations are continuous in `L^p`.** -/
theorem MeasureTheory.MemLp.tendsto_eLpNorm_comp_sub (hu : MemLp u p μ) (hp : 1 ≤ p)
    (hp' : p ≠ ∞) : Tendsto (fun t => eLpNorm (fun x => u (x - t) - u x) p μ) (𝓝 0) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have := FiniteDimensional.proper_real E
  let g : E → C(E, E) := fun t => ⟨fun x => x - t, by fun_prop⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun q : E × E => q.2 - q.1
    fun_prop)
  have hgm (t : E) : MeasurePreserving (g t) μ μ := measurePreserving_sub_right μ t
  have h1 := Filter.Tendsto.compMeasurePreservingLp (f := fun _ : E => hu.toLp u)
    (tendsto_const_nhds (x := hu.toLp u) (f := 𝓝 (0 : E))) (hg.tendsto 0) hgm (hgm 0) hp'
  have h2 : (fun x => u (g 0 x)) = u := funext fun x => congrArg u (sub_zero x)
  have h3 : Lp.compMeasurePreserving (g 0) (hgm 0) (hu.toLp u) = hu.toLp u := by
    rw [Lp.toLp_compMeasurePreserving]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => congrFun h2 x)
  rw [h3] at h1
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun t x => u (x - t))
    (fun t => hu.comp_measurePreserving (hgm t)) u hu).1 h1

namespace ContDiffBump

variable (β : ContDiffBump (0 : E))

/-- Jensen's inequality for the probability measure with the density `β`. -/
private theorem rpow_lintegral_le (hp : 1 ≤ p) (hp' : p ≠ ∞) {g : E → G}
    (hg : AEStronglyMeasurable g μ) :
    (∫⁻ t, ‖β.normed μ t‖ₑ * ‖g t‖ₑ ∂μ) ^ p.toReal ≤
      ∫⁻ t, ‖β.normed μ t‖ₑ * ‖g t‖ₑ ^ p.toReal ∂μ := by
  have h0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp).ne' hp'
  have hβ : AEMeasurable (fun t => ‖β.normed μ t‖ₑ) μ :=
    β.continuous_normed.measurable.eNorm.aemeasurable
  set ν := μ.withDensity fun t => ‖β.normed μ t‖ₑ with hν
  have : IsProbabilityMeasure ν :=
    ⟨by rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      β.lintegral_eNorm_normed]⟩
  have hgν : AEStronglyMeasurable g ν := hg.mono_ac (withDensity_absolutelyContinuous _ _)
  have h1 : ∫⁻ t, ‖β.normed μ t‖ₑ * ‖g t‖ₑ ∂μ = eLpNorm g 1 ν := by
    rw [eLpNorm_one_eq_lintegral_eNorm hgν, hν, lintegral_withDensity_eq_lintegral_mul₀ hβ hg.eNorm]
    rfl
  have h2 : ∫⁻ t, ‖β.normed μ t‖ₑ * ‖g t‖ₑ ^ p.toReal ∂μ = eLpNorm g p ν ^ p.toReal := by
    rw [eLpNorm_eq_eLpNorm' (one_pos.trans_le hp).ne' hp' hgν,
      ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' h0, hν,
      lintegral_withDensity_eq_lintegral_mul₀ hβ (hg.eNorm.pow_const _)]
    rfl
  rw [h1, h2]
  gcongr
  exact eLpNorm_le_eLpNorm_of_exponent_le hp

/-- Minkowski's inequality in the form used below: if `‖F x‖` is at most the mean of `‖g (x, t)‖`
with the weight `β t`, then `‖F‖_p ^ p` is at most the mean of `‖g (·, t)‖_p ^ p`. -/
theorem eLpNorm_rpow_le_lintegral (hp : 1 ≤ p) (hp' : p ≠ ∞) {g : E × E → G}
    (hg : AEStronglyMeasurable g (μ.prod μ)) {F : E → G} (hF : AEStronglyMeasurable F μ)
    (h : ∀ x, ‖F x‖ₑ ≤ ∫⁻ t, ‖β.normed μ t‖ₑ * ‖g (x, t)‖ₑ ∂μ) :
    eLpNorm F p μ ^ p.toReal ≤
      ∫⁻ t, ‖β.normed μ t‖ₑ * eLpNorm (fun x => g (x, t)) p μ ^ p.toReal ∂μ := by
  have h0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp).ne' hp'
  have hm : AEMeasurable (fun q : E × E => ‖β.normed μ q.2‖ₑ * ‖g q‖ₑ ^ p.toReal) (μ.prod μ) :=
    (β.continuous_normed.measurable.comp measurable_snd).eNorm.aemeasurable.mul
      (hg.eNorm.pow_const _)
  calc eLpNorm F p μ ^ p.toReal = ∫⁻ x, ‖F x‖ₑ ^ p.toReal ∂μ := by
        rw [eLpNorm_eq_eLpNorm' (one_pos.trans_le hp).ne' hp' hF,
          lintegral_rpow_eNorm_eq_rpow_eLpNorm' h0]
    _ ≤ ∫⁻ x, ∫⁻ t, ‖β.normed μ t‖ₑ * ‖g (x, t)‖ₑ ^ p.toReal ∂μ ∂μ := by
        refine lintegral_mono_ae (hg.prodMk_left.mono fun x hx => ?_)
        exact (ENNReal.rpow_le_rpow (h x) h0.le).trans (β.rpow_lintegral_le hp hp' hx)
    _ = ∫⁻ t, ∫⁻ x, ‖β.normed μ t‖ₑ * ‖g (x, t)‖ₑ ^ p.toReal ∂μ ∂μ := lintegral_lintegral_swap hm
    _ ≤ _ := by
        refine lintegral_mono fun t => ?_
        rw [lintegral_const_mul' _ _ eNorm_ne_top]
        gcongr
        exact lintegral_eNorm_rpow_le_eLpNorm_rpow hp hp' _

variable [NormedSpace ℝ G]

theorem aestronglyMeasurable_convolution (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (β.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) μ := by
  have h1 : AEStronglyMeasurable (fun q : E × E => β.normed μ q.2 • u (q.1 - q.2)) (μ.prod μ) :=
    (β.continuous_normed.comp continuous_snd).aestronglyMeasurable.smul
      (hu.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ))
  exact h1.integral_prod_right'

/-- **Convolution with a normed bump function does not increase the `L^p` norm.** -/
theorem eLpNorm_convolution_le (hp : 1 ≤ p) (hp' : p ≠ ∞) (u : E → G) :
    eLpNorm (β.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) p μ ≤ eLpNorm u p μ := by
  by_cases hu : AEStronglyMeasurable u μ
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hu]
    exact le_top
  have h0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp).ne' hp'
  rw [← ENNReal.rpow_le_rpow_iff h0]
  refine (β.eLpNorm_rpow_le_lintegral hp hp' (g := fun q => u (q.1 - q.2))
    (hu.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ))
    (β.aestronglyMeasurable_convolution hu) fun x => ?_).trans_eq ?_
  · rw [convolution_def]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun t => ?_)
    rw [ContinuousLinearMap.lsmul_apply, eNorm_smul]
  · have h1 (t : E) : eLpNorm (fun x => u (x - t)) p μ = eLpNorm u p μ :=
      eLpNorm_comp_measurePreserving hu (measurePreserving_sub_right μ t)
    simp only [h1]
    rw [lintegral_mul_const _ β.continuous_normed.measurable.eNorm, β.lintegral_eNorm_normed,
      one_mul]

theorem memLp_convolution (hp : 1 ≤ p) (hp' : p ≠ ∞) (hu : MemLp u p μ) :
    MemLp (β.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) p μ :=
  (memLp_iff_eLpNorm_of_pos (one_pos.trans_le hp)).2
    ((β.eLpNorm_convolution_le hp hp' u).trans_lt hu.eLpNorm_lt_top)

variable [CompleteSpace G]

/-- The distance of `u` and its mollification in `L^p`: its `p`-th power is at most the mean of
`‖u (· - t) - u‖_p ^ p` with the weight `β t`. -/
theorem eLpNorm_convolution_sub_rpow_le (hp : 1 ≤ p) (hp' : p ≠ ∞) (hu : MemLp u p μ) :
    eLpNorm (β.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u - u) p μ ^ p.toReal ≤
      ∫⁻ t, ‖β.normed μ t‖ₑ * eLpNorm (fun x => u (x - t) - u x) p μ ^ p.toReal ∂μ := by
  have hum := hu.aestronglyMeasurable
  refine β.eLpNorm_rpow_le_lintegral hp hp' (g := fun q => u (q.1 - q.2) - u q.1)
    ((hum.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).sub hum.comp_fst)
    ((β.aestronglyMeasurable_convolution hum).sub hum) fun x => ?_
  have h0 : ConvolutionExistsAt (β.normed μ) u x (ContinuousLinearMap.lsmul ℝ ℝ) μ :=
    β.hasCompactSupport_normed.convolutionExists_left _ β.continuous_normed
      (hu.locallyIntegrable hp) x
  have h1 : Integrable (fun t => β.normed μ t • u (x - t)) μ := h0
  have h2 : Integrable (fun t => β.normed μ t • u x) μ := β.integrable_normed.smul_const _
  have h3 : (β.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u - u) x =
      ∫ t, β.normed μ t • (u (x - t) - u x) ∂μ := by
    simp only [smul_sub]
    rw [integral_sub h1 h2, integral_smul_const, β.integral_normed, one_smul]
    rfl
  rw [h3]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun t => ?_)
  rw [eNorm_smul]

/-- If all translations by vectors of the support of `β` move `u` by at most `ε` in `L^p`, so does
the mollification. -/
theorem eLpNorm_convolution_sub_le (hp : 1 ≤ p) (hp' : p ≠ ∞) (hu : MemLp u p μ) {ε : ℝ≥0∞}
    (h : ∀ t ∈ ball (0 : E) β.rOut, eLpNorm (fun x => u (x - t) - u x) p μ ≤ ε) :
    eLpNorm (β.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u - u) p μ ≤ ε := by
  have h0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp).ne' hp'
  rw [← ENNReal.rpow_le_rpow_iff h0]
  refine (β.eLpNorm_convolution_sub_rpow_le hp hp' hu).trans ?_
  calc _ ≤ ∫⁻ t, ‖β.normed μ t‖ₑ * ε ^ p.toReal ∂μ := by
        refine lintegral_mono fun t => ?_
        by_cases ht : t ∈ ball (0 : E) β.rOut
        · gcongr
          exact h t ht
        · have h1 : β.normed μ t = 0 := by
            rw [← Function.notMem_support, β.support_normed_eq]
            exact ht
          simp only [h1, eNorm_zero, zero_mul, le_refl]
    _ = ε ^ p.toReal := by
        rw [lintegral_mul_const _ β.continuous_normed.measurable.eNorm, β.lintegral_eNorm_normed,
          one_mul]

omit β in
/-- **Mollifications converge in `L^p`**, `1 ≤ p < ∞`, if the outer radii of the bump functions tend
to zero. -/
theorem tendsto_eLpNorm_convolution_sub {ι : Type*} {l : Filter ι} {β : ι → ContDiffBump (0 : E)}
    (hβ : Tendsto (fun i => (β i).rOut) l (𝓝 0)) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hu : MemLp u p μ) :
    Tendsto (fun i => eLpNorm ((β i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u - u) p μ) l
      (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1
    (ENNReal.tendsto_nhds_zero.1 (hu.tendsto_eLpNorm_comp_sub hp hp') ε hε)
  filter_upwards [hβ.eventually_lt_const hδ] with i hi
  exact (β i).eLpNorm_convolution_sub_le hp hp' hu fun t ht => h t (ball_subset_ball hi.le ht)

/-! ### The same statements for `ContDiffBump.mollify` -/

omit [CompleteSpace G] in
/-- Mollification does not increase the `L^p` norm. -/
theorem eLpNorm_mollify_le (hp : 1 ≤ p) (hp' : p ≠ ∞) (u : E → G) :
    eLpNorm (β.mollify μ u) p μ ≤ eLpNorm u p μ := β.eLpNorm_convolution_le hp hp' u

omit [CompleteSpace G] in
theorem memLp_mollify (hp : 1 ≤ p) (hp' : p ≠ ∞) (hu : MemLp u p μ) :
    MemLp (β.mollify μ u) p μ := β.memLp_convolution hp hp' hu

omit β in
/-- Mollifications converge in `L^p`. -/
theorem tendsto_eLpNorm_mollify_sub {ι : Type*} {l : Filter ι} {β : ι → ContDiffBump (0 : E)}
    (hβ : Tendsto (fun i => (β i).rOut) l (𝓝 0)) (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hu : MemLp u p μ) :
    Tendsto (fun i => eLpNorm ((β i).mollify μ u - u) p μ) l (𝓝 0) :=
  tendsto_eLpNorm_convolution_sub hβ hp hp' hu

/-- **Density of smooth functions with compact support** in `L^p`, `1 ≤ p < ∞`. -/
theorem _root_.MeasureTheory.MemLp.exists_contDiff_hasCompactSupport_eLpNorm_sub_le (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hu : MemLp u p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ φ : E → G, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
      eLpNorm (φ - u) p μ ≤ ε := by
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨g, hgc, hg, hgcont, hgp⟩ := hu.exists_hasCompactSupport_eLpNorm_sub_le hp' hε2
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ContDiffBump (0 : E),
      Tendsto (fun k => (β k).rOut) atTop (𝓝 0) := by
    have hpos (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    exact ⟨fun k => ⟨1 / ((k : ℝ) + 1) / 2, 1 / ((k : ℝ) + 1), half_pos (hpos k),
      half_lt_self (hpos k)⟩, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  obtain ⟨k, hk⟩ := ((tendsto_eLpNorm_mollify_sub hβ hp hp' hgp).eventually
    (ge_mem_nhds (pos_iff_ne_zero.2 hε2))).exists
  refine ⟨(β k).mollify μ g, (β k).contDiff_mollify hgcont.locallyIntegrable,
    (β k).hasCompactSupport_mollify hgc, ?_⟩
  rw [← sub_add_sub_cancel _ g u, ← ENNReal.add_halves ε]
  refine (eLpNorm_add_le hp).trans (add_le_add hk ?_)
  rwa [← eLpNorm_neg, neg_sub]

end ContDiffBump

/-- Dominated convergence in `L^p`, `0 < p < ∞`. -/
theorem MeasureTheory.tendsto_eLpNorm_sub_of_dominated {α G : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup G] {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞)
    {f : ℕ → α → G} {g : α → G} {b : α → ℝ} (hf : ∀ k, AEStronglyMeasurable (f k) ν)
    (hb : MemLp b p ν) (h : ∀ k, ∀ᵐ x ∂ν, ‖f k x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    Tendsto (fun k => eLpNorm (f k - g) p ν) atTop (𝓝 0) := by
  have h0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hg : AEStronglyMeasurable g ν := aestronglyMeasurable_of_tendsto_ae _ hf hlim
  have hgb : ∀ᵐ x ∂ν, ‖g x‖ ≤ b x := by
    filter_upwards [hlim, ae_all_iff.2 h] with x hx hbx
    exact le_of_tendsto' hx.norm hbx
  have h2b : MemLp (fun x => 2 * b x) p ν := hb.const_mul 2
  have hfin : ∫⁻ x, ‖2 * b x‖ₑ ^ p.toReal ∂ν ≠ ∞ := by
    have h1 := h2b.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' hp hp' h2b.aestronglyMeasurable] at h1
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' h0]
    exact (ENNReal.rpow_lt_top_of_nonneg h0.le h1.ne).ne
  have h3 : Tendsto (fun k => ∫⁻ x, ‖f k x - g x‖ₑ ^ p.toReal ∂ν) atTop (𝓝 (∫⁻ _, 0 ∂ν)) := by
    refine tendsto_lintegral_of_dominated_convergence' _
      (fun k => ((hf k).sub hg).eNorm.pow_const _) (fun k => ?_) hfin ?_
    · filter_upwards [h k, hgb] with x h1 h2
      refine ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.2 ?_) h0.le
      calc ‖f k x - g x‖ ≤ b x + b x := (norm_sub_le _ _).trans (add_le_add h1 h2)
        _ = 2 * b x := (two_mul _).symm
        _ ≤ ‖2 * b x‖ := le_abs_self _
    · filter_upwards [hlim] with x hx
      have h4 : Tendsto (fun k => ‖f k x - g x‖ₑ) atTop (𝓝 0) := by
        have h5 := (hx.sub_const (g x)).eNorm
        rwa [sub_self, eNorm_zero] at h5
      have h6 := h4.ennrpow_const p.toReal
      rwa [ENNReal.zero_rpow_of_pos h0] at h6
  rw [lintegral_zero] at h3
  have h4 := h3.ennrpow_const (1 / p.toReal)
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h4
  refine h4.congr fun k => ?_
  rw [eLpNorm_eq_eLpNorm' hp hp' ((hf k).sub hg), eLpNorm'_eq_lintegral_eNorm]
  rfl

/-- Convergence of the classes of functions `f i` to an element `v` of `L^p`. -/
theorem MeasureTheory.Lp.tendsto_toLp_iff {α G ι : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup G] {p : ℝ≥0∞} [Fact (1 ≤ p)] {l : Filter ι} {f : ι → α → G}
    (hf : ∀ i, MemLp (f i) p ν) {v : Lp G p ν} :
    Tendsto (fun i => (hf i).toLp (f i)) l (𝓝 v) ↔
      Tendsto (fun i => eLpNorm (f i - (v : α → G)) p ν) l (𝓝 0) := by
  have h := Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf v (Lp.memLp v) (fi := l)
  rwa [Lp.toLp_coeFn] at h

section cutoff

variable {α G : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {p : ℝ≥0∞} {v : α → G}

/-- The product of a function in `L^p` and a function which is bounded by `1`. -/
theorem MeasureTheory.MemLp.smul_of_norm_le_one (hv : MemLp v p ν) {χ : α → ℝ}
    (hχ : AEStronglyMeasurable χ ν) (hb : ∀ x, ‖χ x‖ ≤ 1) : MemLp (fun x => χ x • v x) p ν :=
  hv.mono (hχ.smul hv.aestronglyMeasurable) (Eventually.of_forall fun x => by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x))

/-- If the functions `χ k`, bounded by `1`, converge to `1` at every point, then `χ k • v` converges
to `v` in `L^p`, `0 < p < ∞`. -/
theorem MeasureTheory.MemLp.tendsto_eLpNorm_smul_sub (hv : MemLp v p ν) (hp : p ≠ 0) (hp' : p ≠ ∞)
    {χ : ℕ → α → ℝ} (hχ : ∀ k, AEStronglyMeasurable (χ k) ν) (hb : ∀ k x, ‖χ k x‖ ≤ 1)
    (hlim : ∀ x, Tendsto (fun k => χ k x) atTop (𝓝 1)) :
    Tendsto (fun k => eLpNorm ((fun x => χ k x • v x) - v) p ν) atTop (𝓝 0) :=
  tendsto_eLpNorm_sub_of_dominated hp hp'
    (fun k => (hv.smul_of_norm_le_one (hχ k) (hb k)).aestronglyMeasurable) hv.norm
    (fun k => Eventually.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb k x))
    (Eventually.of_forall fun x => by simpa using (hlim x).smul_const (v x))

end cutoff

/-- A sequence of bump functions at the origin whose supports shrink to the origin, with outer radii
at most `δ` and at most twice the inner radii. This is what the theorems on convergence of
mollifications need, almost everywhere and in `L^p`. -/
theorem ContDiffBump.exists_seq {V : Type*} [NormedAddCommGroup V] {δ : ℝ}
    (hδ : 0 < δ) : ∃ β : ℕ → ContDiffBump (0 : V), (∀ k, (β k).rOut ≤ δ) ∧
      (∀ k, (β k).rOut ≤ 2 * (β k).rIn) ∧ Tendsto (fun k => (β k).rOut) atTop (𝓝 0) := by
  have hpos (k : ℕ) : 0 < δ / (k + 1) := by positivity
  refine ⟨fun k => ⟨δ / (k + 1) / 2, δ / (k + 1), half_pos (hpos k), half_lt_self (hpos k)⟩,
    fun k => div_le_self hδ.le (by simp), fun k => ?_, ?_⟩
  · change δ / (k + 1) ≤ 2 * (δ / (k + 1) / 2)
    linarith
  · refine ((tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 1)).congr
      fun k => ?_
    simp
