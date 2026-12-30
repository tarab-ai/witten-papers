/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Integrals of `g (|f z| / r)` near a zero of `f`

Let `f` be a map from a space of dimension `n` to a normed space, with `f z₀ = 0`, differentiable at
`z₀` with the derivative `f'`. For a cut-off `g` the integral of `g (|f| / r) v` over a small ball
round `z₀`, divided by `rⁿ`, tends to `v z₀ ∫ g (|f' z|) dz` for `r → 0`. If the target is an inner
product space and `f'` is injective, this integral is `∫ g (|z|) dz` divided by the square root of
the Gram determinant of `f'`.

## Main statements

* `sqrt_det_gram_mul_integral_comp_norm`: the linear change of variables.
* `tendsto_blowUp`: the limit.
-/

open MeasureTheory Filter Set Metric Module
open scoped Topology RealInnerProductSpace

section linear

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Linear change of variables**: for an injective linear map `M` into an inner product space, the
integral of `g (|M z|)` is the integral of `g (|z|)`, divided by the square root of the Gram
determinant of `M`. -/
theorem sqrt_det_gram_mul_integral_comp_norm (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V)
    (hM : Function.Injective M) (g : ℝ → ℝ) :
    √(Matrix.gram ℝ fun i => M (EuclideanSpace.single i 1)).det * ∫ z, g ‖M z‖ =
      ∫ z : EuclideanSpace ℝ (Fin n), g ‖z‖ := by
  have hd : finrank ℝ (LinearMap.range M) = n := by
    rw [LinearMap.finrank_range_of_inj hM, finrank_euclideanSpace_fin]
  let e := ((stdOrthonormalBasis ℝ (LinearMap.range M)).reindex (finCongr hd)).repr
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.toLinearEquiv.toLinearMap ∘ₗ M.rangeRestrict
  have hin (z w) : ⟪A z, A w⟫ = ⟪M z, M w⟫ := e.inner_map_map _ _
  have hno (z) : ‖A z‖ = ‖M z‖ := e.norm_map _
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hdet : (Matrix.gram ℝ fun i => M (EuclideanSpace.single i 1)).det = LinearMap.det A ^ 2 := by
    have h1 : Matrix.gram ℝ (fun i => M (EuclideanSpace.single i 1)) =
        (LinearMap.toMatrix b b A).transpose * LinearMap.toMatrix b b A := by
      ext i j
      rw [Matrix.gram_apply, ← hin, PiLp.inner_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [b, LinearMap.toMatrix_apply, mul_comm]
    rw [h1, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix, sq]
  have h0 : LinearMap.det A ≠ 0 := by
    have h1 : Function.Injective A := fun z w h => hM (by
      have h2 := hno (z - w)
      rw [map_sub, map_sub, h, sub_self, norm_zero] at h2
      exact sub_eq_zero.1 (norm_eq_zero.1 h2.symm))
    exact (LinearEquiv.ofInjectiveEndo A h1).isUnit_det'.ne_zero
  have h2 : MeasurableEmbedding A := (LinearMap.equivOfDetNeZero A
    h0).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have h3 := h2.integral_map (μ := volume) fun z => g ‖z‖
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume h0, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _)] at h3
  simp only [hno] at h3
  rw [← h3, hdet, Real.sqrt_sq_eq_abs, abs_inv, smul_eq_mul,
    mul_inv_cancel_left₀ (abs_pos.2 h0).ne']

end linear

/-- **Blow-up at a zero**: the integral of `g (|f| / r) v` over the ball of radius `r R` round a
zero `z₀` of `f`, divided by `r ^ n`, tends to `v z₀ ∫ g (|f' z|)`. The radius `R` is so large that
`g (|f' z|) = 0` for `|z| > R`. -/
theorem tendsto_blowUp {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V} {f' : E →L[ℝ] V} {z₀ : E}
    (hf : Continuous f) (hf' : HasFDerivAt f f' z₀) (h0 : f z₀ = 0) {v : E → ℝ} (hv : Continuous v)
    {g : ℝ → ℝ} (hg : Continuous g) {R : ℝ} (hR : 0 < R) (h1 : ∀ z, g ‖f' z‖ ≠ 0 → ‖z‖ ≤ R) :
    Tendsto (fun r => (∫ z in closedBall z₀ (r * R), g (‖f z‖ / r) * v z ∂μ) / r ^ finrank ℝ E)
      (𝓝[>] 0) (𝓝 (v z₀ * ∫ z, g ‖f' z‖ ∂μ)) := by
  -- the substitution `z = z₀ + r w`
  have key (r : ℝ) (hr : 0 < r) : (∫ z in closedBall z₀ (r * R), g (‖f z‖ / r) * v z ∂μ) /
      r ^ finrank ℝ E = ∫ w in closedBall 0 R, g (‖f (z₀ + r • w)‖ / r) * v (z₀ + r • w) ∂μ := by
    rw [Measure.setIntegral_comp_smul_of_pos μ
      (fun w => g (‖f (z₀ + w)‖ / r) * v (z₀ + w)) _ hr, smul_eq_mul, ← div_eq_inv_mul]
    congr 1
    rw [smul_closedBall _ _ hR.le, smul_zero, Real.norm_of_nonneg hr.le,
      ← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
      ← integral_add_left_eq_self _ z₀]
    refine integral_congr_ae (.of_forall fun w => ?_)
    have h2 : z₀ + w ∈ closedBall z₀ (r * R) ↔ w ∈ closedBall 0 (r * R) := by simp
    beta_reduce
    by_cases h3 : w ∈ closedBall 0 (r * R)
    · rw [indicator_of_mem h3, indicator_of_mem (h2.2 h3)]
    · rw [indicator_of_notMem h3, indicator_of_notMem (h2.not.2 h3)]
  have hlim : v z₀ * ∫ z, g ‖f' z‖ ∂μ = ∫ w in closedBall 0 R, g ‖f' w‖ * v z₀ ∂μ := by
    rw [integral_mul_const, mul_comm]
    congr 1
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    by_contra h2
    exact hz (mem_closedBall_zero_iff.2 (h1 z h2))
  rw [hlim]
  -- the rescaled map converges, and is bounded
  have hq (w : E) : Tendsto (fun r : ℝ => ‖f (z₀ + r • w)‖ / r) (𝓝[>] 0) (𝓝 ‖f' w‖) := by
    have h2 : HasDerivAt (fun r : ℝ => f (z₀ + r • w)) (f' w) 0 := by
      have h3 : HasDerivAt (fun r : ℝ => z₀ + r • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z₀
      exact hf'.comp_hasDerivAt_of_eq 0 h3 (by simp)
    have h3 := (h2.tendsto_slope_zero_right).norm
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp [h0, norm_smul, abs_of_pos (show (0 : ℝ) < r from hr), div_eq_inv_mul]
  have hz (w : E) : Tendsto (fun r : ℝ => z₀ + r • w) (𝓝[>] 0) (𝓝 z₀) := by
    have h2 : Continuous fun r : ℝ => z₀ + r • w := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨K₁, hK₁⟩ : ∃ K, ∀ z ∈ closedBall z₀ R, ‖v z‖ ≤ K :=
    (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨K₂, hK₂⟩ : ∃ K, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w ∈ closedBall (0 : E) R,
      ‖g (‖f (z₀ + r • w)‖ / r)‖ ≤ K := by
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ))
      (b := (‖f'‖ + 1) * R)).exists_bound_of_continuousOn hg.continuousOn
    refine ⟨K, ?_⟩
    have h2 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hf').bound one_pos
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hR)] with r hr w hw
    have hw : ‖w‖ ≤ R := mem_closedBall_zero_iff.1 hw
    have h4 : ‖r • w‖ = r * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    have h5 := h3 (r • w) (by
      rw [mem_ball_zero_iff, h4]
      exact (mul_le_mul_of_nonneg_left hw hr.1.le).trans_lt ((lt_div_iff₀ hR).1 hr.2))
    refine hK _ ⟨by have := hr.1; positivity, (div_le_iff₀ hr.1).2 ?_⟩
    rw [h0, sub_zero, one_mul] at h5
    calc ‖f (z₀ + r • w)‖ ≤ ‖f' (r • w)‖ + ‖f (z₀ + r • w) - f' (r • w)‖ := norm_le_insert' _ _
      _ ≤ ‖f'‖ * ‖r • w‖ + ‖r • w‖ := add_le_add (f'.le_opNorm _) h5
      _ = (‖f'‖ + 1) * ‖w‖ * r := by rw [h4]; ring
      _ ≤ (‖f'‖ + 1) * R * r := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (by positivity)) hr.1.le
  have hT : Tendsto (fun r : ℝ => ∫ w in closedBall 0 R, g (‖f (z₀ + r • w)‖ / r) *
      v (z₀ + r • w) ∂μ) (𝓝[>] 0) (𝓝 (∫ w in closedBall 0 R, g ‖f' w‖ * v z₀ ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K₂ * K₁)
      (.of_forall fun r => ?_) ?_ ?_ ?_
    · exact ((hg.comp ((hf.comp (by fun_prop)).norm.div_const r)).mul
        (hv.comp (by fun_prop))).aestronglyMeasurable
    · filter_upwards [hK₂, Ioo_mem_nhdsGT one_pos] with r h2 hr
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
      rw [norm_mul]
      refine mul_le_mul (h2 w hw) (hK₁ _ ?_) (norm_nonneg _) ((norm_nonneg _).trans (h2 w hw))
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans (mem_closedBall_zero_iff.1 hw)
    · exact integrableOn_const measure_closedBall_lt_top.ne
    · exact .of_forall fun w => ((hg.tendsto _).comp (hq w)).mul ((hv.tendsto _).comp (hz w))
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using (key r hr).symm

/-! ### Examples -/

/-- `∫ max (1 - |z|) 0 = 1`. -/
theorem integral_hat : ∫ z : ℝ, max (1 - ‖z‖) 0 = 1 := by
  have h1 : ∫ z : ℝ, max (1 - ‖z‖) 0 = ∫ z in Ioc (-1 : ℝ) 1, max (1 - ‖z‖) 0 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    refine max_eq_right (sub_nonpos.2 ?_)
    by_contra! h2
    have h3 := abs_lt.1 (show |z| < 1 from h2)
    exact hz ⟨h3.1, h3.2.le⟩
  have hc : Continuous fun z : ℝ => max (1 - ‖z‖) 0 := by fun_prop
  rw [h1, ← intervalIntegral.integral_of_le (by norm_num), ←
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
      (hc.intervalIntegrable _ _)]
  have h2 : ∫ z in (-1 : ℝ)..0, max (1 - ‖z‖) 0 = ∫ z in (-1 : ℝ)..0, (1 + z) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (by norm_num)] at hz
    simp only [Real.norm_eq_abs, abs_of_nonpos hz.2, sub_neg_eq_add]
    exact max_eq_left (by linarith [hz.1])
  have h3 : ∫ z in (0 : ℝ)..1, max (1 - ‖z‖) 0 = ∫ z in (0 : ℝ)..1, (1 - z) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le zero_le_one] at hz
    simp only [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact max_eq_left (by linarith [hz.2])
  have h4 (a b : ℝ) : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b :=
    continuous_const.intervalIntegrable _ _
  have h5 (a b : ℝ) : IntervalIntegrable (fun z : ℝ => z) volume a b :=
    continuous_id.intervalIntegrable _ _
  rw [h2, h3, intervalIntegral.integral_add (h4 _ _) (h5 _ _),
    intervalIntegral.integral_sub (h4 _ _) (h5 _ _), integral_id, integral_id,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  norm_num

/-- The line in the plane with the direction `(3, 4)`. -/
example (g : ℝ → ℝ) : 5 * ∫ z : EuclideanSpace ℝ (Fin 1), g ‖!₂[3 * z 0, 4 * z 0]‖ =
    ∫ z : EuclideanSpace ℝ (Fin 1), g ‖z‖ := by
  let M : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z => !₂[3 * z 0, 4 * z 0]
      map_add' := fun z w => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r z => by ext i; fin_cases i <;> simp [mul_left_comm] }
  have h1 := sqrt_det_gram_mul_integral_comp_norm M (fun z w h => by
    have h2 := congrArg (fun v => v 0) h
    ext i
    fin_cases i
    simpa [M] using h2) g
  have h2 : (Matrix.gram ℝ fun i => M (EuclideanSpace.single i 1)).det = 5 ^ 2 := by
    norm_num [Matrix.det_fin_one, Matrix.gram_apply, M, EuclideanSpace.norm_sq_eq]
  rw [h2, Real.sqrt_sq (by norm_num)] at h1
  exact h1

/-- The function `sin` near its zero `0`, with the weight `2 + z`: the limit is `2 ∫ g(|z|) = 2`. -/
example : Tendsto (fun r : ℝ => (∫ z in closedBall (0 : ℝ) (r * 1),
    max (1 - ‖Real.sin z‖ / r) 0 * (2 + z)) / r) (𝓝[>] 0) (𝓝 2) := by
  have h1 : HasFDerivAt Real.sin (ContinuousLinearMap.id ℝ ℝ) 0 := by
    have h2 := (Real.hasDerivAt_sin 0).hasFDerivAt
    rw [Real.cos_zero] at h2
    refine h2.congr_fderiv ?_
    ext
    simp
  have h2 := tendsto_blowUp (volume : Measure ℝ) Real.continuous_sin h1 Real.sin_zero
    (v := fun z => 2 + z) (by fun_prop) (g := fun s => max (1 - s) 0) (by fun_prop) one_pos
    fun z hz => by
      by_contra! h3
      exact hz (max_eq_right (sub_nonpos.2 h3.le))
  simpa [integral_hat, ← Real.norm_eq_abs] using h2
