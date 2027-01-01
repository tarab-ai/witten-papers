/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.BishopGromovLimit

/-!
# The law of the distance of two points

If the inequality of Bishop and Gromov holds at every point of a metric measure space of finite
volume, the volumes of the balls in the mean over the centre satisfy it too. So the law of the
distance of two independent points has a density `n ω r^{n-1} θ(r)` with a function `θ` that does
not increase.

The proof applies `IsBishopGromovAt.exists_hasRadialProfile` to the real line with this law, and
with the centre `0`.
-/

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace MetricMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} {n : ℕ}

/-- **The law of the distance of two points** has a density `n ω r^{n-1} θ(r)`, where `θ` does not
increase and tends to `1` at zero, if this is so for the distance to every fixed point. -/
theorem exists_profile_map_dist_prod [IsFiniteMeasure μ] [NeZero μ] (hn : 0 < n)
    (h : ∀ p, IsBishopGromovAt n μ p) (hd : ∀ p, HasDensityAt n μ p 1) :
    ∃ θ : ℝ → ℝ, AntitoneOn θ (Ioi 0) ∧ Tendsto θ (𝓝[>] 0) (𝓝 1) ∧
      (μ.prod μ).map (fun z => dist z.1 z.2) = μ univ • (volume.restrict (Ioi 0)).withDensity
        fun r => ENNReal.ofReal (n * omega n * r ^ (n - 1) * θ r) := by
  have hV0 : μ univ ≠ 0 := by simpa using NeZero.ne μ
  have hV1 : μ univ ≠ ⊤ := measure_ne_top _ _
  have hdist : Measurable fun z : X × X => dist z.1 z.2 := continuous_dist.measurable
  set m : Measure ℝ := (μ univ)⁻¹ • (μ.prod μ).map fun z => dist z.1 z.2 with hm
  have hfin : IsFiniteMeasure m := by
    have := Measure.isFiniteMeasure_map (μ.prod μ) fun z : X × X => dist z.1 z.2
    exact Measure.smul_finite _ (ENNReal.inv_ne_top.2 hV0)
  have happly {s : Set ℝ} (hs : MeasurableSet s) :
      m s = (μ univ)⁻¹ * ∫⁻ p, μ {x | dist x p ∈ s} ∂μ := by
    rw [hm, smul_apply, Measure.map_apply hdist hs, Measure.prod_apply_symm (hdist hs),
      smul_eq_mul]
    rfl
  have hBG : IsBishopGromovAt n m 0 := by
    intro r R s S h0 h1 h2 h3 h4
    have key {a b : ℝ} (ha : 0 ≤ a) : m {t | a < dist t 0 ∧ dist t 0 ≤ b} =
        (μ univ)⁻¹ * ∫⁻ p, μ {x | a < dist x p ∧ dist x p ≤ b} ∂μ := by
      have h5 : Measurable fun t : ℝ => dist t 0 := by fun_prop
      rw [happly (s := {t | a < dist t 0 ∧ dist t 0 ≤ b})
        ((measurableSet_lt measurable_const h5).inter (measurableSet_le h5 measurable_const))]
      simp [abs_of_nonneg dist_nonneg]
    have hmeas (a b : ℝ) : Measurable fun p => μ {x | a < dist x p ∧ dist x p ≤ b} := by
      have : MeasurableSet {z : X × X | a < dist z.1 z.2 ∧ dist z.1 z.2 ≤ b} :=
        (measurableSet_lt measurable_const hdist).inter (measurableSet_le hdist measurable_const)
      exact measurable_measure_prodMk_right this
    rw [key (h0.trans h3), key h0, mul_assoc, mul_assoc, ← lintegral_mul_const _ (hmeas _ _),
      ← lintegral_mul_const _ (hmeas _ _)]
    exact mul_le_mul_right (lintegral_mono fun p => h p h0 h1 h2 h3 h4) _
  have hball {r : ℝ} : m.real (closedBall 0 r) =
      (μ.real univ)⁻¹ * ∫ p, μ.real (closedBall p r) ∂μ := by
    rw [measureReal_def, happly measurableSet_closedBall, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => measureReal_nonneg)]
    · congr 2
      refine lintegral_congr fun p => ?_
      rw [ofReal_measureReal]
      congr 1
      ext x
      simp [abs_of_nonneg dist_nonneg]
    · have : MeasurableSet {z : X × X | dist z.1 z.2 ≤ r} :=
        measurableSet_le hdist measurable_const
      exact (measurable_measure_prodMk_right this).ennreal_toReal.aestronglyMeasurable
  have hden : HasDensityAt n m 0 1 := by
    have hω := omega_pos n
    have h1 : Tendsto (fun r : ℝ => ∫ p, μ.real (closedBall p r) / (omega n * r ^ n) ∂μ) (𝓝[>] 0)
        (𝓝 (∫ _, 1 ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (.of_forall fun r => ?_)
        ?_ (integrable_const _) (.of_forall fun p => hd p)
      · have : MeasurableSet {z : X × X | dist z.1 z.2 ≤ r} :=
          measurableSet_le hdist measurable_const
        exact ((measurable_measure_prodMk_right this).ennreal_toReal.div_const
          _).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with r hr
        refine .of_forall fun p => ?_
        have hr' : 0 < omega n * r ^ n := mul_pos hω (pow_pos hr n)
        rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hr']
        exact (h p).measureReal_closedBall_le hn (hd p) hr
    have hV : μ.real univ ≠ 0 := (ENNReal.toReal_pos hV0 hV1).ne'
    have h2 := h1.const_mul (μ.real univ)⁻¹
    rw [integral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hV] at h2
    refine h2.congr fun r => ?_
    rw [hball, integral_div, mul_div_assoc]
  obtain ⟨θ, h1, -, h2⟩ := hBG.exists_hasRadialProfile hn hden
  refine ⟨θ, h1.antitone, h2, ?_⟩
  have h3 : m.map (fun t => dist t 0) = m := by
    have h4 : Measurable fun t : ℝ => dist t 0 := by fun_prop
    rw [hm, Measure.map_smul, Measure.map_map h4 hdist]
    · congr 2
      funext z
      simp [abs_of_nonneg dist_nonneg]
    · exact h4.aemeasurable
  rw [← h1.map_dist, h3, hm, smul_smul, ENNReal.mul_inv_cancel hV0 hV1, one_smul]

end MetricMeasure
