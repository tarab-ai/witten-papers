import LeanHidden.Geodesics
import Geomlib.Manifold.Riemannian.HausdorffVolume
import LeanHidden.Common
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# The law of the distance to a point

Context: pure mathematics (spectral geometry). Section 6 of the paper "One limit for the hidden
dimensions": the law `ν_p = -dθ_p` of the distance to `p`, and integrals of functions of the
distance.
-/

open MeasureTheory Set Filter Metric MetricMeasure
open scoped ENNReal NNReal Topology

noncomputable section

universe w

namespace RicciFlat

section law

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {n : ℕ} {μ : Measure X} {p : X}
  {ν : Measure ℝ}

/-- **The law `ν_p = -dθ_p` of the distance to `p`** (Section 6): a probability measure on `(0, ∞)`
with `(d_p)_* vol = n ω r^{n-1} ν((r, ∞)) dr`. -/
structure HasRadialLaw (n : ℕ) (μ : Measure X) (p : X) (ν : Measure ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ν
  measure_Iic : ν (Iic 0) = 0
  map_dist : μ.map (fun x => dist x p) = (volume.restrict (Ioi 0)).withDensity
    fun r => ENNReal.ofReal (n * omega n * r ^ (n - 1)) * ν (Ioi r)

/-- The profile `θ(r) = ν((r, ∞))`. -/
theorem HasRadialLaw.hasRadialProfile (h : HasRadialLaw n μ p ν) :
    HasRadialProfile n μ p fun r => ν.real (Ioi r) := by
  have := h.isProbabilityMeasure
  refine ⟨fun r _ s _ hrs => measureReal_mono (Ioi_subset_Ioi hrs),
    fun r _ => measureReal_nonneg, ?_⟩
  rw [h.map_dist]
  refine withDensity_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_))
  have h1 : 0 < r := hr
  have := omega_pos n
  beta_reduce
  rw [ENNReal.ofReal_mul (p := n * omega n * r ^ (n - 1)) (by positivity), ofReal_measureReal]

/-- A profile with `θ ≤ 1` and `θ(r) → 1` for `r → 0` is that of a law. -/
theorem exists_hasRadialLaw_of_hasRadialProfile [IsFiniteMeasure μ] (hn : 0 < n) {θ : ℝ → ℝ}
    (h : HasRadialProfile n μ p θ) (h1 : ∀ r, 0 < r → θ r ≤ 1) (h0 : Tendsto θ (𝓝[>] 0) (𝓝 1)) :
    ∃ ν, HasRadialLaw n μ p ν := by
  have hω := omega_pos n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let f : ℝ → ℝ := fun r => if r ≤ 0 then 0 else 1 - θ r
  have hf0 : ∀ r, r ≤ 0 → f r = 0 := fun r hr => ite_eq_left hr
  have hf1 : ∀ r, 0 < r → f r = 1 - θ r := fun r hr => ite_eq_right (not_le.2 hr)
  have hmono : Monotone f := by
    intro r s hrs
    rcases le_or_gt r 0 with hr | hr
    · rw [hf0 r hr]
      rcases le_or_gt s 0 with hs | hs
      · rw [hf0 s hs]
      · rw [hf1 s hs]
        exact sub_nonneg.2 (h1 s hs)
    · rw [hf1 r hr, hf1 s (hr.trans_le hrs)]
      exact sub_le_sub_left (h.antitone hr (hr.trans_le hrs) hrs) 1
  -- `θ → 0` at infinity, because the total mass is finite
  have htop : Tendsto θ atTop (𝓝 0) := by
    set C := ∫ r in Ioi 0, n * omega n * r ^ (n - 1) * θ r with hC
    have h2 : ∀ R, 1 < R → θ R ≤ C / (n * omega n) * (R - 1)⁻¹ := by
      intro R hR
      have h3 : ∫ r in Ioc 1 R, n * omega n * θ R ≤ C := by
        refine le_trans ?_ (setIntegral_mono_set h.integrableOn
          ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_))
          (ae_of_all _ fun r (hr : r ∈ Ioc 1 R) => one_pos.trans hr.1))
        · refine setIntegral_mono_on (integrableOn_const (by simp)) (h.integrableOn.mono_set
            (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one))) measurableSet_Ioc
            fun r hr => ?_
          have h4 : 0 < r := one_pos.trans hr.1
          have h5 : θ R ≤ θ r := h.antitone h4 (h4.trans_le hr.2) hr.2
          have h6 : 1 ≤ r ^ (n - 1) := one_le_pow₀ hr.1.le
          have h7 := h.nonneg R (h4.trans_le hr.2)
          calc n * omega n * θ R = n * omega n * 1 * θ R := by ring
            _ ≤ n * omega n * r ^ (n - 1) * θ r := by gcongr
        · have h4 : 0 < r := hr
          have h5 := h.nonneg r hr
          simp only [Pi.zero_apply]
          positivity
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith)] at h3
      rw [← div_eq_mul_inv, div_div, le_div_iff₀ (mul_pos (by positivity) (by linarith))]
      linarith
    have h3 : Tendsto (fun R : ℝ => C / (n * omega n) * (R - 1)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ)
        tendsto_id)).const_mul (C / (n * omega n))
      rw [mul_zero] at this
      exact this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with R hR using h.nonneg R hR
    · filter_upwards [eventually_gt_atTop 1] with R hR using h2 R hR
  have ht1 : Tendsto f atTop (𝓝 1) := by
    have : Tendsto (fun r => 1 - θ r) atTop (𝓝 1) := by simpa using htop.const_sub 1
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr using (hf1 r hr).symm
  have hb1 : Tendsto f atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot 0] with r hr using (hf0 r hr).symm
  let F := hmono.stieltjesFunction
  have hFt : Tendsto F atTop (𝓝 1) := tendsto_rightLim_atTop_of_tendsto ht1
  have hFb : Tendsto F atBot (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hb1
      (hb1.comp (tendsto_atBot_add_const_right atBot (1 : ℝ) tendsto_id))
      (fun r => hmono.le_rightLim le_rfl) fun r => hmono.rightLim_le (by simp)
  have hF0 : F 0 = 0 := by
    have h2 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun r => 1 - θ r) (𝓝[>] 0) (𝓝 0) := by simpa using h0.const_sub 1
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr using (hf1 r hr).symm
    exact tendsto_nhds_unique (hmono.tendsto_rightLim 0) h2
  refine ⟨F.measure, F.isProbabilityMeasure hFb hFt, ?_, ?_⟩
  · rw [F.measure_Iic hFb, hF0, sub_zero, ENNReal.ofReal_zero]
  · rw [h.map_dist]
    refine withDensity_congr_ae ?_
    have h2 : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ContinuousAt f r :=
      ae_restrict_of_ae (measure_mono_null (fun r hr => hr)
        (hmono.countable_not_continuousAt.measure_zero volume))
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioi] with r hr hr0
    have h3 : 0 < r := hr0
    have h4 : F r = 1 - θ r := by
      rw [← hf1 r h3]
      exact hmono.continuousWithinAt_Ioi_iff_rightLim_eq.1 hr.continuousWithinAt
    rw [F.measure_Ioi hFt, h4, sub_sub_cancel, ← ENNReal.ofReal_mul (by positivity)]

variable [BorelSpace X]

/-- Integrals of functions of the distance: `∫ h(d_p) dμ = n ω ∫ (∫₀ˢ h r^{n-1} dr) dν(s)`. -/
theorem HasRadialLaw.integral_comp_dist [IsFiniteMeasure μ] (hn : 0 < n)
    (h : HasRadialLaw n μ p ν) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ r, 0 < r → |g r| ≤ C) :
    Integrable (fun s => ∫ r in (0 : ℝ)..s, g r * r ^ (n - 1)) ν ∧
      ∫ x, g (dist x p) ∂μ = n * omega n * ∫ s, (∫ r in (0 : ℝ)..s, g r * r ^ (n - 1)) ∂ν := by
  have := h.isProbabilityMeasure
  have hω := omega_pos n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := h.hasRadialProfile
  -- the function on the product
  let S : Set (ℝ × ℝ) := {q | q.1 < q.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  let G : ℝ → ℝ → ℝ := fun r s => S.indicator (fun q => g q.1 * q.1 ^ (n - 1)) (r, s)
  have hGm : Measurable (Function.uncurry G) := by
    have : Function.uncurry G = S.indicator fun q => g q.1 * q.1 ^ (n - 1) := rfl
    rw [this]
    exact Measurable.indicator (by fun_prop) hS
  have hG1 : ∀ r s, G r s = (Ioi r).indicator (fun _ => g r * r ^ (n - 1)) s := fun r s => rfl
  have hG2 : ∀ r s, G r s = (Iio s).indicator (fun r => g r * r ^ (n - 1)) r := fun r s => rfl
  have h1 : ∀ r, ∫ s, G r s ∂ν = g r * r ^ (n - 1) * ν.real (Ioi r) := by
    intro r
    simp only [hG1]
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm]
  have h2 : ∀ s, 0 < s → ∫ r in Ioi 0, G r s = ∫ r in (0 : ℝ)..s, g r * r ^ (n - 1) := by
    intro s hs
    simp only [hG2]
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hs.le]
  have h3 : Integrable (Function.uncurry G) ((volume.restrict (Ioi 0)).prod ν) := by
    rw [integrable_prod_iff hGm.aestronglyMeasurable]
    refine ⟨.of_forall fun r => ?_, ?_⟩
    · change Integrable (fun s => G r s) ν
      simp only [hG1]
      exact (integrable_const _).indicator measurableSet_Ioi
    · have h4 : ∀ r, ∫ s, ‖Function.uncurry G (r, s)‖ ∂ν =
          ‖g r‖ * ‖r ^ (n - 1)‖ * ν.real (Ioi r) := by
        intro r
        have : ∀ s, ‖Function.uncurry G (r, s)‖ =
            (Ioi r).indicator (fun _ => ‖g r‖ * ‖r ^ (n - 1)‖) s := by
          intro s
          change ‖G r s‖ = _
          rw [hG1, norm_indicator_eq_indicator_norm, norm_mul]
        simp only [this]
        rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm]
      simp only [h4]
      have h5 : Antitone fun r => ν.real (Ioi r) := fun r s hrs =>
        measureReal_mono (Ioi_subset_Ioi hrs)
      refine ((hp.integrableOn.const_mul (C / (n * omega n)))).mono'
        ((hg.norm.mul (by fun_prop)).mul h5.measurable).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_))
      have h6 : 0 < r := hr
      have h7 := hC r h6
      have h8 : 0 ≤ ν.real (Ioi r) := measureReal_nonneg
      rw [norm_mul, norm_mul, norm_norm, norm_norm, Real.norm_of_nonneg h8,
        Real.norm_of_nonneg (by positivity : 0 ≤ r ^ (n - 1)), Real.norm_eq_abs]
      calc |g r| * r ^ (n - 1) * ν.real (Ioi r) ≤ C * r ^ (n - 1) * ν.real (Ioi r) := by gcongr
        _ = _ := by field_simp
  have hν : ∀ᵐ s ∂ν, 0 < s := by
    rw [ae_iff]
    simp only [not_lt]
    exact h.measure_Iic
  have h4 : (fun s => ∫ r in Ioi 0, G r s) =ᵐ[ν]
      fun s => ∫ r in (0 : ℝ)..s, g r * r ^ (n - 1) := by
    filter_upwards [hν] with s hs using h2 s hs
  refine ⟨h3.integral_prod_right.congr h4, ?_⟩
  rw [hp.integral_comp_dist hg, ← integral_congr_ae h4, ← integral_integral_swap h3,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun r => ?_)
  beta_reduce
  rw [h1]
  ring

/-- The moment of order `n` of the law is `V / ω`. -/
theorem HasRadialLaw.integral_pow [IsFiniteMeasure μ] (hn : 0 < n) (h : HasRadialLaw n μ p ν) :
    Integrable (fun s => s ^ n) ν ∧ ∫ s, s ^ n ∂ν = μ.real univ / omega n := by
  have hω := omega_pos n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := h.integral_comp_dist hn (g := fun _ => 1) measurable_const (C := 1) (by simp)
  have h3 : ∀ s : ℝ, ∫ r in (0 : ℝ)..s, 1 * r ^ (n - 1) = s ^ n / n := by
    intro s
    simp only [one_mul]
    rw [_root_.integral_pow, Nat.sub_add_cancel hn, zero_pow hn.ne', sub_zero, Nat.cast_sub hn]
    simp
  simp only [h3] at h1 h2
  constructor
  · refine (h1.mul_const (n : ℝ)).congr (.of_forall fun s => ?_)
    field_simp
  · rw [integral_const, smul_eq_mul, mul_one, integral_div] at h2
    rw [h2]
    field_simp

end law

/-- **Every closed manifold with `Ric ≥ 0` has the law `ν_p`.** -/
theorem exists_hasRadialLaw {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (hM : IsClosedRicciNonneg 7 M) (p : M) :
    ∃ ν, HasRadialLaw 7 (vol 7 M) p ν := by
  have := hM.isFiniteMeasure_vol
  obtain ⟨θ, h1, h2, h3⟩ := (bishopGromov _ M hM p).exists_hasRadialProfile (by norm_num)
    (hM.hasDensityAt p)
  exact exists_hasRadialLaw_of_hasRadialProfile (by norm_num) h1 h2 h3

end RicciFlat
