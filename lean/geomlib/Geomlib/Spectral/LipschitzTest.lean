/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.FirstEigenvalue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# An upper bound for the lowest eigenvalue from the distribution of a `1`-Lipschitz function

Let `f` be `1`-Lipschitz, and let the distribution `f_* μ` have a density `≤ a`. Then
`λ₁ ≤ π² a² / V²`, where `V` is the volume. No curvature is needed. The test function is
`cos (π ξ(f) / L)`, where `a ξ(t) = μ {f ≤ t}` and `L = V / a`: the function `ξ ∘ f` is again
`1`-Lipschitz, and its distribution is `a` times Lebesgue measure on `[0, L]`.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

noncomputable section

namespace MetricMeasure

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} {a : ℝ≥0}

private theorem smul_ofReal (a : ℝ≥0) (b : ℝ) :
    a • ENNReal.ofReal b = ENNReal.ofReal (a * b) := by
  rw [ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul a.coe_nonneg]

/-- `μ {f ≤ t} / a`. -/
private def scaledCdf (μ : Measure X) (f : X → ℝ) (a : ℝ≥0) (t : ℝ) : ℝ :=
  (μ.map f).real (Iic t) / a

private theorem scaledCdf_sub (ha0 : 0 < a) (ha : μ.map f ≤ a • volume) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ scaledCdf μ f a t - scaledCdf μ f a s ∧
      scaledCdf μ f a t - scaledCdf μ f a s ≤ t - s := by
  have ha0' : (0 : ℝ) < a := NNReal.coe_pos.2 ha0
  have h1 : (μ.map f).real (Iic t) - (μ.map f).real (Iic s) = (μ.map f).real (Ioc s t) := by
    rw [← measureReal_sdiff (Iic_subset_Iic.2 hst) measurableSet_Iic, Iic_sdiff_Iic]
  have h2 : (μ.map f).real (Ioc s t) ≤ a * (t - s) := by
    have h3 := ha (Ioc s t)
    rw [smul_apply, Real.volume_Ioc, smul_ofReal] at h3
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h3).trans_eq ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg ha0'.le (sub_nonneg.2 hst))]
  rw [scaledCdf, scaledCdf, ← sub_div, h1]
  exact ⟨by positivity, (div_le_iff₀ ha0').2 (by linarith)⟩

private theorem lipschitzWith_scaledCdf (ha0 : 0 < a) (ha : μ.map f ≤ a • volume) :
    LipschitzWith 1 (scaledCdf μ f a) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total s t with h | h
  · obtain ⟨h1, h2⟩ := scaledCdf_sub (μ := μ) ha0 ha h
    rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact h2
  · obtain ⟨h1, h2⟩ := scaledCdf_sub (μ := μ) ha0 ha h
    rw [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.2 h)]
    exact h2

/-- The distribution of `ξ ∘ f` is `a` times Lebesgue measure on `[0, V/a]`. -/
private theorem map_scaledCdf (hf : Measurable f) (ha0 : 0 < a) (ha : μ.map f ≤ a • volume) :
    μ.map (fun x => scaledCdf μ f a (f x)) =
      a • volume.restrict (Ioc 0 (μ.real univ / a)) := by
  have ha0' : (0 : ℝ) < a := NNReal.coe_pos.2 ha0
  set ξ := scaledCdf μ f a with hξ
  have hc : Continuous ξ := (lipschitzWith_scaledCdf ha0 ha).continuous
  have hm : Monotone ξ := fun s t hst => sub_nonneg.1 (scaledCdf_sub ha0 ha hst).1
  have huniv : (μ.map f).real univ = μ.real univ := by
    rw [measureReal_def, Measure.map_apply hf MeasurableSet.univ, preimage_univ, measureReal_def]
  have hbot : Tendsto ξ atBot (𝓝 0) := by
    have h3 : Tendsto (fun t => μ.map f (Iic t)) atBot (𝓝 0) := by
      have h4 : (⋂ t : ℝ, Iic t) = ∅ :=
        eq_empty_of_forall_notMem fun t ht => by
          have := mem_iInter.1 ht (t - 1)
          rw [mem_Iic] at this
          linarith
      rw [← measure_empty (μ := μ.map f), ← h4]
      exact tendsto_measure_iInter_atBot (fun t => measurableSet_Iic.nullMeasurableSet)
        (fun s t hst => Iic_subset_Iic.2 hst) ⟨0, measure_ne_top _ _⟩
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    have h2 := h1.div_const (a : ℝ)
    rwa [ENNReal.toReal_zero, zero_div] at h2
  have htop : Tendsto ξ atTop (𝓝 (μ.real univ / a)) := by
    have h1 := (ENNReal.tendsto_toReal (measure_ne_top (μ.map f) univ)).comp
      (tendsto_measure_Iic_atTop (μ.map f))
    have h2 := h1.div_const (a : ℝ)
    rwa [← measureReal_def, huniv] at h2
  have h0 : ∀ t, 0 ≤ ξ t := fun t => hm.le_of_tendsto hbot t
  have hL : ∀ t, ξ t ≤ μ.real univ / a := fun t => hm.ge_of_tendsto htop t
  refine Measure.ext_of_Iic _ _ fun s => ?_
  have h1 : μ.map (fun x => ξ (f x)) (Iic s) = μ.map f {t | ξ t ≤ s} := by
    have h2 : Measurable fun x => ξ (f x) := hc.measurable.comp hf
    have h3 : MeasurableSet {t | ξ t ≤ s} := hc.measurable measurableSet_Iic
    rw [Measure.map_apply h2 measurableSet_Iic, Measure.map_apply hf h3]
    rfl
  rw [h1, smul_apply, Measure.restrict_apply measurableSet_Iic, inter_comm]
  rcases lt_or_ge s 0 with hs | hs
  · have h2 : {t | ξ t ≤ s} = ∅ := eq_empty_of_forall_notMem fun t ht =>
      ((h0 t).trans ht).not_gt hs
    have h3 : Ioc 0 (μ.real univ / a) ∩ Iic s = ∅ := eq_empty_of_forall_notMem fun t ht =>
      (ht.1.1.trans_le ht.2).not_gt hs
    simp [h2, h3]
  rcases le_or_gt (μ.real univ / a) s with hs1 | hs1
  · have h2 : {t | ξ t ≤ s} = univ := eq_univ_of_forall fun t => (hL t).trans hs1
    have h3 : Ioc 0 (μ.real univ / a) ∩ Iic s = Ioc 0 (μ.real univ / a) :=
      inter_eq_left.2 fun t ht => ht.2.trans hs1
    rw [h2, h3, Real.volume_Ioc, sub_zero, ← ofReal_measureReal, huniv, smul_ofReal,
      mul_div_cancel₀ _ ha0'.ne']
  have h3 : Ioc 0 (μ.real univ / a) ∩ Iic s = Ioc 0 s := by
    ext t
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hs1.le⟩, h.2⟩⟩
  have h4 : (a • volume (Ioc 0 s) : ℝ≥0∞) = ENNReal.ofReal (a * s) := by
    rw [Real.volume_Ioc, sub_zero, smul_ofReal]
  rw [h3, h4]
  rcases eq_empty_or_nonempty {t | ξ t ≤ s} with h5 | h5
  · have h6 : s ≤ 0 := by
      refine ge_of_tendsto hbot (.of_forall fun t => ?_)
      by_contra! h7
      exact (h5 ▸ (show t ∈ {t | ξ t ≤ s} from h7.le) : t ∈ (∅ : Set ℝ))
    rw [h5, le_antisymm h6 hs, mul_zero, ENNReal.ofReal_zero, measure_empty]
  -- the superlevel set is a half line
  obtain ⟨b, hb⟩ : ∃ b, s < ξ b := (htop.eventually (lt_mem_nhds hs1)).exists
  have hbdd : BddAbove {t | ξ t ≤ s} := ⟨b, fun t ht => by
    by_contra! h
    exact (hb.trans_le (hm h.le)).not_ge ht⟩
  have hcl : IsClosed {t | ξ t ≤ s} := isClosed_le hc continuous_const
  set t₀ := sSup {t | ξ t ≤ s} with ht₀
  have h6 : ξ t₀ ≤ s := hcl.csSup_mem h5 hbdd
  have h7 : {t | ξ t ≤ s} = Iic t₀ :=
    Subset.antisymm (fun t ht => le_csSup hbdd ht) fun t ht => (hm ht).trans h6
  have h8 : s ≤ ξ t₀ := by
    refine ge_of_tendsto (hc.continuousAt.mono_left nhdsWithin_le_nhds :
      Tendsto ξ (𝓝[>] t₀) (𝓝 (ξ t₀))) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    by_contra! h9
    exact (le_csSup hbdd (show t ∈ {t | ξ t ≤ s} from h9.le)).not_gt ht
  rw [h7, ← ofReal_measureReal]
  congr 1
  have h9 : (μ.map f).real (Iic t₀) / a = s := le_antisymm h6 h8
  rw [div_eq_iff ha0'.ne'] at h9
  rw [h9, mul_comm]

/-- **An upper bound from a `1`-Lipschitz function**, for every metric space with a finite measure:
if the distribution of `f` has a density `≤ a`, then `λ₁ ≤ π² a² / V²`. -/
theorem firstEigenvalue_le_of_map_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ ≠ 0) {f : X → ℝ} (hf : LipschitzWith 1 f) {a : ℝ≥0}
    (ha : μ.map f ≤ a • volume) :
    firstEigenvalue μ ≤ Real.pi ^ 2 * a ^ 2 / μ.real univ ^ 2 := by
  have hfm : Measurable f := hf.continuous.measurable
  have ha0 : 0 < a := by
    refine pos_iff_ne_zero.2 ?_
    rintro rfl
    rw [zero_smul] at ha
    exact hμ ((Measure.map_eq_zero_iff hfm.aemeasurable).1 (le_antisymm ha (Measure.zero_le _)))
  have ha0' : (0 : ℝ) < a := NNReal.coe_pos.2 ha0
  have hV : 0 < μ.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (by simpa using hμ) (measure_ne_top _ _)
  set L := μ.real univ / a with hLdef
  have hL : 0 < L := by positivity
  set k := Real.pi / L with hk
  have hk0 : k ≠ 0 := by positivity
  let g : X → ℝ := fun x => scaledCdf μ f a (f x)
  have hg : LipschitzWith 1 g := by
    have h1 := (lipschitzWith_scaledCdf ha0 ha).comp hf
    rwa [one_mul] at h1
  have hgm : Measurable g := hg.continuous.measurable
  have hmap : μ.map g = a • volume.restrict (Ioc 0 L) := map_scaledCdf hfm ha0 ha
  have hint : ∀ φ : ℝ → ℝ, Continuous φ → ∫ x, φ (g x) ∂μ = a * ∫ t in (0 : ℝ)..L, φ t := by
    intro φ hφ
    rw [← integral_map hgm.aemeasurable hφ.aestronglyMeasurable, hmap,
      integral_smul_nnreal_measure, intervalIntegral.integral_of_le hL.le]
    rfl
  have hkL : k * L = Real.pi := div_mul_cancel₀ _ hL.ne'
  have hu : ∀ t, HasDerivAt (fun t => Real.cos (k * t)) (-(k * Real.sin (k * t))) t := fun t => by
    have h1 : HasDerivAt (fun t => k * t) k t := by simpa using (hasDerivAt_id t).const_mul k
    exact h1.cos.congr_deriv (by ring)
  have h1 : ∫ x, Real.cos (k * g x) ∂μ = 0 := by
    rw [hint (fun t => Real.cos (k * t)) (by fun_prop), intervalIntegral.integral_comp_mul_left
      (fun t => Real.cos t) hk0, integral_cos, mul_zero k, hkL]
    simp
  have h2 : ∫ x, Real.cos (k * g x) ^ 2 ∂μ = μ.real univ / 2 := by
    rw [hint (fun t => Real.cos (k * t) ^ 2) (by fun_prop),
      intervalIntegral.integral_comp_mul_left (fun t => Real.cos t ^ 2) hk0, integral_cos_sq,
      mul_zero k, hkL, hk, hLdef]
    simp
    field_simp
  have h3 : ∫ x, (-(k * Real.sin (k * g x))) ^ 2 ∂μ = k ^ 2 * (μ.real univ / 2) := by
    rw [hint (fun t => (-(k * Real.sin (k * t))) ^ 2) (by fun_prop)]
    have h4 : ∀ t, (-(k * Real.sin (k * t))) ^ 2 = k ^ 2 * Real.sin (k * t) ^ 2 := fun t => by ring
    simp only [h4]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t => Real.sin t ^ 2) hk0, integral_sin_sq,
      mul_zero k, hkL, hk, hLdef]
    simp
    field_simp
  have hi1 : Integrable (fun x => Real.cos (k * g x)) μ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun x => Real.abs_cos_le_one _)
  have hi2 : Integrable (fun x => Real.cos (k * g x) ^ 2) μ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun x => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (Real.abs_cos_le_one _))
  have hi3 : Integrable (fun x => (-(k * Real.sin (k * g x))) ^ 2) μ :=
    Integrable.of_bound (by fun_prop) (k ^ 2) (.of_forall fun x => by
      rw [norm_pow, norm_neg, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (Real.abs_sin_le_one _)))
  have hvar : variance μ (fun x => Real.cos (k * g x)) = μ.real univ / 2 := by
    rw [variance_eq hi1 hi2, h1, h2]
    simp
  have hen : energy μ (fun x => Real.cos (k * g x)) ≤ k ^ 2 * (μ.real univ / 2) := by
    rw [← h3]
    exact energy_comp_le (ψ := fun t => Real.cos (k * t))
      (ψ' := fun t => -(k * Real.sin (k * t))) hg (fun x => hu (g x)) hi3
  have hlip : LipschitzWith (Real.toNNReal k) fun x => Real.cos (k * g x) := by
    have hk1 : 0 ≤ k := by positivity
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ hk1]
    have h4 := Real.lipschitzWith_cos.dist_le_mul (k * g x) (k * g y)
    have h5 := hg.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at h4 h5
    refine h4.trans ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hk1, ← Real.dist_eq]
    gcongr
  have hvpos : 0 < variance μ fun x => Real.cos (k * g x) := by rw [hvar]; positivity
  refine (firstEigenvalue_le hlip hvpos).trans ?_
  rw [hvar, div_le_iff₀ (by positivity)]
  refine hen.trans_eq ?_
  rw [hk, hLdef]
  field_simp

/-- Example: `λ₁ ≤ π² / L²` for the interval `[0, L]`, with `f = id` and `a = 1`. (This is the
lowest positive eigenvalue of the interval with Neumann boundary conditions.) -/
theorem firstEigenvalue_Icc_le {L : ℝ} (hL : 0 < L) :
    firstEigenvalue (volume.restrict (Icc 0 L)) ≤ Real.pi ^ 2 / L ^ 2 := by
  have hV : (volume.restrict (Icc 0 L)).real univ = L := by
    simp [measureReal_def, hL.le]
  have hμ : volume.restrict (Icc 0 L) ≠ 0 := by
    intro h0
    rw [h0] at hV
    simp only [measureReal_zero, Pi.zero_apply] at hV
    exact hL.ne hV
  have h1 := firstEigenvalue_le_of_map_le hμ LipschitzWith.id (a := 1) (by
    rw [Measure.map_id, one_smul]
    exact Measure.restrict_le_self)
  rw [hV] at h1
  simpa using h1

end MetricMeasure
