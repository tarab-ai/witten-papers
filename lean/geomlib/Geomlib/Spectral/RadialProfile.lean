/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.FirstEigenvalue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The distribution of the distance to a point

`HasRadialProfile n μ p θ`: the distance to `p` has the density `n ω r^{n-1} θ(r)`, and `θ` does not
increase. This is the form of the inequality of Bishop and Gromov that is used for estimates with
functions of the distance to one point.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

noncomputable section

namespace MetricMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The distance to `p` has the density `n ω r^{n-1} θ(r)`, and `θ`
does not increase. -/
structure HasRadialProfile (n : ℕ) (μ : Measure X) (p : X) (θ : ℝ → ℝ) : Prop where
  antitone : AntitoneOn θ (Ioi 0)
  nonneg : ∀ r, 0 < r → 0 ≤ θ r
  map_dist : μ.map (fun x => dist x p) = (volume.restrict (Ioi 0)).withDensity
    fun r => ENNReal.ofReal (n * omega n * r ^ (n - 1) * θ r)

/-- The density of a point: `μ (B_r(p)) / (ω r^n) → d` for `r → 0`. -/
def HasDensityAt (n : ℕ) (μ : Measure X) (p : X) (d : ℝ) : Prop :=
  Tendsto (fun r => μ.real (closedBall p r) / (omega n * r ^ n)) (𝓝[>] 0) (𝓝 d)

/-- **The inequality of Bishop and Gromov** for annuli with centre `p`: for `r ≤ s` and `R ≤ S`,
`vol A(s, S) / (S^n - s^n) ≤ vol A(r, R) / (R^n - r^n)`, `A(r, R) = {r < d_p ≤ R}`. -/
def IsBishopGromovAt (n : ℕ) (μ : Measure X) (p : X) : Prop :=
  ∀ ⦃r R s S : ℝ⦄, 0 ≤ r → r < R → s < S → r ≤ s → R ≤ S →
    μ {x | s < dist x p ∧ dist x p ≤ S} * ENNReal.ofReal (R ^ n - r ^ n) ≤
      μ {x | r < dist x p ∧ dist x p ≤ R} * ENNReal.ofReal (S ^ n - s ^ n)

/-! ### From the inequality of Bishop and Gromov to the profile -/

section profile

variable [BorelSpace X] {μ : Measure X} {n : ℕ} {p : X} {θ : ℝ → ℝ} {d : ℝ}

private theorem measure_annulus [IsFiniteMeasure μ] {r R : ℝ} (hr : r ≤ R) :
    μ.real {x | r < dist x p ∧ dist x p ≤ R} =
      μ.real (closedBall p R) - μ.real (closedBall p r) := by
  rw [← measureReal_sdiff (closedBall_subset_closedBall hr) measurableSet_closedBall]
  congr 1
  ext x
  simp [and_comm]

omit [BorelSpace X] in
theorem HasDensityAt.nonneg (hd : HasDensityAt n μ p d) : 0 ≤ d := by
  refine ge_of_tendsto hd ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact div_nonneg measureReal_nonneg
    (mul_nonneg (omega_pos n).le (pow_nonneg (le_of_lt (mem_Ioi.1 hr)) _))

private theorem measurable_dist_left : Measurable fun x : X => dist x p :=
  (continuous_id.dist continuous_const).measurable

private theorem IsBishopGromovAt.real_le [IsFiniteMeasure μ] (h : IsBishopGromovAt n μ p)
    {r R s S : ℝ} (h0 : 0 ≤ r) (h1 : r < R) (h2 : s < S) (h3 : r ≤ s) (h4 : R ≤ S) :
    (μ.real (closedBall p S) - μ.real (closedBall p s)) * (R ^ n - r ^ n) ≤
      (μ.real (closedBall p R) - μ.real (closedBall p r)) * (S ^ n - s ^ n) := by
  have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
    (h h0 h1 h2 h3 h4)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal, ENNReal.toReal_ofReal,
    ← measureReal_def, ← measureReal_def, measure_annulus h1.le, measure_annulus h2.le] at h5
  · exact h5
  · exact sub_nonneg.2 (pow_le_pow_left₀ (h0.trans h3) h2.le _)
  · exact sub_nonneg.2 (pow_le_pow_left₀ h0 h1.le _)

omit [BorelSpace X] in
private theorem HasDensityAt.tendsto_real (hn : 0 < n) (hd : HasDensityAt n μ p d) :
    Tendsto (fun r => μ.real (closedBall p r)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => omega n * r ^ n) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => omega n * r ^ n := by fun_prop
    have h2 := this.continuousWithinAt (s := Ioi 0) (x := 0)
    rwa [ContinuousWithinAt, zero_pow hn.ne', mul_zero] at h2
  have h2 := hd.mul h1
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have : omega n * r ^ n ≠ 0 := (mul_pos (omega_pos n) (pow_pos hr n)).ne'
  exact div_mul_cancel₀ _ this

omit [BorelSpace X] in
private theorem HasDensityAt.real_closedBall_zero [IsFiniteMeasure μ] (hn : 0 < n)
    (hd : HasDensityAt n μ p d) : μ.real (closedBall p 0) = 0 := by
  refine le_antisymm (ge_of_tendsto (hd.tendsto_real hn) ?_) measureReal_nonneg
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact measureReal_mono (closedBall_subset_closedBall (le_of_lt hr))

/-- **The inequality of Bishop and Gromov for annuli gives the density `n ω r^{n-1} θ(r)`** with a
function `θ` that does not increase, and `θ(0⁺)` is the density of the point. -/
theorem IsBishopGromovAt.exists_hasRadialProfile [IsFiniteMeasure μ] (hn : 0 < n)
    (h : IsBishopGromovAt n μ p) (hd : HasDensityAt n μ p d) :
    ∃ θ, HasRadialProfile n μ p θ ∧ (∀ r, 0 < r → θ r ≤ d) ∧ Tendsto θ (𝓝[>] 0) (𝓝 d) := by
  have hω := omega_pos n
  let m : ℝ → ℝ := fun r => μ.real (closedBall p r)
  have hm : Monotone m := fun r s hrs => measureReal_mono (closedBall_subset_closedBall hrs)
  have hm0 : m 0 = 0 := hd.real_closedBall_zero hn
  let Ψ : ℝ → ℝ := fun t => -m (t ^ (n⁻¹ : ℝ))
  have hroot : ∀ r, 0 ≤ r → Ψ (r ^ n) = -m r := fun r hr => by
    simp only [Ψ, Real.pow_rpow_inv_natCast hr hn.ne']
  have hn1 : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  -- `Ψ` is convex
  have hconv : ConvexOn ℝ (Ici 0) Ψ := by
    refine convexOn_of_slope_mono_adjacent (convex_Ici 0) fun {x y z} hx hz hxy hyz => ?_
    have hx' : (0 : ℝ) ≤ x := hx
    have hy' : 0 ≤ y := hx'.trans hxy.le
    have hz' : (0 : ℝ) ≤ z := hz
    have h1 := h.real_le (Real.rpow_nonneg hx' _) (Real.rpow_lt_rpow hx' hxy hn1)
      (Real.rpow_lt_rpow hy' hyz hn1) (Real.rpow_le_rpow hx' hxy.le hn1.le)
      (Real.rpow_le_rpow hy' hyz.le hn1.le)
    rw [Real.rpow_inv_natCast_pow hx' hn.ne', Real.rpow_inv_natCast_pow hy' hn.ne',
      Real.rpow_inv_natCast_pow hz' hn.ne'] at h1
    rw [div_le_div_iff₀ (sub_pos.2 hxy) (sub_pos.2 hyz)]
    simp only [Ψ, m]
    linarith
  let D : ℝ → ℝ := fun t => derivWithin Ψ (Ioi t) t
  have hD : ∀ t, 0 < t → HasDerivWithinAt Ψ (D t) (Ioi t) t := fun t ht =>
    hconv.hasDerivWithinAt_rightDeriv_of_mem_interior (by rwa [interior_Ici])
  have hDm : MonotoneOn D (Ioi 0) := by
    have := hconv.monotoneOn_rightDeriv
    rwa [interior_Ici] at this
  have hD0 : ∀ t, 0 < t → D t ≤ 0 := by
    intro t ht
    refine (hconv.rightDeriv_le_slope_of_mem_interior (y := t + 1) (by rwa [interior_Ici])
      (mem_Ici.2 (by linarith)) (by linarith)).trans ?_
    rw [slope_def_field, add_sub_cancel_left, div_one, sub_nonpos]
    exact neg_le_neg (hm (Real.rpow_le_rpow ht.le (by linarith) hn1.le))
  let θ : ℝ → ℝ := fun r => -D (r ^ n) / omega n
  have hθa : AntitoneOn θ (Ioi 0) := fun r hr s hs hrs => by
    have := hDm (mem_Ioi.2 (pow_pos hr n)) (mem_Ioi.2 (pow_pos hs n))
      (pow_le_pow_left₀ (le_of_lt hr) hrs n)
    simp only [θ]
    gcongr
  have hθ0 : ∀ r, 0 < r → 0 ≤ θ r := fun r hr =>
    div_nonneg (neg_nonneg.2 (hD0 _ (pow_pos hr n))) hω.le
  -- the right derivative of `m`
  have hmd : ∀ r, 0 < r → HasDerivWithinAt m (n * omega n * r ^ (n - 1) * θ r) (Ioi r) r := by
    intro r hr
    have h1 : HasDerivWithinAt (fun r : ℝ => r ^ n) (n * r ^ (n - 1)) (Ioi r) r :=
      (hasDerivAt_pow n r).hasDerivWithinAt
    have h2 := ((hD (r ^ n) (pow_pos hr n)).comp (h := fun r : ℝ => r ^ n) r h1 fun s hs =>
      pow_lt_pow_left₀ hs hr.le hn.ne').neg
    refine (h2.congr_deriv ?_).congr (fun s hs => ?_) ?_
    · simp only [θ]
      field_simp
    · rw [Pi.neg_apply, Function.comp_apply, hroot s (hr.le.trans (le_of_lt hs)), neg_neg]
    · rw [Pi.neg_apply, Function.comp_apply, hroot r hr.le, neg_neg]
  have hmc : ∀ R, ContinuousOn m (Icc 0 R) := by
    intro R r hr
    rcases hr.1.eq_or_lt with rfl | h0
    · have h1 : ContinuousWithinAt m (Ioi 0) 0 := by
        rw [ContinuousWithinAt, hm0]
        exact hd.tendsto_real hn
      exact (continuousWithinAt_Ioi_iff_Ici.1 h1).mono Icc_subset_Ici_self
    · have h1 : ContinuousAt Ψ (r ^ n) := by
        have := hconv.continuousOn_interior
        rw [interior_Ici] at this
        exact this.continuousAt (Ioi_mem_nhds (pow_pos h0 n))
      have h2 : ContinuousAt (fun r => -Ψ (r ^ n)) r :=
        (ContinuousAt.comp (f := fun r : ℝ => r ^ n) h1 (continuous_pow n).continuousAt).neg
      refine (h2.congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds h0] with s hs
      rw [hroot s (le_of_lt hs), neg_neg]
  have hpos : ∀ r, 0 < r → 0 ≤ n * omega n * r ^ (n - 1) * θ r := fun r hr => by
    have := hθ0 r hr
    positivity
  have hint : ∀ R, IntegrableOn (fun r => n * omega n * r ^ (n - 1) * θ r) (Ioc 0 R) := fun R =>
    intervalIntegral.integrableOn_deriv_right_of_nonneg (hmc R) (fun r hr => hmd r hr.1)
      fun r hr => hpos r hr.1
  have hm_eq : ∀ R, 0 ≤ R → ∫ r in (0 : ℝ)..R, n * omega n * r ^ (n - 1) * θ r = m R := by
    intro R hR
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hR (hmc R)
      (fun r hr => hmd r hr.1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 (hint R)),
      hm0, sub_zero]
  have hprof : HasRadialProfile n μ p θ := by
    refine ⟨hθa, hθ0, Measure.ext_of_Iic _ _ fun R => ?_⟩
    rw [Measure.map_apply measurable_dist_left measurableSet_Iic,
      withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi]
    have h1 : (fun x => dist x p) ⁻¹' Iic R = closedBall p R := rfl
    rw [h1]
    rcases lt_or_ge R 0 with hR | hR
    · simp [closedBall_eq_empty.2 hR, hR.le]
    · rw [← ofReal_integral_eq_lintegral_ofReal (hint R)
        ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => hpos r hr.1)),
        ← intervalIntegral.integral_of_le hR, hm_eq R hR, ofReal_measureReal]
  -- comparison of `θ` with the mean value over a ball
  have hconst : ∀ R C : ℝ, ∫ r in (0 : ℝ)..R, n * omega n * r ^ (n - 1) * C =
      C * (omega n * R ^ n) := by
    intro R C
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => omega n * r ^ n * C) (fun r _ => ?_)
      ((by fun_prop : Continuous fun r : ℝ =>
        n * omega n * r ^ (n - 1) * C).intervalIntegrable _ _), zero_pow hn.ne']
    · ring
    · exact (((hasDerivAt_pow n r).const_mul (omega n)).mul_const C).congr_deriv (by ring)
  have hi1 : ∀ R C : ℝ, IntervalIntegrable (fun r => n * omega n * r ^ (n - 1) * C)
      volume 0 R := fun R C =>
    (by fun_prop : Continuous fun r : ℝ => n * omega n * r ^ (n - 1) * C).intervalIntegrable _ _
  have hi2 : ∀ R, 0 ≤ R → IntervalIntegrable (fun r => n * omega n * r ^ (n - 1) * θ r)
      volume 0 R := fun R hR =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 (hint R)
  have hmean : ∀ R C, 0 < R → (∀ r ∈ Ioo 0 R, C ≤ θ r) → C ≤ m R / (omega n * R ^ n) := by
    intro R C hR hC
    rw [le_div_iff₀ (by positivity), ← hconst, ← hm_eq R hR.le]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hR.le (hi1 R C) (hi2 R hR.le)
      fun r hr => ?_
    have : 0 ≤ n * omega n * r ^ (n - 1) := mul_nonneg (by positivity) (pow_nonneg hr.1.le _)
    exact mul_le_mul_of_nonneg_left (hC r hr) this
  have hmean' : ∀ R C, 0 < R → (∀ r ∈ Ioo 0 R, θ r ≤ C) → m R / (omega n * R ^ n) ≤ C := by
    intro R C hR hC
    rw [div_le_iff₀ (by positivity), ← hconst, ← hm_eq R hR.le]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hR.le (hi2 R hR.le) (hi1 R C)
      fun r hr => ?_
    have : 0 ≤ n * omega n * r ^ (n - 1) := mul_nonneg (by positivity) (pow_nonneg hr.1.le _)
    exact mul_le_mul_of_nonneg_left (hC r hr) this
  have hle : ∀ r, 0 < r → θ r ≤ d := by
    intro r hr
    refine ge_of_tendsto hd ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact hmean s _ hs.1 fun t ht => hθa ht.1 hr (ht.2.trans hs.2).le
  refine ⟨θ, hprof, hle, ?_⟩
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have h1 : ∃ r₀, 0 < r₀ ∧ c < θ r₀ := by
      by_contra! h1
      have : d ≤ c := by
        refine le_of_tendsto hd ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hmean' s _ hs fun t ht => h1 t ht.1
      linarith
    obtain ⟨r₀, h2, h3⟩ := h1
    filter_upwards [Ioo_mem_nhdsGT h2] with s hs
    exact h3.trans_le (hθa hs.1 h2 hs.2.le)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hle s hs).trans_lt hc

/-! ### Integrals of functions of the distance -/

omit [BorelSpace X] in
private theorem HasRadialProfile.aemeasurable (h : HasRadialProfile n μ p θ) :
    AEMeasurable (fun r => n * omega n * r ^ (n - 1) * θ r) (volume.restrict (Ioi 0)) :=
  (by fun_prop : Measurable fun r : ℝ => n * omega n * r ^ (n - 1)).aemeasurable.mul
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi h.antitone)

omit [BorelSpace X] in
private theorem HasRadialProfile.density_nonneg (h : HasRadialProfile n μ p θ) {r : ℝ}
    (hr : 0 < r) : 0 ≤ n * omega n * r ^ (n - 1) * θ r :=
  mul_nonneg (mul_nonneg (mul_nonneg n.cast_nonneg (omega_pos n).le) (pow_nonneg hr.le _))
    (h.nonneg r hr)

/-- The integral of a function of the distance to `p`. -/
theorem HasRadialProfile.integral_comp_dist (h : HasRadialProfile n μ p θ) {g : ℝ → ℝ}
    (hg : Measurable g) : ∫ x, g (dist x p) ∂μ =
      ∫ r in Ioi 0, n * omega n * r ^ (n - 1) * θ r * g r := by
  rw [← integral_map (f := g) measurable_dist_left.aemeasurable hg.aestronglyMeasurable,
    h.map_dist, integral_withDensity_eq_integral_toReal_smul₀ h.aemeasurable.ennreal_ofReal
      (.of_forall fun r => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (h.density_nonneg hr)]

omit [BorelSpace X] in
/-- The density is integrable, if the measure is finite. -/
theorem HasRadialProfile.integrableOn [IsFiniteMeasure μ] (h : HasRadialProfile n μ p θ) :
    IntegrableOn (fun r => n * omega n * r ^ (n - 1) * θ r) (Ioi 0) := by
  refine ⟨h.aemeasurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
    (.of_forall fun r hr => h.density_nonneg hr)), ← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ, ← h.map_dist]
  exact measure_lt_top _ _

/-- A profile of a measure that is not zero is positive near `0`. -/
theorem HasRadialProfile.exists_pos (h : HasRadialProfile n μ p θ) (hμ : μ ≠ 0) :
    ∃ r, 0 < r ∧ 0 < θ r := by
  by_contra! h1
  have h2 : μ.map (fun x => dist x p) = 0 := by
    rw [h.map_dist, withDensity_eq_zero_iff h.aemeasurable.ennreal_ofReal]
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
    beta_reduce
    rw [le_antisymm (h1 r hr) (h.nonneg r hr), mul_zero, ENNReal.ofReal_zero, Pi.zero_apply]
  exact hμ ((Measure.map_eq_zero_iff measurable_dist_left.aemeasurable).1 h2)

/-! ### The converse -/

private theorem lintegral_pow_sub_one (n : ℕ) {s S : ℝ} (h0 : 0 ≤ s) (h : s ≤ S) :
    ∫⁻ r in Ioc s S, ENNReal.ofReal (n * r ^ (n - 1)) = ENNReal.ofReal (S ^ n - s ^ n) := by
  have h1 : Continuous fun r : ℝ => n * r ^ (n - 1) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (h1.integrableOn_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr =>
      mul_nonneg n.cast_nonneg (pow_nonneg (h0.trans hr.1.le) _))),
    ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_pow n r)
      (h1.intervalIntegrable _ _)]

/-- The volume of an annulus. -/
theorem HasRadialProfile.measure_annulus (h : HasRadialProfile n μ p θ) {s S : ℝ} (hs : 0 ≤ s) :
    μ {x | s < dist x p ∧ dist x p ≤ S} =
      ∫⁻ r in Ioc s S, ENNReal.ofReal (n * omega n * r ^ (n - 1) * θ r) := by
  have h1 : {x | s < dist x p ∧ dist x p ≤ S} = (fun x => dist x p) ⁻¹' Ioc s S := rfl
  have h2 : Ioc s S ∩ Ioi 0 = Ioc s S :=
    inter_eq_left.2 fun r hr => hs.trans_lt hr.1
  rw [h1, ← Measure.map_apply measurable_dist_left measurableSet_Ioc, h.map_dist,
    withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, h2]

private theorem HasRadialProfile.disjoint_le (h : HasRadialProfile n μ p θ) {r R s S : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ R) (h2 : R ≤ s) (h3 : s ≤ S) :
    μ {x | s < dist x p ∧ dist x p ≤ S} * ENNReal.ofReal (R ^ n - r ^ n) ≤
      μ {x | r < dist x p ∧ dist x p ≤ R} * ENNReal.ofReal (S ^ n - s ^ n) := by
  rcases (h0.trans h1).eq_or_lt with hR | hR
  · obtain rfl : r = R := le_antisymm h1 (hR ▸ h0)
    simp
  have hω := (omega_pos n).le
  have hθ : 0 ≤ omega n * θ R := mul_nonneg hω (h.nonneg R hR)
  have key : ∀ t, ENNReal.ofReal (omega n * θ R) * ENNReal.ofReal (n * t ^ (n - 1)) =
      ENNReal.ofReal (n * omega n * t ^ (n - 1) * θ R) := fun t => by
    rw [← ENNReal.ofReal_mul hθ]
    ring_nf
  have h4 : μ {x | s < dist x p ∧ dist x p ≤ S} ≤
      ENNReal.ofReal (omega n * θ R) * ENNReal.ofReal (S ^ n - s ^ n) := by
    rw [h.measure_annulus (hR.le.trans h2), ← lintegral_pow_sub_one n (hR.le.trans h2) h3,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := hR.trans (h2.trans_lt ht.1)
    rw [key]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (h.antitone hR ht0 (h2.trans ht.1.le)) (by positivity))
  have h5 : ENNReal.ofReal (omega n * θ R) * ENNReal.ofReal (R ^ n - r ^ n) ≤
      μ {x | r < dist x p ∧ dist x p ≤ R} := by
    rw [h.measure_annulus h0, ← lintegral_pow_sub_one n h0 h1,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := h0.trans_lt ht.1
    rw [key]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (h.antitone ht0 hR ht.2) (by positivity))
  calc _ ≤ ENNReal.ofReal (omega n * θ R) * ENNReal.ofReal (S ^ n - s ^ n) *
        ENNReal.ofReal (R ^ n - r ^ n) := by gcongr
    _ = ENNReal.ofReal (omega n * θ R) * ENNReal.ofReal (R ^ n - r ^ n) *
        ENNReal.ofReal (S ^ n - s ^ n) := by ring
    _ ≤ _ := by gcongr

private theorem measure_annulus_add (μ : Measure X) (p : X) {r s R : ℝ} (h1 : r ≤ s)
    (h2 : s ≤ R) : μ {x | r < dist x p ∧ dist x p ≤ R} =
      μ {x | r < dist x p ∧ dist x p ≤ s} + μ {x | s < dist x p ∧ dist x p ≤ R} := by
  have h3 : ∀ a b, {x | a < dist x p ∧ dist x p ≤ b} = (fun x => dist x p) ⁻¹' Ioc a b :=
    fun a b => rfl
  rw [h3, h3, h3, ← Ioc_union_Ioc_eq_Ioc h1 h2, preimage_union, measure_union
    ((Ioc_disjoint_Ioc_of_le le_rfl).preimage _) (measurable_dist_left measurableSet_Ioc)]

/-- A profile that does not increase gives the inequality of Bishop and Gromov for annuli. -/
theorem HasRadialProfile.isBishopGromovAt (h : HasRadialProfile n μ p θ) :
    IsBishopGromovAt n μ p := by
  intro r R s S h0 h1 h2 h3 h4
  rcases le_total R s with h5 | h5
  · exact h.disjoint_le h0 h1.le h5 h2.le
  have hs0 := h0.trans h3
  have hadd : ∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c → ENNReal.ofReal (c ^ n - a ^ n) =
      ENNReal.ofReal (b ^ n - a ^ n) + ENNReal.ofReal (c ^ n - b ^ n) := by
    intro a b c ha hab hbc
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (pow_le_pow_left₀ ha hab _))
      (sub_nonneg.2 (pow_le_pow_left₀ (ha.trans hab) hbc _))]
    ring_nf
  have e1 := h.disjoint_le h0 h3 le_rfl h5
  have e2 := h.disjoint_le h0 h3 h5 h4
  have e3 := h.disjoint_le hs0 h5 le_rfl h4
  rw [measure_annulus_add μ p h3 h5, measure_annulus_add μ p h5 h4, hadd r s R h0 h3 h5,
    hadd s R S hs0 h5 h4]
  generalize μ {x | r < dist x p ∧ dist x p ≤ s} = J₁ at *
  generalize μ {x | s < dist x p ∧ dist x p ≤ R} = J₂ at *
  generalize μ {x | R < dist x p ∧ dist x p ≤ S} = J₃ at *
  generalize ENNReal.ofReal (s ^ n - r ^ n) = a₁ at *
  generalize ENNReal.ofReal (R ^ n - s ^ n) = a₂ at *
  generalize ENNReal.ofReal (S ^ n - R ^ n) = a₃ at *
  calc (J₂ + J₃) * (a₁ + a₂) = J₂ * a₁ + J₃ * a₁ + J₃ * a₂ + J₂ * a₂ := by ring
    _ ≤ J₁ * a₂ + J₁ * a₃ + J₂ * a₃ + J₂ * a₂ := by gcongr
    _ = (J₁ + J₂) * (a₂ + a₃) := by ring

/-! ### Example: a ball in `ℝⁿ` -/

private theorem volume_closedBall_eq (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) = ENNReal.ofReal (omega n * r ^ n) := by
  rw [Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin, omega, measureReal_def,
    mul_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- The volume of a ball in `ℝⁿ`, seen from its centre: `θ = 1` up to the radius, and `θ = 0`
beyond. -/
theorem hasRadialProfile_closedBall {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R) :
    HasRadialProfile n (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) 0
      fun r => if r ≤ R then 1 else 0 := by
  have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) :=
    ⟨by simpa using measure_closedBall_lt_top⟩
  refine ⟨fun r _ s _ hrs => ?_, fun r _ => ?_, Measure.ext_of_Iic _ _ fun s => ?_⟩
  · split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hrs.trans h1) h2
    · exact zero_le_one
    · exact le_rfl
  · split_ifs
    exacts [zero_le_one, le_rfl]
  have h1 : (fun x : EuclideanSpace ℝ (Fin n) => dist x 0) ⁻¹' Iic s = closedBall 0 s := rfl
  rw [Measure.map_apply measurable_dist_left measurableSet_Iic, h1,
    Measure.restrict_apply measurableSet_closedBall, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  rcases lt_or_ge s 0 with hs | hs
  · simp [closedBall_eq_empty.2 hs, hs.le]
  have h2 : closedBall (0 : EuclideanSpace ℝ (Fin n)) s ∩ closedBall 0 R =
      closedBall 0 (min s R) := by
    ext x
    simp
  have h3 : ∀ r ∈ Ioc 0 s, ENNReal.ofReal (n * omega n * r ^ (n - 1) * if r ≤ R then 1 else 0) =
      (Iic R).indicator
        (fun r => ENNReal.ofReal (omega n) * ENNReal.ofReal (n * r ^ (n - 1))) r := by
    intro r _
    by_cases h : r ≤ R
    · rw [ite_eq_left h, indicator_of_mem (mem_Iic.2 h), ← ENNReal.ofReal_mul (omega_pos n).le]
      ring_nf
    · rw [ite_eq_right h, indicator_of_notMem (fun h4 => h (mem_Iic.1 h4)), mul_zero,
        ENNReal.ofReal_zero]
  have h4 : Iic R ∩ Ioc 0 s = Ioc 0 (min s R) := by
    ext r
    simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
    tauto
  rw [h2, volume_closedBall_eq n (le_min hs hR), setLIntegral_congr_fun measurableSet_Ioc h3,
    lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, h4,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_pow_sub_one n le_rfl (le_min hs hR), zero_pow hn.ne', sub_zero,
    ENNReal.ofReal_mul (omega_pos n).le]

/-- The density of the centre of a ball in `ℝⁿ` is `1`. -/
theorem hasDensityAt_closedBall (n : ℕ) {R : ℝ} (hR : 0 < R) :
    HasDensityAt n (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) 0 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have h1 : 0 < omega n * r ^ n := mul_pos (omega_pos n) (pow_pos hr.1 n)
  rw [measureReal_restrict_apply measurableSet_closedBall,
    inter_eq_left.2 (closedBall_subset_closedBall hr.2.le), measureReal_def,
    volume_closedBall_eq n hr.1.le, ENNReal.toReal_ofReal h1.le, div_self h1.ne']

end profile

end MetricMeasure
