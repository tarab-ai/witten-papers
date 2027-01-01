/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.HausdorffVolume
import Geomlib.Spectral.FirstEigenvalue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The lowest eigenvalue of the circle

The circle `ℝ / Lℤ` has the volume `L` and the lowest eigenvalue `(2π/L)²`.

The lower bound is the inequality of Wirtinger. For the proof let `v` be a Lipschitz function on `ℝ`
with the period `L`. There is a point `p` with `v(p) = v(p + L/2) = c`, so `v - c` vanishes at both
ends of the two intervals `[p, p + L/2]` and `[p + L/2, p + L]`. For a function `w` which vanishes
at both ends of an interval of length `l`, the inequality `(π/l)² ∫ w² ≤ ∫ w'²` follows from
`0 ≤ ∫ (w' + w T)²` with `T(x) = k tan(k(x - m))`, where `m` is the middle and `k < π/l`.

## Main statements

* `LipschitzWith.mul_integral_sq_le`: the inequality for functions which vanish at both ends.
* `MetricMeasure.vol_addCircle`: the volume of `ℝ / Lℤ` as a metric space is its usual measure.
* `MetricMeasure.firstEigenvalue_addCircle`: the lowest eigenvalue.
-/

open MeasureTheory Set Filter Metric intervalIntegral
open scoped ENNReal NNReal Topology Real

/-! ### The inequality of Wirtinger on an interval -/

section interval

variable {K : ℝ≥0} {w : ℝ → ℝ} {a b : ℝ}

theorem LipschitzWith.intervalIntegrable_deriv_sq (hw : LipschitzWith K w) (a b : ℝ) :
    IntervalIntegrable (fun x => deriv w x ^ 2) volume a b := by
  refine (intervalIntegrable_const (c := (K : ℝ) ^ 2)).mono_fun
    ((measurable_deriv w).pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
  simp only [norm_pow, NNReal.norm_eq]
  gcongr
  exact norm_deriv_le_of_lipschitz hw

private theorem hasDerivAt_tan_scaled {k m x : ℝ} (h : Real.cos (k * (x - m)) ≠ 0) :
    HasDerivAt (fun x => k * Real.tan (k * (x - m)))
      (k ^ 2 + (k * Real.tan (k * (x - m))) ^ 2) x := by
  have h1 : HasDerivAt (fun x => k * (x - m)) k x :=
    (((hasDerivAt_id' x).sub_const m).const_mul k).congr_deriv (mul_one k)
  have h2 : HasDerivAt (fun x => Real.tan (k * (x - m))) (k • (1 / Real.cos (k * (x - m)) ^ 2)) x :=
    HasDerivAt.scomp (h := fun x => k * (x - m)) x (Real.hasDerivAt_tan h) h1
  have h3 : k * (k • (1 / Real.cos (k * (x - m)) ^ 2)) =
      k ^ 2 + (k * Real.tan (k * (x - m))) ^ 2 := by
    rw [smul_eq_mul, mul_pow, Real.tan_eq_sin_div_cos, div_pow]
    field_simp
    rw [Real.cos_sq_add_sin_sq, mul_one]
  exact (h2.const_mul k).congr_deriv h3

private theorem mul_integral_sq_le_aux (hw : LipschitzWith K w) (hab : a < b) (ha : w a = 0)
    (hb : w b = 0) {k : ℝ} (hk : 0 ≤ k) (hk' : k < π / (b - a)) :
    k ^ 2 * ∫ x in a..b, w x ^ 2 ≤ ∫ x in a..b, deriv w x ^ 2 := by
  have hl : 0 < b - a := sub_pos.2 hab
  set m := (a + b) / 2 with hm
  let T : ℝ → ℝ := fun x => k * Real.tan (k * (x - m))
  have hkl : k * (b - a) < π := (lt_div_iff₀ hl).1 hk'
  have hcos : ∀ x ∈ uIcc a b, Real.cos (k * (x - m)) ≠ 0 := fun x hx => by
    rw [uIcc_of_le hab.le] at hx
    have h1 : k * (x - m) ≤ k * ((b - a) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hx.2]) hk
    have h2 : k * (-((b - a) / 2)) ≤ k * (x - m) :=
      mul_le_mul_of_nonneg_left (by linarith [hx.1]) hk
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hT : ∀ x ∈ uIcc a b, HasDerivAt T (k ^ 2 + T x ^ 2) x := fun x hx =>
    hasDerivAt_tan_scaled (hcos x hx)
  have hTc : ContDiffOn ℝ 1 T (uIcc a b) := fun x hx => by
    have h1 : ContDiffAt ℝ 1 (fun x => k * (x - m)) x := by fun_prop
    have h2 : ContDiffAt ℝ 1 (fun x => Real.tan (k * (x - m))) x :=
      ContDiffAt.comp (g := Real.tan) x (Real.contDiffAt_tan.2 (hcos x hx)) h1
    exact (contDiffAt_const.mul h2).contDiffWithinAt
  have hTac := hTc.absolutelyContinuousOnInterval
  have hwac : AbsolutelyContinuousOnInterval w a b :=
    (hw.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  have hw2 : AbsolutelyContinuousOnInterval (fun x => w x * w x) a b := hwac.fun_mul hwac
  have h0 := hw2.integral_deriv_mul_eq_sub hTac
  rw [ha, hb] at h0
  have hi1 := hw.intervalIntegrable_deriv_sq a b
  have hi2 : IntervalIntegrable (fun x => k ^ 2 * w x ^ 2) volume a b :=
    (continuous_const.mul (hw.continuous.pow 2)).intervalIntegrable a b
  have hi3 : IntervalIntegrable (fun x => deriv (fun x => w x * w x) x * T x +
      w x * w x * deriv T x) volume a b :=
    (hw2.intervalIntegrable_deriv.mul_continuousOn hTac.continuousOn).add
      (hTac.intervalIntegrable_deriv.continuousOn_mul hw2.continuousOn)
  have h1 : 0 ≤ ∫ x in a..b, (deriv w x + w x * T x) ^ 2 :=
    integral_nonneg_of_forall hab.le fun x => sq_nonneg _
  have h2 : ∫ x in a..b, (deriv w x + w x * T x) ^ 2 = ∫ x in a..b, (deriv w x ^ 2 -
      k ^ 2 * w x ^ 2 + (deriv (fun x => w x * w x) x * T x + w x * w x * deriv T x)) := by
    refine integral_congr_ae ?_
    filter_upwards [hw.ae_differentiableAt] with x hx hxab
    have h3 : HasDerivAt (fun x => w x * w x) (deriv w x * w x + w x * deriv w x) x :=
      hx.hasDerivAt.mul hx.hasDerivAt
    rw [h3.deriv, (hT x (uIoc_subset_uIcc hxab)).deriv]
    ring
  rw [h2, integral_add (hi1.sub hi2) hi3, integral_sub hi1 hi2, h0,
    intervalIntegral.integral_const_mul] at h1
  linarith

/-- **The inequality of Wirtinger** for a Lipschitz function which vanishes at both ends of an
interval. -/
theorem LipschitzWith.mul_integral_sq_le (hw : LipschitzWith K w) (hab : a < b) (ha : w a = 0)
    (hb : w b = 0) :
    (π / (b - a)) ^ 2 * ∫ x in a..b, w x ^ 2 ≤ ∫ x in a..b, deriv w x ^ 2 := by
  have h0 : 0 < π / (b - a) := div_pos Real.pi_pos (sub_pos.2 hab)
  have h1 : Tendsto (fun k : ℝ => k ^ 2 * ∫ x in a..b, w x ^ 2) (𝓝[<] (π / (b - a)))
      (𝓝 ((π / (b - a)) ^ 2 * ∫ x in a..b, w x ^ 2)) :=
    ((continuous_id.pow 2).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT h0] with k hk
  exact mul_integral_sq_le_aux hw hab ha hb hk.1.le hk.2

/-- **The inequality of Wirtinger** for a Lipschitz function with the period `L`: there is a number
`c` with `(2π/L)² ∫ (v - c)² ≤ ∫ v'²`. -/
theorem LipschitzWith.exists_mul_integral_sub_sq_le {v : ℝ → ℝ} (hv : LipschitzWith K v) {L : ℝ}
    (hL : 0 < L) (hper : Function.Periodic v L) :
    ∃ c p : ℝ, (2 * π / L) ^ 2 * ∫ x in p..(p + L), (v x - c) ^ 2 ≤
      ∫ x in p..(p + L), deriv v x ^ 2 := by
  have hc : Continuous fun t => v (t + L / 2) - v t :=
    (hv.continuous.comp (continuous_id.add continuous_const)).sub hv.continuous
  have hsymm : v (L / 2 + L / 2) - v (L / 2) = -(v (0 + L / 2) - v 0) := by
    rw [add_halves, zero_add, ← hper 0, zero_add]
    ring
  obtain ⟨p, hp⟩ : (0 : ℝ) ∈ range fun t => v (t + L / 2) - v t := by
    rcases le_total (v (0 + L / 2) - v 0) 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨0, h⟩ ⟨L / 2, by simp only [hsymm]; linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨L / 2, by simp only [hsymm]; linarith⟩ ⟨0, h⟩
  have hp' : v (p + L / 2) = v p := sub_eq_zero.1 hp
  have hw : LipschitzWith K fun x => v x - v p := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_sub_right]
    exact hv.dist_le_mul x y
  have hd : deriv (fun x => v x - v p) = deriv v := funext fun x => deriv_sub_const _
  have h1 := hw.mul_integral_sq_le (a := p) (b := p + L / 2) (by linarith) (sub_self _)
    (by rw [hp', sub_self])
  have h2 := hw.mul_integral_sq_le (a := p + L / 2) (b := p + L) (by linarith)
    (by rw [hp', sub_self]) (by rw [hper p, sub_self])
  have h3 : π / (p + L / 2 - p) = 2 * π / L := by
    rw [add_sub_cancel_left]
    field_simp
  have h4 : π / (p + L - (p + L / 2)) = 2 * π / L := by
    rw [add_sub_add_left_eq_sub, sub_half]
    field_simp
  rw [h3, hd] at h1
  rw [h4, hd] at h2
  refine ⟨v p, p, ?_⟩
  have hc2 : Continuous fun x => (v x - v p) ^ 2 := (hv.continuous.sub continuous_const).pow 2
  rw [← integral_add_adjacent_intervals (hc2.intervalIntegrable p (p + L / 2))
      (hc2.intervalIntegrable (p + L / 2) (p + L)),
    ← integral_add_adjacent_intervals (hv.intervalIntegrable_deriv_sq p (p + L / 2))
      (hv.intervalIntegrable_deriv_sq (p + L / 2) (p + L)), mul_add]
  exact add_le_add h1 h2

end interval

/-! ### The circle -/

namespace AddCircle

variable {L : ℝ}

theorem lipschitzWith_coe (L : ℝ) : LipschitzWith 1 ((↑) : ℝ → AddCircle L) :=
  LipschitzWith.mk_one fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm

/-- The map `ℝ → ℝ / Lℤ` preserves the distances up to `L/2`. -/
theorem dist_coe_coe (hL : 0 < L) {x y : ℝ} (h : dist x y ≤ L / 2) :
    dist (x : AddCircle L) y = dist x y := by
  rw [dist_eq_norm, ← coe_sub, Real.dist_eq]
  rw [Real.dist_eq] at h
  exact (norm_coe_eq_abs_iff L hL.ne').2 (by rwa [abs_of_pos hL])

/-- Two points of the circle have representatives with the same distance. -/
theorem exists_coe_dist_eq (x : ℝ) (z : AddCircle L) :
    ∃ y : ℝ, (y : AddCircle L) = z ∧ dist y x = dist z x := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
  -- the representative of `s - x` with the smallest absolute value
  refine ⟨s - round (L⁻¹ * (s - x)) * L, ?_, ?_⟩
  · rw [coe_sub, sub_eq_self, ← zsmul_eq_mul]
    exact (coe_eq_zero_iff L).2 ⟨_, rfl⟩
  · rw [Real.dist_eq, sub_right_comm, ← norm_eq L, dist_eq_norm, coe_sub]

theorem image_coe_ball (L x r : ℝ) :
    ((↑) : ℝ → AddCircle L) '' ball x r = ball (x : AddCircle L) r := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact ((lipschitzWith_coe L).dist_le_mul y x).trans_lt (by simpa using hy)
  · obtain ⟨y, rfl, hy⟩ := exists_coe_dist_eq x z
    exact ⟨y, by rwa [mem_ball, hy], rfl⟩

theorem map_coe_nhdsNE (hL : 0 < L) (x : ℝ) :
    map ((↑) : ℝ → AddCircle L) (𝓝[≠] x) = 𝓝[≠] (x : AddCircle L) := by
  have hL4 : 0 < L / 4 := by positivity
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) fun s hs => ?_
  · exact ((lipschitzWith_coe L).continuous.tendsto x).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hL4)]
      with y hy hyx h
    refine hy (dist_eq_zero.1 ?_)
    rw [← dist_coe_coe hL ((mem_ball.1 hyx).le.trans (by linarith)), h, dist_self]
  · obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.1 hs
    refine Metric.mem_nhdsWithin_iff.2 ⟨r, hr, ?_⟩
    rintro z ⟨hz, hzx⟩
    rw [← image_coe_ball] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hrs ⟨hy, fun h => hzx (congrArg _ h)⟩

theorem continuous_coe (L : ℝ) : Continuous ((↑) : ℝ → AddCircle L) :=
  (lipschitzWith_coe L).continuous

end AddCircle

namespace MetricMeasure

/-- The slope of a differentiable function on `ℝ`. -/
private theorem lipAt_real {v : ℝ → ℝ} {t : ℝ} (hv : DifferentiableAt ℝ v t) :
    lipAt v t = ‖deriv v t‖ₑ := by
  refine Tendsto.limsup_eq ?_
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hv.hasDerivAt).eNorm
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h2 : y - t ≠ 0 := sub_ne_zero.2 hy
  rw [slope_def_field, eDist_eq_eNorm_sub, div_eq_mul_inv, eNorm_mul, eNorm_inv h2,
    ENNReal.div_eq_inv_mul, mul_comm]

variable {L : ℝ} {K : ℝ≥0} {u : AddCircle L → ℝ}

private theorem lipAt_coe (hL : 0 < L) {t : ℝ}
    (hu : DifferentiableAt ℝ (fun t : ℝ => u t) t) :
    lipAt u t = ‖deriv (fun t : ℝ => u t) t‖ₑ := by
  rw [← lipAt_real hu, lipAt, ← AddCircle.map_coe_nhdsNE hL, lipAt, ← limsup_comp]
  refine limsup_congr ?_
  have hL4 : 0 < L / 4 := by positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hL4)] with y hy
  rw [Function.comp_apply, edist_dist, edist_dist,
    AddCircle.dist_coe_coe hL ((mem_ball.1 hy).le.trans (by linarith))]

variable [hL : Fact (0 < L)]

/-- **The volume of the circle** `ℝ / Lℤ` as a metric space is its usual measure, of mass `L`. -/
theorem vol_addCircle : vol 1 (AddCircle L) = volume := by
  have hL0 : 0 < L := hL.out
  -- arcs of length `L/2`
  have hvolR : ∀ s : Set ℝ, (μHE[1] : Measure ℝ) s = volume s := fun s => by
    have h1 := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ)
    rw [Module.finrank_self] at h1
    rw [h1]
  have hle : ∀ r : ℝ, vol 1 (AddCircle L) (ball ((0 : ℝ) : AddCircle L) r) ≤
      ENNReal.ofReal (2 * r) := fun r => by
    have h1 := ((AddCircle.lipschitzWith_coe L).lipschitzOnWith
      (s := ball 0 r)).euclideanHausdorffMeasure_image_le 1
    rwa [AddCircle.image_coe_ball, hvolR, Real.volume_ball, ENNReal.coe_one, one_pow,
      one_mul] at h1
  have hfin : IsFiniteMeasure (vol 1 (AddCircle L)) := ⟨by
    have h1 : (univ : Set (AddCircle L)) = ball ((0 : ℝ) : AddCircle L) L := by
      refine (eq_univ_of_forall fun x => ?_).symm
      rw [mem_ball, QuotientAddGroup.mk_zero, dist_zero_right]
      have := AddCircle.norm_le_half_period L hL0.ne' (x := x)
      rw [abs_of_pos hL0] at this
      linarith
    rw [h1]
    exact (hle L).trans_lt ENNReal.ofReal_lt_top⟩
  have hinv : (vol 1 (AddCircle L)).IsAddLeftInvariant := ⟨fun g =>
    ((IsometryEquiv.addLeft g).measurePreserving_euclideanHausdorffMeasure 1).map_eq⟩
  have h1 := Measure.isAddInvariant_eq_smul_of_compactSpace (vol 1 (AddCircle L)) volume
  -- the value on one arc
  set B : Set ℝ := ball 0 (L / 4)
  have hdist : ∀ x ∈ B, ∀ y ∈ B, dist (x : AddCircle L) y = dist x y := fun x hx y hy =>
    AddCircle.dist_coe_coe hL0 (by
      linarith [dist_triangle_right x y 0, mem_ball.1 hx, mem_ball.1 hy])
  have hinj : InjOn ((↑) : ℝ → AddCircle L) B := fun x hx y hy hxy => by
    rw [← dist_eq_zero, ← hdist x hx y hy, hxy, dist_self]
  have hge : ENNReal.ofReal (2 * (L / 4)) ≤
      vol 1 (AddCircle L) (ball ((0 : ℝ) : AddCircle L) (L / 4)) := by
    have h2 : LipschitzOnWith 1 (Function.invFunOn ((↑) : ℝ → AddCircle L) B)
        (((↑) : ℝ → AddCircle L) '' B) := LipschitzOnWith.of_dist_le_mul (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [hinj.leftInvOn_invFunOn hx, hinj.leftInvOn_invFunOn hy, hdist x hx y hy, NNReal.coe_one,
        one_mul])
    have h3 := h2.euclideanHausdorffMeasure_image_le 1
    rwa [hinj.leftInvOn_invFunOn.image_image, AddCircle.image_coe_ball, hvolR, Real.volume_ball,
      ENNReal.coe_one, one_pow, one_mul] at h3
  have h2 : volume (ball ((0 : ℝ) : AddCircle L) (L / 4)) = ENNReal.ofReal (2 * (L / 4)) := by
    rw [← measure_congr (AddCircle.closedBall_ae_eq_ball), AddCircle.volume_closedBall,
      min_eq_right (by linarith)]
  have h3 := (hle (L / 4)).antisymm hge
  rw [h1, _root_.smul_apply, h2, ENNReal.smul_def, smul_eq_mul] at h3
  have h4 : ENNReal.ofReal (2 * (L / 4)) ≠ 0 := by simpa using hL0
  have h5 : ((vol 1 (AddCircle L)).addHaarScalarFactor volume : ℝ≥0∞) = 1 :=
    (ENNReal.mul_eq_right h4 ENNReal.ofReal_ne_top).1 h3
  rw [h1, ENNReal.coe_eq_one.1 h5, one_smul]

theorem vol_real_univ_addCircle : (vol 1 (AddCircle L)).real univ = L := by
  rw [vol_addCircle, measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal hL.out.le]

/-- The energy of a Lipschitz function on the circle. -/
theorem energy_addCircle (hu : LipschitzWith K u) (p : ℝ) :
    energy (vol 1 (AddCircle L)) u = ∫ t in p..(p + L), deriv (fun t : ℝ => u t) t ^ 2 := by
  have hv : LipschitzWith (K * 1) fun t : ℝ => u t := hu.comp (AddCircle.lipschitzWith_coe L)
  rw [energy, vol_addCircle, ← AddCircle.lintegral_preimage L p,
    integral_of_le (by linarith [hL.out]), integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun x => sq_nonneg _) ((measurable_deriv _).pow_const 2).aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hv.ae_differentiableAt] with t ht
  rw [lipAt_coe hL.out ht, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
    sq_abs]

/-- The variance is at most the mean square distance from any number. -/
theorem variance_le_integral_sub_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (h1 : Integrable f μ)
    (h2 : Integrable (fun x => f x ^ 2) μ) (c : ℝ) :
    variance μ f ≤ ∫ x, (f x - c) ^ 2 ∂μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [variance]
  have hV : 0 < μ.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (by simpa using hμ) (measure_ne_top μ _)
  have h3 : ∀ x, (f x - c) ^ 2 = f x ^ 2 - 2 * c * f x + c ^ 2 := fun x => by ring
  have h4 : ∫ x, (f x - c) ^ 2 ∂μ =
      (∫ x, f x ^ 2 ∂μ) - 2 * c * (∫ x, f x ∂μ) + μ.real univ * c ^ 2 := by
    simp_rw [h3]
    rw [integral_add (f := fun x => f x ^ 2 - 2 * c * f x) (h2.sub (h1.const_mul _))
      (integrable_const _), integral_sub h2 (h1.const_mul _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, smul_eq_mul]
  have h5 : (∫ x, f x ^ 2 ∂μ) - 2 * c * (∫ x, f x ∂μ) + μ.real univ * c ^ 2 -
      ((∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 / μ.real univ) =
      (∫ x, f x ∂μ - c * μ.real univ) ^ 2 / μ.real univ := by
    field_simp
    ring
  rw [variance_eq h1 h2, h4]
  have := div_nonneg (sq_nonneg (∫ x, f x ∂μ - c * μ.real univ)) hV.le
  linarith

/-- **The lowest eigenvalue of the circle** `ℝ / Lℤ` is `(2π/L)²`. -/
theorem firstEigenvalue_addCircle :
    firstEigenvalue (vol 1 (AddCircle L)) = (2 * π / L) ^ 2 := by
  have hL0 : 0 < L := hL.out
  have hfin : IsFiniteMeasure (vol 1 (AddCircle L)) := by
    rw [vol_addCircle]
    infer_instance
  set k := 2 * π / L with hk
  have hk0 : 0 < k := by positivity
  have hkL : k * L = 2 * π := div_mul_cancel₀ _ hL0.ne'
  -- the function `cos (2πt/L)`
  have hper : Function.Periodic (fun t => Real.cos (k * t)) L := fun t => by
    simp only
    rw [mul_add, hkL, Real.cos_add_two_pi]
  have hd : ∀ t, HasDerivAt (fun t => Real.cos (k * t)) (-Real.sin (k * t) * k) t := fun t =>
    ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_id' t).const_mul k)).congr_deriv (by ring)
  let u : AddCircle L → ℝ := hper.lift
  have hu : LipschitzWith k.toNNReal u := by
    have h1 : LipschitzWith k.toNNReal fun t => Real.cos (k * t) := by
      refine lipschitzWith_of_nnNorm_deriv_le (fun t => (hd t).differentiableAt) fun t => ?_
      rw [(hd t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hk0.le, norm_mul,
        norm_neg, Real.norm_of_nonneg hk0.le]
      exact mul_le_of_le_one_left hk0.le (Real.abs_sin_le_one _)
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨s, rfl, hs⟩ := AddCircle.exists_coe_dist_eq t x
    exact (h1.dist_le_mul s t).trans_eq (congrArg _ hs)
  have hcos : ∫ t in (0 : ℝ)..(0 + L), Real.cos (k * t) = 0 := by
    rw [zero_add, integral_comp_mul_left (fun t => Real.cos t) hk0.ne', mul_zero, hkL,
      integral_cos]
    simp
  have hcos2 : ∫ t in (0 : ℝ)..(0 + L), Real.cos (k * t) ^ 2 = L / 2 := by
    rw [zero_add, integral_comp_mul_left (fun t => Real.cos t ^ 2) hk0.ne', mul_zero, hkL,
      integral_cos_sq, hk]
    simp
    field_simp
  have hsin2 : ∫ t in (0 : ℝ)..(0 + L), deriv (fun t => Real.cos (k * t)) t ^ 2 =
      k ^ 2 * (L / 2) := by
    have h1 : ∀ t, deriv (fun t => Real.cos (k * t)) t ^ 2 = k ^ 2 * Real.sin (k * t) ^ 2 :=
      fun t => by rw [(hd t).deriv]; ring
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul, zero_add,
      integral_comp_mul_left (fun t => Real.sin t ^ 2) hk0.ne', mul_zero, hkL, integral_sin_sq, hk]
    simp only [Real.sin_zero, Real.sin_two_pi, zero_mul, sub_zero, zero_add, smul_eq_mul]
    field_simp
  have hint : ∀ {f : AddCircle L → ℝ}, Continuous f → Integrable f (vol 1 (AddCircle L)) :=
    fun hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvar : variance (vol 1 (AddCircle L)) u = L / 2 := by
    rw [variance_eq (hint hu.continuous) (hint (hu.continuous.pow 2)), vol_addCircle,
      ← AddCircle.intervalIntegral_preimage L 0, ← AddCircle.intervalIntegral_preimage L 0]
    have h1 : ∫ t in (0 : ℝ)..(0 + L), u t = 0 := hcos
    have h2 : ∫ t in (0 : ℝ)..(0 + L), u t ^ 2 = L / 2 := hcos2
    rw [h1, h2]
    simp
  have hen : energy (vol 1 (AddCircle L)) u = k ^ 2 * (L / 2) :=
    (energy_addCircle hu 0).trans hsin2
  have hvar0 : 0 < variance (vol 1 (AddCircle L)) u := by rw [hvar]; positivity
  refine le_antisymm ?_ (le_csInf ⟨_, u, ⟨_, hu⟩, hvar0, rfl⟩ ?_)
  · refine (firstEigenvalue_le hu hvar0).trans_eq ?_
    rw [hen, hvar]
    field_simp
  -- the lower bound
  rintro l ⟨f, ⟨K, hf⟩, hf0, rfl⟩
  rw [le_div_iff₀ hf0]
  have hfv : LipschitzWith (K * 1) fun t : ℝ => f t := hf.comp (AddCircle.lipschitzWith_coe L)
  obtain ⟨c, p, h1⟩ := hfv.exists_mul_integral_sub_sq_le hL0 fun t =>
    congrArg f (AddCircle.coe_add_period L t)
  rw [energy_addCircle hf p]
  refine le_trans ?_ h1
  have h2 := variance_le_integral_sub_sq (hint hf.continuous) (hint (hf.continuous.pow 2)) c
  have h3 : ∫ t in p..(p + L), (f t - c) ^ 2 = ∫ x, (f x - c) ^ 2 ∂vol 1 (AddCircle L) := by
    rw [vol_addCircle]
    exact AddCircle.intervalIntegral_preimage L p fun x => (f x - c) ^ 2
  rw [h3]
  gcongr

end MetricMeasure
