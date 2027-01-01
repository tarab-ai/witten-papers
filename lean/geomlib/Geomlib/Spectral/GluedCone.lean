/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.PolarPoincare
import Geomlib.Crystallographic.Quotient
import Geomlib.Spectral.GluedConeVolume
import Geomlib.Spectral.OnePoint

/-!
# The lowest eigenvalue of the glued cone

Let `X` be the flat cone of angle `2π / m`, cut off at the distance `R` from the vertex, with the
edge glued to itself by the half turn, and let `m ≥ 3`. The lowest eigenvalue of `X` is
`(j / R)²`, where `j = 3.8317…` is the first zero of the Bessel function `J₁`. This is the lowest
eigenvalue of the radial functions, and it is the largest value that is possible with the density
`1 / m` of the vertex and the volume `π R² / m`.

For the lower bound a function on `X` is written in polar coordinates, where it has the period
`2π / m` in the angle, and on the edge the period `π / m`; then
`PolarPoincare.mul_integral_angularSq_le` applies.

## Main statements

* `GluedCone.integral_eq`: the integral over the glued cone in polar coordinates.
* `GluedCone.le_energy`: the energy is at least the energy in polar coordinates.
* `GluedCone.firstEigenvalue_eq`: `λ₁ = (j / R)²` for `m ≥ 3`.
-/

open MeasureTheory Set Metric Filter MetricMeasure PolarPoincare
open scoped Topology ENNReal NNReal

noncomputable section

namespace GluedCone

variable {m : ℕ} {R : ℝ}

/-! ### Polar coordinates -/

/-- The point of the disc with the polar coordinates `r`, `θ`; a radius outside of `[0, R]` is
replaced by the nearest one in this interval. -/
def polar (R r θ : ℝ) : ℂ := (max 0 (min r R) : ℝ) * Complex.exp (Complex.I * θ)

/-- The point of the unit circle with the angle `θ`. -/
theorem norm_exp (θ : ℝ) : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The distance of the point with the polar coordinates `r`, `θ` from the centre. -/
theorem norm_polar (r θ : ℝ) : ‖polar R r θ‖ = max 0 (min r R) := by
  rw [polar, norm_mul, norm_exp, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]

/-- The point with the polar coordinates `r`, `θ` for `0 ≤ r ≤ R`. -/
theorem polar_eq {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ R) (θ : ℝ) :
    polar R r θ = r * Complex.exp (Complex.I * θ) := by
  rw [polar, min_eq_left h1, max_eq_right h0]

/-- The polar coordinates of Mathlib. -/
theorem polarCoord_symm_eq {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ R) (θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = polar R r θ := by
  rw [polar_eq h0 h1, Complex.polarCoord_symm_apply, mul_comm Complex.I, Complex.exp_mul_I]
  push_cast
  ring

/-- The point depends continuously on `r` and `θ`. -/
theorem continuous_polar : Continuous fun p : ℝ × ℝ => polar R p.1 p.2 := by
  unfold polar
  fun_prop

/-- A chord of the unit circle is at most as long as the arc. -/
theorem norm_exp_sub_exp_le (θ θ' : ℝ) :
    ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * θ')‖ ≤ |θ - θ'| := by
  have h1 : Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * θ') =
      Complex.exp (Complex.I * θ') * (Complex.exp (Complex.I * (θ - θ' : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    push_cast
    ring_nf
  rw [h1, norm_mul, norm_exp, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

variable [NeZero m] [Fact (0 < R)]

omit [NeZero m] in
/-- The points are in the disc. -/
theorem norm_polar_le (r θ : ℝ) : ‖polar R r θ‖ ≤ R := by
  rw [norm_polar]
  exact max_le (Fact.out : 0 < R).le (min_le_right _ _)

/-- A function on the glued cone in polar coordinates. -/
def lift (u : GluedCone m R → ℝ) (r θ : ℝ) : ℝ := u (mk m R (polar R r θ))

/-- A Lipschitz function on the glued cone is Lipschitz in polar coordinates. -/
theorem isPolarLipschitz_lift {u : GluedCone m R → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    IsPolarLipschitz K (lift u) := by
  have h0 (z w : ℂ) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) : dist (u (mk m R z)) (u (mk m R w)) ≤
      K * ‖z - w‖ := by
    refine (hu.dist_le_mul _ _).trans ?_
    gcongr
    simpa [dist_eq_norm] using (lipschitzOnWith_mk (m := m) (R := R)).dist_le_mul z
      (mem_closedBall_zero_iff.2 hz) w (mem_closedBall_zero_iff.2 hw)
  refine ⟨?_, fun θ => LipschitzWith.of_dist_le_mul fun x y => ?_,
    fun r => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · exact hu.continuous.comp ((lipschitzOnWith_mk (m := m) (R := R)).continuousOn.comp_continuous
      continuous_polar fun p => mem_closedBall_zero_iff.2 (norm_polar_le _ _))
  · refine (h0 _ _ (norm_polar_le _ _) (norm_polar_le _ _)).trans ?_
    gcongr
    rw [polar, polar, ← sub_mul, norm_mul, norm_exp, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, Real.dist_eq]
    rw [max_comm 0, max_comm 0]
    exact (abs_max_sub_max_le_abs _ _ _).trans (by
      simpa using abs_min_sub_min_le_max x R y R)
  · refine (h0 _ _ (norm_polar_le _ _) (norm_polar_le _ _)).trans ?_
    rw [polar, polar, ← mul_sub, norm_mul, Complex.norm_real, NNReal.coe_mul, mul_assoc,
      coe_nnNorm, Real.dist_eq]
    gcongr
    · rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_eq_abs]
      exact max_le (abs_nonneg _) ((min_le_left _ _).trans (le_abs_self _))
    · exact norm_exp_sub_exp_le x y

variable (m) in
/-- The angle `2π / m` of the cone. -/
def angle : ℝ := 2 * Real.pi / m

omit [Fact (0 < R)] in
/-- The angle is positive. -/
theorem angle_pos : 0 < angle m :=
  div_pos Real.two_pi_pos (Nat.cast_pos.2 (Nat.pos_of_neZero m))

omit [Fact (0 < R)] in
/-- The angle is `2π / m`. -/
theorem mul_angle : m * angle m = 2 * Real.pi :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne m))

/-- The period in the angle. -/
theorem lift_add_angle (u : GluedCone m R → ℝ) (r θ : ℝ) :
    lift u r (θ + angle m) = lift u r θ := by
  have hg : Complex.exp (Complex.I * (angle m : ℝ)) ∈ rotations m := by
    change _ ^ m = _
    rw [← Complex.exp_natCast_mul, show (m : ℂ) * (Complex.I * (angle m : ℝ)) =
      ((m * angle m : ℝ) : ℂ) * Complex.I by push_cast; ring, mul_angle]
    push_cast
    exact Complex.exp_two_pi_mul_I
  rw [lift, lift, ← mk_mul hg (polar R r θ)]
  congr 2
  rw [polar, polar, mul_left_comm, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The period on the edge. -/
theorem lift_add_half_angle (u : GluedCone m R → ℝ) (θ : ℝ) :
    lift u R (θ + angle m / 2) = lift u R θ := by
  have hR : 0 < R := Fact.out
  have hg : Complex.exp (Complex.I * (angle m / 2 : ℝ)) ∈ rotations (2 * m) := by
    change _ ^ (2 * m) = _
    rw [← Complex.exp_natCast_mul, show ((2 * m : ℕ) : ℂ) * (Complex.I * (angle m / 2 : ℝ)) =
      ((m * angle m : ℝ) : ℂ) * Complex.I by push_cast; ring, mul_angle]
    push_cast
    exact Complex.exp_two_pi_mul_I
  rw [lift, lift, ← mk_mul_of_norm_eq hg (z := polar R R θ) (by
    rw [norm_polar, min_self, max_eq_right hR.le])]
  congr 2
  rw [polar, polar, mul_left_comm, ← Complex.exp_add]
  push_cast
  ring_nf

/-- For `r = 0` the function does not depend on the angle. -/
theorem lift_zero (u : GluedCone m R → ℝ) (θ : ℝ) : lift u 0 θ = lift u 0 0 := by
  have hR : 0 < R := Fact.out
  rw [lift, lift, polar_eq le_rfl hR.le, polar_eq le_rfl hR.le]
  simp

omit [Fact (0 < R)] in
/-- The integral of a function with the period `2π / m` over a whole turn. -/
theorem integral_turn {p : ℝ → ℝ} (hp : Function.Periodic p (angle m))
    (hi : ∀ a b, IntervalIntegrable p volume a b) :
    ∫ θ in Ioo (-Real.pi) Real.pi, p θ = m * ∫ θ in 0..angle m, p θ := by
  have h1 := hp.intervalIntegral_add_zsmul_eq m (-Real.pi) hi
  rw [hp.intervalIntegral_add_eq (-Real.pi) 0, zero_add, zsmul_eq_mul, zsmul_eq_mul,
    Int.cast_natCast, mul_angle, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
  rw [← h1, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo]

/-! ### Integrals -/

omit [NeZero m] [Fact (0 < R)] in
/-- The integral over the disc in polar coordinates. -/
theorem integral_closedBall_eq (F : ℂ → ℝ) : ∫ z in closedBall 0 R, F z =
    ∫ p in Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi, F (polar R p.1 p.2) * p.1 := by
  have h0 (r θ : ℝ) (h : 0 < r) : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos h]
  rw [← integral_indicator measurableSet_closedBall, ← Complex.integral_comp_polarCoord_symm,
    ← integral_indicator polarCoord.open_target.measurableSet,
    ← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  obtain ⟨r, θ⟩ := p
  by_cases hp : (r, θ) ∈ Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi
  · have hr : 0 < r ∧ r ≤ R := hp.1
    have ht : (r, θ) ∈ polarCoord.target := ⟨hr.1, hp.2⟩
    rw [indicator_of_mem hp, indicator_of_mem ht, indicator_of_mem
      (mem_closedBall_zero_iff.2 ((h0 r θ hr.1).trans_le hr.2)), polarCoord_symm_eq hr.1.le hr.2,
      smul_eq_mul, mul_comm]
  · rw [indicator_of_notMem hp]
    by_cases ht : (r, θ) ∈ polarCoord.target
    · have hr : 0 < r := ht.1
      rw [indicator_of_mem ht, indicator_of_notMem, smul_zero]
      rw [mem_closedBall_zero_iff, h0 r θ hr]
      exact fun h => hp ⟨⟨hr, h⟩, ht.2⟩
    · rw [indicator_of_notMem ht]

omit [NeZero m] [Fact (0 < R)] in
/-- The integral over the disc without the centre and the edge, for functions with values in
`[0, ∞]`. -/
theorem lintegral_regular_eq (F : ℂ → ℝ≥0∞) : ∫⁻ z in regular R, F z =
    ∫⁻ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 * F (polar R p.1 p.2) := by
  have h0 (r θ : ℝ) (h : 0 < r) : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos h]
  rw [← lintegral_indicator (isOpen_regular R).measurableSet,
    ← Complex.lintegral_comp_polarCoord_symm,
    ← lintegral_indicator polarCoord.open_target.measurableSet,
    ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  refine lintegral_congr fun p => ?_
  obtain ⟨r, θ⟩ := p
  by_cases hp : (r, θ) ∈ Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi
  · have hr : 0 < r ∧ r < R := hp.1
    have ht : (r, θ) ∈ polarCoord.target := ⟨hr.1, hp.2⟩
    have hz : Complex.polarCoord.symm (r, θ) ∈ regular R := by
      refine ⟨mem_ball_zero_iff.2 ((h0 r θ hr.1).trans_lt hr.2), fun h => ?_⟩
      have h1 := h0 r θ hr.1
      rw [mem_singleton_iff.1 h, norm_zero] at h1
      exact hr.1.ne h1
    rw [indicator_of_mem hp, indicator_of_mem ht, indicator_of_mem hz,
      polarCoord_symm_eq hr.1.le hr.2.le, smul_eq_mul]
  · rw [indicator_of_notMem hp]
    by_cases ht : (r, θ) ∈ polarCoord.target
    · have hr : 0 < r := ht.1
      rw [indicator_of_mem ht, indicator_of_notMem, smul_zero]
      intro h
      have h1 := mem_ball_zero_iff.1 h.1
      rw [h0 r θ hr] at h1
      exact hp ⟨⟨hr, h1⟩, ht.2⟩
    · rw [indicator_of_notMem ht]

/-- **The integral over the glued cone** in polar coordinates. -/
theorem integral_eq {f : GluedCone m R → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂vol 2 (GluedCone m R) =
      ∫ r in 0..R, (∫ θ in 0..angle m, lift f r θ) * r := by
  have hR : 0 < R := Fact.out
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hc : Continuous (Function.uncurry (lift f)) :=
    hf.comp ((lipschitzOnWith_mk (m := m) (R := R)).continuousOn.comp_continuous
      continuous_polar fun p => mem_closedBall_zero_iff.2 (norm_polar_le _ _))
  have h1 : m * ∫ x, f x ∂vol 2 (GluedCone m R) = ∫ z in closedBall 0 R, f (mk m R z) := by
    rw [← integral_map (aemeasurable_mk m R) hf.aestronglyMeasurable, map_mk,
      integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
  have h2 : ∫ z in closedBall 0 R, f (mk m R z) =
      ∫ p in Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi, lift f p.1 p.2 * p.1 :=
    integral_closedBall_eq fun z => f (mk m R z)
  have h3 : IntegrableOn (fun p : ℝ × ℝ => lift f p.1 p.2 * p.1)
      (Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi) := by
    have h4 : IntegrableOn (fun p : ℝ × ℝ => lift f p.1 p.2 * p.1)
        (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) :=
      ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        (hc.mul continuous_fst).continuousOn
    exact h4.mono_set (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have h5 (r : ℝ) : ∫ θ in Ioo (-Real.pi) Real.pi, lift f r θ * r =
      m * ((∫ θ in 0..angle m, lift f r θ) * r) := by
    have h4 : Continuous (lift f r) := hc.uncurry_left r
    have h5 : Function.Periodic (lift f r) (angle m) := lift_add_angle f r
    have h6 := integral_turn h5 fun a b => h4.intervalIntegrable a b
    rw [integral_mul_const, h6, mul_assoc]
  refine mul_left_cancel₀ hm ?_
  rw [h1, h2, Measure.volume_eq_prod, setIntegral_prod _ h3,
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hR.le]
  exact integral_congr_ae (.of_forall h5)

/-! ### The energy -/

omit [NeZero m] [Fact (0 < R)] in
/-- The two partial derivatives in polar coordinates at a point of differentiability. -/
theorem deriv_sq_add_le {U : ℂ → ℝ} {r θ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hU : DifferentiableAt ℝ U (polar R r θ)) :
    deriv (fun r => U (polar R r θ)) r ^ 2 * r + deriv (fun θ => U (polar R r θ)) θ ^ 2 / r ≤
      r * ‖fderiv ℝ U (polar R r θ)‖ ^ 2 := by
  set L := fderiv ℝ U (polar R r θ) with hL
  set e : ℂ := Complex.exp (Complex.I * θ) with he
  have hexp : HasDerivAt (fun θ : ℝ => Complex.exp (Complex.I * θ)) (Complex.I * e) θ := by
    have h1 : HasDerivAt (fun θ : ℝ => Complex.I * (θ : ℂ)) (Complex.I * 1) θ :=
      (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
    have h2 := h1.cexp
    rwa [mul_one, mul_comm] at h2
  have h1 : HasDerivAt (fun r => U (polar R r θ)) (L e) r := by
    have h2 : HasDerivAt (fun r => polar R r θ) e r := by
      have h3 : HasDerivAt (fun r : ℝ => (r : ℂ) * e) (1 * e) r :=
        (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const e
      rw [one_mul] at h3
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hr hrR] with s hs using polar_eq hs.1.le hs.2.le θ
    exact hU.hasFDerivAt.comp_hasDerivAt r h2
  have h2 : HasDerivAt (fun θ => U (polar R r θ)) (r * L (Complex.I * e)) θ := by
    have h3 : HasDerivAt (fun θ => polar R r θ) ((r : ℂ) * (Complex.I * e)) θ := by
      have h4 := hexp.const_mul (r : ℂ)
      refine h4.congr_of_eventuallyEq (.of_forall fun θ => polar_eq hr.le hrR.le θ)
    have h4 := hU.hasFDerivAt.comp_hasDerivAt θ h3
    rwa [← Complex.real_smul, map_smul, smul_eq_mul] at h4
  rw [h1.deriv, h2.deriv]
  set a := L e
  set b := L (Complex.I * e)
  have h3 : a ^ 2 + b ^ 2 ≤ ‖L‖ ^ 2 := by
    have h4 : L ((a + b * Complex.I) * e) = a ^ 2 + b ^ 2 := by
      have h5 : ((a : ℂ) + b * Complex.I) * e = a • e + b • (Complex.I * e) := by
        simp only [Complex.real_smul]
        ring
      rw [h5, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sq, sq]
    have h5 := L.le_opNorm ((a + b * Complex.I) * e)
    have h6 : ‖(a : ℂ) + b * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    rw [h4, norm_mul, he, norm_exp, mul_one, ← h6, Real.norm_eq_abs, abs_sq] at h5
    rw [← h6]
    rcases (norm_nonneg ((a : ℂ) + b * Complex.I)).eq_or_lt with h7 | h7
    · rw [← h7, sq, zero_mul]
      positivity
    · have h8 : ‖(a : ℂ) + b * Complex.I‖ ≤ ‖L‖ := le_of_mul_le_mul_right (by rwa [← sq]) h7
      gcongr
  calc a ^ 2 * r + (r * b) ^ 2 / r = r * (a ^ 2 + b ^ 2) := by field_simp
    _ ≤ r * ‖L‖ ^ 2 := by gcongr

/-- The square of the gradient in polar coordinates, times `r`. -/
def density (u : GluedCone m R → ℝ) (r θ : ℝ) : ℝ :=
  deriv (fun r => lift u r θ) r ^ 2 * r + deriv (lift u r) θ ^ 2 / r

/-- The integrand is `≥ 0`. -/
theorem density_nonneg (u : GluedCone m R → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    0 ≤ density u r θ := by
  unfold density
  positivity

/-- The integrand is at most `r` times the square of the norm of the derivative. -/
theorem density_le {u : GluedCone m R → ℝ} {U : ℂ → ℝ} (h : ∀ z, u (mk m R z) = U z) {r θ : ℝ}
    (hr : 0 < r) (hrR : r < R) (hU : DifferentiableAt ℝ U (polar R r θ)) :
    density u r θ ≤ r * ‖fderiv ℝ U (polar R r θ)‖ ^ 2 := by
  have h1 : lift u = fun r θ => U (polar R r θ) := funext fun r => funext fun θ => h _
  rw [density, h1]
  exact deriv_sq_add_le hr hrR hU

/-- The slope is at least the gradient in polar coordinates. -/
theorem lintegral_density_le {u : GluedCone m R → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    ∫⁻ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal (density u p.1 p.2) ≤
      m * ∫⁻ x, lipAt u x ^ 2 ∂vol 2 (GluedCone m R) := by
  classical
  have hUL : LipschitzOnWith K (fun z => u (mk m R z)) (closedBall 0 R) := by
    have h := hu.comp_lipschitzOnWith (lipschitzOnWith_mk (m := m) (R := R))
    rwa [mul_one] at h
  generalize hU : (fun z => u (mk m R z)) = U at hUL
  let Ψ : ℂ → ℝ≥0∞ := fun z =>
    if DifferentiableAt ℝ U z then ENNReal.ofReal (‖fderiv ℝ U z‖ ^ 2) else ⊤
  have h1 (p : ℝ × ℝ) (hp : p ∈ Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) :
      ENNReal.ofReal (density u p.1 p.2) ≤ ENNReal.ofReal p.1 * Ψ (polar R p.1 p.2) := by
    have hp1 : 0 < p.1 ∧ p.1 < R := hp.1
    by_cases hd : DifferentiableAt ℝ U (polar R p.1 p.2)
    · have h2 : Ψ (polar R p.1 p.2) = ENNReal.ofReal (‖fderiv ℝ U (polar R p.1 p.2)‖ ^ 2) :=
        ite_eq_left hd
      rw [h2, ← ENNReal.ofReal_mul hp1.1.le]
      exact ENNReal.ofReal_le_ofReal (density_le (congrFun hU) hp1.1 hp1.2 hd)
    · have h2 : Ψ (polar R p.1 p.2) = ⊤ := ite_eq_right hd
      rw [h2, ENNReal.mul_top (by simpa using hp1.1)]
      exact le_top
  have h2 : ∀ᵐ z ∂volume.restrict (regular R), Ψ z ≤ lipAt u (mk m R z) ^ 2 := by
    rw [ae_restrict_iff' (isOpen_regular R).measurableSet]
    filter_upwards [(hUL.mono (regular_subset R)).ae_differentiableWithinAt_of_mem
      (μ := volume)] with z hz hzr
    have h3 := (hz hzr).differentiableAt ((isOpen_regular R).mem_nhds hzr)
    have h4 : Ψ z = ENNReal.ofReal (‖fderiv ℝ U z‖ ^ 2) := ite_eq_left h3
    rw [h4, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← lipAt_eq_enorm_fderiv h3, ← hU]
    gcongr
    exact lipAt_comp_mk_le u hzr
  have h5 : Measurable fun x => lipAt u x ^ 2 := (measurable_lipAt hu.continuous).pow_const 2
  calc ∫⁻ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal (density u p.1 p.2)
      ≤ ∫⁻ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 * Ψ (polar R p.1 p.2) :=
        setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) h1
    _ = ∫⁻ z in regular R, Ψ z := (lintegral_regular_eq Ψ).symm
    _ ≤ ∫⁻ z in regular R, lipAt u (mk m R z) ^ 2 := lintegral_mono_ae h2
    _ ≤ ∫⁻ z in closedBall 0 R, lipAt u (mk m R z) ^ 2 := lintegral_mono_set (regular_subset R)
    _ = m * ∫⁻ x, lipAt u x ^ 2 ∂vol 2 (GluedCone m R) := by
        rw [← lintegral_map' h5.aemeasurable (aemeasurable_mk m R), map_mk,
          lintegral_smul_measure, smul_eq_mul]

/-- The integrand is measurable. -/
theorem measurable_density {u : GluedCone m R → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    Measurable (Function.uncurry (density u)) :=
  (isPolarLipschitz_lift hu).measurable_radial.add
    (((isPolarLipschitz_lift hu).measurable_deriv_angular.pow_const 2).div measurable_fst)

/-- The integrand is bounded. -/
theorem abs_density_le {u : GluedCone m R → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) {r : ℝ}
    (hr : r ∈ Ioc 0 R) (θ : ℝ) : |density u r θ| ≤ 2 * K ^ 2 * R := by
  have hG := isPolarLipschitz_lift hu
  rw [abs_of_nonneg (density_nonneg u hr.1 θ), density]
  have h1 := hG.abs_deriv_radial_le r θ
  have h2 := hG.abs_deriv_angular_le r θ
  have hr1 := hr.1
  rw [abs_of_pos hr.1] at h2
  have h3 : deriv (fun r => lift u r θ) r ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]
    gcongr
  have h4 : deriv (lift u r) θ ^ 2 / r ≤ K ^ 2 * r := by
    rw [div_le_iff₀ hr.1, ← sq_abs]
    calc |deriv (lift u r) θ| ^ 2 ≤ (K * r) ^ 2 := by gcongr
      _ = K ^ 2 * r * r := by ring
  have h5 : (K : ℝ) ^ 2 * r ≤ K ^ 2 * R := by gcongr; exact hr.2
  have h6 : deriv (fun r => lift u r θ) r ^ 2 * r ≤ K ^ 2 * r := by gcongr
  linarith

/-- The integral of the gradient over a whole turn. -/
theorem integral_density_turn {u : GluedCone m R → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) {r : ℝ}
    (hr : r ∈ Ioc 0 R) : ∫ θ in Ioo (-Real.pi) Real.pi, density u r θ =
      m * ((∫ θ in 0..angle m, deriv (fun r => lift u r θ) r ^ 2 * r) +
        angularEnergy (angle m) (lift u) r / r) := by
  have hR : 0 < R := Fact.out
  have hG := isPolarLipschitz_lift hu
  have hp : Function.Periodic (density u r) (angle m) := fun θ => by
    have h2 : deriv (lift u r) (θ + angle m) = deriv (lift u r) θ := by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · θ) (funext fun θ => lift_add_angle u r θ)
    simp only [density, h2, lift_add_angle]
  have hi (a b : ℝ) : IntervalIntegrable (density u r) volume a b :=
    intervalIntegrable_of_bound ((measurable_density hu).comp
      (by fun_prop : Measurable fun θ : ℝ => (r, θ))) fun θ _ => abs_density_le hu hr θ
  rw [integral_turn hp hi, angularEnergy, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_add]
  · rfl
  · refine intervalIntegrable_of_bound (C := K ^ 2 * R) (hG.measurable_radial.comp
      (by fun_prop : Measurable fun θ : ℝ => (r, θ))) fun θ _ => ?_
    exact hG.abs_radial_le hR.le r (by rwa [uIoc_of_le hR.le]) θ
  · exact (hG.intervalIntegrable_angular r _ _).div_const r

/-- **The energy** is at least the energy in polar coordinates. (They are equal.) -/
theorem le_energy {u : GluedCone m R → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    (∫ θ in 0..angle m, radialEnergy R (lift u) θ) +
      ∫ r in 0..R, angularEnergy (angle m) (lift u) r / r ≤ energy (vol 2 (GluedCone m R)) u := by
  have hR : 0 < R := Fact.out
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  have hG := isPolarLipschitz_lift hu
  have hT := angle_pos (m := m)
  have hint : IntegrableOn (fun p : ℝ × ℝ => density u p.1 p.2)
      (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) := by
    refine Measure.integrableOn_of_bounded (M := 2 * K ^ 2 * R) ?_
      (measurable_density hu).aestronglyMeasurable ?_
    · exact ((isBounded_Ioo _ _).prod (isBounded_Ioo _ _)).measure_lt_top.ne
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      exact abs_density_le hu ⟨hp.1.1, hp.1.2.le⟩ p.2
  have h2 : ∫ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi, density u p.1 p.2 =
      m * ((∫ θ in 0..angle m, radialEnergy R (lift u) θ) +
        ∫ r in 0..R, angularEnergy (angle m) (lift u) r / r) := by
    have h3 : ∫ θ in 0..angle m, radialEnergy R (lift u) θ =
        ∫ r in 0..R, ∫ θ in 0..angle m, deriv (fun r => lift u r θ) r ^ 2 * r :=
      integral_swap hR.le hT.le hG.measurable_radial fun r hr θ _ => hG.abs_radial_le hR.le r hr θ
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint, h3, ← intervalIntegral.integral_add,
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hR.le,
      integral_Ioc_eq_integral_Ioo]
    · exact setIntegral_congr_fun measurableSet_Ioo fun r hr =>
        integral_density_turn hu ⟨hr.1, hr.2.le⟩
    · exact intervalIntegrable_of_bound (measurable_integral_right hG.measurable_radial _ _)
        fun r hr => abs_integral_le hT.le fun θ _ => hG.abs_radial_le hR.le r hr θ
    · exact hG.intervalIntegrable_angularEnergy_div hR.le hT.le
  have h4 : ENNReal.ofReal (m * ((∫ θ in 0..angle m, radialEnergy R (lift u) θ) +
      ∫ r in 0..R, angularEnergy (angle m) (lift u) r / r)) ≤
      m * ∫⁻ x, lipAt u x ^ 2 ∂vol 2 (GluedCone m R) := by
    rw [← h2, ofReal_integral_eq_lintegral_ofReal hint]
    · exact lintegral_density_le hu
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      exact density_nonneg u hp.1.1 p.2
  have h5 := (lintegral_lipAt_sq_lt_top (μ := vol 2 (GluedCone m R)) hu).ne
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h5),
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at h4
  exact le_of_mul_le_mul_left h4 hm

/-! ### The lowest eigenvalue -/

/-- The volume is positive. -/
theorem vol_real_univ_pos : 0 < (vol 2 (GluedCone m R)).real univ := by
  have hR : 0 < R := Fact.out
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  rw [vol_real_univ]
  positivity

/-- **The inequality of Poincaré** on the glued cone, for `m ≥ 3`. -/
theorem mul_variance_le (hm3 : 3 ≤ m) {u : GluedCone m R → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    (besselZero 2 / R) ^ 2 * variance (vol 2 (GluedCone m R)) u ≤
      energy (vol 2 (GluedCone m R)) u := by
  have hR : 0 < R := Fact.out
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  have hV := vol_real_univ_pos (m := m) (R := R)
  set c := ⨍ y, u y ∂vol 2 (GluedCone m R) with hc
  set v : GluedCone m R → ℝ := fun x => u x - c with hv
  have hvL : LipschitzWith K v := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [hv] using hu.dist_le_mul x y
  have h0 : ∫ x, v x ∂vol 2 (GluedCone m R) = 0 := by
    have hi : Integrable u (vol 2 (GluedCone m R)) :=
      hu.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
    rw [hv, integral_sub hi (integrable_const c), integral_const, hc, average_eq, smul_eq_mul,
      smul_eq_mul, mul_inv_cancel_left₀ hV.ne', sub_self]
  have h1 : energy (vol 2 (GluedCone m R)) v = energy (vol 2 (GluedCone m R)) u := by
    simp [energy, lipAt, hv]
  have h2 : variance (vol 2 (GluedCone m R)) u =
      ∫ r in 0..R, angularSq (angle m) (lift v) r * r := integral_eq (hvL.continuous.pow 2)
  rw [integral_eq hvL.continuous] at h0
  have h3 : 3 * angle m ≤ 2 * Real.pi := by
    rw [← mul_angle (m := m)]
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    have := angle_pos (m := m)
    gcongr
  rw [h2, ← h1]
  exact (mul_integral_angularSq_le (isPolarLipschitz_lift hvL) hR angle_pos h3 (lift_add_angle v)
    (lift_zero v) (lift_add_half_angle v) h0).trans (le_energy hvL)

/-- The distance to the vertex is not constant. -/
theorem variance_dist_pos : 0 < variance (vol 2 (GluedCone m R)) fun x => dist x (vertex m R) := by
  have hR : 0 < R := Fact.out
  have hT := angle_pos (m := m)
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  have hc : Continuous fun x : GluedCone m R => dist x (vertex m R) := by fun_prop
  have hi {f : GluedCone m R → ℝ} (hf : Continuous f) : Integrable f (vol 2 (GluedCone m R)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h1 (k : ℕ) : ∫ x, dist x (vertex m R) ^ k ∂vol 2 (GluedCone m R) =
      angle m * R ^ (k + 2) / (k + 2) := by
    have hck : Continuous fun x : GluedCone m R => dist x (vertex m R) ^ k := hc.pow k
    rw [integral_eq hck]
    have h2 (r : ℝ) (hr : r ∈ uIcc 0 R) :
        (∫ θ in 0..angle m, lift (fun x => dist x (vertex m R) ^ k) r θ) * r =
          angle m * r ^ (k + 1) := by
      rw [uIcc_of_le hR.le] at hr
      have h3 (θ : ℝ) : lift (fun x => dist x (vertex m R) ^ k) r θ = r ^ k := by
        rw [lift, dist_vertex (norm_polar_le r θ), norm_polar, min_eq_left hr.2, max_eq_right hr.1]
      simp only [h3, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    rw [intervalIntegral.integral_congr h2, intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    ring
  have h2 := h1 1
  simp only [pow_one] at h2
  rw [variance_eq (hi hc) (hi (hc.pow 2)), h1 2, h2, vol_real_univ]
  have h3 : angle m * R ^ (2 + 2) / ((2 : ℕ) + 2) - (angle m * R ^ (1 + 2) / ((1 : ℕ) + 2)) ^ 2 /
      (Real.pi * R ^ 2 / m) = angle m * R ^ 4 / 36 := by
    have := Real.pi_pos.ne'
    rw [angle]
    push_cast
    field_simp
    norm_num
  rw [h3]
  positivity

/-- **The lowest eigenvalue of the glued cone** of angle `2π / m`, `m ≥ 3`, is `(j / R)²` with the
first zero `j` of `J₁`. -/
theorem firstEigenvalue_eq (hm3 : 3 ≤ m) :
    firstEigenvalue (vol 2 (GluedCone m R)) = (besselZero 2 / R) ^ 2 := by
  have hR : 0 < R := Fact.out
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  have hμ : vol 2 (GluedCone m R) ≠ 0 := fun h => by
    have := vol_real_univ_pos (m := m) (R := R)
    rw [h] at this
    simp at this
  refine le_antisymm ?_ (le_csInf ⟨_, _, ⟨1, LipschitzWith.dist_left (vertex m R)⟩,
    variance_dist_pos, rfl⟩ ?_)
  · refine (firstEigenvalue_le_of_isBishopGromovAt two_pos isBishopGromovAt_vertex
      hasDensityAt_vertex hμ).trans_eq ?_
    rw [vol_real_univ, omega_two]
    have h1 : 1 / (m : ℝ) * Real.pi / (Real.pi * R ^ 2 / m) = (R ^ 2)⁻¹ := by
      have := Real.pi_pos.ne'
      field_simp
    rw [h1, Nat.cast_ofNat, div_self two_ne_zero, Real.rpow_one, div_pow, div_eq_mul_inv]
  · rintro _ ⟨u, ⟨K, hu⟩, h, rfl⟩
    rw [le_div_iff₀ h]
    exact mul_variance_le hm3 hu

end GluedCone

end
