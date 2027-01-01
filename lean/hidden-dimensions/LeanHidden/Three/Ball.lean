/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Three.Law
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Three points: two independent uniform points of the unit ball

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns cryptography
or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 5.3, Theorem 5.6 (iii).

Both laws of `(s, t, c)` are the product of `3s² ds`, `3t² dt` and the uniform law on `[-1, 1]`.

## Main statements

* `ThreePoints.map_law_cos`: under the law the numbers `s`, `t` and `c` are independent, and `c` is
  uniform on `[-1, 1]`.
* `ThreePoints.map_law_eq_ball`: Theorem 5.6 (iii).
* `ThreePoints.positive_law`: rule (R4) for the law.
-/

open MeasureTheory Filter Set Real MetricMeasure Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

namespace ThreePoints

/-! ### The law of the cosine at a vertex -/

/-- The uniform law on `[-1, 1]`. -/
noncomputable def unifCos : Measure ℝ := ENNReal.ofReal (1 / 2) • volume.restrict (Icc (-1 : ℝ) 1)

instance : IsProbabilityMeasure unifCos := by
  refine ⟨?_⟩
  rw [unifCos, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem integral_unifCos (h : ℝ → ℝ) : ∫ c, h c ∂unifCos = 1 / 2 * ∫ c in (-1 : ℝ)..1, h c := by
  rw [unifCos, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]

/-- For given `s` and `t` the cosine is uniform on `[-1, 1]`. -/
theorem integral_cosOf_eq {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) {h : ℝ → ℝ}
    (hh : Continuous h) :
    ∫ r, (∫ u, h (cosOf (s, t, r) u) ∂unif) * kernel s t r ∂radial = ∫ c, h c ∂unifCos := by
  have hs0 := hs.1
  have ht0 := ht.1
  set J := ∫ u in (0 : ℝ)..1, h (-1 + (cStar s t + 1) * u)
  set cE := fun r => (s ^ 2 + t ^ 2 - r ^ 2) / (2 * s * t)
  have hcE : Continuous cE := by
    simp only [cE]
    fun_prop
  have h1 (r : ℝ) : ∫ u, h (cosOf (s, t, r) u) ∂unif =
      if s + t + r < 2 then h (cE r) else J := by
    unfold cosOf
    split_ifs with h2
    · simp [cE]
    · simp only [J]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      simp_rw [mul_comm (cStar s t + 1)]
  -- the substitution `c = c_E(r)`
  have h2 (a b : ℝ) : ∫ r in a..b, r * h (cE r) = s * t * ∫ c in (cE b)..(cE a), h c := by
    have hd (r : ℝ) : HasDerivAt cE (-(r / (s * t))) r := by
      refine (((hasDerivAt_pow 2 r).const_sub (s ^ 2 + t ^ 2)).div_const (2 * s * t)).congr_deriv ?_
      field_simp
      simp
    have h3 := intervalIntegral.integral_comp_mul_deriv (a := a) (b := b) (g := h)
      (fun r _ => hd r) (Continuous.continuousOn (by fun_prop)) hh
    rw [intervalIntegral.integral_symm (cE a) (cE b), ← h3, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [Function.comp_apply]
    field_simp
  have h4 : cE |s - t| = 1 := by
    simp only [cE, sq_abs]
    field_simp
    ring
  rw [integral_radial, integral_unifCos]
  simp only [h1]
  rcases le_or_gt (s + t) 1 with h3 | h3
  · have h5 : cE (s + t) = -1 := by
      simp only [cE]
      field_simp
      ring
    rw [integral_mul_kernel_of_le (g := fun _ => J) hs0 ht0 h3 (f := fun r => h (cE r))
      (hh.comp hcE)]
    rw [h2, h4, h5]
    field_simp
  · rw [integral_mul_kernel_of_lt (g := fun _ => J) (Ioo_subset_Ioc_self hs)
      (Ioo_subset_Ioc_self ht) h3 (f := fun r => h (cE r))
      (hh.comp hcE) continuous_const]
    have h5 : cE (2 - s - t) = cStar s t := rfl
    have h6 : ∫ r in (2 - s - t)..1, r * J * exp (r - (2 - s - t)) = J * (s + t - 1) := by
      have h7 (r : ℝ) : HasDerivAt (fun r => J * ((r - 1) * exp (r - (2 - s - t))))
          (r * J * exp (r - (2 - s - t))) r := by
        have e1 : HasDerivAt (fun r => exp (r - (2 - s - t))) (exp (r - (2 - s - t))) r := by
          simpa using ((hasDerivAt_id r).sub_const (2 - s - t)).exp
        refine ((((hasDerivAt_id r).sub_const 1).mul e1).const_mul J).congr_deriv ?_
        simp only [id]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h7 r)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp
      ring
    have h7 : (cStar s t + 1) * J = ∫ c in (-1 : ℝ)..(cStar s t), h c := by
      have := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) h (cStar s t + 1) (-1)
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at this
      rw [show -1 + (cStar s t + 1) = cStar s t by ring] at this
      exact this
    have h8 : cStar s t + 1 = 2 * (s + t - 1) / (s * t) := by
      rw [cStar]
      field_simp
      ring
    rw [h2, h4, h5, h6, ← intervalIntegral.integral_add_adjacent_intervals
      (hh.intervalIntegrable (-1) (cStar s t)) (hh.intervalIntegrable (cStar s t) 1), ← h7, h8]
    field_simp
    ring

/-- Under `law` the distances `s`, `t` and the cosine are independent. -/
theorem map_law_cos : law.map (fun q => (q.1, q.2.1, q.2.2.2)) =
    radial.prod (radial.prod unifCos) := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  have hm := measurable_lawMap
  have hφ : Measurable φ := φ.continuous.measurable
  have hb (z : ℝ × ℝ × ℝ) : ‖φ z‖ ≤ ‖φ‖ := φ.norm_coe_le_norm z
  rw [integral_map (by fun_prop) hφ.aestronglyMeasurable, law_eq,
    integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have hc := measurable_cosOf
  have i1 : Integrable (fun z : (ℝ × ℝ × ℝ) × ℝ => φ (z.1.1, z.1.2.1, cosOf z.1 z.2))
      (distLaw.prod unif) :=
    Integrable.of_bound (C := ‖φ‖) (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun z => hb _)
  have i2 : Integrable (fun q : ℝ × ℝ × ℝ => ∫ u, φ (q.1, q.2.1, cosOf q u) ∂unif) distLaw :=
    i1.integral_prod_left
  have i3 := integrable_distLaw_iff.1 i2
  have i4 : Integrable φ (radial.prod (radial.prod unifCos)) :=
    Integrable.of_bound (C := ‖φ‖) hφ.aestronglyMeasurable (.of_forall hb)
  refine (integral_prod _ i1).trans ?_
  rw [integral_distLaw, integral_prod _ i3, integral_prod _ i4]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_radial, i3.prod_right_ae, i4.prod_right_ae] with s hs i5 i6
  rw [integral_prod _ i5, integral_prod _ i6]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_radial] with t ht
  exact integral_cosOf_eq hs ht (h := fun c => φ (s, t, c)) (by fun_prop)

/-! ### Two uniform points of the unit ball -/

/-- The uniform law in the unit ball of `ℝ³`. -/
noncomputable def ballLaw : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ • volume.restrict (ball 0 1)

theorem volume_unit_ball : volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
    ENNReal.ofReal (4 * π / 3) := by
  rw [EuclideanSpace.volume_ball_fin_three]
  simp
  ring_nf

theorem omega_three : omega 3 = 4 * π / 3 := by
  rw [omega, Measure.real, volume_unit_ball, ENNReal.toReal_ofReal (by positivity)]

instance : IsProbabilityMeasure ballLaw := by
  refine ⟨?_⟩
  rw [ballLaw, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ ?_ <;> rw [volume_unit_ball]
  · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  · exact ENNReal.ofReal_ne_top

/-- Polar coordinates in the plane for a function that depends only on the radius. -/
private theorem lintegral_radial_plane {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y : ℝ × ℝ, h (y.1 ^ 2 + y.2 ^ 2) =
      ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (2 * π * p) * h (p ^ 2) := by
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ (Measurable.aemeasurable ?_)]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
    have h1 (θ : ℝ) : (p * cos θ) ^ 2 + (p * sin θ) ^ 2 = p ^ 2 := by
      nlinarith [sin_sq_add_cos_sq θ]
    simp only [polarCoord_symm_apply, h1, smul_eq_mul]
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
      show 2 * π * p = p * (π - -π) by ring, ENNReal.ofReal_mul (le_of_lt hp)]
    ring
  · simp only [polarCoord_symm_apply, smul_eq_mul]
    fun_prop

/-- Polar coordinates in `ℝ³` for a function that depends only on the norm and on one coordinate. -/
theorem lintegral_norm_coord {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : EuclideanSpace ℝ (Fin 3), g (‖z‖, z 0) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (2 * π * s ^ 2) *
        ∫⁻ c in Icc (-1 : ℝ) 1, g (s, s * c) := by
  -- three coordinates
  have h1 : ∫⁻ z : EuclideanSpace ℝ (Fin 3), g (‖z‖, z 0) =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ × ℝ, g (√(x ^ 2 + (y.1 ^ 2 + y.2 ^ 2)), x) := by
    have e1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
    have e2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have e3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
    have e4 := e3.comp (e2.comp e1)
    have hG : Measurable fun q : ℝ × ℝ × ℝ => g (√(q.1 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2)), q.1) := by
      fun_prop
    have e5 := e4.lintegral_comp hG
    rw [← lintegral_prod _ hG.aemeasurable]
    refine Eq.trans (lintegral_congr fun z => ?_) e5
    have e6 : ‖z‖ = √(z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [add_assoc]
    rw [e6]
    rfl
  -- the plane orthogonal to the axis
  have h2 (x : ℝ) : ∫⁻ y : ℝ × ℝ, g (√(x ^ 2 + (y.1 ^ 2 + y.2 ^ 2)), x) =
      ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (2 * π * p) * g (√(x ^ 2 + p ^ 2), x) :=
    lintegral_radial_plane (h := fun a => g (√(x ^ 2 + a), x)) (by fun_prop)
  -- the half plane
  set G := fun q : ℝ × ℝ => (Ioi (0 : ℝ)).indicator
    (fun p => ENNReal.ofReal (2 * π * p) * g (√(q.1 ^ 2 + p ^ 2), q.1)) q.2
  have hG : Measurable G := by
    have : G = {q : ℝ × ℝ | 0 < q.2}.indicator
        fun q => ENNReal.ofReal (2 * π * q.2) * g (√(q.1 ^ 2 + q.2 ^ 2), q.1) := by
      ext q
      simp only [G, indicator_apply, mem_Ioi, mem_ofPred_eq]
    rw [this]
    exact Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) (by fun_prop))
  have h3 : ∫⁻ x : ℝ, ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (2 * π * p) * g (√(x ^ 2 + p ^ 2), x) =
      ∫⁻ q, G q := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hG.aemeasurable]
    exact lintegral_congr fun x => (lintegral_indicator measurableSet_Ioi _).symm
  rw [h1]
  simp_rw [h2]
  rw [h3, ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ (Measurable.aemeasurable ?_)]
  swap
  · have hm : Measurable fun p : ℝ × ℝ => (p.1 * cos p.2, p.1 * sin p.2) := by fun_prop
    exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).mul (hG.comp hm)
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs : 0 < s := hs
  simp only [polarCoord_symm_apply, smul_eq_mul]
  -- the angle
  have h4 : ∫⁻ c in Icc (-1 : ℝ) 1, g (s, s * c) =
      ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ) * g (s, s * cos θ) := by
    rw [← bijOn_cos.image_eq, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
      (fun θ _ => (hasDerivAt_cos θ).hasDerivWithinAt) bijOn_cos.injOn,
      ← restrict_Ioo_eq_restrict_Icc]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    rw [abs_neg, abs_of_pos (sin_pos_of_mem_Ioo hθ)]
  have h5 : ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal s * G (s * cos θ, s * sin θ) =
      ∫⁻ θ in Ioo 0 π, ENNReal.ofReal s * G (s * cos θ, s * sin θ) := by
    have h6 : Ioo (0 : ℝ) π ⊆ Ioo (-π) π := Ioo_subset_Ioo_left (by linarith [pi_pos])
    rw [← lintegral_inter_add_sdiff _ (Ioo (-π) π) (measurableSet_Ioo (a := 0) (b := π)),
      inter_eq_self_of_subset_right h6]
    refine (congrArg _ (setLIntegral_eq_zero (measurableSet_Ioo.diff measurableSet_Ioo) ?_)).trans
      (add_zero _)
    intro θ ⟨h7, h8⟩
    have h9 : θ ≤ 0 := by
      by_contra! h9
      exact h8 ⟨h9, h7.2⟩
    have h10 : sin θ ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le h9 h7.1.le
    have h11 : ¬ 0 < s * sin θ := not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hs.le h10)
    simp [G, h11]
  rw [h5, h4, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have h7 : 0 < sin θ := sin_pos_of_mem_Ioo hθ
  have h8 : 0 < s * sin θ := mul_pos hs h7
  have h9 : √((s * cos θ) ^ 2 + (s * sin θ) ^ 2) = s := by
    rw [show (s * cos θ) ^ 2 + (s * sin θ) ^ 2 = s ^ 2 by nlinarith [sin_sq_add_cos_sq θ],
      sqrt_sq hs.le]
  simp only [G, indicator_of_mem (mem_Ioi.2 h8), h9]
  have h10 : ENNReal.ofReal s * ENNReal.ofReal (2 * π * (s * sin θ)) =
      ENNReal.ofReal (2 * π * s ^ 2) * ENNReal.ofReal (sin θ) := by
    rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [← mul_assoc, h10, mul_assoc]

theorem lintegral_unifCos (h : ℝ → ℝ≥0∞) :
    ∫⁻ c, h c ∂unifCos = ENNReal.ofReal (1 / 2) * ∫⁻ c in Icc (-1 : ℝ) 1, h c := by
  rw [unifCos, lintegral_smul_measure, smul_eq_mul]

/-- The law of the norm and of the cosine with the first axis. -/
private theorem map_norm_coord : ballLaw.map (fun z => (‖z‖, z 0 / ‖z‖)) =
    radial.prod unifCos := by
  have hm : Measurable fun z : EuclideanSpace ℝ (Fin 3) => (‖z‖, z 0 / ‖z‖) := by fun_prop
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  rw [lintegral_map hG hm, lintegral_prod _ hG.aemeasurable,
    lintegral_radial hG.lintegral_prod_right', ballLaw,
    lintegral_smul_measure, volume_unit_ball, ← lintegral_indicator measurableSet_ball]
  have h1 (z : EuclideanSpace ℝ (Fin 3)) : (ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator
      (fun z => G (‖z‖, z 0 / ‖z‖)) z =
      (fun q : ℝ × ℝ => {q : ℝ × ℝ | q.1 < 1}.indicator (fun q => G (q.1, q.2 / q.1)) q)
        (‖z‖, z 0) := by
    by_cases hz : ‖z‖ < 1
    · simp [hz]
    · simp [hz]
  have h2 : Measurable fun q : ℝ × ℝ =>
      {q : ℝ × ℝ | q.1 < 1}.indicator (fun q => G (q.1, q.2 / q.1)) q :=
    Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) (by fun_prop))
  simp_rw [h1]
  rw [lintegral_norm_coord h2]
  have h3 : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (2 * π * s ^ 2) * ∫⁻ c in Icc (-1 : ℝ) 1,
      {q : ℝ × ℝ | q.1 < 1}.indicator (fun q => G (q.1, q.2 / q.1)) (s, s * c) =
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * π / 3) *
        (ENNReal.ofReal (3 * s ^ 2) * ∫⁻ c, G (s, c) ∂unifCos) := by
    rw [← lintegral_inter_add_sdiff _ (Ioi (0 : ℝ)) (measurableSet_Ioo (a := 0) (b := 1)),
      inter_eq_self_of_subset_right Ioo_subset_Ioi_self]
    refine (congrArg _ (setLIntegral_eq_zero (measurableSet_Ioi.diff measurableSet_Ioo) ?_)).trans
      ((add_zero _).trans ?_)
    · intro s ⟨h4, h5⟩
      have h6 : ¬ s < 1 := fun h6 => h5 ⟨h4, h6⟩
      simp [h6]
    · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hs0 : s ≠ 0 := hs.1.ne'
      simp only [indicator_apply, mem_ofPred_eq, hs.2, ite_true, mul_div_cancel_left₀ _ hs0]
      rw [lintegral_unifCos, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
  rw [h3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel ?_ ENNReal.ofReal_ne_top, one_mul]
  · rw [restrict_Ioo_eq_restrict_Ioc]
  · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity

/-- The uniform law in the ball is invariant under the linear isometries. -/
theorem map_isometry_ballLaw (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ballLaw.map e = ballLaw := by
  have h1 : e ⁻¹' ball 0 1 = ball 0 1 := by
    ext z
    simp
  have h2 := (e.measurePreserving.restrict_preimage (measurableSet_ball (x := 0) (ε := 1))).map_eq
  rw [h1] at h2
  rw [ballLaw, Measure.map_smul, h2]
  exact e.continuous.aemeasurable

/-- There is a linear isometry that maps a given pair of vectors to a second pair with the same
norms and the same inner product. -/
theorem exists_isometry_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {u v u' v' : V} (hu : ‖u‖ = ‖u'‖) (hv : ‖v‖ = ‖v'‖)
    (huv : ⟪u, v⟫ = ⟪u', v'⟫) : ∃ e : V ≃ₗᵢ[ℝ] V, e u = u' ∧ e v = v' := by
  set R₁ := (ℝ ∙ (u - u'))ᗮ.reflection
  have h1 : R₁ u = u' := Submodule.reflection_sub hu
  set R₂ := (ℝ ∙ (R₁ v - v'))ᗮ.reflection
  have h2 : R₂ (R₁ v) = v' := Submodule.reflection_sub (by rw [R₁.norm_map, hv])
  have h3 : R₂ u' = u' := by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, real_inner_comm,
      real_inner_comm u' v', ← huv, ← h1, R₁.inner_map_map, sub_self]
  exact ⟨R₁.trans R₂, by simp [h1, h3], by simp [h2]⟩

/-- The law of the norm and of the cosine with a given direction. -/
theorem map_norm_inner {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) :
    ballLaw.map (fun z => (‖z‖, ⟪e, z⟫ / ‖z‖)) = radial.prod unifCos := by
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have h0 : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨R, h1, -⟩ := exists_isometry_pair (u := e) (v := e) (u' := e₀) (v' := e₀)
    (by rw [he, h0]) (by rw [he, h0]) (by simp [he, h0])
  have h2 : (fun z => (‖z‖, ⟪e, z⟫ / ‖z‖)) =
      (fun z : EuclideanSpace ℝ (Fin 3) => (‖z‖, z 0 / ‖z‖)) ∘ R := by
    ext z
    · simp
    · have h3 : ⟪e, z⟫ = R z 0 := by
        rw [← R.inner_map_map, h1]
        simp [e₀, EuclideanSpace.inner_single_left]
      simp [h3]
  rw [h2, ← Measure.map_map (by fun_prop) R.continuous.measurable, map_isometry_ballLaw,
    map_norm_coord]

theorem map_norm_ballLaw : ballLaw.map (fun z => ‖z‖) = radial := by
  have h1 := map_norm_inner (e := EuclideanSpace.single 0 1) (by simp)
  have h2 := congrArg (Measure.map Prod.fst) h1
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod, measure_univ,
    one_smul] at h2
  exact h2

theorem ae_ballLaw_ne : ∀ᵐ z ∂ballLaw, z ≠ 0 := by
  have h1 : ∀ᵐ s ∂(ballLaw.map (fun z => ‖z‖)), s ∈ Ioo (0 : ℝ) 1 := by
    rw [map_norm_ballLaw]
    exact ae_mem_radial
  filter_upwards [ae_of_ae_map (by fun_prop) h1] with z hz h2
  simp [h2] at hz

/-- **Theorem 5.6 (iii).** Seen from a vertex, the two other points are independent uniform points
of the unit ball. -/
theorem map_law_eq_ball : law.map (fun q => (q.1, q.2.1, q.2.2.2)) =
    (ballLaw.prod ballLaw).map fun z => (‖z.1‖, ‖z.2‖, ⟪z.1, z.2⟫ / (‖z.1‖ * ‖z.2‖)) := by
  rw [map_law_cos]
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  rw [lintegral_map hG (by fun_prop), lintegral_prod _ hG.aemeasurable,
    lintegral_prod _ (Measurable.aemeasurable (by fun_prop)), ← map_norm_ballLaw,
    lintegral_map (Measurable.lintegral_prod_right' hG) (by fun_prop), map_norm_ballLaw]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ballLaw_ne] with z hz
  have h1 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [← map_norm_inner (e := ‖z‖⁻¹ • z) (by rw [norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ h1]), lintegral_map (f := fun y => G (‖z‖, y))
    (hG.comp measurable_prodMk_left) (by fun_prop)]
  refine lintegral_congr fun w => ?_
  simp only [real_inner_smul_left]
  congr 3
  field_simp

/-- Rule (R4) for `law`. -/
theorem positive_law (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : Continuous (Function.uncurry f)) (hb : ∃ C, ∀ u v, |f u v| ≤ C)
    (hpos : IsPosSemidefKernel f)
    (hinv : ∀ (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) u v,
      f (e u) (e v) = f u v)
    (e₀ e₁ : EuclideanSpace ℝ (Fin 3)) (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h₂ : ⟪e₀, e₁⟫ = 0) :
    0 ≤ ∫ q, f (q.1 • e₀) (q.2.1 • (q.2.2.2 • e₀ + √(1 - q.2.2.2 ^ 2) • e₁)) ∂law := by
  set g := fun p : ℝ × ℝ × ℝ => f (p.1 • e₀) (p.2.1 • (p.2.2 • e₀ + √(1 - p.2.2 ^ 2) • e₁))
  have hg : Continuous g := by
    have : Continuous fun p : ℝ × ℝ × ℝ =>
      (p.1 • e₀, p.2.1 • (p.2.2 • e₀ + √(1 - p.2.2 ^ 2) • e₁)) := by fun_prop
    exact hf.comp this
  have h3 : ∫ q, f (q.1 • e₀) (q.2.1 • (q.2.2.2 • e₀ + √(1 - q.2.2.2 ^ 2) • e₁)) ∂law =
      ∫ p, g p ∂(law.map fun q => (q.1, q.2.1, q.2.2.2)) :=
    (integral_map (φ := fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.2)) (by fun_prop)
      hg.measurable.aestronglyMeasurable).symm
  rw [h3, map_law_eq_ball, integral_map (by fun_prop) hg.measurable.aestronglyMeasurable]
  -- the two pairs of vectors are congruent
  have h4 (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      g (‖z.1‖, ‖z.2‖, ⟪z.1, z.2⟫ / (‖z.1‖ * ‖z.2‖)) = f z.1 z.2 := by
    simp only [g]
    set c := ⟪z.1, z.2⟫ / (‖z.1‖ * ‖z.2‖)
    have hc : 0 ≤ 1 - c ^ 2 := by
      have := abs_real_inner_div_norm_mul_norm_le_one z.1 z.2
      rw [sub_nonneg, sq_le_one_iff_abs_le_one]
      exact this
    have h5 : ‖c • e₀ + √(1 - c ^ 2) • e₁‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real]
      simp only [norm_smul, real_inner_smul_left, real_inner_smul_right, h₀, h₁, h₂, mul_one,
        mul_zero, add_zero, Real.norm_eq_abs, sq_abs, sq_sqrt hc]
      ring
    have h6 : ⟪e₀, c • e₀ + √(1 - c ^ 2) • e₁⟫ = c := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h₂,
        real_inner_self_eq_norm_sq, h₀]
      ring
    obtain ⟨R, h7, h8⟩ := exists_isometry_pair (u := ‖z.1‖ • e₀)
      (v := ‖z.2‖ • (c • e₀ + √(1 - c ^ 2) • e₁)) (u' := z.1) (v' := z.2)
      (by rw [norm_smul, norm_norm, h₀, mul_one]) (by rw [norm_smul, norm_norm, h5, mul_one]) (by
        rw [real_inner_smul_left, real_inner_smul_right, h6]
        rcases eq_or_ne z.1 0 with h9 | h9
        · simp [h9]
        rcases eq_or_ne z.2 0 with h10 | h10
        · simp [h10]
        have := norm_ne_zero_iff.2 h9
        have := norm_ne_zero_iff.2 h10
        simp only [c]
        field_simp)
    rw [← hinv R, h7, h8]
  simp_rw [h4]
  obtain ⟨C, hC⟩ := hb
  have h5 : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => f z.1 z.2)
      (ballLaw.prod ballLaw) :=
    Integrable.of_bound (C := C) hf.measurable.aestronglyMeasurable (.of_forall fun z => hC _ _)
  rw [integral_prod _ h5]
  exact rule_four ballLaw measurable_id hf ⟨C, hC⟩ hpos

end ThreePoints
