/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.MeasureTheory.SphereMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The area of a cap of the sphere `S⁶`

* `toSphere_cap_eq`: the area of the cap `{v | c < ⟪v, a⟫}` does not depend on the unit vector `a`.
* `toSphere_cap_seven`: for `0 ≤ c ≤ 1` the cap has the part
  `1/2 - 15/16 (c - 2c³/3 + c⁵/5)` of the area of the unit sphere of `ℝ⁷`.

The cone over the cap is cut into slices orthogonal to `a`; these are balls of dimension `6`.
-/

open MeasureTheory Set Metric Module
open scoped RealInnerProductSpace Pointwise ENNReal

noncomputable section

/-- The area of a cap does not depend on its centre. -/
theorem toSphere_cap_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {a b : V} (h : ‖a‖ = ‖b‖) (c : ℝ) :
    (volume : Measure V).toSphere {v | c < ⟪(v : V), a⟫} =
      (volume : Measure V).toSphere {v | c < ⟪(v : V), b⟫} := by
  let g : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (a - b))ᗮ.reflection
  have hg : g a = b := Submodule.reflection_sub h
  have h1 : MeasurableSet {v : sphere (0 : V) 1 | c < ⟪(v : V), b⟫} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  rw [← (measurePreserving_toSphere g).measure_preimage h1.nullMeasurableSet]
  congr 1
  ext v
  simp only [mem_ofPred_eq, mem_preimage, LinearIsometryEquiv.coe_sphereMap]
  rw [← hg, g.inner_map_map]

/-- The radius of the slice at height `t` of the cone over the cap. -/
private def sliceRadius (c t : ℝ) : ℝ :=
  if t ≤ c then √(t ^ 2 * (1 - c ^ 2) / c ^ 2) else √(1 - t ^ 2)

private theorem mem_cone_iff {c t q : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (ht : 0 < t) (hq : 0 ≤ q) :
    (t ^ 2 + q ^ 2 < 1 ∧ c * √(t ^ 2 + q ^ 2) < t) ↔ q < sliceRadius c t := by
  have e1 : c * √(t ^ 2 + q ^ 2) < t ↔ c ^ 2 * (t ^ 2 + q ^ 2) < t ^ 2 := by
    rw [← sq_lt_sq₀ (by positivity) ht.le, mul_pow, Real.sq_sqrt (by positivity)]
  have hc1 : 0 ≤ 1 - c ^ 2 := by nlinarith
  rw [e1, sliceRadius]
  split_ifs with h
  · have hc : 0 < c := ht.trans_le h
    rw [Real.lt_sqrt hq, lt_div_iff₀ (by positivity)]
    constructor
    · rintro ⟨-, h2⟩
      nlinarith
    · intro h2
      refine ⟨?_, by nlinarith⟩
      have h3 : t ^ 2 ≤ c ^ 2 := by gcongr
      have h4 : q ^ 2 * c ^ 2 < c ^ 2 * (1 - c ^ 2) :=
        h2.trans_le (mul_le_mul_of_nonneg_right h3 hc1)
      have h5 : q ^ 2 < 1 - c ^ 2 := lt_of_mul_lt_mul_right (by linarith) (sq_nonneg c)
      linarith
  · rw [Real.lt_sqrt hq]
    push Not at h
    constructor
    · rintro ⟨h2, -⟩
      linarith
    · intro h2
      refine ⟨by linarith, ?_⟩
      have h3 : c ^ 2 < t ^ 2 := by gcongr
      nlinarith [sq_nonneg c]

private theorem measurable_sliceRadius (c : ℝ) : Measurable (sliceRadius c) := by
  unfold sliceRadius
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

/-- The volume of the cone over the cap, by slices. -/
private theorem volume_cone {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    volume {x : EuclideanSpace ℝ (Fin 7) | ‖x‖ < 1 ∧ 0 < x 0 ∧ c * ‖x‖ < x 0} =
      ∫⁻ t in Ioo 0 1, ENNReal.ofReal (sliceRadius c t ^ 6) *
        volume (ball (0 : EuclideanSpace ℝ (Fin 6)) 1) := by
  let S : Set (ℝ × (Fin 6 → ℝ)) := {p | 0 < p.1 ∧ p.1 < 1 ∧ √(∑ i, p.2 i ^ 2) < sliceRadius c p.1}
  have hS : MeasurableSet S := by
    have e1 : Measurable fun p : ℝ × (Fin 6 → ℝ) => √(∑ i, p.2 i ^ 2) := by fun_prop
    have e2 : MeasurableSet {p : ℝ × (Fin 6 → ℝ) | 0 < p.1} :=
      measurableSet_lt measurable_const measurable_fst
    have e3 : MeasurableSet {p : ℝ × (Fin 6 → ℝ) | p.1 < 1} :=
      measurableSet_lt measurable_fst measurable_const
    exact e2.inter (e3.inter
      (measurableSet_lt e1 ((measurable_sliceRadius c).comp measurable_fst)))
  have e1 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 7) =>
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 x.ofLp) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 7 => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 7))
  have e2 : {x : EuclideanSpace ℝ (Fin 7) | ‖x‖ < 1 ∧ 0 < x 0 ∧ c * ‖x‖ < x 0} =
      (fun x : EuclideanSpace ℝ (Fin 7) =>
        MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 x.ofLp) ⁻¹' S := by
    ext x
    have h2 : ‖x‖ = √(x 0 ^ 2 + √(∑ i : Fin 6, x i.succ ^ 2) ^ 2) := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), EuclideanSpace.norm_eq,
        Fin.sum_univ_succ]
      simp
    have h3 : x ∈ (fun x : EuclideanSpace ℝ (Fin 7) =>
        MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 x.ofLp) ⁻¹' S ↔
        0 < x 0 ∧ x 0 < 1 ∧ √(∑ i : Fin 6, x i.succ ^ 2) < sliceRadius c (x 0) := Iff.rfl
    rw [h3, mem_ofPred_eq, h2]
    set q := √(∑ i : Fin 6, x i.succ ^ 2)
    have hq : 0 ≤ q := Real.sqrt_nonneg _
    have h4 : √(x 0 ^ 2 + q ^ 2) < 1 ↔ x 0 ^ 2 + q ^ 2 < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]
    rw [h4]
    constructor
    · rintro ⟨h5, h6, h7⟩
      have h8 : x 0 < 1 := by nlinarith [sq_nonneg q]
      exact ⟨h6, h8, (mem_cone_iff h0 h1 h6 hq).1 ⟨h5, h7⟩⟩
    · rintro ⟨h6, h8, h9⟩
      have h10 := (mem_cone_iff h0 h1 h6 hq).2 h9
      exact ⟨h10.1, h6, h10.2⟩
  rw [e2, e1.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hS,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem ht]
    have e4 : (WithLp.ofLp ⁻¹' (Prod.mk t ⁻¹' S) : Set (EuclideanSpace ℝ (Fin 6))) =
        ball 0 (sliceRadius c t) := by
      ext y
      rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      exact ⟨fun h => h.2.2, fun h => ⟨ht.1, ht.2, h⟩⟩
    have e5 := (PiLp.volume_preserving_ofLp (Fin 6)).measure_preimage
      ((measurable_prodMk_left hS).nullMeasurableSet (μ := volume) (s := Prod.mk t ⁻¹' S))
    rw [← e5, e4, Measure.addHaar_ball _ _ (by unfold sliceRadius; split_ifs <;> positivity),
      finrank_euclideanSpace_fin]
  · rw [indicator_of_notMem ht]
    have : Prod.mk t ⁻¹' S = ∅ := by
      ext y
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      exact fun h => ht ⟨h.1, h.2.1⟩
    rw [this, measure_empty]

private theorem integral_sliceRadius {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ∫⁻ t in Ioo 0 1, ENNReal.ofReal (sliceRadius c t ^ 6) =
      ENNReal.ofReal (6 / 7 * (8 / 15 - (c - 2 * c ^ 3 / 3 + c ^ 5 / 5))) := by
  have hc1 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have h6 : ∀ {y : ℝ}, 0 ≤ y → √y ^ 6 = y ^ 3 := fun {y} hy => by
    rw [show 6 = 2 * 3 by rfl, pow_mul, Real.sq_sqrt hy]
  have e0 : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc 0 1 := Ioo_ae_eq_Ioc
  rw [setLIntegral_congr e0, ← Ioc_union_Ioc_eq_Ioc h0 h1,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  have e1 : ∫⁻ t in Ioc 0 c, ENNReal.ofReal (sliceRadius c t ^ 6) =
      ENNReal.ofReal (c * (1 - c ^ 2) ^ 3 / 7) := by
    rcases h0.eq_or_lt with rfl | hc
    · simp
    · have h2 : ∀ t ∈ Ioc 0 c, ENNReal.ofReal (sliceRadius c t ^ 6) =
          ENNReal.ofReal ((1 - c ^ 2) ^ 3 / c ^ 6 * t ^ 6) := by
        intro t ht
        rw [sliceRadius, ite_eq_left ht.2, h6 (by positivity)]
        congr 1
        field_simp
      have h3 : Continuous fun t : ℝ => (1 - c ^ 2) ^ 3 / c ^ 6 * t ^ 6 := by fun_prop
      rw [setLIntegral_congr_fun measurableSet_Ioc h2, ← ofReal_integral_eq_lintegral_ofReal
        h3.integrableOn_Ioc (.of_forall fun t => by positivity),
        ← intervalIntegral.integral_of_le hc.le, intervalIntegral.integral_const_mul, integral_pow]
      congr 1
      norm_num
      field_simp
  have e2 : ∫⁻ t in Ioc c 1, ENNReal.ofReal (sliceRadius c t ^ 6) =
      ENNReal.ofReal (16 / 35 - (c - c ^ 3 + 3 * c ^ 5 / 5 - c ^ 7 / 7)) := by
    have h2 : ∀ t ∈ Ioc c 1, ENNReal.ofReal (sliceRadius c t ^ 6) =
        ENNReal.ofReal ((1 - t ^ 2) ^ 3) := by
      intro t ht
      rw [sliceRadius, ite_eq_right (not_le.2 ht.1), h6 (by nlinarith [ht.1, ht.2])]
    have h3 : Continuous fun t : ℝ => (1 - t ^ 2) ^ 3 := by fun_prop
    rw [setLIntegral_congr_fun measurableSet_Ioc h2, ← ofReal_integral_eq_lintegral_ofReal
      h3.integrableOn_Ioc ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht => by
        have : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        exact pow_nonneg this 3)), ← intervalIntegral.integral_of_le h1]
    congr 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => t - t ^ 3 + 3 * t ^ 5 / 5 - t ^ 7 / 7) (fun t _ => ?_)
      (h3.intervalIntegrable _ _)]
    · norm_num
    · refine ((((hasDerivAt_id t).sub (hasDerivAt_pow 3 t)).add
        (((hasDerivAt_pow 5 t).const_mul 3).div_const 5)).sub
          ((hasDerivAt_pow 7 t).div_const 7)).congr_deriv ?_
      norm_num
      ring
  have e3 : 0 ≤ 16 / 35 - (c - c ^ 3 + 3 * c ^ 5 / 5 - c ^ 7 / 7) := by
    have h2 : 16 / 35 - (c - c ^ 3 + 3 * c ^ 5 / 5 - c ^ 7 / 7) =
        (1 - c) ^ 4 * (5 * c ^ 3 + 20 * c ^ 2 + 29 * c + 16) / 35 := by ring
    rw [h2]
    positivity
  rw [e1, e2, ← ENNReal.ofReal_add (by positivity) e3]
  congr 1
  ring

private theorem Ioo_smul_cap {c : ℝ} (h0 : 0 ≤ c) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' {v : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 |
      c < ⟪(v : EuclideanSpace ℝ (Fin 7)), EuclideanSpace.single 0 1⟫}) =
      {x : EuclideanSpace ℝ (Fin 7) | ‖x‖ < 1 ∧ 0 < x 0 ∧ c * ‖x‖ < x 0} := by
  ext x
  simp only [mem_smul, mem_image, mem_ofPred_eq, EuclideanSpace.inner_single_right, conj_trivial,
    one_mul]
  constructor
  · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, rfl⟩
    have h1 : ‖r • (v : EuclideanSpace ℝ (Fin 7))‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.1.le]
    rw [h1, PiLp.smul_apply, smul_eq_mul]
    refine ⟨hr.2, mul_pos hr.1 (h0.trans_lt hv), ?_⟩
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left hv hr.1
  · rintro ⟨h1, h2, h3⟩
    have hx : x ≠ 0 := by
      rintro rfl
      simp at h2
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    refine ⟨‖x‖, ⟨hx', h1⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, ?_⟩, ?_, rfl⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'.ne']
    · rw [PiLp.smul_apply, smul_eq_mul, ← div_eq_inv_mul, lt_div_iff₀ hx']
      exact h3
    · rw [smul_smul, mul_inv_cancel₀ hx'.ne', one_smul]

/-- **The area of a cap of the sphere `S⁶`**: for a unit vector `a` of `ℝ⁷` and `0 ≤ c ≤ 1` the part
of the sphere with `⟪v, a⟫ > c` is `1/2 - 15/16 (c - 2c³/3 + c⁵/5)`. -/
theorem toSphere_cap_seven {a : EuclideanSpace ℝ (Fin 7)} (ha : ‖a‖ = 1) {c : ℝ} (h0 : 0 ≤ c)
    (h1 : c ≤ 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin 7))).toSphere.real
        {v | c < ⟪(v : EuclideanSpace ℝ (Fin 7)), a⟫} =
      (1 / 2 - 15 / 16 * (c - 2 * c ^ 3 / 3 + c ^ 5 / 5)) *
        (volume : Measure (EuclideanSpace ℝ (Fin 7))).toSphere.real univ := by
  have h2 : ‖a‖ = ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 7))‖ := by
    rw [ha]
    simp
  have h3 : MeasurableSet {v : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 |
      c < ⟪(v : EuclideanSpace ℝ (Fin 7)), EuclideanSpace.single 0 1⟫} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have h4 : 0 ≤ 6 / 7 * (8 / 15 - (c - 2 * c ^ 3 / 3 + c ^ 5 / 5)) := by
    have : 6 / 7 * (8 / 15 - (c - 2 * c ^ 3 / 3 + c ^ 5 / 5)) =
        6 / 7 * ((1 - c) ^ 3 * (3 * c ^ 2 + 9 * c + 8) / 15) := by ring
    have h5 : 0 ≤ 1 - c := by linarith
    rw [this]
    positivity
  have h5 : (volume : Measure (EuclideanSpace ℝ (Fin 6))).real (ball 0 1) = Real.pi ^ 3 / 6 := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 3) (by simp)]
    rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
    norm_num [Nat.factorial]
  have h6 : (volume : Measure (EuclideanSpace ℝ (Fin 7))).real (ball 0 1) =
      16 * Real.pi ^ 3 / 105 := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd (k := 3) (by simp)]
    rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
    norm_num [Nat.doubleFactorial]
    ring
  rw [Measure.toSphere_real_apply_univ, measureReal_def, toSphere_cap_eq h2,
    Measure.toSphere_apply' _ h3, Ioo_smul_cap h0, volume_cone h0 h1,
    lintegral_mul_const' _ _ measure_ball_lt_top.ne, integral_sliceRadius h0 h1,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h4, ← measureReal_def, h5, h6,
    finrank_euclideanSpace_fin, ENNReal.toReal_natCast]
  push_cast
  ring

/-- For `c = 0` the cap is a half-sphere. -/
example {a : EuclideanSpace ℝ (Fin 7)} (ha : ‖a‖ = 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin 7))).toSphere.real
        {v | 0 < ⟪(v : EuclideanSpace ℝ (Fin 7)), a⟫} =
      1 / 2 * (volume : Measure (EuclideanSpace ℝ (Fin 7))).toSphere.real univ := by
  rw [toSphere_cap_seven ha le_rfl zero_le_one]
  norm_num
