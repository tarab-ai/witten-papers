/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.ConeBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A bound with weights for the averaged cone operator

Let `μ` be a Haar measure on a space of dimension `d ≥ 1`, `ρ ≤ S • μ` a probability measure with
the carrier `B` in the convex set `D`, `R` a bound for the distances of the points of `D` and `B`,
and `K = coneForm ρ` the averaged cone operator. For a weight `w ≥ 1` on `D`
`∫_D w |K ω|² dμ ≤ 2 ^ (d + 2) R ² (1 + S ∫_D w ^ (2 d) dμ) ² ∫_D w⁻¹ |ω|² dμ`.
So `K` maps the space with the weight `w⁻¹` to the space with the weight `w`, and only a mean value
of a power of `w` enters the bound: `w` may be large on small sets.

The proof is Schur's test. The points `y + t (x - y)` have, for fixed `x` and `t`, a density at most
`S (1 - t) ^ (-d)`; Young's inequality with the parameter `(1 - t) ^ (-1/2)` bounds the mean values
of `w` over them by `(1 - t) ^ (-1/2) (1 + S ∫ w ^ (2 d))`, which is integrable in `t`.

## Main results

* `ConeWeight.sq_lintegral_le_mul`: the inequality of Cauchy and Schwarz with a weight.
* `ConeWeight.lintegral_comp_smul_add_weight_le`: the mean value of `w` for fixed `t`.
* `ConeWeight.lintegral_cone_weight_le`, `ConeWeight.lintegral_weight_mul_cone_le`: the two bounds
  for Schur's test.
* `lintegral_weight_mul_sq_coneForm_le`: the bound with weights.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace ConeWeight

/-! ### One variable -/

/-- Young's inequality with a parameter. -/
theorem le_inv_add_pow_mul {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : n ≠ 0) (a : ℝ≥0∞) :
    a ≤ ENNReal.ofReal τ⁻¹ + ENNReal.ofReal τ ^ (n - 1) * a ^ n := by
  have h0 : ENNReal.ofReal τ⁻¹ * ENNReal.ofReal τ = 1 := by
    rw [← ENNReal.ofReal_mul (inv_pos.2 hτ).le, inv_mul_cancel₀ hτ.ne', ENNReal.ofReal_one]
  rcases le_total (ENNReal.ofReal τ * a) 1 with h | h
  · refine le_add_right ?_
    calc a = ENNReal.ofReal τ⁻¹ * (ENNReal.ofReal τ * a) := by rw [← mul_assoc, h0, one_mul]
      _ ≤ ENNReal.ofReal τ⁻¹ * 1 := mul_le_mul' le_rfl h
      _ = _ := mul_one _
  · refine le_add_left ?_
    calc a = a * 1 := (mul_one a).symm
      _ ≤ a * (ENNReal.ofReal τ * a) ^ (n - 1) := mul_le_mul' le_rfl (one_le_pow₀ h)
      _ = _ := by
          rw [mul_pow, mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]

theorem lintegral_inv_sqrt_le :
    ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (√(1 - t))⁻¹ ≤ 2 := by
  have h1 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
      (r := -(1 / 2)) (by norm_num)).comp_sub_left 1
    simpa using h
  have h2 : ∫ t in (0 : ℝ)..1, (1 - t) ^ (-(1 / 2) : ℝ) = 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) 1,
      integral_rpow (Or.inl (by norm_num))]
    norm_num
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, (√(1 - t))⁻¹ = (1 - t) ^ (-(1 / 2) : ℝ) := fun t ht => by
    rw [Real.rpow_neg (by linarith [ht.2]), ← Real.sqrt_eq_rpow]
  rw [setLIntegral_congr_fun measurableSet_Icc fun t ht => by rw [h3 t ht],
    restrict_Ioc_eq_restrict_Icc.symm, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h1)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
        have : 0 ≤ 1 - t := by linarith [ht.2]
        positivity), ← intervalIntegral.integral_of_le zero_le_one, h2, ENNReal.ofReal_ofNat]

/-- The inequality of Cauchy and Schwarz with a weight `w`, for `f ² ≤ w v`. -/
theorem sq_lintegral_le_mul {α : Type*} [MeasurableSpace α] {ν : Measure α} {f w v : α → ℝ≥0∞}
    (hw : AEMeasurable w ν) (hv : AEMeasurable v ν) (h : ∀ᵐ x ∂ν, f x ^ 2 ≤ w x * v x) :
    (∫⁻ x, f x ∂ν) ^ 2 ≤ (∫⁻ x, w x ∂ν) * ∫⁻ x, v x ∂ν := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (hw.pow_const (1 / 2 : ℝ)) (hv.pow_const (1 / 2 : ℝ))
  have h2 (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, h2] at h1
  have h3 : ∀ᵐ x ∂ν, f x ≤ w x ^ (1 / 2 : ℝ) * v x ^ (1 / 2 : ℝ) := by
    filter_upwards [h] with x hx
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow hx (by norm_num))
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  refine (pow_le_pow_left (h1.trans' (lintegral_mono_ae h3)) 2).trans ?_
  rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, h2, h2]

/-! ### The change of variables -/

variable (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : Measure E} [IsProbabilityMeasure ρ] {S : ℝ≥0}

theorem lintegral_comp_smul_add_le {g : E → ℝ≥0∞} (hg : Measurable g) {c c₀ : ℝ} (h0 : 0 < c₀)
    (h : c₀ ≤ |c|) (a : E) : ∫⁻ x, g (c • x + a) ∂μ ≤
      ENNReal.ofReal (c₀ ^ Module.finrank ℝ E)⁻¹ * ∫⁻ x, g x ∂μ := by
  have hc : c ≠ 0 := abs_pos.1 (h0.trans_le h)
  have h1 : ∫⁻ x, g (c • x + a) ∂μ = ∫⁻ x, g (x + a) ∂(Measure.map (c • ·) μ) :=
    (lintegral_map (hg.comp (measurable_id.add_const a)) (measurable_const_smul c)).symm
  rw [h1, Measure.map_addHaar_smul μ hc, lintegral_smul_measure, lintegral_add_right_eq_self,
    smul_eq_mul, abs_inv, abs_pow]
  gcongr

/-- **The mean value of a weight** over the points `c y + a`, for the measure `ρ` in `y`. -/
theorem lintegral_comp_smul_add_weight_le (hρ : ρ ≤ S • μ) (hd : Module.finrank ℝ E ≠ 0)
    {w : E → ℝ≥0∞} (hw : Measurable w) {τ c : ℝ} (hτ : 0 < τ) (hc : τ ^ 2 ≤ |c|) (a : E) :
    ∫⁻ y, w (c • y + a) ∂ρ ≤ ENNReal.ofReal τ⁻¹ *
      (1 + S * ∫⁻ x, w x ^ (2 * Module.finrank ℝ E) ∂μ) := by
  set d := Module.finrank ℝ E with hd'
  have h1 : Measurable fun y => w (c • y + a) := hw.comp (by fun_prop)
  have h2 : ∫⁻ y, w (c • y + a) ^ (2 * d) ∂ρ ≤
      S * (ENNReal.ofReal ((τ ^ 2) ^ d)⁻¹ * ∫⁻ x, w x ^ (2 * d) ∂μ) := by
    refine (lintegral_mono' hρ le_rfl).trans ?_
    rw [lintegral_smul_measure]
    exact mul_le_mul' le_rfl (lintegral_comp_smul_add_le μ (hw.pow_const (2 * d))
      (by positivity) hc a)
  have h3 : ENNReal.ofReal τ ^ (2 * d - 1) * ENNReal.ofReal ((τ ^ 2) ^ d)⁻¹ =
      ENNReal.ofReal τ⁻¹ := by
    rw [← ENNReal.ofReal_pow hτ.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h4 : (τ ^ 2) ^ d = τ ^ (2 * d - 1) * τ := by
      rw [← pow_mul, ← pow_succ]
      congr 1
      omega
    rw [h4, mul_inv, mul_inv_cancel_left₀ (by positivity)]
  calc _ ≤ ∫⁻ y, (ENNReal.ofReal τ⁻¹ + ENNReal.ofReal τ ^ (2 * d - 1) *
        w (c • y + a) ^ (2 * d)) ∂ρ :=
        lintegral_mono fun y => le_inv_add_pow_mul hτ (by omega) _
    _ = ENNReal.ofReal τ⁻¹ + ENNReal.ofReal τ ^ (2 * d - 1) *
        ∫⁻ y, w (c • y + a) ^ (2 * d) ∂ρ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (h1.pow_const _)]
    _ ≤ ENNReal.ofReal τ⁻¹ + ENNReal.ofReal τ ^ (2 * d - 1) *
        (S * (ENNReal.ofReal ((τ ^ 2) ^ d)⁻¹ * ∫⁻ x, w x ^ (2 * d) ∂μ)) := by gcongr
    _ = ENNReal.ofReal τ⁻¹ + (ENNReal.ofReal τ ^ (2 * d - 1) * ENNReal.ofReal ((τ ^ 2) ^ d)⁻¹) *
        (S * ∫⁻ x, w x ^ (2 * d) ∂μ) := by ring
    _ = _ := by rw [h3, mul_add, mul_one]

theorem ae_lt_one : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), 0 ≤ t ∧ t < 1 := by
  rw [← restrict_Ico_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ico

/-- The mean value of a weight over the cone with the vertex `x`. -/
theorem lintegral_cone_weight_le (hρ : ρ ≤ S • μ) (hd : Module.finrank ℝ E ≠ 0)
    {w : E → ℝ≥0∞} (hw : Measurable w) (x : E) :
    ∫⁻ p, w (p.1 + p.2 • (x - p.1)) ∂(ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) ≤
      2 * (1 + S * ∫⁻ x, w x ^ (2 * Module.finrank ℝ E) ∂μ) := by
  have hm : Measurable (fun p : E × ℝ => w (p.1 + p.2 • (x - p.1))) := hw.comp (by fun_prop)
  rw [lintegral_prod_symm _ hm.aemeasurable]
  have h1 : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), ∫⁻ y, w (y + t • (x - y)) ∂ρ ≤
      ENNReal.ofReal (√(1 - t))⁻¹ * (1 + S * ∫⁻ x, w x ^ (2 * Module.finrank ℝ E) ∂μ) := by
    filter_upwards [ae_lt_one] with t ht
    have ht' : 0 < 1 - t := by linarith [ht.2]
    refine (le_of_eq ?_).trans (lintegral_comp_smul_add_weight_le μ hρ hd hw (c := 1 - t)
      (Real.sqrt_pos.2 ht') (by rw [Real.sq_sqrt ht'.le, abs_of_pos ht']) (t • x))
    refine lintegral_congr fun y => congrArg w ?_
    module
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_mul_const _ (by fun_prop)]
  exact mul_le_mul' lintegral_inv_sqrt_le le_rfl

/-- The adjoint bound: the function `v` of the points of the cones, integrated over the vertices
with a weight. -/
theorem lintegral_weight_mul_cone_le (hρ : ρ ≤ S • μ) (hd : Module.finrank ℝ E ≠ 0)
    {w v : E → ℝ≥0∞} (hw : Measurable w) (hv : Measurable v)
    (hw1 : ∀ x, w x ≤ w x ^ (2 * Module.finrank ℝ E)) :
    ∫⁻ x, w x * ∫⁻ p, v (p.1 + p.2 • (x - p.1)) ∂(ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) ∂μ ≤
      2 ^ (Module.finrank ℝ E + 1) * (1 + S * ∫⁻ x, w x ^ (2 * Module.finrank ℝ E) ∂μ) *
        ∫⁻ x, v x ∂μ := by
  set d := Module.finrank ℝ E with hd'
  set Λ : ℝ≥0∞ := 1 + S * ∫⁻ x, w x ^ (2 * d) ∂μ with hΛ
  have h2 : ENNReal.ofReal ((1 / 2 : ℝ) ^ d)⁻¹ = 2 ^ d := by
    rw [one_div, inv_pow, inv_inv, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have hm : Measurable (Function.uncurry fun (x : E) (p : E × ℝ) =>
      w x * v (p.1 + p.2 • (x - p.1))) :=
    (hw.comp measurable_fst).mul (hv.comp (by fun_prop))
  have hm1 (x : E) : Measurable fun p : E × ℝ => v (p.1 + p.2 • (x - p.1)) :=
    hv.comp (by fun_prop)
  calc _ = ∫⁻ x, ∫⁻ p, w x * v (p.1 + p.2 • (x - p.1))
        ∂(ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) ∂μ :=
        lintegral_congr fun x => (lintegral_const_mul _ (hm1 x)).symm
    _ = ∫⁻ p, ∫⁻ x, w x * v (p.1 + p.2 • (x - p.1)) ∂μ
        ∂(ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ y, ∫⁻ x, w x * v (y + t • (x - y)) ∂μ ∂ρ :=
        lintegral_prod_symm _ (Measurable.lintegral_prod_left' hm).aemeasurable
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (√(1 - t))⁻¹ * (2 ^ d * Λ * ∫⁻ x, v x ∂μ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_lt_one] with t ht
        have ht' : 0 < 1 - t := by linarith [ht.2]
        have hτ := Real.sqrt_pos.2 ht'
        have hm2 : Measurable (Function.uncurry fun (y x : E) => w x * v (y + t • (x - y))) :=
          (hw.comp measurable_snd).mul (hv.comp (by fun_prop))
        rcases le_total t (1 / 2) with h | h
        · have h3 (x : E) : ∫⁻ y, v (y + t • (x - y)) ∂ρ ≤ S * (2 ^ d * ∫⁻ x, v x ∂μ) := by
            refine (lintegral_mono' hρ le_rfl).trans ?_
            rw [lintegral_smul_measure]
            refine mul_le_mul' le_rfl ?_
            rw [← h2]
            refine (le_of_eq ?_).trans (lintegral_comp_smul_add_le μ hv (c := 1 - t)
              (by norm_num : (0 : ℝ) < 1 / 2) (by rw [abs_of_pos ht']; linarith) (t • x))
            refine lintegral_congr fun y => congrArg v ?_
            module
          have h4 : 1 ≤ ENNReal.ofReal (√(1 - t))⁻¹ := by
            rw [ENNReal.one_le_ofReal]
            exact (one_le_inv₀ hτ).2 (Real.sqrt_le_one.2 (by linarith [ht.1]))
          rw [lintegral_lintegral_swap hm2.aemeasurable]
          calc _ = ∫⁻ x, w x * ∫⁻ y, v (y + t • (x - y)) ∂ρ ∂μ :=
                lintegral_congr fun x => lintegral_const_mul _ (hv.comp (by fun_prop))
            _ ≤ ∫⁻ x, w x ^ (2 * d) * (S * (2 ^ d * ∫⁻ x, v x ∂μ)) ∂μ :=
                lintegral_mono fun x => mul_le_mul' (hw1 x) (h3 x)
            _ = 1 * (2 ^ d * (S * ∫⁻ x, w x ^ (2 * d) ∂μ) * ∫⁻ x, v x ∂μ) := by
                rw [lintegral_mul_const _ (hw.pow_const _)]
                ring
            _ ≤ _ := by
                gcongr
                exact le_add_self
        · have ht0 : 0 < t := by linarith
          have h3 (y : E) : ∫⁻ x, w x * v (y + t • (x - y)) ∂μ ≤
              2 ^ d * ∫⁻ z, w ((1 - t⁻¹) • y + t⁻¹ • z) * v z ∂μ := by
            have h4 : Measurable fun z => w ((1 - t⁻¹) • y + t⁻¹ • z) * v z :=
              (hw.comp (by fun_prop)).mul hv
            rw [← h2]
            refine (le_of_eq ?_).trans (lintegral_comp_smul_add_le μ h4 (c := t)
              (by norm_num : (0 : ℝ) < 1 / 2) (by rwa [abs_of_pos ht0]) ((1 - t) • y))
            refine lintegral_congr fun x => ?_
            congr 2
            · rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul,
                add_left_comm, ← add_smul]
              have h5 : 1 - t⁻¹ + t⁻¹ * (1 - t) = 0 := by
                field_simp
                ring
              rw [h5, zero_smul, add_zero]
            · module
          have hm3 : Measurable (Function.uncurry fun (y z : E) =>
              w ((1 - t⁻¹) • y + t⁻¹ • z) * v z) :=
            (hw.comp (by fun_prop)).mul (hv.comp measurable_snd)
          have h5 (z : E) : ∫⁻ y, w ((1 - t⁻¹) • y + t⁻¹ • z) ∂ρ ≤
              ENNReal.ofReal (√(1 - t))⁻¹ * Λ := by
            refine lintegral_comp_smul_add_weight_le μ hρ hd hw hτ ?_ _
            have h6 : |1 - t⁻¹| = (1 - t) / t := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ((one_le_inv₀ ht0).2 ht.2.le))]
              field_simp
            rw [Real.sq_sqrt ht'.le, h6, le_div_iff₀ ht0]
            nlinarith
          calc _ ≤ ∫⁻ y, 2 ^ d * ∫⁻ z, w ((1 - t⁻¹) • y + t⁻¹ • z) * v z ∂μ ∂ρ :=
                lintegral_mono h3
            _ = 2 ^ d * ∫⁻ z, ∫⁻ y, w ((1 - t⁻¹) • y + t⁻¹ • z) * v z ∂ρ ∂μ := by
                rw [lintegral_const_mul' _ _ (by finiteness),
                  lintegral_lintegral_swap hm3.aemeasurable]
            _ = 2 ^ d * ∫⁻ z, (∫⁻ y, w ((1 - t⁻¹) • y + t⁻¹ • z) ∂ρ) * v z ∂μ := by
                congr 1
                exact lintegral_congr fun z => lintegral_mul_const _ (hw.comp (by fun_prop))
            _ ≤ 2 ^ d * ∫⁻ z, ENNReal.ofReal (√(1 - t))⁻¹ * Λ * v z ∂μ := by
                refine mul_le_mul' le_rfl (lintegral_mono fun z => mul_le_mul' (h5 z) le_rfl)
            _ = _ := by
                rw [lintegral_const_mul _ hv]
                ring
    _ ≤ 2 * (2 ^ d * Λ * ∫⁻ x, v x ∂μ) := by
        rw [lintegral_mul_const _ (by fun_prop)]
        exact mul_le_mul' lintegral_inv_sqrt_le le_rfl
    _ = _ := by
        rw [pow_succ]
        ring

end ConeWeight

/-! ### The cone operator -/

variable (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : Measure E} [IsProbabilityMeasure ρ] {S : ℝ≥0}
  {n : ℕ} {B D : Set E}

open ConeWeight in
/-- **The bound with weights for the averaged cone operator** `K = coneForm ρ`:
`∫_D w |K ω|² dμ ≤ 2 ^ (d + 2) R ² (1 + S ∫_D w ^ (2 d) dμ) ² ∫_D w⁻¹ |ω|² dμ`.

* The space has the dimension `d ≥ 1`, and `μ` is a Haar measure.
* The measure `ρ` is a probability measure with `ρ ≤ S • μ` and with the carrier `B`.
* The set `D` is measurable and convex and contains `B`; the distances of its points from the points
  of `B` are at most `R`, so `D` is bounded.
* The weight `w` is measurable, and `1 ≤ w < ∞` on `D`. It need not be bounded; if `w ^ (2 d)` is
  not integrable on `D`, the right side is infinite or `ω` is zero almost everywhere on `D`.
* The form `ω` has positive degree and is continuous on `D`.

For `w = 1` the constant is `2 ^ (d + 2) R ² (1 + S μ(D)) ²`; the bound without weights
`eLpNorm_coneForm_le_of_convex` has the better constant `2 ^ d R ² (1 + S μ(D))`. -/
theorem lintegral_weight_mul_sq_coneForm_le (hρ : ρ ≤ S • μ) (hd : Module.finrank ℝ E ≠ 0)
    (hD : MeasurableSet D) (hc : Convex ℝ D) (hBD : B ⊆ D) (hB : ∀ᵐ y ∂ρ, y ∈ B) {R : ℝ≥0}
    (hR : ∀ x ∈ D, ∀ y ∈ B, ‖x - y‖ ≤ R) {w : E → ℝ≥0∞} (hw : Measurable w)
    (hw1 : ∀ x ∈ D, 1 ≤ w x) (hw2 : ∀ x ∈ D, w x ≠ ⊤) {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F}
    (hω : ContinuousOn ω D) : ∫⁻ x in D, w x * ‖coneForm ρ ω x‖ₑ ^ 2 ∂μ ≤
      2 ^ (Module.finrank ℝ E + 2) * R ^ 2 *
        (1 + S * ∫⁻ x in D, w x ^ (2 * Module.finrank ℝ E) ∂μ) ^ 2 *
          ∫⁻ x in D, (w x)⁻¹ * ‖ω x‖ₑ ^ 2 ∂μ := by
  classical
  set d := Module.finrank ℝ E with hd'
  set P := ρ.prod (volume.restrict (Icc (0 : ℝ) 1)) with hP
  let g : E → ℝ≥0∞ := D.piecewise (fun x => ‖ω x‖ₑ) 0
  have hg : Measurable g := (continuous_eNorm.comp_continuousOn hω).measurable_piecewise
    continuousOn_const hD
  let w' : E → ℝ≥0∞ := D.indicator w
  have hw' : Measurable w' := hw.indicator hD
  let v : E → ℝ≥0∞ := D.indicator fun x => (w x)⁻¹ * g x ^ 2
  have hv : Measurable v := (hw.inv.mul (hg.pow_const 2)).indicator hD
  have h1 (x : E) : g x ^ 2 = w' x * v x := by
    by_cases hx : x ∈ D
    · simp only [w', v, indicator_of_mem hx]
      rw [← mul_assoc, ENNReal.mul_inv_cancel (one_pos.trans_le (hw1 x hx)).ne' (hw2 x hx),
        one_mul]
    · simp [g, w', v, hx]
  have hz (x : E) : Measurable fun p : E × ℝ => p.1 + p.2 • (x - p.1) := by fun_prop
  have h2 (x : E) (hx : x ∈ D) : ‖coneForm ρ ω x‖ₑ ≤ R * ∫⁻ p, g (p.1 + p.2 • (x - p.1)) ∂P := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with p h3 h4
    refine (enorm_coneIntegrand_le h4 (hR x hx _ h3)).trans_eq ?_
    rw [show g (p.1 + p.2 • (x - p.1)) = _ from piecewise_eq_of_mem _ _ _
      (hc.add_smul_sub_mem (hBD h3) hx h4)]
  have h3 (x : E) : (∫⁻ p, g (p.1 + p.2 • (x - p.1)) ∂P) ^ 2 ≤
      (∫⁻ p, w' (p.1 + p.2 • (x - p.1)) ∂P) * ∫⁻ p, v (p.1 + p.2 • (x - p.1)) ∂P :=
    sq_lintegral_le_mul (hw'.comp (hz x)).aemeasurable (hv.comp (hz x)).aemeasurable
      (ae_of_all _ fun p => (h1 _).le)
  have h4 : ∫⁻ x, w' x ^ (2 * d) ∂μ = ∫⁻ x in D, w x ^ (2 * d) ∂μ := by
    rw [← lintegral_indicator hD]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ D
    · simp only [w', indicator_of_mem hx]
    · simp only [w', indicator_of_notMem hx]
      exact zero_pow (by omega)
  have h5 : ∫⁻ x, v x ∂μ = ∫⁻ x in D, (w x)⁻¹ * ‖ω x‖ₑ ^ 2 ∂μ := by
    rw [lintegral_indicator hD]
    refine setLIntegral_congr_fun hD fun x hx => ?_
    simp only [g, piecewise_eq_of_mem _ _ _ hx]
  have hw3 (x : E) : w' x ≤ w' x ^ (2 * d) := by
    by_cases hx : x ∈ D
    · simp only [w', indicator_of_mem hx]
      exact le_self_pow₀ (hw1 x hx) (by omega)
    · simp [w', hx]
  have h6 := lintegral_cone_weight_le μ hρ hd hw'
  have h7 := lintegral_weight_mul_cone_le μ hρ hd hw' hv hw3
  rw [← hd', h4] at h6 h7
  rw [h5] at h7
  set Λ : ℝ≥0∞ := 1 + S * ∫⁻ x in D, w x ^ (2 * d) ∂μ with hΛ
  have hm : Measurable fun x => ∫⁻ p, v (p.1 + p.2 • (x - p.1)) ∂P :=
    Measurable.lintegral_prod_right' (f := fun q : E × E × ℝ => v (q.2.1 + q.2.2 • (q.1 - q.2.1)))
      (hv.comp (by fun_prop))
  calc _ ≤ ∫⁻ x in D, R ^ 2 * (2 * Λ) * (w' x * ∫⁻ p, v (p.1 + p.2 • (x - p.1)) ∂P) ∂μ := by
        refine setLIntegral_mono' hD fun x hx => ?_
        have h8 := (pow_le_pow_left (h2 x hx) 2).trans_eq (mul_pow _ _ 2)
        refine (mul_le_mul' le_rfl (h8.trans (mul_le_mul' le_rfl ((h3 x).trans
          (mul_le_mul' (h6 x) le_rfl))))).trans_eq ?_
        simp only [w', indicator_of_mem hx]
        ring
    _ ≤ R ^ 2 * (2 * Λ) * ∫⁻ x, w' x * ∫⁻ p, v (p.1 + p.2 • (x - p.1)) ∂P ∂μ := by
        have h8 := lintegral_const_mul (μ := μ.restrict D) (R ^ 2 * (2 * Λ)) (hw'.mul hm)
        exact h8.trans_le (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
    _ ≤ R ^ 2 * (2 * Λ) * (2 ^ (d + 1) * Λ * ∫⁻ x in D, (w x)⁻¹ * ‖ω x‖ₑ ^ 2 ∂μ) :=
        mul_le_mul' le_rfl h7
    _ = _ := by
        rw [pow_succ _ (d + 1)]
        ring

/-- An example with a weight which is not bounded: `w x = x ^ (-1/4)` on the interval `(0, 1]`, with
the uniform measure, for forms of degree one. Here `∫ w ² = 2`, and the constant is `8 * 3 ^ 2`. -/
example {ω : ℝ → ℝ [⋀^Fin 1]→L[ℝ] F} (hω : ContinuousOn ω (Ioc 0 1)) :
    ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ (-(1 / 4) : ℝ)) *
      ‖coneForm (volume.restrict (Ioc 0 1)) ω x‖ₑ ^ 2 ≤
        72 * ∫⁻ x in Ioc (0 : ℝ) 1, (ENNReal.ofReal (x ^ (-(1 / 4) : ℝ)))⁻¹ * ‖ω x‖ₑ ^ 2 := by
  have h1 : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have h2 : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ (-(1 / 4) : ℝ)) ^ (2 * 1) = 2 := by
    have h3 : ∀ x ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ (-(1 / 4) : ℝ)) ^ (2 * 1) =
        ENNReal.ofReal (x ^ (-(1 / 2) : ℝ)) := fun x hx => by
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul_natCast hx.1.le]
      norm_num
    rw [setLIntegral_congr_fun measurableSet_Ioc h3, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num)))
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => Real.rpow_nonneg hx.1.le _),
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
    norm_num
  have h3 := lintegral_weight_mul_sq_coneForm_le (S := 1) (R := 1) volume
    (ρ := volume.restrict (Ioc (0 : ℝ) 1)) (by rw [one_smul]; exact Measure.restrict_le_self)
    (by simp) measurableSet_Ioc (convex_Ioc 0 1) subset_rfl (ae_restrict_mem measurableSet_Ioc)
    (fun x hx y hy => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by simp; linarith [hx.1, hy.2], by simp; linarith [hx.2, hy.1]⟩)
    (w := fun x => ENNReal.ofReal (x ^ (-(1 / 4) : ℝ))) (by fun_prop)
    (fun x hx => ENNReal.one_le_ofReal.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2
      (by norm_num))) (fun x _ => ENNReal.ofReal_ne_top) hω
  rw [Module.finrank_self, h2] at h3
  norm_num at h3
  exact h3
