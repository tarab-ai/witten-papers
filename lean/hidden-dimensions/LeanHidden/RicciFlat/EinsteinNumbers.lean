/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.RoundSphereVolume
import LeanHidden.RicciFlat.DefectBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The numbers and the functions of one variable for Proposition 7.3

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Proposition 7.3 (the number `1.1·10⁻⁷`).

## What is quoted

Nothing.

## Main statements

* `g₆`, `g₆_lt`: the constant of the cubic term in dimension 6.
* `certificate_einstein`: the numerical certificate, for `ρ = 0.32`, `ζ = 5·10⁻⁴`, `q = 1.034`.
* `integral_defect_eq`: the change of variables `τ = s √K`.
* `integral_comp_arctan_le`: the substitution `s = tan t` in the bound for the means of `|∇Rm|`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace RicciFlat

/-- The constant of the cubic term in dimension `6`. -/
def g₆ : ℝ := 3 / 2 * (13 / √210) + 3 / 2 * √(8 / 5)

theorem g₆_pos : 0 < g₆ := by
  unfold g₆
  positivity

theorem g₆_lt : g₆ < 3.24301 := by
  have h1 : 14.4913 < √210 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √(8 / 5) < 1.264912 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 : 13 / √210 < 13 / 14.4913 := by gcongr
  unfold g₆
  have : (13 : ℝ) / 14.4913 < 0.89709 := by norm_num
  linarith

/-- The condition of `le_integral_defectIntegrand` for the numbers of Proposition 7.3. -/
private theorem certificate_pos {τ : ℝ} (hτ : τ ∈ Icc (0.015 : ℝ) 0.28) :
    (7.75e-6 : ℝ) ≤ τ * (1 - τ / 0.32) * (0.05507 * τ - 0.1916 * τ ^ 2) := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ τ → τ ≤ b → b ≤ 0.28 →
      7.75e-6 ≤ a ^ 2 * ((1 - 3.125 * b) * (0.05507 - 0.1916 * b)) →
      (7.75e-6 : ℝ) ≤ τ * (1 - τ / 0.32) * (0.05507 * τ - 0.1916 * τ ^ 2) := by
    intro a b ha h1 h2 h3 h4
    refine h4.trans ?_
    have h5 : τ * (1 - τ / 0.32) * (0.05507 * τ - 0.1916 * τ ^ 2) =
        τ ^ 2 * ((1 - 3.125 * τ) * (0.05507 - 0.1916 * τ)) := by ring
    rw [h5]
    have h6 : 0 ≤ 1 - 3.125 * b := by linarith
    have h7 : 0 ≤ 0.05507 - 0.1916 * b := by linarith
    have h8 : 0 ≤ 1 - 3.125 * τ := by linarith
    gcongr
  obtain ⟨h1, h2⟩ := hτ
  rcases le_total τ 0.05 with h | h
  · exact key 0.015 0.05 (by norm_num) h1 h (by norm_num) (by norm_num)
  rcases le_total τ 0.2 with h' | h'
  · exact key 0.05 0.2 (by norm_num) h h' (by norm_num) (by norm_num)
  rcases le_total τ 0.26 with h'' | h''
  · exact key 0.2 0.26 (by norm_num) h' h'' (by norm_num) (by norm_num)
  · exact key 0.26 0.28 (by norm_num) h'' h2 le_rfl (by norm_num)

/-- **The certificate for Proposition 7.3**, with `ρ = 0.32` and the factor `q = 1.034`, which is
larger than `1 + ρ² g₆ / 10`. -/
theorem certificate_einstein {D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1.2e-7) :
    1.2e-7 < (1 - 5e-4) * ∫ τ in (0 : ℝ)..0.32, defectIntegrand
      (1 / 3 * ((1.034 ^ 2)⁻¹ * √(1 / 32 - 3 / 16 * D / 5e-4)))
      (1 / 4 * √(15 / 112) * √(1.034 ^ 9 * g₆ / (1 - 5e-4)))
      (√(-Real.log (1 - 5e-4) * D / (1 - 5e-4))) 0.32 τ := by
  have hA : (0.05507 : ℝ) ≤ 1 / 3 * ((1.034 ^ 2)⁻¹ * √(1 / 32 - 3 / 16 * D / 5e-4)) := by
    have h1 : 0.1766407 ≤ √(1 / 32 - 3 / 16 * D / 5e-4) := by
      refine Real.le_sqrt_of_sq_le ?_
      norm_num
      linarith
    calc (0.05507 : ℝ) ≤ 1 / 3 * ((1.034 ^ 2)⁻¹ * 0.1766407) := by norm_num
      _ ≤ _ := by gcongr
  have hB : 1 / 4 * √(15 / 112) * √(1.034 ^ 9 * g₆ / (1 - 5e-4)) ≤ 0.1916 := by
    have h1 : √(15 / 112) ≤ 0.365964 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have h2 : √(1.034 ^ 9 * g₆ / (1 - 5e-4)) ≤ 2.0938 := by
      refine (Real.sqrt_le_left (by norm_num)).2 ?_
      rw [div_le_iff₀ (by norm_num)]
      have := g₆_lt
      norm_num
      linarith
    calc 1 / 4 * √(15 / 112) * √(1.034 ^ 9 * g₆ / (1 - 5e-4))
        ≤ 1 / 4 * 0.365964 * 2.0938 := by gcongr
      _ ≤ 0.1916 := by norm_num
  have hC : √(-Real.log (1 - 5e-4) * D / (1 - 5e-4)) ≤ 7.75e-6 := by
    have hlog : -Real.log (1 - 5e-4) ≤ 5e-4 / (1 - 5e-4) := by
      have := Real.one_sub_inv_le_log_of_pos (x := 1 - 5e-4) (by norm_num)
      have h : (1 : ℝ) - (1 - 5e-4)⁻¹ = -(5e-4 / (1 - 5e-4)) := by norm_num
      linarith
    have hlog0 : 0 ≤ -Real.log (1 - 5e-4) :=
      neg_nonneg.2 (Real.log_nonpos (by norm_num) (by norm_num))
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    calc -Real.log (1 - 5e-4) * D / (1 - 5e-4) ≤ 5e-4 / (1 - 5e-4) * 1.2e-7 / (1 - 5e-4) := by
          have : (0 : ℝ) < 1 - 5e-4 := by norm_num
          gcongr
      _ ≤ _ := by norm_num
  have h := le_integral_defectIntegrand (α := 0.015) (β := 0.28) (ρ' := 0.32) (ρ := 0.32)
    (by norm_num) hA (by positivity) hB (Real.sqrt_nonneg _) hC (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) fun τ hτ => certificate_pos hτ
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
  simp only [div_eq_mul_inv _ (0.32 : ℝ)]
  rw [integral_certificate]
  norm_num

/-! ### Changes of variables -/

/-- The change of variables `τ = s √K` in the integral of `integral_sq_le_of_riccati_mean`. -/
theorem integral_defect_eq {K r a b C : ℝ} (hK : 0 < K) :
    ∫ s in (0 : ℝ)..r, s * (1 - s / r) * (max (s * (1 / 3 * (a * K)) - b * (K * √K) * s ^ 2 -
      C / (s * (1 - s / r))) 0) ^ 2 =
        ∫ τ in (0 : ℝ)..r * √K, defectIntegrand (1 / 3 * a) b C (r * √K) τ := by
  have hs : 0 < √K := Real.sqrt_pos.2 hK
  have hss : √K * √K = K := Real.mul_self_sqrt hK.le
  have hsub := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := r) (f :=
    defectIntegrand (1 / 3 * a) b C (r * √K)) √K
  rw [zero_mul] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e3 : t * √K / (r * √K) = t / r := mul_div_mul_right _ _ hs.ne'
  simp only [defectIntegrand, e3]
  have e4 : ∀ y : ℝ, C / (y * √K) = (√K)⁻¹ * (C / y) := fun y => by
    rw [mul_comm y, ← div_div, div_eq_inv_mul C, mul_div_assoc]
  have e5 : t * (1 / 3 * (a * K)) - b * (K * √K) * t ^ 2 - C / (t * (1 - t / r)) =
      √K * (1 / 3 * a * (t * √K) - b * (t * √K) ^ 2 - C / (t * √K * (1 - t / r))) := by
    rw [show t * √K * (1 - t / r) = t * (1 - t / r) * √K by ring, e4]
    have h1 : √K * (√K)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    linear_combination (-(t * (1 / 3 * a)) + √K * t ^ 2 * b) * hss + C / (t * (1 - t / r)) * h1
  rw [e5, ← mul_zero √K, ← mul_max_of_nonneg _ _ hs.le, mul_zero]
  ring

private theorem div_le_arctan {s : ℝ} (hs : 0 ≤ s) : s / (1 + s ^ 2) ≤ Real.arctan s := by
  have h0 : 0 ≤ Real.arctan s := Real.arctan_nonneg.2 hs
  have hq : 0 < 1 + s ^ 2 := by positivity
  have h1 : Real.sin (Real.arctan s) * Real.cos (Real.arctan s) = s / (1 + s ^ 2) := by
    rw [Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, Real.mul_self_sqrt hq.le, mul_one]
  rw [← h1]
  have h2 := Real.sin_le h0
  have h3 : 0 ≤ Real.sin (Real.arctan s) := by
    rw [Real.sin_arctan]
    positivity
  exact (mul_le_of_le_one_right h3 (Real.cos_le_one _)).trans h2

/-- `s³ - u³ ≤ q³ (arctan³ s - arctan³ u)` for `0 ≤ u ≤ s` and `1 + s² ≤ q`. -/
theorem cube_sub_cube_le {q s u : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) (hq : 1 + s ^ 2 ≤ q) :
    s ^ 3 - u ^ 3 ≤ q ^ 3 * (Real.arctan s ^ 3 - Real.arctan u ^ 3) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => q ^ 3 * Real.arctan t ^ 3 - t ^ 3)
      (q ^ 3 * (3 * Real.arctan t ^ 2 * (1 / (1 + t ^ 2))) - 3 * t ^ 2) t := fun t => by
    simpa using (((Real.hasDerivAt_arctan t).fun_pow 3).const_mul (q ^ 3)).fun_sub
      (hasDerivAt_pow 3 t)
  have hmono : MonotoneOn (fun t => q ^ 3 * Real.arctan t ^ 3 - t ^ 3) (Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    have h0 := ht.1
    have h1 : 0 < 1 + t ^ 2 := by positivity
    have h2 : 1 + t ^ 2 ≤ q := by nlinarith [ht.2]
    have hq3 : 0 ≤ q ^ 3 := pow_nonneg (h1.le.trans h2) 3
    have h3 := div_le_arctan h0.le
    have h4 : (t / (1 + t ^ 2)) ^ 2 ≤ Real.arctan t ^ 2 := by gcongr
    have h5 : t ^ 2 ≤ (1 + t ^ 2) ^ 3 * ((t / (1 + t ^ 2)) ^ 2 * (1 / (1 + t ^ 2))) := by
      apply le_of_eq
      field_simp
    have h6 : (1 + t ^ 2) ^ 3 * ((t / (1 + t ^ 2)) ^ 2 * (1 / (1 + t ^ 2))) ≤
        q ^ 3 * (Real.arctan t ^ 2 * (1 / (1 + t ^ 2))) := by gcongr
    linarith
  have h := hmono ⟨hu, hus⟩ ⟨hu.trans hus, le_rfl⟩ hus
  beta_reduce at h
  linarith

/-- `(t / sin t)⁵ ≤ q³` for `t = arctan u` and `1 + u² ≤ q`. -/
theorem arctan_div_sin_pow_le {q u : ℝ} (hu : 0 < u) (hq : 1 + u ^ 2 ≤ q) :
    (Real.arctan u / Real.sin (Real.arctan u)) ^ 5 ≤ q ^ 3 := by
  have h0 : 0 < Real.arctan u := Real.arctan_pos.2 hu
  have hs : 0 < Real.sin (Real.arctan u) := by
    rw [Real.sin_arctan]
    positivity
  have h1 : 1 ≤ Real.arctan u / Real.sin (Real.arctan u) := (one_le_div hs).2 (Real.sin_le h0.le)
  have hq0 : 0 < 1 + u ^ 2 := by positivity
  have h2 : Real.arctan u ≤ u := by
    have h3 := Real.lt_tan h0 (Real.arctan_lt_pi_div_two u)
    rw [Real.tan_arctan] at h3
    exact h3.le
  have h4 : (Real.arctan u / Real.sin (Real.arctan u)) ^ 2 ≤ q := by
    refine le_trans ?_ hq
    rw [div_pow, Real.sin_arctan, div_pow, Real.sq_sqrt hq0.le, div_div_eq_mul_div,
      div_le_iff₀ (by positivity), mul_comm]
    gcongr
  calc _ ≤ (Real.arctan u / Real.sin (Real.arctan u)) ^ 6 :=
        pow_le_pow_right₀ h1 (by norm_num)
    _ = ((Real.arctan u / Real.sin (Real.arctan u)) ^ 2) ^ 3 := by ring
    _ ≤ q ^ 3 := by gcongr

private theorem arctan_le_self {s : ℝ} (hs : 0 < s) : Real.arctan s ≤ s := by
  have h := Real.lt_tan (Real.arctan_pos.2 hs) (Real.arctan_lt_pi_div_two s)
  rw [Real.tan_arctan] at h
  exact h.le

private theorem image_arctan_Ioc (s : ℝ) :
    Real.arctan '' Ioc 0 s = Ioc 0 (Real.arctan s) := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Real.arctan_pos.2 hu.1, Real.arctan_strictMono.monotone hu.2⟩
  · rintro ⟨h1, h2⟩
    have h3 : t < Real.pi / 2 := h2.trans_lt (Real.arctan_lt_pi_div_two s)
    have h4 : Real.arctan (Real.tan t) = t := Real.arctan_tan (by linarith [Real.pi_pos]) h3
    refine ⟨Real.tan t, ⟨Real.tan_pos_of_pos_of_lt_pi_div_two h1 h3, ?_⟩, h4⟩
    rw [← h4] at h2
    exact Real.arctan_strictMono.le_iff_le.1 h2

/-- The change of variables `t = arctan u`, without a condition of continuity. -/
theorem intervalIntegral_comp_arctan (G : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (IntervalIntegrable G volume 0 (Real.arctan s) ↔
      IntervalIntegrable (fun u => (1 + u ^ 2)⁻¹ * G (Real.arctan u)) volume 0 s) ∧
    ∫ t in (0 : ℝ)..Real.arctan s, G t = ∫ u in (0 : ℝ)..s, (1 + u ^ 2)⁻¹ * G (Real.arctan u) := by
  have h0 : 0 ≤ Real.arctan s := Real.arctan_nonneg.2 hs
  have hd : ∀ u ∈ Ioc 0 s, HasDerivWithinAt Real.arctan ((1 + u ^ 2)⁻¹) (Ioc 0 s) u := fun u _ => by
    simpa only [one_div] using (Real.hasDerivAt_arctan u).hasDerivWithinAt
  have hinj : InjOn Real.arctan (Ioc 0 s) := Real.arctan_injective.injOn
  have ha : ∀ u : ℝ, |(1 + u ^ 2)⁻¹| = (1 + u ^ 2)⁻¹ := fun u => abs_of_nonneg (by positivity)
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hd hinj G
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hd hinj G
  simp only [ha, smul_eq_mul, image_arctan_Ioc] at h1 h2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hs, intervalIntegral.integral_of_le h0,
    intervalIntegral.integral_of_le hs]
  exact ⟨h1, h2⟩

/-- **The substitution `s = tan t` in the bound for the means of `|∇Rm|`.** -/
theorem integral_comp_arctan_le {F : ℝ → ℝ} {q s C : ℝ} (hF : ∀ t, 0 ≤ F t) (hs : 0 < s)
    (hq : 1 + s ^ 2 ≤ q) (hC : 0 ≤ C) (hi : IntervalIntegrable F volume 0 (Real.arctan s))
    (h : ∫ t in (0 : ℝ)..Real.arctan s, (Real.arctan s ^ 3 - t ^ 3) * F t ≤
      3 / 4 * Real.arctan s ^ 4 * C) :
    IntervalIntegrable (fun u => (1 + u ^ 2)⁻¹ * F (Real.arctan u)) volume 0 s ∧
      ∫ u in (0 : ℝ)..s, (s ^ 3 - u ^ 3) * ((1 + u ^ 2)⁻¹ * F (Real.arctan u)) ≤
        3 / 4 * s ^ 4 * (q ^ 3 * C) := by
  have h1 := (intervalIntegral_comp_arctan F hs.le).1.1 hi
  refine ⟨h1, ?_⟩
  rw [(intervalIntegral_comp_arctan (fun t => (Real.arctan s ^ 3 - t ^ 3) * F t) hs.le).2] at h
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  have h2 : IntervalIntegrable (fun u => (s ^ 3 - u ^ 3) * ((1 + u ^ 2)⁻¹ * F (Real.arctan u)))
      volume 0 s := h1.continuousOn_mul (by fun_prop)
  have h3 : IntervalIntegrable (fun u => (1 + u ^ 2)⁻¹ *
      ((Real.arctan s ^ 3 - Real.arctan u ^ 3) * F (Real.arctan u))) volume 0 s := by
    have h4 : Continuous fun u => Real.arctan s ^ 3 - Real.arctan u ^ 3 :=
      continuous_const.sub (Real.continuous_arctan.pow 3)
    refine (h1.continuousOn_mul h4.continuousOn).congr fun u _ => ?_
    ring
  calc _ ≤ ∫ u in (0 : ℝ)..s, q ^ 3 * ((1 + u ^ 2)⁻¹ *
        ((Real.arctan s ^ 3 - Real.arctan u ^ 3) * F (Real.arctan u))) := by
        refine intervalIntegral.integral_mono_on hs.le h2 (h3.const_mul _) fun u hu => ?_
        have h5 := cube_sub_cube_le hu.1 hu.2 hq
        have h6 : 0 ≤ (1 + u ^ 2)⁻¹ * F (Real.arctan u) := mul_nonneg (by positivity) (hF _)
        have h7 := mul_le_mul_of_nonneg_right h5 h6
        linarith
    _ ≤ q ^ 3 * (3 / 4 * Real.arctan s ^ 4 * C) := by
        rw [intervalIntegral.integral_const_mul]
        gcongr
    _ ≤ q ^ 3 * (3 / 4 * s ^ 4 * C) := by
        have h8 := arctan_le_self hs
        have h9 : 0 ≤ Real.arctan s := Real.arctan_nonneg.2 hs.le
        gcongr
    _ = _ := by ring

end RicciFlat
