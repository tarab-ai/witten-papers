/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanWalls.DomainWall.Monotone
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lemma 3.4: the increments of `g_R` in `h`

Context: pure mathematics (an elliptic equation of Monge-Ampere type, maximum principles).
Paper: `papers/domain-wall/domain-wall.tex`, Lemma 3.4 (label `l4`). The proof is the one of the paper:
for `h ≤ h* = a ln q*` the bound of Lemma 3.2 is integrated, for `h > h*` the function `g_R` is
compared with `c + b`, `b = -ρ - q`, `ρ = √((x - x₀)² + q²)`, `q = e^{h/a}`.

* `opE_of_partials`, `elliptic_of_partials`: the operator `E` and the condition `a I + D² g > 0`
  for a function given by its partial derivatives.
* `barrier_pos`, `barr_subsolution`: `E[c + b] > 0` for `q ≥ max (2, 40/a, 3a)`.
* `lemma_3_4`: the lemma.
-/

open Filter Set Metric
open scoped Topology

namespace DomainWall

variable {a R : ℝ} {g : Plane → ℝ} {z : Plane}

/-! ### Functions given by their partial derivatives -/

/-- The covector `p dx + q dh`. -/
noncomputable def cov (p q : ℝ) : Plane →L[ℝ] ℝ :=
  p • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ) + q • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)

@[simp] theorem cov_apply (p q : ℝ) (w : Plane) : cov p q w = p * w 0 + q * w 1 := by
  simp [cov]

theorem hasFDerivAt_x (z : Plane) : HasFDerivAt (fun z : Plane => z 0) (cov 1 0) z :=
  ((EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).hasFDerivAt (x := z)).congr_fderiv (by ext w; simp)

theorem hasFDerivAt_h {φ : ℝ → ℝ} {φ' : ℝ} (h : HasDerivAt φ φ' (z 1)) :
    HasFDerivAt (fun z : Plane => φ (z 1)) (cov 0 φ') z :=
  (h.comp_hasFDerivAt z (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).hasFDerivAt).congr_fderiv
    (by ext w; simp)

section partials

variable {g gx gh : Plane → ℝ} {gxx gxh ghx ghh : ℝ}

theorem fderiv_fderiv_of_partials (h : ∀ y, HasFDerivAt g (cov (gx y) (gh y)) y)
    (hx : HasFDerivAt gx (cov gxx gxh) z) (hh : HasFDerivAt gh (cov ghx ghh) z) (v w : Plane) :
    fderiv ℝ (fderiv ℝ g) z v w =
      (gxx * v 0 + gxh * v 1) * w 0 + (ghx * v 0 + ghh * v 1) * w 1 := by
  rw [funext fun y => (h y).fderiv]
  have h1 := (hx.smul_const (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)).add
    (hh.smul_const (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ))
  have h2 : fderiv ℝ (fun y => cov (gx y) (gh y)) z = _ := h1.fderiv
  rw [h2]
  simp

/-- The operator `E` in partial derivatives. -/
theorem opE_of_partials (a : ℝ) (h : ∀ y, HasFDerivAt g (cov (gx y) (gh y)) y)
    (hx : HasFDerivAt gx (cov gxx gxh) z) (hh : HasFDerivAt gh (cov ghx ghh) z) :
    opE a g z = a * (gxx + ghh) + (gxx * ghh - ghx * gxh) - 2 * √(gx z ^ 2 + gh z ^ 2) := by
  simp [opE, d1, d2, fderiv_fderiv_of_partials h hx hh, (h z).fderiv]

/-- `a I + D² g > 0` from `a + g_xx > 0` and the determinant. -/
theorem elliptic_of_partials (h : ∀ y, HasFDerivAt g (cov (gx y) (gh y)) y)
    (hx : HasFDerivAt gx (cov gxx gxh) z) (hh : HasFDerivAt gh (cov gxh ghh) z)
    (h1 : 0 < a + gxx) (h2 : 0 < (a + gxx) * (a + ghh) - gxh ^ 2) : Elliptic a g z := by
  intro w hw
  rw [fderiv_fderiv_of_partials h hx hh, norm_sq_eq]
  refine (mul_pos_iff_of_pos_left h1).1 ?_
  have h3 : (a + gxx) * (a * (w 0 ^ 2 + w 1 ^ 2) +
      ((gxx * w 0 + gxh * w 1) * w 0 + (gxh * w 0 + ghh * w 1) * w 1)) =
      ((a + gxx) * w 0 + gxh * w 1) ^ 2 + ((a + gxx) * (a + ghh) - gxh ^ 2) * w 1 ^ 2 := by ring
  rw [h3]
  rcases eq_or_ne (w 1) 0 with h4 | h4
  · have h5 : w 0 ≠ 0 := fun h5 => hw (by ext i; fin_cases i <;> simp [h4, h5])
    rw [h4]
    have h6 : (a + gxx) * w 0 ≠ 0 := mul_ne_zero h1.ne' h5
    have : 0 < ((a + gxx) * w 0) ^ 2 := by positivity
    simpa using this
  · have h5 : 0 < ((a + gxx) * (a + ghh) - gxh ^ 2) * w 1 ^ 2 := mul_pos h2 (by positivity)
    nlinarith [sq_nonneg ((a + gxx) * w 0 + gxh * w 1)]

end partials

/-! ### The barrier -/

/-- `q = e^{h/a}`. -/
noncomputable def qq (a h : ℝ) : ℝ := Real.exp (h / a)

theorem qq_pos (a h : ℝ) : 0 < qq a h := Real.exp_pos _

theorem pp_eq (a h : ℝ) : pp a h = qq a h ^ 2 := by
  rw [pp, qq, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem uu_eq (a h : ℝ) : uu a h = (qq a h ^ 2)⁻¹ := by
  rw [← pp_eq]
  exact eq_inv_of_mul_eq_one_right (pp_mul_uu a h)

theorem hasDerivAt_qq (a h : ℝ) : HasDerivAt (qq a) (1 / a * qq a h) h := by
  have h1 : HasDerivAt (fun h : ℝ => h / a) (1 / a) h := (hasDerivAt_id h).div_const a
  exact ((Real.hasDerivAt_exp _).comp h h1).congr_deriv (mul_comm _ _)

/-- `ρ = √((x - x₀)² + e^{2h/a})`. -/
noncomputable def rho (a x₀ : ℝ) (z : Plane) : ℝ := √((z 0 - x₀) ^ 2 + pp a (z 1))

theorem rho_sq (a x₀ : ℝ) (z : Plane) : rho a x₀ z ^ 2 = (z 0 - x₀) ^ 2 + pp a (z 1) :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (pp_pos _ _).le)

theorem rho_pos (a x₀ : ℝ) (z : Plane) : 0 < rho a x₀ z :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pp_pos _ _))

/-- `c + b + K` with the barrier `b = -ρ - q`. -/
noncomputable def barr (a x₀ K : ℝ) (z : Plane) : ℝ :=
  cc a (z 1) - rho a x₀ z - qq a (z 1) + K

theorem hasFDerivAt_rho (a x₀ : ℝ) (z : Plane) :
    HasFDerivAt (rho a x₀) (cov ((z 0 - x₀) * (rho a x₀ z)⁻¹)
      (1 / a * pp a (z 1) * (rho a x₀ z)⁻¹)) z := by
  have h1 : HasFDerivAt (fun z : Plane => (z 0 - x₀) ^ 2 + pp a (z 1))
      (cov (2 * (z 0 - x₀)) (2 / a * pp a (z 1))) z := by
    refine ((((hasFDerivAt_x z).sub_const x₀).pow 2).add
      (hasFDerivAt_h (hasDerivAt_pp a (z 1)))).congr_fderiv ?_
    ext w
    simp
  have h2 := h1.sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _) (pp_pos _ _)).ne'
  refine h2.congr_fderiv ?_
  have h3 := (rho_pos a x₀ z).ne'
  ext w
  simp only [smul_apply, cov_apply, smul_eq_mul]
  change 1 / (2 * rho a x₀ z) * _ = _
  field_simp

theorem hasFDerivAt_rho_inv (a x₀ : ℝ) (z : Plane) :
    HasFDerivAt (fun z => (rho a x₀ z)⁻¹) (cov (-((z 0 - x₀) * (rho a x₀ z)⁻¹ ^ 3))
      (-(1 / a * pp a (z 1) * (rho a x₀ z)⁻¹ ^ 3))) z := by
  have h3 := (rho_pos a x₀ z).ne'
  refine ((hasDerivAt_inv h3).comp_hasFDerivAt z (hasFDerivAt_rho a x₀ z)).congr_fderiv ?_
  ext w
  simp only [smul_apply, cov_apply, smul_eq_mul]
  field_simp
  ring

theorem hasFDerivAt_barr (ha : 0 < a) (x₀ K : ℝ) (z : Plane) :
    HasFDerivAt (barr a x₀ K) (cov (-((z 0 - x₀) * (rho a x₀ z)⁻¹))
      (Real.sinh (2 * z 1 / a) - 1 / a * pp a (z 1) * (rho a x₀ z)⁻¹ - 1 / a * qq a (z 1))) z := by
  refine ((((hasFDerivAt_h (hasDerivAt_cc ha.ne' (z 1))).sub (hasFDerivAt_rho a x₀ z)).sub
    (hasFDerivAt_h (hasDerivAt_qq a (z 1)))).add_const K).congr_fderiv ?_
  ext w
  simp
  ring

theorem hasFDerivAt_barr_x (a x₀ : ℝ) (z : Plane) :
    HasFDerivAt (fun z => -((z 0 - x₀) * (rho a x₀ z)⁻¹))
      (cov (-(rho a x₀ z)⁻¹ + (z 0 - x₀) ^ 2 * (rho a x₀ z)⁻¹ ^ 3)
        ((z 0 - x₀) * (1 / a * pp a (z 1)) * (rho a x₀ z)⁻¹ ^ 3)) z := by
  refine (((hasFDerivAt_x z).sub_const x₀).mul (hasFDerivAt_rho_inv a x₀ z)).neg.congr_fderiv ?_
  ext w
  simp
  ring

theorem hasFDerivAt_barr_h (a x₀ : ℝ) (z : Plane) :
    HasFDerivAt (fun z : Plane => Real.sinh (2 * z 1 / a) - 1 / a * pp a (z 1) * (rho a x₀ z)⁻¹ -
        1 / a * qq a (z 1))
      (cov ((z 0 - x₀) * (1 / a * pp a (z 1)) * (rho a x₀ z)⁻¹ ^ 3)
        (2 / a * Real.cosh (2 * z 1 / a) - 2 / a ^ 2 * pp a (z 1) * (rho a x₀ z)⁻¹ +
          1 / a ^ 2 * pp a (z 1) ^ 2 * (rho a x₀ z)⁻¹ ^ 3 - 1 / a ^ 2 * qq a (z 1))) z := by
  refine (((hasFDerivAt_h (hasDerivAt_sinh_div a (z 1))).sub
    (((hasFDerivAt_h (hasDerivAt_pp a (z 1))).const_mul (1 / a)).mul
      (hasFDerivAt_rho_inv a x₀ z))).sub
    ((hasFDerivAt_h (hasDerivAt_qq a (z 1))).const_mul (1 / a))).congr_fderiv ?_
  ext w
  simp
  ring

theorem contDiff_barr (a x₀ K : ℝ) : ContDiff ℝ 2 (barr a x₀ K) := by
  have hp (i : Fin 2) : ContDiff ℝ 2 (fun y : Plane => y i) :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 2 (cc a) := by
    unfold cc
    exact contDiff_const.mul (Real.contDiff_cosh.comp (by fun_prop))
  have h2 : ContDiff ℝ 2 (qq a) := by
    unfold qq
    fun_prop
  have h3 : ContDiff ℝ 2 (rho a x₀) :=
    (((hp 0).sub contDiff_const).pow 2 |>.add ((contDiff_pp a).comp (hp 1))).sqrt fun z =>
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (pp_pos _ _)).ne'
  exact (((h1.comp (hp 1)).sub h3).sub (h2.comp (hp 1))).add contDiff_const

/-- The number `m = c' + b_h` is at least `0.4 q²`. -/
theorem barrier_m {q t : ℝ} (ha : 0 < a) (hq : 2 ≤ q) (hq1 : 40 ≤ a * q) (ht : t ≤ 1) :
    0.4 * q ^ 2 ≤ (q ^ 2 - (q ^ 2)⁻¹) / 2 - q / a * (1 + t) := by
  have hq0 : 0 < q := by linarith
  have h1 : (q ^ 2)⁻¹ ≤ q ^ 2 / 16 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have : (16 : ℝ) ≤ q ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ q ^ 4 := by gcongr
    nlinarith
  have h2 : q / a ≤ q ^ 2 / 40 := by
    rw [div_le_iff₀ ha]
    nlinarith
  have h3 : q / a * (1 + t) ≤ q / a * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : 0 < q ^ 2 := by positivity
  linarith

/-- The value of `E[c + b]` is positive for `q ≥ max (2, 40/a, 3a)`; here `t = q / ρ`. -/
theorem barrier_pos {q t : ℝ} (ha : 0 < a) (hq : 2 ≤ q) (hq1 : 40 ≤ a * q) (hq2 : 3 * a ≤ q)
    (ht0 : 0 < t) (ht : t ≤ 1) :
    0 < a * (-(t ^ 3 / q) + ((q ^ 2 + (q ^ 2)⁻¹) / a - q / a ^ 2 * (1 + 2 * t - t ^ 3))) +
      (-(t ^ 3 / q) * ((q ^ 2 + (q ^ 2)⁻¹) / a - q / a ^ 2 * (1 + 2 * t - t ^ 3)) -
        t ^ 4 * (1 - t ^ 2) / a ^ 2) -
      2 * √(1 - t ^ 2 + ((q ^ 2 - (q ^ 2)⁻¹) / 2 - q / a * (1 + t)) ^ 2) := by
  have hq0 : 0 < q := by linarith
  set m := (q ^ 2 - (q ^ 2)⁻¹) / 2 - q / a * (1 + t) with hm
  have hm1 : 0.4 * q ^ 2 ≤ m := barrier_m ha hq hq1 ht
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm1
  have h1 : √(1 - t ^ 2 + m ^ 2) ≤ m + 1.25 / q ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 : 1 ≤ 2 * m * (1.25 / q ^ 2) := by
      have h3 := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ 2 * (1.25 / q ^ 2))
      have h4 : 0.4 * q ^ 2 * (2 * (1.25 / q ^ 2)) = 1 := by
        field_simp
        norm_num
      linarith
    nlinarith [sq_nonneg (1.25 / q ^ 2), sq_nonneg t]
  have h2 : a * (-(t ^ 3 / q) + ((q ^ 2 + (q ^ 2)⁻¹) / a - q / a ^ 2 * (1 + 2 * t - t ^ 3))) +
      (-(t ^ 3 / q) * ((q ^ 2 + (q ^ 2)⁻¹) / a - q / a ^ 2 * (1 + 2 * t - t ^ 3)) -
        t ^ 4 * (1 - t ^ 2) / a ^ 2) - 2 * m =
      q / a + 2 / q ^ 2 + (t ^ 3 + t ^ 4) / a ^ 2 - a * t ^ 3 / q - t ^ 3 / (a * q ^ 3) := by
    rw [hm]
    field_simp
    ring
  have h3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0.le ht
  have h4 : a * t ^ 3 / q ≤ q / a * (1 / 9) := by
    rw [div_le_iff₀ hq0]
    have h5 : a * a * 9 ≤ q * q := by nlinarith
    have h6 : q / a * (1 / 9) * q = q * q / (9 * a) := by
      field_simp
    rw [h6, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 9 * (a * a))]
  have h5 : t ^ 3 / (a * q ^ 3) ≤ q / a * (1 / 16) := by
    rw [div_le_iff₀ (by positivity)]
    have h6 : q / a * (1 / 16) * (a * q ^ 3) = q ^ 4 / 16 := by
      field_simp
    have h7 : (16 : ℝ) ≤ q ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ q ^ 4 := by gcongr
    rw [h6]
    linarith
  have h6 : 0.5 / q ^ 2 ≤ q / a * (1 / 24) := by
    rw [div_le_iff₀ (by positivity)]
    have h7 : q / a * (1 / 24) * q ^ 2 = q ^ 3 / (24 * a) := by
      field_simp
    rw [h7, le_div_iff₀ (by positivity)]
    have h8 : q * 4 ≤ q ^ 3 := by nlinarith
    linarith
  have h7 : 0 ≤ (t ^ 3 + t ^ 4) / a ^ 2 := by positivity
  have h8 : 0 < q / a := by positivity
  have h9 : 2 / q ^ 2 - 2 * (1.25 / q ^ 2) = -(0.5 / q ^ 2) := by ring
  linarith

/-- The barrier is a strict subsolution, and it is elliptic, for `q ≥ max (2, 40/a, 3a)`. -/
theorem barr_subsolution (ha : 0 < a) (x₀ K : ℝ) (hq : 2 ≤ qq a (z 1))
    (hq1 : 40 ≤ a * qq a (z 1)) (hq2 : 3 * a ≤ qq a (z 1)) :
    0 < opE a (barr a x₀ K) z ∧ Elliptic a (barr a x₀ K) z := by
  have hq0 := qq_pos a (z 1)
  have hr := rho_pos a x₀ z
  have hr2 := rho_sq a x₀ z
  have hco := two_mul_cosh a (z 1)
  have hsi : Real.sinh (2 * z 1 / a) = (pp a (z 1) - uu a (z 1)) / 2 := Real.sinh_eq _
  rw [pp_eq, uu_eq] at hco hsi
  rw [pp_eq] at hr2
  have h1 := opE_of_partials a (hasFDerivAt_barr ha x₀ K) (hasFDerivAt_barr_x a x₀ z)
    (hasFDerivAt_barr_h a x₀ z)
  have h2 := elliptic_of_partials (a := a) (hasFDerivAt_barr ha x₀ K) (hasFDerivAt_barr_x a x₀ z)
    (hasFDerivAt_barr_h a x₀ z)
  simp only [pp_eq] at h1 h2
  set q := qq a (z 1)
  set r := rho a x₀ z
  set X := z 0 - x₀
  set t := q / r with ht
  have hqr : q ≤ r := le_of_sq_le_sq (by rw [hr2]; nlinarith [sq_nonneg X]) hr.le
  have ht0 : 0 < t := div_pos hq0 hr
  have ht1 : t ≤ 1 := (div_le_one hr).2 hqr
  have key := barrier_pos ha hq hq1 hq2 ht0 ht1
  have hX : X ^ 2 = r ^ 2 - q ^ 2 := by rw [hr2]; ring
  have hrt : r⁻¹ = t / q := by
    rw [ht]
    field_simp
  -- the partial derivatives in terms of `t`
  have e1 : (-(X * r⁻¹)) ^ 2 = 1 - t ^ 2 := by
    rw [neg_sq, mul_pow, hX, ht]
    field_simp
  have e2 : -r⁻¹ + X ^ 2 * r⁻¹ ^ 3 = -(t ^ 3 / q) := by
    rw [hX, ht]
    field_simp
    ring
  have e3 : Real.sinh (2 * z 1 / a) - 1 / a * q ^ 2 * r⁻¹ - 1 / a * q =
      (q ^ 2 - (q ^ 2)⁻¹) / 2 - q / a * (1 + t) := by
    rw [hsi, hrt]
    field_simp
    ring
  have e4 : 2 / a * Real.cosh (2 * z 1 / a) - 2 / a ^ 2 * q ^ 2 * r⁻¹ +
      1 / a ^ 2 * (q ^ 2) ^ 2 * r⁻¹ ^ 3 - 1 / a ^ 2 * q =
      (q ^ 2 + (q ^ 2)⁻¹) / a - q / a ^ 2 * (1 + 2 * t - t ^ 3) := by
    rw [div_mul_eq_mul_div, hco, hrt]
    field_simp
    ring
  have e5 : (X * (1 / a * q ^ 2) * r⁻¹ ^ 3) ^ 2 = t ^ 4 * (1 - t ^ 2) / a ^ 2 := by
    rw [mul_pow, mul_pow, hX, ht]
    field_simp
  rw [e2, e3, e4, e1, ← pow_two, e5] at h1
  rw [e2, e4, e5] at h2
  rw [← h1] at key
  refine ⟨key, h2 ?_ ?_⟩
  · have h3 : t ^ 3 / q ≤ a / 40 := by
      rw [div_le_iff₀ hq0]
      have := pow_le_one₀ (n := 3) ht0.le ht1
      linarith
    linarith
  · have h3 := Real.sqrt_nonneg (1 - t ^ 2 + ((q ^ 2 - (q ^ 2)⁻¹) / 2 - q / a * (1 + t)) ^ 2)
    nlinarith [sq_nonneg a]

/-! ### Lemma 3.4 -/

theorem IsApprox.hasDerivAt_vertical (hg : IsApprox a R g) {x t : ℝ}
    (hz : (!₂[x, t] : Plane) ∈ dom a R) :
    HasDerivAt (fun t : ℝ => g !₂[x, t]) (d1 1 g !₂[x, t]) t := by
  have h1 := hasDerivAt_curve (hasDerivAt_const t x)
  have h2 : (!₂[(0 : ℝ), 1] : Plane) = EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  rw [h2] at h1
  exact (hg.differentiableAt hz).hasFDerivAt.comp_hasDerivAt t h1

theorem mem_dom_of_abs_le (ha : 0 < a) {x s t : ℝ} (h : |s| ≤ |t|)
    (hz : (!₂[x, t] : Plane) ∈ dom a R) : (!₂[x, s] : Plane) ∈ dom a R := by
  have h1 : x ^ 2 + 2 * Real.cosh (2 * t / a) < R ^ 2 := hz
  have h2 := cosh_le_cosh_div ha h
  change x ^ 2 + 2 * Real.cosh (2 * s / a) < R ^ 2
  linarith

/-- `∂_h f ≥ -P/2`, integrated: `f = g - c`. -/
theorem IsApprox.vertical_lower (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R) {x h : ℝ}
    (hh : 0 ≤ h) (hz : (!₂[x, h] : Plane) ∈ dom a R) :
    g !₂[x, 0] - cc a 0 + a / 4 ≤ g !₂[x, h] - cc a h + a / 4 * pp a h := by
  have hmem {t : ℝ} (ht : t ∈ Icc 0 h) : (!₂[x, t] : Plane) ∈ dom a R :=
    mem_dom_of_abs_le ha (by rw [abs_of_nonneg ht.1, abs_of_nonneg hh]; exact ht.2) hz
  have hd {t : ℝ} (ht : t ∈ Icc 0 h) := ((hg.hasDerivAt_vertical (hmem ht)).sub
    (hasDerivAt_cc ha.ne' t)).add ((hasDerivAt_pp a t).const_mul (a / 4))
  have h1 : MonotoneOn (fun t => g !₂[x, t] - cc a t + a / 4 * pp a t) (Icc 0 h) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 h)
      (fun t ht => (hd ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    have h2 := (lemma_3_2 ha hR hg (hmem (interior_subset ht))).2.2.2.1
    change -(uu a t / 2) < _ at h2
    have h3 : Real.sinh (2 * t / a) = (pp a t - uu a t) / 2 := Real.sinh_eq _
    have h4 : a / 4 * (2 / a * pp a t) = pp a t / 2 := by
      field_simp
      ring
    rw [h3, h4]
    linarith
  have h2 := h1 ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh
  have h3 : pp a 0 = 1 := by simp [pp]
  simp only [h3, mul_one] at h2
  exact h2

/-- `∂_h f ≤ 1/(2P)`, integrated. -/
theorem IsApprox.vertical_upper (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R) {x h : ℝ}
    (hh : 0 ≤ h) (hz : (!₂[x, h] : Plane) ∈ dom a R) :
    g !₂[x, h] - cc a h + a / 4 * uu a h ≤ g !₂[x, 0] - cc a 0 + a / 4 := by
  have hmem {t : ℝ} (ht : t ∈ Icc 0 h) : (!₂[x, t] : Plane) ∈ dom a R :=
    mem_dom_of_abs_le ha (by rw [abs_of_nonneg ht.1, abs_of_nonneg hh]; exact ht.2) hz
  have hd {t : ℝ} (ht : t ∈ Icc 0 h) := ((hg.hasDerivAt_vertical (hmem ht)).sub
    (hasDerivAt_cc ha.ne' t)).add ((hasDerivAt_uu a t).const_mul (a / 4))
  have h1 : AntitoneOn (fun t => g !₂[x, t] - cc a t + a / 4 * uu a t) (Icc 0 h) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 h)
      (fun t ht => (hd ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    have h2 := (lemma_3_2 ha hR hg (hmem (interior_subset ht))).2.2.2.2
    change _ < pp a t / 2 at h2
    have h3 : Real.sinh (2 * t / a) = (pp a t - uu a t) / 2 := Real.sinh_eq _
    have h4 : a / 4 * (-(2 / a) * uu a t) = -(uu a t / 2) := by
      field_simp
      ring
    rw [h3, h4]
    linarith
  have h2 := h1 ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh
  have h3 : uu a 0 = 1 := by simp [uu]
  simp only [h3, mul_one] at h2
  exact h2

/-- `|g_x| < 1` on the axis, integrated. -/
theorem IsApprox.axis_le (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R) {x y : ℝ}
    (hx : (!₂[x, 0] : Plane) ∈ dom a R) (hy : (!₂[y, 0] : Plane) ∈ dom a R) :
    |g !₂[y, 0] - g !₂[x, 0]| ≤ |y - x| := by
  have hmem {t : ℝ} (ht : t ∈ uIcc x y) : (!₂[t, 0] : Plane) ∈ dom a R := by
    have h1 : x ^ 2 + 2 * Real.cosh (2 * 0 / a) < R ^ 2 := hx
    have h2 : y ^ 2 + 2 * Real.cosh (2 * 0 / a) < R ^ 2 := hy
    change t ^ 2 + 2 * Real.cosh (2 * 0 / a) < R ^ 2
    have h3 : t ^ 2 ≤ max (x ^ 2) (y ^ 2) := by
      rw [mem_uIcc] at ht
      rcases ht with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rcases le_total 0 t with h6 | h6
      · exact le_max_of_le_right (by nlinarith)
      · exact le_max_of_le_left (by nlinarith)
      · exact le_max_of_le_left (by nlinarith)
      · exact le_max_of_le_right (by nlinarith)
    rcases le_total (x ^ 2) (y ^ 2) with h4 | h4
    · rw [max_eq_right h4] at h3
      linarith
    · rw [max_eq_left h4] at h3
      linarith
  have h1 := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (f := fun t : ℝ => g !₂[t, 0]) (fun t ht => (hg.hasDerivAt_axis (hmem ht)).hasDerivWithinAt)
    (fun t ht => (lemma_3_2 ha hR hg (hmem ht)).2.2.1.le) left_mem_uIcc right_mem_uIcc
  rwa [one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h1

/-- The comparison with the barrier for `h > h* = a ln q*`. -/
private theorem IsApprox.barrier_le (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R) {qs x₀ : ℝ}
    (hq : 2 ≤ qs) (hq1 : 40 ≤ a * qs) (hq2 : 3 * a ≤ qs)
    (hx₀ : (!₂[x₀, 0] : Plane) ∈ dom a R) (hz : z ∈ dom a R) (hqz : qs < qq a (z 1)) :
    barr a x₀ (g !₂[x₀, 0] - cc a 0 - a / 4 * qs ^ 2) z ≤ g z := by
  set K := g !₂[x₀, 0] - cc a 0 - a / 4 * qs ^ 2 with hK
  have hqs : 0 < qs := by linarith
  have hR0 : 0 < R := (Real.sqrt_nonneg _).trans_lt hR
  have hqc : Continuous fun z : Plane => qq a (z 1) := by
    unfold qq
    exact Real.continuous_exp.comp ((continuous_coord 1).div_const a)
  set Ω : Set Plane := dom a R ∩ {z | qs < qq a (z 1)}
  have hΩ : IsOpen Ω := isOpen_dom.inter (isOpen_lt continuous_const hqc)
  have hΩD : Ω ⊆ dom a R := inter_subset_left
  have hΩc : closure Ω ⊆ closure (dom a R) ∩ {z | qs ≤ qq a (z 1)} :=
    closure_minimal (fun y hy => ⟨subset_closure hy.1, (show qs < qq a (y 1) from hy.2).le⟩)
      (isClosed_closure.inter (isClosed_le continuous_const hqc))
  have hsub {y : Plane} (hy : y ∈ Ω) := barr_subsolution (z := y) ha x₀ K
    (hq.trans (le_of_lt hy.2)) (hq1.trans (mul_le_mul_of_nonneg_left (le_of_lt hy.2) ha.le))
    (hq2.trans (le_of_lt hy.2))
  refine comparison hΩ ((isBounded_dom ha hR).subset hΩD) (u := barr a x₀ K) (v := g) (a := a)
    (contDiff_barr a x₀ K).contDiffOn (contDiff_barr a x₀ K).continuous.continuousOn
    (hg.contDiffOn.mono hΩD) (hg.continuousOn.mono (closure_mono hΩD))
    (fun y hy => (hsub hy).2) (fun y hy => hg.elliptic y (hΩD hy))
    (fun y hy => by rw [hg.eq y (hΩD hy)]; exact (hsub hy).1.le) (fun y hy => ?_) z
    (subset_closure ⟨hz, hqz⟩)
  obtain ⟨hyD, hyq⟩ := hΩc (frontier_subset_closure hy)
  have hyq' : qs ≤ qq a (y 1) := hyq
  rw [hΩ.frontier_eq] at hy
  have hr := rho_pos a x₀ y
  have hr2 := rho_sq a x₀ y
  rw [pp_eq] at hr2
  have hrX : |y 0 - x₀| ≤ rho a x₀ y :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (qq a (y 1))]) hr.le
  have hy1 : 0 ≤ y 1 := by
    by_contra! h1
    have h2 : qq a (y 1) < 1 := by
      rw [qq, ← Real.exp_zero]
      exact Real.exp_lt_exp.2 (div_neg_of_neg_of_pos h1 ha)
    linarith
  have hyy : (!₂[y 0, y 1] : Plane) = y := by ext i; fin_cases i <;> rfl
  rw [barr, hK]
  by_cases hyd : y ∈ dom a R
  · -- the line `h = h*`
    have h1 : qq a (y 1) = qs := le_antisymm (not_lt.1 fun h => hy.2 ⟨hyd, h⟩) hyq'
    have h2 := hg.vertical_lower ha hR hy1 (by rwa [hyy])
    have h3 : (!₂[y 0, 0] : Plane) ∈ dom a R :=
      mem_dom_of_abs_le ha (t := y 1) (by simp) (by rwa [hyy])
    have h4 := (abs_le.1 (hg.axis_le ha hR hx₀ h3)).1
    rw [hyy, pp_eq, h1] at h2
    rw [h1]
    linarith
  · -- the boundary of `D_R`
    have h1 : y ∈ frontier (dom a R) := by
      rw [isOpen_dom.frontier_eq]
      exact ⟨hyD, hyd⟩
    have h2 := (hg.bounds _ (subset_closure hx₀)).2
    change _ ≤ cc a 0 - |x₀| at h2
    have h3 := (mem_frontier_dom ha hR).1 h1
    rw [two_mul_cosh, pp_eq, uu_eq] at h3
    rw [hg.boundary y h1]
    set q := qq a (y 1)
    set r := rho a x₀ y
    have hq0 : 2 ≤ q := hq.trans hyq'
    have h4 : (q ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have h5 : R ≤ |x₀| + r + q := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h6 : |y 0| ≤ |x₀| + |y 0 - x₀| := by
        calc |y 0| = |x₀ + (y 0 - x₀)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have h7 : y 0 ^ 2 ≤ (|x₀| + |y 0 - x₀|) ^ 2 := by
        rw [← sq_abs (y 0)]
        gcongr
      have h8 : |x₀| * |y 0 - x₀| ≤ |x₀| * r := mul_le_mul_of_nonneg_left hrX (abs_nonneg _)
      have h9 : r ^ 2 = |y 0 - x₀| ^ 2 + q ^ 2 := by rw [sq_abs, hr2]
      have h10 : 0 ≤ (|x₀| + r) * q := by positivity
      nlinarith
    have h6 : 0 ≤ a / 4 * qs ^ 2 := by positivity
    linarith

/-- **Lemma 3.4** (increments), with `f = g - c`, `q* = max (2, 40/a, 3a)`, `C* = (a/4) q*²`. -/
theorem lemma_3_4 (ha : 0 < a) (hR : √2 < R) (hg : IsApprox a R g) {z : Plane}
    (hz : z ∈ dom a R) :
    -(a / 4 * (max 2 (max (40 / a) (3 * a))) ^ 2) - 2 * Real.exp (|z 1| / a) ≤
        (g z - cc a (z 1)) - (g !₂[z 0, 0] - cc a 0) ∧
      (g z - cc a (z 1)) - (g !₂[z 0, 0] - cc a 0) ≤ a / 4 := by
  -- the case `h ≥ 0` is enough
  have hzz : (!₂[z 0, z 1] : Plane) = z := by ext i; fin_cases i <;> rfl
  have h1 : g z = g !₂[z 0, |z 1|] := by
    rw [hg.apply_abs (by rw [hzz]; exact subset_closure hz), hzz]
  rw [h1, ← cc_abs a (z 1)]
  have hh := abs_nonneg (z 1)
  have hzD : (!₂[z 0, |z 1|] : Plane) ∈ dom a R :=
    mem_dom_of_abs_le ha (abs_abs _).le (by rwa [hzz])
  have h0D : (!₂[z 0, 0] : Plane) ∈ dom a R := mem_dom_of_abs_le ha (by simp) hzD
  set h := |z 1|
  set x₀ := z 0
  set qs := max 2 (max (40 / a) (3 * a))
  have hq : 2 ≤ qs := le_max_left _ _
  have hq1 : 40 ≤ a * qs := by
    have h2 : 40 / a ≤ qs := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ ha] at h2
    linarith
  have hq2 : 3 * a ≤ qs := (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · change _ - 2 * qq a h ≤ _
    have h2 := qq_pos a h
    rcases le_or_gt (qq a h) qs with h3 | h3
    · have h4 := hg.vertical_lower ha hR hh hzD
      have h5 : a / 4 * pp a h ≤ a / 4 * qs ^ 2 := by
        rw [pp_eq]
        gcongr
      linarith
    · have h4 := hg.barrier_le ha hR hq hq1 hq2 h0D hzD h3
      have h5 : rho a x₀ !₂[x₀, h] = qq a h := by
        have h6 : rho a x₀ !₂[x₀, h] = √((x₀ - x₀) ^ 2 + pp a h) := rfl
        rw [h6, sub_self, zero_pow two_ne_zero, zero_add, pp_eq, Real.sqrt_sq h2.le]
      have h6 : barr a x₀ (g !₂[x₀, 0] - cc a 0 - a / 4 * qs ^ 2) !₂[x₀, h] =
          cc a h - rho a x₀ !₂[x₀, h] - qq a h + (g !₂[x₀, 0] - cc a 0 - a / 4 * qs ^ 2) := rfl
      rw [h6, h5] at h4
      linarith
  · have h2 := hg.vertical_upper ha hR hh hzD
    have h3 : 0 < a / 4 * uu a h := mul_pos (by positivity) (uu_pos _ _)
    linarith

end DomainWall
