/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.BesselZero
import Geomlib.Analysis.Hypergeometric01
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The radial eigenfunction of the Laplacian and the first zero of its derivative

`radialBessel n` is the radial solution of `ΔF = -F` on `ℝⁿ` with `F(0) = 1`. Its derivative is a
negative multiple of `r^{1-n/2} J_{n/2}(r)`, so the first positive critical point of `F` is
`besselZero n`, the first positive zero of `J_{n/2}`.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace MetricMeasure

/-- The radial solution of `ΔF = -F` on `ℝⁿ` with `F(0) = 1`:
`F(r) = Γ(n/2) (r/2)^{1-n/2} J_{n/2-1}(r) = ∑ (-1)^k (r/2)^{2k} / (k! (n/2)_k)`. -/
def radialBessel (n : ℕ) (r : ℝ) : ℝ :=
  Real.Gamma (n / 2) * (Complex.regularizedHGFun 0 {(n / 2 : ℂ)} (-(r / 2) ^ 2)).re

/-! ### The radial function -/

private theorem gamma_half_pos {n : ℕ} (hn : 0 < n) : 0 < Real.Gamma (n / 2) :=
  Real.Gamma_pos_of_pos (by positivity)

private theorem half_add_two (n : ℕ) : (((n + 2 : ℕ) : ℝ) / 2) = n / 2 + 1 := by
  push_cast
  ring

/-- `F_n(r) = ₀F₁(; n/2; -r²/4)`. -/
theorem radialBessel_eq_hyp {n : ℕ} (hn : 0 < n) (r : ℝ) :
    radialBessel n r = hyp (n / 2) (r ^ 2) := by
  have h := ofReal_hyp (c := n / 2) (by positivity) (r ^ 2)
  rw [← Complex.ofReal_re (hyp _ _), h, Complex.re_ofReal_mul, radialBessel]
  have h1 : ((-r ^ 2 / 4 : ℝ) : ℂ) = -((r : ℂ) / 2) ^ 2 := by push_cast; ring
  rw [h1]
  push_cast
  rfl

theorem radialBessel_zero {n : ℕ} (hn : 0 < n) : radialBessel n 0 = 1 := by
  rw [radialBessel_eq_hyp hn, zero_pow two_ne_zero, hyp_zero]

theorem contDiff_radialBessel (n : ℕ) : ContDiff ℝ ∞ (radialBessel n) := by
  have h6 : ContDiff ℝ ∞ fun x : ℝ =>
      (Complex.regularizedHGFun 0 {(n / 2 : ℂ)} (x : ℂ)).re := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    exact ((Complex.analyticAt_regularizedHGFun_zero (b := {(n / 2 : ℂ)}) (x : ℂ)).contDiffAt
      (n := ∞)).real_of_complex
  have h : radialBessel n = fun r => Real.Gamma (n / 2) *
      (Complex.regularizedHGFun 0 {(n / 2 : ℂ)} ((-(r / 2) ^ 2 : ℝ) : ℂ)).re := by
    funext r
    simp [radialBessel]
  rw [h]
  exact contDiff_const.mul (h6.comp (by fun_prop : ContDiff ℝ ∞ fun r : ℝ => -(r / 2) ^ 2))

/-- `F_n' = -(r/n) F_{n+2}`. -/
theorem hasDerivAt_radialBessel {n : ℕ} (hn : 0 < n) (r : ℝ) :
    HasDerivAt (radialBessel n) (-(r / n) * radialBessel (n + 2) r) r := by
  have h : radialBessel n = fun r => hyp (n / 2) (r ^ 2) := funext (radialBessel_eq_hyp hn)
  have h2 := (hasDerivAt_hyp (c := n / 2) (by positivity) (r ^ 2)).comp r (hasDerivAt_pow 2 r)
  rw [radialBessel_eq_hyp (by lia), half_add_two, h]
  refine h2.congr_deriv ?_
  have hn' : (n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem deriv_radialBessel_eq {n : ℕ} (hn : 0 < n) (r : ℝ) :
    deriv (radialBessel n) r = -(r / n) * radialBessel (n + 2) r :=
  (hasDerivAt_radialBessel hn r).deriv

/-- `F_n = F_{n+2} - r²/(n (n + 2)) F_{n+4}`. -/
theorem radialBessel_eq_sub {n : ℕ} (hn : 0 < n) (r : ℝ) :
    radialBessel n r =
      radialBessel (n + 2) r - r ^ 2 / (n * (n + 2)) * radialBessel (n + 4) r := by
  have h2 : (((n + 4 : ℕ) : ℝ) / 2) = n / 2 + 2 := by push_cast; ring
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [radialBessel_eq_hyp hn, radialBessel_eq_hyp (by lia), radialBessel_eq_hyp (by lia),
    half_add_two, h2, hyp_eq_sub (by positivity)]
  congr 2
  field_simp
  ring

/-- The equation `(r^{n-1} F')' = -r^{n-1} F`. -/
theorem hasDerivAt_radialBessel_flux {n : ℕ} (hn : 0 < n) (r : ℝ) :
    HasDerivAt (fun r => r ^ (n - 1) * deriv (radialBessel n) r)
      (-(r ^ (n - 1) * radialBessel n r)) r := by
  have h : (fun r => r ^ (n - 1) * deriv (radialBessel n) r) =
      fun r => -(1 / n) * (r ^ n * radialBessel (n + 2) r) := by
    funext r
    rw [deriv_radialBessel_eq hn, ← pow_sub_one_mul hn.ne']
    ring
  rw [h]
  refine (((hasDerivAt_pow n r).mul (hasDerivAt_radialBessel (n := n + 2)
    (by lia) r)).const_mul _).congr_deriv ?_
  rw [radialBessel_eq_sub hn, ← pow_sub_one_mul hn.ne' r]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `F'` is a negative multiple of `r^{1-n/2} J_{n/2}(r)`. -/
theorem deriv_radialBessel {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    ((deriv (radialBessel n) r : ℝ) : ℂ) =
      -(Real.Gamma (n / 2) * (r / 2 : ℝ) ^ (1 - n / 2 : ℝ) : ℝ) *
        Complex.besselJ (n / 2) r := by
  have h0 := gamma_half_pos hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h2 : Complex.besselJ (n / 2) r =
      (((r / 2) ^ (n / 2 : ℝ) * (hyp (n / 2 + 1) (r ^ 2) / Real.Gamma (n / 2 + 1)) : ℝ) : ℂ) := by
    have h1 : ((-r ^ 2 / 4 : ℝ) : ℂ) = -((r : ℂ) / 2) ^ 2 := by push_cast; ring
    have h3 := ofReal_hyp (c := n / 2 + 1) (by positivity) (r ^ 2)
    have h4 : (Real.Gamma (n / 2 + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < n / 2 + 1)).ne'
    rw [Complex.ofReal_mul, Complex.ofReal_div, h3, mul_div_cancel_left₀ _ h4,
      Complex.ofReal_cpow (by positivity), Complex.besselJ, h1]
    push_cast
    rfl
  rw [h2, deriv_radialBessel_eq hn, radialBessel_eq_hyp (by lia), half_add_two,
    Real.Gamma_add_one (by positivity), Real.rpow_sub (by positivity), Real.rpow_one]
  have h3 : (r / 2) ^ (n / 2 : ℝ) ≠ 0 := by positivity
  norm_cast
  field_simp

/-- The positive zeros of `J_{n/2}` are the positive zeros of `F_{n+2}`. -/
theorem besselJ_eq_zero_iff {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    Complex.besselJ (n / 2) r = 0 ↔ radialBessel (n + 2) r = 0 := by
  have h := deriv_radialBessel hn hr
  have h1 : (-(Real.Gamma (n / 2) * (r / 2 : ℝ) ^ (1 - n / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have := (mul_pos (gamma_half_pos hn) (Real.rpow_pos_of_pos (half_pos hr) (1 - n / 2 : ℝ))).ne'
    exact_mod_cast neg_ne_zero.2 this
  have h2 : -(r / n) ≠ 0 := neg_ne_zero.2 (by positivity)
  rw [← mul_eq_zero_iff_left h1, ← h, deriv_radialBessel_eq hn]
  norm_cast
  rw [mul_eq_zero_iff_left h2]

theorem besselZero_eq {n : ℕ} (hn : 0 < n) :
    besselZero n = sInf {x : ℝ | 0 < x ∧ radialBessel (n + 2) x = 0} := by
  rw [besselZero]
  congr 1
  ext x
  exact and_congr_right fun hx => besselJ_eq_zero_iff hn hx

/-! ### An inequality of Picone's type -/

section picone

variable {n : ℕ} {h : ℝ → ℝ}

/-- `g(r) = ∫₀^r h(s) s^{n-1} ds`. -/
private def prim (n : ℕ) (h : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, h s * s ^ (n - 1)

private theorem hasDerivAt_prim (hc : Continuous h) (r : ℝ) :
    HasDerivAt (prim n h) (h r * r ^ (n - 1)) r :=
  ((hc.mul (continuous_pow (n - 1))).integral_hasStrictDerivAt 0 r).hasDerivAt

private theorem continuousOn_prim_sq_div (hn : 0 < n) (hc : Continuous h) (R : ℝ) {m : ℕ}
    (hm : m < 2 * n) : ContinuousOn (fun r => prim n h r ^ 2 / r ^ m) (Icc 0 R) := by
  have hg : Continuous (prim n h) :=
    continuous_iff_continuousAt.2 fun r => (hasDerivAt_prim hc r).continuousAt
  intro r hr
  rcases hr.1.eq_or_lt with rfl | h0
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 R) hc.continuousOn
    have h1 : ∀ r ∈ Icc 0 R, prim n h r ^ 2 / r ^ m ≤ C ^ 2 * r ^ (2 * n - m) := by
      intro r hr
      have h2 : |prim n h r| ≤ C * r ^ n := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r)
          (f := fun s => h s * s ^ (n - 1)) (C := C * r ^ (n - 1)) fun s hs => by
            rw [uIoc_of_le hr.1] at hs
            rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hs.1.le _)]
            have h3 := hC s ⟨hs.1.le, hs.2.trans hr.2⟩
            exact mul_le_mul h3 (pow_le_pow_left₀ hs.1.le hs.2 _) (pow_nonneg hs.1.le _)
              ((norm_nonneg _).trans h3)
        rw [sub_zero, abs_of_nonneg hr.1, mul_assoc, pow_sub_one_mul hn.ne'] at this
        exact this
      rcases hr.1.eq_or_lt with rfl | h0
      · simp only [prim, intervalIntegral.integral_same]
        rw [zero_pow two_ne_zero, zero_div]
        positivity
      rw [div_le_iff₀ (pow_pos h0 _), mul_assoc, ← pow_add, Nat.sub_add_cancel hm.le,
        ← sq_abs, mul_comm 2 n, pow_mul, ← mul_pow]
      gcongr
    have h2 : Tendsto (fun r : ℝ => C ^ 2 * r ^ (2 * n - m)) (𝓝[Icc 0 R] 0) (𝓝 0) := by
      have : Continuous fun r : ℝ => C ^ 2 * r ^ (2 * n - m) := by fun_prop
      have h3 := this.continuousWithinAt (s := Icc 0 R) (x := 0)
      rwa [ContinuousWithinAt, zero_pow (by lia), mul_zero] at h3
    have h3 : prim n h 0 ^ 2 / (0 : ℝ) ^ m = 0 := by simp [prim]
    rw [ContinuousWithinAt, h3]
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)
    · filter_upwards [self_mem_nhdsWithin] with r hr using h1 r hr
  · exact (((hg.pow 2).continuousAt).div (continuous_pow m).continuousAt
      (pow_pos h0 _).ne').continuousWithinAt

/-- If `F_{n+2}(k r) > 0` on `[0, R]`, then `k² ∫ g² / r^{n-1} ≤ ∫ g'² / r^{n-1}` for the functions
`g(r) = ∫₀^r h s^{n-1} ds` with `g(R) = 0`. -/
private theorem picone (hn : 0 < n) {k R : ℝ} (hR : 0 < R)
    (hpos : ∀ r ∈ Icc 0 R, 0 < radialBessel (n + 2) (k * r)) (hc : Continuous h)
    (h0 : prim n h R = 0) :
    k ^ 2 * ∫ r in (0 : ℝ)..R, prim n h r ^ 2 / r ^ (n - 1) ≤
      ∫ r in (0 : ℝ)..R, h r ^ 2 * r ^ (n - 1) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let W : ℝ → ℝ := fun r => prim n h r ^ 2 / r ^ n *
    (n * radialBessel n (k * r) / radialBessel (n + 2) (k * r))
  have hF : ∀ m, Continuous fun r => radialBessel m (k * r) := fun m =>
    (contDiff_radialBessel m).continuous.comp (by fun_prop)
  have hW : ContinuousOn W (Icc 0 R) :=
    (continuousOn_prim_sq_div hn hc R (by lia)).mul
      ((continuous_const.mul (hF n)).continuousOn.div (hF (n + 2)).continuousOn
        fun r hr => (hpos r hr).ne')
  have hi1 : ContinuousOn (fun r => prim n h r ^ 2 / r ^ (n - 1)) (Icc 0 R) :=
    continuousOn_prim_sq_div hn hc R (by lia)
  have hi2 : ContinuousOn (fun r => h r ^ 2 * r ^ (n - 1)) (Icc 0 R) := by fun_prop
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := W)
    (g' := fun r => 2 * prim n h r * (h r * r ^ (n - 1)) / r ^ n *
      (n * radialBessel n (k * r) / radialBessel (n + 2) (k * r)) -
      prim n h r ^ 2 * (k ^ 2 / r ^ (n - 1) + r ^ (n - 1) *
        (n * radialBessel n (k * r) / (r ^ n * radialBessel (n + 2) (k * r))) ^ 2))
    (φ := fun r => h r ^ 2 * r ^ (n - 1) - k ^ 2 * (prim n h r ^ 2 / r ^ (n - 1))) hR.le hW
    ?_ ((hi2.sub (continuousOn_const.mul hi1)).integrableOn_Icc) ?_
  · have h1 : W R = 0 := by simp [W, h0]
    have h2 : W 0 = 0 := by simp [W, prim]
    rw [h1, h2, sub_zero, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul] at key
    · linarith
    · exact (hi2.mono (uIcc_of_le hR.le).le).intervalIntegrable
    · exact ((continuousOn_const.mul hi1).mono (uIcc_of_le hR.le).le).intervalIntegrable
  · intro r hr
    refine HasDerivAt.hasDerivWithinAt ?_
    have hr0 : r ≠ 0 := hr.1.ne'
    have hq := (hpos r ⟨hr.1.le, hr.2.le⟩).ne'
    have hk : HasDerivAt (fun r => k * r) k r := by simpa using (hasDerivAt_id r).const_mul k
    have h1 := (hasDerivAt_prim (n := n) hc r).fun_pow 2
    have h2 := (hasDerivAt_radialBessel hn (k * r)).comp r hk
    have h3 := (hasDerivAt_radialBessel (n := n + 2) (by lia) (k * r)).comp r hk
    have h4 := radialBessel_eq_sub hn (k * r)
    refine ((h1.fun_div (hasDerivAt_pow n r) (pow_ne_zero _ hr0)).mul
      ((h2.const_mul (n : ℝ)).fun_div h3 hq)).congr_deriv ?_
    have h5 : -(k * r / ((n + 2 : ℕ) : ℝ)) * radialBessel (n + 2 + 2) (k * r) * k =
        -(n * (radialBessel (n + 2) (k * r) - radialBessel n (k * r)) / r) := by
      rw [h4]
      push_cast
      field_simp
      ring
    simp only [Function.comp_apply]
    rw [h5, ← pow_sub_one_mul hn.ne' r]
    have hp : r ^ (n - 1) ≠ 0 := pow_ne_zero _ hr0
    generalize radialBessel (n + 2) (k * r) = B at *
    generalize radialBessel n (k * r) = A at *
    generalize r ^ (n - 1) = p at *
    generalize prim n h r = G at *
    push_cast
    field_simp
    ring
  · intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have hp : 0 < r ^ (n - 1) := pow_pos hr.1 _
    have hq := (hpos r ⟨hr.1.le, hr.2.le⟩).ne'
    rw [← pow_sub_one_mul hn.ne' r]
    generalize radialBessel (n + 2) (k * r) = B at *
    generalize radialBessel n (k * r) = A at *
    generalize r ^ (n - 1) = p at *
    generalize prim n h r = G at *
    have h1 : 0 ≤ p * (h r - G * (n * A / (p * r * B))) ^ 2 := by positivity
    have h2 : h r ^ 2 * p - k ^ 2 * (G ^ 2 / p) - (2 * G * (h r * p) / (p * r) * (n * A / B) -
        G ^ 2 * (k ^ 2 / p + p * (n * A / (p * r * B)) ^ 2)) =
        p * (h r - G * (n * A / (p * r * B))) ^ 2 := by
      field_simp
      ring
    linarith

/-- The Rayleigh quotient of `rⁿ (R - r)` gives an upper bound for the first zero. -/
private theorem two_mul_sq_le (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (hpos : ∀ r ∈ Icc 0 R, 0 < radialBessel (n + 2) r) :
    2 * R ^ 2 ≤ (n + 3) * (n + 4) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let h : ℝ → ℝ := fun s => n * R - (n + 1) * s
  have hprim : ∀ r, prim n h r = r ^ n * (R - r) := by
    intro r
    have h1 : ∀ x ∈ uIcc 0 r, HasDerivAt (fun r => r ^ n * (R - r)) (h x * x ^ (n - 1)) x := by
      intro x _
      refine ((hasDerivAt_pow n x).fun_mul ((hasDerivAt_id x).const_sub R)).congr_deriv ?_
      rw [← pow_sub_one_mul hn.ne' x]
      simp only [h, id]
      ring
    rw [prim, intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      ((by fun_prop : Continuous fun s => h s * s ^ (n - 1)).intervalIntegrable _ _),
      zero_pow hn.ne']
    ring
  have h1 := picone (h := h) hn (k := 1) hR (by simpa using hpos) (by fun_prop) (by simp [hprim])
  have h2 : ∫ r in (0 : ℝ)..R, prim n h r ^ 2 / r ^ (n - 1) =
      R ^ (n + 4) * (1 / (n + 2) - 2 / (n + 3) + 1 / (n + 4)) := by
    have h3 : ∀ x ∈ uIcc 0 R, HasDerivAt (fun r : ℝ => R ^ 2 * r ^ (n + 2) / (n + 2) -
        2 * R * r ^ (n + 3) / (n + 3) + r ^ (n + 4) / (n + 4)) (x ^ (n + 1) * (R - x) ^ 2) x := by
      intro x _
      refine ((((hasDerivAt_pow (n + 2) x).const_mul (R ^ 2)).div_const (n + 2 : ℝ)).fun_sub
        (((hasDerivAt_pow (n + 3) x).const_mul (2 * R)).div_const (n + 3 : ℝ))
        |>.fun_add ((hasDerivAt_pow (n + 4) x).div_const (n + 4 : ℝ))).congr_deriv ?_
      push_cast
      field_simp
      ring
    rw [intervalIntegral.integral_congr_ae (g := fun x => x ^ (n + 1) * (R - x) ^ 2)
      (.of_forall fun x hx => ?_), intervalIntegral.integral_eq_sub_of_hasDerivAt h3
      ((by fun_prop : Continuous fun x : ℝ => x ^ (n + 1) * (R - x) ^ 2).intervalIntegrable _ _)]
    · simp only [zero_pow (Nat.succ_ne_zero _)]
      ring
    · rw [uIoc_of_le hR.le] at hx
      have hx0 : x ≠ 0 := hx.1.ne'
      rw [hprim, ← pow_sub_one_mul hn.ne' x, pow_succ x n, ← pow_sub_one_mul hn.ne' x]
      field_simp
  have h4 : ∫ r in (0 : ℝ)..R, h r ^ 2 * r ^ (n - 1) = R ^ (n + 2) / (n + 2) := by
    have h3 : ∀ x ∈ uIcc 0 R, HasDerivAt (fun r : ℝ => n * R ^ 2 * r ^ n -
        2 * n * R * r ^ (n + 1) + (n + 1) ^ 2 * r ^ (n + 2) / (n + 2))
        (h x ^ 2 * x ^ (n - 1)) x := by
      intro x _
      refine (((hasDerivAt_pow n x).const_mul (n * R ^ 2)).fun_sub
        ((hasDerivAt_pow (n + 1) x).const_mul (2 * n * R))
        |>.fun_add (((hasDerivAt_pow (n + 2) x).const_mul ((n + 1 : ℝ) ^ 2)).div_const
          (n + 2 : ℝ))).congr_deriv ?_
      push_cast
      simp only [h, pow_succ x n, ← pow_sub_one_mul hn.ne' x]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h3
      ((by fun_prop : Continuous fun s => h s ^ 2 * s ^ (n - 1)).intervalIntegrable _ _)]
    simp only [zero_pow (Nat.succ_ne_zero _), zero_pow hn.ne']
    field_simp
    ring
  rw [h2, h4] at h1
  have h5 : R ^ (n + 4) = R ^ (n + 2) * R ^ 2 := by ring
  have h6 : (0 : ℝ) < R ^ (n + 2) := by positivity
  rw [h5, one_pow, one_mul, mul_assoc, div_eq_mul_one_div (R ^ (n + 2))] at h1
  have h7 := le_of_mul_le_mul_left h1 h6
  have h8 : (1 / (n + 2) - 2 / (n + 3) + 1 / (n + 4) : ℝ) =
      2 / ((n + 2) * (n + 3) * (n + 4)) := by
    field_simp
    ring
  rw [h8, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)] at h7
  have h9 : (0 : ℝ) < n + 2 := by positivity
  refine le_of_mul_le_mul_left ?_ h9
  linarith

end picone

/-! ### The first zero -/

private theorem radialBessel_pos_of_ne_zero {m : ℕ} (hm : 0 < m) {R : ℝ}
    (h : ∀ x ∈ Ioc 0 R, radialBessel m x ≠ 0) : ∀ r ∈ Icc 0 R, 0 < radialBessel m r := by
  intro r hr
  by_contra! h0
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hr.1
    (contDiff_radialBessel m).continuous.continuousOn
    ⟨h0, (zero_le_one.trans_eq (radialBessel_zero hm).symm)⟩
  rcases hx.1.eq_or_lt with rfl | hx1
  · simp [radialBessel_zero hm] at hx0
  · exact h x ⟨hx1, hx.2.trans hr.2⟩ hx0

private theorem exists_radialBessel_eq_zero {n : ℕ} (hn : 0 < n) :
    ∃ x, 0 < x ∧ radialBessel (n + 2) x = 0 := by
  by_contra! h
  have h1 := two_mul_sq_le hn (R := n + 4) (by positivity)
    (radialBessel_pos_of_ne_zero (by lia) fun x hx => h x hx.1)
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem besselZero_mem {n : ℕ} (hn : 0 < n) :
    0 < besselZero n ∧ radialBessel (n + 2) (besselZero n) = 0 := by
  have h1 : {x : ℝ | 0 < x ∧ radialBessel (n + 2) x = 0} =
      Ici 0 ∩ radialBessel (n + 2) ⁻¹' {0} := by
    ext x
    refine ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨(mem_Ici.1 h.1).lt_of_ne ?_, h.2⟩⟩
    rintro rfl
    have := h.2
    simp [radialBessel_zero] at this
  have h2 : IsClosed {x : ℝ | 0 < x ∧ radialBessel (n + 2) x = 0} := by
    rw [h1]
    exact isClosed_Ici.inter (isClosed_singleton.preimage (contDiff_radialBessel _).continuous)
  rw [besselZero_eq hn]
  exact h2.csInf_mem (exists_radialBessel_eq_zero hn) ⟨0, fun x hx => hx.1.le⟩

theorem besselZero_pos {n : ℕ} (hn : 0 < n) : 0 < besselZero n := (besselZero_mem hn).1

theorem radialBessel_add_two_besselZero {n : ℕ} (hn : 0 < n) :
    radialBessel (n + 2) (besselZero n) = 0 := (besselZero_mem hn).2

theorem besselJ_besselZero {n : ℕ} (hn : 0 < n) :
    Complex.besselJ (n / 2) (besselZero n) = 0 :=
  (besselJ_eq_zero_iff hn (besselZero_pos hn)).2 (radialBessel_add_two_besselZero hn)

theorem deriv_radialBessel_besselZero {n : ℕ} (hn : 0 < n) :
    deriv (radialBessel n) (besselZero n) = 0 := by
  rw [deriv_radialBessel_eq hn, radialBessel_add_two_besselZero hn, mul_zero]

theorem radialBessel_add_two_pos {n : ℕ} (hn : 0 < n) {r : ℝ} (h0 : 0 ≤ r)
    (hr : r < besselZero n) : 0 < radialBessel (n + 2) r := by
  refine radialBessel_pos_of_ne_zero (R := r) (by lia) (fun x hx hx0 => ?_) r ⟨h0, le_rfl⟩
  rw [besselZero_eq hn] at hr
  exact absurd (csInf_le
    (s := {x : ℝ | 0 < x ∧ radialBessel (n + 2) x = 0}) ⟨0, fun x hx => hx.1.le⟩ ⟨hx.1, hx0⟩)
    (not_le.2 (hx.2.trans_lt hr))

/-- `F` decreases strictly up to the first zero of `J_{n/2}`. -/
theorem deriv_radialBessel_neg {n : ℕ} (hn : 0 < n) {r : ℝ} (h0 : 0 < r)
    (hr : r < besselZero n) : deriv (radialBessel n) r < 0 := by
  rw [deriv_radialBessel_eq hn, neg_mul, neg_lt_zero]
  exact mul_pos (by positivity) (radialBessel_add_two_pos hn h0.le hr)

/-- An upper bound for the first zero: `2 j² ≤ (n + 3) (n + 4)`. -/
theorem two_mul_besselZero_sq_le {n : ℕ} (hn : 0 < n) :
    2 * besselZero n ^ 2 ≤ (n + 3) * (n + 4) := by
  have h1 : Tendsto (fun R : ℝ => 2 * R ^ 2) (𝓝[<] besselZero n) (𝓝 (2 * besselZero n ^ 2)) :=
    (by fun_prop : Continuous fun R : ℝ => 2 * R ^ 2).continuousWithinAt
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT (besselZero_pos hn)] with R hR
  exact two_mul_sq_le hn hR.1 fun r hr =>
    radialBessel_add_two_pos hn hr.1 (hr.2.trans_lt hR.2)

/-- Criterion for an enclosure of the first zero. -/
theorem besselZero_mem_Ioo {n : ℕ} (hn : 0 < n) {a b : ℝ}
    (ha : ∀ r ∈ Ioc 0 a, 0 < radialBessel (n + 2) r) (hb : 0 < b)
    (hb' : radialBessel (n + 2) b < 0) : besselZero n ∈ Ioo a b := by
  constructor
  · by_contra! h
    exact (ha _ ⟨besselZero_pos hn, h⟩).ne' (radialBessel_add_two_besselZero hn)
  · by_contra! h
    rcases h.eq_or_lt with rfl | h
    · exact hb'.ne (radialBessel_add_two_besselZero hn)
    · exact hb'.not_gt (radialBessel_add_two_pos hn hb.le h)

/-! ### The inequality of Poincaré for radial functions on a ball -/

private theorem radial_poincare_aux {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) {h : ℝ → ℝ}
    {K : NNReal} (hh : LipschitzWith K h) (h0 : ∫ s in (0 : ℝ)..ρ, h s * s ^ (n - 1) = 0) {k : ℝ}
    (hk : 0 < k) (hk' : k < besselZero n / ρ) :
    k ^ 2 * ∫ s in (0 : ℝ)..ρ, h s ^ 2 * s ^ (n - 1) ≤
      ∫ s in (0 : ℝ)..ρ, deriv h s ^ 2 * s ^ (n - 1) := by
  have hc := hh.continuous
  have h1 := picone hn (k := k) hρ (fun r hr => radialBessel_add_two_pos hn
    (mul_nonneg hk.le hr.1) (((mul_le_mul_of_nonneg_left hr.2 hk.le).trans_lt
      ((lt_div_iff₀ hρ).1 hk')))) hc h0
  have hac1 : AbsolutelyContinuousOnInterval h 0 ρ :=
    (hh.lipschitzOnWith (s := uIcc 0 ρ)).absolutelyContinuousOnInterval
  have hC1 : ContDiff ℝ 1 (prim n h) := by
    refine contDiff_one_iff_deriv.2 ⟨fun r => (hasDerivAt_prim hc r).differentiableAt, ?_⟩
    have : deriv (prim n h) = fun r => h r * r ^ (n - 1) :=
      funext fun r => (hasDerivAt_prim hc r).deriv
    rw [this]
    fun_prop
  have hac2 : AbsolutelyContinuousOnInterval (prim n h) 0 ρ :=
    hC1.contDiffOn.absolutelyContinuousOnInterval
  have h2 := hac1.integral_mul_deriv_eq_deriv_mul hac2
  have h3 : prim n h 0 = 0 := by simp [prim]
  have h4 : prim n h ρ = 0 := h0
  have hd : ∀ s, |deriv h s| ≤ K := fun s => norm_deriv_le_of_lipschitz hh
  have hi1 : IntervalIntegrable (fun s => deriv h s ^ 2 * s ^ (n - 1))
      MeasureTheory.volume 0 ρ := by
    refine IntervalIntegrable.mono_fun' (g := fun s => (K : ℝ) ^ 2 * |s ^ (n - 1)|)
      ((by fun_prop : Continuous fun s : ℝ => (K : ℝ) ^ 2 * |s ^ (n - 1)|).intervalIntegrable _ _)
      (((measurable_deriv h).pow_const 2).mul (by fun_prop)).aestronglyMeasurable
      (.of_forall fun s => ?_)
    beta_reduce
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
    exact hd s
  have hi2 : IntervalIntegrable (fun s => prim n h s ^ 2 / s ^ (n - 1)) MeasureTheory.volume 0 ρ :=
    ((continuousOn_prim_sq_div hn hc ρ (by lia)).mono
      (uIcc_of_le hρ.le).le).intervalIntegrable
  have hi3 : IntervalIntegrable (fun s => deriv h s * prim n h s) MeasureTheory.volume 0 ρ := by
    have hg : Continuous (prim n h) := hC1.continuous
    refine IntervalIntegrable.mono_fun' (g := fun s => (K : ℝ) * |prim n h s|)
      ((by fun_prop : Continuous fun s : ℝ => (K : ℝ) * |prim n h s|).intervalIntegrable _ _)
      ((measurable_deriv h).mul hg.measurable).aestronglyMeasurable (.of_forall fun s => ?_)
    beta_reduce
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
    exact hd s
  have h5 : ∫ s in (0 : ℝ)..ρ, h s ^ 2 * s ^ (n - 1) =
      -∫ s in (0 : ℝ)..ρ, deriv h s * prim n h s := by
    rw [h3, h4, mul_zero, mul_zero, sub_zero, zero_sub] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [(hasDerivAt_prim hc s).deriv]
    ring
  have h6 : -∫ s in (0 : ℝ)..ρ, deriv h s * prim n h s ≤
      ∫ s in (0 : ℝ)..ρ, ((2 * k ^ 2)⁻¹ * (deriv h s ^ 2 * s ^ (n - 1)) +
        k ^ 2 / 2 * (prim n h s ^ 2 / s ^ (n - 1))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hρ.le hi3.neg
      ((hi1.const_mul _).add (hi2.const_mul _)) fun s hs => ?_
    have hp : 0 < s ^ (n - 1) := pow_pos hs.1 _
    generalize s ^ (n - 1) = p at *
    have : (2 * k ^ 2)⁻¹ * (deriv h s ^ 2 * p) + k ^ 2 / 2 * (prim n h s ^ 2 / p) +
        deriv h s * prim n h s = (2 * k ^ 2 * p)⁻¹ * (deriv h s * p + k ^ 2 * prim n h s) ^ 2 := by
      field_simp
      ring
    have h7 : 0 ≤ (2 * k ^ 2 * p)⁻¹ * (deriv h s * p + k ^ 2 * prim n h s) ^ 2 := by positivity
    linarith
  rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← h5] at h6
  have hk2 : 0 < k ^ 2 := by positivity
  have h8 : (2 * k ^ 2)⁻¹ * ∫ s in (0 : ℝ)..ρ, deriv h s ^ 2 * s ^ (n - 1) =
      (∫ s in (0 : ℝ)..ρ, deriv h s ^ 2 * s ^ (n - 1)) / k ^ 2 / 2 := by
    field_simp
  rw [h8] at h6
  have h9 : ∫ s in (0 : ℝ)..ρ, h s ^ 2 * s ^ (n - 1) ≤
      (∫ s in (0 : ℝ)..ρ, deriv h s ^ 2 * s ^ (n - 1)) / k ^ 2 := by linarith
  rw [le_div_iff₀ hk2] at h9
  linarith

/-- **The inequality of Poincaré for radial functions** on the ball of radius `ρ` in `ℝⁿ`: if
`∫₀^ρ h s^{n-1} ds = 0`, then `(j/ρ)² ∫₀^ρ h² s^{n-1} ds ≤ ∫₀^ρ h'² s^{n-1} ds`. -/
theorem radial_poincare {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) {h : ℝ → ℝ} {K : NNReal}
    (hh : LipschitzOnWith K h (Icc 0 ρ)) (h0 : ∫ s in (0 : ℝ)..ρ, h s * s ^ (n - 1) = 0) :
    (besselZero n / ρ) ^ 2 * ∫ s in (0 : ℝ)..ρ, h s ^ 2 * s ^ (n - 1) ≤
      ∫ s in (0 : ℝ)..ρ, deriv h s ^ 2 * s ^ (n - 1) := by
  obtain ⟨g, hg, hgh⟩ := hh.extend_real (s := Icc 0 ρ)
  have h1 : ∫ s in (0 : ℝ)..ρ, g s * s ^ (n - 1) = 0 := by
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans h0
    rw [uIcc_of_le hρ.le] at hs
    simp only [hgh hs]
  have h2 : ∫ s in (0 : ℝ)..ρ, h s ^ 2 * s ^ (n - 1) =
      ∫ s in (0 : ℝ)..ρ, g s ^ 2 * s ^ (n - 1) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hρ.le] at hs
    simp only [hgh hs]
  have h3 : ∫ s in (0 : ℝ)..ρ, deriv h s ^ 2 * s ^ (n - 1) =
      ∫ s in (0 : ℝ)..ρ, deriv g s ^ 2 * s ^ (n - 1) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hρ.le fun s hs => ?_
    have : deriv h s = deriv g s :=
      (hgh.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2)).deriv_eq
    simp only [this]
  rw [h2, h3]
  have hj : 0 < besselZero n / ρ := div_pos (besselZero_pos hn) hρ
  have h4 : Tendsto (fun k : ℝ => k ^ 2 * ∫ s in (0 : ℝ)..ρ, g s ^ 2 * s ^ (n - 1))
      (𝓝[<] (besselZero n / ρ))
      (𝓝 ((besselZero n / ρ) ^ 2 * ∫ s in (0 : ℝ)..ρ, g s ^ 2 * s ^ (n - 1))) :=
    (by fun_prop : Continuous fun k : ℝ =>
      k ^ 2 * ∫ s in (0 : ℝ)..ρ, g s ^ 2 * s ^ (n - 1)).continuousWithinAt
  refine le_of_tendsto h4 ?_
  filter_upwards [Ioo_mem_nhdsLT hj] with k hk
  exact radial_poincare_aux hn hρ hg h1 hk.1 hk.2

/-! ### Odd dimensions: elementary functions -/

/-- `F_1 = cos`. -/
theorem radialBessel_one (r : ℝ) : radialBessel 1 r = Real.cos r := by
  have h1 : ∀ r, HasDerivAt (radialBessel 1) (deriv (radialBessel 1) r) r := fun r =>
    (hasDerivAt_radialBessel one_pos r).differentiableAt.hasDerivAt
  have h2 : ∀ r, HasDerivAt (deriv (radialBessel 1)) (-radialBessel 1 r) r := fun r => by
    simpa using hasDerivAt_radialBessel_flux one_pos r
  let e : ℝ → ℝ := fun r =>
    (radialBessel 1 r - Real.cos r) ^ 2 + (deriv (radialBessel 1) r + Real.sin r) ^ 2
  have h3 : ∀ r, HasDerivAt e 0 r := fun r => by
    refine ((((h1 r).fun_sub (Real.hasDerivAt_cos r)).fun_pow 2).fun_add
      (((h2 r).fun_add (Real.hasDerivAt_sin r)).fun_pow 2)).congr_deriv ?_
    push_cast
    ring
  have h4 : e r = e 0 :=
    is_const_of_deriv_eq_zero (fun r => (h3 r).differentiableAt) (fun r => (h3 r).deriv) r 0
  have h5 : e 0 = 0 := by
    simp [e, radialBessel_zero, deriv_radialBessel_eq]
  have h6 : (radialBessel 1 r - Real.cos r) ^ 2 +
      (deriv (radialBessel 1) r + Real.sin r) ^ 2 = 0 := h4.trans h5
  have h7 : (radialBessel 1 r - Real.cos r) ^ 2 = 0 := by
    have h8 := sq_nonneg (radialBessel 1 r - Real.cos r)
    have h9 := sq_nonneg (deriv (radialBessel 1) r + Real.sin r)
    linarith
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h7)

theorem mul_radialBessel_three (r : ℝ) : r * radialBessel 3 r = Real.sin r := by
  have h1 := deriv_radialBessel_eq one_pos r
  rw [show radialBessel 1 = Real.cos from funext radialBessel_one, Real.deriv_cos] at h1
  norm_num at h1
  exact h1.symm

private theorem sq_mul_radialBessel {n : ℕ} (hn : 0 < n) (r : ℝ) :
    r ^ 2 * radialBessel (n + 4) r =
      n * (n + 2) * (radialBessel (n + 2) r - radialBessel n r) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [radialBessel_eq_sub hn]
  field_simp
  ring

theorem pow_mul_radialBessel_five (r : ℝ) :
    r ^ 3 * radialBessel 5 r = 3 * (Real.sin r - r * Real.cos r) := by
  have h := sq_mul_radialBessel one_pos r
  have h1 := mul_radialBessel_three r
  rw [radialBessel_one] at h
  norm_num at h
  linear_combination r * h + 3 * h1

theorem pow_mul_radialBessel_seven (r : ℝ) : r ^ 5 * radialBessel 7 r =
    15 * ((3 - r ^ 2) * Real.sin r - 3 * r * Real.cos r) := by
  have h := sq_mul_radialBessel three_pos r
  have h1 := mul_radialBessel_three r
  have h2 := pow_mul_radialBessel_five r
  norm_num at h
  linear_combination r ^ 3 * h + 15 * h2 - 15 * r ^ 2 * h1

theorem pow_mul_radialBessel_nine (r : ℝ) : r ^ 7 * radialBessel 9 r =
    105 * ((15 - 6 * r ^ 2) * Real.sin r - (15 * r - r ^ 3) * Real.cos r) := by
  have h := sq_mul_radialBessel (n := 5) (by norm_num) r
  have h1 := pow_mul_radialBessel_five r
  have h2 := pow_mul_radialBessel_seven r
  norm_num at h
  linear_combination r ^ 5 * h + 35 * h2 - 35 * r ^ 2 * h1

/-! ### Enclosures of the first zero in dimensions 1, 3 and 7 -/

/-- The first positive zero of `J_{1/2}` is `π`. -/
theorem besselZero_one : besselZero 1 = Real.pi := by
  have h1 := mul_radialBessel_three (besselZero 1)
  rw [radialBessel_add_two_besselZero one_pos, mul_zero] at h1
  refine le_antisymm ?_ ?_
  · by_contra! h
    have h2 := radialBessel_add_two_pos one_pos Real.pi_pos.le h
    have h3 := mul_radialBessel_three Real.pi
    rw [Real.sin_pi] at h3
    exact (mul_pos Real.pi_pos h2).ne' h3
  · by_contra! h
    exact (Real.sin_pos_of_pos_of_lt_pi (besselZero_pos one_pos) h).ne h1

/-- If `q` stays non-positive after it was non-positive once, then so does `∫ x q(x) dx`. -/
private theorem nonpos_of_nonpos_aux {q Q : ℝ → ℝ} {b : ℝ} (h0 : Q 0 = 0)
    (hQ : ∀ x, HasDerivAt Q (x * q x) x)
    (hq : ∀ x y, 0 < x → x ≤ y → y ≤ b → q x ≤ 0 → q y ≤ 0) :
    ∀ x y, 0 < x → x ≤ y → y ≤ b → Q x ≤ 0 → Q y ≤ 0 := by
  intro x y hx hxy hy hQx
  have hc : ∀ s, ContinuousOn Q s := fun s z _ => (hQ z).continuousAt.continuousWithinAt
  have h1 : q x ≤ 0 := by
    by_contra! h
    have h2 : ∀ z ∈ Ioo 0 x, 0 < q z := fun z hz => by
      by_contra! h3
      exact h.not_ge (hq z x hz.1 hz.2.le (hxy.trans hy) h3)
    have h3 : StrictMonoOn Q (Icc 0 x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc _) fun z hz => ?_
      rw [interior_Icc] at hz
      rw [(hQ z).deriv]
      exact mul_pos hz.1 (h2 z hz)
    have := h3 (left_mem_Icc.2 hx.le) (right_mem_Icc.2 hx.le) hx
    linarith
  have h2 : AntitoneOn Q (Icc x y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc _)
      (fun z _ => (hQ z).differentiableAt.differentiableWithinAt) fun z hz => ?_
    rw [interior_Icc] at hz
    rw [(hQ z).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (hx.trans hz.1).le
      (hq x z hx hz.1.le (hz.2.le.trans hy) h1)
  exact (h2 (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) hxy).trans hQx

private def P₁ (x : ℝ) : ℝ := Real.sin x - x * Real.cos x
private def P₂ (x : ℝ) : ℝ := (3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x
private def P₃ (x : ℝ) : ℝ := (15 - 6 * x ^ 2) * Real.sin x - (15 * x - x ^ 3) * Real.cos x

private theorem hasDerivAt_P₁ (x : ℝ) : HasDerivAt P₁ (x * Real.sin x) x := by
  refine ((Real.hasDerivAt_sin x).fun_sub
    ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cos x))).congr_deriv ?_
  simp only [id]
  ring

private theorem hasDerivAt_P₂ (x : ℝ) : HasDerivAt P₂ (x * P₁ x) x := by
  refine ((((hasDerivAt_pow 2 x).const_sub 3).fun_mul (Real.hasDerivAt_sin x)).fun_sub
    (((hasDerivAt_id x).const_mul 3).fun_mul (Real.hasDerivAt_cos x))).congr_deriv ?_
  simp only [id, P₁]
  push_cast
  ring

private theorem hasDerivAt_P₃ (x : ℝ) : HasDerivAt P₃ (x * P₂ x) x := by
  refine ((((hasDerivAt_pow 2 x).const_mul 6).const_sub 15 |>.fun_mul
    (Real.hasDerivAt_sin x)).fun_sub ((((hasDerivAt_id x).const_mul 15).fun_sub
      (hasDerivAt_pow 3 x)).fun_mul (Real.hasDerivAt_cos x))).congr_deriv ?_
  simp only [id, P₂]
  push_cast
  ring

private theorem P₁_nonpos_aux : ∀ x y, 0 < x → x ≤ y → y ≤ 2 * Real.pi → P₁ x ≤ 0 → P₁ y ≤ 0 := by
  refine nonpos_of_nonpos_aux (by simp [P₁]) hasDerivAt_P₁ fun x y hx hxy hy h => ?_
  have h1 : Real.pi ≤ x := by
    by_contra! h1
    exact (Real.sin_pos_of_pos_of_lt_pi hx h1).not_ge h
  have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (x := y - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at h2
  linarith

private theorem P₁_nonpos : ∀ x y, 0 < x → x ≤ y → y ≤ 7 → P₁ x ≤ 0 → P₁ y ≤ 0 := by
  intro x y hx hxy hy h
  rcases le_total y (2 * Real.pi) with h1 | h1
  · exact P₁_nonpos_aux x y hx hxy h1 h
  have h2 := Real.pi_gt_d2
  have h3 : Real.sin y ≤ 0.72 := by
    rw [← Real.sin_sub_two_pi]
    exact (Real.sin_le (by linarith)).trans (by linarith)
  have h4 : 0.7 ≤ Real.cos y := by
    rw [← Real.cos_sub_two_pi]
    refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos)
    nlinarith
  rw [P₁]
  nlinarith

/-- `π < j < 3π/2` and `tan j = j` for the first positive zero `j` of `J_{3/2}`. -/
theorem besselZero_three : besselZero 3 ∈ Ioo Real.pi (3 * Real.pi / 2) ∧
    Real.tan (besselZero 3) = besselZero 3 := by
  have hpi := Real.pi_pos
  have h1 : besselZero 3 ∈ Ioo Real.pi (3 * Real.pi / 2) := by
    refine besselZero_mem_Ioo three_pos (fun r hr => ?_) (by positivity) ?_
    · have h2 := pow_mul_radialBessel_five r
      have h3 : 0 < P₁ r := by
        by_contra! h
        have := P₁_nonpos_aux r Real.pi hr.1 hr.2 (by linarith) h
        rw [P₁, Real.sin_pi, Real.cos_pi] at this
        linarith
      have h4 : 0 < r ^ 3 * radialBessel 5 r := by
        rw [h2]
        exact mul_pos three_pos h3
      exact (pos_iff_pos_of_mul_pos h4).1 (pow_pos hr.1 3)
    · have h2 := pow_mul_radialBessel_five (3 * Real.pi / 2)
      have h3 : Real.sin (3 * Real.pi / 2) = -1 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
          Real.sin_pi_div_two]
      have h4 : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
      rw [h3, h4] at h2
      have h5 : 0 < (3 * Real.pi / 2) ^ 3 := by positivity
      by_contra! h6
      have := mul_nonneg h5.le h6
      norm_num at h2 this
      linarith
  refine ⟨h1, ?_⟩
  have h2 := pow_mul_radialBessel_five (besselZero 3)
  rw [radialBessel_add_two_besselZero three_pos, mul_zero] at h2
  have h3 : Real.cos (besselZero 3) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [h1.1]) (by linarith [h1.2])
  rw [Real.tan_eq_sin_div_cos, div_eq_iff h3.ne]
  linarith

/-- An enclosure of the first positive zero `6.98793200050…` of `J_{7/2}`. -/
theorem besselZero_seven : 6.9879320005 < besselZero 7 ∧ besselZero 7 < 6.9879320006 := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hU : ∀ x y, 0 < x → x ≤ y → y ≤ 7 → P₃ x ≤ 0 → P₃ y ≤ 0 :=
    nonpos_of_nonpos_aux (by simp [P₃]) hasDerivAt_P₃
      (nonpos_of_nonpos_aux (by simp [P₂]) hasDerivAt_P₂ P₁_nonpos)
  have ha : 0 < P₃ 6.9879320005 := by
    have h1 : Real.sin (6.9879320005 - 2 * Real.pi) ≤ Real.sin 0.7047466933204135231 :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h2 : Real.cos 0.7047466933204135231 ≤ Real.cos (6.9879320005 - 2 * Real.pi) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have h3 := Real.sin_lt_sum_of_pos (x := 0.7047466933204135231) (by norm_num) (n := 9)
      (by decide)
    have h4 := Real.sum_lt_cos (x := 0.7047466933204135231) (by norm_num) (n := 10) (by decide)
      (by norm_num)
    rw [Real.sin_sub_two_pi] at h1
    rw [Real.cos_sub_two_pi] at h2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h3 h4
    rw [P₃]
    norm_num at h1 h2 ⊢
    linarith
  have hb : P₃ 6.9879320006 < 0 := by
    have h1 : Real.sin 0.704746693420413523 ≤ Real.sin (6.9879320006 - 2 * Real.pi) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h2 : Real.cos (6.9879320006 - 2 * Real.pi) ≤ Real.cos 0.704746693420413523 :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have h3 := Real.sum_lt_sin_of_pos (x := 0.704746693420413523) (by norm_num) (n := 8) (by decide)
      (by norm_num)
    have h4 := Real.cos_lt_sum (x := 0.704746693420413523) (by norm_num) (n := 9) (by decide)
      (by norm_num)
    rw [Real.sin_sub_two_pi] at h1
    rw [Real.cos_sub_two_pi] at h2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h3 h4
    rw [P₃]
    norm_num at h1 h2 ⊢
    linarith
  refine besselZero_mem_Ioo (by norm_num) (fun r hr => ?_) (by norm_num) ?_
  · have h2 := pow_mul_radialBessel_nine r
    have h3 : 0 < P₃ r := by
      by_contra! h
      exact ha.not_ge (hU r _ hr.1 hr.2 (by norm_num) h)
    have h4 : 0 < r ^ 7 * radialBessel 9 r := by
      rw [h2]
      exact mul_pos (by norm_num) h3
    exact (pos_iff_pos_of_mul_pos h4).1 (pow_pos hr.1 7)
  · have h2 := pow_mul_radialBessel_nine 6.9879320006
    have h5 : (0 : ℝ) < 6.9879320006 ^ 7 := by positivity
    by_contra! h6
    have h7 := mul_nonneg h5.le h6
    rw [show 7 + 2 = 9 from rfl, h2] at h7
    have h8 : (15 - 6 * 6.9879320006 ^ 2) * Real.sin 6.9879320006 -
      (15 * 6.9879320006 - 6.9879320006 ^ 3) * Real.cos 6.9879320006 < 0 := hb
    linarith

theorem besselZero_seven_mem_Ioo : besselZero 7 ∈ Ioo (6.987932 : ℝ) 6.98793201 :=
  ⟨lt_trans (by norm_num) besselZero_seven.1, besselZero_seven.2.trans (by norm_num)⟩

end MetricMeasure
