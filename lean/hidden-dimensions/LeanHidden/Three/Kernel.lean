/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Three.Rules
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Three points: the kernel `K(s, t, r)` and the product formula

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns cryptography
or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 5.3, Proposition 5.5 (a) and (b).

`β_0 = 0 < β_1 < β_2 < …` are the roots of `tan β = β`, and `F_k(r) = sin (β_k r) / (β_k r)`. The
kernel is `1/(6str)` for `s + t + r < 2` and `e^{s + t + r - 2}/(3str)` for `s + t + r > 2`, on the
triangles with sides in `(0, 1]`. All integrals are taken with the measure `3r² dr` on `(0, 1]`.

## Main statements

* `ThreePoints.tanRoot_one`: `β_1` is the first positive zero of `J_{3/2}`.
* `ThreePoints.integral_kernel`: the kernel has mean one, Proposition 5.5 (a).
* `ThreePoints.integral_F_mul_kernel`: `∫ F_k(r) K(s, t, r) 3r² dr = F_k(s) F_k(t)`,
  Proposition 5.5 (b).
* `ThreePoints.distLaw`: the law of `(s, t, r)` with the density `K`; it is symmetric, and any two
  of the three distances are independent.
-/

open MeasureTheory Filter Set Real MetricMeasure
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace ThreePoints

/-- `β₀ = 0`, and `β₁ < β₂ < …` are the positive solutions of `tan β = β`: `β_k` is the only one in
`(kπ, (k + 1)π)`. -/
noncomputable def tanRoot : ℕ → ℝ
  | 0 => 0
  | k + 1 => sInf {x : ℝ | (k + 1) * π < x ∧ tan x = x}

theorem strictMonoOn_tan_sub_id : StrictMonoOn (fun x => tan x - x) (Ico 0 (π / 2)) := by
  have hc (x : ℝ) (hx : x ∈ Ico 0 (π / 2)) : cos x ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) ?_ fun x hx => ?_
  · exact fun x hx =>
      ((hasDerivAt_tan (hc x hx)).sub (hasDerivAt_id x)).continuousAt.continuousWithinAt
  · rw [interior_Ico] at hx
    have h1 : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩
    have h3 : HasDerivAt (fun x => tan x - x) (1 / cos x ^ 2 - 1) x :=
      (hasDerivAt_tan h1.ne').sub (hasDerivAt_id x)
    rw [h3.deriv, sub_pos, lt_div_iff₀ (by positivity)]
    have h2 : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
    nlinarith [sin_sq_add_cos_sq x]

/-- A positive solution of `tan x = x` is `kπ + y` with `k ≥ 1` and `0 < y < π / 2`. -/
theorem exists_of_tan_eq {x : ℝ} (hx : 0 < x) (h : tan x = x) :
    ∃ k : ℕ, ∃ y ∈ Ioo 0 (π / 2), x = y + (k + 1 : ℕ) * π := by
  set k := ⌊x / π⌋₊
  have h1 : k * π ≤ x := (le_div_iff₀ pi_pos).1 (Nat.floor_le (by positivity))
  have h2 : x < (k + 1) * π := (div_lt_iff₀ pi_pos).1 (Nat.lt_floor_add_one _)
  obtain ⟨y, hy⟩ : ∃ y, x = y + k * π := ⟨x - k * π, by ring⟩
  have hy0 : 0 ≤ y := by linarith
  have hy1 : y < π := by linarith
  have hty : tan y = x := by rw [← h, hy, tan_add_nat_mul_pi]
  have hy2 : y < π / 2 := by
    by_contra! h3
    have h4 : tan (y - π) ≤ 0 :=
      tan_nonpos_of_nonpos_of_neg_pi_div_two_le (by linarith) (by linarith)
    rw [tan_sub_pi] at h4
    linarith
  have hy3 : 0 < y := by
    refine hy0.lt_of_ne fun h3 => ?_
    rw [← h3, tan_zero] at hty
    exact hx.ne hty
  rcases Nat.eq_zero_or_pos k with h3 | h3
  · have := lt_tan hy3 hy2
    rw [hty, hy, h3] at this
    simp at this
  · exact ⟨k - 1, y, ⟨hy3, hy2⟩, by rw [Nat.sub_add_cancel h3, hy]⟩

/-- `β_{k+1}` is the only solution of `tan x = x` in `((k + 1)π, (k + 1)π + π / 2)`. -/
theorem tanRoot_succ (k : ℕ) : (∃ y ∈ Ioo 0 (π / 2), tanRoot (k + 1) = y + (k + 1 : ℕ) * π) ∧
    tan (tanRoot (k + 1)) = tanRoot (k + 1) := by
  have hc : (0 : ℝ) < (k + 1 : ℕ) * π := by positivity
  obtain ⟨y, hy, h1⟩ : ∃ y ∈ Ioo 0 (π / 2), y - arctan (y + (k + 1 : ℕ) * π) = 0 := by
    refine intermediate_value_Ioo (by positivity) (by fun_prop) ⟨?_, ?_⟩
    · have := arctan_strictMono hc
      simp only [arctan_zero] at this
      simpa using this
    · exact sub_pos.2 (arctan_lt_pi_div_two _)
  have h2 : tan y = y + (k + 1 : ℕ) * π := by
    conv_lhs => rw [sub_eq_zero.1 h1, tan_arctan]
  have h3 : tan (y + (k + 1 : ℕ) * π) = y + (k + 1 : ℕ) * π := by rw [tan_add_nat_mul_pi, h2]
  have h4 : IsLeast {x : ℝ | (k + 1) * π < x ∧ tan x = x} (y + (k + 1 : ℕ) * π) := by
    refine ⟨⟨?_, h3⟩, fun z ⟨hz, htz⟩ => ?_⟩
    · push_cast
      linarith [hy.1]
    · by_contra! h5
      obtain ⟨w, hw⟩ : ∃ w, z = w + (k + 1 : ℕ) * π := ⟨z - (k + 1 : ℕ) * π, by ring⟩
      have h6 : 0 < w := by push_cast at hw; linarith
      have h7 : w < y := by linarith
      have h8 := strictMonoOn_tan_sub_id ⟨h6.le, h7.trans hy.2⟩ ⟨hy.1.le, hy.2⟩ h7
      have h9 : tan w = w + (k + 1 : ℕ) * π := by
        rw [← tan_add_nat_mul_pi w (k + 1), ← hw, htz]
      simp only [h2, h9] at h8
      linarith
  have h5 : tanRoot (k + 1) = y + (k + 1 : ℕ) * π := h4.csInf_eq
  exact ⟨⟨y, hy, h5⟩, by rw [h5, h3]⟩

theorem tanRoot_zero : tanRoot 0 = 0 := rfl

theorem mul_pi_lt_tanRoot (k : ℕ) : (k + 1 : ℕ) * π < tanRoot (k + 1) := by
  obtain ⟨⟨y, hy, h⟩, -⟩ := tanRoot_succ k
  linarith [hy.1]

theorem tanRoot_lt (k : ℕ) : tanRoot k < k * π + π / 2 := by
  cases k with
  | zero => simp [tanRoot_zero, pi_pos]
  | succ k =>
    obtain ⟨⟨y, hy, h⟩, -⟩ := tanRoot_succ k
    linarith [hy.2]

theorem strictMono_tanRoot : StrictMono tanRoot := by
  refine strictMono_nat_of_lt_succ fun k => (tanRoot_lt k).trans (lt_trans ?_ (mul_pi_lt_tanRoot k))
  push_cast
  linarith [pi_pos]

theorem tanRoot_nonneg (k : ℕ) : 0 ≤ tanRoot k := strictMono_tanRoot.monotone (Nat.zero_le k)

theorem tan_tanRoot (k : ℕ) : tan (tanRoot k) = tanRoot k := by
  cases k with
  | zero => simp [tanRoot_zero]
  | succ k => exact (tanRoot_succ k).2

theorem range_tanRoot : range tanRoot = {x : ℝ | 0 ≤ x ∧ tan x = x} := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨tanRoot_nonneg k, tan_tanRoot k⟩
  · rintro ⟨h0, h⟩
    rcases h0.eq_or_lt with rfl | h0
    · exact ⟨0, rfl⟩
    obtain ⟨k, y, hy, hx⟩ := exists_of_tan_eq h0 h
    obtain ⟨⟨z, hz, h1⟩, h2⟩ := tanRoot_succ k
    refine ⟨k + 1, ?_⟩
    rw [hx, h1]
    congr 1
    refine strictMonoOn_tan_sub_id.injOn ⟨hz.1.le, hz.2⟩ ⟨hy.1.le, hy.2⟩ ?_
    have h3 : tan z = z + (k + 1 : ℕ) * π := by rw [← h1, ← h2, h1, tan_add_nat_mul_pi]
    have h4 : tan y = y + (k + 1 : ℕ) * π := by rw [← hx, ← h, hx, tan_add_nat_mul_pi]
    simp only [h3, h4]
    ring

theorem le_tanRoot (k : ℕ) : (k : ℝ) ≤ tanRoot k := by
  cases k with
  | zero => simp [tanRoot_zero]
  | succ k =>
    refine le_trans ?_ (mul_pi_lt_tanRoot k).le
    exact le_mul_of_one_le_right (by positivity) (by linarith [pi_gt_three])

theorem tanRoot_pos {k : ℕ} (hk : k ≠ 0) : 0 < tanRoot k :=
  strictMono_tanRoot (Nat.pos_of_ne_zero hk)

theorem sinc_tanRoot (k : ℕ) : sinc (tanRoot k) = cos (tanRoot k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [tanRoot_zero]
  have h := tanRoot_pos hk
  have h1 := tan_tanRoot k
  have h2 : cos (tanRoot k) ≠ 0 := fun h2 => by
    rw [tan_eq_sin_div_cos, h2, div_zero] at h1
    exact h.ne h1
  rw [tan_eq_sin_div_cos, div_eq_iff h2] at h1
  rw [sinc_of_ne_zero h.ne', div_eq_iff h.ne', h1, mul_comm]

/-- `sinc β = cos β` for `β ≥ 0` only if `β` is one of the numbers `β_k`. -/
theorem exists_tanRoot_eq {b : ℝ} (hb : 0 ≤ b) (h : sinc b = cos b) : ∃ k, tanRoot k = b := by
  have h1 : b ∈ range tanRoot := by
    rw [range_tanRoot]
    refine ⟨hb, ?_⟩
    rcases hb.eq_or_lt with rfl | hb
    · simp
    rw [sinc_of_ne_zero hb.ne', div_eq_iff hb.ne'] at h
    have h2 : cos b ≠ 0 := fun h2 => by
      have := sin_sq_add_cos_sq b
      rw [h, h2] at this
      norm_num at this
    rw [tan_eq_sin_div_cos, h, mul_div_cancel_left₀ _ h2]
  exact h1

theorem contDiff_sinc : ContDiff ℝ ⊤ sinc := by
  refine contDiff_iff_contDiffAt.2 fun x => AnalyticAt.contDiffAt ?_
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨p, hp⟩ := analyticAt_sin (x := 0)
    rw [sinc_eq_dslope]
    exact ⟨_, hp.dslope_fslope⟩
  · refine (analyticAt_sin.div analyticAt_id hx).congr ?_
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp [sinc_of_ne_zero hy]

theorem mul_sinc (x : ℝ) : x * sinc x = sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

/-- `S(r) = r sinc (b r)`, that is `sin (b r) / b`. -/
noncomputable def sineFun (b r : ℝ) : ℝ := r * sinc (b * r)

theorem mul_sineFun (b r : ℝ) : b * sineFun b r = sin (b * r) := by
  rw [sineFun, ← mul_assoc, mul_sinc]

theorem hasDerivAt_sineFun (b r : ℝ) : HasDerivAt (sineFun b) (cos (b * r)) r := by
  rcases eq_or_ne b 0 with rfl | hb
  · have : sineFun 0 = id := by ext; simp [sineFun]
    simpa [this] using hasDerivAt_id r
  · have h1 : sineFun b = fun r => b⁻¹ * sin (b * r) := by
      ext r
      rw [← mul_sineFun, inv_mul_cancel_left₀ hb]
    have h2 : HasDerivAt (fun r => b * r) b r := by simpa using (hasDerivAt_id r).const_mul b
    rw [h1]
    exact (h2.sin.const_mul b⁻¹).congr_deriv (by field_simp)

theorem hasDerivAt_cos_mul (b r : ℝ) :
    HasDerivAt (fun r => cos (b * r)) (-(b ^ 2 * sineFun b r)) r := by
  have h2 : HasDerivAt (fun r => b * r) b r := by simpa using (hasDerivAt_id r).const_mul b
  exact h2.cos.congr_deriv (by rw [← mul_sineFun]; ring)

@[fun_prop]
theorem continuous_sineFun (b : ℝ) : Continuous (sineFun b) := by
  unfold sineFun
  fun_prop

theorem sq_add_sq_sineFun (b r : ℝ) : cos (b * r) ^ 2 + b ^ 2 * sineFun b r ^ 2 = 1 := by
  rw [← mul_pow, mul_sineFun, cos_sq_add_sin_sq]

theorem sineFun_tanRoot_one (k : ℕ) : sineFun (tanRoot k) 1 = cos (tanRoot k * 1) := by
  rw [sineFun, mul_one, one_mul, sinc_tanRoot]

/-! ### `β₁` is the first zero of `J_{3/2}` -/

open Complex in
theorem regularizedHGFun_three_halves (x : ℝ) :
    regularizedHGFun 0 {(3 / 2 : ℂ)} (-(x / 2) ^ 2) = (2 / √π : ℝ) * (Real.sinc x : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 : Complex.Gamma (3 / 2) = (√π / 2 : ℝ) := by
      have := Complex.Gamma_add_one (1 / 2) (by norm_num)
      rw [show (1 / 2 + 1 : ℂ) = 3 / 2 by norm_num, Complex.Gamma_one_half_eq] at this
      rw [this, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow pi_pos.le, ← Real.sqrt_eq_rpow]
      push_cast
      ring
    simp [regularizedHGFunCoeff, h1]
  have h1 := Complex.hasSum_sin (x : ℂ)
  have h2 : regularizedHGFun 0 {(3 / 2 : ℂ)} (-(x / 2) ^ 2) =
      ∑' n : ℕ, (-(x / 2) ^ 2 : ℂ) ^ n * regularizedHGFunCoeff 0 {(3 / 2 : ℂ)} n := by
    simp [regularizedHGFun, FormalMultilinearSeries.sum]
  have hpi : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 pi_pos).ne'
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have h3 (n : ℕ) : (-(x / 2) ^ 2 : ℂ) ^ n * regularizedHGFunCoeff 0 {(3 / 2 : ℂ)} n =
      2 / (√π : ℝ) / x * ((-1) ^ n * (x : ℂ) ^ (2 * n + 1) / (2 * n + 1).factorial) := by
    have h4 := Complex.Gamma_mul_Gamma_add_half (n + 1)
    rw [Complex.Gamma_nat_eq_factorial, show (2 * (n + 1) : ℂ) = (2 * n + 1 : ℕ) + 1 by
      push_cast; ring, Complex.Gamma_nat_eq_factorial,
      show (1 - ((2 * n + 1 : ℕ) + 1) : ℂ) = -((2 * n + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_neg, Complex.cpow_natCast] at h4
    have h5 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h6 : ((2 * n + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (2 * n + 1).factorial_ne_zero
    have h7 : (3 / 2 + n : ℂ) = n + 1 + 1 / 2 := by ring
    have h8 : regularizedHGFunCoeff 0 {(3 / 2 : ℂ)} n =
        ((2 * n + 1).factorial * (2 ^ (2 * n + 1))⁻¹ * (√π : ℝ) : ℂ)⁻¹ := by
      rw [← h4]
      simp [regularizedHGFunCoeff, h7]
    rw [h8]
    have h9 : (-(x / 2) ^ 2 : ℂ) ^ n = (-1) ^ n * x ^ (2 * n) / 2 ^ (2 * n) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, div_pow, mul_div_assoc]
    rw [h9]
    field_simp
    ring
  rw [h2, tsum_congr h3, tsum_mul_left, h1.tsum_eq, Real.sinc_of_ne_zero hx]
  push_cast
  field_simp

theorem besselJ_three_halves_eq_zero_iff {x : ℝ} (hx : 0 < x) :
    Complex.besselJ ((3 : ℕ) / 2) x = 0 ↔ sinc x = cos x := by
  have h1 : HasDerivAt (fun y : ℝ => Complex.regularizedHGFun 0 {(3 / 2 : ℂ)} (-(y / 2) ^ 2))
      (Complex.regularizedHGFun 0 {(5 / 2 : ℂ)} (-(x / 2) ^ 2) * (-(x / 2))) x := by
    have h2 : HasDerivAt (Complex.regularizedHGFun 0 {(3 / 2 : ℂ)})
        (Complex.regularizedHGFun 0 {(5 / 2 : ℂ)} (-((x : ℂ) / 2) ^ 2)) (-((x : ℂ) / 2) ^ 2) := by
      have := Complex.hasDerivAt_regularizedHGFun (a := 0) (b := {(3 / 2 : ℂ)})
        (z := -((x : ℂ) / 2) ^ 2) (by simp)
      norm_num at this
      exact this
    have h3 : HasDerivAt (fun y : ℂ => -(y / 2) ^ 2) (-((x : ℂ) / 2)) x := by
      have := (((hasDerivAt_id (x : ℂ)).div_const 2).pow 2).neg
      refine this.congr_deriv ?_
      simp
      ring
    exact (h2.comp (x : ℂ) h3).comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => ((2 / √π * sinc y : ℝ) : ℂ))
      ((2 / √π * ((cos x - sinc x) / x) : ℝ) : ℂ) x := by
    refine HasDerivAt.ofReal_comp ?_
    refine HasDerivAt.const_mul _ ?_
    have h3 := (hasDerivAt_sin x).div (hasDerivAt_id x) hx.ne'
    refine (h3.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [eventually_ne_nhds hx.ne'] with y hy
      simp [sinc_of_ne_zero hy]
    · simp only [id, sinc_of_ne_zero hx.ne']
      field_simp
  have h3 : (fun y : ℝ => Complex.regularizedHGFun 0 {(3 / 2 : ℂ)} (-(y / 2) ^ 2)) =
      fun y : ℝ => ((2 / √π * sinc y : ℝ) : ℂ) := by
    ext y
    rw [regularizedHGFun_three_halves]
    push_cast
    ring
  rw [h3] at h1
  have h4 := h1.unique h2
  have h5 : Complex.besselJ ((3 : ℕ) / 2) x = (x / 2 : ℂ) ^ ((3 : ℕ) / 2 : ℂ) *
      Complex.regularizedHGFun 0 {(5 / 2 : ℂ)} (-(x / 2) ^ 2) := by
    rw [Complex.besselJ_def]
    norm_num
  have hx' : (x / 2 : ℂ) ≠ 0 := by
    have : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    simp [this]
  have h6 : (x / 2 : ℂ) ^ ((3 : ℕ) / 2 : ℂ) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hx.ne']
  have hpi : (2 / √π : ℝ) ≠ 0 := (div_pos two_pos (Real.sqrt_pos.2 pi_pos)).ne'
  rw [h5, mul_eq_zero, or_iff_right h6]
  constructor
  · intro h7
    rw [h7, zero_mul] at h4
    have h8 : 2 / √π * ((cos x - sinc x) / x) = 0 := by exact_mod_cast h4.symm
    rcases mul_eq_zero.1 h8 with h9 | h9
    · exact absurd h9 hpi
    · rcases div_eq_zero_iff.1 h9 with h9 | h9
      · linarith
      · exact absurd h9 hx.ne'
  · intro h7
    rw [h7, sub_self, zero_div, mul_zero, Complex.ofReal_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_right (neg_ne_zero.2 hx')

theorem tanRoot_one : tanRoot 1 = besselZero 3 := by
  refine Eq.symm (IsLeast.csInf_eq ⟨⟨tanRoot_pos one_ne_zero, ?_⟩, fun x ⟨hx, h⟩ => ?_⟩)
  · rw [besselJ_three_halves_eq_zero_iff (tanRoot_pos one_ne_zero), sinc_tanRoot]
  · rw [besselJ_three_halves_eq_zero_iff hx] at h
    obtain ⟨k, rfl⟩ := exists_tanRoot_eq hx.le h
    refine strictMono_tanRoot.monotone (Nat.one_le_iff_ne_zero.2 ?_)
    rintro rfl
    exact hx.ne rfl

/-! ### The measure `3r² dr` -/

/-- The measure `3r² dr` on `(0, 1]`: the law of the distance of a uniform point of the unit ball of
`ℝ³` to the centre. -/
noncomputable def radial : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun r => ENNReal.ofReal (3 * r ^ 2)

theorem integral_radial (f : ℝ → ℝ) :
    ∫ r, f r ∂radial = ∫ r in (0 : ℝ)..1, f r * (3 * r ^ 2) := by
  rw [radial, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity), mul_comm]

theorem lintegral_radial {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f r ∂radial = ∫⁻ r in Ioc 0 1, ENNReal.ofReal (3 * r ^ 2) * f r := by
  rw [radial, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl

theorem integrable_radial_iff {f : ℝ → ℝ} :
    Integrable f radial ↔ IntervalIntegrable (fun r => f r * (3 * r ^ 2)) volume 0 1 := by
  rw [radial, integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn]
  refine integrable_congr (.of_forall fun r => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity), mul_comm]

instance : IsProbabilityMeasure radial := by
  refine ⟨?_⟩
  rw [radial, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul]
  · norm_num
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  · exact .of_forall fun r => by positivity

theorem radial_absolutelyContinuous : radial ≪ volume.restrict (Ioc 0 1) :=
  withDensity_absolutelyContinuous _ _

theorem ae_radial_iff {p : ℝ → Prop} : (∀ᵐ r ∂radial, p r) ↔ ∀ᵐ r, r ∈ Ioo (0 : ℝ) 1 → p r := by
  rw [radial, ae_withDensity_iff (by fun_prop), ae_restrict_iff' measurableSet_Ioc]
  have h1 : ∀ᵐ r : ℝ, r ≠ 1 := by simp [ae_iff, measure_singleton]
  constructor
  · intro h
    filter_upwards [h] with r hr h2
    refine hr (Ioo_subset_Ioc_self h2) ?_
    have := h2.1
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  · intro h
    filter_upwards [h, h1] with r hr h2 h3 _
    exact hr ⟨h3.1, h3.2.lt_of_ne h2⟩

theorem ae_mem_radial : ∀ᵐ r ∂radial, r ∈ Ioo (0 : ℝ) 1 := ae_radial_iff.2 (by simp)

/-- Measurable functions that are bounded on `(0, 1)` are in all `L^p (3r² dr)`. -/
theorem memLp_radial {f : ℝ → ℝ} (hf : AEStronglyMeasurable f radial) {C : ℝ}
    (hC : ∀ r ∈ Ioo (0 : ℝ) 1, |f r| ≤ C) (p : ℝ≥0∞) : MemLp f p radial :=
  MemLp.of_bound hf C (ae_mem_radial.mono fun r hr => hC r hr)

theorem memLp_radial_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p radial := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact memLp_radial hf.aestronglyMeasurable (fun r hr => hC r (Ioo_subset_Icc_self hr)) p

/-! ### The functions `F_k` -/

/-- `F_k(r) = sin (β_k r) / (β_k r)`. -/
noncomputable def F (k : ℕ) (r : ℝ) : ℝ := sinc (tanRoot k * r)

/-- `N_k = ∫ F_k² 3r² dr`. -/
noncomputable def N (k : ℕ) : ℝ := ∫ r in (0 : ℝ)..1, F k r ^ 2 * (3 * r ^ 2)

theorem F_zero_left (r : ℝ) : F 0 r = 1 := by simp [F, tanRoot_zero]

theorem F_zero_right (k : ℕ) : F k 0 = 1 := by simp [F]

theorem abs_F_le_one (k : ℕ) (r : ℝ) : |F k r| ≤ 1 := abs_sinc_le_one _

theorem contDiff_F (k : ℕ) : ContDiff ℝ ⊤ (F k) :=
  contDiff_sinc.comp (contDiff_const.mul contDiff_id)

@[fun_prop]
theorem continuous_F (k : ℕ) : Continuous (F k) := (contDiff_F k).continuous

theorem mul_F (k : ℕ) (r : ℝ) : r * F k r = sineFun (tanRoot k) r := rfl

theorem contDiff_deriv_F (k : ℕ) : ContDiff ℝ ⊤ (deriv (F k)) :=
  ((contDiff_succ_iff_deriv (n := ⊤)).1 (by simpa using contDiff_F k)).2.2

@[fun_prop]
theorem continuous_deriv_F (k : ℕ) : Continuous (deriv (F k)) := (contDiff_deriv_F k).continuous

theorem hasDerivAt_F (k : ℕ) (r : ℝ) : HasDerivAt (F k) (deriv (F k) r) r :=
  ((contDiff_F k).differentiable (by simp) r).hasDerivAt

theorem F_add_mul_deriv (k : ℕ) (r : ℝ) : F k r + r * deriv (F k) r = cos (tanRoot k * r) := by
  have h1 : HasDerivAt (sineFun (tanRoot k)) (1 * F k r + r * deriv (F k) r) r :=
    (hasDerivAt_id r).mul (hasDerivAt_F k r)
  rw [← h1.unique (hasDerivAt_sineFun _ r), one_mul]

/-- The Neumann condition at `1`. -/
theorem deriv_F_one (k : ℕ) : deriv (F k) 1 = 0 := by
  have h1 := F_add_mul_deriv k 1
  have h2 := sineFun_tanRoot_one k
  have h3 := mul_F k 1
  linarith

/-- `(3r² F')' = -β² 3r² F`. -/
theorem hasDerivAt_flux (k : ℕ) (r : ℝ) : HasDerivAt (fun r => 3 * r ^ 2 * deriv (F k) r)
    (-(tanRoot k ^ 2 * (F k r * (3 * r ^ 2)))) r := by
  have h1 : (fun r => 3 * r ^ 2 * deriv (F k) r) =
      fun r => 3 * (r * cos (tanRoot k * r) - sineFun (tanRoot k) r) := by
    ext r
    rw [← F_add_mul_deriv, ← mul_F]
    ring
  rw [h1]
  refine ((((hasDerivAt_id r).mul (hasDerivAt_cos_mul (tanRoot k) r)).sub
    (hasDerivAt_sineFun _ r)).const_mul 3).congr_deriv ?_
  rw [← mul_F]
  simp only [id]
  ring

/-- `F'' + (2 / r) F' = -β² F`. -/
theorem mul_deriv_deriv_F (k : ℕ) (r : ℝ) :
    r * deriv (deriv (F k)) r + 2 * deriv (F k) r = -(tanRoot k ^ 2 * (r * F k r)) := by
  have h1 : HasDerivAt (deriv (F k)) (deriv (deriv (F k)) r) r :=
    ((contDiff_deriv_F k).differentiable (by simp) r).hasDerivAt
  have h2 := (hasDerivAt_F k r).add ((hasDerivAt_id r).mul h1)
  have h3 : F k + id * deriv (F k) = fun r => cos (tanRoot k * r) := by
    ext r
    exact F_add_mul_deriv k r
  rw [h3] at h2
  have h4 := h2.unique (hasDerivAt_cos_mul (tanRoot k) r)
  rw [← mul_F] at h4
  simp only [id] at h4
  linarith

theorem F_orthogonal {k l : ℕ} (h : k ≠ l) :
    ∫ r in (0 : ℝ)..1, F k r * F l r * (3 * r ^ 2) = 0 := by
  set b := tanRoot k
  set d := tanRoot l
  have h1 (r : ℝ) : HasDerivAt
      (fun r => 3 * (sineFun b r * cos (d * r) - cos (b * r) * sineFun d r))
      ((b ^ 2 - d ^ 2) * (F k r * F l r * (3 * r ^ 2))) r := by
    refine ((((hasDerivAt_sineFun b r).mul (hasDerivAt_cos_mul d r)).sub
      ((hasDerivAt_cos_mul b r).mul (hasDerivAt_sineFun d r))).const_mul 3).congr_deriv ?_
    rw [← mul_F, ← mul_F]
    ring
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun r _ => h1 r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [sineFun_tanRoot_one, sineFun_tanRoot_one, intervalIntegral.integral_const_mul] at h2
  have h3 : b ^ 2 - d ^ 2 ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h3 => h (strictMono_tanRoot.injective
      ((sq_eq_sq₀ (tanRoot_nonneg k) (tanRoot_nonneg l)).1 h3))
  refine (mul_eq_zero.1 (h2.trans ?_)).resolve_left h3
  simp only [sineFun, b, d]
  ring

theorem one_add_sq_mul_F_one_sq (k : ℕ) : (1 + tanRoot k ^ 2) * F k 1 ^ 2 = 1 := by
  have h1 := sq_add_sq_sineFun (tanRoot k) 1
  rw [← sineFun_tanRoot_one, ← mul_F] at h1
  linarith

theorem N_zero : N 0 = 1 := by
  simp only [N, F_zero_left]
  simp
  norm_num

theorem N_of_ne_zero {k : ℕ} (hk : k ≠ 0) : N k = 3 / (2 * (1 + tanRoot k ^ 2)) := by
  set b := tanRoot k
  have h1 (r : ℝ) : HasDerivAt (fun r => 3 / 2 * (r - sineFun b r * cos (b * r)))
      (b ^ 2 * (F k r ^ 2 * (3 * r ^ 2))) r := by
    refine (((hasDerivAt_id r).sub ((hasDerivAt_sineFun b r).mul
      (hasDerivAt_cos_mul b r))).const_mul (3 / 2)).congr_deriv ?_
    have := sq_add_sq_sineFun b r
    have h2 := mul_F k r
    have h3 : F k r ^ 2 * (3 * r ^ 2) = 3 * sineFun b r ^ 2 := by rw [← h2]; ring
    rw [h3]
    linear_combination -3 / 2 * this
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun r _ => h1 r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at h2
  have h3 : b ^ 2 * N k = 3 / 2 * (1 - F k 1 ^ 2) := by
    rw [N, h2, ← sineFun_tanRoot_one, ← mul_F]
    simp [sineFun]
    ring
  have h4 := one_add_sq_mul_F_one_sq k
  have h5 : 0 < b := tanRoot_pos hk
  have h6 : F k 1 ^ 2 = 1 / (1 + b ^ 2) := by
    rw [eq_div_iff (by positivity)]
    linarith
  rw [h6] at h3
  have h7 : N k = 3 / 2 * (1 - 1 / (1 + b ^ 2)) / b ^ 2 := by
    rw [eq_div_iff (by positivity)]
    linarith
  rw [h7]
  field_simp
  ring

theorem N_pos (k : ℕ) : 0 < N k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [N_zero]
  · rw [N_of_ne_zero hk]
    positivity

theorem one_div_N_le (k : ℕ) : 1 / N k ≤ 1 + tanRoot k ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [N_zero, tanRoot_zero]
  · rw [N_of_ne_zero hk, one_div_div, div_le_iff₀ (by norm_num)]
    nlinarith [sq_nonneg (tanRoot k)]

section

/-- The kernel `K` of formula (5.1). -/
noncomputable def kernel (s t r : ℝ) : ℝ :=
  if 0 < s ∧ s ≤ 1 ∧ 0 < t ∧ t ≤ 1 ∧ 0 < r ∧ r ≤ 1 ∧ |s - t| ≤ r ∧ r ≤ s + t then
    if s + t + r < 2 then 1 / (6 * s * t * r) else exp (s + t + r - 2) / (3 * s * t * r)
  else 0

theorem kernel_nonneg (s t r : ℝ) : 0 ≤ kernel s t r := by
  unfold kernel
  split_ifs with h h2
  · obtain ⟨h1, -, h2, -, h3, -⟩ := h
    positivity
  · obtain ⟨h1, -, h2, -, h3, -⟩ := h
    positivity
  · exact le_rfl

/-- The kernel is symmetric in the first two variables. -/
theorem kernel_swap_left (s t r : ℝ) : kernel t s r = kernel s t r := by
  unfold kernel
  have h : (0 < t ∧ t ≤ 1 ∧ 0 < s ∧ s ≤ 1 ∧ 0 < r ∧ r ≤ 1 ∧ |t - s| ≤ r ∧ r ≤ t + s) ↔
      (0 < s ∧ s ≤ 1 ∧ 0 < t ∧ t ≤ 1 ∧ 0 < r ∧ r ≤ 1 ∧ |s - t| ≤ r ∧ r ≤ s + t) := by
    rw [abs_sub_comm t s, add_comm t s]
    tauto
  rw [if_congr h rfl rfl, add_comm t s, mul_right_comm 6 t s, mul_right_comm 3 t s]

/-- The kernel is symmetric in the last two variables. -/
theorem kernel_swap_right (s t r : ℝ) : kernel s r t = kernel s t r := by
  unfold kernel
  have h : (0 < s ∧ s ≤ 1 ∧ 0 < r ∧ r ≤ 1 ∧ 0 < t ∧ t ≤ 1 ∧ |s - r| ≤ t ∧ t ≤ s + r) ↔
      (0 < s ∧ s ≤ 1 ∧ 0 < t ∧ t ≤ 1 ∧ 0 < r ∧ r ≤ 1 ∧ |s - t| ≤ r ∧ r ≤ s + t) := by
    simp only [abs_le]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, ⟨h7, h8⟩, h9⟩ <;>
      exact ⟨h1, h2, h5, h6, h3, h4, ⟨by linarith, by linarith⟩, by linarith⟩
  rw [if_congr h rfl rfl, add_right_comm s r t, mul_right_comm (6 * s) r t,
    mul_right_comm (3 * s) r t]

theorem kernel_rotate (s t r : ℝ) : kernel t r s = kernel s t r := by
  rw [kernel_swap_right, kernel_swap_left]

theorem mem_of_kernel_ne_zero {s t r : ℝ} (h : kernel s t r ≠ 0) :
    s ∈ Ioc 0 1 ∧ t ∈ Ioc 0 1 ∧ r ∈ Ioc 0 1 ∧ |s - t| ≤ r ∧ r ≤ s + t := by
  unfold kernel at h
  split_ifs at h with h1
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h1
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h1
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩
  · exact absurd rfl h

theorem kernel_le {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    kernel s t r ≤ exp 1 * (s⁻¹ * t⁻¹ * r⁻¹) := by
  have he : 1 ≤ exp 1 := one_le_exp zero_le_one
  have h0 : 0 < s⁻¹ * t⁻¹ * r⁻¹ := by positivity
  unfold kernel
  split_ifs with h h2
  · have : 1 / (6 * s * t * r) = 1 / 6 * (s⁻¹ * t⁻¹ * r⁻¹) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) h0.le
  · have : exp (s + t + r - 2) / (3 * s * t * r) =
      exp (s + t + r - 2) / 3 * (s⁻¹ * t⁻¹ * r⁻¹) := by field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ h0.le
    have h3 : exp (s + t + r - 2) ≤ exp 1 :=
      exp_le_exp.2 (by linarith [h.2.1, h.2.2.2.1, h.2.2.2.2.2.1])
    linarith [exp_pos (s + t + r - 2)]
  · positivity

@[fun_prop]
theorem measurable_kernel : Measurable fun q : ℝ × ℝ × ℝ => kernel q.1 q.2.1 q.2.2 := by
  unfold kernel
  refine Measurable.ite ?_ (Measurable.ite ?_ (by fun_prop) (by fun_prop)) measurable_const
  · measurability
  · exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem Measurable.kernel {α : Type*} [MeasurableSpace α] {f g h : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) : Measurable fun x => kernel (f x) (g x) (h x) :=
  measurable_kernel.comp (hf.prodMk (hg.prodMk hh))

/-! ### Integrals with the kernel -/

private theorem integral_eq_of_eqOn_Ioo {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hv : IntervalIntegrable v volume a b) (h : ∀ r ∈ Ioo a b, u r = v r) :
    IntervalIntegrable u volume a b ∧ ∫ r in a..b, u r = ∫ r in a..b, v r := by
  have h1 : ∀ᵐ r ∂volume.restrict (uIoc a b), v r = u r := by
    rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr => (h r hr).symm
  refine ⟨hv.congr_ae h1, ?_⟩
  refine intervalIntegral.integral_congr_ae_restrict ?_
  exact h1.mono fun r hr => hr.symm

variable {s t : ℝ} {f g : ℝ → ℝ}

/-- The integral against `K(s, t, r) 3r² dr` for `s + t ≤ 1`. -/
theorem integral_mul_kernel_of_le (hs : 0 < s) (ht : 0 < t) (h : s + t ≤ 1) (hf : Continuous f) :
    ∫ r in (0 : ℝ)..1, (if s + t + r < 2 then f r else g r) * kernel s t r * (3 * r ^ 2) =
      1 / (2 * s * t) * ∫ r in |s - t|..(s + t), r * f r := by
  have h0 : 0 ≤ |s - t| := abs_nonneg _
  have h1 : |s - t| ≤ s + t := abs_le.2 ⟨by linarith, by linarith⟩
  set u := fun r => (if s + t + r < 2 then f r else g r) * kernel s t r * (3 * r ^ 2)
  obtain ⟨i1, e1⟩ := integral_eq_of_eqOn_Ioo (u := u) (v := fun _ => 0) h0
    (by simp) fun r hr => by
      have : kernel s t r = 0 := by
        by_contra h2
        linarith [(mem_of_kernel_ne_zero h2).2.2.2.1, hr.2]
      simp [u, this]
  obtain ⟨i2, e2⟩ := integral_eq_of_eqOn_Ioo (u := u) (v := fun r => 1 / (2 * s * t) * (r * f r)) h1
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun r hr => by
      have h2 : 0 < r := h0.trans_lt hr.1
      have h3 : s + t + r < 2 := by linarith [hr.2]
      simp only [u, kernel, ite_eq_left h3]
      rw [ite_eq_left ⟨hs, by linarith, ht, by linarith, h2, by linarith [hr.2], hr.1.le, hr.2.le⟩]
      field_simp
      ring
  obtain ⟨i3, e3⟩ := integral_eq_of_eqOn_Ioo (u := u) (v := fun _ => 0) h
    (by simp) fun r hr => by
      have : kernel s t r = 0 := by
        by_contra h2
        linarith [(mem_of_kernel_ne_zero h2).2.2.2.2, hr.1]
      simp [u, this]
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2, e3,
    intervalIntegral.integral_const_mul]
  simp

/-- The integral against `K(s, t, r) 3r² dr` for `s + t > 1`. -/
theorem integral_mul_kernel_of_lt (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) (h : 1 < s + t)
    (hf : Continuous f) (hg : Continuous g) :
    ∫ r in (0 : ℝ)..1, (if s + t + r < 2 then f r else g r) * kernel s t r * (3 * r ^ 2) =
      1 / (2 * s * t) * (∫ r in |s - t|..(2 - s - t), r * f r) +
        1 / (s * t) * ∫ r in (2 - s - t)..1, r * g r * exp (r - (2 - s - t)) := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  have h0 : 0 ≤ |s - t| := abs_nonneg _
  have h1 : |s - t| ≤ 2 - s - t := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : 2 - s - t ≤ 1 := by linarith
  set u := fun r => (if s + t + r < 2 then f r else g r) * kernel s t r * (3 * r ^ 2)
  obtain ⟨i1, e1⟩ := integral_eq_of_eqOn_Ioo (u := u) (v := fun _ => 0) h0
    (by simp) fun r hr => by
      have : kernel s t r = 0 := by
        by_contra h2
        linarith [(mem_of_kernel_ne_zero h2).2.2.2.1, hr.2]
      simp [u, this]
  obtain ⟨i2, e2⟩ := integral_eq_of_eqOn_Ioo (u := u) (v := fun r => 1 / (2 * s * t) * (r * f r)) h1
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun r hr => by
      have h2 : 0 < r := h0.trans_lt hr.1
      have h3 : s + t + r < 2 := by linarith [hr.2]
      simp only [u, kernel, ite_eq_left h3]
      rw [ite_eq_left ⟨hs0, hs1, ht0, ht1, h2, by linarith [hr.2], hr.1.le, by linarith [hr.2]⟩]
      field_simp
      ring
  obtain ⟨i3, e3⟩ := integral_eq_of_eqOn_Ioo (u := u)
    (v := fun r => 1 / (s * t) * (r * g r * exp (r - (2 - s - t)))) h4
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun r hr => by
      have h2 : 0 < r := (h0.trans h1).trans_lt hr.1
      have h3 : ¬ s + t + r < 2 := by linarith [hr.1]
      simp only [u, kernel, ite_eq_right h3]
      rw [ite_eq_left ⟨hs0, hs1, ht0, ht1, h2, hr.2.le, h1.trans hr.1.le, by linarith [hr.2]⟩,
        show s + t + r - 2 = r - (2 - s - t) by ring]
      field_simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2, e3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp

/-- The product formula for `s, t ∈ (0, 1]`. -/
theorem integral_F_mul_kernel' (k : ℕ) (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫ r in (0 : ℝ)..1, F k r * kernel s t r * (3 * r ^ 2) = F k s * F k t := by
  set b := tanRoot k
  have h0 : ∫ r in (0 : ℝ)..1, F k r * kernel s t r * (3 * r ^ 2) = ∫ r in (0 : ℝ)..1,
      (if s + t + r < 2 then F k r else F k r) * kernel s t r * (3 * r ^ 2) := by
    simp only [ite_self]
  have hS : ∫ r in |s - t|..(s + t), r * F k r = 2 * (sineFun b s * sineFun b t) := by
    simp only [mul_F]
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [b, sineFun, tanRoot_zero, zero_mul, sinc_zero, mul_one, integral_id, sq_abs]
      ring
    · have hb : b ≠ 0 := (tanRoot_pos hk).ne'
      have h1 (r : ℝ) : HasDerivAt (fun r => -(cos (b * r) / b ^ 2)) (sineFun b r) r :=
        ((hasDerivAt_cos_mul b r).div_const _).neg.congr_deriv (by field_simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h1 r)
        ((continuous_sineFun b).intervalIntegrable _ _)]
      have h2 : cos (b * |s - t|) = cos (b * s - b * t) := by
        rw [← cos_abs, abs_mul, abs_abs, ← abs_mul, cos_abs, mul_sub]
      have h3 : sineFun b s * sineFun b t = sin (b * s) * sin (b * t) / b ^ 2 := by
        rw [← mul_sineFun, ← mul_sineFun]
        field_simp
      rw [h2, h3, mul_add, cos_add, cos_sub]
      ring
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  rw [h0]
  rcases le_or_gt (s + t) 1 with h | h
  · rw [integral_mul_kernel_of_le hs0 ht0 h (continuous_F k), hS, ← mul_F, ← mul_F]
    field_simp
  · rw [integral_mul_kernel_of_lt ⟨hs0, hs1⟩ ⟨ht0, ht1⟩ h (continuous_F k) (continuous_F k)]
    set x := 2 - s - t
    -- the second integral
    have h1 (r : ℝ) : HasDerivAt
        (fun r => (sineFun b r - cos (b * r)) * exp (r - x) / (1 + b ^ 2))
        (r * F k r * exp (r - x)) r := by
      have h2 : HasDerivAt (fun r => exp (r - x)) (exp (r - x)) r := by
        simpa using ((hasDerivAt_id r).sub_const x).exp
      refine ((((hasDerivAt_sineFun b r).sub (hasDerivAt_cos_mul b r)).mul h2).div_const
        (1 + b ^ 2)).congr_deriv ?_
      have : (1 + b ^ 2) ≠ 0 := by positivity
      rw [mul_F, Pi.sub_apply]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := 1) (fun r _ => h1 r)
      (Continuous.intervalIntegrable (by fun_prop) _ _), sineFun_tanRoot_one]
    -- the first integral
    have h2 : (∫ r in |s - t|..x, r * F k r) = 2 * (sineFun b s * sineFun b t) -
        ∫ r in x..(s + t), r * F k r := by
      rw [← hS, eq_sub_iff_add_eq]
      exact intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h3 : ∫ r in x..(s + t), r * F k r = 2 * (cos (b * x) - sineFun b x) / (1 + b ^ 2) := by
      simp only [mul_F]
      have hst : s + t = 2 - x := by ring
      rw [hst]
      rcases eq_or_ne k 0 with rfl | hk
      · simp only [b, sineFun, tanRoot_zero, zero_mul, sinc_zero, mul_one, integral_id, cos_zero]
        ring
      · have hb : 0 < b := tanRoot_pos hk
        have h1 (r : ℝ) : HasDerivAt (fun r => -(cos (b * r) / b ^ 2)) (sineFun b r) r :=
          ((hasDerivAt_cos_mul b r).div_const _).neg.congr_deriv (by field_simp)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h1 r)
          ((continuous_sineFun b).intervalIntegrable _ _)]
        have h4 : sin b = b * cos b := by
          have := sineFun_tanRoot_one k
          have h5 := mul_sineFun b 1
          rw [mul_one] at h5 this
          rw [← h5, ← this]
        have h5 : cos b ^ 2 * (1 + b ^ 2) = 1 := by
          have := sin_sq_add_cos_sq b
          rw [h4] at this
          linarith
        have h6 : sineFun b x = sin (b * x) / b := by
          rw [← mul_sineFun]
          field_simp
        have h7 : cos (b * (2 - x)) =
            cos b ^ 2 * ((1 - b ^ 2) * cos (b * x) + 2 * b * sin (b * x)) := by
          rw [mul_sub, cos_sub, mul_comm b 2, cos_two_mul', sin_two_mul, h4]
          ring
        have h8 : cos b ^ 2 = 1 / (1 + b ^ 2) := by
          rw [eq_div_iff (by positivity)]
          exact h5
        rw [h6, h7, h8]
        field_simp
        ring
    rw [h2, h3, ← mul_F, ← mul_F, sub_self, zero_mul, zero_div, zero_sub, sub_self, exp_zero]
    have : (1 + b ^ 2) ≠ 0 := by positivity
    field_simp
    ring

theorem integral_kernel' (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫ r in (0 : ℝ)..1, kernel s t r * (3 * r ^ 2) = 1 := by
  simpa [F_zero_left] using integral_F_mul_kernel' 0 hs ht

/-- **Proposition 5.5 (a).** -/
theorem integral_kernel {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫ r in (0 : ℝ)..1, kernel s t r * (3 * r ^ 2) = 1 :=
  integral_kernel' (Ioo_subset_Ioc_self hs) (Ioo_subset_Ioc_self ht)

/-- **Proposition 5.5 (b)**, the product formula. -/
theorem integral_F_mul_kernel (k : ℕ) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫ r in (0 : ℝ)..1, F k r * kernel s t r * (3 * r ^ 2) = F k s * F k t :=
  integral_F_mul_kernel' k (Ioo_subset_Ioc_self hs) (Ioo_subset_Ioc_self ht)

end

/-- The kernel is a probability density in `r`. -/
theorem lintegral_kernel {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫⁻ r, ENNReal.ofReal (kernel s t r) ∂radial = 1 := by
  have h1 := integral_kernel' hs ht
  rw [← integral_radial] at h1
  have h2 : Integrable (kernel s t) radial := by
    by_contra h2
    rw [integral_undef h2] at h1
    exact zero_ne_one h1
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun r => kernel_nonneg _ _ _), h1,
    ENNReal.ofReal_one]

theorem integrable_kernel {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    Integrable (kernel s t) radial := by
  have h1 := integral_kernel' hs ht
  rw [← integral_radial] at h1
  by_contra h2
  rw [integral_undef h2] at h1
  exact zero_ne_one h1

theorem ae_mem_radial_prod : ∀ᵐ z ∂radial.prod radial, z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae ae_mem_radial).and
    (Measure.quasiMeasurePreserving_snd.ae ae_mem_radial)

/-- For given `r` the kernel is integrable in `(s, t)`. -/
theorem lintegral_lintegral_kernel {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∫⁻ z, ENNReal.ofReal (kernel z.1 z.2 r) ∂radial.prod radial = 1 := by
  rw [lintegral_prod _ (by fun_prop)]
  have h1 : ∀ᵐ s ∂radial, ∫⁻ t, ENNReal.ofReal (kernel s t r) ∂radial = 1 := by
    filter_upwards [ae_mem_radial] with s hs
    simp_rw [← kernel_swap_right s _ r]
    exact lintegral_kernel (Ioo_subset_Ioc_self hs) hr
  rw [lintegral_congr_ae h1]
  simp

theorem integrable_kernel_prod {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    Integrable (fun z : ℝ × ℝ => kernel z.1 z.2 r) (radial.prod radial) := by
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z => kernel_nonneg _ _ _),
    lintegral_lintegral_kernel hr]
  exact ENNReal.one_lt_top

/-- The law `P` of the three distances. -/
noncomputable def distLaw : Measure (ℝ × ℝ × ℝ) :=
  volume.withDensity fun q =>
    ENNReal.ofReal (27 * q.1 ^ 2 * q.2.1 ^ 2 * q.2.2 ^ 2 * kernel q.1 q.2.1 q.2.2)

/-- `P` has the density `K` with respect to the product of three measures `3r² dr`. -/
theorem distLaw_eq : distLaw = (radial.prod (radial.prod radial)).withDensity
    fun q => ENNReal.ofReal (kernel q.1 q.2.1 q.2.2) := by
  set w : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) 1).indicator fun r => ENNReal.ofReal (3 * r ^ 2)
  have hw : Measurable w := Measurable.indicator (by fun_prop) measurableSet_Ioc
  have h1 : radial = volume.withDensity w := by
    rw [radial, withDensity_indicator measurableSet_Ioc]
  have h2 : radial.prod (radial.prod radial) = (volume : Measure (ℝ × ℝ × ℝ)).withDensity
      fun q => w q.1 * (w q.2.1 * w q.2.2) := by
    have h3 : SFinite (volume.withDensity w) := h1 ▸ inferInstance
    rw [h1, prod_withDensity hw hw, prod_withDensity hw (by fun_prop)]
    rfl
  rw [h2, ← withDensity_mul _ (by fun_prop) (by fun_prop), distLaw]
  congr 1
  ext q
  simp only [Pi.mul_apply]
  by_cases h : kernel q.1 q.2.1 q.2.2 = 0
  · simp [h]
  · obtain ⟨h3, h4, h5, -⟩ := mem_of_kernel_ne_zero h
    simp only [w, indicator_of_mem h3, indicator_of_mem h4, indicator_of_mem h5]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

theorem lintegral_distLaw {f : ℝ × ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂distLaw = ∫⁻ q, ENNReal.ofReal (kernel q.1 q.2.1 q.2.2) * f q
      ∂radial.prod (radial.prod radial) := by
  rw [distLaw_eq, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl

theorem integral_distLaw (f : ℝ × ℝ × ℝ → ℝ) :
    ∫ q, f q ∂distLaw = ∫ q, f q * kernel q.1 q.2.1 q.2.2 ∂radial.prod (radial.prod radial) := by
  rw [distLaw_eq, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (kernel_nonneg _ _ _), mul_comm]

theorem integrable_distLaw_iff {f : ℝ × ℝ × ℝ → ℝ} : Integrable f distLaw ↔
    Integrable (fun q => f q * kernel q.1 q.2.1 q.2.2) (radial.prod (radial.prod radial)) := by
  rw [distLaw_eq, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun q => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (kernel_nonneg _ _ _), mul_comm]

/-- `P` does not change if the first two distances are exchanged. -/
theorem map_distLaw_swap_left : distLaw.map (fun q => (q.2.1, q.1, q.2.2)) = distLaw := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (by fun_prop), lintegral_distLaw (by fun_prop), lintegral_distLaw hf,
    lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  have h1 (s : ℝ) : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (kernel s z.1 z.2) * f (z.1, s, z.2)
      ∂radial.prod radial = ∫⁻ t, ∫⁻ r, ENNReal.ofReal (kernel t s r) * f (t, s, r)
        ∂radial ∂radial := by
    rw [lintegral_prod _ (by fun_prop)]
    simp_rw [kernel_swap_left s]
  have h2 (s : ℝ) : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (kernel s z.1 z.2) * f (s, z.1, z.2)
      ∂radial.prod radial = ∫⁻ t, ∫⁻ r, ENNReal.ofReal (kernel s t r) * f (s, t, r)
        ∂radial ∂radial := lintegral_prod _ (by fun_prop)
  simp only [h1, h2]
  refine lintegral_lintegral_swap (f := fun s t => ∫⁻ r, ENNReal.ofReal (kernel t s r) *
    f (t, s, r) ∂radial) (Measurable.aemeasurable ?_)
  exact Measurable.lintegral_prod_right' (f := fun z : (ℝ × ℝ) × ℝ =>
    ENNReal.ofReal (kernel z.1.2 z.1.1 z.2) * f (z.1.2, z.1.1, z.2)) (by fun_prop)

/-- `P` does not change if the last two distances are exchanged. -/
theorem map_distLaw_swap_right : distLaw.map (fun q => (q.1, q.2.2, q.2.1)) = distLaw := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (by fun_prop), lintegral_distLaw (by fun_prop), lintegral_distLaw hf,
    lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun s => ?_
  rw [← lintegral_prod_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  simp_rw [kernel_swap_right s]

/-- **Proposition 5.5 (a)**: any two of the three distances are independent with density `3s²`. -/
theorem map_distLaw : distLaw.map (fun q => (q.1, q.2.1)) =
    ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun r => ENNReal.ofReal (3 * r ^ 2)).prod
      ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun r => ENNReal.ofReal (3 * r ^ 2)) := by
  change _ = radial.prod radial
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (by fun_prop), lintegral_distLaw (by fun_prop),
    lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_radial] with s hs
  rw [lintegral_prod _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_radial] with t ht
  rw [lintegral_mul_const _ (by fun_prop),
    lintegral_kernel (Ioo_subset_Ioc_self hs) (Ioo_subset_Ioc_self ht), one_mul]

instance : IsProbabilityMeasure distLaw := by
  have h : IsProbabilityMeasure (distLaw.map fun q => (q.1, q.2.1)) := by
    rw [map_distLaw]
    change IsProbabilityMeasure (radial.prod radial)
    infer_instance
  exact Measure.isProbabilityMeasure_of_map (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (by fun_prop)

theorem ae_distLaw : ∀ᵐ q ∂distLaw, q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2.1 ∈ Ioo (0 : ℝ) 1 ∧
    q.2.2 ∈ Ioo (0 : ℝ) 1 ∧ |q.1 - q.2.1| ≤ q.2.2 ∧ q.2.2 ≤ q.1 + q.2.1 := by
  have h1 : ∀ᵐ q ∂radial.prod (radial.prod radial), q.1 ∈ Ioo (0 : ℝ) 1 ∧
      q.2.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2.2 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae ae_mem_radial).and
      (Measure.quasiMeasurePreserving_snd.ae ae_mem_radial_prod)
  rw [distLaw_eq, ae_withDensity_iff (by fun_prop)]
  filter_upwards [h1] with q h2 h3
  have h4 : kernel q.1 q.2.1 q.2.2 ≠ 0 := fun h4 => h3 (by simp [h4])
  exact ⟨h2.1, h2.2.1, h2.2.2, (mem_of_kernel_ne_zero h4).2.2.2⟩

end ThreePoints
