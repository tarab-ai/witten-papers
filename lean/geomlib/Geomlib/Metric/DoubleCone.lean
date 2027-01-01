/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Metric.GluedCone
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The glued cone as the quotient of a double cone

Let `m ≥ 2` and `c = √(1 - 1/m²)`. The map `z ↦ (zᵐ / (m |z|^{m-1}), c (R - |z|))` rolls the disc of
radius `R` up to the cone of height `c R` over the disc of radius `R / m` in `ℂ × ℝ`. This cone and
its image under `q ↦ -q` bound a double cone, and `GluedCone m R` is the surface of the double cone
modulo `q ↦ -q`.

## Main definitions

* `GluedCone.rollUp m R`: the map from `ℂ` to `ℂ × ℝ`.
* `GluedCone.coneNorm m R`: the norm on `ℂ × ℝ` whose unit sphere is the surface of the double cone.
* `GluedCone.fold m R`: the map from the surface of the double cone to `GluedCone m R`.

## Main statements

* `GluedCone.norm_rollUp_sub_le`: rolling up does not increase the distances of `ℂ`.
* `GluedCone.exists_norm_sub_mul_le`: up to a factor near `1`, it does not decrease small distances.
* `GluedCone.exists_dist_fold_le`: at every point of the surface the local Lipschitz constant of
  `fold`, for the distance of `ℂ × ℝ`, is at most `1`.
-/

open Set Metric Filter Real
open scoped Topology

noncomputable section

namespace GluedCone

/-! ### Two points of the plane in polar coordinates -/

/-- `|sin (m x)| ≤ m |sin x|`. -/
theorem abs_sin_nat_mul_le (m : ℕ) (x : ℝ) : |sin (m * x)| ≤ m * |sin x| := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sin_add]
    calc |sin (k * x) * cos x + cos (k * x) * sin x|
        ≤ |sin (k * x)| * |cos x| + |cos (k * x)| * |sin x| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ |sin (k * x)| * 1 + 1 * |sin x| := by
          gcongr
          · exact abs_cos_le_one x
          · exact abs_cos_le_one _
      _ ≤ (k + 1) * |sin x| := by linarith

/-- The distance of two points in polar coordinates. -/
theorem norm_polar_sub_sq (ρ σ α β : ℝ) :
    ‖(ρ * Complex.exp (α * Complex.I) - σ * Complex.exp (β * Complex.I) : ℂ)‖ ^ 2 =
      (ρ - σ) ^ 2 + 4 * ρ * σ * sin ((α - β) / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 : sin ((α - β) / 2) ^ 2 = (1 - (cos α * cos β + sin α * sin β)) / 2 := by
    rw [← cos_sub, sin_sq_eq_half_sub]
    ring_nf
  rw [h1]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination ρ ^ 2 * sin_sq_add_cos_sq α + σ ^ 2 * sin_sq_add_cos_sq β

/-- For a small value of the sine the angle is at most `K` times the sine. -/
theorem abs_le_mul_abs_sin {K x : ℝ} (hK : 1 < K) (hx : |x| ≤ π / 2)
    (h : sin x ^ 2 ≤ 1 - 1 / K) : |x| ≤ K * |sin x| := by
  have hK0 : 0 < K := by linarith
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  set y := |x| with hy
  have hy0 : 0 < y := abs_pos.2 hx0
  have hs : |sin x| = sin y := by
    rw [hy, abs_sin_eq_sin_abs_of_abs_le_pi (hx.trans (by linarith [pi_pos]))]
  have hs2 : sin y ^ 2 ≤ 1 - 1 / K := by rwa [← hs, sq_abs]
  rw [hs]
  have h1 : y ≤ π / 2 * sin y := by
    have := mul_le_sin hy0.le hx
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at this
    linarith
  have h2 := sin_gt_sub_cube hy0
  have h3 : 0 ≤ sin y := by
    have : 0 ≤ 2 / π * y := by positivity
    exact this.trans (mul_le_sin hy0.le hx)
  have h4 : y ^ 2 ≤ 6 * sin y ^ 2 := by
    have h5 : π / 2 ≤ 2 := by linarith [pi_le_four]
    have h6 : y ≤ 2 * sin y := h1.trans (by gcongr)
    nlinarith
  have h7 : y * (1 / K) ≤ sin y := by
    have : y * (1 / K) ≤ y * (1 - y ^ 2 / 6) := by
      gcongr
      linarith
    nlinarith
  rw [mul_one_div, div_le_iff₀ hK0] at h7
  linarith

/-! ### Rolling up -/

/-- The height of the cone divided by the length of its edge. -/
def slope (m : ℕ) : ℝ := √(1 - 1 / (m : ℝ) ^ 2)

/-- The map that rolls up the disc to a cone. -/
def rollUp (m : ℕ) (R : ℝ) (z : ℂ) : WithLp 2 (ℂ × ℝ) :=
  WithLp.toLp 2 (z ^ m / (m * ‖z‖ ^ (m - 1)), slope m * (R - ‖z‖))

theorem slope_pos {m : ℕ} (hm : 2 ≤ m) : 0 < slope m := by
  have h1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine sqrt_pos.2 (sub_pos.2 ?_)
  rw [div_lt_one (by positivity)]
  nlinarith

theorem slope_sq (m : ℕ) [NeZero m] : slope m ^ 2 = 1 - 1 / (m : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.one_le
  refine sq_sqrt (sub_nonneg.2 ?_)
  rw [div_le_one (by positivity)]
  nlinarith

variable {m : ℕ} {R : ℝ}

@[simp] theorem rollUp_fst (z : ℂ) : (rollUp m R z).fst = z ^ m / (m * ‖z‖ ^ (m - 1)) := rfl

@[simp] theorem rollUp_snd (z : ℂ) : (rollUp m R z).snd = slope m * (R - ‖z‖) := rfl

variable [NeZero m]

theorem norm_rollUp_fst (z : ℂ) : ‖(rollUp m R z).fst‖ = ‖z‖ / m := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  rw [rollUp_fst, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, norm_norm,
    Complex.norm_natCast]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [NeZero.ne m]
  have h1 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [div_eq_div_iff (by positivity) hm, mul_comm (m : ℝ), ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel NeZero.one_le]

/-- Rolling up in polar coordinates. -/
theorem rollUp_polar {ρ : ℝ} (hρ : 0 ≤ ρ) (α : ℝ) : rollUp m R (ρ * Complex.exp (α * Complex.I)) =
    WithLp.toLp 2 ((((ρ / m : ℝ) : ℂ) * Complex.exp (((m * α : ℝ) : ℂ) * Complex.I)),
      slope m * (R - ρ)) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have h1 : ‖(ρ * Complex.exp (α * Complex.I) : ℂ)‖ = ρ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ]
  rw [rollUp, h1]
  congr 2
  rw [mul_pow, ← Complex.exp_natCast_mul]
  rcases hρ.eq_or_lt with rfl | hρ
  · simp [NeZero.ne m]
  have h2 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h3 : (ρ : ℂ) ^ m = ρ ^ (m - 1) * ρ := by
    rw [← pow_succ, Nat.sub_add_cancel NeZero.one_le]
  rw [h3]
  push_cast
  field_simp

/-- The distance of two points of the cone. -/
theorem norm_rollUp_polar_sub_sq {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (α β : ℝ) :
    ‖rollUp m R (ρ * Complex.exp (α * Complex.I)) -
      rollUp m R (σ * Complex.exp (β * Complex.I))‖ ^ 2 =
        (ρ - σ) ^ 2 + 4 * ρ * σ * (sin (m * ((α - β) / 2)) ^ 2 / (m : ℝ) ^ 2) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  rw [rollUp_polar hρ, rollUp_polar hσ, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
  rw [norm_polar_sub_sq, Real.norm_eq_abs, sq_abs,
    show slope m * (R - ρ) - slope m * (R - σ) = slope m * (σ - ρ) by ring, mul_pow, slope_sq,
    show (m * α - m * β) / 2 = m * ((α - β) / 2) by ring]
  field_simp
  ring

/-- Every complex number in polar coordinates. -/
theorem eq_polar (z : ℂ) : z = ‖z‖ * Complex.exp ((Complex.arg z : ℝ) * Complex.I) :=
  (Complex.norm_mul_exp_arg_mul_I z).symm

/-- **Rolling up does not increase distances.** -/
theorem norm_rollUp_sub_le (z w : ℂ) : ‖rollUp m R z - rollUp m R w‖ ≤ ‖z - w‖ := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h1 := norm_rollUp_polar_sub_sq (m := m) (R := R) (norm_nonneg z) (norm_nonneg w)
    (Complex.arg z) (Complex.arg w)
  have h2 := norm_polar_sub_sq ‖z‖ ‖w‖ (Complex.arg z) (Complex.arg w)
  rw [← eq_polar, ← eq_polar] at h1 h2
  have h3 : sin (m * ((Complex.arg z - Complex.arg w) / 2)) ^ 2 / (m : ℝ) ^ 2 ≤
      sin ((Complex.arg z - Complex.arg w) / 2) ^ 2 := by
    rw [div_le_iff₀ (by positivity), ← sq_abs, ← sq_abs (sin ((Complex.arg z - _) / 2)), ← mul_pow,
      mul_comm |sin ((Complex.arg z - _) / 2)|]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sin_nat_mul_le m _) 2
  rw [h1, h2]
  have h4 : 0 ≤ 4 * ‖z‖ * ‖w‖ := by positivity
  linarith [mul_le_mul_of_nonneg_left h3 h4]

theorem lipschitzWith_rollUp : LipschitzWith 1 (rollUp m R) :=
  LipschitzWith.of_dist_le_mul fun z w => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact norm_rollUp_sub_le z w

/-- The distance from the vertex. -/
theorem norm_rollUp_zero_sub (w : ℂ) : ‖rollUp m R 0 - rollUp m R w‖ = ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h := norm_rollUp_polar_sub_sq (m := m) (R := R) le_rfl (norm_nonneg w) 0 (Complex.arg w)
  rw [← eq_polar w] at h
  simpa using h

/-- Rolling up is invariant under the rotations of order `m`. -/
theorem rollUp_mul {g : ℂ} (hg : g ∈ rotations m) (z : ℂ) : rollUp m R (g * z) = rollUp m R z := by
  rw [rollUp, rollUp, norm_mul, norm_eq_one hg, one_mul, mul_pow, show g ^ m = 1 from hg, one_mul]

/-- **Up to a factor near `1`, rolling up does not decrease small distances**, after a rotation of
order `m`. -/
theorem exists_norm_sub_mul_le {z : ℂ} (hz : z ≠ 0) {K : ℝ} (hK : 1 < K) :
    ∃ δ > 0, ∀ w : ℂ, ‖rollUp m R z - rollUp m R w‖ < δ →
      ∃ g ∈ rotations m, ‖z - g * w‖ ≤ K * ‖rollUp m R z - rollUp m R w‖ := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  have hK0 : 0 < K := by linarith
  have hK1 : 0 < 1 - 1 / K := by
    rw [sub_pos, div_lt_one hK0]
    exact hK
  set ρ := ‖z‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hz
  refine ⟨min (ρ / 2) (ρ / m * √(1 - 1 / K)), by positivity, fun w hw => ?_⟩
  set d := ‖rollUp m R z - rollUp m R w‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hw1 : d < ρ / 2 := hw.trans_le (min_le_left _ _)
  have hw2 : d ^ 2 ≤ ρ ^ 2 / (m : ℝ) ^ 2 * (1 - 1 / K) := by
    have h1 : d ≤ ρ / m * √(1 - 1 / K) := (hw.trans_le (min_le_right _ _)).le
    calc d ^ 2 ≤ (ρ / m * √(1 - 1 / K)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, div_pow, sq_sqrt hK1.le]
  set σ := ‖w‖ with hσ
  have hσ0 : 0 ≤ σ := norm_nonneg w
  -- the rotation
  set θ := Complex.arg z - Complex.arg w with hθ
  set k : ℤ := round (m * θ / (2 * π)) with hk
  set τ : ℝ := k * (2 * π) / m with hτ
  have hg : Complex.exp (τ * Complex.I) ∈ rotations m := by
    change Complex.exp (τ * Complex.I) ^ m = 1
    rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
    refine ⟨k, ?_⟩
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
    rw [hτ]
    push_cast
    field_simp
  refine ⟨_, hg, ?_⟩
  have hw' : Complex.exp (τ * Complex.I) * w =
      σ * Complex.exp (((Complex.arg w + τ : ℝ) : ℂ) * Complex.I) := by
    nth_rewrite 1 [eq_polar w]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  have hd1 : d ^ 2 = (ρ - σ) ^ 2 +
      4 * ρ * σ * (sin (m * ((θ - τ) / 2)) ^ 2 / (m : ℝ) ^ 2) := by
    rw [hd, ← rollUp_mul hg w, hw', eq_polar z, norm_rollUp_polar_sub_sq hρ0.le hσ0,
      hθ, sub_sub]
  have hn : ‖z - Complex.exp (τ * Complex.I) * w‖ ^ 2 =
      (ρ - σ) ^ 2 + 4 * ρ * σ * sin ((θ - τ) / 2) ^ 2 := by
    rw [hw']
    nth_rewrite 1 [eq_polar z]
    rw [norm_polar_sub_sq, hθ, sub_sub]
  set ψ := (m : ℝ) * ((θ - τ) / 2) with hψ
  have hψ1 : |ψ| ≤ π / 2 := by
    have h1 := abs_sub_round (m * θ / (2 * π))
    rw [← hk] at h1
    have h2 : ψ = π * (m * θ / (2 * π) - k) := by
      rw [hψ, hτ]
      field_simp
    rw [h2, abs_mul, abs_of_pos pi_pos]
    nlinarith [pi_pos]
  have hσ1 : ρ / 2 ≤ σ := by
    have h1 : (ρ - σ) ^ 2 ≤ d ^ 2 := by
      rw [hd1]
      exact le_add_of_nonneg_right (by positivity)
    have h2 := abs_le_of_sq_le_sq h1 hd0
    linarith [(abs_le.1 h2).2, (abs_le.1 h2).1]
  have hs : sin ψ ^ 2 ≤ 1 - 1 / K := by
    have h1 : 4 * ρ * σ * (sin ψ ^ 2 / (m : ℝ) ^ 2) ≤ ρ ^ 2 / (m : ℝ) ^ 2 * (1 - 1 / K) := by
      refine le_trans ?_ hw2
      rw [hd1]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have h2 : ρ ^ 2 * (sin ψ ^ 2 / (m : ℝ) ^ 2) ≤ 4 * ρ * σ * (sin ψ ^ 2 / (m : ℝ) ^ 2) := by
      gcongr
      nlinarith
    have h3 := h2.trans h1
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)] at h3
    exact le_of_mul_le_mul_left h3 (by positivity)
  have h1 := abs_le_mul_abs_sin hK hψ1 hs
  have h2 : sin ((θ - τ) / 2) ^ 2 ≤ K ^ 2 * (sin ψ ^ 2 / (m : ℝ) ^ 2) := by
    have h3 : sin ((θ - τ) / 2) ^ 2 ≤ ((θ - τ) / 2) ^ 2 := sin_sq_le_sq
    have h4 : ((θ - τ) / 2) ^ 2 = |ψ| ^ 2 / (m : ℝ) ^ 2 := by
      rw [sq_abs, hψ]
      field_simp
    rw [h4] at h3
    refine h3.trans ?_
    rw [mul_div_assoc', ← sq_abs (sin ψ), ← mul_pow]
    gcongr
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [hn, mul_pow, hd1, mul_add]
  refine add_le_add ?_ ?_
  · exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hK.le)
  · calc 4 * ρ * σ * sin ((θ - τ) / 2) ^ 2 ≤
        4 * ρ * σ * (K ^ 2 * (sin ψ ^ 2 / (m : ℝ) ^ 2)) := by gcongr
      _ = _ := by ring

/-! ### The surface of the double cone -/

variable (m R) in
omit [NeZero m] in
/-- The norm `(m / R) |x| + |t| / (c R)` on `ℂ × ℝ`, for `c = √(1 - 1/m²)`. -/
def coneNorm : Seminorm ℝ (WithLp 2 (ℂ × ℝ)) :=
  (normSeminorm ℝ ℂ).comp ((m / R : ℝ) • (WithLp.fstL 2 ℝ ℂ ℝ : WithLp 2 (ℂ × ℝ) →ₗ[ℝ] ℂ)) +
    (normSeminorm ℝ ℝ).comp
      ((slope m * R)⁻¹ • (WithLp.sndL 2 ℝ ℂ ℝ : WithLp 2 (ℂ × ℝ) →ₗ[ℝ] ℝ))

omit [NeZero m] in
theorem slope_nonneg (m : ℕ) : 0 ≤ slope m := sqrt_nonneg _

omit [NeZero m] in
theorem coneNorm_apply (hR : 0 < R) (q : WithLp 2 (ℂ × ℝ)) :
    coneNorm m R q = m / R * ‖q.fst‖ + (slope m * R)⁻¹ * |q.snd| := by
  have h1 : coneNorm m R q = ‖(m / R : ℝ) • q.fst‖ + ‖(slope m * R)⁻¹ • q.snd‖ := rfl
  have h2 := slope_nonneg m
  rw [h1, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]

theorem coneNorm_rollUp (hm : 2 ≤ m) (hR : 0 < R) (z : ℂ) :
    coneNorm m R (rollUp m R z) = (‖z‖ + |R - ‖z‖|) / R := by
  have h1 := slope_pos hm
  have h2 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  rw [coneNorm_apply hR, norm_rollUp_fst, rollUp_snd, abs_mul, abs_of_pos h1]
  field_simp

/-- The cone is a part of the unit sphere of `coneNorm`. -/
theorem coneNorm_rollUp_eq_one (hm : 2 ≤ m) (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    coneNorm m R (rollUp m R z) = 1 := by
  rw [coneNorm_rollUp hm hR, abs_of_nonneg (by linarith), add_sub_cancel, div_self hR.ne']

/-- The points `z` with `|z| > R` are mapped to points outside of the double cone. -/
theorem one_le_coneNorm_rollUp (hm : 2 ≤ m) (hR : 0 < R) (z : ℂ) :
    1 ≤ coneNorm m R (rollUp m R z) := by
  rw [coneNorm_rollUp hm hR, one_le_div hR]
  linarith [le_abs_self (R - ‖z‖)]

/-- Every point of the unit sphere of `coneNorm` is on the cone, or the opposite point is. -/
theorem exists_rollUp_eq (hm : 2 ≤ m) (hR : 0 < R) {q : WithLp 2 (ℂ × ℝ)}
    (hq : coneNorm m R q = 1) :
    ∃ z : ℂ, ‖z‖ ≤ R ∧ (rollUp m R z = q ∨ rollUp m R z = -q) := by
  have h1 := slope_pos hm
  have h2 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  -- the case of the upper half
  have key : ∀ q : WithLp 2 (ℂ × ℝ), coneNorm m R q = 1 → 0 ≤ q.snd →
      ∃ z : ℂ, ‖z‖ ≤ R ∧ rollUp m R z = q := by
    intro q hq h0
    rw [coneNorm_apply hR, abs_of_nonneg h0] at hq
    have h3 : q.snd = slope m * (R - m * ‖q.fst‖) := by
      field_simp at hq
      linear_combination hq
    have h4 : m * ‖q.fst‖ ≤ R := by
      have : 0 ≤ R - m * ‖q.fst‖ := nonneg_of_mul_nonneg_right (h3 ▸ h0) h1
      linarith
    have h5 : 0 ≤ m * ‖q.fst‖ := by positivity
    refine ⟨((m * ‖q.fst‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg q.fst / m : ℝ) : ℂ) * Complex.I),
      ?_, ?_⟩
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg h5]
      exact h4
    · rw [rollUp_polar h5, ← h3, mul_div_cancel_left₀ _ h2.ne', mul_div_cancel₀ _ h2.ne',
        ← eq_polar]
      rfl
  rcases le_total 0 q.snd with h | h
  · obtain ⟨z, hz, h3⟩ := key q hq h
    exact ⟨z, hz, .inl h3⟩
  · obtain ⟨z, hz, h3⟩ := key (-q) (by rwa [map_neg_eq_map]) (by simpa using h)
    exact ⟨z, hz, .inr h3⟩

/-- On the edge, a rotation of order `2m` gives the same point or the opposite point of the double
cone. -/
theorem rollUp_mul_of_norm_eq {z h : ℂ} (hz : ‖z‖ = R) (hh : h ∈ rotations (2 * m)) :
    h ^ m = 1 ∧ rollUp m R (h * z) = rollUp m R z ∨
      h ^ m = -1 ∧ rollUp m R (h * z) = -rollUp m R z := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have h1 : h ^ m = 1 ∨ h ^ m = -1 := by
    refine sq_eq_one_iff.1 ?_
    rw [← pow_mul']
    exact hh
  refine h1.imp (fun h1 => ⟨h1, rollUp_mul h1 z⟩) fun h1 => ⟨h1, ?_⟩
  rw [rollUp, rollUp, norm_mul, norm_eq_one hh, one_mul, hz, mul_pow, h1, sub_self, mul_zero,
    ← WithLp.toLp_neg, Prod.neg_mk, neg_zero]
  congr 2
  ring

/-- On the edge the opposite point of the double cone is given by a rotation of order `2m`. -/
theorem exists_rollUp_mul_eq_neg {z : ℂ} (hz : ‖z‖ = R) :
    ∃ h ∈ rotations (2 * m), rollUp m R (h * z) = -rollUp m R z := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have h1 : Complex.exp (π / m * Complex.I) ^ m = -1 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_pi_mul_I]
    congr 1
    field_simp
  have h2 : Complex.exp (π / m * Complex.I) ∈ rotations (2 * m) := by
    change _ ^ (2 * m) = 1
    rw [pow_mul', h1]
    norm_num
  refine ⟨_, h2, ?_⟩
  rcases rollUp_mul_of_norm_eq (m := m) hz h2 with ⟨h3, -⟩ | ⟨-, h3⟩
  · rw [h1] at h3
    norm_num at h3
  · exact h3

variable [Fact (0 < R)]

/-- Points with the same image on the double cone, up to the sign, are equivalent. -/
theorem mk_eq_of_rollUp_eq (hm : 2 ≤ m) {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R)
    (h : rollUp m R z = rollUp m R w ∨ rollUp m R z = -rollUp m R w) :
    mk m R z = mk m R w := by
  have h1 := slope_pos hm
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have h2 : ‖z‖ = ‖w‖ := by
    have h3 : ‖(rollUp m R z).fst‖ = ‖(rollUp m R w).fst‖ := by
      rcases h with h | h <;> rw [h]
      rw [WithLp.neg_fst, norm_neg]
    rwa [norm_rollUp_fst, norm_rollUp_fst,
      div_left_inj₀ (Nat.cast_ne_zero.2 (NeZero.ne m))] at h3
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [norm_eq_zero.1 (h2.trans norm_zero)]
  have h4 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  have h5 : (m * (‖w‖ : ℂ) ^ (m - 1)) ≠ 0 :=
    mul_ne_zero hm' (pow_ne_zero _ (by exact_mod_cast h4))
  have h6 : w ^ m ≠ 0 := pow_ne_zero _ hw0
  refine (mk_eq_mk_iff hz hw).2 ?_
  rcases h with h | h
  · refine .inl ⟨z / w, ?_, (div_mul_cancel₀ z hw0).symm⟩
    have h7 : (rollUp m R z).fst = (rollUp m R w).fst := by rw [h]
    rw [rollUp_fst, rollUp_fst, h2, div_left_inj₀ h5] at h7
    change (z / w) ^ m = 1
    rw [div_pow, h7, div_self h6]
  · refine .inr ⟨?_, z / w, ?_, (div_mul_cancel₀ z hw0).symm⟩
    · have h7 : (rollUp m R z).snd = -(rollUp m R w).snd := by rw [h]; rfl
      rw [rollUp_snd, rollUp_snd, ← mul_neg, ← h2] at h7
      linarith [mul_left_cancel₀ h1.ne' h7]
    · have h7 : (rollUp m R z).fst = -(rollUp m R w).fst := by rw [h]; rfl
      rw [rollUp_fst, rollUp_fst, h2, ← neg_div, div_left_inj₀ h5] at h7
      change (z / w) ^ (2 * m) = 1
      rw [mul_comm, pow_mul, div_pow, h7, neg_div, div_self h6]
      norm_num

open scoped Classical in
variable (m R) in
/-- **The map from the surface of the double cone to the glued cone**: it maps the point
`± rollUp z` to the class of `z`. -/
def fold (q : WithLp 2 (ℂ × ℝ)) : GluedCone m R :=
  if h : ∃ z : ℂ, ‖z‖ ≤ R ∧ (rollUp m R z = q ∨ rollUp m R z = -q) then mk m R h.choose
  else vertex m R

theorem fold_eq (hm : 2 ≤ m) {z : ℂ} (hz : ‖z‖ ≤ R) {q : WithLp 2 (ℂ × ℝ)}
    (h : rollUp m R z = q ∨ rollUp m R z = -q) : fold m R q = mk m R z := by
  have h1 : ∃ z : ℂ, ‖z‖ ≤ R ∧ (rollUp m R z = q ∨ rollUp m R z = -q) := ⟨z, hz, h⟩
  rw [fold, dite_eq_left h1]
  refine mk_eq_of_rollUp_eq hm h1.choose_spec.1 hz ?_
  rcases h with h | h <;> rcases h1.choose_spec.2 with h2 | h2 <;> rw [h2, h] <;> simp

theorem fold_rollUp (hm : 2 ≤ m) {z : ℂ} (hz : ‖z‖ ≤ R) : fold m R (rollUp m R z) = mk m R z :=
  fold_eq hm hz (.inl rfl)

theorem fold_neg (hm : 2 ≤ m) {q : WithLp 2 (ℂ × ℝ)} (hq : coneNorm m R q = 1) :
    fold m R (-q) = fold m R q := by
  obtain ⟨z, hz, h⟩ := exists_rollUp_eq hm Fact.out hq
  rw [fold_eq hm hz h, fold_eq hm hz (h.symm.imp id fun h => by rw [h, neg_neg])]

/-- **The local Lipschitz constant of `fold` is at most `1` at every point of the surface**, for the
distance of `ℂ × ℝ`. -/
theorem exists_dist_fold_le (hm : 2 ≤ m) {p : WithLp 2 (ℂ × ℝ)} (hp : coneNorm m R p = 1) {K : ℝ}
    (hK : 1 < K) : ∃ δ > 0, ∀ q, coneNorm m R q = 1 → ‖p - q‖ < δ →
      dist (fold m R p) (fold m R q) ≤ K * ‖p - q‖ := by
  have hR : 0 < R := Fact.out
  have h1 := slope_pos hm
  -- two points of the same half
  have upper : ∀ z : ℂ, ‖z‖ ≤ R → ∃ δ > 0, ∀ w : ℂ, ‖w‖ ≤ R →
      ‖rollUp m R z - rollUp m R w‖ < δ →
        dist (mk m R z) (mk m R w) ≤ K * ‖rollUp m R z - rollUp m R w‖ := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · refine ⟨1, one_pos, fun w hw _ => ?_⟩
      rw [norm_rollUp_zero_sub, dist_comm, ← vertex, dist_vertex hw]
      nlinarith [norm_nonneg w]
    · obtain ⟨δ, hδ, h⟩ := exists_norm_sub_mul_le (m := m) (R := R) hz0 hK
      refine ⟨δ, hδ, fun w hw hd => ?_⟩
      obtain ⟨g, hg, h2⟩ := h w hd
      rw [dist_mk_mk hz hw]
      exact ((min_le_left _ _).trans (direct_le hg z w)).trans h2
  -- a point of the upper half and any point
  have key : ∀ z : ℂ, ‖z‖ ≤ R → ∃ δ > 0, ∀ q, coneNorm m R q = 1 → ‖rollUp m R z - q‖ < δ →
      dist (mk m R z) (fold m R q) ≤ K * ‖rollUp m R z - q‖ := by
    intro z hz
    obtain ⟨δ, hδ, h⟩ := upper z hz
    rcases hz.lt_or_eq with hz1 | hz1
    · refine ⟨min δ (slope m * (R - ‖z‖)), lt_min hδ (mul_pos h1 (sub_pos.2 hz1)),
        fun q hq hd => ?_⟩
      obtain ⟨w, hw, h2⟩ := exists_rollUp_eq hm hR hq
      rw [fold_eq hm hw h2]
      rcases h2 with h2 | h2
      · rw [← h2] at hd ⊢
        exact h w hw (hd.trans_le (min_le_left _ _))
      · exfalso
        have h3 : ‖(rollUp m R z - q).snd‖ ≤ ‖rollUp m R z - q‖ := by
          refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
          rw [WithLp.prod_norm_sq_eq_of_L2 (rollUp m R z - q)]
          exact le_add_of_nonneg_left (sq_nonneg _)
        have h4 : (rollUp m R z - q).snd = slope m * (R - ‖z‖) + slope m * (R - ‖w‖) := by
          rw [← neg_neg q, ← h2]
          simp
        have h5 : 0 ≤ slope m * (R - ‖w‖) := mul_nonneg h1.le (sub_nonneg.2 hw)
        have h6 := hd.trans_le (min_le_right _ _)
        rw [h4] at h3
        linarith [le_norm_self (slope m * (R - ‖z‖) + slope m * (R - ‖w‖))]
    · obtain ⟨g, hg, hgz⟩ := exists_rollUp_mul_eq_neg (m := m) hz1
      have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
      have h3 : ‖g * z‖ ≤ R := by rw [norm_mul, norm_eq_one hg, one_mul]; exact hz
      obtain ⟨δ', hδ', h'⟩ := upper (g * z) h3
      refine ⟨min δ δ', lt_min hδ hδ', fun q hq hd => ?_⟩
      obtain ⟨w, hw, h2⟩ := exists_rollUp_eq hm hR hq
      rw [fold_eq hm hw h2]
      rcases h2 with h2 | h2
      · rw [← h2] at hd ⊢
        exact h w hw (hd.trans_le (min_le_left _ _))
      · have h4 : ‖rollUp m R z - q‖ = ‖rollUp m R (g * z) - rollUp m R w‖ := by
          rw [hgz, h2, ← norm_neg]
          congr 1
          abel
        rw [h4] at hd ⊢
        rw [← mk_mul_of_norm_eq hg hz1]
        exact h' w hw (hd.trans_le (min_le_right _ _))
  obtain ⟨z, hz, h2⟩ := exists_rollUp_eq hm hR hp
  obtain ⟨δ, hδ, h⟩ := key z hz
  refine ⟨δ, hδ, fun q hq hd => ?_⟩
  rw [fold_eq hm hz h2]
  rcases h2 with h2 | h2
  · rw [← h2] at hd ⊢
    exact h q hq hd
  · have h3 : ‖p - q‖ = ‖rollUp m R z - -q‖ := by
      rw [h2, ← norm_neg]
      congr 1
      abel
    rw [h3] at hd ⊢
    rw [← fold_neg hm hq]
    exact h (-q) (by rwa [map_neg_eq_map]) hd

end GluedCone

end
