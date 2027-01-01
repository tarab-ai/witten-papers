/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Midpoints in the hyperbolic plane, in horocyclic coordinates

For `X > 0` the metric `dw² + X e^{2w} dξ²` on the plane has the curvature `-1`. The distance of two
points and the midpoint of their segment are elementary functions of the coordinates.

## Main definitions

* `Horocyclic.coshDist X a s b t`: the hyperbolic cosine of the distance of `(a, s)` and `(b, t)`.
* `Horocyclic.dist X a s b t`: the distance.
* `Horocyclic.midW X a s b t`, `Horocyclic.midXi a s b t`: the coordinates of the midpoint.

## Main statements

* `Horocyclic.dist_toUpperHalfPlane`: this is the distance of Mathlib on the upper half-plane.
* `Horocyclic.abs_sub_le_dist`: the distance is at least the difference of the coordinates `w`.
* `Horocyclic.dist_mid`: the midpoint is at half the distance from the first point.
* `Horocyclic.energy_mid_le`: **convexity of the energy of maps along geodesics.** For maps
  `(a, s)` and `(b, t)` from a Euclidean space to the plane, the energy density of the midpoint is
  at most the mean of the two energy densities, minus a quarter of `|∇ dist|²`.
* `exists_norm_sq_comb_eq`: the norm of linear forms on an inner product space is a Hilbert norm,
  also if the space is not complete.
-/

open Real

/-! ### Norms of linear forms on an inner product space -/

/-- The norm of a linear combination of four continuous linear forms on an inner product space,
complete or not, is a quadratic form in the coefficients. -/
theorem exists_norm_sq_comb_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p s b t : V →L[ℝ] ℝ) : ∃ PS PB PT SB ST BT : ℝ, ∀ x y z w : ℝ,
      ‖x • p + y • s + z • b + w • t‖ ^ 2 =
        x ^ 2 * ‖p‖ ^ 2 + y ^ 2 * ‖s‖ ^ 2 + z ^ 2 * ‖b‖ ^ 2 + w ^ 2 * ‖t‖ ^ 2 +
        2 * (x * y * PS + x * z * PB + x * w * PT + y * z * SB + y * w * ST + z * w * BT) := by
  -- the forms extend to the completion, where they are inner products
  set ι : V →L[ℝ] UniformSpace.Completion V := UniformSpace.Completion.toComplL
  have h1 (f : V →L[ℝ] ℝ) : ∃ P : UniformSpace.Completion V, (innerSL ℝ P).comp ι = f := by
    refine ⟨(InnerProductSpace.toDual ℝ _).symm f.fromCompletion, ?_⟩
    ext v
    simp [ι]
  have h2 (P : UniformSpace.Completion V) : ‖(innerSL ℝ P).comp ι‖ = ‖P‖ := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_) ?_
    · simpa [ι] using norm_inner_le_norm (𝕜 := ℝ) P (v : UniformSpace.Completion V)
    · have h3 (Q : UniformSpace.Completion V) : ‖inner ℝ P Q‖ ≤ ‖(innerSL ℝ P).comp ι‖ * ‖Q‖ := by
        refine UniformSpace.Completion.induction_on Q (isClosed_le (by fun_prop) (by fun_prop)) ?_
        intro v
        simpa [ι] using ((innerSL ℝ P).comp ι).le_opNorm v
      have h4 := h3 P
      rw [real_inner_self_eq_norm_sq, norm_pow, norm_norm, sq] at h4
      rcases eq_or_ne P 0 with rfl | hP
      · simp
      · exact le_of_mul_le_mul_right h4 (norm_pos_iff.2 hP)
  obtain ⟨P, rfl⟩ := h1 p
  obtain ⟨S, rfl⟩ := h1 s
  obtain ⟨B, rfl⟩ := h1 b
  obtain ⟨T, rfl⟩ := h1 t
  refine ⟨inner ℝ P S, inner ℝ P B, inner ℝ P T, inner ℝ S B, inner ℝ S T, inner ℝ B T,
    fun x y z w => ?_⟩
  have h5 : x • (innerSL ℝ P).comp ι + y • (innerSL ℝ S).comp ι + z • (innerSL ℝ B).comp ι +
      w • (innerSL ℝ T).comp ι = (innerSL ℝ (x • P + y • S + z • B + w • T)).comp ι := by
    ext v
    simp
  rw [h5]
  simp only [h2]
  simp only [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_add_left,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

namespace Horocyclic

/-! ### The distance and the midpoint -/

/-- `cosh` of the distance of `(a, s)` and `(b, t)` for the metric `dw² + X e^{2w} dξ²`. -/
noncomputable def coshDist (X a s b t : ℝ) : ℝ :=
  cosh (a - b) + X * rexp (a + b) * (s - t) ^ 2 / 2

/-- The distance of `(a, s)` and `(b, t)` for the metric `dw² + X e^{2w} dξ²`. -/
noncomputable def dist (X a s b t : ℝ) : ℝ := arcosh (coshDist X a s b t)

/-- The coordinate `w` of the midpoint of `(a, s)` and `(b, t)`. -/
noncomputable def midW (X a s b t : ℝ) : ℝ :=
  log (rexp a + rexp b) - log (2 + 2 * coshDist X a s b t) / 2

/-- The coordinate `ξ` of the midpoint of `(a, s)` and `(b, t)`. -/
noncomputable def midXi (a s b t : ℝ) : ℝ :=
  (rexp a * s + rexp b * t) / (rexp a + rexp b)

variable {X : ℝ}

theorem cosh_sub_le_coshDist (hX : 0 ≤ X) (a s b t : ℝ) : cosh (a - b) ≤ coshDist X a s b t :=
  le_add_of_nonneg_right (by positivity)

theorem one_le_coshDist (hX : 0 ≤ X) (a s b t : ℝ) : 1 ≤ coshDist X a s b t :=
  (one_le_cosh _).trans (cosh_sub_le_coshDist hX a s b t)

theorem dist_nonneg (hX : 0 ≤ X) (a s b t : ℝ) : 0 ≤ dist X a s b t :=
  arcosh_nonneg (one_le_coshDist hX a s b t)

@[simp] theorem dist_self (X a s : ℝ) : dist X a s a s = 0 := by simp [dist, coshDist]

/-- The distance is at least the difference of the coordinates `w`. -/
theorem abs_sub_le_dist (hX : 0 ≤ X) (a s b t : ℝ) : |a - b| ≤ dist X a s b t := by
  rw [← arcosh_cosh (abs_nonneg (a - b)), cosh_abs, dist,
    arcosh_le_arcosh (cosh_pos _) (zero_lt_one.trans_le (one_le_coshDist hX a s b t))]
  exact cosh_sub_le_coshDist hX a s b t

/-- For `s = t` the distance is the difference of the coordinates `w`. -/
theorem dist_of_eq (X a b s : ℝ) : dist X a s b s = |a - b| := by
  rw [← arcosh_cosh (abs_nonneg (a - b)), cosh_abs]
  simp [dist, coshDist]

/-- The point `√X s + i e^{-a}` of the upper half-plane. -/
noncomputable def toUpperHalfPlane (X a s : ℝ) : UpperHalfPlane :=
  ⟨⟨√X * s, rexp (-a)⟩, exp_pos _⟩

/-- The distance is the one of Mathlib on the upper half-plane. -/
theorem dist_toUpperHalfPlane (hX : 0 ≤ X) (a s b t : ℝ) :
    Dist.dist (toUpperHalfPlane X a s) (toUpperHalfPlane X b t) = dist X a s b t := by
  rw [dist, ← arcosh_cosh (_root_.dist_nonneg (x := toUpperHalfPlane X a s)),
    UpperHalfPlane.cosh_dist]
  congr 1
  rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 : √X ^ 2 = X := sq_sqrt hX
  simp only [toUpperHalfPlane, Complex.sub_re, Complex.sub_im, UpperHalfPlane.im, coshDist,
    cosh_eq, neg_sub, exp_sub, exp_add, exp_neg]
  field_simp
  linear_combination (rexp a ^ 2 * rexp b ^ 2 * (s - t) ^ 2) * h1

theorem coshDist_eq_div (X a s b t : ℝ) : coshDist X a s b t =
    (rexp a ^ 2 + rexp b ^ 2 + X * rexp a ^ 2 * rexp b ^ 2 * (s - t) ^ 2) /
      (2 * rexp a * rexp b) := by
  rw [coshDist, cosh_eq, neg_sub, exp_sub, exp_sub, exp_add]
  field_simp

/-- The distance as the inverse hyperbolic sine of a Euclidean norm. -/
theorem dist_eq_arsinh (hX : 0 ≤ X) (a s b t : ℝ) : dist X a s b t =
    2 * arsinh √(sinh ((a - b) / 2) ^ 2 + (√X * rexp ((a + b) / 2) * (s - t) / 2) ^ 2) := by
  set r := √(sinh ((a - b) / 2) ^ 2 + (√X * rexp ((a + b) / 2) * (s - t) / 2) ^ 2) with hr
  have h1 : r ^ 2 = sinh ((a - b) / 2) ^ 2 + (√X * rexp ((a + b) / 2) * (s - t) / 2) ^ 2 :=
    sq_sqrt (by positivity)
  have h2 : coshDist X a s b t = cosh (2 * arsinh r) := by
    have h3 : a - b = 2 * ((a - b) / 2) := by ring
    have h4 : a + b = (a + b) / 2 + (a + b) / 2 := by ring
    rw [cosh_two_mul, cosh_sq, sinh_arsinh, h1, coshDist, h3, cosh_two_mul, cosh_sq, h4, exp_add,
      ← h4, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    have h5 : √X ^ 2 = X := sq_sqrt hX
    linear_combination (-(rexp ((a + b) / 2) ^ 2 * (s - t) ^ 2 / 2)) * h5
  rw [dist, h2, arcosh_cosh]
  have h6 : 0 ≤ arsinh r := arsinh_nonneg_iff.2 (sqrt_nonneg _)
  positivity

theorem exp_neg_midW (hX : 0 ≤ X) (a s b t : ℝ) :
    rexp (-midW X a s b t) = √(2 + 2 * coshDist X a s b t) / (rexp a + rexp b) := by
  have h1 : 0 < 2 + 2 * coshDist X a s b t := by linarith [one_le_coshDist hX a s b t]
  rw [midW, neg_sub, exp_sub, exp_log (by positivity), ← log_sqrt h1.le,
    exp_log (sqrt_pos.2 h1)]

theorem exp_midW (hX : 0 ≤ X) (a s b t : ℝ) :
    rexp (midW X a s b t) = (rexp a + rexp b) / √(2 + 2 * coshDist X a s b t) := by
  rw [← neg_neg (midW X a s b t), exp_neg, exp_neg_midW hX, inv_div]

theorem exp_two_mul_midW (hX : 0 ≤ X) (a s b t : ℝ) :
    rexp (2 * midW X a s b t) = (rexp a + rexp b) ^ 2 / (2 + 2 * coshDist X a s b t) := by
  have h1 : 0 ≤ 2 + 2 * coshDist X a s b t := by linarith [one_le_coshDist hX a s b t]
  rw [two_mul, exp_add, exp_midW hX, ← sq, div_pow, sq_sqrt h1]

@[simp] theorem midXi_self (a s b : ℝ) : midXi a s b s = s := by
  rw [midXi]
  field_simp

@[simp] theorem midW_self (X a s : ℝ) : midW X a s a s = a := by
  have h1 : rexp a + rexp a = 2 * rexp a := by ring
  rw [midW, h1, log_mul two_ne_zero (exp_ne_zero _), log_exp]
  norm_num [coshDist]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  push_cast
  ring

theorem coshDist_mid (hX : 0 ≤ X) (a s b t : ℝ) :
    coshDist X a s (midW X a s b t) (midXi a s b t) = √((1 + coshDist X a s b t) / 2) := by
  have h1 : 0 < 2 + 2 * coshDist X a s b t := by linarith [one_le_coshDist hX a s b t]
  have h2 : √((1 + coshDist X a s b t) / 2) = √(2 + 2 * coshDist X a s b t) / 2 := by
    rw [show (1 + coshDist X a s b t) / 2 = (2 + 2 * coshDist X a s b t) / 2 ^ 2 by ring,
      sqrt_div' _ (by positivity), sqrt_sq zero_le_two]
  have h3 := coshDist_eq_div X a s b t
  rw [h2, coshDist_eq_div, exp_midW hX, midXi]
  set R := √(2 + 2 * coshDist X a s b t) with hR
  have h4 : R ^ 2 = 2 + 2 * coshDist X a s b t := sq_sqrt h1.le
  rw [h3] at h4
  have h5 : 0 < R := sqrt_pos.2 h1
  have h6 := exp_pos a
  have h7 := exp_pos b
  set α := rexp a
  set β := rexp b
  have h8 : R ^ 2 * (α * β) = (α + β) ^ 2 + X * α ^ 2 * β ^ 2 * (s - t) ^ 2 := by
    rw [h4]
    field_simp
    ring
  have h9 : s - (α * s + β * t) / (α + β) = β * (s - t) / (α + β) := by
    field_simp
    ring
  rw [h9]
  field_simp
  linear_combination -h8

/-- The midpoint is at half the distance from the first point. -/
theorem dist_mid (hX : 0 ≤ X) (a s b t : ℝ) :
    dist X a s (midW X a s b t) (midXi a s b t) = dist X a s b t / 2 := by
  have h1 := one_le_coshDist hX a s b t
  have h2 : cosh (dist X a s b t / 2) = √((1 + coshDist X a s b t) / 2) := by
    have h3 : coshDist X a s b t = 2 * cosh (dist X a s b t / 2) ^ 2 - 1 := by
      have h4 := cosh_two_mul (dist X a s b t / 2)
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), dist, cosh_arcosh h1, sinh_sq] at h4
      rw [dist]
      linarith
    rw [h3, add_sub_cancel, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), sqrt_sq (cosh_pos _).le]
  rw [dist, coshDist_mid hX, ← h2, arcosh_cosh (by linarith [dist_nonneg hX a s b t])]

/-! ### Derivatives -/

section Deriv

variable {V : Type*} [NormedAddCommGroup V] {a s b t : V → ℝ} {x : V}

section NormedSpace

variable [NormedSpace ℝ V] {a' s' b' t' : V →L[ℝ] ℝ}

theorem hasFDerivAt_coshDist (X : ℝ) (ha : HasFDerivAt a a' x) (hs : HasFDerivAt s s' x)
    (hb : HasFDerivAt b b' x) (ht : HasFDerivAt t t' x) :
    HasFDerivAt (fun y => coshDist X (a y) (s y) (b y) (t y))
      ((sinh (a x - b x) + X * rexp (a x) * rexp (b x) * (s x - t x) ^ 2 / 2) • a' +
        (X * rexp (a x) * rexp (b x) * (s x - t x)) • s' +
        (-sinh (a x - b x) + X * rexp (a x) * rexp (b x) * (s x - t x) ^ 2 / 2) • b' +
        (-(X * rexp (a x) * rexp (b x) * (s x - t x))) • t') x := by
  have h1 := (ha.sub hb).cosh
  have h2 := (((ha.add hb).exp.const_mul X).mul ((hs.sub ht).pow 2)).mul_const (2⁻¹ : ℝ)
  refine ((h1.add h2).congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
  · ext v
    simp only [Pi.add_apply, Pi.sub_apply, exp_add, _root_.add_apply,
      _root_.sub_apply, _root_.smul_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  · simp only [coshDist, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring

theorem hasFDerivAt_midW (hX : 0 ≤ X) {c' : V →L[ℝ] ℝ} (ha : HasFDerivAt a a' x)
    (hb : HasFDerivAt b b' x)
    (hc : HasFDerivAt (fun y => coshDist X (a y) (s y) (b y) (t y)) c' x) :
    HasFDerivAt (fun y => midW X (a y) (s y) (b y) (t y))
      ((rexp (a x) / (rexp (a x) + rexp (b x))) • a' +
        (rexp (b x) / (rexp (a x) + rexp (b x))) • b' -
        (1 / (2 + 2 * coshDist X (a x) (s x) (b x) (t x))) • c') x := by
  have h0 : 0 < 2 + 2 * coshDist X (a x) (s x) (b x) (t x) := by
    linarith [one_le_coshDist hX (a x) (s x) (b x) (t x)]
  have h1 := (ha.exp.add hb.exp).log (add_pos (exp_pos _) (exp_pos _)).ne'
  have h2 := (((hc.const_mul 2).const_add 2).log h0.ne').mul_const (2⁻¹ : ℝ)
  refine (h1.sub h2).congr_fderiv ?_
  ext v
  simp only [Pi.add_apply, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul]
  field_simp

theorem hasFDerivAt_midXi (ha : HasFDerivAt a a' x) (hs : HasFDerivAt s s' x)
    (hb : HasFDerivAt b b' x) (ht : HasFDerivAt t t' x) :
    HasFDerivAt (fun y => midXi (a y) (s y) (b y) (t y))
      ((rexp (a x) * rexp (b x) * (s x - t x) / (rexp (a x) + rexp (b x)) ^ 2) • a' +
        (rexp (a x) / (rexp (a x) + rexp (b x))) • s' +
        (-(rexp (a x) * rexp (b x) * (s x - t x) / (rexp (a x) + rexp (b x)) ^ 2)) • b' +
        (rexp (b x) / (rexp (a x) + rexp (b x))) • t') x := by
  have h0 : rexp (a x) + rexp (b x) ≠ 0 := (add_pos (exp_pos _) (exp_pos _)).ne'
  have h1 := ((ha.exp.mul hs).add (hb.exp.mul ht)).mul
    ((hasDerivAt_inv h0).comp_hasFDerivAt x (ha.exp.add hb.exp))
  refine h1.congr_fderiv ?_
  ext v
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  field_simp
  ring

end NormedSpace

/-- The difference of the two sides of the inequality for the energy of the midpoint, as a sum of
squares: the components of the two velocities across the segment. -/
private theorem energy_identity (a b X d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < (a - b) ^ 2 + X * a ^ 2 * b ^ 2 * d ^ 2) (hX : 0 ≤ X)
    (PP SS BB TT PS PB PT SB ST BT : ℝ) :
    let Q : ℝ → ℝ → ℝ → ℝ → ℝ := fun x y z w =>
      x ^ 2 * PP + y ^ 2 * SS + z ^ 2 * BB + w ^ 2 * TT +
      2 * (x * y * PS + x * z * PB + x * w * PT + y * z * SB + y * w * ST + z * w * BT)
    let c := (a ^ 2 + b ^ 2 + X * a ^ 2 * b ^ 2 * d ^ 2) / (2 * a * b)
    let A := (a ^ 2 - b ^ 2) / (2 * a * b) + X * a * b * d ^ 2 / 2
    let A' := -((a ^ 2 - b ^ 2) / (2 * a * b)) + X * a * b * d ^ 2 / 2
    let E := X * a * b * d
    (PP + X * a ^ 2 * SS) / 2 + (BB + X * b ^ 2 * TT) / 2 - Q A E A' (-E) / (c ^ 2 - 1) / 4 -
      (Q (a / (a + b) - A / (2 + 2 * c)) (-E / (2 + 2 * c)) (b / (a + b) - A' / (2 + 2 * c))
        (E / (2 + 2 * c)) +
      X * ((a + b) ^ 2 / (2 + 2 * c)) * Q (a * b * d / (a + b) ^ 2) (a / (a + b))
        (-(a * b * d / (a + b) ^ 2)) (b / (a + b))) =
    X * ((c - 1) * (Q (-(b * d)) (A * a) 0 0 + Q 0 0 (a * d) (A' * b)) +
      Q (-(b * d)) (A * a) (a * d) (A' * b)) / (2 * (1 + c) * (c ^ 2 - 1)) := by
  intro Q c A A' E
  have h1 : c - 1 = ((a - b) ^ 2 + X * a ^ 2 * b ^ 2 * d ^ 2) / (2 * a * b) := by
    simp only [c]
    field_simp
    ring
  have h2 : 1 + c = ((a + b) ^ 2 + X * a ^ 2 * b ^ 2 * d ^ 2) / (2 * a * b) := by
    simp only [c]
    field_simp
    ring
  have h3 : c ^ 2 - 1 = (c - 1) * (1 + c) := by ring
  have h4 : 2 + 2 * c = 2 * (1 + c) := by ring
  have h5 : 0 < (a + b) ^ 2 + X * a ^ 2 * b ^ 2 * d ^ 2 := by positivity
  rw [h3, h4, h1, h2]
  simp only [Q, A, A', E]
  set D1 := (a - b) ^ 2 + X * a ^ 2 * b ^ 2 * d ^ 2 with hD1
  set D2 := (a + b) ^ 2 + X * a ^ 2 * b ^ 2 * d ^ 2 with hD2
  have h6 : a + b ≠ 0 := by positivity
  field_simp
  simp only [hD1, hD2]
  ring

/-- **Convexity of the energy along geodesics.** At a point `x` of a Euclidean space, the energy
density of the midpoint of two maps to the hyperbolic plane is at most the mean of the two energy
densities, minus a quarter of `|∇ dist|²`. The two maps may agree at `x`. -/
theorem energy_mid_le [InnerProductSpace ℝ V] (hX : 0 < X) (ha : DifferentiableAt ℝ a x)
    (hs : DifferentiableAt ℝ s x) (hb : DifferentiableAt ℝ b x) (ht : DifferentiableAt ℝ t x) :
    ‖fderiv ℝ (fun y => midW X (a y) (s y) (b y) (t y)) x‖ ^ 2 +
        X * rexp (2 * midW X (a x) (s x) (b x) (t x)) *
          ‖fderiv ℝ (fun y => midXi (a y) (s y) (b y) (t y)) x‖ ^ 2 ≤
      (‖fderiv ℝ a x‖ ^ 2 + X * rexp (2 * a x) * ‖fderiv ℝ s x‖ ^ 2) / 2 +
      (‖fderiv ℝ b x‖ ^ 2 + X * rexp (2 * b x) * ‖fderiv ℝ t x‖ ^ 2) / 2 -
      ‖fderiv ℝ (fun y => dist X (a y) (s y) (b y) (t y)) x‖ ^ 2 / 4 := by
  have hc := hasFDerivAt_coshDist X ha.hasFDerivAt hs.hasFDerivAt hb.hasFDerivAt ht.hasFDerivAt
  have hm := hasFDerivAt_midW hX.le ha.hasFDerivAt hb.hasFDerivAt hc
  have hn := hasFDerivAt_midXi ha.hasFDerivAt hs.hasFDerivAt hb.hasFDerivAt ht.hasFDerivAt
  rw [hm.fderiv, hn.fderiv, exp_two_mul_midW hX.le]
  set p := fderiv ℝ a x
  set q := fderiv ℝ s x
  set p' := fderiv ℝ b x
  set q' := fderiv ℝ t x
  have hα := exp_pos (a x)
  have hβ := exp_pos (b x)
  have e1 : rexp (2 * a x) = rexp (a x) ^ 2 := by rw [two_mul, exp_add, sq]
  have e2 : rexp (2 * b x) = rexp (b x) ^ 2 := by rw [two_mul, exp_add, sq]
  rcases (one_le_coshDist hX.le (a x) (s x) (b x) (t x)).eq_or_lt with h1 | h1
  · -- the two points agree, and the distance has a minimum
    have h2 : a x = b x := by
      have h3 := abs_sub_le_dist hX.le (a x) (s x) (b x) (t x)
      rw [dist, ← h1, arcosh_zero] at h3
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h3)
    have h3 : s x = t x := by
      have h4 := h1
      rw [coshDist, h2, sub_self, cosh_zero, left_eq_add, div_eq_zero_iff, mul_eq_zero] at h4
      have h5 : X * rexp (b x + b x) ≠ 0 := by positivity
      simpa [h5, sub_eq_zero] using h4
    have h4 : fderiv ℝ (fun y => dist X (a y) (s y) (b y) (t y)) x = 0 := by
      refine IsLocalMin.fderiv_eq_zero (.of_forall fun y => ?_)
      simp only
      rw [h2, h3, dist_self]
      exact dist_nonneg hX.le _ _ _ _
    have h5 (f g : V →L[ℝ] ℝ) : ‖(2⁻¹ : ℝ) • (f + g)‖ ^ 2 ≤ (‖f‖ ^ 2 + ‖g‖ ^ 2) / 2 := by
      rw [norm_smul, norm_inv, norm_ofNat]
      have h6 := norm_add_le f g
      nlinarith [sq_nonneg (‖f‖ - ‖g‖), norm_nonneg (f + g), norm_nonneg f, norm_nonneg g]
    have h6 : rexp (b x) / (rexp (b x) + rexp (b x)) = 2⁻¹ := by field_simp; norm_num
    rw [h4, ← h1, e1, e2, h2, h3]
    simp only [sub_self, sinh_zero, h6, mul_zero, zero_div, neg_zero, zero_smul, zero_add, add_zero,
      smul_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [← smul_add, ← smul_add]
    have h7 : (rexp (b x) + rexp (b x)) ^ 2 / (2 + 2 * 1) = rexp (b x) ^ 2 := by ring
    rw [h7]
    have h8 := mul_le_mul_of_nonneg_left (h5 q q') (by positivity : 0 ≤ X * rexp (b x) ^ 2)
    linarith [h5 p p']
  · have h2 {c' : V →L[ℝ] ℝ}
        (hc' : HasFDerivAt (fun y => coshDist X (a y) (s y) (b y) (t y)) c' x) :
        fderiv ℝ (fun y => dist X (a y) (s y) (b y) (t y)) x =
          (√(coshDist X (a x) (s x) (b x) (t x) ^ 2 - 1))⁻¹ • c' :=
      ((hasDerivAt_arcosh h1).comp_hasFDerivAt x hc').fderiv
    rw [h2 hc, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
      sq_sqrt (by nlinarith), e1, e2]
    have h4 := coshDist_eq_div X (a x) (s x) (b x) (t x)
    have h5 : sinh (a x - b x) =
        (rexp (a x) ^ 2 - rexp (b x) ^ 2) / (2 * rexp (a x) * rexp (b x)) := by
      rw [sinh_eq, neg_sub, exp_sub, exp_sub]
      field_simp
    rw [h5]
    set α := rexp (a x)
    set β := rexp (b x)
    set d := s x - t x
    set c := coshDist X (a x) (s x) (b x) (t x)
    obtain ⟨PS, PB, PT, SB, ST, BT, hQ⟩ := exists_norm_sq_comb_eq p q p' q'
    have h6 : 0 < (α - β) ^ 2 + X * α ^ 2 * β ^ 2 * d ^ 2 := by
      have h7 : c - 1 = ((α - β) ^ 2 + X * α ^ 2 * β ^ 2 * d ^ 2) / (2 * α * β) := by
        rw [h4]
        field_simp
        ring
      have h8 : 0 < c - 1 := by linarith
      rw [h7] at h8
      exact (div_pos_iff_of_pos_right (by positivity)).1 h8
    have h7 := energy_identity α β X d hα hβ h6 hX.le (‖p‖ ^ 2) (‖q‖ ^ 2) (‖p'‖ ^ 2) (‖q'‖ ^ 2)
      PS PB PT SB ST BT
    simp only [← hQ, ← h4] at h7
    set A := (α ^ 2 - β ^ 2) / (2 * α * β) + X * α * β * d ^ 2 / 2
    set A' := -((α ^ 2 - β ^ 2) / (2 * α * β)) + X * α * β * d ^ 2 / 2
    have h8 : (α / (α + β)) • p + (β / (α + β)) • p' - (1 / (2 + 2 * c)) •
        (A • p + (X * α * β * d) • q + A' • p' + (-(X * α * β * d)) • q') =
        (α / (α + β) - A / (2 + 2 * c)) • p + (-(X * α * β * d) / (2 + 2 * c)) • q +
        (β / (α + β) - A' / (2 + 2 * c)) • p' + (X * α * β * d / (2 + 2 * c)) • q' := by
      ext v
      simp only [_root_.add_apply, _root_.sub_apply,
        _root_.smul_apply, smul_eq_mul]
      ring
    rw [h8, ← sub_nonneg]
    rw [inv_mul_eq_div, h7]
    have h9 : 0 < c ^ 2 - 1 := by nlinarith
    have h10 : 0 < c - 1 := by linarith
    positivity

end Deriv

/-! ### Lipschitz maps -/

section Lipschitz

variable {α : Type*} [PseudoEMetricSpace α] {a s b t : α → ℝ}

private theorem contDiff_coshDist (X : ℝ) :
    ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ × ℝ => coshDist X q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold coshDist
  fun_prop

theorem locallyLipschitz_midW (hX : 0 ≤ X) (ha : LocallyLipschitz a) (hs : LocallyLipschitz s)
    (hb : LocallyLipschitz b) (ht : LocallyLipschitz t) :
    LocallyLipschitz fun y => midW X (a y) (s y) (b y) (t y) := by
  have h1 : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ × ℝ => midW X q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    refine ContDiff.sub (ContDiff.log (by fun_prop) fun q => by positivity)
      ((ContDiff.log (contDiff_const.add (contDiff_const.mul (contDiff_coshDist X)))
        fun q => ?_).div_const 2)
    linarith [one_le_coshDist hX q.1 q.2.1 q.2.2.1 q.2.2.2]
  exact (h1.locallyLipschitz.comp (ha.prodMk (hs.prodMk (hb.prodMk ht))) :)

theorem locallyLipschitz_midXi (ha : LocallyLipschitz a) (hs : LocallyLipschitz s)
    (hb : LocallyLipschitz b) (ht : LocallyLipschitz t) :
    LocallyLipschitz fun y => midXi (a y) (s y) (b y) (t y) := by
  have h1 : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ × ℝ => midXi q.1 q.2.1 q.2.2.1 q.2.2.2 :=
    ContDiff.div (by fun_prop) (by fun_prop) fun q => by positivity
  exact (h1.locallyLipschitz.comp (ha.prodMk (hs.prodMk (hb.prodMk ht))) :)

/-- The distance of two locally Lipschitz maps is locally Lipschitz, also where they agree. -/
theorem locallyLipschitz_dist (hX : 0 ≤ X) (ha : LocallyLipschitz a) (hs : LocallyLipschitz s)
    (hb : LocallyLipschitz b) (ht : LocallyLipschitz t) :
    LocallyLipschitz fun y => dist X (a y) (s y) (b y) (t y) := by
  have g1 : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ × ℝ => sinh ((q.1 - q.2.2.1) / 2) := by fun_prop
  have g2 : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ × ℝ =>
    √X * rexp ((q.1 + q.2.2.1) / 2) * (q.2.1 - q.2.2.2) / 2 := by fun_prop
  have h1 : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ × ℝ => ((sinh ((q.1 - q.2.2.1) / 2) : ℝ) : ℂ) +
      ((√X * rexp ((q.1 + q.2.2.1) / 2) * (q.2.1 - q.2.2.2) / 2 : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp g1).add
      ((Complex.ofRealCLM.contDiff.comp g2).mul contDiff_const)
  have h2 : ContDiff ℝ 1 fun r : ℝ => 2 * arsinh r := contDiff_const.mul contDiff_arsinh
  have h3 := h2.locallyLipschitz.comp ((lipschitzWith_one_norm (E := ℂ)).locallyLipschitz.comp
    (h1.locallyLipschitz.comp (ha.prodMk (hs.prodMk (hb.prodMk ht)))))
  convert h3 using 2 with y
  simp only [Function.comp_apply, Complex.norm_add_mul_I]
  exact dist_eq_arsinh hX _ _ _ _

end Lipschitz

end Horocyclic
