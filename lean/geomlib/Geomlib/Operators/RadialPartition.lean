/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Localisation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quadratic partitions of unity from functions of the norm

Pairs `cos θ`, `sin θ` for a Lipschitz function `θ` are quadratic partitions of unity, and
`|d cos θ|² + |d sin θ|² ≤ L²` where `L` is the Lipschitz constant of `θ` at the point. With
functions `θ` of the norm one obtains partitions into a ball and the outside of a ball, with a
linear or with a logarithmic transition, and the partition of `E \ {0}` into dyadic shells.

## Main statements

* `RadialPartition.pair θ`: the functions `cos θ`, `sin θ`.
* `RadialPartition.linear`: the angle which grows linearly from `0` to `π / 2` for
  `r ≤ ‖x‖ ≤ R`; the derivatives are at most `π / (2 (R - r))`.
* `RadialPartition.log`: the angle which grows like `log ‖x‖`; the derivatives at `x` are at most
  `π / (2 ‖x‖ log (R / r))`.
* `RadialPartition.dyadic ℓ j`: functions supported in the shells `|log ‖x‖ - j ℓ| ≤ ℓ`.
* `RadialPartition.exists_slowCutoff_seq`: cut-off functions `χ k → 1` with bounded support such
  that `sup ‖x‖ ‖dχ k‖ → 0`.
-/

open Set Filter Metric Real
open scoped Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace RadialPartition

/-! ### Pairs `cos θ`, `sin θ` -/

/-- The pair of functions `cos θ`, `sin θ`. -/
noncomputable def pair (θ : E → ℝ) : Fin 2 → E → ℝ := ![fun x => cos (θ x), fun x => sin (θ x)]

omit [NormedSpace ℝ E] in
theorem isQuadraticPartition_pair (θ : E → ℝ) : IsQuadraticPartition (pair θ) univ where
  isOpen := isOpen_univ
  locallyFinite x _ := ⟨univ, univ_mem, Set.toFinite _⟩
  finsum_sq x _ := by simp [finsum_eq_sum_of_fintype, pair]

omit [NormedSpace ℝ E] in
theorem lipschitzWith_pair {θ : E → ℝ} {L : ℝ≥0} (h : LipschitzWith L θ) (j : Fin 2) :
    LipschitzWith L (pair θ j) := by
  fin_cases j
  · exact one_mul L ▸ Real.lipschitzWith_cos.comp h
  · exact one_mul L ▸ Real.lipschitzWith_sin.comp h

/-- The norm of the derivative is at most `L` if the difference quotients at the point are bounded
by every number greater than `L`. -/
theorem norm_fderiv_le_of_forall_gt {f : E → ℝ} {x : E} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ L' > L, ∀ᶠ y in 𝓝 x, |f y - f x| ≤ L' * ‖y - x‖) : ‖fderiv ℝ f x‖ ≤ L :=
  le_of_forall_gt_imp_ge_of_dense fun L' hL' =>
    norm_fderiv_le_of_lip' ℝ (hL.trans hL'.le) (h L' hL')

/-- **The derivatives of `cos θ` and `sin θ`**: the sum of the squares is at most `L²`, if the
difference quotients of `θ` at the point are bounded by every number greater than `L`. The function
`θ` need not be differentiable. -/
theorem sum_norm_sq_fderiv_pair_le {θ : E → ℝ} {x : E} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ L' > L, ∀ᶠ y in 𝓝 x, |θ y - θ x| ≤ L' * ‖y - x‖) :
    ∑ j, ‖fderiv ℝ (pair θ j) x‖ ^ 2 ≤ L ^ 2 := by
  have hc : ‖fderiv ℝ (fun y => cos (θ y)) x‖ ≤ L := norm_fderiv_le_of_forall_gt hL fun L' hL' =>
    (h L' hL').mono fun y hy => (Real.lipschitzWith_cos.dist_le_mul (θ y) (θ x)).trans (by
      rwa [NNReal.coe_one, one_mul, Real.dist_eq])
  have hs : ‖fderiv ℝ (fun y => sin (θ y)) x‖ ≤ L := norm_fderiv_le_of_forall_gt hL fun L' hL' =>
    (h L' hL').mono fun y hy => (Real.lipschitzWith_sin.dist_le_mul (θ y) (θ x)).trans (by
      rwa [NNReal.coe_one, one_mul, Real.dist_eq])
  rw [Fin.sum_univ_two]
  change ‖fderiv ℝ (fun y => cos (θ y)) x‖ ^ 2 + ‖fderiv ℝ (fun y => sin (θ y)) x‖ ^ 2 ≤ L ^ 2
  by_cases h1 : DifferentiableAt ℝ (fun y => cos (θ y)) x
  swap
  · rw [fderiv_zero_of_not_differentiableAt h1, norm_zero]
    nlinarith [norm_nonneg (fderiv ℝ (fun y => sin (θ y)) x)]
  by_cases h2 : DifferentiableAt ℝ (fun y => sin (θ y)) x
  swap
  · rw [fderiv_zero_of_not_differentiableAt h2, norm_zero]
    nlinarith [norm_nonneg (fderiv ℝ (fun y => cos (θ y)) x)]
  set A := fderiv ℝ (fun y => cos (θ y)) x with hA
  set B := fderiv ℝ (fun y => sin (θ y)) x with hB
  set a := cos (θ x) with ha
  set b := sin (θ x) with hb
  have hab : a ^ 2 + b ^ 2 = 1 := cos_sq_add_sin_sq _
  -- the derivative of `sin (θ - θ x)`
  have hω : HasFDerivAt (fun y => sin (θ y - θ x)) (a • B - b • A) x := by
    have h3 := (h2.hasFDerivAt.const_smul a).sub (h1.hasFDerivAt.const_smul b)
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [sin_sub, Pi.sub_apply, smul_eq_mul, Pi.smul_apply]
    ring
  have hωL : ‖a • B - b • A‖ ≤ L := by
    rw [← hω.fderiv]
    refine norm_fderiv_le_of_forall_gt hL fun L' hL' => (h L' hL').mono fun y hy => ?_
    rw [sub_self, sin_zero, sub_zero]
    exact (by simpa using abs_sin_sub_sin_le (θ y - θ x) 0 :
      |sin (θ y - θ x)| ≤ |θ y - θ x|).trans hy
  -- `a A + b B = 0`
  have h0 : a • A + b • B = 0 := by
    have h3 : HasFDerivAt (fun y => cos (θ y) ^ 2 + sin (θ y) ^ 2)
        ((2 * a) • A + (2 * b) • B) x := by
      convert (h1.hasFDerivAt.pow 2).add (h2.hasFDerivAt.pow 2) using 2 <;> simp [ha, hb, hA, hB]
    simp only [cos_sq_add_sin_sq] at h3
    have h4 := h3.unique (hasFDerivAt_const (1 : ℝ) x)
    have h5 : (2 : ℝ) • (a • A + b • B) = 0 := by
      rw [← h4, smul_add, smul_smul, smul_smul]
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  have e1 : A = (-b) • (a • B - b • A) := by
    have h3 : a • (a • A + b • B) = 0 := by rw [h0, smul_zero]
    calc A = (a ^ 2 + b ^ 2) • A - a • (a • A + b • B) := by rw [hab, h3, one_smul, sub_zero]
      _ = _ := by module
  have e2 : B = a • (a • B - b • A) := by
    have h3 : b • (a • A + b • B) = 0 := by rw [h0, smul_zero]
    calc B = (a ^ 2 + b ^ 2) • B - b • (a • A + b • B) := by rw [hab, h3, one_smul, sub_zero]
      _ = _ := by module
  have h6 : ‖A‖ ^ 2 + ‖B‖ ^ 2 = ‖a • B - b • A‖ ^ 2 := by
    have h7 : ‖A‖ ^ 2 = b ^ 2 * ‖a • B - b • A‖ ^ 2 := by
      conv_lhs => rw [e1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
    have h8 : ‖B‖ ^ 2 = a ^ 2 * ‖a • B - b • A‖ ^ 2 := by
      conv_lhs => rw [e2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [h7, h8, ← add_mul, add_comm (b ^ 2), hab, one_mul]
  rw [h6]
  exact pow_le_pow_left₀ (norm_nonneg _) hωL 2

theorem sum_norm_sq_fderiv_pair_le_of_lipschitz {θ : E → ℝ} {L : ℝ≥0} (h : LipschitzWith L θ)
    (x : E) : ∑ j, ‖fderiv ℝ (pair θ j) x‖ ^ 2 ≤ (L : ℝ) ^ 2 :=
  sum_norm_sq_fderiv_pair_le L.2 fun L' hL' => Eventually.of_forall fun y => by
    have h1 := h.dist_le_mul y x
    rw [Real.dist_eq, dist_eq_norm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hL'.le (norm_nonneg _))

/-! ### The angles -/

/-- The function which is `0` for `t ≤ 0`, equal to `π / 2` for `1 ≤ t`, and linear between. -/
noncomputable def angle (t : ℝ) : ℝ := π / 2 * max 0 (min t 1)

theorem angle_of_nonpos {t : ℝ} (h : t ≤ 0) : angle t = 0 := by
  rw [angle, max_eq_left ((min_le_left _ _).trans h), mul_zero]

theorem angle_of_one_le {t : ℝ} (h : 1 ≤ t) : angle t = π / 2 := by
  rw [angle, min_eq_right h, max_eq_right zero_le_one, mul_one]

theorem angle_mem_Icc (t : ℝ) : angle t ∈ Icc 0 (π / 2) := by
  have hπ := Real.pi_pos
  refine ⟨mul_nonneg (by positivity) (le_max_left _ _), ?_⟩
  exact mul_le_of_le_one_right (by positivity) (max_le zero_le_one (min_le_right _ _))

theorem abs_angle_sub_le (s t : ℝ) : |angle s - angle t| ≤ π / 2 * |s - t| := by
  rw [angle, angle, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : LipschitzWith 1 fun t : ℝ => max 0 (min t 1) :=
    (LipschitzWith.id.min_const 1).const_max 0
  simpa [Real.dist_eq] using h1.dist_le_mul s t

/-- **The linear transition** between the ball of radius `r` and the outside of the ball of radius
`R`. -/
noncomputable def linear (r R : ℝ) (x : E) : ℝ := angle ((‖x‖ - r) / (R - r))

omit [NormedSpace ℝ E] in
theorem lipschitzWith_linear {r R : ℝ} (h : r < R) :
    LipschitzWith (π / (2 * (R - r))).toNNReal (linear r R : E → ℝ) := by
  have h1 : 0 < R - r := sub_pos.2 h
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
  refine (abs_angle_sub_le _ _).trans ?_
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos h1]
  calc π / 2 * (|‖x‖ - ‖y‖| / (R - r)) ≤ π / 2 * (‖x - y‖ / (R - r)) := by
        gcongr
        exact abs_norm_sub_norm_le x y
    _ = _ := by field_simp

omit [NormedSpace ℝ E] in
theorem linear_of_le {r R : ℝ} (h : r < R) {x : E} (hx : ‖x‖ ≤ r) : linear r R x = 0 :=
  angle_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_nonneg.2 h.le))

omit [NormedSpace ℝ E] in
theorem linear_of_ge {r R : ℝ} (h : r < R) {x : E} (hx : R ≤ ‖x‖) : linear r R x = π / 2 :=
  angle_of_one_le ((one_le_div (sub_pos.2 h)).2 (sub_le_sub_right hx r))

/-- The logarithm is Lipschitz away from zero. -/
theorem abs_log_sub_log_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]
    exact this hb ha (le_of_not_ge h)
  have ha' := hm.trans_le ha
  have hb' := hm.trans_le hb
  rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hb' h)), abs_of_nonneg (sub_nonneg.2 h),
    ← Real.log_div ha'.ne' hb'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans ?_
  rw [div_sub_one hb'.ne']
  exact div_le_div_of_nonneg_left (sub_nonneg.2 h) hm hb

omit [NormedSpace ℝ E] in
/-- The difference quotients of `log ‖x‖` at `x ≠ 0` are bounded by every number greater than
`‖x‖⁻¹`. -/
theorem eventually_abs_log_norm_sub_le {x : E} (hx : x ≠ 0) {L : ℝ} (hL : ‖x‖⁻¹ < L) :
    ∀ᶠ y in 𝓝 x, y ≠ 0 ∧ |Real.log ‖y‖ - Real.log ‖x‖| ≤ L * ‖y - x‖ := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hL0 : 0 < L := (inv_pos.2 hx').trans hL
  have h1 : L⁻¹ < ‖x‖ := inv_lt_of_inv_lt₀ hx' hL
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h1)] with y hy
  refine ⟨norm_pos_iff.1 ((inv_pos.2 hL0).trans hy), ?_⟩
  refine (abs_log_sub_log_le (inv_pos.2 hL0) hy.le h1.le).trans ?_
  rw [div_inv_eq_mul, mul_comm]
  gcongr
  exact abs_norm_sub_norm_le y x

/-- **The logarithmic transition** between the ball of radius `r` and the outside of the ball of
radius `R`. -/
noncomputable def log (r R : ℝ) (x : E) : ℝ :=
  angle ((Real.log (max ‖x‖ r) - Real.log r) / Real.log (R / r))

section log

variable {r R : ℝ} (hr : 0 < r) (h : r < R)

include hr h

theorem log_div_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).2 h)

omit [NormedSpace ℝ E] in
theorem abs_log_sub_le (x y : E) : |log r R x - log r R y| ≤
    π / (2 * Real.log (R / r)) * |Real.log (max ‖x‖ r) - Real.log (max ‖y‖ r)| := by
  have h1 := log_div_pos hr h
  refine (abs_angle_sub_le _ _).trans (le_of_eq ?_)
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos h1]
  field_simp

omit [NormedSpace ℝ E] in
theorem lipschitzWith_log :
    LipschitzWith (π / (2 * r * Real.log (R / r))).toNNReal (log r R : E → ℝ) := by
  have h1 := log_div_pos hr h
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
  refine (abs_log_sub_le hr h x y).trans ?_
  have h2 : |Real.log (max ‖x‖ r) - Real.log (max ‖y‖ r)| ≤ ‖x - y‖ / r := by
    refine (abs_log_sub_log_le hr (le_max_right _ _) (le_max_right _ _)).trans ?_
    gcongr
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le x y)
  calc _ ≤ π / (2 * Real.log (R / r)) * (‖x - y‖ / r) := by gcongr
    _ = _ := by field_simp

omit [NormedSpace ℝ E] in
omit hr h in
theorem log_of_le {x : E} (hx : ‖x‖ ≤ r) : log r R x = 0 := by
  rw [log, max_eq_right hx, sub_self, zero_div]
  exact angle_of_nonpos le_rfl

omit [NormedSpace ℝ E] in
theorem log_of_ge {x : E} (hx : R ≤ ‖x‖) : log r R x = π / 2 := by
  refine angle_of_one_le ((one_le_div (log_div_pos hr h)).2 ?_)
  rw [max_eq_left (h.le.trans hx), ← Real.log_div ((hr.trans h).trans_le hx).ne' hr.ne']
  exact Real.log_le_log (div_pos (hr.trans h) hr) (by gcongr)

/-- The derivatives for the logarithmic transition. -/
theorem sum_norm_sq_fderiv_pair_log_le {x : E} (hx : x ≠ 0) :
    ∑ j, ‖fderiv ℝ (pair (log r R) j) x‖ ^ 2 ≤ (π / (2 * ‖x‖ * Real.log (R / r))) ^ 2 := by
  have h1 := log_div_pos hr h
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hπ := Real.pi_pos
  refine sum_norm_sq_fderiv_pair_le (by positivity) fun L' hL' => ?_
  set c := π / (2 * Real.log (R / r))
  have hc : 0 < c := by positivity
  have h2 : ‖x‖⁻¹ < L' / c := by
    rw [lt_div_iff₀ hc]
    refine lt_of_eq_of_lt ?_ hL'
    simp only [c]
    field_simp
  filter_upwards [eventually_abs_log_norm_sub_le hx h2] with y ⟨hy, hyL⟩
  have h3 (z : E) (hz : z ≠ 0) : Real.log (max ‖z‖ r) = max (Real.log ‖z‖) (Real.log r) :=
    Real.strictMonoOn_log.monotoneOn.map_max (norm_pos_iff.2 hz) hr
  refine (abs_log_sub_le hr h y x).trans ?_
  rw [h3 y hy, h3 x hx]
  calc _ ≤ c * (L' / c * ‖y - x‖) := by
        gcongr
        exact (abs_max_sub_max_le_abs _ _ _).trans hyL
    _ = _ := by field_simp

end log

/-! ### Slow cut-off functions -/

/-- **Slow cut-off functions**: Lipschitz functions with bounded support, which are equal to `1` on
larger and larger balls, take values in `[0, 1]`, and for which `‖x‖ ‖dχ x‖` tends to zero
uniformly. If `E` has finite dimension, the supports are compact. -/
theorem exists_slowCutoff_seq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ (χ : ℕ → E → ℝ) (ε : ℕ → ℝ), (∀ k, ∃ L, LipschitzWith L (χ k)) ∧
      (∀ k x, χ k x ∈ Icc (0 : ℝ) 1) ∧ (∀ (k : ℕ) x, ‖x‖ ≤ k + 1 → χ k x = 1) ∧
      (∀ (k : ℕ) x, ((k : ℝ) + 2) ^ 2 ≤ ‖x‖ → χ k x = 0) ∧
      (∀ k x, ‖x‖ * ‖fderiv ℝ (χ k) x‖ ≤ ε k) ∧ Tendsto ε atTop (𝓝 0) := by
  have hr (k : ℕ) : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hR (k : ℕ) : (k : ℝ) + 2 < ((k : ℝ) + 2) ^ 2 := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    nlinarith
  have hq (k : ℕ) : ((k : ℝ) + 2) ^ 2 / (k + 2) = k + 2 := by
    rw [sq, mul_div_assoc, div_self (hr k).ne', mul_one]
  refine ⟨fun k => pair (log ((k : ℝ) + 2) (((k : ℝ) + 2) ^ 2)) 0,
    fun k => π / 2 / Real.log (k + 2), fun k => ⟨_, lipschitzWith_pair
      (lipschitzWith_log (hr k) (hR k)) 0⟩, fun k x => ?_, fun k x hx => ?_, fun k x hx => ?_,
      fun k x => ?_, ?_⟩
  · have h1 : log ((k : ℝ) + 2) (((k : ℝ) + 2) ^ 2) x ∈ Icc 0 (π / 2) := angle_mem_Icc _
    exact ⟨cos_nonneg_of_mem_Icc ⟨by linarith [h1.1, Real.pi_pos], h1.2⟩, cos_le_one _⟩
  · change cos (log _ _ x) = 1
    rw [log_of_le (by linarith), cos_zero]
  · change cos (log _ _ x) = 0
    rw [log_of_ge (hr k) (hR k) hx, cos_pi_div_two]
  · have hl : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith [(k.cast_nonneg : (0:ℝ) ≤ k)])
    have hπ := Real.pi_pos
    rcases eq_or_ne x 0 with rfl | hx
    · rw [norm_zero, zero_mul]
      positivity
    · have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      have h1 := sum_norm_sq_fderiv_pair_log_le (hr k) (hR k) hx
      rw [hq, Fin.sum_univ_two] at h1
      have h2 : ‖fderiv ℝ (pair (log ((k : ℝ) + 2) (((k : ℝ) + 2) ^ 2)) 0) x‖ ≤
          π / (2 * ‖x‖ * Real.log (k + 2)) :=
        le_of_sq_le_sq ((le_add_of_nonneg_right (by positivity)).trans h1) (by positivity)
      calc _ ≤ ‖x‖ * (π / (2 * ‖x‖ * Real.log (k + 2))) := by gcongr
        _ = _ := by field_simp
  · refine Tendsto.const_div_atTop (Real.tendsto_log_atTop.comp ?_) _
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-! ### Dyadic shells -/

theorem angle_one_sub {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : angle (1 - t) = π / 2 - angle t := by
  rw [angle, angle, min_eq_left h1, min_eq_left (sub_le_self _ h0), max_eq_right h0,
    max_eq_right (sub_nonneg.2 h1)]
  ring

/-- The function `cos (π |t| / 2)` for `|t| ≤ 1`, continued by zero. -/
noncomputable def bump (t : ℝ) : ℝ := cos (angle |t|)

theorem bump_mem_Icc (t : ℝ) : bump t ∈ Icc 0 1 := by
  have h1 := angle_mem_Icc |t|
  exact ⟨cos_nonneg_of_mem_Icc ⟨by linarith [h1.1, Real.pi_pos], h1.2⟩, cos_le_one _⟩

theorem bump_zero : bump 0 = 1 := by
  rw [bump, abs_zero, angle_of_nonpos le_rfl, cos_zero]

theorem bump_of_one_le {t : ℝ} (h : 1 ≤ |t|) : bump t = 0 := by
  rw [bump, angle_of_one_le h, cos_pi_div_two]

theorem bump_of_nonneg {t : ℝ} (h : 0 ≤ t) : bump t = cos (angle t) := by rw [bump, abs_of_nonneg h]

theorem bump_sub_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : bump (t - 1) = sin (angle t) := by
  rw [bump, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1), angle_one_sub h0 h1,
    cos_pi_div_two_sub]

theorem abs_bump_sub_le (s t : ℝ) : |bump s - bump t| ≤ π / 2 * |s - t| := by
  have hπ := Real.pi_pos
  refine (abs_cos_sub_cos_le _ _).trans ((abs_angle_sub_le _ _).trans ?_)
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub s t) (by positivity)

/-- The functions of the partition into **dyadic shells**: `dyadic ℓ j` is supported in the shell
`|log ‖x‖ - j ℓ| ≤ ℓ`. -/
noncomputable def dyadic (ℓ : ℝ) (j : ℤ) (x : E) : ℝ :=
  bump (Real.log (max ‖x‖ (exp ((j - 1) * ℓ))) / ℓ - j)

section dyadic

variable {ℓ : ℝ} (hℓ : 0 < ℓ)

include hℓ

omit [NormedSpace ℝ E] in
theorem lipschitzWith_dyadic (j : ℤ) :
    LipschitzWith (π / (2 * ℓ * exp ((j - 1) * ℓ))).toNNReal (dyadic ℓ j : E → ℝ) := by
  have hπ := Real.pi_pos
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
  refine (abs_bump_sub_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hℓ]
  have h2 : |Real.log (max ‖x‖ (exp ((j - 1) * ℓ))) - Real.log (max ‖y‖ (exp ((j - 1) * ℓ)))| ≤
      ‖x - y‖ / exp ((j - 1) * ℓ) := by
    refine (abs_log_sub_log_le (exp_pos _) (le_max_right _ _) (le_max_right _ _)).trans ?_
    gcongr
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le x y)
  calc _ ≤ π / 2 * (‖x - y‖ / exp ((j - 1) * ℓ) / ℓ) := by gcongr
    _ = _ := by field_simp

omit [NormedSpace ℝ E] in
theorem dyadic_eq {x : E} (hx : x ≠ 0) (j : ℤ) : dyadic ℓ j x = bump (Real.log ‖x‖ / ℓ - j) := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  rcases le_total (exp ((j - 1) * ℓ)) ‖x‖ with h | h
  · rw [dyadic, max_eq_left h]
  · have h1 : Real.log ‖x‖ / ℓ ≤ j - 1 := by
      rw [div_le_iff₀ hℓ, ← Real.log_exp ((j - 1) * ℓ)]
      exact Real.log_le_log hx' h
    rw [dyadic, max_eq_right h, Real.log_exp, mul_div_cancel_right₀ _ hℓ.ne',
      bump_of_one_le (t := (j : ℝ) - 1 - j) (by norm_num), bump_of_one_le]
    rw [le_abs]
    right
    linarith

omit hℓ in
/-- At most two of the numbers `bump (t - j)` are different from zero. -/
theorem bump_sub_int_eq_zero {t : ℝ} {j : ℤ} (h1 : j ≠ ⌊t⌋) (h2 : j ≠ ⌊t⌋ + 1) :
    bump (t - j) = 0 := by
  refine bump_of_one_le ?_
  rcases lt_or_gt_of_ne h1 with h3 | h3
  · have h4 : ((j + 1 : ℤ) : ℝ) ≤ t :=
      (Int.cast_le.2 (Int.add_one_le_of_lt h3)).trans (Int.floor_le t)
    push_cast at h4
    exact (by linarith : 1 ≤ t - j).trans (le_abs_self _)
  · have h4 : ⌊t⌋ + 1 + 1 ≤ j :=
      Int.add_one_le_of_lt (lt_of_le_of_ne (Int.add_one_le_of_lt h3) h2.symm)
    have h5 : ((⌊t⌋ + 1 + 1 : ℤ) : ℝ) ≤ j := Int.cast_le.2 h4
    push_cast at h5
    have h6 := Int.lt_floor_add_one t
    exact (by linarith : 1 ≤ -(t - j)).trans (neg_le_abs _)

omit [NormedSpace ℝ E] in
theorem isQuadraticPartition_dyadic : IsQuadraticPartition (dyadic ℓ : ℤ → E → ℝ) {0}ᶜ where
  isOpen := isOpen_compl_singleton
  locallyFinite x hx := by
    have hx' : x ≠ 0 := hx
    set t := Real.log ‖x‖ / ℓ
    have hc : ContinuousAt (fun y : E => Real.log ‖y‖ / ℓ) x :=
      (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hx')).div_const ℓ
    refine ⟨{y | y ≠ 0 ∧ Real.log ‖y‖ / ℓ ∈ Ioo (t - 1) (t + 1)}, ?_, ?_⟩
    · filter_upwards [isOpen_compl_singleton.mem_nhds hx, hc.eventually
        (Ioo_mem_nhds (sub_one_lt t) (lt_add_one t))] with y hy hy' using ⟨hy, hy'⟩
    · refine (Set.finite_Icc ⌊t - 2⌋ ⌈t + 2⌉).subset ?_
      rintro j ⟨y, ⟨hy, hy1, hy2⟩, hj⟩
      rw [dyadic_eq hℓ hy] at hj
      have h1 : |Real.log ‖y‖ / ℓ - j| < 1 := lt_of_not_ge fun h => hj (bump_of_one_le h)
      rw [abs_lt] at h1
      constructor
      · exact Int.cast_le.1 ((Int.floor_le (t - 2)).trans (by linarith : t - 2 ≤ (j : ℝ)))
      · exact Int.cast_le.1 ((by linarith : (j : ℝ) ≤ t + 2).trans (Int.le_ceil (t + 2)))
  finsum_sq x hx := by
    have hx' : x ≠ 0 := hx
    set t := Real.log ‖x‖ / ℓ
    simp only [dyadic_eq hℓ hx']
    rw [finsum_eq_sum_of_support_subset (s := {⌊t⌋, ⌊t⌋ + 1}) _ fun j hj => ?_,
      Finset.sum_pair (by simp)]
    · have h0 : 0 ≤ t - ⌊t⌋ := sub_nonneg.2 (Int.floor_le t)
      have h1 : t - ⌊t⌋ ≤ 1 := by linarith [Int.lt_floor_add_one t]
      rw [bump_of_nonneg h0, Int.cast_add, Int.cast_one, ← sub_sub, bump_sub_one h0 h1]
      exact cos_sq_add_sin_sq _
    · by_contra h0
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
        not_or] at h0
      exact hj (by simp [t, bump_sub_int_eq_zero h0.1 h0.2])

/-- The derivatives of the functions of the dyadic partition. -/
theorem tsum_eNorm_sq_fderiv_dyadic_le {x : E} (hx : x ≠ 0) :
    ∑' j, ‖fderiv ℝ (dyadic ℓ j) x‖ₑ ^ 2 ≤ ENNReal.ofReal ((π / (2 * ℓ * ‖x‖)) ^ 2) := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hπ := Real.pi_pos
  set t := Real.log ‖x‖ / ℓ with ht
  set m := ⌊t⌋
  have hm : (m : ℝ) ≤ t := Int.floor_le t
  have hm' : t < m + 1 := Int.lt_floor_add_one t
  rcases hm.eq_or_lt with h0 | h0
  · -- on the spheres `log ‖x‖ = m ℓ` all functions have an extremum
    have h1 (j : ℤ) : fderiv ℝ (dyadic ℓ j) x = 0 := by
      have hv : dyadic ℓ j x = bump ((m : ℝ) - j) := by rw [dyadic_eq hℓ hx, ← ht, ← h0]
      by_cases hj : j = m
      · refine IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y => ?_)
        rw [hv, hj, sub_self, bump_zero]
        exact (bump_mem_Icc _).2
      · refine IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => ?_)
        have h2 : (1 : ℝ) ≤ |(m : ℝ) - j| := by
          have h3 := Int.one_le_abs (sub_ne_zero.2 (Ne.symm hj))
          exact_mod_cast h3
        rw [hv, bump_of_one_le h2]
        exact (bump_mem_Icc _).1
    simp [h1]
  · -- between two spheres the functions are `cos θ`, `sin θ` and zero
    set θ : E → ℝ := fun y => angle (Real.log ‖y‖ / ℓ - m) with hθ
    have hc : ContinuousAt (fun y : E => Real.log ‖y‖ / ℓ) x :=
      (continuous_norm.continuousAt.log hx'.ne').div_const ℓ
    have hev : ∀ᶠ y in 𝓝 x, y ≠ 0 ∧ Real.log ‖y‖ / ℓ ∈ Ioo (m : ℝ) (m + 1) :=
      (show ∀ᶠ y in 𝓝 x, y ≠ 0 from isOpen_compl_singleton.mem_nhds hx).and
        (hc.eventually (Ioo_mem_nhds h0 hm'))
    have hfl {s : ℝ} (hs : s ∈ Ioo (m : ℝ) (m + 1)) : ⌊s⌋ = m := Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩
    have e0 (j : ℤ) (h1 : j ≠ m) (h2 : j ≠ m + 1) : fderiv ℝ (dyadic ℓ j) x = 0 := by
      have h3 : dyadic ℓ j =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hev] with y ⟨hy, hy'⟩
        rw [dyadic_eq hℓ hy]
        exact bump_sub_int_eq_zero (by rwa [hfl hy']) (by rwa [hfl hy'])
      rw [h3.fderiv_eq]
      exact fderiv_const_apply _
    have e1 : fderiv ℝ (dyadic ℓ m) x = fderiv ℝ (pair θ 0) x := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hev] with y ⟨hy, hy'⟩
      rw [dyadic_eq hℓ hy, bump_of_nonneg (sub_nonneg.2 hy'.1.le)]
      rfl
    have e2 : fderiv ℝ (dyadic ℓ (m + 1)) x = fderiv ℝ (pair θ 1) x := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hev] with y ⟨hy, hy'⟩
      rw [dyadic_eq hℓ hy, Int.cast_add, Int.cast_one, ← sub_sub,
        bump_sub_one (sub_nonneg.2 hy'.1.le) (by linarith [hy'.2])]
      rfl
    rw [tsum_eq_sum (s := {m, m + 1}) fun j hj => ?_, Finset.sum_pair (by simp), e1, e2,
      ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [← Fin.sum_univ_two fun j => ‖fderiv ℝ (pair θ j) x‖ ^ 2]
      refine sum_norm_sq_fderiv_pair_le (by positivity) fun L' hL' => ?_
      have h2 : ‖x‖⁻¹ < L' / (π / (2 * ℓ)) := by
        rw [lt_div_iff₀ (by positivity)]
        refine lt_of_eq_of_lt ?_ hL'
        field_simp
      filter_upwards [eventually_abs_log_norm_sub_le hx h2] with y ⟨hy, hyL⟩
      refine (abs_angle_sub_le _ _).trans ?_
      rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hℓ]
      calc _ ≤ π / 2 * (L' / (π / (2 * ℓ)) * ‖y - x‖ / ℓ) := by gcongr
        _ = _ := by field_simp
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [e0 j hj.1 hj.2]
      simp

end dyadic

/-! ### Checks -/

/-- For the angle `x` on the real line the sum of the squares of the derivatives is exactly `1`. -/
example (x : ℝ) : ∑ j, ‖fderiv ℝ (pair (fun x : ℝ => x) j) x‖ ^ 2 = 1 := by
  have h1 : fderiv ℝ (fun x : ℝ => cos x) x = ContinuousLinearMap.toSpanSingleton ℝ (-sin x) :=
    (Real.hasDerivAt_cos x).hasFDerivAt.fderiv
  have h2 : fderiv ℝ (fun x : ℝ => sin x) x = ContinuousLinearMap.toSpanSingleton ℝ (cos x) :=
    (Real.hasDerivAt_sin x).hasFDerivAt.fderiv
  rw [Fin.sum_univ_two]
  change ‖fderiv ℝ (fun x : ℝ => cos x) x‖ ^ 2 + ‖fderiv ℝ (fun x : ℝ => sin x) x‖ ^ 2 = 1
  rw [h1, h2, ContinuousLinearMap.norm_toSpanSingleton, ContinuousLinearMap.norm_toSpanSingleton,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, neg_sq, sin_sq_add_cos_sq]

/-- The function `dyadic ℓ j` is equal to `1` on the sphere `‖x‖ = exp (j ℓ)`. -/
example {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℤ) {x : E} (hx : ‖x‖ = exp (j * ℓ)) : dyadic ℓ j x = 1 := by
  rw [dyadic_eq hℓ (norm_pos_iff.1 (hx ▸ exp_pos _)), hx, Real.log_exp,
    mul_div_cancel_right₀ _ hℓ.ne', sub_self, bump_zero]

end RadialPartition
