/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SpecialFunctions.BesselZeroBounds
import Geomlib.MeasureTheory.SphereMoments
import Geomlib.Spectral.AntipodalBall
import Geomlib.Spectral.BallAngularModes

/-!
# The lowest eigenvalue of the flat ball with antipodal points of the boundary identified

The functions on `AntipodalBall n` are the functions `w` on the closed unit ball of `ℝⁿ` with
`w(-z) = w(z)` on the unit sphere. The odd ones vanish on the boundary, the even ones satisfy the
condition of Neumann. The lowest mode is even, of degree `2` in the angle:
`w = r^{1-n/2} J(√μ r) Y₂` with the Bessel function of the index `n/2 + 1`.

## Main statements

* `AntipodalBall.mul_variance_le_energy`, `AntipodalBall.exists_energy_le_mul_variance`: the two
  bounds.
* `AntipodalBall.firstEigenvalue_seven`: in dimension seven it lies between `18.7746` and `18.7747`.
* `AntipodalBall.firstEigenvalue_eq`: the lowest eigenvalue is the number `μ` for which
  `R(r) = r² ₀F₁(; n/2 + 2; -μ r²/4)` satisfies `R'(1) = 0`, if `R` has no zero in `(0, 1]`, if
  `₀F₁(; n/2; -μ r²/4)` has none in `[0, 1]`, and if `μ` is at most the square of the Neumann number
  of the radial functions.
-/

open MeasureTheory Set Filter Metric Module
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

namespace MetricMeasure

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

namespace AntipodalBall

variable {n : ℕ} [NeZero n]

/-! ### Functions on the space and functions on the ball -/

/-- A Lipschitz function on the ball with equal values at antipodal points of the boundary is a
Lipschitz function on the space, with the same constant. -/
theorem exists_lipschitzWith_lift {W : 𝔼 n → ℝ} {K : ℝ≥0}
    (hW : LipschitzOnWith K W (closedBall 0 1)) (hb : ∀ z, ‖z‖ = 1 → W (-z) = W z) :
    ∃ u : AntipodalBall n → ℝ, LipschitzWith K u ∧ ∀ x, ‖x‖ ≤ 1 → u (ofPoint x) = W x := by
  choose x hx hxp using exists_mk_eq (n := n)
  have hWn : ∀ {a b : 𝔼 n}, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → |W a - W b| ≤ K * ‖a - b‖ := fun {a b} ha hb => by
    rw [← dist_eq_norm, ← Real.dist_eq]
    exact hW.dist_le_mul a (by simpa using ha) b (by simpa using hb)
  refine ⟨fun p => W (x p), LipschitzWith.of_dist_le_mul fun p q => ?_, fun y hy => ?_⟩
  · have h1 : dist p q = min ‖x p - x q‖ (jump (x p) (x q)) := by
      conv_lhs => rw [← hxp p, ← hxp q, dist_mk]
    rw [h1, Real.dist_eq]
    rcases min_choice ‖x p - x q‖ (jump (x p) (x q)) with h | h <;> rw [h]
    · exact hWn (hx p) (hx q)
    · obtain ⟨z, hz, h2⟩ := exists_jump_eq (x p) (x q)
      rw [h2, mul_add]
      have h3 := hWn (hx p) hz.le
      have h4 := hWn (a := -z) (by simp [hz]) (hx q)
      rw [hb z hz, ← norm_neg, neg_sub, sub_neg_eq_add, add_comm (x q)] at h4
      have h5 := abs_sub_le (W (x p)) (W z) (W (x q))
      linarith
  · have h1 := hxp (ofPoint y)
    rw [ofPoint_eq hy, mk_eq_mk_iff] at h1
    beta_reduce
    rw [ofPoint_eq hy]
    rcases h1 with h1 | ⟨h1, h2⟩
    · rw [h1]
    · exact ((congrArg W h2).trans (hb _ h1)).symm

/-- The map from the Euclidean space is measurable. -/
theorem measurable_ofPoint : Measurable (ofPoint : 𝔼 n → AntipodalBall n) :=
  lipschitzWith_ofPoint.continuous.measurable

/-- An integral over the space is an integral over the ball. -/
theorem integral_vol_eq {f : AntipodalBall n → ℝ} (hf : Continuous f) :
    ∫ p, f p ∂vol n (AntipodalBall n) = ∫ y in closedBall (0 : 𝔼 n) 1, f (ofPoint y) := by
  rw [vol_eq, integral_map measurable_ofPoint.aemeasurable hf.aestronglyMeasurable]

private theorem isFiniteMeasure_ball (n : ℕ) :
    IsFiniteMeasure (volume.restrict (closedBall (0 : 𝔼 n) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩

/-- The energy of a function on the space is at least the integral of `|∇w|²` for the function `w`
on the ball. -/
theorem integral_norm_fderiv_le_energy {u : AntipodalBall n → ℝ} {K : ℝ≥0}
    (hu : LipschitzWith K u) :
    ∫ y in closedBall (0 : 𝔼 n) 1, ‖fderiv ℝ (fun y => u (ofPoint y)) y‖ ^ 2 ≤
      energy (vol n (AntipodalBall n)) u := by
  have := isFiniteMeasure_ball n
  have hw : LipschitzWith K fun y : 𝔼 n => u (ofPoint y) := by
    simpa [Function.comp_def] using hu.comp lipschitzWith_ofPoint
  have hm : Measurable fun y : 𝔼 n => ‖fderiv ℝ (fun y => u (ofPoint y)) y‖ ^ 2 :=
    (measurable_fderiv ℝ _).norm.pow_const 2
  rw [energy, integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => sq_nonneg _)
    hm.aestronglyMeasurable]
  refine ENNReal.toReal_mono (lintegral_lipAt_sq_lt_top hu).ne ?_
  rw [vol_eq, lintegral_map ((measurable_lipAt hu.continuous).pow_const 2) measurable_ofPoint]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae hw.ae_differentiableAt] with y hy
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← lipAt_eq_enorm_fderiv hy]
  gcongr
  exact lipAt_comp_le_of_lipschitz lipschitzWith_ofPoint u y

/-- **The lower bound.** -/
theorem mul_variance_le_energy (hn : 3 ≤ n) {μ : ℝ} (hμ : 0 ≤ μ) (hj : μ ≤ besselZero n ^ 2)
    (hA0 : ∀ r ∈ Icc (0 : ℝ) 1, 0 < hyp (n / 2) (μ * r ^ 2))
    (hA : ∀ r ∈ Icc (0 : ℝ) 1, 0 < hyp (n / 2 + 2) (μ * r ^ 2))
    (h1 : 0 ≤ 2 * hyp (n / 2 + 2) μ - μ / (n + 4) * hyp (n / 2 + 3) μ)
    {u : AntipodalBall n → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    μ * variance (vol n (AntipodalBall n)) u ≤ energy (vol n (AntipodalBall n)) u := by
  have hw : LipschitzWith K fun y : 𝔼 n => u (ofPoint y) := by
    simpa [Function.comp_def] using hu.comp lipschitzWith_ofPoint
  obtain ⟨a, ha⟩ := exists_mul_integral_sq_le_of_antipodal hn hw
    (fun z hz => congrArg u (ofPoint_neg hz)) hj hA0 hA h1
  refine le_trans ?_ (ha.trans (integral_norm_fderiv_le_energy hu))
  refine mul_le_mul_of_nonneg_left ?_ hμ
  rw [← integral_vol_eq (f := fun p => (u p - a) ^ 2)
    ((hu.continuous.sub continuous_const).pow 2)]
  -- the variance is the smallest value
  have i1 : Integrable u (vol n (AntipodalBall n)) :=
    hu.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun p => u p ^ 2) (vol n (AntipodalBall n)) :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [variance_eq i1 i2]
  have hV : 0 < (vol n (AntipodalBall n)).real univ := by
    rw [vol_real_univ]
    exact omega_pos n
  have h3 : ∀ p, (u p - a) ^ 2 = u p ^ 2 - 2 * a * u p + a ^ 2 := fun p => by ring
  simp only [h3]
  have i3 : Integrable (fun p => u p ^ 2 - 2 * a * u p) (vol n (AntipodalBall n)) :=
    i2.sub (i1.const_mul _)
  rw [integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _),
    integral_const_mul, integral_const, smul_eq_mul]
  have h4 : 0 ≤ (∫ p, u p ∂vol n (AntipodalBall n) -
      (vol n (AntipodalBall n)).real univ * a) ^ 2 / (vol n (AntipodalBall n)).real univ := by
    positivity
  have h5 : (∫ p, u p ∂vol n (AntipodalBall n) -
      (vol n (AntipodalBall n)).real univ * a) ^ 2 / (vol n (AntipodalBall n)).real univ =
      (∫ p, u p ∂vol n (AntipodalBall n)) ^ 2 / (vol n (AntipodalBall n)).real univ -
        2 * a * ∫ p, u p ∂vol n (AntipodalBall n) +
          (vol n (AntipodalBall n)).real univ * a ^ 2 := by
    field_simp
    ring
  linarith

/-- In the interior the local Lipschitz constant of a function on the space is the norm of the
derivative of the function on the ball. -/
theorem lipAt_ofPoint_le {u : AntipodalBall n → ℝ} {W : 𝔼 n → ℝ}
    (h : ∀ x, ‖x‖ ≤ 1 → u (ofPoint x) = W x) {y : 𝔼 n} (hy : ‖y‖ < 1)
    (hW : DifferentiableAt ℝ W y) : lipAt u (ofPoint y) ≤ ‖fderiv ℝ W y‖ₑ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => lipAt_le_of_eventually ?_
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1
    (hW.hasFDerivAt.isLittleO.bound (NNReal.coe_pos.2 hε))
  have h2 : ∀ᶠ p in 𝓝 (ofPoint y), dist p (ofPoint y) < min δ (1 - ‖y‖) :=
    Metric.ball_mem_nhds _ (lt_min hδ (by linarith))
  filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with p hp
  obtain ⟨x, hx, rfl⟩ := exists_mk_eq p
  rw [← ofPoint_eq hx] at hp ⊢
  have h3 : dist (ofPoint x) (ofPoint y) = ‖x - y‖ := by
    rw [dist_ofPoint hx hy.le] at hp ⊢
    refine min_eq_left ?_
    by_contra! h4
    rw [min_eq_right h4.le] at hp
    obtain ⟨z, hz, h5⟩ := exists_jump_eq x y
    have h6 := norm_sub_norm_le z (-y)
    rw [norm_neg, sub_neg_eq_add, hz] at h6
    linarith [hp.trans_le (min_le_right _ _), norm_nonneg (x - z)]
  rw [h3] at hp
  have h4 := h1 (y := x) (by rw [dist_eq_norm]; exact hp.trans_le (min_le_left _ _))
  rw [h x hx, h y hy.le, edist_dist, h3, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add (norm_nonneg _) ε.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖W x - W y‖ = ‖(W x - W y - fderiv ℝ W y (x - y)) + fderiv ℝ W y (x - y)‖ := by
        rw [sub_add_cancel]
    _ ≤ ε * ‖x - y‖ + ‖fderiv ℝ W y‖ * ‖x - y‖ :=
        (norm_add_le _ _).trans (add_le_add h4 ((fderiv ℝ W y).le_opNorm _))
    _ = _ := by ring

/-- The energy of a function on the space, for a differentiable function on the ball. -/
theorem energy_le {u : AntipodalBall n → ℝ} {W : 𝔼 n → ℝ}
    (h : ∀ x, ‖x‖ ≤ 1 → u (ofPoint x) = W x) (hu : Continuous u) (hW : ContDiff ℝ 1 W) :
    energy (vol n (AntipodalBall n)) u ≤ ∫ y in closedBall (0 : 𝔼 n) 1, ‖fderiv ℝ W y‖ ^ 2 := by
  have hc : Continuous fun y => ‖fderiv ℝ W y‖ ^ 2 := (hW.continuous_fderiv one_ne_zero).norm.pow 2
  have hi : Integrable (fun y => ‖fderiv ℝ W y‖ ^ 2) (volume.restrict (closedBall (0 : 𝔼 n) 1)) :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rw [energy, integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => sq_nonneg _)
    hc.aestronglyMeasurable]
  refine ENNReal.toReal_mono hi.lintegral_lt_top.ne ?_
  rw [vol_eq, lintegral_map ((measurable_lipAt hu).pow_const 2) measurable_ofPoint]
  refine lintegral_mono_ae ?_
  have h1 : ∀ᵐ y : 𝔼 n, y ∉ sphere (0 : 𝔼 n) 1 :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere _ _ _)
  filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae h1] with y hy hy1
  rw [mem_closedBall_zero_iff] at hy
  rw [mem_sphere_zero_iff_norm] at hy1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  gcongr
  exact lipAt_ofPoint_le h (hy.lt_of_ne hy1) (hW.differentiable one_ne_zero y)

/-! ### The function of the lowest mode -/

section mode

/-- The function `₀F₁(; n/2 + 2; -μ |y|²/4) yᵢ yⱼ`. -/
def modeFun (n : ℕ) (μ : ℝ) (i j : Fin n) (y : 𝔼 n) : ℝ :=
  hyp (n / 2 + 2) (μ * ‖y‖ ^ 2) * (y i * y j)

omit [NeZero n] in
/-- The function is even. -/
theorem modeFun_neg (μ : ℝ) (i j : Fin n) (y : 𝔼 n) : modeFun n μ i j (-y) = modeFun n μ i j y := by
  simp [modeFun]

omit [NeZero n] in
/-- The gradient of the function. -/
theorem hasFDerivAt_modeFun (μ : ℝ) (i j : Fin n) (y : 𝔼 n) :
    HasFDerivAt (modeFun n μ i j) (innerSL ℝ
      ((-(μ / (n + 4)) * hyp (n / 2 + 3) (μ * ‖y‖ ^ 2) * (y i * y j)) • y +
        hyp (n / 2 + 2) (μ * ‖y‖ ^ 2) • (y j • EuclideanSpace.single i (1 : ℝ) +
          y i • EuclideanSpace.single j (1 : ℝ)))) y := by
  have h1 : HasFDerivAt (fun y : 𝔼 n => μ * ‖y‖ ^ 2) (μ • (2 • innerSL ℝ y)) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul μ
  have h2 := (hasDerivAt_hyp (c := n / 2 + 2) (by positivity)
    (μ * ‖y‖ ^ 2)).comp_hasFDerivAt y h1
  have h3 : ∀ k : Fin n, HasFDerivAt (fun y : 𝔼 n => y k)
      (EuclideanSpace.proj k : 𝔼 n →L[ℝ] ℝ) y := fun k =>
    (EuclideanSpace.proj k : 𝔼 n →L[ℝ] ℝ).hasFDerivAt
  refine (h2.mul ((h3 i).mul (h3 j))).congr_fderiv ?_
  ext v
  have h4 : (n / 2 + 2 + 1 : ℝ) = n / 2 + 3 := by ring
  have h5 : (4 * (n / 2 + 2) : ℝ) = 2 * (n + 4) := by ring
  have h6 : (n + 4 : ℝ) ≠ 0 := by positivity
  rw [h4, h5]
  change hyp (n / 2 + 2) (μ * ‖y‖ ^ 2) * (y i * v j + y j * v i) + (y i * y j) *
    (-(hyp (n / 2 + 3) (μ * ‖y‖ ^ 2) / (2 * (n + 4))) * (μ * (2 • (inner ℝ y v : ℝ)))) = _
  simp only [innerSL_apply_apply, two_nsmul, inner_add_left, inner_smul_left, conj_trivial,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  field_simp
  ring

omit [NeZero n] in
/-- The function is continuously differentiable. -/
theorem contDiff_modeFun (μ : ℝ) (i j : Fin n) : ContDiff ℝ 1 (modeFun n μ i j) := by
  have hd : ∀ c : ℝ, 0 < c → Continuous (hyp c) := fun c hc =>
    continuous_iff_continuousAt.2 fun u => (hasDerivAt_hyp hc u).continuousAt
  have h1 := hd (n / 2 + 2) (by positivity)
  have h2 := hd (n / 2 + 3) (by positivity)
  have h3 : ∀ k : Fin n, Continuous fun y : 𝔼 n => y k := fun k =>
    (EuclideanSpace.proj k : 𝔼 n →L[ℝ] ℝ).continuous
  refine contDiff_one_iff_fderiv.2 ⟨fun y => (hasFDerivAt_modeFun μ i j y).differentiableAt, ?_⟩
  have h4 : fderiv ℝ (modeFun n μ i j) = fun y => _ :=
    funext fun y => (hasFDerivAt_modeFun μ i j y).fderiv
  rw [h4]
  have h5 := h3 i
  have h6 := h3 j
  exact (innerSL ℝ).continuous.comp (by fun_prop)

omit [NeZero n] in
/-- `|∇w|²` on the sphere of radius `r`. -/
theorem norm_fderiv_modeFun_sq (μ : ℝ) {i j : Fin n} (hij : i ≠ j) (y : 𝔼 n) :
    ‖fderiv ℝ (modeFun n μ i j) y‖ ^ 2 =
      ((μ / (n + 4) * hyp (n / 2 + 3) (μ * ‖y‖ ^ 2)) ^ 2 * ‖y‖ ^ 2 -
        4 * (μ / (n + 4) * hyp (n / 2 + 3) (μ * ‖y‖ ^ 2)) * hyp (n / 2 + 2) (μ * ‖y‖ ^ 2)) *
          (y i ^ 2 * y j ^ 2) + hyp (n / 2 + 2) (μ * ‖y‖ ^ 2) ^ 2 * (y i ^ 2 + y j ^ 2) := by
  rw [(hasFDerivAt_modeFun μ i j y).fderiv, innerSL_apply_norm, ← real_inner_self_eq_norm_sq]
  have h1 : ∀ (k : Fin n) (v : 𝔼 n), (inner ℝ (EuclideanSpace.single k (1 : ℝ)) v : ℝ) = v k :=
    fun k v => by rw [EuclideanSpace.inner_single_left]; simp
  have h2 : ∀ (k : Fin n) (v : 𝔼 n), (inner ℝ v (EuclideanSpace.single k (1 : ℝ)) : ℝ) = v k :=
    fun k v => by rw [real_inner_comm, h1]
  have h3 : (EuclideanSpace.single i (1 : ℝ)) j = 0 := by simp [hij.symm]
  have h4 : (EuclideanSpace.single j (1 : ℝ)) i = 0 := by simp [hij]
  have h5 : ∀ k : Fin n, (EuclideanSpace.single k (1 : ℝ)) k = 1 := fun k => by simp
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, h1,
    h2, h3, h4, h5, real_inner_self_eq_norm_sq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

omit [NeZero n] in
/-- The moments of the unit sphere. -/
private theorem integral_sphere_moments (hn : 0 < n) {i j : Fin n} (hij : i ≠ j) :
    ∫ v : sphere (0 : 𝔼 n) 1, (v : 𝔼 n) i * (v : 𝔼 n) j ∂sphereMeasure n = 0 ∧
    (∀ k, ∫ v : sphere (0 : 𝔼 n) 1, (v : 𝔼 n) k ^ 2 ∂sphereMeasure n =
      (sphereMeasure n).real univ / n) ∧
    ∫ v : sphere (0 : 𝔼 n) 1, (v : 𝔼 n) i ^ 2 * (v : 𝔼 n) j ^ 2 ∂sphereMeasure n =
      (sphereMeasure n).real univ / (n * (n + 2)) := by
  have : Nonempty (Fin n) := ⟨i⟩
  have := neZero_toSphere hn
  have hS : (sphereMeasure n).real univ ≠ 0 := measureReal_univ_pos.ne'
  have h1 : ∀ (k : Fin n) (v : 𝔼 n), (inner ℝ v (EuclideanSpace.single k (1 : ℝ)) : ℝ) = v k :=
    fun k v => by rw [EuclideanSpace.inner_single_right]; simp
  have h2 : (EuclideanSpace.single i (1 : ℝ)) j = 0 := by simp [hij.symm]
  have h4 : ∀ k : Fin n, (EuclideanSpace.single k (1 : ℝ)) k = 1 := fun k => by simp
  have h5 : ∀ {f : sphere (0 : 𝔼 n) 1 → ℝ} {c : ℝ}, ⨍ v, f v ∂sphereMeasure n = c →
      ∫ v, f v ∂sphereMeasure n = (sphereMeasure n).real univ * c := fun {f c} h => by
    rw [← h, average_eq, smul_eq_mul, mul_inv_cancel_left₀ hS]
  have m2 : ∀ k l : Fin n, _ := fun k l =>
    h5 (average_sphere_inner_mul_inner (V := 𝔼 n) (EuclideanSpace.single k 1)
      (EuclideanSpace.single l 1))
  have m4 := h5 (average_sphere_inner_mul_four (V := 𝔼 n) (EuclideanSpace.single i 1)
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single j 1))
  simp only [h1, finrank_euclideanSpace_fin] at m2 m4
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [m2 i j, h2, zero_div, mul_zero]
  · have := m2 k k
    rw [h4] at this
    simp only [pow_two]
    rw [this, mul_one_div]
  · rw [h2, h4, h4] at m4
    refine (integral_congr_ae (.of_forall fun v => ?_)).trans (m4.trans ?_)
    · simp only
      ring
    · ring

omit [NeZero n] in
/-- `∫ rⁿ⁻¹ (R'² + 2 n R²/r² - μ R²) = R(1) R'(1)` for `R = r² ₀F₁(; n/2 + 2; -μ r²/4)`. -/
private theorem integral_radial_mode (hn : 0 < n) (μ : ℝ) :
    ∫ r in (0 : ℝ)..1, r ^ (n - 1) * (((μ / (n + 4) * hyp (n / 2 + 3) (μ * r ^ 2)) ^ 2 * r ^ 2 -
        4 * (μ / (n + 4) * hyp (n / 2 + 3) (μ * r ^ 2)) * hyp (n / 2 + 2) (μ * r ^ 2)) * r ^ 4 +
          2 * (n + 2) * hyp (n / 2 + 2) (μ * r ^ 2) ^ 2 * r ^ 2 -
            μ * (hyp (n / 2 + 2) (μ * r ^ 2) ^ 2 * r ^ 4)) =
      hyp (n / 2 + 2) μ * (2 * hyp (n / 2 + 2) μ - μ / (n + 4) * hyp (n / 2 + 3) μ) := by
  set A : ℝ → ℝ := fun r => hyp (n / 2 + 2) (μ * r ^ 2) with hA
  set B : ℝ → ℝ := fun r => hyp (n / 2 + 3) (μ * r ^ 2) with hB
  set C : ℝ → ℝ := fun r => hyp (n / 2 + 4) (μ * r ^ 2) with hC
  have hn4 : (n + 4 : ℝ) ≠ 0 := by positivity
  have hn6 : (n + 6 : ℝ) ≠ 0 := by positivity
  have hA' : ∀ r, HasDerivAt A (-(μ * r * B r / (n + 4))) r := fun r => by
    refine (hasDerivAt_hyp_mul_sq (c := n / 2 + 2) (by positivity) μ r).congr_deriv ?_
    rw [show (n / 2 + 2 + 1 : ℝ) = n / 2 + 3 by ring, show (2 * (n / 2 + 2) : ℝ) = n + 4 by ring]
  have hB' : ∀ r, HasDerivAt B (-(μ * r * C r / (n + 6))) r := fun r => by
    refine (hasDerivAt_hyp_mul_sq (c := n / 2 + 3) (by positivity) μ r).congr_deriv ?_
    rw [show (n / 2 + 3 + 1 : ℝ) = n / 2 + 4 by ring, show (2 * (n / 2 + 3) : ℝ) = n + 6 by ring]
  have hABC : ∀ r, A r = B r - μ * r ^ 2 / ((n + 4) * (n + 6)) * C r := fun r => by
    have h1 := hyp_eq_sub (c := n / 2 + 2) (by positivity) (μ * r ^ 2)
    rw [show (n / 2 + 2 + 1 : ℝ) = n / 2 + 3 by ring,
      show (n / 2 + 2 + 2 : ℝ) = n / 2 + 4 by ring] at h1
    simp only [hA, hB, hC]
    rw [h1]
    congr 2
    field_simp
    ring
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun r => (hA' r).continuousAt
  have hBc : Continuous B := continuous_iff_continuousAt.2 fun r => (hB' r).continuousAt
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set N : ℝ := ((k + 1 : ℕ) : ℝ) with hN
  have hNk : (k : ℝ) = N - 1 := by rw [hN]; push_cast; ring
  have hQ : ∀ r, HasDerivAt (fun r => r ^ (k + 3) * (A r * (2 * A r - μ / (N + 4) * (r ^ 2 * B r))))
      (r ^ k * (((μ / (N + 4) * B r) ^ 2 * r ^ 2 - 4 * (μ / (N + 4) * B r) * A r) * r ^ 4 +
        2 * (N + 2) * A r ^ 2 * r ^ 2 - μ * (A r ^ 2 * r ^ 4))) r := fun r => by
    refine ((hasDerivAt_pow (k + 3) r).fun_mul ((hA' r).fun_mul (((hA' r).const_mul 2).fun_sub
      (((hasDerivAt_pow 2 r).fun_mul (hB' r)).const_mul (μ / (N + 4)))))).congr_deriv ?_
    have h1 : μ * r ^ 2 * C r = (B r - A r) * ((N + 4) * (N + 6)) := by
      rw [hABC r]
      field_simp
      ring
    simp only [show k + 3 - 1 = k + 2 by omega]
    push_cast
    rw [hNk]
    field_simp
    linear_combination ((N + 4) * μ * r ^ (k + 4) * A r) * h1
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun r _ => hQ r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [Nat.add_sub_cancel, h1]
  simp [hA, hB]

/-- **The function of the lowest mode**: its Rayleigh quotient is at most `μ` if `R'(1) ≤ 0`. -/
theorem exists_energy_le_mul_variance (hn : 3 ≤ n) {μ : ℝ}
    (hA : ∀ r ∈ Icc (0 : ℝ) 1, 0 < hyp (n / 2 + 2) (μ * r ^ 2))
    (h1 : 2 * hyp (n / 2 + 2) μ - μ / (n + 4) * hyp (n / 2 + 3) μ ≤ 0) :
    ∃ (u : AntipodalBall n → ℝ) (K : ℝ≥0), LipschitzWith K u ∧
      0 < variance (vol n (AntipodalBall n)) u ∧
      energy (vol n (AntipodalBall n)) u ≤ μ * variance (vol n (AntipodalBall n)) u := by
  have hn0 : 0 < n := by omega
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have := neZero_toSphere hn0
  obtain ⟨m1, m2, m4⟩ := integral_sphere_moments hn0 hij
  set S := (sphereMeasure n).real univ with hS
  have hS0 : 0 < S := measureReal_univ_pos
  set W := modeFun n μ i j with hW
  have hWc := contDiff_modeFun (n := n) μ i j
  have hWc' : Continuous W := hWc.continuous
  -- the function on the space
  obtain ⟨K, hK⟩ := (hWc.contDiffOn (s := closedBall (0 : 𝔼 n) 1)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  obtain ⟨u, hu, huW⟩ := exists_lipschitzWith_lift hK fun z _ => modeFun_neg μ i j z
  have huc := hu.continuous
  -- the integrals over the ball
  have hball : ∀ F : 𝔼 n → ℝ, Continuous F → ∫ y in closedBall (0 : 𝔼 n) 1, F y =
      ∫ r, ∫ v : sphere (0 : 𝔼 n) 1, F (r • (v : 𝔼 n)) ∂sphereMeasure n ∂radialMeasure n :=
    fun F hF => by
      have e1 : Integrable F (volume.restrict (closedBall (0 : 𝔼 n) 1)) :=
        hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      have e2 := (measurePreserving_polar hn0).integrable_comp_of_integrable e1
      rw [integral_closedBall_eq_polar hn0 hF.measurable]
      exact integral_prod_symm (fun z : sphere (0 : 𝔼 n) 1 × ℝ => F (z.2 • (z.1 : 𝔼 n))) e2
  have hnorm : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ v : sphere (0 : 𝔼 n) 1, ‖r • (v : 𝔼 n)‖ = r :=
    fun r hr v => by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.1.le]
  have hcoord : ∀ (r : ℝ) (v : 𝔼 n) (k : Fin n), (r • v) k = r * v k := fun r v k => rfl
  have ck : ∀ k : Fin n, Continuous fun v : sphere (0 : 𝔼 n) 1 => (v : 𝔼 n) k := fun k =>
    (EuclideanSpace.proj k : 𝔼 n →L[ℝ] ℝ).continuous.comp continuous_subtypeVal
  have ci := ck i
  have cj := ck j
  have hint : ∀ {f : sphere (0 : 𝔼 n) 1 → ℝ}, Continuous f → Integrable f (sphereMeasure n) :=
    fun {f} hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set A : ℝ → ℝ := fun r => hyp (n / 2 + 2) (μ * r ^ 2) with hAd
  set b : ℝ → ℝ := fun r => μ / (n + 4) * hyp (n / 2 + 3) (μ * r ^ 2) with hb
  have I1 : ∫ y in closedBall (0 : 𝔼 n) 1, W y = 0 := by
    rw [hball W hWc']
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_radialMeasure (n := n)] with r hr
    have e1 : ∀ v : sphere (0 : 𝔼 n) 1, W (r • (v : 𝔼 n)) =
        A r * r ^ 2 * ((v : 𝔼 n) i * (v : 𝔼 n) j) := fun v => by
      simp only [hW, modeFun, hnorm r hr, hcoord, hAd]
      ring
    simp only [e1]
    rw [integral_const_mul, m1, mul_zero]
    rfl
  have I2 : ∫ y in closedBall (0 : 𝔼 n) 1, W y ^ 2 =
      S / (n * (n + 2)) * ∫ r in (0 : ℝ)..1, r ^ (n - 1) * (A r ^ 2 * r ^ 4) := by
    rw [hball (fun y => W y ^ 2) (hWc'.pow 2), ← integral_radialMeasure, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_radialMeasure (n := n)] with r hr
    have e1 : ∀ v : sphere (0 : 𝔼 n) 1, W (r • (v : 𝔼 n)) ^ 2 =
        A r ^ 2 * r ^ 4 * ((v : 𝔼 n) i ^ 2 * (v : 𝔼 n) j ^ 2) := fun v => by
      simp only [hW, modeFun, hnorm r hr, hcoord, hAd]
      ring
    simp only [e1]
    rw [integral_const_mul, m4]
    ring
  have I3 : ∫ y in closedBall (0 : 𝔼 n) 1, ‖fderiv ℝ W y‖ ^ 2 =
      S / (n * (n + 2)) * ∫ r in (0 : ℝ)..1, r ^ (n - 1) *
        ((b r ^ 2 * r ^ 2 - 4 * b r * A r) * r ^ 4 + 2 * (n + 2) * A r ^ 2 * r ^ 2) := by
    rw [hball (fun y => ‖fderiv ℝ W y‖ ^ 2) ((hWc.continuous_fderiv one_ne_zero).norm.pow 2),
      ← integral_radialMeasure, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_radialMeasure (n := n)] with r hr
    have e1 : ∀ v : sphere (0 : 𝔼 n) 1, ‖fderiv ℝ W (r • (v : 𝔼 n))‖ ^ 2 =
        (b r ^ 2 * r ^ 2 - 4 * b r * A r) * r ^ 4 * ((v : 𝔼 n) i ^ 2 * (v : 𝔼 n) j ^ 2) +
          A r ^ 2 * r ^ 2 * ((v : 𝔼 n) i ^ 2 + (v : 𝔼 n) j ^ 2) := fun v => by
      rw [hW, norm_fderiv_modeFun_sq μ hij]
      simp only [hnorm r hr, hcoord, hAd, hb]
      ring
    simp only [e1]
    rw [integral_add (hint (by fun_prop)) (hint (by fun_prop)), integral_const_mul,
      integral_const_mul, integral_add (hint (by fun_prop)) (hint (by fun_prop)), m4, m2, m2]
    field_simp
    ring
  have hAc : Continuous A := (contDiff_hyp_mul_sq (by positivity) μ).continuous
  have hbc : Continuous b :=
    continuous_const.mul (contDiff_hyp_mul_sq (c := n / 2 + 3) (by positivity) μ).continuous
  have hpos : 0 < ∫ r in (0 : ℝ)..1, r ^ (n - 1) * (A r ^ 2 * r ^ 4) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun r hr => by
        have := hA r (Ioo_subset_Icc_self hr)
        have := hr.1
        positivity) one_pos
  have hn' : (0 : ℝ) < n := by positivity
  have I4 : ∫ y in closedBall (0 : 𝔼 n) 1, ‖fderiv ℝ W y‖ ^ 2 ≤
      μ * ∫ y in closedBall (0 : 𝔼 n) 1, W y ^ 2 := by
    rw [I2, I3, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← intervalIntegral.integral_const_mul, ← sub_nonpos,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine le_of_eq_of_le (intervalIntegral.integral_congr fun r _ => ?_)
      ((integral_radial_mode hn0 μ).trans_le (mul_nonpos_of_nonneg_of_nonpos ?_ h1))
    · simp only [hAd, hb]
      ring
    · have := hA 1 ⟨zero_le_one, le_rfl⟩
      simp only [one_pow, mul_one] at this
      exact this.le
  have hI2 : 0 < ∫ y in closedBall (0 : 𝔼 n) 1, W y ^ 2 := by
    rw [I2]
    positivity
  -- the Rayleigh quotient
  have hcomp : ∀ f : ℝ → ℝ, Continuous f → ∫ p, f (u p) ∂vol n (AntipodalBall n) =
      ∫ y in closedBall (0 : 𝔼 n) 1, f (W y) := fun f hf => by
    rw [integral_vol_eq (f := fun p => f (u p)) (hf.comp huc)]
    refine setIntegral_congr_fun measurableSet_closedBall fun y hy => ?_
    rw [huW y (mem_closedBall_zero_iff.1 hy)]
  have hvar : variance (vol n (AntipodalBall n)) u = ∫ y in closedBall (0 : 𝔼 n) 1, W y ^ 2 := by
    rw [variance_eq (huc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((huc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hcomp (fun x => x ^ 2) (by fun_prop), hcomp (fun x => x) continuous_id, I1]
    simp
  exact ⟨u, K, hu, by rwa [hvar], by rw [hvar]; exact (energy_le huW huc hWc).trans I4⟩

/-- **The lowest eigenvalue**: it is the number `μ` with `R'(1) = 0` for
`R(r) = r² ₀F₁(; n/2 + 2; -μ r²/4)`, which is a multiple of `r^{1-n/2} J_{n/2+1}(√μ r)`, if `R` has
no zero in `(0, 1]`, if the lowest mode `₀F₁(; n/2; -μ r²/4)` of the functions that vanish on the
boundary has no zero in `[0, 1]`, and if `√μ` is at most the Neumann number of the radial
functions. -/
theorem firstEigenvalue_eq (hn : 3 ≤ n) {μ : ℝ} (hμ : 0 ≤ μ) (hj : μ ≤ besselZero n ^ 2)
    (hA0 : ∀ r ∈ Icc (0 : ℝ) 1, 0 < hyp (n / 2) (μ * r ^ 2))
    (hA : ∀ r ∈ Icc (0 : ℝ) 1, 0 < hyp (n / 2 + 2) (μ * r ^ 2))
    (h1 : 2 * hyp (n / 2 + 2) μ - μ / (n + 4) * hyp (n / 2 + 3) μ = 0) :
    firstEigenvalue (vol n (AntipodalBall n)) = μ := by
  obtain ⟨u, K, hu, hv, hE⟩ := exists_energy_le_mul_variance hn hA h1.le
  refine le_antisymm ((firstEigenvalue_le hu hv).trans ((div_le_iff₀ hv).2 hE)) ?_
  refine le_csInf ⟨_, u, ⟨K, hu⟩, hv, rfl⟩ ?_
  rintro l ⟨u, ⟨K, hu⟩, hv, rfl⟩
  rw [le_div_iff₀ hv]
  exact mul_variance_le_energy hn hμ hj hA0 hA h1.ge hu

end mode

/-! ### Dimension seven -/

private theorem horner_pos_low : ∀ k ∈ Finset.range 6,
    (1 : ℚ) / 10 ^ 20 < horner (7 / 2 + k) (4.3331 ^ 2) 30 0 := by decide +kernel

/-- `√18.7747 < 4.3331`, and this number is below the first positive zeros of `₀F₁(; 7/2; -x²/4)`
and of `₀F₁(; 11/2; -x²/4)`. -/
private theorem lt_besselZero_five_nine :
    (4.3331 : ℝ) < besselZero 5 ∧ (4.3331 : ℝ) < besselZero 9 := by
  have h0 : ∀ m : ℕ, m = 5 ∨ m = 9 → ∀ k < (17 - m) / 2,
      0 < radialBessel (m + 2 + 2 * k) 4.3331 := by
    intro m hm k hk
    obtain ⟨l, hl, hl'⟩ : ∃ l, l < 6 ∧ m + 2 + 2 * k = 7 + 2 * l := ⟨k + (m - 5) / 2, by omega, by
      omega⟩
    have h1 := abs_hyp_sub_horner_le (c := 7 / 2 + l) (u := 4.3331 ^ 2)
      (by linarith [(Nat.cast_nonneg l : (0 : ℚ) ≤ l)]) (by norm_num)
    have h2 : (((7 + 2 * l : ℕ) : ℝ) / 2) = ((7 / 2 + l : ℚ) : ℝ) := by
      push_cast
      ring
    have h3 : (1 : ℝ) / 10 ^ 20 < ((horner (7 / 2 + l) (4.3331 ^ 2) 30 0 : ℚ) : ℝ) := by
      have h4 := (Rat.cast_lt (K := ℝ)).2 (horner_pos_low l (Finset.mem_range.2 hl))
      push_cast at h4 ⊢
      exact h4
    rw [hl', radialBessel_eq_hyp (by omega), h2]
    have h4 : ((4.3331 ^ 2 : ℚ) : ℝ) = 4.3331 ^ 2 := by push_cast; norm_num
    rw [h4] at h1
    linarith [(abs_le.1 h1).1]
  refine ⟨lt_besselZero_of_forall_pos (n := 5) (by norm_num) 6 (by norm_num) (h0 5 (.inl rfl)),
    lt_besselZero_of_forall_pos (n := 9) (by norm_num) 4 (by norm_num) (h0 9 (.inr rfl))⟩

private theorem check_signs :
    0 < 2 * horner (11 / 2) 18.7746 30 0 - 18.7746 / 11 * horner (13 / 2) 18.7746 30 0 -
      1 / 10 ^ 18 ∧
    2 * horner (11 / 2) 18.7747 30 0 - 18.7747 / 11 * horner (13 / 2) 18.7747 30 0 + 1 / 10 ^ 18 <
      0 := by decide +kernel

/-- **The lowest eigenvalue in dimension seven**: it is the number `μ` between `18.7746` and
`18.7747` for which `R(r) = r² ₀F₁(; 11/2; -μ r²/4)`, a multiple of `r^{-5/2} J_{9/2}(√μ r)`,
satisfies `R'(1) = 0`. -/
theorem firstEigenvalue_seven : ∃ μ ∈ Ioo (18.7746 : ℝ) 18.7747,
    2 * hyp (11 / 2) μ - μ / 11 * hyp (13 / 2) μ = 0 ∧
      firstEigenvalue (vol 7 (AntipodalBall 7)) = μ := by
  have hd : ∀ c : ℝ, 0 < c → Continuous (hyp c) := fun c hc =>
    continuous_iff_continuousAt.2 fun u => (hasDerivAt_hyp hc u).continuousAt
  have hc1 := hd (11 / 2) (by norm_num)
  have hc2 := hd (13 / 2) (by norm_num)
  have hF : Continuous fun μ : ℝ => 2 * hyp (11 / 2) μ - μ / 11 * hyp (13 / 2) μ := by fun_prop
  have b1 : ∀ x : ℚ, |x| ≤ 50 →
      |hyp (11 / 2) x - horner (11 / 2) x 30 0| ≤ 1 / 10 ^ 20 := fun x hx => by
    simpa using abs_hyp_sub_horner_le (c := 11 / 2) (u := x) (by norm_num) hx
  have b2 : ∀ x : ℚ, |x| ≤ 50 →
      |hyp (13 / 2) x - horner (13 / 2) x 30 0| ≤ 1 / 10 ^ 20 := fun x hx => by
    simpa using abs_hyp_sub_horner_le (c := 13 / 2) (u := x) (by norm_num) hx
  have p1 : 0 < 2 * hyp (11 / 2) 18.7746 - 18.7746 / 11 * hyp (13 / 2) 18.7746 := by
    have h1 := (abs_le.1 (b1 18.7746 (by norm_num))).1
    have h2 := (abs_le.1 (b2 18.7746 (by norm_num))).2
    have h3 : ((0 : ℚ) : ℝ) < _ := Rat.cast_lt.2 check_signs.1
    push_cast at h1 h2 h3
    norm_num at h1 h2 h3 ⊢
    linarith
  have p2 : 2 * hyp (11 / 2) 18.7747 - 18.7747 / 11 * hyp (13 / 2) 18.7747 < 0 := by
    have h1 := (abs_le.1 (b1 18.7747 (by norm_num))).2
    have h2 := (abs_le.1 (b2 18.7747 (by norm_num))).1
    have h3 : _ < ((0 : ℚ) : ℝ) := Rat.cast_lt.2 check_signs.2
    push_cast at h1 h2 h3
    norm_num at h1 h2 h3 ⊢
    linarith
  obtain ⟨μ, hμ, h0⟩ := intermediate_value_Ioo' (by norm_num : (18.7746 : ℝ) ≤ 18.7747)
    hF.continuousOn ⟨p2, p1⟩
  have h0' : 2 * hyp (11 / 2) μ - μ / 11 * hyp (13 / 2) μ = 0 := h0
  refine ⟨μ, hμ, h0', ?_⟩
  have hμ0 : 0 ≤ μ := le_trans (by norm_num) hμ.1.le
  have hs : √μ < 4.3331 := (Real.sqrt_lt' (by norm_num)).2 (hμ.2.trans (by norm_num))
  have hpos : ∀ m : ℕ, 0 < m → 4.3331 < besselZero m → ∀ r ∈ Icc (0 : ℝ) 1,
      0 < hyp (((m + 2 : ℕ) : ℝ) / 2) (μ * r ^ 2) := fun m hm hb r hr => by
    have h1 : μ * r ^ 2 = (√μ * r) ^ 2 := by rw [mul_pow, Real.sq_sqrt hμ0]
    rw [h1, ← radialBessel_eq_hyp (by omega)]
    refine radialBessel_add_two_pos hm (mul_nonneg (Real.sqrt_nonneg _) hr.1) ?_
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hr.2).trans_lt (hs.trans hb)
  have hA0 := hpos 5 (by norm_num) lt_besselZero_five_nine.1
  have hA := hpos 9 (by norm_num) lt_besselZero_five_nine.2
  have e1 : ((9 + 2 : ℕ) : ℝ) / 2 = ((7 : ℕ) : ℝ) / 2 + 2 := by norm_num
  have e2 : ((7 : ℕ) : ℝ) / 2 + 2 = 11 / 2 := by norm_num
  have e3 : ((7 : ℕ) : ℝ) / 2 + 3 = 13 / 2 := by norm_num
  have e4 : ((7 : ℕ) : ℝ) + 4 = 11 := by norm_num
  rw [e1] at hA
  refine firstEigenvalue_eq (n := 7) (by norm_num) hμ0 ?_ hA0 hA (by rwa [e2, e3, e4])
  have h2 := besselZero_seven_mem_Ioo.1
  nlinarith [hμ.2]

end AntipodalBall

end MetricMeasure
