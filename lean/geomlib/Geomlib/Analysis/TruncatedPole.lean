/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.RemovablePoint
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Smooth truncations of `1 / |x|` in dimension three

Context (true and complete): pure mathematics, analysis on `ℝ³`. Nothing here concerns cryptography
or security.

For `0 < a < b` there is a smooth function `V` on `ℝ³` with `V = 1/|x|` for `|x| ≥ 1/a`, `V ≤ b`,
and `-ΔV = 4π g`, where `g ≥ 0` has the integral `1` and the support in the shell
`1/b ≤ |x| ≤ 1/a`. It is a smooth form of the minimum of `1/|x|` and a constant. With these
functions one computes the value of a harmonic function at an isolated singularity, and the sign of
the finite part of a Green function, without integrals over spheres.

## Main definitions

* `IsTruncatedPole a b V g`.

## Main statements

* `exists_isTruncatedPole`: existence.
* `IsTruncatedPole.integral_mul_eq`: **the mean value property** for a harmonic function on a
  punctured ball which has the limit `c` at the centre: `∫ φ g = c`.
-/

open MeasureTheory Set Metric Filter Module SphericalHarmonics
open scoped Topology Laplacian ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- `V` is a smooth truncation of `1 / |x|` at a height between `a` and `b`, and `4π g = -ΔV`. -/
structure IsTruncatedPole (a b : ℝ) (V g : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ V
  eq_inv_norm : ∀ x, a⁻¹ ≤ ‖x‖ → V x = ‖x‖⁻¹
  le : ∀ x, V x ≤ b
  laplacian_eq : ∀ x, Δ V x = -(4 * Real.pi * g x)
  nonneg : ∀ x, 0 ≤ g x
  eq_zero_of_lt : ∀ x, ‖x‖ < b⁻¹ → g x = 0
  eq_zero_of_gt : ∀ x, a⁻¹ < ‖x‖ → g x = 0
  integral_eq_one : ∫ x, g x = 1

/-! ### Functions of `1 / |x|` -/

private theorem hasFDerivAt_inv_norm {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖⁻¹) (-(‖x‖⁻¹ ^ 3) • innerSL ℝ x) x := by
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  have h2 : (fun x : E => √(‖x‖ ^ 2)) = fun x => ‖x‖ := by
    funext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [h2, Real.sqrt_sq (norm_nonneg x)] at h1
  have h3 := (hasDerivAt_inv h0).comp_hasFDerivAt x h1
  refine h3.congr_fderiv ?_
  ext v
  simp
  field_simp

private theorem contDiffAt_inv_norm {x : E} (hx : x ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun y : E => ‖y‖⁻¹) x :=
  (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)

private theorem partialDeriv_comp_inv_norm {h : ℝ → ℝ} {x : E} (hx : x ≠ 0) {h' : ℝ}
    (hh : HasDerivAt h h' ‖x‖⁻¹) (i : Fin 3) :
    partialDeriv i (fun y : E => h ‖y‖⁻¹) x = -(h' * ‖x‖⁻¹ ^ 3 * x i) := by
  have h1 := hh.comp_hasFDerivAt x (hasFDerivAt_inv_norm hx)
  have h3 : inner ℝ x (EuclideanSpace.basisFun (Fin 3) ℝ i) = x i := by
    simp [EuclideanSpace.inner_single_right]
  rw [partialDeriv, show (fun y : E => h ‖y‖⁻¹) = h ∘ fun y : E => ‖y‖⁻¹ from rfl, h1.fderiv]
  simp [-EuclideanSpace.basisFun_apply, h3]
  ring

/-- **The Laplacian of a function of `1/|x|` in dimension three**: `Δ h(1/|x|) = h''(1/|x|)/|x|⁴`.
In particular `1/|x|` is harmonic. -/
theorem laplacian_comp_inv_norm {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) {x : E} (hx : x ≠ 0) :
    Δ (fun y : E => h ‖y‖⁻¹) x = deriv (deriv h) ‖x‖⁻¹ * ‖x‖⁻¹ ^ 4 := by
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hd : Differentiable ℝ h := hh.differentiable two_ne_zero
  have hh1 : ContDiff ℝ 1 (deriv h) := by
    have : ContDiff ℝ (1 + 1) h := hh.of_le (by norm_num)
    exact (contDiff_succ_iff_deriv.1 this).2.2
  have hd1 : Differentiable ℝ (deriv h) := hh1.differentiable one_ne_zero
  have hc : ContDiffAt ℝ 2 (fun y : E => h ‖y‖⁻¹) x :=
    hh.contDiffAt.comp x (contDiffAt_inv_norm hx)
  have h1 : ∀ i, partialDeriv i (partialDeriv i fun y : E => h ‖y‖⁻¹) x =
      deriv (deriv h) ‖x‖⁻¹ * ‖x‖⁻¹ ^ 6 * x i ^ 2 + deriv h ‖x‖⁻¹ * (3 * ‖x‖⁻¹ ^ 5 * x i ^ 2)
        - deriv h ‖x‖⁻¹ * ‖x‖⁻¹ ^ 3 := fun i => by
    have h2 : partialDeriv i (fun y : E => h ‖y‖⁻¹) =ᶠ[𝓝 x]
        fun y => (-(deriv h ‖y‖⁻¹ * ‖y‖⁻¹ ^ 3)) • y i := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [partialDeriv_comp_inv_norm hy (hd _).hasDerivAt, smul_eq_mul, neg_mul]
    have h3 : HasDerivAt (fun t => -(deriv h t * t ^ 3))
        (-(deriv (deriv h) ‖x‖⁻¹ * ‖x‖⁻¹ ^ 3 + deriv h ‖x‖⁻¹ * (3 * ‖x‖⁻¹ ^ 2))) ‖x‖⁻¹ := by
      exact ((hd1 ‖x‖⁻¹).hasDerivAt.fun_mul (hasDerivAt_pow 3 ‖x‖⁻¹)).fun_neg
    have h4 : DifferentiableAt ℝ (fun y : E => -(deriv h ‖y‖⁻¹ * ‖y‖⁻¹ ^ 3)) x :=
      (h3.comp_hasFDerivAt (f := fun y : E => ‖y‖⁻¹) x (hasFDerivAt_inv_norm hx)).differentiableAt
    have h5 : HasFDerivAt (fun y : E => y i) (EuclideanSpace.proj i : E →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt
    have h6 : partialDeriv i (fun y : E => y i) x = 1 := by
      rw [partialDeriv, h5.fderiv]
      simp
    rw [(h2.partialDeriv i).self_of_nhds, partialDeriv_smul h4 h5.differentiableAt, h6,
      partialDeriv_comp_inv_norm (h := fun t => -(deriv h t * t ^ 3)) hx h3]
    simp only [smul_eq_mul]
    ring
  have h7 : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
  rw [laplacian_eq_sum hc]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h7]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h8 : ‖x‖⁻¹ * ‖x‖ = 1 := inv_mul_cancel₀ h0
  linear_combination (deriv (deriv h) ‖x‖⁻¹ * ‖x‖⁻¹ ^ 4 * (‖x‖⁻¹ * ‖x‖ + 1) +
    3 * deriv h ‖x‖⁻¹ * ‖x‖⁻¹ ^ 3 * (‖x‖⁻¹ * ‖x‖ + 1)) * h8

/-- `1/|x|` is harmonic outside `0` in dimension three. -/
theorem laplacian_inv_norm {x : E} (hx : x ≠ 0) : Δ (fun y : E => ‖y‖⁻¹) x = 0 := by
  have h := laplacian_comp_inv_norm (h := id) contDiff_id hx
  simpa using h

/-! ### Existence -/

/-- **Existence of smooth truncations** of `1/|x|` at every height between `a` and `b`. -/
theorem exists_isTruncatedPole {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ V g, IsTruncatedPole a b V g := by
  have hb : 0 < b := ha.trans hab
  have hd : 0 < b - a := sub_pos.2 hab
  -- the smooth step `s` from `0` to `1` on `[a, b]` and its integral `h`
  let s : ℝ → ℝ := fun t => Real.smoothTransition ((t - a) / (b - a))
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hs0 : ∀ t ≤ a, s t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have hs1 : ∀ t, b ≤ t → s t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith))
  have hsm : Monotone s := fun t u htu => Real.smoothTransition.monotone (by gcongr)
  have hsn : ∀ t, 0 ≤ s t := fun t => Real.smoothTransition.nonneg _
  have hsl : ∀ t, s t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have hs' : ∀ t, 0 ≤ deriv s t := fun t => hsm.deriv_nonneg
  have hs'0 : ∀ t < a, deriv s t = 0 := fun t ht => by
    have : s =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with u hu using hs0 u (le_of_lt hu)
    rw [this.deriv_eq, deriv_const]
  have hs'1 : ∀ t, b < t → deriv s t = 0 := fun t ht => by
    have : s =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds ht] with u hu using hs1 u (le_of_lt hu)
    rw [this.deriv_eq, deriv_const]
  let h : ℝ → ℝ := fun t => t - ∫ u in a..t, s u
  have hh : ∀ t, HasDerivAt h (1 - s t) t := fun t =>
    (hasDerivAt_id t).sub (intervalIntegral.integral_hasDerivAt_right
      (hs.continuous.intervalIntegrable _ _)
      (hs.continuous.stronglyMeasurableAtFilter _ _) hs.continuous.continuousAt)
  have hhd : deriv h = fun t => 1 - s t := funext fun t => (hh t).deriv
  have hhc : ContDiff ℝ ∞ h := contDiff_infty_iff_deriv.2 ⟨fun t => (hh t).differentiableAt, by
    rw [hhd]
    exact contDiff_const.sub hs⟩
  have hhdd : ∀ t, deriv (deriv h) t = -deriv s t := fun t => by
    rw [hhd, deriv_const_sub]
  have hha : ∀ t ≤ a, h t = t := fun t ht => by
    have : ∫ u in a..t, s u = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
      · simp
      · rw [uIcc_of_ge ht] at hu
        exact hs0 u hu.2
    simp only [h, this, sub_zero]
  have hhb : ∀ t, b ≤ t → h t = h b := fun t ht => by
    have h1 : ∫ u in b..t, s u = t - b := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun u hu => ?_]
      · simp
      · rw [uIcc_of_le ht] at hu
        exact hs1 u hu.1
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hs.continuous.intervalIntegrable a b) (hs.continuous.intervalIntegrable (μ := volume) b t)
    simp only [h]
    linarith
  have hhm : Monotone h := monotone_of_deriv_nonneg (fun t => (hh t).differentiableAt) fun t => by
    rw [(hh t).deriv]
    linarith [hsl t]
  have hhl : ∀ t, h t ≤ b := fun t => by
    have h1 : h b ≤ b := by
      have : 0 ≤ ∫ u in a..b, s u := intervalIntegral.integral_nonneg hab.le fun u _ => hsn u
      simp only [h]
      linarith
    rcases le_total t b with ht | ht
    · exact (hhm ht).trans h1
    · exact (hhb t ht).le.trans h1
  -- the function and its Laplacian
  let V : E → ℝ := fun x => if x = 0 then h b else h ‖x‖⁻¹
  let g : E → ℝ := fun x => (4 * Real.pi)⁻¹ * (deriv s ‖x‖⁻¹ * ‖x‖⁻¹ ^ 4)
  have hV0 : V =ᶠ[𝓝 0] fun _ => h b := by
    filter_upwards [ball_mem_nhds (0 : E) (inv_pos.2 hb)] with x hx
    by_cases h0 : x = 0
    · simp [V, h0]
    · have h1 : ‖x‖ < b⁻¹ := by simpa using hx
      simp only [V, h0, ite_false]
      exact hhb _ ((lt_inv_comm₀ (norm_pos_iff.2 h0) hb).1 h1).le
  have hV1 : ∀ x ≠ 0, V =ᶠ[𝓝 x] fun y => h ‖y‖⁻¹ := fun x hx => by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp only [V, show y ≠ 0 from hy, ite_false]
  have hg0 : ∀ x : E, ‖x‖ < b⁻¹ → g x = 0 := fun x hx => by
    by_cases h0 : x = 0
    · simp [g, h0]
    · simp only [g, hs'1 _ ((lt_inv_comm₀ (norm_pos_iff.2 h0) hb).1 hx), zero_mul, mul_zero]
  have hg1 : ∀ x : E, a⁻¹ < ‖x‖ → g x = 0 := fun x hx => by
    simp only [g, hs'0 _ ((inv_lt_comm₀ ha ((inv_pos.2 ha).trans hx)).1 hx), zero_mul, mul_zero]
  refine ⟨V, g, ?_, fun x hx => ?_, fun x => ?_, fun x => ?_, fun x => ?_, hg0, hg1, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x = 0
    · subst hx
      exact contDiffAt_const.congr_of_eventuallyEq hV0
    · exact (hhc.contDiffAt.comp x (contDiffAt_inv_norm hx)).congr_of_eventuallyEq (hV1 x hx)
  · have h0 : 0 < ‖x‖ := (inv_pos.2 ha).trans_le hx
    rw [(hV1 x (norm_pos_iff.1 h0)).self_of_nhds]
    exact hha _ ((inv_le_comm₀ ha h0).1 hx)
  · by_cases hx : x = 0
    · simp only [V, hx, ite_true]
      exact hhl _
    · simp only [V, hx, ite_false]
      exact hhl _
  · by_cases hx : x = 0
    · subst hx
      rw [(InnerProductSpace.laplacian_congr_nhds hV0).self_of_nhds,
        hg0 0 (by simpa using hb)]
      simp
    · rw [(InnerProductSpace.laplacian_congr_nhds (hV1 x hx)).self_of_nhds,
        laplacian_comp_inv_norm (hhc.of_le (by simp)) hx, hhdd]
      simp only [g]
      field_simp
  · have := hs' ‖x‖⁻¹
    positivity
  · have h1 := integral_fun_norm_addHaar (volume : Measure E)
      fun r => (4 * Real.pi)⁻¹ * (deriv s r⁻¹ * r⁻¹ ^ 4)
    have hvol : volume.real (ball (0 : E) 1) = Real.pi * 4 / 3 := by
      rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
      simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    rw [finrank_euclideanSpace, Fintype.card_fin, hvol] at h1
    -- the radial integral, with the primitive `-s(1/r)`
    let G : ℝ → ℝ := fun r => if r = 0 then -1 else -s r⁻¹
    have hG : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt G (deriv s r⁻¹ * (r ^ 2)⁻¹) r := fun r hr => by
      have h2 : HasDerivAt (fun r => -s r⁻¹) (deriv s r⁻¹ * (r ^ 2)⁻¹) r := by
        have h3 := ((hs.differentiable (by simp) r⁻¹).hasDerivAt.comp r
          (hasDerivAt_inv (ne_of_gt hr))).fun_neg
        exact h3.congr_deriv (by ring)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (mem_Ioi.1 hr)] with u hu
      simp only [G, (ne_of_gt hu : u ≠ 0), ite_false]
    have hGc : ContinuousWithinAt G (Ici 0) 0 := by
      have h2 : G =ᶠ[𝓝[≥] 0] fun _ => -1 := by
        filter_upwards [Ico_mem_nhdsGE (inv_pos.2 hb)] with u hu
        rcases hu.1.eq_or_lt with h0 | h0
        · simp [G, ← h0]
        · simp only [G, h0.ne', ite_false]
          rw [hs1 _ ((lt_inv_comm₀ h0 hb).1 hu.2).le]
      exact continuousWithinAt_const.congr_of_eventuallyEq h2 (by simp [G])
    have hGl : Tendsto G atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop a⁻¹, eventually_gt_atTop 0] with u hu h0
      simp only [G, h0.ne', ite_false]
      rw [hs0 _ ((inv_le_comm₀ ha h0).1 hu), neg_zero]
    have h2 := integral_Ioi_of_hasDerivAt_of_nonneg hGc hG
      (fun r _ => mul_nonneg (hs' _) (by positivity)) hGl
    have h3 : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • ((4 * Real.pi)⁻¹ * (deriv s y⁻¹ * y⁻¹ ^ 4)) =
        (4 * Real.pi)⁻¹ * ∫ y in Ioi (0 : ℝ), deriv s y⁻¹ * (y ^ 2)⁻¹ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have : y ≠ 0 := ne_of_gt hy
      simp only [smul_eq_mul]
      field_simp
    rw [h3, h2] at h1
    rw [h1]
    simp [G]
    field_simp

/-- The density `g` is continuous. -/
theorem IsTruncatedPole.continuous {a b : ℝ} {V g : E → ℝ} (h : IsTruncatedPole a b V g) :
    Continuous g := by
  have h1 : g = fun x => -(4 * Real.pi)⁻¹ * Δ V x := funext fun x => by
    rw [h.laplacian_eq]
    field_simp
  rw [h1]
  exact continuous_const.mul (continuous_laplacian (h.contDiff.of_le (by simp)))

/-- The density `g` has compact support. -/
theorem IsTruncatedPole.hasCompactSupport {a b : ℝ} {V g : E → ℝ} (h : IsTruncatedPole a b V g) :
    HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) a⁻¹) fun x hx =>
    h.eq_zero_of_gt x (by simpa using hx)

/-- The density `g` is integrable. -/
theorem IsTruncatedPole.integrable {a b : ℝ} {V g : E → ℝ} (h : IsTruncatedPole a b V g) :
    Integrable g := h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport

/-- A function that is continuous on a ball without its centre, with a limit there, is bounded on
smaller balls. -/
private theorem exists_bound_of_tendsto {R R' c : ℝ} (hR' : R' < R) {φ : E → ℝ}
    (hφ : ContinuousOn φ (ball 0 R \ {0})) (hc : Tendsto φ (𝓝[≠] 0) (𝓝 c)) :
    ∃ B, ∀ x ∈ ball (0 : E) R' \ {0}, |φ x| ≤ B := by
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1
    (hc.eventually (Metric.ball_mem_nhds c one_pos))
  have h2 : IsCompact (closedBall (0 : E) R' \ ball 0 δ) :=
    (isCompact_closedBall _ _).diff isOpen_ball
  have h3 : closedBall (0 : E) R' \ ball 0 δ ⊆ ball 0 R \ {0} := fun x hx =>
    ⟨closedBall_subset_ball hR' hx.1, fun h0 => hx.2 (by
      rw [mem_singleton_iff.1 h0]
      exact mem_ball_self hδ)⟩
  obtain ⟨C, hC⟩ := h2.exists_bound_of_continuousOn (hφ.mono h3)
  refine ⟨max C (|c| + 1), fun x hx => ?_⟩
  by_cases hxδ : x ∈ ball (0 : E) δ
  · have h4 : dist (φ x) c < 1 := h1 ⟨hxδ, hx.2⟩
    rw [Real.dist_eq] at h4
    have h5 := abs_sub_abs_le_abs_sub (φ x) c
    exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (hC x ⟨ball_subset_closedBall hx.1, hxδ⟩)

/-- The product with the density is integrable. -/
theorem IsTruncatedPole.integrable_mul {a b R c : ℝ} {V g φ : E → ℝ}
    (h : IsTruncatedPole a b V g) (hR : a⁻¹ < R) (hφ : ContinuousOn φ (ball 0 R \ {0}))
    (hc : Tendsto φ (𝓝[≠] 0) (𝓝 c)) : Integrable fun x => φ x * g x := by
  obtain ⟨R', haR, hR'⟩ := exists_between hR
  obtain ⟨B, hB⟩ := exists_bound_of_tendsto hR' hφ hc
  obtain ⟨C, hC⟩ := h.hasCompactSupport.exists_bound_of_continuous h.continuous
  refine integrable_of_bounded_of_isCompact (C := |B| * C) (isCompact_closedBall 0 a⁻¹)
    (closedBall_subset_ball haR) ((hφ.mono (sdiff_subset_sdiff_left
    (ball_subset_ball hR'.le))).mul h.continuous.continuousOn) (fun x hx => ?_) fun x hx => ?_
  · rw [abs_mul]
    exact mul_le_mul ((hB x hx).trans (le_abs_self _)) (hC x) (abs_nonneg _) (abs_nonneg _)
  · rw [h.eq_zero_of_gt x (by simpa using hx), mul_zero]

/-- **The mean value property** at an isolated singularity: if `φ` is harmonic on a ball without its
centre and has the limit `c` there, then the mean of `φ` with the density `g` is `c`. -/
theorem IsTruncatedPole.integral_mul_eq {a b R c : ℝ} (ha : 0 < a) {V g φ : E → ℝ}
    (h : IsTruncatedPole a b V g) (hR : a⁻¹ < R) (hφ : ContDiffOn ℝ 2 φ (ball 0 R \ {0}))
    (hΔ : ∀ x ∈ ball (0 : E) R \ {0}, Δ φ x = 0) (hc : Tendsto φ (𝓝[≠] 0) (𝓝 c)) :
    ∫ x, φ x * g x = c := by
  have hRpos : 0 < R := (inv_pos.2 ha).trans hR
  obtain ⟨R', haR, hR'⟩ := exists_between hR
  have hR'pos : 0 < R' := (inv_pos.2 ha).trans haR
  obtain ⟨B, hB⟩ := exists_bound_of_tendsto hR' hφ.continuousOn hc
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1
    (hc.eventually (Metric.closedBall_mem_nhds c hε))
  -- a second truncation, much closer to the centre
  obtain ⟨T, hT⟩ : ∃ T, a < T ∧ T⁻¹ < δ :=
    ⟨max (a + 1) (δ⁻¹ + 1), (lt_add_one a).trans_le (le_max_left _ _),
      (inv_lt_comm₀ hδ (by positivity)).1 ((lt_add_one _).trans_le (le_max_right _ _))⟩
  have hT0 : 0 < T := ha.trans hT.1
  obtain ⟨V', g', h'⟩ := exists_isTruncatedPole hT0 (lt_add_one T)
  have hTa : T⁻¹ < a⁻¹ := (inv_lt_inv₀ hT0 ha).2 hT.1
  have h2 : ∀ x ∉ closedBall (0 : E) a⁻¹, V' x - V x = 0 := fun x hx => by
    have hx' : a⁻¹ < ‖x‖ := by simpa using hx
    rw [h.eq_inv_norm x hx'.le, h'.eq_inv_norm x (hTa.trans hx').le, sub_self]
  have h3 := integral_mul_laplacian_of_bounded (θ := fun x => V' x - V x) (f := fun _ => 0)
    (by simp) isOpen_ball (hφ.mono (sdiff_subset_sdiff_left (ball_subset_ball hR'.le))) hB
    continuousOn_const (fun x hx => hΔ x ⟨ball_subset_ball hR'.le hx.1, hx.2⟩)
    ((h'.contDiff.sub h.contDiff).of_le (by simp))
    (HasCompactSupport.intro (isCompact_closedBall _ _) h2)
    ((closure_minimal (fun x hx => by
      by_contra h4
      exact hx (h2 x h4)) isClosed_closedBall).trans (closedBall_subset_ball haR))
  have h4 : ∀ x, Δ (fun x => V' x - V x) x = 4 * Real.pi * (g x - g' x) := fun x => by
    have h5 := (h'.contDiff.contDiffAt (x := x) |>.of_le (by simp)).laplacian_sub
      (h.contDiff.contDiffAt (x := x) |>.of_le (m := 2) (by simp))
    refine h5.trans ?_
    rw [h'.laplacian_eq, h.laplacian_eq]
    ring
  have i1 := h.integrable_mul hR hφ.continuousOn hc
  have i2 := h'.integrable_mul (hTa.trans hR) hφ.continuousOn hc
  have h5 : ∫ x, φ x * g x = ∫ x, φ x * g' x := by
    have h6 : ∫ x, φ x * Δ (fun x => V' x - V x) x =
        4 * Real.pi * ((∫ x, φ x * g x) - ∫ x, φ x * g' x) := by
      rw [← integral_sub i1 i2, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [h4]
      ring
    rw [h6] at h3
    simp only [zero_mul, integral_zero, mul_eq_zero, Real.pi_ne_zero, OfNat.ofNat_ne_zero,
      false_or] at h3
    exact sub_eq_zero.1 h3
  have h6 : (∫ x, φ x * g' x) - c = ∫ x, (φ x - c) * g' x := by
    simp only [sub_mul]
    rw [integral_sub i2 (h'.integrable.const_mul c), integral_const_mul, h'.integral_eq_one,
      mul_one]
  rw [h5, Real.dist_eq, h6]
  have h7 : ∫ x, ε * g' x = ε := by rw [integral_const_mul, h'.integral_eq_one, mul_one]
  rw [← h7, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h'.integrable.const_mul ε) ?_
  filter_upwards [Measure.ae_ne volume (0 : E)] with x hx
  rw [norm_mul, Real.norm_of_nonneg (h'.nonneg x)]
  by_cases hxT : ‖x‖ < δ
  · refine mul_le_mul_of_nonneg_right ?_ (h'.nonneg x)
    exact h1 ⟨by simpa using hxT, hx⟩
  · rw [h'.eq_zero_of_gt x (hT.2.trans_le (not_lt.1 hxT)), mul_zero, mul_zero]
