/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.Existence.Regularity
import Geomlib.Elliptic.Holder.LocalSpace
import Geomlib.Elliptic.MaxPrinciple.Nonlinear
import Geomlib.Elliptic.Plane.Algebra

/-!
# Higher regularity of solutions of elliptic equations

A solution `u` of an elliptic equation of second order has two derivatives more than the data. The
local spaces `C^{k,α}_loc` are `LocallyMemHolderSpace k α u Ω`.

## Main results

* `SecondOrderOp.locallyMemHolderSpace_of_app_eq`: if the coefficients of `L` and `L u` are locally
  of class `C^{k,α}`, `0 < α < 1`, and `u` is of class `C²`, then `u` is locally of class
  `C^{k+2,α}`.
* `SecondOrderOp.contDiffOn_infty_of_app_eq`: with smooth coefficients and a smooth right side, `u`
  is smooth.
* `SecondOrderOp.locallyMemHolderSpace_of_nonlinear_eq`,
  `SecondOrderOp.contDiffOn_infty_of_nonlinear_eq`: the same for a nonlinear equation
  `Φ (x, u x, D u x, D² u x) = 0` that is elliptic at a solution `u` of class `C^{2,α}`.
* `SecondOrderOp.locallyMemHolderSpace_fderiv_apply`: the equation can be differentiated.
* `MongeAmpere.contDiffOn_infty_of_det₂_eq`: an application, the regularity of solutions of
  `det (D² u) = f` in the plane with positive definite `D² u`.

## Method

The difference quotients `(u (x + h e) - u x) / h` solve linear equations. The coefficients of these
are means of the derivative of `Φ` over the segment from `(x, J u x)` to `(x + h e, J u (x + h e))`,
where `J u x = (u x, D u x, D² u x)`. They are Hölder continuous uniformly in `h`, so that
`SecondOrderOp.contDiffOn_of_tendsto_operators` applies for `h → 0`. In this step the exponent `α`
becomes smaller; `SecondOrderOp.locallyHolderOn_fderiv_fderiv` for the differentiated equation gives
the exponent `α` again. The theorems follow by induction over `k`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic partial differential equations of second order*,
  Section 6.4 for linear equations and Chapter 17 for nonlinear ones. The theorems on nonlinear
  equations here start from `u` of class `C^{2,α}_loc`; the usual statement starts from `C²`. For
  linear equations `C²` is enough here, too.
-/

open Set Filter Metric HolderSpace
open scoped Topology NNReal ContDiff

/-! ### The mean of a function over a segment -/

section SegmentMean

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [CompleteSpace Y] {G : X → Y} {c p q p' q' : X} {r : ℝ}

/-- The mean of `G` over the segment from `p` to `q`. -/
private noncomputable def segmentMean (G : X → Y) (p q : X) : Y :=
  ∫ t in (0 : ℝ)..1, G (p + t • (q - p))

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
private theorem continuousOn_segment (hG : ContinuousOn G (ball c r)) (hp : p ∈ ball c r)
    (hq : q ∈ ball c r) : ContinuousOn (fun t : ℝ => G (p + t • (q - p))) (Icc 0 1) :=
  hG.comp (by fun_prop) fun _ ht => (convex_ball c r).add_smul_sub_mem hp hq ht

private theorem norm_segmentMean_sub_le (hG : ContinuousOn G (ball c r)) (hp : p ∈ ball c r)
    (hq : q ∈ ball c r) (A : Y) {C : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖G (p + t • (q - p)) - A‖ ≤ C) : ‖segmentMean G p q - A‖ ≤ C := by
  have h1 : segmentMean G p q - A = ∫ t in (0 : ℝ)..1, (G (p + t • (q - p)) - A) := by
    rw [intervalIntegral.integral_sub
      ((continuousOn_segment hG hp hq).intervalIntegrable_of_Icc zero_le_one) (by simp)]
    simp [segmentMean]
  rw [h1]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun t ht => ?_).trans ?_
  · rw [uIoc_of_le zero_le_one] at ht
    exact h t (Ioc_subset_Icc_self ht)
  · simp

omit [CompleteSpace Y] in
private theorem norm_segmentMean_sub_segmentMean_le (hG : ContinuousOn G (ball c r))
    (hp : p ∈ ball c r) (hq : q ∈ ball c r) (hp' : p' ∈ ball c r) (hq' : q' ∈ ball c r) {C : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖G (p + t • (q - p)) - G (p' + t • (q' - p'))‖ ≤ C) :
    ‖segmentMean G p q - segmentMean G p' q'‖ ≤ C := by
  rw [segmentMean, segmentMean, ← intervalIntegral.integral_sub
      ((continuousOn_segment hG hp hq).intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_segment hG hp' hq').intervalIntegrable_of_Icc zero_le_one)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun t ht => ?_).trans ?_
  · rw [uIoc_of_le zero_le_one] at ht
    exact h t (Ioc_subset_Icc_self ht)
  · simp

/-- The mean of the derivative gives the difference of the values. -/
private theorem segmentMean_apply_sub {Φ : X → ℝ} {G : X → X →L[ℝ] ℝ}
    (hΦ : ∀ z ∈ ball c r, HasFDerivAt Φ (G z) z) (hG : ContinuousOn G (ball c r))
    (hp : p ∈ ball c r) (hq : q ∈ ball c r) : segmentMean G p q (q - p) = Φ q - Φ p := by
  have hc := continuousOn_segment hG hp hq
  have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => Φ (p + t • (q - p)))
      (G (p + t • (q - p)) (q - p)) t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    have h2 : HasDerivAt (fun t : ℝ => p + t • (q - p)) (q - p) t := by
      simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
    exact (hΦ _ ((convex_ball c r).add_smul_sub_mem hp hq ht)).comp_hasDerivAt t h2
  rw [segmentMean, ContinuousLinearMap.intervalIntegral_apply
    (hc.intervalIntegrable_of_Icc zero_le_one), intervalIntegral.integral_eq_sub_of_hasDerivAt h1]
  · simp
  · exact (hc.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one

/-- The means of a Hölder continuous function `G` over the segments from `p x` to `p (x + h e)`,
near a point `x₀`: they are bounded, Hölder continuous in `x` and close to `G (p x₀)`, uniformly in
`h`. -/
private theorem exists_segmentMean_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : ℝ≥0} {Ω : Set E} {U : Set X} {p : E → X} (hΩ : IsOpen Ω) (hU : IsOpen U) (hβ : 0 < β)
    (hα : 0 < α) (hG : LocallyHolderOn β G U) (hp : LocallyHolderOn α p Ω) (hpU : MapsTo p Ω U)
    (e : E) {x₀ : E} (hx₀ : x₀ ∈ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ball x₀ (2 * R) ⊆ Ω ∧ ∃ r > 0, ball (p x₀) r ⊆ U ∧
      (∀ x ∈ ball x₀ (2 * R), p x ∈ ball (p x₀) r) ∧ ∃ M : ℝ≥0,
      (∀ x ∈ ball x₀ (2 * R), ‖p x‖ ≤ M) ∧ ∀ h : ℝ, (∀ x ∈ ball x₀ R, x + h • e ∈ ball x₀ (2 * R)) →
        HolderOnWith M (β * α) (fun x => segmentMean G (p x) (p (x + h • e))) (ball x₀ R) ∧
        ∀ x ∈ ball x₀ R, ‖segmentMean G (p x) (p (x + h • e))‖ ≤ M ∧
          ‖segmentMean G (p x) (p (x + h • e)) - G (p x₀)‖ ≤ ε := by
  obtain ⟨δ, hδ, -, hδΩ, N, hN, hNb⟩ := hp.exists_ball hΩ hx₀
  obtain ⟨r₁, hr₁, -, hr₁U, M, hM, hMb⟩ := hG.exists_ball hU (hpU hx₀)
  obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff_ball.1
    ((hG.continuousAt hβ (hpU hx₀)).eventually (ball_mem_nhds _ hε))
  set r := min r₁ r₂ with hr
  have hr1 : ball (p x₀) r ⊆ ball (p x₀) r₁ := ball_subset_ball (min_le_left _ _)
  have hr2 : ball (p x₀) r ⊆ ball (p x₀) r₂ := ball_subset_ball (min_le_right _ _)
  obtain ⟨δ', hδ', h3⟩ := Metric.eventually_nhds_iff_ball.1
    ((hp.continuousAt hα hx₀).eventually (ball_mem_nhds _ (lt_min hr₁ hr₂)))
  obtain ⟨R, hR, hRδ, hRδ'⟩ : ∃ R > 0, 2 * R ≤ δ ∧ 2 * R ≤ δ' :=
    ⟨min δ δ' / 2, by positivity, by linarith [min_le_left δ δ'], by linarith [min_le_right δ δ']⟩
  have hR2 : ball x₀ R ⊆ ball x₀ (2 * R) := ball_subset_ball (by linarith)
  have hpB : ∀ x ∈ ball x₀ (2 * R), p x ∈ ball (p x₀) r := fun x hx =>
    h3 x (ball_subset_ball hRδ' hx)
  have hGc : ContinuousOn G (ball (p x₀) r) := (hG.continuousOn hβ).mono (hr1.trans hr₁U)
  refine ⟨R, hR, (ball_subset_ball hRδ).trans hδΩ, r, lt_min hr₁ hr₂, hr1.trans hr₁U, hpB,
    N + (M + M * N ^ (β : ℝ)), fun x hx => ?_, fun h hsm => ⟨?_, fun x hx => ⟨?_, ?_⟩⟩⟩
  · refine (hNb x (ball_subset_ball hRδ hx)).trans ?_
    exact_mod_cast le_self_add
  · refine holderOnWith_iff_norm_sub_le.2 fun x hx y hy => ?_
    refine norm_segmentMean_sub_segmentMean_le hGc (hpB x (hR2 hx)) (hpB _ (hsm x hx))
      (hpB y (hR2 hy)) (hpB _ (hsm y hy)) fun t ht => ?_
    have h4 := holderOnWith_iff_norm_sub_le.1 hN x (ball_subset_ball hRδ (hR2 hx)) y
      (ball_subset_ball hRδ (hR2 hy))
    have h5 := holderOnWith_iff_norm_sub_le.1 hN _ (ball_subset_ball hRδ (hsm x hx)) _
      (ball_subset_ball hRδ (hsm y hy))
    rw [dist_add_right] at h5
    have h6 : ‖p x + t • (p (x + h • e) - p x) - (p y + t • (p (y + h • e) - p y))‖ ≤
        N * dist x y ^ (α : ℝ) := by
      rw [show p x + t • (p (x + h • e) - p x) - (p y + t • (p (y + h • e) - p y)) =
        (1 - t) • (p x - p y) + t • (p (x + h • e) - p (y + h • e)) by module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
      have h7 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 ht.2)
      have h8 := mul_le_mul_of_nonneg_left h5 ht.1
      linarith
    have h7 := holderOnWith_iff_norm_sub_le.1 hM _ (hr1 ((convex_ball _ _).add_smul_sub_mem
      (hpB x (hR2 hx)) (hpB _ (hsm x hx)) ht)) _ (hr1 ((convex_ball _ _).add_smul_sub_mem
      (hpB y (hR2 hy)) (hpB _ (hsm y hy)) ht))
    refine h7.trans ?_
    rw [dist_eq_norm]
    have h8 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h6 β.coe_nonneg)
      M.coe_nonneg
    refine h8.trans ?_
    rw [Real.mul_rpow N.coe_nonneg (Real.rpow_nonneg dist_nonneg _), ← Real.rpow_mul dist_nonneg,
      mul_comm (α : ℝ) β, ← mul_assoc]
    push_cast
    gcongr
    linarith [N.coe_nonneg, M.coe_nonneg]
  · have h4 := norm_segmentMean_sub_le hGc (hpB x (hR2 hx)) (hpB _ (hsm x hx)) 0 (C := M)
      fun t ht => by
        rw [sub_zero]
        exact hMb _ (hr1 ((convex_ball _ _).add_smul_sub_mem (hpB x (hR2 hx))
          (hpB _ (hsm x hx)) ht))
    rw [sub_zero] at h4
    refine h4.trans ?_
    have h5 : M ≤ N + (M + M * N ^ (β : ℝ)) := le_self_add.trans le_add_self
    exact_mod_cast h5
  · exact norm_segmentMean_sub_le hGc (hpB x (hR2 hx)) (hpB _ (hsm x hx)) _
      fun t ht => (mem_ball_iff_norm.1 (h2 _ (hr2 ((convex_ball _ _).add_smul_sub_mem
        (hpB x (hR2 hx)) (hpB _ (hsm x hx)) ht)))).le

/-- The means over short segments converge to the value of the function. -/
private theorem tendsto_segmentMean (hG : ContinuousOn G (ball c r)) (hp : p ∈ ball c r)
    {ι : Type*} {l : Filter ι} {w : ι → X} (hw : Tendsto w l (𝓝 p)) :
    Tendsto (fun i => segmentMean G p (w i)) l (𝓝 (G p)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨s, hs, h4⟩ := Metric.eventually_nhds_iff_ball.1 ((hG.continuousAt
    (isOpen_ball.mem_nhds hp)).eventually (ball_mem_nhds _ (half_pos hε)))
  filter_upwards [hw.eventually (ball_mem_nhds _ hs), hw.eventually (isOpen_ball.mem_nhds hp)]
    with i h5 h6
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_segmentMean_sub_le hG hp h6 _ fun t ht => ?_) (half_lt_self hε)
  exact (mem_ball_iff_norm.1 (h4 _ ((convex_ball _ _).add_smul_sub_mem (mem_ball_self hs)
    h5 ht))).le

end SegmentMean

namespace SecondOrderOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {lam : ℝ} {α β γ : ℝ≥0}
  {Ω s : Set E} {k : ℕ}

/-! ### Operators from functionals on jets -/

theorem norm_jetA_le (D : SecondJet E →L[ℝ] ℝ) : ‖jetA D‖ ≤ ‖D‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (abs_jetA_apply_le D)

theorem jetA_sub (D D' : SecondJet E →L[ℝ] ℝ) : jetA (D - D') = jetA D - jetA D' := rfl

theorem jetC_sub (D D' : SecondJet E →L[ℝ] ℝ) : jetC (D - D') = jetC D - jetC D' := rfl

theorem jetB_sub [CompleteSpace E] (D D' : SecondJet E →L[ℝ] ℝ) :
    jetB (D - D') = jetB D - jetB D' := by
  simp only [jetB, ContinuousLinearMap.sub_comp, map_sub]

/-- If the functionals `D x` are bounded by `M` and have the Hölder constant `M`, then the same
holds for the coefficients of the operator `u ↦ D x (J u x)`. -/
theorem isHolderElliptic_ofJet [CompleteSpace E] {D : E → SecondJet E →L[ℝ] ℝ} {M : ℝ≥0}
    (ha : ∀ x ∈ s, EllipticFunctional lam (jetA (D x))) (hM : ∀ x ∈ s, ‖D x‖ ≤ M)
    (hH : HolderOnWith M α D s) : (ofJet D).IsHolderElliptic lam M α s where
  elliptic := ha
  norm_a_le x hx := (norm_jetA_le _).trans (hM x hx)
  norm_b_le x hx := (norm_jetB_le _).trans (hM x hx)
  abs_c_le x hx := (abs_jetC_le _).trans (hM x hx)
  holder_a := holderOnWith_iff_norm_sub_le.2 fun x hx y hy =>
    (norm_jetA_le (D x - D y)).trans (holderOnWith_iff_norm_sub_le.1 hH x hx y hy)
  holder_b := holderOnWith_iff_norm_sub_le.2 fun x hx y hy => by
    have h := (norm_jetB_le (D x - D y)).trans (holderOnWith_iff_norm_sub_le.1 hH x hx y hy)
    rwa [jetB_sub] at h
  holder_c := holderOnWith_iff_norm_sub_le.2 fun x hx y hy =>
    (abs_jetC_le (D x - D y)).trans (holderOnWith_iff_norm_sub_le.1 hH x hx y hy)

variable [FiniteDimensional ℝ E]

/-- A functional near an elliptic one is elliptic. -/
theorem _root_.EllipticFunctional.of_norm_sub_le {a a' : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ} {ε : ℝ}
    (h : EllipticFunctional lam a) (hl : ε ≤ lam) (h0 : 0 ≤ ε) (hε : ‖a' - a‖ ≤ ε) :
    EllipticFunctional (lam - ε) a' := by
  refine (ellipticFunctional_iff (sub_nonneg.2 hl)).2 fun ℓ => ?_
  have h1 := (ellipticFunctional_iff (h0.trans hl)).1 h ℓ
  have h2 := (neg_abs_le _).trans' (neg_le_neg ((a' - a).le_opNorm (ℓ.smulRight ℓ)))
  rw [ContinuousLinearMap.norm_smulRight_apply, sub_apply] at h2
  have h3 := mul_le_mul_of_nonneg_right hε (mul_nonneg (norm_nonneg ℓ) (norm_nonneg ℓ))
  nlinarith

/-- Local Hölder continuity and ellipticity at each point are enough for
`SecondOrderOp.IsLocallyHolderElliptic`. -/
theorem isLocallyHolderElliptic_ofJet {D : E → SecondJet E →L[ℝ] ℝ} (hΩ : IsOpen Ω) (hα : 0 < α)
    (hD : LocallyHolderOn α D Ω) (ha : ∀ x ∈ Ω, ∃ lam > 0, EllipticFunctional lam (jetA (D x))) :
    (ofJet D).IsLocallyHolderElliptic α Ω := fun x hx => by
  obtain ⟨lam, hl, hax⟩ := ha x hx
  obtain ⟨δ, hδ, -, hδΩ, M, hM, hMb⟩ := hD.exists_ball hΩ hx
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1
    ((hD.continuousAt hα hx).eventually (ball_mem_nhds _ (half_pos hl)))
  refine ⟨min δ ε, lt_min hδ hε, lam / 2, half_pos hl, M, isHolderElliptic_ofJet (fun y hy => ?_)
    (fun y hy => hMb y (ball_subset_ball (min_le_left _ _) hy))
    (hM.mono (ball_subset_ball (min_le_left _ _)))⟩
  have h2 := hax.of_norm_sub_le (a' := jetA (D y)) (half_le_self hl.le) (half_pos hl).le
    ((norm_jetA_le (D y - D x)).trans
      (mem_ball_iff_norm.1 (h1 y (ball_subset_ball (min_le_right _ _) hy))).le)
  rwa [sub_half] at h2

/-! ### Difference quotients -/

section DifferenceQuotient

variable {x₀ e : E} {R : ℝ}

omit [FiniteDimensional ℝ E] in
private theorem add_smul_mem_ball {h t : ℝ} (hh : |h| * ‖e‖ < R) (ht : t ∈ Icc (0 : ℝ) 1) {x : E}
    (hx : x ∈ ball x₀ R) : x + (t * h) • e ∈ ball x₀ (2 * R) := by
  rw [mem_ball_iff_norm] at hx ⊢
  have h1 : ‖(t * h) • e‖ ≤ |h| * ‖e‖ := by
    rw [norm_smul, norm_mul, Real.norm_of_nonneg ht.1, Real.norm_eq_abs, mul_assoc]
    exact mul_le_of_le_one_left (by positivity) ht.2
  have h2 := norm_add_le (x - x₀) ((t * h) • e)
  rw [show x - x₀ + (t * h) • e = x + (t * h) • e - x₀ by abel] at h2
  linarith

omit [FiniteDimensional ℝ E] in
/-- The rate of convergence of the difference quotients, if the second derivative is bounded. -/
private theorem differenceQuotient_sub_le {u : E → ℝ} (hu : ContDiffOn ℝ 2 u (ball x₀ (2 * R)))
    {M : ℝ≥0} (hM : ∀ x ∈ ball x₀ (2 * R), ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M) {h : ℝ}
    (hh : |h| * ‖e‖ < R) (h0 : h ≠ 0) {x : E} (hx : x ∈ ball x₀ R) :
    |h⁻¹ • (u (x + h • e) - u x) - fderiv ℝ u x e| ≤ M * ‖e‖ ^ 2 * |h| := by
  have hx2 : x ∈ ball x₀ (2 * R) := by
    simpa using add_smul_mem_ball hh (left_mem_Icc.2 zero_le_one) hx
  have hu1 : DifferentiableOn ℝ u (ball x₀ (2 * R)) := hu.differentiableOn two_ne_zero
  have hu2 : DifferentiableOn ℝ (fderiv ℝ u) (ball x₀ (2 * R)) :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).1
      (by rwa [one_add_one_eq_two])).2.2.differentiableOn one_ne_zero
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => u (x + (t * h) • e) - t * (fderiv ℝ u x (h • e)))
    (f' := fun t => fderiv ℝ u (x + (t * h) • e) (h • e) - fderiv ℝ u x (h • e))
    (C := M * (|h| * ‖e‖) * (|h| * ‖e‖)) (fun t ht => ?_) fun t ht => ?_
  · simp only [one_mul, zero_mul, zero_smul, add_zero, sub_zero, map_smul, smul_eq_mul] at h1
    have h2 : h⁻¹ • (u (x + h • e) - u x) - fderiv ℝ u x e =
        h⁻¹ * (u (x + h • e) - h * fderiv ℝ u x e - u x) := by
      rw [smul_eq_mul]
      field_simp
      ring
    rw [h2, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 h0)]
    refine h1.trans_eq ?_
    ring
  · have h2 := (hu1.differentiableAt
      (isOpen_ball.mem_nhds (add_smul_mem_ball hh ht hx))).hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ => x + (t * h) • e) (h • e) t := by
      simpa using (((hasDerivAt_id t).mul_const h).smul_const e).const_add x
    have h4 : HasDerivAt (fun t : ℝ => t * fderiv ℝ u x (h • e)) (fderiv ℝ u x (h • e)) t := by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ u x (h • e))
    exact ((h2.comp_hasDerivAt t h3).fun_sub h4).hasDerivWithinAt
  · have hy := add_smul_mem_ball hh (Ico_subset_Icc_self ht) hx
    have h2 := (convex_ball x₀ (2 * R)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => hu2.differentiableAt (isOpen_ball.mem_nhds hz)) hM hx2 hy
    rw [← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    refine h2.trans ?_
    gcongr
    rw [add_sub_cancel_left, norm_smul, norm_mul, Real.norm_of_nonneg ht.1, Real.norm_eq_abs,
      mul_assoc]
    exact mul_le_of_le_one_left (by positivity) ht.2.le

end DifferenceQuotient

/-! ### Jets -/

omit [FiniteDimensional ℝ E] in
theorem _root_.LocallyMemHolderSpace.two_iff {u : E → ℝ} (hΩ : IsOpen Ω) (hα : 0 < α) :
    LocallyMemHolderSpace 2 α u Ω ↔
      ContDiffOn ℝ 2 u Ω ∧ LocallyHolderOn α (fderiv ℝ (fderiv ℝ u)) Ω := by
  refine ⟨fun h => ⟨h.contDiffOn, (LocallyMemHolderSpace.zero_iff hΩ hα).1
    ((LocallyMemHolderSpace.succ_iff hΩ).1 ((LocallyMemHolderSpace.succ_iff hΩ).1 h).2).2⟩,
    fun ⟨h1, h2⟩ => (LocallyMemHolderSpace.succ_iff hΩ).2 ⟨h1.differentiableOn two_ne_zero,
      (LocallyMemHolderSpace.succ_iff hΩ).2 ⟨?_, (LocallyMemHolderSpace.zero_iff hΩ hα).2 h2⟩⟩⟩
  exact ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hΩ).1
    (by rwa [one_add_one_eq_two])).2.2.differentiableOn one_ne_zero

omit [FiniteDimensional ℝ E] in
/-- The jet of a function of class `C^{k+2,α}` is of class `C^{k,α}`. -/
theorem _root_.LocallyMemHolderSpace.secondJet {u : E → ℝ}
    (hu : LocallyMemHolderSpace (k + 2) α u Ω) (hΩ : IsOpen Ω) (hα' : α ≤ 1) :
    LocallyMemHolderSpace k α (secondJet u) Ω := by
  have h1 := ((LocallyMemHolderSpace.succ_iff hΩ).1 hu).2
  have h2 := ((LocallyMemHolderSpace.succ_iff hΩ).1 h1).2
  refine (((hu.of_le (by omega) hα').clm_comp SecondJet.inl₀).add
    (((h1.of_le (by omega) hα').clm_comp SecondJet.inl₁).add
      (h2.clm_comp SecondJet.inl₂))).congr hΩ fun x _ => ?_
  exact SecondJet.eq_inl_add_inl_add_inl _

omit [FiniteDimensional ℝ E] in
private theorem secondJet_comp_add (u : E → ℝ) (c x : E) :
    secondJet (fun y => u (y + c)) x = secondJet u (x + c) := by
  simp only [secondJet]
  have h : (fderiv ℝ fun y => u (y + c)) = fun y => fderiv ℝ u (y + c) :=
    funext fun y => fderiv_comp_add_right c
  rw [h, fderiv_comp_add_right]

omit [FiniteDimensional ℝ E] in
private theorem secondJet_quotient {u : E → ℝ} {h : ℝ} {e x : E} (h1 : ContDiffAt ℝ 2 u x)
    (h2 : ContDiffAt ℝ 2 u (x + h • e)) :
    secondJet (fun y => h⁻¹ * (u (y + h • e) - u y)) x =
      h⁻¹ • (secondJet u (x + h • e) - secondJet u x) := by
  have h3 : ContDiffAt ℝ 2 (fun y => u (y + h • e)) x := h2.comp x (by fun_prop)
  have h4 := secondJet_sub h3 h1
  rw [secondJet_comp_add] at h4
  rw [← h4]
  have h5 := h3.sub h1
  simp only [secondJet]
  rw [h5.fderiv_fderiv_const_mul, fderiv_const_mul (h5.differentiableAt two_ne_zero)]
  rfl

/-! ### Differentiation of the equation -/

omit [FiniteDimensional ℝ E] in
/-- The part of a functional on `E × SecondJet E` that acts on the jets. -/
noncomputable def jetPart (A : E × SecondJet E →L[ℝ] ℝ) : SecondJet E →L[ℝ] ℝ :=
  A ∘L ContinuousLinearMap.inr ℝ E (SecondJet E)

omit [FiniteDimensional ℝ E] in
theorem jetPart_apply (A : E × SecondJet E →L[ℝ] ℝ) (J : SecondJet E) :
    jetPart A J = A (0, J) := rfl

omit [FiniteDimensional ℝ E] in
theorem jetPart_sub (A B : E × SecondJet E →L[ℝ] ℝ) :
    jetPart (A - B) = jetPart A - jetPart B := rfl

omit [FiniteDimensional ℝ E] in
theorem norm_jetPart_le (A : E × SecondJet E →L[ℝ] ℝ) : ‖jetPart A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun J => ?_
  simpa [jetPart_apply] using A.le_opNorm (0, J)

omit [FiniteDimensional ℝ E] in
theorem norm_jetPart_sub_le (A B : E × SecondJet E →L[ℝ] ℝ) :
    ‖jetPart A - jetPart B‖ ≤ ‖A - B‖ := by
  rw [← jetPart_sub]
  exact norm_jetPart_le _

omit [FiniteDimensional ℝ E] in
theorem norm_jetA_sub_le (D D' : SecondJet E →L[ℝ] ℝ) : ‖jetA D - jetA D'‖ ≤ ‖D - D'‖ := by
  rw [← jetA_sub]
  exact norm_jetA_le _

private theorem tendsto_of_norm_sub_le {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {T : V → W} (hT : ∀ v w, ‖T v - T w‖ ≤ ‖v - w‖) {ι : Type*} {l : Filter ι} {f : ι → V} {v : V}
    (hf : Tendsto f l (𝓝 v)) : Tendsto (fun i => T (f i)) l (𝓝 (T v)) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun _ => hT _ _)
    (tendsto_iff_norm_sub_tendsto_zero.1 hf))

/-- `SecondOrderOp.contDiffOn_of_tendsto_operators` for operators given by functionals on jets. -/
private theorem contDiffOn_of_tendsto_jets {ι : Type*} {l : Filter ι} [l.NeBot] (hΩ : IsOpen Ω)
    (hα : 0 < α) (hα' : α < 1) {D : ι → E → SecondJet E →L[ℝ] ℝ} {D₀ : E → SecondJet E →L[ℝ] ℝ}
    (hl : 0 < lam) {M : ℝ≥0} (hD : ∀ᶠ m in l, HolderOnWith M α (D m) Ω ∧ ∀ x ∈ Ω, ‖D m x‖ ≤ M ∧
      EllipticFunctional lam (jetA (D m x)))
    (hDt : ∀ x ∈ Ω, Tendsto (fun m => D m x) l (𝓝 (D₀ x))) {v g : ι → E → ℝ} {u f : E → ℝ}
    (hv : ∀ᶠ m in l, ContDiffOn ℝ 2 (v m) Ω)
    (hvH : ∀ᶠ m in l, LocallyHolderOn α (fderiv ℝ (fderiv ℝ (v m))) Ω)
    (hvg : ∀ᶠ m in l, ∀ x ∈ Ω, D m x (secondJet (v m) x) = g m x)
    {N : ℝ≥0} (hg : ∀ᶠ m in l, HolderOnWith N α (g m) Ω ∧ ∀ y ∈ Ω, |g m y| ≤ N)
    (hgf : ∀ x ∈ Ω, Tendsto (fun m => g m x) l (𝓝 (f x)))
    (hvu : TendstoLocallyUniformlyOn v u l Ω) :
    ContDiffOn ℝ 2 u Ω ∧ LocallyHolderOn α (fderiv ℝ (fderiv ℝ u)) Ω ∧
      ∀ x ∈ Ω, D₀ x (secondJet u x) = f x := by
  have h := contDiffOn_of_tendsto_operators (L := fun m => ofJet (D m)) (L₀ := ofJet D₀) hΩ hα hα'
    (fun x hx => ?_) (fun x hx => tendsto_of_norm_sub_le norm_jetA_sub_le (hDt x hx))
    (fun x hx => tendsto_of_norm_sub_le (T := jetB)
      (fun A B => by rw [← jetB_sub]; exact norm_jetB_le _) (hDt x hx))
    (fun x hx => tendsto_of_norm_sub_le (T := jetC)
      (fun A B => abs_jetC_le (A - B)) (hDt x hx)) hv hvH
    (hvg.mono fun m hm x hx => by rw [ofJet_app, hm x hx]) (fun x hx => ?_) hgf hvu
  · exact ⟨h.1, h.2.1, fun x hx => by rw [← ofJet_app, h.2.2 x hx]⟩
  · obtain ⟨δ, hδ, hδΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
    refine ⟨δ, hδ, lam, hl, M, hD.mono fun m hm => ?_⟩
    exact isHolderElliptic_ofJet (fun y hy => (hm.2 y (hδΩ hy)).2)
      (fun y hy => (hm.2 y (hδΩ hy)).1) (hm.1.mono hδΩ)
  · obtain ⟨δ, hδ, hδΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
    exact ⟨δ, hδ, N, hg.mono fun m hm => ⟨hm.1.mono hδΩ, fun y hy => hm.2 y (hδΩ hy)⟩⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem locallyHolderOn_comp_add {G : Type*} [NormedAddCommGroup G] {f : E → G} {c : E}
    (hf : LocallyHolderOn γ f Ω) (hs : ∀ x ∈ s, x + c ∈ Ω) :
    LocallyHolderOn γ (fun x => f (x + c)) s := fun x hx => by
  obtain ⟨δ, hδ, M, hM⟩ := hf (x + c) (hs x hx)
  refine ⟨δ, hδ, M, holderOnWith_iff_norm_sub_le.2 fun y hy z hz => ?_⟩
  have h := holderOnWith_iff_norm_sub_le.1 hM (y + c) (by rwa [mem_ball, dist_add_right]) (z + c)
    (by rwa [mem_ball, dist_add_right])
  rwa [dist_add_right] at h

omit [FiniteDimensional ℝ E] in
/-- The difference quotients have locally Hölder continuous second derivatives. -/
private theorem locallyHolderOn_quotient {u : E → ℝ} (hΩ : IsOpen Ω) (hs : IsOpen s) (hγ : 0 < γ)
    (hu : LocallyMemHolderSpace 2 γ u Ω) {h : ℝ} {e : E} (h1 : s ⊆ Ω)
    (h2 : ∀ x ∈ s, x + h • e ∈ Ω) :
    LocallyHolderOn γ (fderiv ℝ (fderiv ℝ fun x => h⁻¹ * (u (x + h • e) - u x))) s := by
  obtain ⟨hu2, huH⟩ := (LocallyMemHolderSpace.two_iff hΩ hγ).1 hu
  refine ((LocallyHolderOn.const h⁻¹).bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
    ((locallyHolderOn_comp_add huH h2).sub (huH.mono h1)) hs hγ).congr hs fun x hx => ?_
  exact congrArg SecondJet.pr₂ (secondJet_quotient (hu2.contDiffAt (hΩ.mem_nhds (h1 hx)))
    (hu2.contDiffAt (hΩ.mem_nhds (h2 x hx))))

section Differentiation

variable {U : Set (E × SecondJet E)} {Φ : E × SecondJet E → ℝ} {u : E → ℝ}

/-- The functionals `D h x` in the equations of the difference quotients `(u (x + h e) - u x) / h`:
they are bounded, elliptic and Hölder continuous uniformly in `h`, and converge to the derivative of
`Φ` at `(x, J u x)`. -/
private theorem exists_quotient_functionals (hΩ : IsOpen Ω) (hβ : 0 < β) (hγ : 0 < γ) (hγ' : γ < 1)
    (hU : IsOpen U) (hΦ : DifferentiableOn ℝ Φ U) (hΦ' : LocallyHolderOn β (fderiv ℝ Φ) U)
    (hu : LocallyMemHolderSpace 2 γ u Ω) (hmem : ∀ x ∈ Ω, (x, secondJet u x) ∈ U)
    (h0 : ∀ x ∈ Ω, Φ (x, secondJet u x) = 0) (e : E) {x₀ : E} (hx₀ : x₀ ∈ Ω) (hl : 0 < lam)
    (hell : EllipticFunctional lam (jetA (jetPart (fderiv ℝ Φ (x₀, secondJet u x₀))))) :
    ∃ R > 0, ball x₀ (2 * R) ⊆ Ω ∧ ∃ M : ℝ≥0,
      (∀ x ∈ ball x₀ (2 * R), ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M) ∧
      ∃ D : ℝ → E → E × SecondJet E →L[ℝ] ℝ, (∀ h, h ≠ 0 → |h| * ‖e‖ < R →
        HolderOnWith M (β * γ) (D h) (ball x₀ R) ∧ ∀ x ∈ ball x₀ R, ‖D h x‖ ≤ M ∧
          EllipticFunctional (lam / 2) (jetA (jetPart (D h x))) ∧
          D h x (e, h⁻¹ • (secondJet u (x + h • e) - secondJet u x)) = 0) ∧
      ∀ x ∈ ball x₀ R, Tendsto (fun h => D h x) (𝓝[≠] 0) (𝓝 (fderiv ℝ Φ (x, secondJet u x))) := by
  -- the point `(x, J u x)` depends on `x` in a Hölder continuous way
  have hpH : LocallyHolderOn γ (fun x => (x, secondJet u x)) Ω :=
    (LocallyMemHolderSpace.zero_iff hΩ hγ).1 ((contDiffOn_id.locallyMemHolderSpace hΩ hγ'.le).prodMk
      (hu.secondJet hΩ hγ'.le))
  obtain ⟨R, hR, hRΩ, r, hr, hrU, hpB, M, hMb, hM⟩ := exists_segmentMean_bounds hΩ hU hβ hγ hΦ' hpH
    hmem e hx₀ (half_pos hl)
  have hR2 : ball x₀ R ⊆ ball x₀ (2 * R) := ball_subset_ball (by linarith)
  have hsm : ∀ {h : ℝ}, |h| * ‖e‖ < R → ∀ x ∈ ball x₀ R, x + h • e ∈ ball x₀ (2 * R) :=
    fun hh x hx => by simpa using add_smul_mem_ball hh (right_mem_Icc.2 zero_le_one) hx
  have hG : ContinuousOn (fderiv ℝ Φ) (ball (x₀, secondJet u x₀) r) :=
    (hΦ'.continuousOn hβ).mono hrU
  refine ⟨R, hR, hRΩ, M, fun x hx => ?_, fun h x => segmentMean (fderiv ℝ Φ) (x, secondJet u x)
    (x + h • e, secondJet u (x + h • e)), fun h hh0 hh => ⟨(hM h (hsm hh)).1, fun x hx =>
      ⟨((hM h (hsm hh)).2 x hx).1, ?_, ?_⟩⟩, fun x hx => ?_⟩
  · refine le_trans ?_ (hMb x hx)
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · have h4 := hell.of_norm_sub_le (half_le_self hl.le) (half_pos hl).le
      (((norm_jetA_sub_le _ _).trans (norm_jetPart_sub_le _ _)).trans
        ((hM h (hsm hh)).2 x hx).2)
    rwa [sub_half] at h4
  · have h4 := segmentMean_apply_sub (Φ := Φ) (fun z hz => (hΦ.differentiableAt
      (hU.mem_nhds (hrU hz))).hasFDerivAt) hG (hpB x (hR2 hx)) (hpB _ (hsm hh x hx))
    rw [h0 _ (hRΩ (hsm hh x hx)), h0 _ (hRΩ (hR2 hx)), sub_zero] at h4
    have h5 : ((x + h • e, secondJet u (x + h • e)) - (x, secondJet u x) : E × SecondJet E) =
        h • ((e, h⁻¹ • (secondJet u (x + h • e) - secondJet u x)) : E × SecondJet E) := by
      ext1
      · simp
      · simp [smul_smul, mul_inv_cancel₀ hh0]
    rw [h5, map_smul, smul_eq_mul] at h4
    exact (mul_eq_zero.1 h4).resolve_left hh0
  · refine tendsto_segmentMean hG (hpB x (hR2 hx)) (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    have h6 : Tendsto (fun h : ℝ => x + h • e) (𝓝 0) (𝓝 x) := by
      have : Continuous fun h : ℝ => x + h • e := by fun_prop
      simpa using this.tendsto 0
    exact (hpH.continuousAt hγ (hRΩ (hR2 hx))).tendsto.comp h6

/-- The local form of `SecondOrderOp.locallyMemHolderSpace_fderiv_apply`. -/
private theorem exists_ball_fderiv_apply (hΩ : IsOpen Ω) (hβ : 0 < β) (hβ' : β ≤ 1) (hγ : 0 < γ)
    (hγ' : γ < 1) (hU : IsOpen U) (hΦ : DifferentiableOn ℝ Φ U)
    (hΦ' : LocallyHolderOn β (fderiv ℝ Φ) U) (hu : LocallyMemHolderSpace 2 γ u Ω)
    (hmem : ∀ x ∈ Ω, (x, secondJet u x) ∈ U) (h0 : ∀ x ∈ Ω, Φ (x, secondJet u x) = 0) (e : E)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) (hl : 0 < lam)
    (hell : EllipticFunctional lam (jetA (jetPart (fderiv ℝ Φ (x₀, secondJet u x₀))))) :
    ∃ R > 0, ContDiffOn ℝ 2 (fun x => fderiv ℝ u x e) (ball x₀ R) ∧
      LocallyHolderOn (β * γ) (fderiv ℝ (fderiv ℝ fun x => fderiv ℝ u x e)) (ball x₀ R) ∧
      ∀ x ∈ ball x₀ R, jetPart (fderiv ℝ Φ (x, secondJet u x))
        (secondJet (fun y => fderiv ℝ u y e) x) = -fderiv ℝ Φ (x, secondJet u x) (e, 0) := by
  obtain ⟨R, hR, hRΩ, M, hMb, D, hD, hDt⟩ := exists_quotient_functionals hΩ hβ hγ hγ' hU hΦ hΦ' hu
    hmem h0 e hx₀ hl hell
  have hu2 := ((LocallyMemHolderSpace.two_iff hΩ hγ).1 hu).1
  have hR2 : ball x₀ R ⊆ ball x₀ (2 * R) := ball_subset_ball (by linarith)
  have hsm : ∀ {h : ℝ}, |h| * ‖e‖ < R → ∀ x ∈ ball x₀ R, x + h • e ∈ ball x₀ (2 * R) :=
    fun hh x hx => by simpa using add_smul_mem_ball hh (right_mem_Icc.2 zero_le_one) hx
  have hβγ : β * γ ≤ γ := by
    calc β * γ ≤ 1 * γ := by gcongr
      _ = γ := one_mul γ
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ≠ 0 ∧ |h| * ‖e‖ < R := by
    refine (eventually_mem_nhdsWithin (a := (0 : ℝ))).and (nhdsWithin_le_nhds ?_)
    have h4 : Tendsto (fun h : ℝ => |h| * ‖e‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun h : ℝ => |h| * ‖e‖ := by fun_prop
      simpa using this.tendsto 0
    exact h4.eventually (gt_mem_nhds hR)
  have he : ‖((e, 0) : E × SecondJet E)‖ = ‖e‖ := by simp
  refine ⟨R, hR, contDiffOn_of_tendsto_jets (l := 𝓝[≠] (0 : ℝ)) (D := fun h x => jetPart (D h x))
    (v := fun h x => h⁻¹ * (u (x + h • e) - u x)) (g := fun h x => -D h x (e, 0)) (M := M)
    (N := M * ‖e‖₊) isOpen_ball (mul_pos hβ hγ) (hβγ.trans_lt hγ') (half_pos hl) ?_ (fun x hx => ?_)
    ?_ ?_ ?_ ?_ (fun x hx => ?_) ?_⟩
  · filter_upwards [hev] with h hh
    obtain ⟨hH, hDx⟩ := hD h hh.1 hh.2
    exact ⟨holderOnWith_iff_norm_sub_le.2 fun y hy z hz => (norm_jetPart_sub_le _ _).trans
      (holderOnWith_iff_norm_sub_le.1 hH y hy z hz), fun x hx =>
        ⟨(norm_jetPart_le _).trans (hDx x hx).1, (hDx x hx).2.1⟩⟩
  · exact tendsto_of_norm_sub_le norm_jetPart_sub_le (hDt x hx)
  · filter_upwards [hev] with h hh
    have h4 : ContDiffOn ℝ 2 (fun x => u (x + h • e)) (ball x₀ R) :=
      hu2.comp (by fun_prop) fun x hx => hRΩ (hsm hh.2 x hx)
    exact contDiffOn_const.mul (h4.sub (hu2.mono (hR2.trans hRΩ)))
  · filter_upwards [hev] with h hh
    exact (locallyHolderOn_quotient hΩ isOpen_ball hγ hu (hR2.trans hRΩ)
      fun x hx => hRΩ (hsm hh.2 x hx)).of_exponent_le isOpen_ball hβγ
  · filter_upwards [hev] with h hh x hx
    rw [secondJet_quotient (hu2.contDiffAt (hΩ.mem_nhds (hRΩ (hR2 hx))))
      (hu2.contDiffAt (hΩ.mem_nhds (hRΩ (hsm hh.2 x hx)))), jetPart_apply]
    have h4 := ((hD h hh.1 hh.2).2 x hx).2.2
    rw [show ((e, h⁻¹ • (secondJet u (x + h • e) - secondJet u x)) : E × SecondJet E) =
      (e, 0) + (0, h⁻¹ • (secondJet u (x + h • e) - secondJet u x)) by simp, map_add] at h4
    exact eq_neg_of_add_eq_zero_right h4
  · filter_upwards [hev] with h hh
    obtain ⟨hH, hDx⟩ := hD h hh.1 hh.2
    refine ⟨holderOnWith_iff_norm_sub_le.2 fun y hy z hz => ?_, fun y hy => ?_⟩
    · rw [neg_sub_neg, norm_sub_rev, ← sub_apply]
      refine ((D h y - D h z).le_opNorm _).trans ?_
      rw [he]
      have h4 := mul_le_mul_of_nonneg_right
        (holderOnWith_iff_norm_sub_le.1 hH y hy z hz) (norm_nonneg e)
      refine h4.trans_eq ?_
      push_cast
      ring
    · rw [abs_neg]
      refine ((D h y).le_opNorm _).trans ?_
      rw [he]
      push_cast
      gcongr
      exact (hDx y hy).1
  · exact (((ContinuousLinearMap.apply ℝ ℝ ((e, 0) : E × SecondJet E)).continuous.tendsto
      _).comp (hDt x hx)).neg
  · refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.2
      fun ε hε => ?_)
    have h4 : Tendsto (fun h : ℝ => M * ‖e‖ ^ 2 * |h|) (𝓝 0) (𝓝 0) := by
      have : Continuous fun h : ℝ => M * ‖e‖ ^ 2 * |h| := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hev, nhdsWithin_le_nhds (h4.eventually (gt_mem_nhds hε))] with h hh h5 x hx
    rw [dist_comm, Real.dist_eq]
    exact lt_of_le_of_lt (differenceQuotient_sub_le (hu2.mono hRΩ) hMb hh.2 hh.1 hx) h5

/-- **Differentiation of a nonlinear elliptic equation.** Let `u` be locally of class `C^{2,γ}` in
the open set `Ω` with `Φ (x, J u x) = 0`, where `J u x = (u x, D u x, D² u x)`. The function `Φ` is
differentiable with a locally Hölder continuous derivative in an open set that contains the points
`(x, J u x)`, and the equation is elliptic at `u`. Then every directional derivative `v = D u e` is
locally of class `C^{2,βγ}`, and it solves the equation that one gets by differentiation:
`Φ' (x, J u x) (e, J v x) = 0`. -/
theorem locallyMemHolderSpace_fderiv_apply (hΩ : IsOpen Ω) (hβ : 0 < β) (hβ' : β ≤ 1) (hγ : 0 < γ)
    (hγ' : γ < 1) (hU : IsOpen U) (hΦ : DifferentiableOn ℝ Φ U)
    (hΦ' : LocallyHolderOn β (fderiv ℝ Φ) U) (hu : LocallyMemHolderSpace 2 γ u Ω)
    (hmem : ∀ x ∈ Ω, (x, secondJet u x) ∈ U) (h0 : ∀ x ∈ Ω, Φ (x, secondJet u x) = 0)
    (hell : ∀ x ∈ Ω, ∃ lam > 0,
      EllipticFunctional lam (jetA (jetPart (fderiv ℝ Φ (x, secondJet u x))))) (e : E) :
    LocallyMemHolderSpace 2 (β * γ) (fun x => fderiv ℝ u x e) Ω ∧ ∀ x ∈ Ω,
      fderiv ℝ Φ (x, secondJet u x) (e, secondJet (fun y => fderiv ℝ u y e) x) = 0 := by
  have key : ∀ x₀ ∈ Ω, ∃ R > 0, LocallyMemHolderSpace 2 (β * γ) (fun x => fderiv ℝ u x e)
      (ball x₀ R) ∧ ∀ x ∈ ball x₀ R,
        fderiv ℝ Φ (x, secondJet u x) (e, secondJet (fun y => fderiv ℝ u y e) x) = 0 := by
    intro x₀ hx₀
    obtain ⟨lam, hl, hx⟩ := hell x₀ hx₀
    obtain ⟨R, hR, h1, h2, h3⟩ := exists_ball_fderiv_apply hΩ hβ hβ' hγ hγ' hU hΦ hΦ' hu hmem h0 e
      hx₀ hl hx
    refine ⟨R, hR, (LocallyMemHolderSpace.two_iff isOpen_ball (mul_pos hβ hγ)).2 ⟨h1, h2⟩,
      fun x hx => ?_⟩
    have h4 := h3 x hx
    rw [jetPart_apply] at h4
    rw [show ((e, secondJet (fun y => fderiv ℝ u y e) x) : E × SecondJet E) =
      (e, 0) + (0, secondJet (fun y => fderiv ℝ u y e) x) by simp, map_add, h4, add_neg_cancel]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨R, hR, h1, -⟩ := key x hx
    exact h1 x (mem_ball_self hR)
  · obtain ⟨R, hR, -, h1⟩ := key x hx
    exact h1 x (mem_ball_self hR)

end Differentiation

/-! ### Linear equations -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem locallyHolderOn_comp_fst {V G : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup G] {f : E → G} (hf : LocallyHolderOn α f Ω) :
    LocallyHolderOn α (fun z : E × V => f z.1) (Prod.fst ⁻¹' Ω) := fun z hz => by
  obtain ⟨δ, hδ, M, hM⟩ := hf z.1 hz
  have h1 : ∀ {y : E × V}, y ∈ ball z δ → y.1 ∈ ball z.1 δ := fun {y} hy => by
    have h2 : dist y.1 z.1 ≤ dist y z := le_max_left _ _
    exact lt_of_le_of_lt h2 hy
  refine ⟨δ, hδ, M, holderOnWith_iff_norm_sub_le.2 fun y hy w hw => ?_⟩
  refine (holderOnWith_iff_norm_sub_le.1 hM _ (h1 hy) _ (h1 hw)).trans ?_
  gcongr
  exact le_max_left _ _

omit [FiniteDimensional ℝ E] in
/-- The derivative of `(x, J) ↦ D x J - f x`. -/
private theorem hasFDerivAt_linear {D : E → SecondJet E →L[ℝ] ℝ} {f : E → ℝ} {z : E × SecondJet E}
    (hD : DifferentiableAt ℝ D z.1) (hf : DifferentiableAt ℝ f z.1) :
    HasFDerivAt (fun z : E × SecondJet E => D z.1 z.2 - f z.1)
      ((D z.1) ∘L ContinuousLinearMap.snd ℝ E (SecondJet E) +
        ((fderiv ℝ D z.1).flip z.2) ∘L ContinuousLinearMap.fst ℝ E (SecondJet E) -
          (fderiv ℝ f z.1) ∘L ContinuousLinearMap.fst ℝ E (SecondJet E)) z := by
  have h1 : HasFDerivAt (fun z : E × SecondJet E => D z.1)
      ((fderiv ℝ D z.1) ∘L ContinuousLinearMap.fst ℝ E (SecondJet E)) z :=
    hD.hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : E × SecondJet E => f z.1)
      ((fderiv ℝ f z.1) ∘L ContinuousLinearMap.fst ℝ E (SecondJet E)) z :=
    hf.hasFDerivAt.comp z hasFDerivAt_fst
  refine ((h1.clm_apply hasFDerivAt_snd).fun_sub h2).congr_fderiv ?_
  ext v <;> simp

/-- **Regularity for linear equations** in the form `D x (J u x) = f x`, with functionals `D x` on
jets: if `D` and `f` are locally of class `C^{k,α}` and `u` is of class `C²`, then `u` is locally of
class `C^{k+2,α}`. -/
theorem locallyMemHolderSpace_of_apply_secondJet_eq (hΩ : IsOpen Ω) (hα : 0 < α) (hα' : α < 1)
    {D : E → SecondJet E →L[ℝ] ℝ} {f u : E → ℝ} (hD : LocallyMemHolderSpace k α D Ω)
    (hell : ∀ x ∈ Ω, ∃ lam > 0, EllipticFunctional lam (jetA (D x)))
    (hf : LocallyMemHolderSpace k α f Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (heq : ∀ x ∈ Ω, D x (secondJet u x) = f x) : LocallyMemHolderSpace (k + 2) α u Ω := by
  induction k generalizing u f with
  | zero =>
    refine (LocallyMemHolderSpace.two_iff hΩ hα).2 ⟨hu, locallyHolderOn_fderiv_fderiv hΩ hα hα'
      (isLocallyHolderElliptic_ofJet hΩ hα ((LocallyMemHolderSpace.zero_iff hΩ hα).1 hD) hell) hu
      (((LocallyMemHolderSpace.zero_iff hΩ hα).1 hf).congr hΩ fun x hx => ?_)⟩
    rw [ofJet_app, heq x hx]
  | succ k ih =>
    have hu' := ih (hD.of_succ hα'.le) (hf.of_succ hα'.le) hu heq
    obtain ⟨hDd, hD'⟩ := (LocallyMemHolderSpace.succ_iff hΩ).1 hD
    obtain ⟨hfd, hf'⟩ := (LocallyMemHolderSpace.succ_iff hΩ).1 hf
    refine (LocallyMemHolderSpace.succ_iff hΩ).2 ⟨hu.differentiableOn two_ne_zero,
      LocallyMemHolderSpace.of_forall_apply fun e => ?_⟩
    have hU : IsOpen (Prod.fst ⁻¹' Ω : Set (E × SecondJet E)) := hΩ.preimage continuous_fst
    have hd : ∀ z ∈ (Prod.fst ⁻¹' Ω : Set (E × SecondJet E)), _ := fun z hz =>
      hasFDerivAt_linear (hDd.differentiableAt (hΩ.mem_nhds hz)) (hfd.differentiableAt
        (hΩ.mem_nhds hz))
    have hloc : ∀ {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G},
        LocallyMemHolderSpace k α g Ω → LocallyHolderOn α (fun z : E × SecondJet E => g z.1)
          (Prod.fst ⁻¹' Ω) := fun hg => locallyHolderOn_comp_fst
      ((LocallyMemHolderSpace.zero_iff hΩ hα).1 (hg.of_le (Nat.zero_le k) hα'.le))
    have hsnd : LocallyHolderOn α (fun z : E × SecondJet E => z.2) (Prod.fst ⁻¹' Ω) :=
      ContDiffOn.locallyHolderOn contDiff_snd.contDiffOn hU hα'.le
    have hΦ' : LocallyHolderOn α (fderiv ℝ fun z : E × SecondJet E => D z.1 z.2 - f z.1)
        (Prod.fst ⁻¹' Ω) := by
      refine (((((hloc (hD.of_succ hα'.le)).bilinear
        (ContinuousLinearMap.compL ℝ (E × SecondJet E) (SecondJet E) ℝ)
          (LocallyHolderOn.const (ContinuousLinearMap.snd ℝ E (SecondJet E))) hU hα).add
        (((hloc hD').bilinear (ContinuousLinearMap.flipₗᵢ ℝ E (SecondJet E)
          ℝ).toContinuousLinearEquiv.toContinuousLinearMap hsnd hU hα).bilinear
            (ContinuousLinearMap.compL ℝ (E × SecondJet E) E ℝ)
              (LocallyHolderOn.const (ContinuousLinearMap.fst ℝ E (SecondJet E))) hU hα)).sub
        ((hloc hf').bilinear (ContinuousLinearMap.compL ℝ (E × SecondJet E) E ℝ)
          (LocallyHolderOn.const (ContinuousLinearMap.fst ℝ E (SecondJet E))) hU hα))).congr hU
            fun z hz => ?_
      exact (hd z hz).fderiv
    have hell' : ∀ x ∈ Ω, ∃ lam > 0, EllipticFunctional lam (jetA (jetPart
        (fderiv ℝ (fun z : E × SecondJet E => D z.1 z.2 - f z.1) (x, secondJet u x)))) := by
      intro x hx
      obtain ⟨lam, hl, h1⟩ := hell x hx
      refine ⟨lam, hl, ?_⟩
      rw [(hd (x, secondJet u x) hx).fderiv]
      convert h1 using 2
      ext J
      simp [jetPart_apply]
    obtain ⟨hv, hveq⟩ := locallyMemHolderSpace_fderiv_apply (u := u) hΩ hα hα'.le hα hα' hU
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) hΦ'
      (hu'.of_le (by omega) hα'.le) (fun x hx => hx) (fun x hx => sub_eq_zero.2 (heq x hx))
      hell' e
    refine ih (f := fun x => fderiv ℝ f x e - fderiv ℝ D x e (secondJet u x))
      (hD.of_succ hα'.le) ?_ hv.contDiffOn fun x hx => ?_
    · exact (hf'.clm_comp (ContinuousLinearMap.apply ℝ ℝ e)).sub
        ((hD'.clm_comp (ContinuousLinearMap.apply ℝ _ e)).bilinear
          (ContinuousLinearMap.id ℝ (SecondJet E →L[ℝ] ℝ)) (hu'.secondJet hΩ hα'.le) hα'.le)
    · have h1 := hveq x hx
      rw [(hd (x, secondJet u x) hx).fderiv] at h1
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.flip_apply] at h1
      linarith

/-- The functional on jets of an operator: `L.app u x = L.toJet x (J u x)`. -/
noncomputable def toJet (L : SecondOrderOp E) (x : E) : SecondJet E →L[ℝ] ℝ :=
  L.c x • SecondJet.pr₀ + (ContinuousLinearMap.apply ℝ ℝ (L.b x)) ∘L SecondJet.pr₁ +
    (L.a x) ∘L SecondJet.pr₂

omit [FiniteDimensional ℝ E] in
theorem toJet_apply_secondJet (L : SecondOrderOp E) (u : E → ℝ) (x : E) :
    L.toJet x (secondJet u x) = L.app u x := by
  change L.c x * u x + fderiv ℝ u x (L.b x) + L.a x (fderiv ℝ (fderiv ℝ u) x) = _
  rw [app_def]
  ring

omit [FiniteDimensional ℝ E] in
theorem jetA_toJet (L : SecondOrderOp E) (x : E) : jetA (L.toJet x) = L.a x := by
  ext B
  simp [jetA_apply, toJet]

/-- **Higher regularity (Schauder).** Let `L` be elliptic at each point of the open set `Ω`, with
coefficients locally of class `C^{k,α}`, `0 < α < 1`, and let `u` be of class `C²` in `Ω`. If `L u`
is locally of class `C^{k,α}`, then `u` is locally of class `C^{k+2,α}`. -/
theorem locallyMemHolderSpace_of_app_eq (hΩ : IsOpen Ω) (hα : 0 < α) (hα' : α < 1)
    {L : SecondOrderOp E} (ha : LocallyMemHolderSpace k α L.a Ω)
    (hb : LocallyMemHolderSpace k α L.b Ω) (hc : LocallyMemHolderSpace k α L.c Ω)
    (hell : ∀ x ∈ Ω, ∃ lam > 0, EllipticFunctional lam (L.a x)) {f u : E → ℝ}
    (hf : LocallyMemHolderSpace k α f Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (heq : ∀ x ∈ Ω, L.app u x = f x) : LocallyMemHolderSpace (k + 2) α u Ω := by
  refine locallyMemHolderSpace_of_apply_secondJet_eq (D := L.toJet) hΩ hα hα' ?_
    (fun x hx => by rw [jetA_toJet]; exact hell x hx) hf hu
    fun x hx => by rw [toJet_apply_secondJet, heq x hx]
  exact ((hc.clm_comp (ContinuousLinearMap.toSpanSingleton ℝ SecondJet.pr₀)).add
    (hb.clm_comp (((ContinuousLinearMap.compL ℝ (SecondJet E) (E →L[ℝ] ℝ) ℝ).flip
      SecondJet.pr₁) ∘L ContinuousLinearMap.apply ℝ ℝ))).add
    (ha.clm_comp ((ContinuousLinearMap.compL ℝ (SecondJet E) (E →L[ℝ] E →L[ℝ] ℝ) ℝ).flip
      SecondJet.pr₂))

/-- **Solutions of linear elliptic equations with smooth coefficients are smooth.** -/
theorem contDiffOn_infty_of_app_eq (hΩ : IsOpen Ω) {L : SecondOrderOp E}
    (ha : ContDiffOn ℝ ∞ L.a Ω) (hb : ContDiffOn ℝ ∞ L.b Ω) (hc : ContDiffOn ℝ ∞ L.c Ω)
    (hell : ∀ x ∈ Ω, ∃ lam > 0, EllipticFunctional lam (L.a x)) {f u : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (hu : ContDiffOn ℝ 2 u Ω) (heq : ∀ x ∈ Ω, L.app u x = f x) :
    ContDiffOn ℝ ∞ u Ω := by
  have h2 : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
  have key : ∀ {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G} (k : ℕ),
      ContDiffOn ℝ ∞ g Ω → LocallyMemHolderSpace k (1 / 2) g Ω := fun k hg =>
    ContDiffOn.locallyMemHolderSpace (hg.of_le (by exact_mod_cast le_top)) hΩ h2.le
  refine contDiffOn_infty_of_locallyMemHolderSpace (α := 1 / 2) fun k => ?_
  exact (locallyMemHolderSpace_of_app_eq hΩ (by positivity) h2 (key k ha)
    (ContDiffOn.locallyMemHolderSpace (hb.of_le (by exact_mod_cast le_top)) hΩ h2.le)
    (ContDiffOn.locallyMemHolderSpace (hc.of_le (by exact_mod_cast le_top)) hΩ h2.le) hell
    (ContDiffOn.locallyMemHolderSpace (hf.of_le (by exact_mod_cast le_top)) hΩ h2.le) hu heq).of_le
      (by omega) h2.le

/-! ### Nonlinear equations -/

section Nonlinear

variable {U : Set (E × SecondJet E)} {Φ : E × SecondJet E → ℝ} {u : E → ℝ}

/-- **Regularity for nonlinear equations.** Let `u` be locally of class `C^{2,α}` in the open set
`Ω`, `0 < α < 1`, with `Φ (x, u x, D u x, D² u x) = 0`. If `Φ` is of class `C^{k+1}` in an open set
that contains the points `(x, J u x)`, and the equation is elliptic at `u`, then `u` is locally of
class `C^{k+2,α}`. -/
theorem locallyMemHolderSpace_of_nonlinear_eq (hΩ : IsOpen Ω) (hα : 0 < α) (hα' : α < 1)
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ (k + 1) Φ U) (hu : LocallyMemHolderSpace 2 α u Ω)
    (hmem : ∀ x ∈ Ω, (x, secondJet u x) ∈ U) (h0 : ∀ x ∈ Ω, Φ (x, secondJet u x) = 0)
    (hell : ∀ x ∈ Ω, ∃ lam > 0,
      EllipticFunctional lam (jetA (jetPart (fderiv ℝ Φ (x, secondJet u x))))) :
    LocallyMemHolderSpace (k + 2) α u Ω := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    have hu' := ih (hΦ.of_le (by exact_mod_cast Nat.le_succ _))
    obtain ⟨hΦd, -, hΦ'⟩ := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (k : ℕ∞) + 1) hU).1
      (by exact_mod_cast hΦ)
    refine (LocallyMemHolderSpace.succ_iff hΩ).2 ⟨hu.contDiffOn.differentiableOn two_ne_zero,
      LocallyMemHolderSpace.of_forall_apply fun e => ?_⟩
    obtain ⟨hv, heq⟩ := locallyMemHolderSpace_fderiv_apply hΩ one_pos le_rfl hα hα' hU hΦd
      (ContDiffOn.locallyHolderOn (hΦ'.of_le (by exact_mod_cast Nat.le_add_left 1 k)) hU le_rfl) hu
      hmem h0 hell e
    -- the derivative of `Φ` at `(x, J u x)`, as a function of `x`
    have hA : LocallyMemHolderSpace k α (fun x => fderiv ℝ Φ (x, secondJet u x)) Ω :=
      LocallyMemHolderSpace.comp hU (by exact_mod_cast hΦ')
        ((contDiffOn_id.locallyMemHolderSpace hΩ hα'.le).prodMk (hu'.secondJet hΩ hα'.le)) hΩ hα
          hα'.le hmem
    refine locallyMemHolderSpace_of_apply_secondJet_eq (f := fun x =>
      -fderiv ℝ Φ (x, secondJet u x) (e, 0)) hΩ hα hα' (hA.clm_comp
        ((ContinuousLinearMap.compL ℝ (SecondJet E) (E × SecondJet E) ℝ).flip
          (ContinuousLinearMap.inr ℝ E (SecondJet E)))) hell
      (hA.clm_comp (-ContinuousLinearMap.apply ℝ ℝ ((e, 0) : E × SecondJet E))) hv.contDiffOn
      fun x hx => ?_
    have h1 := heq x hx
    rw [show ((e, secondJet (fun y => fderiv ℝ u y e) x) : E × SecondJet E) =
      (e, 0) + (0, secondJet (fun y => fderiv ℝ u y e) x) by simp, map_add] at h1
    exact eq_neg_of_add_eq_zero_right h1

/-- **Solutions of nonlinear elliptic equations are smooth**, if the equation is smooth and elliptic
at the solution `u`, and `u` is locally of class `C^{2,α}` for some `α` with `0 < α < 1`. -/
theorem contDiffOn_infty_of_nonlinear_eq (hΩ : IsOpen Ω) (hα : 0 < α) (hα' : α < 1)
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) (hu : LocallyMemHolderSpace 2 α u Ω)
    (hmem : ∀ x ∈ Ω, (x, secondJet u x) ∈ U) (h0 : ∀ x ∈ Ω, Φ (x, secondJet u x) = 0)
    (hell : ∀ x ∈ Ω, ∃ lam > 0,
      EllipticFunctional lam (jetA (jetPart (fderiv ℝ Φ (x, secondJet u x))))) :
    ContDiffOn ℝ ∞ u Ω :=
  contDiffOn_infty_of_locallyMemHolderSpace (α := α) fun k =>
    (locallyMemHolderSpace_of_nonlinear_eq hΩ hα hα' hU (hΦ.of_le (by exact_mod_cast le_top)) hu
      hmem h0 hell).of_le (Nat.le_add_right k 2) hα'.le

end Nonlinear

end SecondOrderOp

/-! ### The Monge–Ampère equation in the plane -/

section MongeAmpere

open SecondOrderOp

/-- **Regularity for the Monge–Ampère equation in the plane.** Let `u` be locally of class
`C^{2,α}`, with a positive definite second derivative at each point of the open set `Ω`. If
`det (D² u)` is smooth in `Ω`, then `u` is smooth in `Ω`. -/
theorem MongeAmpere.contDiffOn_infty_of_det₂_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (e : OrthonormalBasis (Fin 2) ℝ E) {Ω : Set E}
    (hΩ : IsOpen Ω) {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) {u f : E → ℝ}
    (hu : LocallyMemHolderSpace 2 α u Ω)
    (hpos : ∀ x ∈ Ω, ∀ w ≠ 0, 0 < fderiv ℝ (fderiv ℝ u) x w w) (hf : ContDiffOn ℝ ∞ f Ω)
    (h : ∀ x ∈ Ω, det₂ e (fderiv ℝ (fderiv ℝ u) x) = f x) : ContDiffOn ℝ ∞ u Ω := by
  let P : Fin 2 → Fin 2 → SecondJet E →L[ℝ] ℝ := fun i j =>
    EllipticFunctional.evalBilin (e i) (e j) ∘L SecondJet.pr₂
  let D : SecondJet E → ℝ := fun J => P 0 0 J * P 1 1 J - P 0 1 J * P 1 0 J
  have hD : ContDiff ℝ ∞ D :=
    ((P 0 0).contDiff.mul (P 1 1).contDiff).sub ((P 0 1).contDiff.mul (P 1 0).contDiff)
  refine contDiffOn_infty_of_nonlinear_eq (Φ := fun z => D z.2 - f z.1) hΩ hα hα'
    (hΩ.prod isOpen_univ) ((hD.comp contDiff_snd).contDiffOn.sub
      (hf.comp contDiffOn_fst fun z hz => hz.1)) hu (fun x hx => ⟨hx, mem_univ _⟩)
    (fun x hx => sub_eq_zero.2 (h x hx)) fun x hx => ?_
  have hpos' : ∀ w ≠ 0, 0 < fderiv ℝ (fderiv ℝ u) x w w := hpos x hx
  obtain ⟨mu, hmu, hev⟩ := (continuousOn_const
    (c := fderiv ℝ (fderiv ℝ u) x)).exists_mul_norm_sq_le_of_pos isOpen_univ
      (fun _ _ => hpos') x (mem_univ x)
  refine ⟨2 * (mu / 2), by positivity, ?_⟩
  -- the derivative of the equation in the direction of the jets is twice the cofactor functional
  have hd : HasFDerivAt D _ (secondJet u x) :=
    ((P 0 0).hasFDerivAt.mul (P 1 1).hasFDerivAt).sub ((P 0 1).hasFDerivAt.mul (P 1 0).hasFDerivAt)
  have hfd : DifferentiableAt ℝ f x := (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hΦ := (hd.comp (x, secondJet u x) hasFDerivAt_snd).sub
    (hfd.hasFDerivAt.comp (x, secondJet u x) hasFDerivAt_fst)
  have key : jetA (jetPart (fderiv ℝ (fun z : E × SecondJet E => D z.2 - f z.1)
      (x, secondJet u x))) = (2 : ℝ) • cofactor₂ e (fderiv ℝ (fderiv ℝ u) x) := by
    rw [show fderiv ℝ (fun z : E × SecondJet E => D z.2 - f z.1) (x, secondJet u x) = _ from
      hΦ.fderiv]
    ext B
    change (P 0 0 (secondJet u x) * B (e 1) (e 1) + P 1 1 (secondJet u x) * B (e 0) (e 0)) -
      (P 0 1 (secondJet u x) * B (e 1) (e 0) + P 1 0 (secondJet u x) * B (e 0) (e 1)) -
        fderiv ℝ f x 0 = 2 * cofactor₂ e (fderiv ℝ (fderiv ℝ u) x) B
    rw [cofactor₂_apply, show fderiv ℝ f x 0 = 0 from map_zero _]
    change fderiv ℝ (fderiv ℝ u) x (e 0) (e 0) * _ + fderiv ℝ (fderiv ℝ u) x (e 1) (e 1) * _ -
      (fderiv ℝ (fderiv ℝ u) x (e 0) (e 1) * _ + fderiv ℝ (fderiv ℝ u) x (e 1) (e 0) * _) - 0 = _
    ring
  rw [key]
  exact (EllipticFunctional.cofactor₂ e hmu.le hev.self_of_nhds).smul zero_le_two

end MongeAmpere

/-! ### Examples -/

section Examples

open SecondOrderOp

/-- The function `x² |x|` has the derivatives `3 x |x|` and `6 |x|`, and it is not of class `C³`. -/
private theorem deriv_sq_mul_abs : (deriv fun x : ℝ => x ^ 2 * |x|) = (fun x => 3 * (x * |x|)) ∧
    (deriv (deriv fun x : ℝ => x ^ 2 * |x|)) = (fun x => 6 * |x|) ∧
    ContDiff ℝ 2 (fun x : ℝ => x ^ 2 * |x|) ∧ ¬ ContDiff ℝ 3 fun x : ℝ => x ^ 2 * |x| := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 * |x|) (3 * (x * |x|)) x := fun x => by
    have h := (hasDerivAt_id x).fun_mul (hasDerivAt_mul_abs x)
    refine (h.congr_deriv (by simp; ring)).congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp
    ring
  have h2 : (deriv fun x : ℝ => x ^ 2 * |x|) = fun x => 3 * (x * |x|) :=
    funext fun x => (h1 x).deriv
  have h3 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 3 * (x * |x|)) (6 * |x|) x := fun x =>
    ((hasDerivAt_mul_abs x).const_mul 3).congr_deriv (by ring)
  have h4 : (deriv (deriv fun x : ℝ => x ^ 2 * |x|)) = fun x => 6 * |x| := by
    rw [h2]
    exact funext fun x => (h3 x).deriv
  refine ⟨h2, h4, ?_, fun h => ?_⟩
  · rw [← one_add_one_eq_two, contDiff_succ_iff_deriv]
    refine ⟨fun x => (h1 x).differentiableAt, by simp, ?_⟩
    rw [h2, contDiff_one_iff_deriv]
    refine ⟨fun x => (h3 x).differentiableAt, ?_⟩
    rw [funext fun x => (h3 x).deriv]
    fun_prop
  · rw [← two_add_one_eq_three, contDiff_succ_iff_deriv, h2] at h
    have h5 := h.2.2.const_smul (3 : ℝ)⁻¹
    exact not_contDiff_mul_abs (by simpa using h5)

/-- The gain of regularity is not more than two derivatives: `u x = x² |x|` solves `Δ u = 6 |x|` on
the real line. The right side is locally of class `C^{0,1}`, and `u` is not of class `C³`. By
`SecondOrderOp.locallyMemHolderSpace_of_app_eq` it is locally of class `C^{2,1/2}`. -/
private theorem sq_mul_abs_example :
    (∀ x, (laplacian ℝ).app (fun x => x ^ 2 * |x|) x = 6 * |x|) ∧
      LocallyMemHolderSpace 2 (1 / 2) (fun x : ℝ => x ^ 2 * |x|) univ ∧
      ¬ ContDiff ℝ 3 fun x : ℝ => x ^ 2 * |x| := by
  obtain ⟨-, h2, h3, h4⟩ := deriv_sq_mul_abs
  have h5 : ∀ x, (laplacian ℝ).app (fun x => x ^ 2 * |x|) x = 6 * |x| := fun x => by
    rw [laplacian_app_real, h2]
  have h6 : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
  refine ⟨h5, locallyMemHolderSpace_of_app_eq (k := 0) isOpen_univ (by positivity) h6 (.const _)
    (.const _) (.const _) (fun x _ => ⟨1, one_pos, EllipticFunctional.ellipticFunctional_laplace⟩)
    ?_ h3.contDiffOn fun x _ => h5 x, h4⟩
  refine (LocallyMemHolderSpace.zero_iff isOpen_univ (by positivity)).2
    ((HolderOnWith.locallyHolderOn (M := 6) (α := 1) (holderOnWith_iff_norm_sub_le.2
      fun x _ y _ => ?_) isOpen_univ).of_exponent_le isOpen_univ h6.le)
  rw [← mul_sub, norm_mul]
  simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y

/-- Ellipticity at the solution is needed in `SecondOrderOp.contDiffOn_infty_of_nonlinear_eq`: the
function `u x = x² |x|` solves the equation `(u'')² = 36 x²` with smooth data and is locally of
class `C^{2,1/2}`, but it is not smooth. The derivative of `B ↦ B² - 36 x²` at `B = u'' x` is
`12 |x|`, which is not positive for `x = 0`. -/
example : (∀ x, deriv (deriv fun x : ℝ => x ^ 2 * |x|) x ^ 2 - 36 * x ^ 2 = 0) ∧
    LocallyMemHolderSpace 2 (1 / 2) (fun x : ℝ => x ^ 2 * |x|) univ ∧
      ¬ ContDiff ℝ ∞ fun x : ℝ => x ^ 2 * |x| :=
  ⟨fun x => by rw [deriv_sq_mul_abs.2.1, mul_pow, sq_abs]; ring, sq_mul_abs_example.2.1,
    fun h => sq_mul_abs_example.2.2 (contDiff_infty.1 h 3)⟩

/-- Every solution of class `C²` of Airy's equation `u'' = x u` is smooth. -/
example {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (h : ∀ x, deriv (deriv u) x = x * u x) :
    ContDiff ℝ ∞ u := by
  rw [← contDiffOn_univ]
  refine contDiffOn_infty_of_app_eq (f := fun _ => 0)
    (L := ⟨fun _ => EllipticFunctional.laplace ℝ, fun _ => 0, fun x => -x⟩) isOpen_univ
    contDiffOn_const contDiffOn_const contDiffOn_id.neg
    (fun x _ => ⟨1, one_pos, EllipticFunctional.ellipticFunctional_laplace⟩) contDiffOn_const
    hu.contDiffOn fun x _ => ?_
  have h1 := laplacian_app_real u x
  rw [h x] at h1
  simp only [app_def, laplacian, map_zero, zero_mul, add_zero] at h1 ⊢
  rw [h1]
  ring

/-- Every solution of class `C²` of Liouville's equation `Δ u = exp u` in an open set of a Euclidean
space is smooth. -/
example {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (h : ∀ x ∈ Ω, (laplacian E).app u x = Real.exp (u x)) :
    ContDiffOn ℝ ∞ u Ω := by
  have h6 : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
  -- the right side is of class `C²`, so `u` is locally of class `C^{2,1/2}`
  have h1 : LocallyMemHolderSpace 2 (1 / 2) u Ω :=
    locallyMemHolderSpace_of_app_eq (k := 0) hΩ (by positivity) h6 (.const _) (.const _) (.const _)
      (fun x _ => ⟨1, one_pos, EllipticFunctional.ellipticFunctional_laplace⟩)
      (ContDiffOn.locallyMemHolderSpace (hu.exp.of_le (by norm_num)) hΩ h6.le) hu h
  let A : E × SecondJet E →L[ℝ] ℝ :=
    EllipticFunctional.laplace E ∘L SecondJet.pr₂ ∘L ContinuousLinearMap.snd ℝ E (SecondJet E)
  let B : E × SecondJet E →L[ℝ] ℝ :=
    SecondJet.pr₀ ∘L ContinuousLinearMap.snd ℝ E (SecondJet E)
  refine contDiffOn_infty_of_nonlinear_eq (Φ := fun z => A z - Real.exp (B z)) hΩ (by positivity) h6
    isOpen_univ (A.contDiff.sub B.contDiff.exp).contDiffOn h1 (fun _ _ => mem_univ _)
    (fun x hx => ?_) fun x hx => ⟨1, one_pos, ?_⟩
  · have h2 := h x hx
    simp only [app_def, laplacian, map_zero, zero_mul, add_zero] at h2
    exact sub_eq_zero.2 h2
  · have h3 : HasFDerivAt (fun z => A z - Real.exp (B z))
        (A - Real.exp (B (x, secondJet u x)) • B) (x, secondJet u x) :=
      A.hasFDerivAt.fun_sub B.hasFDerivAt.exp
    rw [h3.fderiv]
    convert EllipticFunctional.ellipticFunctional_laplace (E := E) using 1
    ext M
    simp [jetA_apply, jetPart_apply, A, B]

/-- Liouville's equation has the solution `log (2 / x²)` for `x > 0`. -/
example (x : ℝ) (hx : 0 < x) :
    deriv (deriv fun x => Real.log 2 - 2 * Real.log x) x =
      Real.exp (Real.log 2 - 2 * Real.log x) := by
  have h1 : ∀ y : ℝ, 0 < y → HasDerivAt (fun x => Real.log 2 - 2 * Real.log x) (-(2 * y⁻¹)) y :=
    fun y hy => ((Real.hasDerivAt_log hy.ne').const_mul 2).const_sub _
  have h2 : deriv (fun x => Real.log 2 - 2 * Real.log x) =ᶠ[𝓝 x] fun y => -(2 * y⁻¹) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using (h1 y hy).deriv
  rw [h2.deriv_eq, ((hasDerivAt_inv hx.ne').const_mul 2).fun_neg.deriv, Real.exp_sub,
    Real.exp_log two_pos, two_mul (Real.log x), Real.exp_add, Real.exp_log hx]
  field_simp

end Examples
