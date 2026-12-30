/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.Schauder.Model
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Interpolation inequalities and limits of solutions

## Main results

* `norm_fderiv_fderiv_le_interp`: `‖D² u x‖ ≤ 4 S / μ ^ 2 + M μ ^ α`, if `|u| ≤ S` in the ball of
  radius `μ` about `x` and `‖D² u z - D² u x‖ ≤ M ‖z - x‖ ^ α` there.
* `norm_fderiv_le_interp`: `‖D u x‖ ≤ S / μ + M μ ^ (1 + α)` under the same conditions.
* `contDiffOn_two_of_tendstoLocallyUniformlyOn`: a locally uniform limit of functions `v m` whose
  second derivatives have local Hölder constants that do not depend on `m` is `C²`, and the first
  and second derivatives converge locally uniformly. No subsequence is needed.
-/

open Filter Set Metric
open scoped Topology InnerProductSpace NNReal

section Interpolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ} {x : E} {μ S M α : ℝ}

/-- **Interpolation for the second derivative.** -/
theorem norm_fderiv_fderiv_le_interp (hμ : 0 < μ) (hM : 0 ≤ M) (hα : 0 ≤ α)
    (hu : ContDiffOn ℝ 2 u (ball x μ)) (hS : ∀ z ∈ ball x μ, |u z| ≤ S)
    (hD : ∀ z ∈ ball x μ, ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x‖ ≤
      M * ‖z - x‖ ^ α) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 4 * S / μ ^ 2 + M * μ ^ α := by
  have hx : x ∈ ball x μ := mem_ball_self hμ
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS x hx)
  have hux := hu.contDiffAt (isOpen_ball.mem_nhds hx)
  have hsymm := fderiv_fderiv_symm hux.eventually_differentiableAt hux.differentiableAt_fderiv
  refine ContinuousLinearMap.norm_le_of_forall_unit (by positivity) fun ξ ζ hξ hζ => ?_
  -- second differences with steps of length `s < μ`, in a parallelogram with the centre `x`
  have key : ∀ s ∈ Ioo 0 μ, |fderiv ℝ (fderiv ℝ u) x ξ ζ| ≤ 4 * S / s ^ 2 + M * s ^ α := by
    intro s ⟨hs0, hsμ⟩
    have hsub : closedBall x s ⊆ ball x μ := closedBall_subset_ball hsμ
    have hmem : ∀ v, ‖v‖ ≤ 2 * s → x + (2⁻¹ : ℝ) • v ∈ closedBall x s := fun v hv => by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul]
      norm_num
      linarith
    have hsn : ‖s • ξ‖ = s ∧ ‖s • ζ‖ = s := by
      rw [norm_smul, norm_smul, hξ, hζ, mul_one, Real.norm_of_nonneg hs0.le]
      exact ⟨rfl, rfl⟩
    have h1 : x + (2⁻¹ : ℝ) • (-(s • ξ) - s • ζ) ∈ closedBall x s :=
      hmem _ ((norm_sub_le _ _).trans (by rw [norm_neg, hsn.1, hsn.2]; linarith))
    have h2 : x + (2⁻¹ : ℝ) • (-(s • ξ) - s • ζ) + s • ξ ∈ closedBall x s := by
      have := hmem (s • ξ - s • ζ) ((norm_sub_le _ _).trans (by rw [hsn.1, hsn.2]; linarith))
      convert this using 1
      module
    have h3 : x + (2⁻¹ : ℝ) • (-(s • ξ) - s • ζ) + s • ζ ∈ closedBall x s := by
      have := hmem (s • ζ - s • ξ) ((norm_sub_le _ _).trans (by rw [hsn.1, hsn.2]; linarith))
      convert this using 1
      module
    have h4 : x + (2⁻¹ : ℝ) • (-(s • ξ) - s • ζ) + s • ξ + s • ζ ∈ closedBall x s := by
      have := hmem (s • ξ + s • ζ) ((norm_add_le _ _).trans (by rw [hsn.1, hsn.2]; linarith))
      convert this using 1
      module
    have h5 := abs_second_difference_sub_le isOpen_ball hu (convex_closedBall x s) hsub hsymm
      (σ := M * s ^ α) (fun w hw => (hD w (hsub hw)).trans (by
        gcongr; exact mem_closedBall_iff_norm.1 hw)) h1 h2 h3 h4
    rw [hsn.1, hsn.2] at h5
    have h6 := abs_le.1 (hS _ (hsub h1))
    have h7 := abs_le.1 (hS _ (hsub h2))
    have h8 := abs_le.1 (hS _ (hsub h3))
    have h9 := abs_le.1 (hS _ (hsub h4))
    have h10 := abs_le.1 h5
    have h11 : fderiv ℝ (fderiv ℝ u) x (s • ξ) (s • ζ) =
        s ^ 2 * fderiv ℝ (fderiv ℝ u) x ξ ζ := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [h11] at h10
    have h12 : |s ^ 2 * fderiv ℝ (fderiv ℝ u) x ξ ζ| ≤ 4 * S + M * s ^ α * s * s :=
      abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos (by positivity : 0 < s ^ 2)] at h12
    have h13 : 4 * S + M * s ^ α * s * s = s ^ 2 * (4 * S / s ^ 2 + M * s ^ α) := by
      field_simp
    rw [h13] at h12
    exact le_of_mul_le_mul_left h12 (by positivity)
  have hc : ContinuousAt (fun s : ℝ => 4 * S / s ^ 2 + M * s ^ α) μ :=
    (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hμ.ne')).add
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hμ.ne')))
  exact ge_of_tendsto (hc.continuousWithinAt (s := Iio μ)).tendsto
    (Filter.mem_of_superset (Ioo_mem_nhdsLT hμ) key)

/-- **Interpolation for the first derivative.** -/
theorem norm_fderiv_le_interp (hμ : 0 < μ) (hM : 0 ≤ M) (hα : 0 ≤ α)
    (hu : ContDiffOn ℝ 2 u (ball x μ)) (hS : ∀ z ∈ ball x μ, |u z| ≤ S)
    (hD : ∀ z ∈ ball x μ, ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x‖ ≤
      M * ‖z - x‖ ^ α) :
    ‖fderiv ℝ u x‖ ≤ S / μ + M * μ ^ (1 + α) := by
  have hx : x ∈ ball x μ := mem_ball_self hμ
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS x hx)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun ξ hξ => ?_
  have hCD : ∀ z ∈ ball x μ, ContDiffAt ℝ 2 u z := fun z hz =>
    hu.contDiffAt (isOpen_ball.mem_nhds hz)
  set A := fderiv ℝ (fderiv ℝ u) x with hA
  have key : ∀ s ∈ Ioo 0 μ, ‖fderiv ℝ u x ξ‖ ≤ S / s + M * s ^ (1 + α) := by
    intro s ⟨hs0, hsμ⟩
    have hsub : closedBall (0 : E) s ⊆ {v | x + v ∈ ball x μ ∧ x - v ∈ ball x μ} := fun v hv => by
      have h1 : ‖v‖ < μ := (mem_closedBall_zero_iff.1 hv).trans_lt hsμ
      exact ⟨by rwa [mem_ball_iff_norm, add_sub_cancel_left],
        by rwa [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg]⟩
    -- Taylor's formula for the first derivative
    have h1 : ∀ v, ‖v‖ ≤ s → x + v ∈ ball x μ →
        ‖fderiv ℝ u (x + v) - fderiv ℝ u x - A v‖ ≤ M * s ^ (1 + α) := by
      intro v hv hvμ
      have hseg : segment ℝ x (x + v) ⊆ closedBall x s :=
        (convex_closedBall x s).segment_subset (mem_closedBall_self hs0.le)
          (by rwa [mem_closedBall_iff_norm, add_sub_cancel_left])
      have h2 := (convex_segment x (x + v)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun w => fderiv ℝ u w - A w) (f' := fun w => fderiv ℝ (fderiv ℝ u) w - A)
        (C := M * s ^ α)
        (fun w hw => ((hCD w (closedBall_subset_ball hsμ (hseg hw))).differentiableAt_fderiv
          |>.hasFDerivAt.fun_sub A.hasFDerivAt).hasFDerivWithinAt)
        (fun w hw => (hD w (closedBall_subset_ball hsμ (hseg hw))).trans (by
          gcongr; exact mem_closedBall_iff_norm.1 (hseg hw)))
        (left_mem_segment ℝ x (x + v)) (right_mem_segment ℝ x (x + v))
      rw [add_sub_cancel_left, map_add] at h2
      calc ‖fderiv ℝ u (x + v) - fderiv ℝ u x - A v‖
          = ‖fderiv ℝ u (x + v) - (A x + A v) - (fderiv ℝ u x - A x)‖ := by congr 1; abel
        _ ≤ M * s ^ α * ‖v‖ := h2
        _ ≤ M * s ^ α * s := by gcongr
        _ = M * s ^ (1 + α) := by rw [Real.rpow_add hs0, Real.rpow_one]; ring
    -- the function `v ↦ u (x + v) - u (x - v) - 2 D u x v`
    have h3 := (convex_closedBall (0 : E) s).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun v => u (x + v) - u (x + -v) - (2 : ℝ) • fderiv ℝ u x v)
      (f' := fun v => fderiv ℝ u (x + v) - -fderiv ℝ u (x + -v) - (2 : ℝ) • fderiv ℝ u x)
      (C := 2 * (M * s ^ (1 + α))) (x := 0) (y := s • ξ) (fun v hv => ?_) (fun v hv => ?_)
      (mem_closedBall_self hs0.le) (by
        rw [mem_closedBall_zero_iff, norm_smul, hξ, mul_one, Real.norm_of_nonneg hs0.le])
    · have h4 : s • ξ ∈ closedBall (0 : E) s := by
        rw [mem_closedBall_zero_iff, norm_smul, hξ, mul_one, Real.norm_of_nonneg hs0.le]
      have h5 := abs_le.1 (hS _ (hsub h4).1)
      have h6 := abs_le.1 (hS _ (hsub h4).2)
      have h7 : ‖s • ξ‖ = s := by rw [norm_smul, hξ, mul_one, Real.norm_of_nonneg hs0.le]
      simp only [neg_zero, map_zero, sub_zero, sub_self, h7, map_smul, smul_eq_mul,
        Real.norm_eq_abs, ← sub_eq_add_neg] at h3 ⊢
      have h8 := abs_le.1 h3
      have h9 : |s * fderiv ℝ u x ξ| ≤ S + M * s ^ (1 + α) * s :=
        abs_le.2 ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos hs0] at h9
      have h10 : S + M * s ^ (1 + α) * s = s * (S / s + M * s ^ (1 + α)) := by field_simp
      rw [h10] at h9
      exact le_of_mul_le_mul_left h9 hs0
    · have h4 := (hCD _ (hsub hv).1).differentiableAt (by simp) |>.hasFDerivAt
      have h5 : HasFDerivAt u (fderiv ℝ u (x + -v)) (x + -v) := by
        rw [← sub_eq_add_neg]
        exact (hCD _ (hsub hv).2).differentiableAt (by simp) |>.hasFDerivAt
      have h6 : HasFDerivAt (fun v => u (x + v)) (fderiv ℝ u (x + v)) v :=
        (hasFDerivAt_comp_add_left x).2 h4
      have h7 : HasFDerivAt (fun v => u (x + -v)) (-fderiv ℝ u (x + -v)) v := by
        have := h5.comp v ((hasFDerivAt_id v).fun_neg.const_add x)
        refine this.congr_fderiv ?_
        ext; simp
      exact ((h6.fun_sub h7).fun_sub
        ((fderiv ℝ u x).hasFDerivAt.fun_const_smul (2 : ℝ))).hasFDerivWithinAt
    · have h4 : ‖v‖ ≤ s := mem_closedBall_zero_iff.1 hv
      have h5 := h1 v h4 (hsub hv).1
      have h6 := h1 (-v) (by rwa [norm_neg]) (by rw [← sub_eq_add_neg]; exact (hsub hv).2)
      have h7 : fderiv ℝ u (x + v) - -fderiv ℝ u (x + -v) - (2 : ℝ) • fderiv ℝ u x =
          (fderiv ℝ u (x + v) - fderiv ℝ u x - A v) +
            (fderiv ℝ u (x + -v) - fderiv ℝ u x - A (-v)) := by
        rw [map_neg, two_smul]; abel
      rw [h7]
      exact (norm_add_le _ _).trans (by linarith)
  have hc : ContinuousAt (fun s : ℝ => S / s + M * s ^ (1 + α)) μ :=
    (continuousAt_const.div continuousAt_id hμ.ne').add
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hμ.ne')))
  exact ge_of_tendsto (hc.continuousWithinAt (s := Iio μ)).tendsto
    (Filter.mem_of_superset (Ioo_mem_nhdsLT hμ) key)

/-- The first inequality is sharp: for a covector `ℓ` and the ball of radius `μ` about `0`, with
`S = μ ‖ℓ‖` and `M = 0`, both sides are equal to `‖ℓ‖`. -/
example (hμ : 0 < μ) (ℓ : E →L[ℝ] ℝ) :
    ‖fderiv ℝ ℓ 0‖ = ‖ℓ‖ ∧ ‖fderiv ℝ ℓ 0‖ ≤ μ * ‖ℓ‖ / μ + 0 * μ ^ (1 + (1 : ℝ)) ∧
      μ * ‖ℓ‖ / μ + 0 * μ ^ (1 + (1 : ℝ)) = ‖ℓ‖ := by
  have h1 : fderiv ℝ ℓ = fun _ => ℓ := funext fun x => ℓ.fderiv
  refine ⟨by rw [h1], ?_, by field_simp; ring⟩
  refine norm_fderiv_le_interp hμ le_rfl zero_le_one ℓ.contDiff.contDiffOn (fun z hz => ?_)
    fun z _ => ?_
  · refine (ℓ.le_opNorm z).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hz).le (norm_nonneg _)
  · simp [h1]

end Interpolation

section Example

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inequality for the second derivative is sharp: for `u x = 2 ‖x‖ ^ 2 - 1` on the unit ball,
with `S = 1` and `M = 0`, both sides are equal to `4`. -/
example [Nontrivial E] :
    ‖fderiv ℝ (fderiv ℝ fun x : E => 2 * ‖x‖ ^ 2 - 1) 0‖ = 4 ∧
      ‖fderiv ℝ (fderiv ℝ fun x : E => 2 * ‖x‖ ^ 2 - 1) 0‖ ≤
        4 * 1 / 1 ^ 2 + 0 * (1 : ℝ) ^ (1 : ℝ) := by
  have h1 : (fderiv ℝ fun x : E => 2 * ‖x‖ ^ 2 - 1) = fun x => (4 : ℝ) • innerSL ℝ x := by
    funext x
    have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul 2).sub_const 1
    rw [h.fderiv]
    ext v
    simp
    ring
  have h2 : ∀ x : E, fderiv ℝ (fderiv ℝ fun x : E => 2 * ‖x‖ ^ 2 - 1) x =
      (4 : ℝ) • innerSL ℝ := fun x => by
    rw [h1]
    exact ((innerSL ℝ).hasFDerivAt.const_smul (4 : ℝ)).fderiv
  refine ⟨?_, ?_⟩
  · rw [h2]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
      change ‖(4 : ℝ) • innerSL ℝ x‖ ≤ _
      rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by norm_num)]
    · obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
      have h3 := ((4 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).le_opNorm e
      change ‖(4 : ℝ) • innerSL ℝ e‖ ≤ _ at h3
      rwa [norm_smul, innerSL_apply_norm, he, Real.norm_of_nonneg (by norm_num), mul_one,
        mul_one] at h3
  · refine norm_fderiv_fderiv_le_interp one_pos le_rfl zero_le_one (ContDiff.contDiffOn ?_)
      (fun z hz => ?_) fun z _ => ?_
    · exact (contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const
    · have h3 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      have h4 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) h3.le
      exact abs_le.2 ⟨by linarith [sq_nonneg ‖z‖], by linarith⟩
    · rw [h2, h2]
      simp

end Example

/-! ### Limits -/

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {ι : Type*}
  {l : Filter ι} [l.NeBot] {v : ι → E → ℝ} {u : E → ℝ} {Ω : Set E} {α : ℝ≥0}

/-- A Hölder constant passes to a pointwise limit. -/
theorem holderOnWith_of_tendsto {X G : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup G]
    {f : ι → X → G} {g : X → G} {s : Set X} {M : ℝ≥0} (h : ∀ᶠ m in l, HolderOnWith M α (f m) s)
    (hg : ∀ x ∈ s, Tendsto (fun m => f m x) l (𝓝 (g x))) : HolderOnWith M α g s :=
  holderOnWith_iff_norm_sub_le.2 fun x hx y hy =>
    le_of_tendsto ((hg x hx).sub (hg y hy)).norm
      (h.mono fun _ hm => holderOnWith_iff_norm_sub_le.1 hm x hx y hy)

omit [ProperSpace E] in
/-- A `C²` function from its first and second derivatives on an open set. -/
theorem contDiffOn_two_of_hasFDerivAt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : E → G} {g₁ : E → E →L[ℝ] G} {g₂ : E → E →L[ℝ] E →L[ℝ] G} (hΩ : IsOpen Ω)
    (h₁ : ∀ x ∈ Ω, HasFDerivAt u (g₁ x) x) (h₂ : ∀ x ∈ Ω, HasFDerivAt g₁ (g₂ x) x)
    (hc : ContinuousOn g₂ Ω) :
    ContDiffOn ℝ 2 u Ω ∧ EqOn (fderiv ℝ u) g₁ Ω ∧ EqOn (fderiv ℝ (fderiv ℝ u)) g₂ Ω := by
  have he₁ : EqOn (fderiv ℝ u) g₁ Ω := fun x hx => (h₁ x hx).fderiv
  have hd₂ : ∀ x ∈ Ω, HasFDerivAt (fderiv ℝ u) (g₂ x) x := fun x hx =>
    (h₂ x hx).congr_of_eventuallyEq (he₁.eventuallyEq_of_mem (hΩ.mem_nhds hx))
  have he₂ : EqOn (fderiv ℝ (fderiv ℝ u)) g₂ Ω := fun x hx => (hd₂ x hx).fderiv
  refine ⟨?_, he₁, he₂⟩
  have h3 : ContDiffOn ℝ (0 + 1) (fderiv ℝ u) Ω :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hΩ).2
      ⟨fun x hx => (hd₂ x hx).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.2 (hc.congr he₂)⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl]
  exact (contDiffOn_succ_iff_fderiv_of_isOpen hΩ).2
    ⟨fun x hx => (h₁ x hx).differentiableAt.differentiableWithinAt, by simp, by simpa using h3⟩

omit [l.NeBot] in
private theorem uniformCauchySeqOn_of_norm_sub_lt {X G : Type*} [NormedAddCommGroup G]
    {f : ι → X → G} {s : Set X}
    (h : ∀ η > 0, ∀ᶠ p in l ×ˢ l, ∀ z ∈ s, ‖f p.1 z - f p.2 z‖ < η) : UniformCauchySeqOn f l s := by
  intro V hV
  obtain ⟨η, hη, hηV⟩ := Metric.mem_uniformity_dist.1 hV
  filter_upwards [h η hη] with p hp z hz
  exact hηV (by rw [dist_eq_norm]; exact hp z hz)

/-- Local uniform Cauchy sequences converge locally uniformly. -/
private theorem exists_tendstoLocallyUniformlyOn {X G : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup G] [CompleteSpace G] {f : ι → X → G} {s : Set X}
    (hf : ∀ x ∈ s, ∃ ρ > 0, ball x ρ ⊆ s ∧ UniformCauchySeqOn f l (ball x ρ)) :
    ∃ g : X → G, TendstoLocallyUniformlyOn f g l s := by
  have h1 : ∀ x ∈ s, ∃ y, Tendsto (fun m => f m x) l (𝓝 y) := fun x hx => by
    obtain ⟨ρ, hρ, -, h2⟩ := hf x hx
    exact cauchy_map_iff_exists_tendsto.1 (h2.cauchy_map (mem_ball_self hρ))
  choose! g hg using h1
  refine ⟨g, fun V hV x hx => ?_⟩
  obtain ⟨ρ, hρ, h2, h3⟩ := hf x hx
  exact ⟨ball x ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hρ),
    h3.tendstoUniformlyOn_of_tendsto (fun z hz => hg z (h2 hz)) V hV⟩

/-- **Limits.** The functions `v m` are `C²` in the open set `Ω` and converge locally uniformly to
`u`; every point of `Ω` has a ball on which the second derivatives of all `v m` have a common Hölder
constant. Then `u` is `C²` in `Ω`, and the first and second derivatives converge locally uniformly
to those of `u`. -/
theorem contDiffOn_two_of_tendstoLocallyUniformlyOn (hΩ : IsOpen Ω) (hα : 0 < α)
    (hv : ∀ᶠ m in l, ContDiffOn ℝ 2 (v m) Ω) (hlim : TendstoLocallyUniformlyOn v u l Ω)
    (hH : ∀ x ∈ Ω, ∃ δ > 0, ∃ M : ℝ≥0,
      ∀ᶠ m in l, HolderOnWith M α (fderiv ℝ (fderiv ℝ (v m))) (ball x δ)) :
    ContDiffOn ℝ 2 u Ω ∧
      TendstoLocallyUniformlyOn (fun m => fderiv ℝ (v m)) (fderiv ℝ u) l Ω ∧
      TendstoLocallyUniformlyOn (fun m => fderiv ℝ (fderiv ℝ (v m))) (fderiv ℝ (fderiv ℝ u)) l
        Ω := by
  have hα0 : (0 : ℝ) < α := hα
  -- the derivatives are uniform Cauchy sequences on small balls
  have hC : ∀ x ∈ Ω, ∃ ρ > 0, ball x ρ ⊆ Ω ∧
      UniformCauchySeqOn (fun m => fderiv ℝ (v m)) l (ball x ρ) ∧
      UniformCauchySeqOn (fun m => fderiv ℝ (fderiv ℝ (v m))) l (ball x ρ) := by
    intro x hx
    obtain ⟨δ₀, hδ₀, M, hM⟩ := hH x hx
    obtain ⟨δ₁, hδ₁, hδ₁Ω⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx)
    set δ := min δ₀ δ₁ with hδ
    have hδ0 : 0 < δ := lt_min hδ₀ hδ₁
    have hsub₀ : ball x δ ⊆ ball x δ₀ := ball_subset_ball (min_le_left _ _)
    have hsub₁ : closedBall x δ ⊆ Ω :=
      (closedBall_subset_closedBall (min_le_right _ _)).trans hδ₁Ω
    have hunif : TendstoUniformlyOn v u l (closedBall x δ) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall x δ)).1
        (hlim.mono hsub₁)
    have hcauchy := hunif.uniformCauchySeqOn
    -- the interpolation inequality for a difference
    have hint : ∀ μ, 0 < μ → μ ≤ δ / 2 → ∀ ε > 0, ∀ᶠ p in l ×ˢ l, ∀ z ∈ ball x (δ / 2),
        ‖fderiv ℝ (v p.1) z - fderiv ℝ (v p.2) z‖ ≤ ε / μ + 2 * M * μ ^ (1 + (α : ℝ)) ∧
        ‖fderiv ℝ (fderiv ℝ (v p.1)) z - fderiv ℝ (fderiv ℝ (v p.2)) z‖ ≤
          4 * ε / μ ^ 2 + 2 * M * μ ^ (α : ℝ) := by
      intro μ hμ hμδ ε hε
      filter_upwards [hcauchy _ (dist_mem_uniformity hε), hv.prod_mk hv, hM.prod_mk hM]
        with p hp hvp hMp z hz
      have hzsub : ball z μ ⊆ ball x δ := fun w hw => by
        have h1 := dist_triangle w z x
        rw [mem_ball] at hz hw ⊢
        linarith
      have hzΩ : ball z μ ⊆ Ω := hzsub.trans (ball_subset_closedBall.trans hsub₁)
      have hz0 : z ∈ ball z μ := mem_ball_self hμ
      have h1 : ∀ w ∈ ball z μ, ContDiffAt ℝ 2 (v p.1) w ∧ ContDiffAt ℝ 2 (v p.2) w := fun w hw =>
        ⟨hvp.1.contDiffAt (hΩ.mem_nhds (hzΩ hw)), hvp.2.contDiffAt (hΩ.mem_nhds (hzΩ hw))⟩
      have h2 : ContDiffOn ℝ 2 (fun w => v p.1 w - v p.2 w) (ball z μ) := fun w hw =>
        ((h1 w hw).1.sub (h1 w hw).2).contDiffWithinAt
      have h3 : ∀ w ∈ ball z μ, |v p.1 w - v p.2 w| ≤ ε := fun w hw => by
        have := hp w (ball_subset_closedBall (hzsub hw))
        rw [← Real.dist_eq]
        exact le_of_lt this
      have h4 : ∀ w ∈ ball z μ, fderiv ℝ (fderiv ℝ fun w => v p.1 w - v p.2 w) w =
          fderiv ℝ (fderiv ℝ (v p.1)) w - fderiv ℝ (fderiv ℝ (v p.2)) w := fun w hw =>
        (h1 w hw).1.fderiv_fderiv_sub (h1 w hw).2
      have h5 : ∀ w ∈ ball z μ, ‖fderiv ℝ (fderiv ℝ fun w => v p.1 w - v p.2 w) w -
          fderiv ℝ (fderiv ℝ fun w => v p.1 w - v p.2 w) z‖ ≤ 2 * M * ‖w - z‖ ^ (α : ℝ) := by
        intro w hw
        rw [h4 w hw, h4 z hz0]
        have h6 := holderOnWith_iff_norm_sub_le.1 hMp.1 w (hsub₀ (hzsub hw)) z
          (hsub₀ (hzsub hz0))
        have h7 := holderOnWith_iff_norm_sub_le.1 hMp.2 w (hsub₀ (hzsub hw)) z
          (hsub₀ (hzsub hz0))
        rw [dist_eq_norm] at h6 h7
        rw [sub_sub_sub_comm]
        have h8 := norm_sub_le (fderiv ℝ (fderiv ℝ (v p.1)) w - fderiv ℝ (fderiv ℝ (v p.1)) z)
          (fderiv ℝ (fderiv ℝ (v p.2)) w - fderiv ℝ (fderiv ℝ (v p.2)) z)
        linarith
      have h6 : fderiv ℝ (fun w => v p.1 w - v p.2 w) z =
          fderiv ℝ (v p.1) z - fderiv ℝ (v p.2) z :=
        fderiv_fun_sub ((h1 z hz0).1.differentiableAt (by simp))
          ((h1 z hz0).2.differentiableAt (by simp))
      constructor
      · rw [← h6]
        exact norm_fderiv_le_interp hμ (by positivity) hα0.le h2 h3 h5
      · rw [← h4 z hz0]
        exact norm_fderiv_fderiv_le_interp hμ (by positivity) hα0.le h2 h3 h5
    -- for a given `η` choose first `μ`, then `ε`
    have hchoose : ∀ η > 0, ∃ μ, 0 < μ ∧ μ ≤ δ / 2 ∧ ∃ ε > 0,
        ε / μ + 2 * M * μ ^ (1 + (α : ℝ)) < η ∧
        4 * ε / μ ^ 2 + 2 * M * μ ^ (α : ℝ) < η := by
      intro η hη
      have h1 : ∀ β : ℝ, 0 < β → ∀ᶠ μ : ℝ in 𝓝[>] 0, 2 * (M : ℝ) * μ ^ β < η := fun β hβ => by
        have h2 : ContinuousAt (fun μ : ℝ => 2 * (M : ℝ) * μ ^ β) 0 :=
          continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hβ.le))
        have h3 := h2.tendsto
        simp only [Real.zero_rpow hβ.ne', mul_zero] at h3
        exact (h3.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hη)
      have h4 : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ∈ Ioo 0 (δ / 2) := Ioo_mem_nhdsGT (by positivity)
      obtain ⟨μ, h5, h6, h7⟩ := (h4.and ((h1 (1 + α) (by positivity)).and (h1 α hα0))).exists
      refine ⟨μ, h5.1, h5.2.le, ?_⟩
      have h8 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε / μ + 2 * M * μ ^ (1 + (α : ℝ)) < η ∧
          4 * ε / μ ^ 2 + 2 * M * μ ^ (α : ℝ) < η := by
        have h9 : ContinuousAt (fun ε : ℝ => ε / μ + 2 * M * μ ^ (1 + (α : ℝ))) 0 := by fun_prop
        have h10 : ContinuousAt (fun ε : ℝ => 4 * ε / μ ^ 2 + 2 * M * μ ^ (α : ℝ)) 0 := by
          fun_prop
        have h11 := h9.tendsto
        have h12 := h10.tendsto
        simp only [mul_zero, zero_div, zero_add] at h11 h12
        exact ((h11.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h6)).and
          ((h12.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h7))
      have h9 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
      obtain ⟨ε, h9, h10⟩ := (h9.and h8).exists
      exact ⟨ε, h9, h10⟩
    refine ⟨δ / 2, by positivity, fun z hz => hsub₁ (ball_subset_closedBall
      (ball_subset_ball (by linarith) hz)), ?_, ?_⟩
    · refine uniformCauchySeqOn_of_norm_sub_lt fun η hη => ?_
      obtain ⟨μ, hμ, hμδ, ε, hε, h1, -⟩ := hchoose η hη
      filter_upwards [hint μ hμ hμδ ε hε] with p hp z hz using (hp z hz).1.trans_lt h1
    · refine uniformCauchySeqOn_of_norm_sub_lt (G := E →L[ℝ] E →L[ℝ] ℝ) fun η hη => ?_
      obtain ⟨μ, hμ, hμδ, ε, hε, -, h2⟩ := hchoose η hη
      filter_upwards [hint μ hμ hμδ ε hε] with p hp z hz using (hp z hz).2.trans_lt h2
  obtain ⟨g₁, hg₁⟩ := exists_tendstoLocallyUniformlyOn fun x hx =>
    let ⟨ρ, h1, h2, h3, _⟩ := hC x hx
    ⟨ρ, h1, h2, h3⟩
  obtain ⟨g₂, hg₂⟩ := exists_tendstoLocallyUniformlyOn (G := E →L[ℝ] E →L[ℝ] ℝ)
    (f := fun m => fderiv ℝ (fderiv ℝ (v m))) (l := l) fun x hx =>
    let ⟨ρ, h1, h2, _, h4⟩ := hC x hx
    ⟨ρ, h1, h2, h4⟩
  have hev : ∀ x ∈ Ω, ∀ᶠ p : ι × E in l ×ˢ 𝓝 x, ContDiffAt ℝ 2 (v p.1) p.2 := fun x hx =>
    (hv.prod_mk (hΩ.eventually_mem hx)).mono fun p hp => hp.1.contDiffAt (hΩ.mem_nhds hp.2)
  have hfilter : ∀ {G : Type _} [NormedAddCommGroup G] {f : ι → E → G} {g : E → G},
      TendstoLocallyUniformlyOn f g l Ω → ∀ x ∈ Ω, TendstoUniformlyOnFilter f g l (𝓝 x) :=
    fun hf x hx => by
      have := tendstoLocallyUniformlyOn_iff_filter.1 hf x hx
      rwa [hΩ.nhdsWithin_eq hx] at this
  have hd₁ : ∀ x ∈ Ω, HasFDerivAt u (g₁ x) x := fun x hx =>
    hasFDerivAt_of_tendstoUniformlyOnFilter (hfilter hg₁ x hx)
      ((hev x hx).mono fun p hp => (hp.differentiableAt (by simp)).hasFDerivAt)
      ((hΩ.eventually_mem hx).mono fun y hy => hlim.tendsto_at hy)
  have hd₂ : ∀ x ∈ Ω, HasFDerivAt g₁ (g₂ x) x := fun x hx =>
    hasFDerivAt_of_tendstoUniformlyOnFilter (hfilter hg₂ x hx)
      ((hev x hx).mono fun p hp => hp.differentiableAt_fderiv.hasFDerivAt)
      ((hΩ.eventually_mem hx).mono fun y hy => hg₁.tendsto_at hy)
  have hcont : ContinuousOn g₂ Ω := by
    refine hg₂.continuousOn (hv.mono fun m hm x hx => ?_).frequently
    exact (((hm.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨h1, h2, h3⟩ := contDiffOn_two_of_hasFDerivAt hΩ hd₁ hd₂ hcont
  exact ⟨h1, hg₁.congr_right h2.symm, hg₂.congr_right h3.symm⟩

/-- The common Hölder constants are needed: `cos (m x) / m` tends to `0` uniformly, but the second
derivatives at `0` are `-m`. Here is a case where the conditions hold: `(1 + 1 / (m + 1)) x ^ 2` on
the line; the second derivatives tend to `2`, the second derivative of the limit. -/
example : Tendsto (fun m : ℕ =>
    fderiv ℝ (fderiv ℝ fun x : ℝ => (1 + 1 / ((m : ℝ) + 1)) * x ^ 2) 0 1 1) atTop (𝓝 2) := by
  have h1 : ∀ c x : ℝ, fderiv ℝ (fderiv ℝ fun x : ℝ => c * x ^ 2) x =
      (2 * c) • (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ) := by
    intro c x
    have h2 : (fderiv ℝ fun x : ℝ => c * x ^ 2) =
        fun x => (2 * c * x) • ContinuousLinearMap.id ℝ ℝ := by
      funext x
      rw [(((hasDerivAt_pow 2 x).const_mul c).hasFDerivAt).fderiv]
      ext
      simp
      ring
    have h3 : HasDerivAt (fun x : ℝ => 2 * c * x) (2 * c) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * c)
    rw [h2, (h3.smul_const (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt.fderiv]
    ext
    simp
  have hc : Tendsto (fun m : ℕ => 1 + 1 / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat (a := (1 : ℝ))
  have hlim : TendstoLocallyUniformlyOn (fun (m : ℕ) (x : ℝ) => (1 + 1 / ((m : ℝ) + 1)) * x ^ 2)
      (fun x => x ^ 2) atTop univ := by
    refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x _ =>
      ⟨ball x 1, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x one_pos), ?_⟩
    have h2 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1) * (|x| + 1) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ((|x| + 1) ^ 2)
    filter_upwards [h2.eventually (gt_mem_nhds hε)] with m hm y hy
    have h3 : |y| ≤ |x| + 1 := by
      have h4 : |y - x| < 1 := hy
      linarith [abs_sub_abs_le_abs_sub y x]
    have h5 : y ^ 2 ≤ (|x| + 1) ^ 2 := by
      rw [← sq_abs y]
      gcongr
    refine lt_of_le_of_lt ?_ hm
    rw [Real.dist_eq, show y ^ 2 - (1 + 1 / ((m : ℝ) + 1)) * y ^ 2 = -(1 / ((m : ℝ) + 1) * y ^ 2) by
      ring, abs_neg, abs_of_nonneg (by positivity)]
    gcongr
  obtain ⟨-, -, h3⟩ := contDiffOn_two_of_tendstoLocallyUniformlyOn (α := 1) isOpen_univ one_pos
    (Eventually.of_forall fun m => (contDiff_const.mul (contDiff_id.pow 2)).contDiffOn) hlim
    fun x _ => ⟨1, one_pos, 0, Eventually.of_forall fun m =>
      holderOnWith_iff_norm_sub_le.2 fun y _ z _ =>
        (congrArg norm (sub_eq_zero.2 ((h1 _ y).trans (h1 _ z).symm))).le.trans (by simp)⟩
  have h4 := h3.tendsto_at (mem_univ 0)
  have h5 : fderiv ℝ (fderiv ℝ fun x : ℝ => x ^ 2) 0 1 1 = 2 := by
    have := h1 1 0
    simp only [one_mul] at this
    rw [this]
    simp
  rw [← h5]
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto _).comp
    (((ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ)).continuous.tendsto _).comp h4)

end Limits
