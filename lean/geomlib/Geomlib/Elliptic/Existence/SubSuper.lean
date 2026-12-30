/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.Absorption
import Geomlib.Elliptic.Existence.Regularity
import Mathlib.Topology.UniformSpace.Dini

/-!
# Sub- and supersolutions

The Dirichlet problem for a nonlinear equation `L u = g (x, u)` in a bounded open set `Ω`, where `L`
is a linear elliptic operator of second order with `c ≤ 0`. A subsolution `v` satisfies
`L v ≥ g (x, v)`, a supersolution `w` satisfies `L w ≤ g (x, w)`.

## Main results

* `SecondOrderOp.exists_isDirichletSolution_between`: if `v ≤ w` are a sub- and a supersolution,
  then there is a solution between them. It is not assumed that `g` is monotone in `u`. The
  hypothesis `v ≤ w` cannot be omitted: see the last example.
* `SecondOrderOp.le_of_monotoneOn`, `SecondOrderOp.IsLocallyElliptic.le_of_monotoneOn`: if `g` does
  not decrease in `u`, then a subsolution is not larger than a supersolution as soon as this holds
  on the frontier. In this case the hypothesis `v ≤ w` follows from the boundary values.
* `SecondOrderOp.IsDirichletSolution.eqOn_of_monotoneOn`: uniqueness, if `g` does not decrease
  in `u`.
* `SecondOrderOp.exists_norm_fderiv_le_of_iteration`: the gradient bound that is used in the proof.

## Method

The function `r ↦ g (x, r) - K r` does not increase if `K` is a Lipschitz constant of `g x`. Let
`u 0 = w`, and let `u (j + 1)` be the solution of `(L - K) u (j + 1) = g (x, u j) - K u j` with the
given boundary values. By the maximum principle this sequence decreases and stays above `v`.

For the limit one needs a bound of the gradients of all `u j` on smaller balls. Let `X t` be the
largest gradient of `u 0, …, u J` in the ball of radius `t`. The functions are bounded, so that the
Hölder constant of `u j` for the exponent `α` is at most a multiple of `X t ^ α`. The Schauder
estimate for `u (j + 1)` then gives `X s ≤ C (t - s) ^ (-p) (1 + X t ^ α)` for `s < t`. As `α < 1`,
the lemma `exists_const_of_le_mul_add_rpow` gives a bound of `X s` that does not depend on `J`.

At the frontier `SecondOrderOp.boundary_modulus` gives a common modulus of continuity.
-/

open Set Filter Metric HolderSpace
open scoped Topology NNReal

namespace SecondOrderOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : SecondOrderOp E}
  {lam : ℝ} {Lam α : ℝ≥0} {Ω : Set E}

/-! ### A gradient bound for the iteration -/

section GradientBound

/-- Young's inequality for the power `X ^ α`, in the form that is used here. -/
private theorem mul_rpow_le_half_add {a X α : ℝ} (ha : 0 ≤ a) (hX : 0 ≤ X) (hα : 0 ≤ α)
    (hα' : α < 1) : a * X ^ α ≤ X / 2 + (2 * a) ^ (1 / (1 - α)) := by
  have h1 : 0 < 1 - α := sub_pos.2 hα'
  set Y := (2 * a) ^ (1 / (1 - α)) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (by positivity) _
  have h2 : Y ^ (1 - α) = 2 * a := by
    rw [hY, ← Real.rpow_mul (by positivity), one_div_mul_cancel h1.ne', Real.rpow_one]
  have h3 : ∀ Z : ℝ, 0 ≤ Z → Z ^ (1 - α) * Z ^ α = Z := fun Z hZ => by
    rw [← Real.rpow_add' hZ (by simp)]; simp
  rcases le_total X Y with h | h
  · have h4 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX h hα) ha
    have h5 := h3 Y hY0
    rw [h2] at h5
    linarith
  · have h4 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hY0 h h1.le) (Real.rpow_nonneg hX α)
    rw [h2, h3 X hX] at h4
    linarith

/-- Interpolation between a bound and a Lipschitz bound. -/
private theorem le_rpow_mul_of_le_of_le {d X S t α : ℝ} (hd : 0 ≤ d) (hX : 0 ≤ X) (ht : 0 ≤ t)
    (hα : 0 ≤ α) (hα' : α < 1) (h1 : d ≤ X * t) (h2 : d ≤ S) :
    d ≤ X ^ α * S ^ (1 - α) * t ^ α := by
  rcases hd.eq_or_lt with rfl | hd0
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hX _) (Real.rpow_nonneg h2 _))
      (Real.rpow_nonneg ht _)
  · calc d = d ^ α * d ^ (1 - α) := by rw [← Real.rpow_add hd0]; simp
      _ ≤ (X * t) ^ α * S ^ (1 - α) := mul_le_mul (Real.rpow_le_rpow hd h1 hα)
          (Real.rpow_le_rpow hd h2 (sub_pos.2 hα').le) (Real.rpow_nonneg hd _)
          (Real.rpow_nonneg (mul_nonneg hX ht) _)
      _ = X ^ α * S ^ (1 - α) * t ^ α := by rw [Real.mul_rpow hX ht]; ring

variable [FiniteDimensional ℝ E]

/-- **A gradient bound for the iteration.** The functions `u j` are of class `C²` in a ball about
`x₀`, with a common bound, and `L (u (j + 1))` is bounded and has a modulus of continuity that is
controlled by the one of `u j`. Then the gradients of all `u j` have a common bound in a smaller
ball. -/
theorem exists_norm_fderiv_le_of_iteration (hl : 0 < lam) (hα : 0 < α) (hα' : α < 1) {x₀ : E}
    {δ : ℝ} (hδ : 0 < δ) (hL : L.IsHolderElliptic lam Lam α (ball x₀ δ)) {m N : ℝ≥0}
    {u : ℕ → E → ℝ} (hu : ∀ j, ContDiffOn ℝ 2 (u j) (ball x₀ δ))
    (hum : ∀ j, ∀ x ∈ ball x₀ δ, |u j x| ≤ m) (hb : ∀ j, ∀ x ∈ ball x₀ δ, |L.app (u (j + 1)) x| ≤ N)
    (hH : ∀ j, ∀ x ∈ ball x₀ δ, ∀ y ∈ ball x₀ δ, |L.app (u (j + 1)) x - L.app (u (j + 1)) y| ≤
      N * (dist x y ^ (α : ℝ) + |u j x - u j y|)) :
    ∃ r > 0, r ≤ δ ∧ ∃ D : ℝ≥0, ∀ j, ∀ x ∈ ball x₀ r, ‖fderiv ℝ (u j) x‖ ≤ D := by
  obtain ⟨C, hC⟩ := exists_schauder_interior E hl Lam hα hα'
  set p : ℝ := (2 + α) / (1 - α) with hp
  have hα1 : (0 : ℝ) < 1 - α := sub_pos.2 (by exact_mod_cast hα')
  have hp0 : 0 ≤ p := by positivity
  have hp2 : (2 + α : ℝ) ≤ p := by
    rw [hp, le_div_iff₀ hα1]
    nlinarith [α.coe_nonneg]
  obtain ⟨C₁, hC₁⟩ := exists_const_of_le_mul_add_rpow (θ := 1 / 2) (p := p) (by norm_num)
    (by norm_num) hp0
  set δ₁ := min δ 1 with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ one_pos
  set r₀ := δ₁ / 4 with hr₀
  set r₁ := δ₁ / 2 with hr₁
  have hr₁δ : closedBall x₀ r₁ ⊆ ball x₀ δ :=
    closedBall_subset_ball (by linarith [min_le_left δ 1])
  -- each gradient is bounded
  have hM : ∀ j, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBall x₀ r₁, ‖fderiv ℝ (u j) x‖ ≤ M := fun j => by
    have h1 : ContinuousOn (fderiv ℝ (u j)) (closedBall x₀ r₁) :=
      ((hu j).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hr₁δ
    obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ r₁).exists_bound_of_continuousOn h1
    exact ⟨M, (norm_nonneg _).trans (hM x₀ (mem_closedBall_self (by positivity))), hM⟩
  choose M hM0 hM using hM
  set b : ℝ := (2 * (C * N * (2 * m) ^ (1 - α : ℝ))) ^ (1 / (1 - α) : ℝ) with hbdef
  have hb0 : 0 ≤ b := Real.rpow_nonneg (by positivity) _
  set a : ℝ := b + C * (m + N) with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨r₀, by positivity, by linarith [min_le_left δ 1],
    (C₁ * (a * (r₁ - r₀) ^ (-p) + M 0)).toNNReal, fun j x hx =>
      le_trans ?_ (Real.le_coe_toNNReal _)⟩
  -- the supremum of the gradients of the first functions
  set S : ℝ → Set ℝ := fun s => (fun q : ℕ × E => ‖fderiv ℝ (u q.1) q.2‖) '' (Iic j ×ˢ ball x₀ s)
    with hS
  have hSb : ∀ s ≤ r₁, ∀ y ∈ S s, y ≤ ∑ i ∈ Finset.range (j + 1), M i := by
    rintro s hs _ ⟨⟨i, z⟩, ⟨hi, hz⟩, rfl⟩
    exact (hM i z (ball_subset_closedBall (ball_subset_ball hs hz))).trans
      (Finset.single_le_sum (fun i _ => hM0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  have hle : ∀ s ≤ r₁, ∀ i ≤ j, ∀ z ∈ ball x₀ s, ‖fderiv ℝ (u i) z‖ ≤ sSup (S s) :=
    fun s hs i hi z hz => le_csSup ⟨_, hSb s hs⟩ ⟨(i, z), ⟨hi, hz⟩, rfl⟩
  have hSne : ∀ s, 0 < s → (S s).Nonempty := fun s hs =>
    ⟨_, (0, x₀), ⟨Nat.zero_le j, mem_ball_self hs⟩, rfl⟩
  have key := hC₁ (fun s => sSup (S s)) r₀ r₁ a (M 0) (∑ i ∈ Finset.range (j + 1), M i)
    (by linarith) ha0 (hM0 0) (fun s hs => csSup_le (hSne s (by linarith [hs.1])) (hSb s hs.2)) ?_
  · exact (hle r₀ (by linarith) j le_rfl x hx).trans key
  intro s hs t ht hst
  have hs0 : 0 < s := by linarith [hs.1]
  set X := sSup (S t) with hX
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hle t ht.2 0 (Nat.zero_le j) x₀
    (mem_ball_self (hs0.trans hst)))
  set ρ : ℝ≥0 := ⟨t - s, (sub_pos.2 hst).le⟩ with hρ
  have hρ0 : 0 < ρ := sub_pos.2 hst
  have hρ1 : (ρ : ℝ) ≤ 1 := by
    change t - s ≤ 1
    linarith [ht.2, min_le_right δ 1]
  have hρ' : 0 ≤ (ρ : ℝ) ^ (-p) := Real.rpow_nonneg ρ.coe_nonneg _
  refine csSup_le (hSne s hs0) ?_
  rintro _ ⟨⟨i, z⟩, ⟨hi, hz⟩, rfl⟩
  rcases i with _ | k
  · have h1 := hM 0 z (ball_subset_closedBall (ball_subset_ball (hst.le.trans ht.2) hz))
    have h2 : 0 ≤ a * (t - s) ^ (-p) := mul_nonneg ha0 hρ'
    simp only
    linarith
  -- the Schauder estimate in the ball of radius `t - s` about `z`
  have hzt : ball z ρ ⊆ ball x₀ t := ball_subset_ball' (by
    change t - s + dist z x₀ ≤ t
    linarith [mem_ball.1 hz])
  have htδ : ball x₀ t ⊆ ball x₀ δ :=
    (ball_subset_ball ht.2).trans (ball_subset_closedBall.trans hr₁δ)
  set N' : ℝ≥0 := N * (1 + ⟨X, hX0⟩ ^ (α : ℝ) * (2 * m) ^ (1 - α : ℝ)) with hN'
  have hN'c : (N' : ℝ) = N * (1 + X ^ (α : ℝ) * (2 * m) ^ (1 - α : ℝ)) := by
    rw [hN']
    push_cast
    rfl
  have h1 := (hC L z ρ m N' (u (k + 1)) hρ0 (by exact_mod_cast hρ1)
    (hL.mono (hzt.trans htδ)) ((hu _).mono (hzt.trans htδ))
    (fun y hy => hum _ y (htδ (hzt hy))) (fun y hy => ?_) ?_).1 z (mem_ball_self (by positivity))
  · have h2 : (ρ : ℝ) ^ (-(2 + α : ℝ)) ≤ (ρ : ℝ) ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (neg_le_neg hp2)
    have h3 := mul_rpow_le_half_add
      (a := C * (ρ : ℝ) ^ (-(2 + α : ℝ)) * (N * (2 * m) ^ (1 - α : ℝ))) (by positivity) hX0
      α.coe_nonneg (by exact_mod_cast hα')
    have h4 : (2 * (C * (ρ : ℝ) ^ (-(2 + α : ℝ)) * (N * (2 * m) ^ (1 - α : ℝ)))) ^
        (1 / (1 - α) : ℝ) = b * (ρ : ℝ) ^ (-p) := by
      rw [show 2 * (C * (ρ : ℝ) ^ (-(2 + α : ℝ)) * (N * (2 * m) ^ (1 - α : ℝ))) =
        2 * (C * N * (2 * m) ^ (1 - α : ℝ)) * (ρ : ℝ) ^ (-(2 + α : ℝ)) by ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ρ.coe_nonneg]
      congr 2
      rw [hp]
      ring
    rw [h4] at h3
    have h5 : (C : ℝ) * (ρ : ℝ) ^ (-(2 + α : ℝ)) * (m + N) ≤ C * (m + N) * (ρ : ℝ) ^ (-p) := by
      rw [mul_right_comm]
      gcongr
    refine h1.trans ?_
    rw [hN'c]
    change _ ≤ 1 / 2 * X + a * (ρ : ℝ) ^ (-p) + M 0
    have h6 : (C : ℝ) * (ρ : ℝ) ^ (-(2 + α : ℝ)) *
        (m + N * (1 + X ^ (α : ℝ) * (2 * m) ^ (1 - α : ℝ))) =
        C * (ρ : ℝ) ^ (-(2 + α : ℝ)) * (m + N) +
          C * (ρ : ℝ) ^ (-(2 + α : ℝ)) * (N * (2 * m) ^ (1 - α : ℝ)) * X ^ (α : ℝ) := by ring
    rw [h6, ha, add_mul]
    linarith [hM0 0]
  · refine (hb k y (htδ (hzt hy))).trans ?_
    rw [hN'c]
    exact le_mul_of_one_le_right N.coe_nonneg (le_add_of_nonneg_right (by positivity))
  · refine holderOnWith_iff_norm_sub_le.2 fun y hy w hw => ?_
    refine (hH k y (htδ (hzt hy)) w (htδ (hzt hw))).trans ?_
    have h2 : |u k y - u k w| ≤ X * dist y w := by
      have h3 := (convex_ball x₀ t).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun q hq => (((hu k).differentiableOn two_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (htδ hq)))) (fun q hq => hle t ht.2 k (by
            have : k + 1 ≤ j := hi
            omega) q hq) (hzt hw) (hzt hy)
      rwa [Real.norm_eq_abs, ← dist_eq_norm] at h3
    have h3 : |u k y - u k w| ≤ 2 * m := by
      refine (abs_sub _ _).trans ?_
      linarith [hum k y (htδ (hzt hy)), hum k w (htδ (hzt hw))]
    have h4 := le_rpow_mul_of_le_of_le (abs_nonneg _) hX0 dist_nonneg α.coe_nonneg
      (by exact_mod_cast hα') h2 h3
    rw [hN'c]
    calc (N : ℝ) * (dist y w ^ (α : ℝ) + |u k y - u k w|)
        ≤ N * (dist y w ^ (α : ℝ) + X ^ (α : ℝ) * (2 * m) ^ (1 - α : ℝ) * dist y w ^ (α : ℝ)) := by
          gcongr
      _ = N * (1 + X ^ (α : ℝ) * (2 * m) ^ (1 - α : ℝ)) * dist y w ^ (α : ℝ) := by ring

end GradientBound

/-! ### Comparison for nonlinear equations -/

section Comparison

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- **Comparison.** If `g x r` does not decrease in `r` and `c ≤ 0`, then a subsolution of
`L u = g (x, u)` is not larger than a supersolution if this is so on the frontier. The two functions
have values in a set `I` on which `g x` is monotone. -/
theorem le_of_monotoneOn (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hl : 0 < lam)
    (ha : ∀ x ∈ Ω, EllipticFunctional lam (L.a x)) (hb : ∀ x ∈ Ω, ‖L.b x‖ ≤ Lam)
    (hc : ∀ x ∈ Ω, L.c x ≤ 0) {g : E → ℝ → ℝ} {I : Set ℝ} (hg : ∀ x ∈ Ω, MonotoneOn (g x) I)
    {v w : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω) (hvc : ContinuousOn v (closure Ω))
    (hw : ContDiffOn ℝ 2 w Ω) (hwc : ContinuousOn w (closure Ω)) (hvI : ∀ x ∈ Ω, v x ∈ I)
    (hwI : ∀ x ∈ Ω, w x ∈ I) (hLv : ∀ x ∈ Ω, g x (v x) ≤ L.app v x)
    (hLw : ∀ x ∈ Ω, L.app w x ≤ g x (w x)) (hvw : ∀ x ∈ frontier Ω, v x ≤ w x) :
    ∀ x ∈ closure Ω, v x ≤ w x := fun x hx => by
  refine sub_nonpos.1 (L.nonpos_of_frontier (u := fun x => v x - w x) hΩ hbd hl ha hb hc
    (hv.sub hw) (hvc.sub hwc) (fun y hy => sub_nonpos.2 (hvw y hy)) (fun y hy hpos => ?_) x hx)
  rw [L.app_sub (hv.contDiffAt (hΩ.mem_nhds hy)) (hw.contDiffAt (hΩ.mem_nhds hy))]
  have h1 := hg y hy (hwI y hy) (hvI y hy) (sub_pos.1 hpos).le
  linarith [hLv y hy, hLw y hy]

/-- The same comparison for operators that are locally uniformly elliptic, with locally bounded
coefficients. -/
theorem IsLocallyElliptic.le_of_monotoneOn (hE : L.IsLocallyElliptic Ω) (hΩ : IsOpen Ω)
    (hbd : Bornology.IsBounded Ω) (hc : ∀ x ∈ Ω, L.c x ≤ 0) {g : E → ℝ → ℝ} {I : Set ℝ}
    (hg : ∀ x ∈ Ω, MonotoneOn (g x) I) {v w : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (hvc : ContinuousOn v (closure Ω)) (hw : ContDiffOn ℝ 2 w Ω) (hwc : ContinuousOn w (closure Ω))
    (hvI : ∀ x ∈ Ω, v x ∈ I) (hwI : ∀ x ∈ Ω, w x ∈ I) (hLv : ∀ x ∈ Ω, g x (v x) ≤ L.app v x)
    (hLw : ∀ x ∈ Ω, L.app w x ≤ g x (w x)) (hvw : ∀ x ∈ frontier Ω, v x ≤ w x) :
    ∀ x ∈ closure Ω, v x ≤ w x := fun x hx => by
  refine sub_nonpos.1 (hE.nonpos_of_frontier (u := fun x => v x - w x) hΩ hbd hc (hv.sub hw)
    (hvc.sub hwc) (fun y hy => sub_nonpos.2 (hvw y hy)) (fun y hy hpos => ?_) x hx)
  rw [L.app_sub (hv.contDiffAt (hΩ.mem_nhds hy)) (hw.contDiffAt (hΩ.mem_nhds hy))]
  have h1 := hg y hy (hwI y hy) (hvI y hy) (sub_pos.1 hpos).le
  linarith [hLv y hy, hLw y hy]

end Comparison

/-! ### Existence -/

section Existence

omit [InnerProductSpace ℝ E] in
/-- The function `x ↦ g (x, w x)` is Hölder continuous. -/
private theorem abs_comp_sub_le {g : E → ℝ → ℝ} {I : Set ℝ} {s : Set E} {M K : ℝ≥0} {w : E → ℝ}
    (hg : ∀ r ∈ I, HolderOnWith M α (fun y => g y r) s) (hK : ∀ x ∈ s, LipschitzOnWith K (g x) I)
    (hw : ∀ x ∈ s, w x ∈ I) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    |(g x (w x) - K * w x) - (g y (w y) - K * w y)| ≤
      M * dist x y ^ (α : ℝ) + 2 * K * |w x - w y| := by
  have h1 := holderOnWith_iff_norm_sub_le.1 (hg _ (hw x hx)) x hx y hy
  have h2 := (hK y hy).dist_le_mul _ (hw x hx) _ (hw y hy)
  rw [Real.norm_eq_abs] at h1
  rw [Real.dist_eq, Real.dist_eq] at h2
  have h3 : |K * w x - K * w y| = K * |w x - w y| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg K.coe_nonneg]
  rw [show g x (w x) - K * w x - (g y (w y) - K * w y) =
    (g x (w x) - g y (w x)) + (g y (w x) - g y (w y)) - (K * w x - K * w y) by ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) h3.le).trans ?_)
  linarith

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- **Existence between a sub- and a supersolution.** Let `Ω` be a bounded open set with the
exterior ball condition. In `Ω` let `L` be uniformly elliptic with bounded, locally Hölder
continuous coefficients and `c ≤ 0`. The function `g x r` is bounded for `x ∈ Ω` and `|r| ≤ m`,
locally Hölder continuous in `x`, uniformly in `r`, and has the Lipschitz constant `K` in `r`. Let
`v ≤ w` be functions with values in `[-m, m]`, of class `C²` in `Ω` and continuous on `closure Ω`,
with `L v ≥ g (x, v)` and `L w ≤ g (x, w)` in `Ω`. If `φ` is continuous on the frontier and
`v ≤ φ ≤ w` there, then `L u = g (x, u)` has a solution `u` with the boundary values `φ` and with
`v ≤ u ≤ w`. There is no condition on the size of `K`, and `g` need not be monotone in `r`. -/
theorem exists_isDirichletSolution_between (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hext : ExteriorBall Ω) (hU : L.IsUniformlyElliptic lam Lam Ω)
    (hL : L.IsLocallyHolderElliptic α Ω) (hl : 0 < lam) (hα : 0 < α) (hα' : α < 1)
    (hc : ∀ x ∈ Ω, L.c x ≤ 0) {g : E → ℝ → ℝ} {m F : ℝ} {K : ℝ≥0}
    (hgF : ∀ x ∈ Ω, ∀ r ∈ Icc (-m) m, |g x r| ≤ F)
    (hgH : ∀ x ∈ Ω, ∃ δ > 0, ∃ M : ℝ≥0, ∀ r ∈ Icc (-m) m,
      HolderOnWith M α (fun y => g y r) (ball x δ))
    (hgK : ∀ x ∈ Ω, LipschitzOnWith K (g x) (Icc (-m) m)) {v w : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (hvc : ContinuousOn v (closure Ω)) (hw : ContDiffOn ℝ 2 w Ω) (hwc : ContinuousOn w (closure Ω))
    (hvw : ∀ x ∈ closure Ω, v x ≤ w x) (hvm : ∀ x ∈ closure Ω, -m ≤ v x)
    (hwm : ∀ x ∈ closure Ω, w x ≤ m) (hLv : ∀ x ∈ Ω, g x (v x) ≤ L.app v x)
    (hLw : ∀ x ∈ Ω, L.app w x ≤ g x (w x)) {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    (hvφ : ∀ x ∈ frontier Ω, v x ≤ φ x) (hφw : ∀ x ∈ frontier Ω, φ x ≤ w x) :
    ∃ u, L.IsDirichletSolution α Ω (fun x => g x (u x)) φ u ∧
      ∀ x ∈ closure Ω, u x ∈ Icc (v x) (w x) := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨v, ⟨by simp, by simp, fun x hx => absurd hx (notMem_empty x),
      fun x hx => absurd hx (notMem_empty x), by simp⟩, by simp⟩
  have hm : 0 ≤ m := by
    have h1 := hvm z₀ (subset_closure hz₀)
    have h2 := hvw z₀ (subset_closure hz₀)
    have h3 := hwm z₀ (subset_closure hz₀)
    linarith
  have hF : 0 ≤ F := (abs_nonneg _).trans (hgF z₀ hz₀ 0 ⟨neg_nonpos.2 hm, hm⟩)
  -- the operator `A = L - K` and the right sides `G w = g (x, w) - K w`
  set A := L.subZeroth fun _ => (K : ℝ) with hA
  have hle : (Lam : ℝ) ≤ (Lam + K : ℝ≥0) := by
    push_cast
    linarith [K.coe_nonneg]
  have hAU : A.IsUniformlyElliptic lam (Lam + K) Ω :=
    ⟨hU.elliptic, fun x hx => (hU.norm_a_le x hx).trans hle,
      fun x hx => (hU.norm_b_le x hx).trans hle, fun x hx => by
        refine (abs_sub _ _).trans ((add_le_add_left (hU.abs_c_le x hx) _).trans ?_)
        simp⟩
  have hAL : A.IsLocallyHolderElliptic α Ω := fun x hx => by
    obtain ⟨δ, hδ, lam₁, hl₁, Lam₁, h₁⟩ := hL x hx
    exact ⟨δ, hδ, lam₁, hl₁, Lam₁ + K, h₁.subZeroth (fun _ _ => by simp)
      (holderOnWith_iff_norm_sub_le.2 fun y _ z _ => by
        simpa using mul_nonneg K.coe_nonneg (Real.rpow_nonneg dist_nonneg _))⟩
  have hAc : ∀ x ∈ Ω, A.c x ≤ 0 := fun x hx => by
    have := hc x hx
    simp only [hA, subZeroth]
    linarith [K.coe_nonneg]
  set G : (E → ℝ) → E → ℝ := fun f x => g x (f x) - K * f x with hG
  have hI : ∀ {f : E → ℝ}, (∀ x ∈ closure Ω, f x ∈ Icc (v x) (w x)) → ∀ x ∈ closure Ω,
      f x ∈ Icc (-m) m := fun hf x hx =>
    ⟨(hvm x hx).trans (hf x hx).1, (hf x hx).2.trans (hwm x hx)⟩
  have hGF : ∀ {f : E → ℝ}, (∀ x ∈ closure Ω, f x ∈ Icc (v x) (w x)) → ∀ x ∈ Ω,
      |G f x| ≤ F + K * m := fun {f} hf x hx => by
    have h1 := hI hf x (subset_closure hx)
    refine (abs_sub _ _).trans (add_le_add (hgF x hx _ h1) ?_)
    rw [abs_mul, abs_of_nonneg K.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_le.2 h1) K.coe_nonneg
  have hGa : ∀ {f f' : E → ℝ}, (∀ x ∈ closure Ω, f x ∈ Icc (v x) (w x)) →
      (∀ x ∈ closure Ω, f' x ∈ Icc (v x) (w x)) → (∀ x ∈ closure Ω, f x ≤ f' x) → ∀ x ∈ Ω,
      G f' x ≤ G f x := fun {f f'} hf hf' hle x hx => by
    have h1 := (hgK x hx).dist_le_mul _ (hI hf' x (subset_closure hx)) _
      (hI hf x (subset_closure hx))
    have h2 := hle x (subset_closure hx)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h2)] at h1
    have h3 := (le_abs_self _).trans h1
    simp only [hG]
    linarith
  have hcomp : ∀ {p q : E → ℝ}, ContDiffOn ℝ 2 p Ω → ContinuousOn p (closure Ω) →
      ContDiffOn ℝ 2 q Ω → ContinuousOn q (closure Ω) → (∀ x ∈ frontier Ω, p x ≤ q x) →
      (∀ x ∈ Ω, A.app q x ≤ A.app p x) → ∀ x ∈ closure Ω, p x ≤ q x := fun hp hpc hq hqc hf hLpq =>
    A.le_of_app_le hΩ hbd hl hAU.elliptic hAU.norm_b_le hAc hp hpc hq hqc hf hLpq
  have hvS : ∀ x ∈ closure Ω, v x ∈ Icc (v x) (w x) := fun x hx => ⟨le_rfl, hvw x hx⟩
  have hwS : ∀ x ∈ closure Ω, w x ∈ Icc (v x) (w x) := fun x hx => ⟨hvw x hx, le_rfl⟩
  -- one step of the iteration
  have step : ∀ f : E → ℝ, LocallyHolderOn α f Ω ∧ (∀ x ∈ closure Ω, f x ∈ Icc (v x) (w x)) →
      ∃ u, A.IsDirichletSolution α Ω (G f) φ u ∧ LocallyHolderOn α u Ω ∧
        ∀ x ∈ closure Ω, u x ∈ Icc (v x) (w x) := by
    rintro f ⟨hfH, hfS⟩
    have hGH : LocallyHolderOn α (G f) Ω := fun x hx => by
      obtain ⟨δ₁, hδ₁, -, hδ₁Ω, M₁, hM₁, -⟩ := hfH.exists_ball hΩ hx
      obtain ⟨δ₂, hδ₂, M₂, hM₂⟩ := hgH x hx
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, M₂ + 2 * K * M₁, holderOnWith_iff_norm_sub_le.2
        fun y hy z hz => ?_⟩
      have h1 : ball x (min δ₁ δ₂) ⊆ ball x δ₁ := ball_subset_ball (min_le_left _ _)
      refine (abs_comp_sub_le (fun r hr => (hM₂ r hr).mono (ball_subset_ball (min_le_right δ₁ _)))
        (fun y hy => hgK y (hδ₁Ω (h1 hy))) (fun y hy => hI hfS y (subset_closure (hδ₁Ω (h1 hy))))
          hy hz).trans ?_
      have h2 := holderOnWith_iff_norm_sub_le.1 hM₁ y (h1 hy) z (h1 hz)
      rw [Real.norm_eq_abs] at h2
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two K.coe_nonneg)]
    obtain ⟨u, hu⟩ := exists_isDirichletSolution hΩ hbd hext hAU hAL hl hα hα' hAc hGH
      (hGF hfS) hφ
    refine ⟨u, hu, ContDiffOn.locallyHolderOn (hu.contDiffOn.of_le (by norm_num)) hΩ hα'.le,
      fun x hx => ⟨?_, ?_⟩⟩
    · refine hcomp hv hvc hu.contDiffOn hu.continuousOn (fun y hy => ?_) (fun y hy => ?_) x hx
      · rw [hu.eqOn_frontier hy]
        exact hvφ y hy
      · rw [hu.app_eq y hy, hA, subZeroth_app]
        have h1 := hGa hvS hfS (fun z hz => (hfS z hz).1) y hy
        have h2 := hLv y hy
        simp only [hG] at h1 ⊢
        linarith
    · refine hcomp hu.contDiffOn hu.continuousOn hw hwc (fun y hy => ?_) (fun y hy => ?_) x hx
      · rw [hu.eqOn_frontier hy]
        exact hφw y hy
      · rw [hu.app_eq y hy, hA, subZeroth_app]
        have h1 := hGa hfS hwS (fun z hz => (hfS z hz).2) y hy
        have h2 := hLw y hy
        simp only [hG] at h1 ⊢
        linarith
  choose! T hT hTH hTS using step
  set u : ℕ → E → ℝ := fun j => T^[j] w with hu
  have hu0 : u 0 = w := rfl
  have husucc : ∀ j, u (j + 1) = T (u j) := fun j => Function.iterate_succ_apply' T j w
  have huP : ∀ j, LocallyHolderOn α (u j) Ω ∧ ∀ x ∈ closure Ω, u j x ∈ Icc (v x) (w x) := by
    intro j
    induction j with
    | zero => exact ⟨ContDiffOn.locallyHolderOn (hw.of_le (by norm_num)) hΩ hα'.le, hwS⟩
    | succ j ih => rw [husucc]; exact ⟨hTH _ ih, hTS _ ih⟩
  have hsol : ∀ j, A.IsDirichletSolution α Ω (G (u j)) φ (u (j + 1)) := fun j => by
    rw [husucc]; exact hT _ (huP j)
  have huC : ∀ j, ContDiffOn ℝ 2 (u j) Ω := fun j => by
    rcases j with _ | j
    · exact hw
    · exact (hsol j).contDiffOn
  -- the sequence is decreasing
  have hstep : ∀ j, ∀ x ∈ closure Ω, u (j + 1) x ≤ u j x := fun j => by
    induction j with
    | zero => exact fun x hx => ((huP 1).2 x hx).2
    | succ j ih =>
      refine hcomp (hsol (j + 1)).contDiffOn (hsol (j + 1)).continuousOn (hsol j).contDiffOn
        (hsol j).continuousOn (fun y hy => ?_) fun y hy => ?_
      · rw [(hsol (j + 1)).eqOn_frontier hy, (hsol j).eqOn_frontier hy]
      · rw [(hsol (j + 1)).app_eq y hy, (hsol j).app_eq y hy]
        exact hGa (huP (j + 1)).2 (huP j).2 ih y hy
  have hanti : ∀ x ∈ closure Ω, Antitone fun j => u j x := fun x hx =>
    antitone_nat_of_succ_le fun j => hstep j x hx
  -- the limit
  set U : E → ℝ := fun x => ⨅ j, u j x with hU
  have hlim : ∀ x ∈ closure Ω, Tendsto (fun j => u j x) atTop (𝓝 (U x)) := fun x hx =>
    tendsto_atTop_ciInf (hanti x hx) ⟨v x, by rintro _ ⟨j, rfl⟩; exact ((huP j).2 x hx).1⟩
  have hUS : ∀ x ∈ closure Ω, U x ∈ Icc (v x) (w x) := fun x hx =>
    isClosed_Icc.mem_of_tendsto (hlim x hx) (.of_forall fun j => (huP j).2 x hx)
  have hlim' : ∀ x ∈ closure Ω, Tendsto (fun j => u (j + 1) x) atTop (𝓝 (U x)) := fun x hx =>
    (hlim x hx).comp (tendsto_add_atTop_nat 1)
  -- the functions have common Lipschitz constants in the interior
  have hLip : ∀ x ∈ Ω, ∃ r > 0, r ≤ 1 / 2 ∧ ball x r ⊆ Ω ∧ ∃ D M : ℝ≥0,
      (∀ j, HolderOnWith D 1 (u j) (ball x r)) ∧
        ∀ q ∈ Icc (-m) m, HolderOnWith M α (fun y => g y q) (ball x r) := by
    intro x hx
    obtain ⟨δ₀, hδ₀, hδ₀Ω⟩ := Metric.isOpen_iff.1 hΩ x hx
    obtain ⟨δ₃, hδ₃, lam₁, hl₁, Lam₁, hA₁⟩ := hAL x hx
    obtain ⟨δ₂, hδ₂, M, hM⟩ := hgH x hx
    obtain ⟨δ₁, hδ₁, hδ₁Ω, hδ₁₃⟩ : ∃ δ₁ > 0, ball x δ₁ ⊆ Ω ∧ ball x δ₁ ⊆ ball x δ₃ :=
      ⟨min δ₀ δ₃, lt_min hδ₀ hδ₃, (ball_subset_ball (min_le_left _ _)).trans hδ₀Ω,
        ball_subset_ball (min_le_right _ _)⟩
    have hs₁ : ball x (min δ₁ δ₂) ⊆ Ω := (ball_subset_ball (min_le_left _ _)).trans hδ₁Ω
    have hs₂ : ∀ q ∈ Icc (-m) m, HolderOnWith M α (fun y => g y q) (ball x (min δ₁ δ₂)) :=
      fun q hq => (hM q hq).mono (ball_subset_ball (min_le_right _ _))
    have hFK : 0 ≤ F + K * m := add_nonneg hF (mul_nonneg K.coe_nonneg hm)
    set N : ℝ≥0 := ⟨F + K * m, hFK⟩ + (M + 2 * K) with hN
    have hNc : (N : ℝ) = F + K * m + (M + 2 * K) := by
      rw [hN]
      rfl
    have hN₁ : ∀ j, ∀ y ∈ ball x (min δ₁ δ₂), |A.app (u (j + 1)) y| ≤ N := fun j y hy => by
      rw [(hsol j).app_eq y (hs₁ hy), hNc]
      exact (hGF (huP j).2 y (hs₁ hy)).trans (le_add_of_nonneg_right (by positivity))
    have hN₂ : ∀ j, ∀ y ∈ ball x (min δ₁ δ₂), ∀ z ∈ ball x (min δ₁ δ₂),
        |A.app (u (j + 1)) y - A.app (u (j + 1)) z| ≤
          N * (dist y z ^ (α : ℝ) + |u j y - u j z|) := fun j y hy z hz => by
      rw [(hsol j).app_eq y (hs₁ hy), (hsol j).app_eq z (hs₁ hz), hNc]
      refine (abs_comp_sub_le hs₂ (fun y hy => hgK y (hs₁ hy))
        (fun y hy => hI (huP j).2 y (subset_closure (hs₁ hy))) hy hz).trans ?_
      have h1 : 0 ≤ dist y z ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
      have h2 := abs_nonneg (u j y - u j z)
      nlinarith [mul_nonneg hFK h1, mul_nonneg hFK h2, mul_nonneg M.coe_nonneg h2,
        mul_nonneg K.coe_nonneg h1]
    obtain ⟨r, hr, hrδ, D, hD⟩ := exists_norm_fderiv_le_of_iteration (L := A) (m := ⟨m, hm⟩)
      (u := u) hl₁ hα hα' (lt_min hδ₁ hδ₂)
      (hA₁.mono ((ball_subset_ball (min_le_left _ _)).trans hδ₁₃)) (fun j => (huC j).mono hs₁)
      (fun j y hy => abs_le.2 (hI (huP j).2 y (subset_closure (hs₁ hy)))) hN₁ hN₂
    refine ⟨min r (1 / 2), lt_min hr (by norm_num), min_le_right _ _,
      ((ball_subset_ball (min_le_left _ _)).trans (ball_subset_ball hrδ)).trans hs₁, D, M,
      fun j => holderOnWith_iff_norm_sub_le.2 fun y hy z hz => ?_, fun q hq => (hs₂ q hq).mono
        ((ball_subset_ball (min_le_left _ _)).trans (ball_subset_ball hrδ))⟩
    have h1 := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun q hq => ((huC j).differentiableOn two_ne_zero).differentiableAt
        (hΩ.mem_nhds (hs₁ (ball_subset_ball hrδ hq)))) (hD j)
        (ball_subset_ball (min_le_left _ _) hz) (ball_subset_ball (min_le_left _ _) hy)
    simpa [dist_eq_norm] using h1
  have hUc : ContinuousOn U Ω := by
    refine LocallyHolderOn.continuousOn (α := 1) (fun x hx => ?_) one_pos
    obtain ⟨r, hr, -, hrΩ, D, M, hD, -⟩ := hLip x hx
    exact ⟨r, hr, D, holderOnWith_of_tendsto (.of_forall hD) fun y hy =>
      hlim y (subset_closure (hrΩ hy))⟩
  have hunif : TendstoLocallyUniformlyOn (fun j => u (j + 1)) U atTop Ω :=
    Antitone.tendstoLocallyUniformlyOn_of_forall_tendsto (fun j => (huC (j + 1)).continuousOn)
      (fun x hx => (hanti x (subset_closure hx)).comp_monotone fun _ _ h => Nat.succ_le_succ h) hUc
      fun x hx => hlim' x (subset_closure hx)
  have hgH' : ∀ x ∈ Ω, ∃ δ > 0, ∃ M : ℝ≥0, ∀ᶠ j in atTop, HolderOnWith M α (G (u j)) (ball x δ) ∧
      ∀ y ∈ ball x δ, |G (u j) y| ≤ M := fun x hx => by
    obtain ⟨r, hr, hr1, hrΩ, D, M, hD, hM⟩ := hLip x hx
    refine ⟨r, hr, (M + 2 * K * D) + ⟨F + K * m, add_nonneg hF (mul_nonneg K.coe_nonneg hm)⟩,
      .of_forall fun j => ⟨holderOnWith_iff_norm_sub_le.2 fun y hy z hz => ?_, fun y hy => ?_⟩⟩
    · refine (abs_comp_sub_le hM (fun y hy => hgK y (hrΩ hy))
        (fun y hy => hI (huP j).2 y (subset_closure (hrΩ hy))) hy hz).trans ?_
      have h4 := holderOnWith_iff_norm_sub_le.1 (hD j) y hy z hz
      rw [Real.norm_eq_abs, NNReal.coe_one] at h4
      have h5 : dist y z ≤ 1 := by
        have := dist_triangle_right y z x
        linarith [mem_ball.1 hy, mem_ball.1 hz]
      have h6 : dist y z ^ (1 : ℝ) ≤ dist y z ^ (α : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h5 α.coe_nonneg (by exact_mod_cast hα'.le)
      have h7 : |u j y - u j z| ≤ D * dist y z ^ (α : ℝ) :=
        h4.trans (mul_le_mul_of_nonneg_left h6 D.coe_nonneg)
      have h8 : 0 ≤ (F + K * m) * dist y z ^ (α : ℝ) := mul_nonneg
        (add_nonneg hF (mul_nonneg K.coe_nonneg hm)) (Real.rpow_nonneg dist_nonneg _)
      change _ ≤ (((M + 2 * K * D : ℝ≥0) : ℝ) + (F + K * m)) * _
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h7 (mul_nonneg zero_le_two K.coe_nonneg)]
    · refine (hGF (huP j).2 y (hrΩ hy)).trans ?_
      change F + K * m ≤ ((M + 2 * K * D : ℝ≥0) : ℝ) + (F + K * m)
      exact le_add_of_nonneg_left (NNReal.coe_nonneg _)
  have hgf' : ∀ x ∈ Ω, Tendsto (fun j => G (u j) x) atTop (𝓝 (G U x)) := fun x hx => by
    have hx' := subset_closure hx
    have h4 : Tendsto (fun j => g x (u j x)) atTop (𝓝 (g x (U x))) :=
      ((hgK x hx).continuousOn _ (hI hUS x hx')).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hlim x hx', .of_forall fun j => hI (huP j).2 x hx'⟩)
    exact h4.sub ((hlim x hx').const_mul _)
  obtain ⟨h1, h2, h3⟩ := contDiffOn_of_tendsto_solutions (L := A) (l := atTop) (μ := fun _ : ℕ => 0)
    (v := fun j => u (j + 1)) (g := fun j => G (u j)) (f := G U) hΩ hα hα' hAL
    tendsto_const_nhds
    (.of_forall fun j => (hsol j).contDiffOn) (.of_forall fun j => (hsol j).locallyHolderOn)
    (.of_forall fun j x hx => by rw [(hsol j).app_eq x hx, zero_mul, sub_zero])
    hgH' hgf' hunif
  have hUφ : EqOn U φ (frontier Ω) := fun y hy =>
    tendsto_nhds_unique (hlim' y (frontier_subset_closure hy))
      (tendsto_const_nhds.congr fun j => ((hsol j).eqOn_frontier hy).symm)
  refine ⟨U, ⟨fun y hy => ?_, h1, h2, fun x hx => ?_, hUφ⟩, hUS⟩
  · rw [closure_eq_self_union_frontier] at hy
    rcases hy with hy | hy
    · exact (hUc.continuousAt (hΩ.mem_nhds hy)).continuousWithinAt
    -- the solution of `A h₀ = 0` with the boundary values `φ`
    obtain ⟨h₀, hh₀⟩ := exists_isDirichletSolution (f := fun _ => 0) hΩ hbd hext hAU hAL hl hα
      hα' hAc (LocallyHolderOn.const 0) (F := 0) (by simp) hφ
    obtain ⟨p, ρ, hρ, hball⟩ := hext y hy
    obtain ⟨W, hWc, hWy, hW⟩ := boundary_modulus hΩ hbd hl (Lam + K).coe_nonneg hρ hy hball
      (add_nonneg hF (mul_nonneg K.coe_nonneg hm))
    have h4 : ∀ x ∈ closure Ω, |U x - h₀ x| ≤ W x := fun x hx => by
      refine le_of_tendsto ((hlim' x hx).sub_const (h₀ x)).abs (.of_forall fun j => ?_)
      have h5 := hW A (fun x => u (j + 1) x - h₀ x) 0 hAU.elliptic (fun x hx => hAU.trace_le hx)
        hAU.norm_b_le hAc
        ((hsol j).contDiffOn.sub hh₀.contDiffOn) ((hsol j).continuousOn.sub hh₀.continuousOn)
        le_rfl (fun z hz => by
          rw [(hsol j).eqOn_frontier hz, hh₀.eqOn_frontier hz, sub_self, abs_zero])
        (fun z hz => by
          rw [A.app_sub ((hsol j).contDiffOn.contDiffAt (hΩ.mem_nhds hz))
            (hh₀.contDiffOn.contDiffAt (hΩ.mem_nhds hz)), (hsol j).app_eq z hz, hh₀.app_eq z hz,
            sub_zero]
          exact hGF (huP j).2 z hz) x hx
      rwa [zero_add] at h5
    have hy' := frontier_subset_closure hy
    have h5 : Tendsto (fun x => U x - h₀ x) (𝓝[closure Ω] y) (𝓝 0) := by
      refine squeeze_zero_norm' (a := W) (eventually_mem_nhdsWithin.mono fun x hx => h4 x hx) ?_
      rw [← hWy]
      exact hWc.continuousWithinAt
    have h6 := h5.add (hh₀.continuousOn y hy')
    rw [zero_add, hh₀.eqOn_frontier hy, ← hUφ hy] at h6
    exact h6.congr fun x => by ring
  · have h4 := h3 x hx
    rw [hA, subZeroth_app] at h4
    simp only [hG] at h4
    linarith

/-- **Uniqueness.** If `g x r` does not decrease in `r`, then `L u = g (x, u)` has at most one
solution with given boundary values. The solutions have values in an interval on which `g x` is
monotone. -/
theorem IsDirichletSolution.eqOn_of_monotoneOn (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hE : L.IsLocallyElliptic Ω) (hc : ∀ x ∈ Ω, L.c x ≤ 0) {g : E → ℝ → ℝ} {I : Set ℝ}
    (hg : ∀ x ∈ Ω, MonotoneOn (g x) I) {φ u v : E → ℝ}
    (hu : L.IsDirichletSolution α Ω (fun x => g x (u x)) φ u)
    (hv : L.IsDirichletSolution α Ω (fun x => g x (v x)) φ v) (huI : ∀ x ∈ Ω, u x ∈ I)
    (hvI : ∀ x ∈ Ω, v x ∈ I) : EqOn u v (closure Ω) := fun x hx =>
  le_antisymm
    (hE.le_of_monotoneOn hΩ hbd hc hg hu.contDiffOn hu.continuousOn
      hv.contDiffOn hv.continuousOn huI hvI (fun y hy => (hu.app_eq y hy).ge)
      (fun y hy => (hv.app_eq y hy).le)
      (fun _ hy => ((hu.eqOn_frontier hy).trans (hv.eqOn_frontier hy).symm).le) x hx)
    (hE.le_of_monotoneOn hΩ hbd hc hg hv.contDiffOn hv.continuousOn
      hu.contDiffOn hu.continuousOn hvI huI (fun y hy => (hv.app_eq y hy).ge)
      (fun y hy => (hu.app_eq y hy).le)
      (fun _ hy => ((hv.eqOn_frontier hy).trans (hu.eqOn_frontier hy).symm).le) x hx)

end Existence

end SecondOrderOp

/-! ### Examples -/

section Examples

open SecondOrderOp

/-- **A nonlinear equation with a solution that is not constant.** In the unit ball of a Euclidean
space the equation `Δ u = u ^ 3 - 1` has exactly one solution with values in `[0, 1]` that is zero
on the sphere: `0` is a subsolution, since `Δ 0 = 0 ≥ -1`, and `1` is a supersolution, since
`Δ 1 = 0`. It is not constant, because the only constant solution of the equation is `1`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] : ∃ u : E → ℝ,
      ((laplacian E).IsDirichletSolution (1 / 2) (ball 0 1) (fun x => u x ^ 3 - 1) (fun _ => 0) u ∧
        ∀ x ∈ closure (ball (0 : E) 1), u x ∈ Icc 0 1) ∧
      (¬ ∃ c, ∀ x ∈ ball (0 : E) 1, u x = c) ∧
      ∀ v : E → ℝ, (laplacian E).IsDirichletSolution (1 / 2) (ball 0 1) (fun x => v x ^ 3 - 1)
        (fun _ => 0) v → (∀ x ∈ ball (0 : E) 1, v x ∈ Icc 0 1) →
          EqOn v u (closure (ball (0 : E) 1)) := by
  have h6 : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
  have hconst : ∀ (c : ℝ) (x : E), (laplacian E).app (fun _ => c) x = 0 := fun c x => by
    rw [app_const]; simp [laplacian]
  have hΔ := isHolderElliptic_laplacian (ball (0 : E) 1) (1 / 2)
  obtain ⟨u, hu, huI⟩ := exists_isDirichletSolution_between (L := laplacian E) (α := 1 / 2)
    (g := fun _ r => r ^ 3 - 1) (m := 1) (F := 2) (K := 3) (v := fun _ => 0) (w := fun _ => 1)
    (φ := fun _ => 0) isOpen_ball isBounded_ball (exteriorBall_ball 0 1)
    hΔ.isUniformlyElliptic (hΔ.isLocallyHolderElliptic one_pos isOpen_ball) one_pos (by positivity)
    h6 (fun _ _ => le_rfl)
    (fun x _ r hr => by
      have h1 : |r| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg r) (abs_le.2 hr)
      refine (abs_sub _ _).trans ?_
      rw [abs_pow, abs_one]
      linarith)
    (fun x _ => ⟨1, one_pos, 0, fun r _ => holderOnWith_iff_norm_sub_le.2 fun y _ z _ => by simp⟩)
    (fun x _ => LipschitzOnWith.of_dist_le_mul fun r hr s hs => by
      rw [Real.dist_eq, Real.dist_eq, show r ^ 3 - 1 - (s ^ 3 - 1) =
        (r ^ 2 + r * s + s ^ 2) * (r - s) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
      · push_cast
        nlinarith [sq_nonneg (r + s), sq_nonneg r, sq_nonneg s]
      · push_cast
        nlinarith [sq_nonneg (r - s), hr.1, hr.2, hs.1, hs.2])
    contDiffOn_const continuousOn_const contDiffOn_const continuousOn_const
    (fun _ _ => zero_le_one) (fun _ _ => by norm_num) (fun _ _ => le_rfl)
    (fun x _ => by rw [hconst]; norm_num) (fun x _ => by rw [hconst]; norm_num) continuousOn_const
    (fun _ _ => le_rfl) (fun _ _ => zero_le_one)
  refine ⟨u, ⟨hu, huI⟩, ?_, fun v hv hvI => ?_⟩
  · rintro ⟨c, hc⟩
    -- the constant is zero by continuity, but `0` does not solve the equation
    have h1 : EqOn u (fun _ => c) (closure (ball 0 1)) :=
      EqOn.of_subset_closure hc hu.continuousOn continuousOn_const subset_closure le_rfl
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    have he' : e ∈ frontier (ball (0 : E) 1) := by
      rw [frontier_ball _ one_ne_zero]
      simpa using he
    have h2 : c = 0 := (h1 (frontier_subset_closure he')).symm.trans (hu.eqOn_frontier he')
    have h3 := hu.app_eq 0 (mem_ball_self one_pos)
    have h4 : u =ᶠ[𝓝 0] fun _ => c := by
      filter_upwards [ball_mem_nhds (0 : E) one_pos] with x hx using hc x hx
    rw [app_congr _ h4, hconst, h4.eq_of_nhds, h2] at h3
    norm_num at h3
  · refine IsDirichletSolution.eqOn_of_monotoneOn (I := univ) (g := fun _ r => r ^ 3 - 1)
      isOpen_ball isBounded_ball
      (hΔ.isLocallyHolderElliptic one_pos isOpen_ball).isLocallyElliptic (fun _ _ => le_rfl)
      (fun x _ r _ s _ hrs => ?_) hv hu (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    exact sub_le_sub_right ((Odd.strictMono_pow (by decide)).monotone hrs) 1

/-- **The order of the two functions is needed.** On the interval `(0, π)` let `L u = u''` and
`g (x, r) = -4 r - sin 2x`. Then `sin x` is a subsolution, `-sin x` is a supersolution, and both are
zero at the ends of the interval. The function `g` has the Lipschitz constant `4` in `r` and `2` in
`x`. So all hypotheses of `SecondOrderOp.exists_isDirichletSolution_between` hold, except for
`v ≤ w`; but the equation `u'' = -4 u - sin 2x` has no solution with the boundary values zero. -/
example :
    (∀ x, LipschitzWith 4 fun r : ℝ => -4 * r - Real.sin (2 * x)) ∧
    (∀ r : ℝ, LipschitzWith 2 fun x : ℝ => -4 * r - Real.sin (2 * x)) ∧
    (∀ x ∈ Ioo 0 Real.pi, -4 * Real.sin x - Real.sin (2 * x) ≤ (laplacian ℝ).app Real.sin x) ∧
    (∀ x ∈ Ioo 0 Real.pi, (laplacian ℝ).app (fun x => -Real.sin x) x ≤
      -4 * -Real.sin x - Real.sin (2 * x)) ∧
    (∀ x ∈ frontier (Ioo 0 Real.pi), Real.sin x = 0) ∧
    ¬ ∃ u : ℝ → ℝ, ContinuousOn u (closure (Ioo 0 Real.pi)) ∧ ContDiffOn ℝ 2 u (Ioo 0 Real.pi) ∧
      (∀ x ∈ Ioo 0 Real.pi, (laplacian ℝ).app u x = -4 * u x - Real.sin (2 * x)) ∧
      ∀ x ∈ frontier (Ioo 0 Real.pi), u x = 0 := by
  have hs : ∀ x, deriv (deriv Real.sin) x = -Real.sin x := fun x => by
    rw [Real.deriv_sin, Real.deriv_cos]
  have hs' : ∀ x, deriv (deriv fun x => -Real.sin x) x = Real.sin x := fun x => by
    have h1 : (deriv fun x => -Real.sin x) = fun x => -Real.cos x :=
      funext fun x => (Real.hasDerivAt_sin x).fun_neg.deriv
    rw [h1, (Real.hasDerivAt_cos x).fun_neg.deriv, neg_neg]
  have hf : frontier (Ioo 0 Real.pi) = {0, Real.pi} := frontier_Ioo Real.pi_pos
  refine ⟨fun x => LipschitzWith.of_dist_le_mul fun r s => ?_, fun r =>
    LipschitzWith.of_dist_le_mul fun x y => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [Real.dist_eq, Real.dist_eq, show -4 * r - Real.sin (2 * x) - (-4 * s - Real.sin (2 * x)) =
      -(4 * (r - s)) by ring, abs_neg, abs_mul]
    norm_num
  · have h1 := Real.lipschitzWith_sin.dist_le_mul (2 * y) (2 * x)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_two, NNReal.coe_one, one_mul,
      abs_sub_comm y x] at h1
    rw [Real.dist_eq, Real.dist_eq, show -4 * r - Real.sin (2 * x) - (-4 * r - Real.sin (2 * y)) =
      Real.sin (2 * y) - Real.sin (2 * x) by ring]
    exact h1
  · rw [laplacian_app_real, hs, Real.sin_two_mul]
    nlinarith [Real.sin_pos_of_mem_Ioo hx, Real.neg_one_le_cos x]
  · rw [laplacian_app_real, hs', Real.sin_two_mul]
    nlinarith [Real.sin_pos_of_mem_Ioo hx, Real.cos_le_one x]
  · rw [hf] at hx
    rcases hx with rfl | hx
    · exact Real.sin_zero
    · rw [mem_singleton_iff.1 hx, Real.sin_pi]
  · rintro ⟨u, huc, hu, heq, hu0⟩
    have hd1 : ∀ x ∈ Ioo 0 Real.pi, HasDerivAt u (deriv u x) x := fun x hx =>
      ((hu.differentiableOn two_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    have hd2 : ∀ x ∈ Ioo 0 Real.pi, HasDerivAt (deriv u) (-4 * u x - Real.sin (2 * x)) x := by
      intro x hx
      have h1 : DifferentiableOn ℝ (deriv u) (Ioo 0 Real.pi) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).1
          (by rwa [one_add_one_eq_two])).2.2.differentiableOn one_ne_zero
      have h2 := (h1.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
      rwa [← laplacian_app_real, heq x hx] at h2
    have hc2 : ∀ x : ℝ, HasDerivAt (fun x => Real.cos (2 * x)) (-(2 * Real.sin (2 * x))) x :=
      fun x => (((hasDerivAt_id x).const_mul 2).cos).congr_deriv (by simp; ring)
    have hs2 : ∀ x : ℝ, HasDerivAt (fun x => Real.sin (2 * x)) (2 * Real.cos (2 * x)) x :=
      fun x => (((hasDerivAt_id x).const_mul 2).sin).congr_deriv (by simp; ring)
    -- `v = u - x cos 2x / 4` solves `v'' + 4 v = 0`; here is `v` and its derivative
    set v : ℝ → ℝ := fun x => u x - x * Real.cos (2 * x) / 4 with hv
    set v' : ℝ → ℝ := fun x => deriv u x - (Real.cos (2 * x) / 4 - x * Real.sin (2 * x) / 2)
      with hv'
    have hvd : ∀ x ∈ Ioo 0 Real.pi, HasDerivAt v (v' x) x := fun x hx =>
      ((hd1 x hx).fun_sub (((hasDerivAt_id' x).fun_mul (hc2 x)).div_const 4)).congr_deriv
        (by simp only [hv']; ring)
    have hvd' : ∀ x ∈ Ioo 0 Real.pi, HasDerivAt v' (-4 * v x) x := fun x hx =>
      ((hd2 x hx).fun_sub (((hc2 x).div_const 4).fun_sub (((hasDerivAt_id' x).fun_mul
        (hs2 x)).div_const 2))).congr_deriv (by simp only [hv]; ring)
    -- two constants of motion
    have hA : ∀ x ∈ Ioo 0 Real.pi,
        HasDerivAt (fun x => v x * Real.cos (2 * x) - v' x * Real.sin (2 * x) / 2) 0 x :=
      fun x hx =>
      (((hvd x hx).fun_mul (hc2 x)).fun_sub (((hvd' x hx).fun_mul (hs2 x)).div_const 2)).congr_deriv
        (by ring)
    have hB : ∀ x ∈ Ioo 0 Real.pi,
        HasDerivAt (fun x => v x * Real.sin (2 * x) + v' x * Real.cos (2 * x) / 2) 0 x :=
      fun x hx =>
      (((hvd x hx).fun_mul (hs2 x)).fun_add (((hvd' x hx).fun_mul (hc2 x)).div_const 2)).congr_deriv
        (by ring)
    have hpi : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    set a := v (Real.pi / 2) * Real.cos (2 * (Real.pi / 2)) -
      v' (Real.pi / 2) * Real.sin (2 * (Real.pi / 2)) / 2 with ha
    set b := v (Real.pi / 2) * Real.sin (2 * (Real.pi / 2)) +
      v' (Real.pi / 2) * Real.cos (2 * (Real.pi / 2)) / 2 with hb
    have hva : EqOn u (fun x => a * Real.cos (2 * x) + b * Real.sin (2 * x) +
        x * Real.cos (2 * x) / 4) (Ioo 0 Real.pi) := fun x hx => by
      have h1 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun y hy => (hA y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hA y hy).deriv) hpi hx
      have h2 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun y hy => (hB y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hB y hy).deriv) hpi hx
      simp only at h1 h2 ⊢
      rw [ha, hb, h1, h2]
      have h3 := Real.sin_sq_add_cos_sq (2 * x)
      have h4 : u x = v x + x * Real.cos (2 * x) / 4 := by simp only [hv]; ring
      rw [h4]
      linear_combination -(v x) * h3
    have hva' := hva.of_subset_closure huc (by fun_prop) subset_closure le_rfl
    have h0 := hva' (frontier_subset_closure (by rw [hf]; simp : (0 : ℝ) ∈ _))
    have h1 := hva' (frontier_subset_closure (by rw [hf]; simp : Real.pi ∈ _))
    simp only at h0 h1
    rw [hu0 _ (by rw [hf]; simp)] at h0 h1
    simp at h0 h1
    linarith [Real.pi_pos]

end Examples
