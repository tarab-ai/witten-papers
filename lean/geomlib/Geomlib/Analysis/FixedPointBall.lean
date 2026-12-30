/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Fixed points and zeros in a ball

Banach's fixed point theorem in a closed ball, and two consequences for equations with an
approximate inverse of the linear part. All constants are numbers in the hypotheses, so the theorems
apply to explicit approximate solutions.

## Main results

* `existsUnique_fixedPoint_of_mapsTo`, `existsUnique_fixedPoint_closedBall`: contractions of a
  closed ball.
* `existsUnique_zero_of_approx_inverse`: the equation `e + A x + Q x = 0` with a linear `A` and a
  `Q` of second and third order.
* `radius_conditions`: a radius for which the conditions of that theorem hold.
* `newton_kantorovich`: the equation `F x = 0` for a differentiable `F`.
-/

open Set Metric
open scoped NNReal

variable {X Y : Type*} [NormedAddCommGroup X] [CompleteSpace X] [NormedAddCommGroup Y]

/-- A contraction of a nonempty closed ball has exactly one fixed point. -/
theorem existsUnique_fixedPoint_of_mapsTo {T : X → X} {x₀ : X} {R : ℝ} (hR : 0 ≤ R) {κ : ℝ≥0}
    (hκ : κ < 1) (hT : LipschitzOnWith κ T (closedBall x₀ R))
    (hm : MapsTo T (closedBall x₀ R) (closedBall x₀ R)) :
    ∃ x ∈ closedBall x₀ R, T x = x ∧ ∀ y ∈ closedBall x₀ R, T y = y → y = x := by
  have hc : ContractingWith κ (hm.restrict T _ _) := ⟨hκ, hT.mapsToRestrict hm⟩
  obtain ⟨x, hx, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hm hc
    (mem_closedBall_self hR) (edist_ne_top _ _)
  refine ⟨x, hx, hfix, fun y hy hyT => ?_⟩
  have h1 := hT.dist_le_mul y hy x hx
  rw [hyT, hfix.eq] at h1
  have h2 : (κ : ℝ) < 1 := hκ
  have h3 : dist y x ≤ 0 := by nlinarith [dist_nonneg (x := y) (y := x)]
  exact dist_le_zero.1 h3

/-- **Banach's fixed point theorem in a ball.** If `T` is Lipschitz with a constant `κ < 1` in
`closedBall x₀ R` and `‖T x₀ - x₀‖ ≤ (1 - κ) R`, then `T` has exactly one fixed point in this ball,
and its distance from `x₀` is at most `‖T x₀ - x₀‖ / (1 - κ)`. -/
theorem existsUnique_fixedPoint_closedBall {T : X → X} {x₀ : X} {R : ℝ} {κ : ℝ≥0} (hκ : κ < 1)
    (hT : LipschitzOnWith κ T (closedBall x₀ R)) (h₀ : ‖T x₀ - x₀‖ ≤ (1 - κ) * R) :
    ∃ x ∈ closedBall x₀ R, T x = x ∧ (∀ y ∈ closedBall x₀ R, T y = y → y = x) ∧
      ‖x - x₀‖ ≤ ‖T x₀ - x₀‖ / (1 - κ) := by
  have hκ' : 0 < 1 - (κ : ℝ) := sub_pos.2 hκ
  have hR : 0 ≤ R := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h₀) hκ'
  have hx₀ : x₀ ∈ closedBall x₀ R := mem_closedBall_self hR
  have key : ∀ x ∈ closedBall x₀ R, ‖T x - x₀‖ ≤ κ * ‖x - x₀‖ + ‖T x₀ - x₀‖ := fun x hx => by
    have h1 := hT.norm_sub_le hx hx₀
    have h2 := norm_add_le (T x - T x₀) (T x₀ - x₀)
    rw [sub_add_sub_cancel] at h2
    linarith
  have hm : MapsTo T (closedBall x₀ R) (closedBall x₀ R) := fun x hx => by
    have h1 := key x hx
    have h2 : (κ : ℝ) * ‖x - x₀‖ ≤ κ * R :=
      mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) κ.2
    exact mem_closedBall_iff_norm.2 (by linarith)
  obtain ⟨x, hx, hfix, huniq⟩ := existsUnique_fixedPoint_of_mapsTo hR hκ hT hm
  refine ⟨x, hx, hfix, huniq, ?_⟩
  have h1 := key x hx
  rw [hfix] at h1
  rw [le_div_iff₀ hκ']
  linarith

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]

/-- **Zeros near an approximate zero.** The equation is `e + A x + Q x = 0`; `P` is an injective
approximate inverse of the linear map `A`, `Q` consists of terms of second and third order. The
first condition on `R` says that the ball is mapped to itself, the second that the map is a
contraction. -/
theorem existsUnique_zero_of_approx_inverse {A : X →L[ℝ] Y} {P : Y →L[ℝ] X} {Q : X → Y} {e : Y}
    {η δ β γ R : ℝ} (hP : Function.Injective P) (hQ : Q 0 = 0) (hR : 0 ≤ R) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (he : ‖P e‖ ≤ η) (hA : ‖ContinuousLinearMap.id ℝ X - P ∘L A‖ ≤ δ)
    (hQ' : ∀ x ∈ closedBall (0 : X) R, ∀ y ∈ closedBall (0 : X) R, ‖P (Q x - Q y)‖ ≤
      (β * (‖x‖ + ‖y‖) + γ * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2)) * ‖x - y‖)
    (h₁ : η + δ * R + β * R ^ 2 + γ * R ^ 3 ≤ R) (h₂ : δ + 2 * β * R + 3 * γ * R ^ 2 < 1) :
    ∃! x, x ∈ closedBall (0 : X) R ∧ e + A x + Q x = 0 := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hA
  have h0 : (0 : X) ∈ closedBall (0 : X) R := mem_closedBall_self hR
  have hA' : ∀ x, ‖x - P (A x)‖ ≤ δ * ‖x‖ := fun x => by
    simpa using (ContinuousLinearMap.id ℝ X - P ∘L A).le_of_opNorm_le hA x
  set T : X → X := fun x => x - P (e + A x + Q x) with hT
  have hzero : ∀ x, T x = x ↔ e + A x + Q x = 0 := fun x => by
    rw [hT, sub_eq_self, map_eq_zero_iff P hP]
  set κ : ℝ≥0 := ⟨δ + 2 * β * R + 3 * γ * R ^ 2, by positivity⟩ with hκ
  have hLip : LipschitzOnWith κ T (closedBall 0 R) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hx' : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
    have hy' : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 hy
    have h1 : T x - T y = (x - y - P (A (x - y))) - P (Q x - Q y) := by
      simp only [hT, map_add, map_sub]; abel
    rw [dist_eq_norm, dist_eq_norm, h1]
    have h2 := hA' (x - y)
    have h3 := hQ' x hx y hy
    have h4 : β * (‖x‖ + ‖y‖) + γ * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2) ≤
        β * (R + R) + γ * (R ^ 2 + R * R + R ^ 2) := by gcongr
    have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (x - y))
    have h6 := norm_sub_le (x - y - P (A (x - y))) (P (Q x - Q y))
    have h7 : (κ : ℝ) = δ + 2 * β * R + 3 * γ * R ^ 2 := rfl
    rw [h7]
    linarith
  have hm : MapsTo T (closedBall 0 R) (closedBall 0 R) := fun x hx => by
    have hx' : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
    rw [mem_closedBall_zero_iff]
    have h1 : T x = (x - P (A x)) - P e - P (Q x - Q 0) := by
      simp only [hT, map_add, hQ, sub_zero]; abel
    have h2 := hQ' x hx 0 h0
    have h7 : (β * (‖x‖ + ‖(0 : X)‖) + γ * (‖x‖ ^ 2 + ‖x‖ * ‖(0 : X)‖ + ‖(0 : X)‖ ^ 2)) * ‖x - 0‖ =
        (β * ‖x‖ + γ * ‖x‖ ^ 2) * ‖x‖ := by
      rw [norm_zero, sub_zero]; ring
    rw [h7] at h2
    have h3 : (β * ‖x‖ + γ * ‖x‖ ^ 2) * ‖x‖ ≤ (β * R + γ * R ^ 2) * R := by gcongr
    have h4 : δ * ‖x‖ ≤ δ * R := by gcongr
    have h5 := norm_sub_le ((x - P (A x)) - P e) (P (Q x - Q 0))
    have h6 := norm_sub_le (x - P (A x)) (P e)
    rw [h1]
    linarith [hA' x]
  obtain ⟨x, hx, hfix, huniq⟩ := existsUnique_fixedPoint_of_mapsTo hR (show κ < 1 from h₂) hLip hm
  exact ⟨x, ⟨hx, (hzero x).1 hfix⟩, fun y hy => huniq y hy.1 ((hzero y).2 hy.2)⟩

/-- For `γ = 0` the conditions of `existsUnique_zero_of_approx_inverse` hold with
`R = 2 η / (1 - δ)`, if `4 β η < (1 - δ) ^ 2`. -/
theorem radius_conditions {η δ β : ℝ} (hη : 0 ≤ η) (hδ : δ < 1)
    (h : 4 * β * η < (1 - δ) ^ 2) :
    0 ≤ 2 * η / (1 - δ) ∧
      η + δ * (2 * η / (1 - δ)) + β * (2 * η / (1 - δ)) ^ 2 ≤ 2 * η / (1 - δ) ∧
      δ + 2 * β * (2 * η / (1 - δ)) < 1 := by
  have h1 : 0 < 1 - δ := by linarith
  set R := 2 * η / (1 - δ) with hR
  have hR0 : 0 ≤ R := by positivity
  have h2 : R * (1 - δ) = 2 * η := by rw [hR]; field_simp
  have h3 : 2 * β * R < 1 - δ := by
    have : 2 * β * R = 4 * β * η / (1 - δ) := by rw [hR]; field_simp; ring
    rw [this, div_lt_iff₀ h1]
    linarith
  refine ⟨hR0, ?_, by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_right h3.le hR0]

/-- **Newton–Kantorovich theorem** with an injective approximate inverse `P` of the derivative.
`F` is differentiable in `closedBall x₀ R`; `η` bounds `P (F x₀)`, `δ` the error of `P`, `ω` the
oscillation of the derivative. If `η + (δ + ω R) R ≤ R` and `δ + ω R < 1`, then `F` has exactly one
zero in the ball, and its distance from `x₀` is at most `η / (1 - (δ + ω R))`. -/
theorem newton_kantorovich {F : X → Y} {F' : X → X →L[ℝ] Y} {P : Y →L[ℝ] X} {x₀ : X}
    {η δ ω R : ℝ} (hP : Function.Injective P) (hR : 0 ≤ R) (hω : 0 ≤ ω)
    (hF : ∀ x ∈ closedBall x₀ R, HasFDerivWithinAt F (F' x) (closedBall x₀ R) x)
    (h₀ : ‖P (F x₀)‖ ≤ η) (hA : ‖ContinuousLinearMap.id ℝ X - P ∘L F' x₀‖ ≤ δ)
    (hF' : ∀ x ∈ closedBall x₀ R, ‖P ∘L (F' x - F' x₀)‖ ≤ ω * ‖x - x₀‖)
    (h₁ : η + (δ + ω * R) * R ≤ R) (h₂ : δ + ω * R < 1) :
    ∃ x ∈ closedBall x₀ R, F x = 0 ∧ (∀ y ∈ closedBall x₀ R, F y = 0 → y = x) ∧
      ‖x - x₀‖ ≤ η / (1 - (δ + ω * R)) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hA
  set T : X → X := fun x => x - P (F x) with hT
  have hzero : ∀ x, T x = x ↔ F x = 0 := fun x => by
    rw [hT, sub_eq_self, map_eq_zero_iff P hP]
  set κ : ℝ≥0 := ⟨δ + ω * R, by positivity⟩ with hκ
  have hκ' : (κ : ℝ) = δ + ω * R := rfl
  have hd : ∀ x ∈ closedBall x₀ R, HasFDerivWithinAt T
      (ContinuousLinearMap.id ℝ X - P ∘L F' x) (closedBall x₀ R) x := fun x hx =>
    (hasFDerivWithinAt_id x _).fun_sub (P.hasFDerivAt.comp_hasFDerivWithinAt x (hF x hx))
  have hb : ∀ x ∈ closedBall x₀ R, ‖ContinuousLinearMap.id ℝ X - P ∘L F' x‖₊ ≤ κ := by
    intro x hx
    have h1 : ContinuousLinearMap.id ℝ X - P ∘L F' x =
        (ContinuousLinearMap.id ℝ X - P ∘L F' x₀) - P ∘L (F' x - F' x₀) := by
      ext v; simp
    have h2 := norm_sub_le (ContinuousLinearMap.id ℝ X - P ∘L F' x₀) (P ∘L (F' x - F' x₀))
    have h3 : ω * ‖x - x₀‖ ≤ ω * R :=
      mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) hω
    rw [← h1] at h2
    exact NNReal.coe_le_coe.1 (by rw [coe_nnNorm, hκ']; linarith [hF' x hx])
  have hLip := (convex_closedBall x₀ R).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hd hb
  have hT₀ : ‖T x₀ - x₀‖ = ‖P (F x₀)‖ := by simp [hT]
  obtain ⟨x, hx, hfix, huniq, hdist⟩ := existsUnique_fixedPoint_closedBall
    (show κ < 1 from h₂) hLip (by rw [hT₀, hκ']; linarith)
  refine ⟨x, hx, (hzero x).1 hfix, fun y hy h => huniq y hy ((hzero y).2 h), hdist.trans ?_⟩
  rw [hT₀, hκ']
  have : 0 < 1 - (δ + ω * R) := by linarith
  gcongr

/-! ### Examples -/

/-- The equation `x ^ 2 = 2` with the approximate solution `3 / 2` and the approximate inverse
`1 / 3` of the derivative: there is exactly one solution in the ball of radius `1 / 10`, and its
distance from `3 / 2` is at most `5 / 56`. -/
example : ∃ x ∈ closedBall (3 / 2 : ℝ) (1 / 10), x ^ 2 - 2 = 0 ∧
    (∀ y ∈ closedBall (3 / 2 : ℝ) (1 / 10), y ^ 2 - 2 = 0 → y = x) ∧ ‖x - 3 / 2‖ ≤ 5 / 56 := by
  have key := newton_kantorovich (F := fun x : ℝ => x ^ 2 - 2)
    (F' := fun x => (2 * x) • ContinuousLinearMap.id ℝ ℝ)
    (P := (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (x₀ := 3 / 2) (η := 1 / 12) (δ := 0)
    (ω := 2 / 3) (R := 1 / 10) (fun x y h => by simpa using h) (by norm_num) (by norm_num)
    (fun x _ => ?_) (by norm_num [Real.norm_eq_abs, abs_le]) ?_ (fun x _ => ?_) (by norm_num)
    (by norm_num)
  · norm_num at key ⊢
    exact key
  · have h := ((hasDerivAt_pow 2 x).sub_const 2).hasFDerivAt.hasFDerivWithinAt
      (s := closedBall (3 / 2 : ℝ) (1 / 10))
    refine h.congr_fderiv ?_
    ext
    simp
  · refine le_of_eq ?_
    rw [norm_eq_zero]
    ext
    simp
    norm_num
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => le_of_eq ?_
    have : (((1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∘L ((2 * x) • ContinuousLinearMap.id ℝ ℝ -
        (2 * (3 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℝ)) v = 2 / 3 * (x - 3 / 2) * v := by
      simp
      ring
    rw [this, norm_mul, norm_mul]
    norm_num

/-- The conditions of `existsUnique_zero_of_approx_inverse` for the same equation, written as
`1 / 4 + 3 x + x ^ 2 = 0` for the correction `x`, hold with `R = 1 / 6`. -/
example : ∃! x : ℝ, x ∈ closedBall (0 : ℝ) (1 / 6) ∧
    1 / 4 + ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x + x ^ 2 = 0 := by
  refine existsUnique_zero_of_approx_inverse (P := (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (Q := fun x => x ^ 2) (η := 1 / 12) (δ := 0) (β := 1 / 3) (γ := 0)
    (fun x y h => by simpa using h) (by simp) (by norm_num) (by norm_num) le_rfl
    (by norm_num [Real.norm_eq_abs, abs_le]) ?_ (fun x _ y _ => ?_) (by norm_num) (by norm_num)
  · refine le_of_eq ?_
    rw [norm_eq_zero]
    ext
    simp
  · have h1 : ((1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (x ^ 2 - y ^ 2) =
        1 / 3 * (x + y) * (x - y) := by
      simp
      ring
    rw [h1, norm_mul, norm_mul, zero_mul, add_zero]
    have h2 := norm_add_le x y
    have h3 : ‖(1 / 3 : ℝ)‖ = 1 / 3 := by norm_num
    rw [h3]
    gcongr
