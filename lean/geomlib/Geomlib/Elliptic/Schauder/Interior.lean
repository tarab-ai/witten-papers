/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.Absorption
import Geomlib.Elliptic.Schauder.Interpolation

/-!
# Interior Schauder estimates

Interior estimates in `C^{2,α}` for operators of second order with Hölder continuous coefficients.

## Main results

* `SecondOrderOp.IsHolderElliptic`: the conditions on the coefficients;
  `SecondOrderOp.IsUniformlyElliptic`: those that do not concern continuity.
* `SecondOrderOp.exists_interior_estimate`: **the interior estimate** on a ball of radius `ρ ≤ 1`,
  with the dependence `ρ ^ (-(2 + α))` of the constant.
* `SecondOrderOp.exists_estimate_of_ball_subset`: the estimate on a set `K` for functions on a set
  `Ω`, if the balls of a fixed radius `r` about the points of `K` are contained in `Ω`; the constant
  does not depend on `K` and `Ω`.
* `SecondOrderOp.exists_global_estimate`: the estimate on the whole space.
* `SecondOrderOp.exists_local_estimate`: the estimate on a compact subset of an open set.

## References

* [D. Gilbarg, N. Trudinger, *Elliptic Partial Differential Equations of Second Order*],
  Section 6.1. There the interior estimate is stated with norms that are weighted by powers of the
  distance from the boundary. The estimate here is weaker: it has one power of the radius for all
  terms.
-/

open Filter Set Metric
open EllipticFunctional (innerBilin)
open scoped Topology InnerProductSpace NNReal

namespace SecondOrderOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `L` is elliptic in `s` with the constant `lam`, and its coefficients are bounded by `Lam` and
have the Hölder constant `Lam` for the exponent `α`. -/
structure IsHolderElliptic (L : SecondOrderOp E) (lam : ℝ) (Lam α : ℝ≥0) (s : Set E) : Prop where
  elliptic : ∀ x ∈ s, EllipticFunctional lam (L.a x)
  norm_a_le : ∀ x ∈ s, ‖L.a x‖ ≤ Lam
  norm_b_le : ∀ x ∈ s, ‖L.b x‖ ≤ Lam
  abs_c_le : ∀ x ∈ s, |L.c x| ≤ Lam
  holder_a : HolderOnWith Lam α L.a s
  holder_b : HolderOnWith Lam α L.b s
  holder_c : HolderOnWith Lam α L.c s

variable {L : SecondOrderOp E} {lam : ℝ} {Lam α : ℝ≥0} {s t : Set E}

theorem IsHolderElliptic.mono (h : L.IsHolderElliptic lam Lam α t) (hst : s ⊆ t) :
    L.IsHolderElliptic lam Lam α s :=
  ⟨fun x hx => h.elliptic x (hst hx), fun x hx => h.norm_a_le x (hst hx),
    fun x hx => h.norm_b_le x (hst hx), fun x hx => h.abs_c_le x (hst hx), h.holder_a.mono hst,
    h.holder_b.mono hst, h.holder_c.mono hst⟩

/-- The condition concerns only the values of the coefficients in `s`. -/
theorem IsHolderElliptic.congr (h : L.IsHolderElliptic lam Lam α s) {L' : SecondOrderOp E}
    (ha : EqOn L'.a L.a s) (hb : EqOn L'.b L.b s) (hc : EqOn L'.c L.c s) :
    L'.IsHolderElliptic lam Lam α s where
  elliptic x hx := by rw [ha hx]; exact h.elliptic x hx
  norm_a_le x hx := by rw [ha hx]; exact h.norm_a_le x hx
  norm_b_le x hx := by rw [hb hx]; exact h.norm_b_le x hx
  abs_c_le x hx := by rw [hc hx]; exact h.abs_c_le x hx
  holder_a x hx y hy := by rw [ha hx, ha hy]; exact h.holder_a x hx y hy
  holder_b x hx y hy := by rw [hb hx, hb hy]; exact h.holder_b x hx y hy
  holder_c x hx y hy := by rw [hc hx, hc hy]; exact h.holder_c x hx y hy

/-- `L` is elliptic in `s` with the constant `lam`, and its coefficients are bounded by `Lam`. In
contrast to `SecondOrderOp.IsHolderElliptic` nothing is said about continuity. -/
structure IsUniformlyElliptic (L : SecondOrderOp E) (lam : ℝ) (Lam : ℝ≥0) (s : Set E) : Prop where
  elliptic : ∀ x ∈ s, EllipticFunctional lam (L.a x)
  norm_a_le : ∀ x ∈ s, ‖L.a x‖ ≤ Lam
  norm_b_le : ∀ x ∈ s, ‖L.b x‖ ≤ Lam
  abs_c_le : ∀ x ∈ s, |L.c x| ≤ Lam

theorem IsHolderElliptic.isUniformlyElliptic (h : L.IsHolderElliptic lam Lam α s) :
    L.IsUniformlyElliptic lam Lam s :=
  ⟨h.elliptic, h.norm_a_le, h.norm_b_le, h.abs_c_le⟩

theorem norm_innerBilin_le : ‖innerBilin E‖ ≤ 1 := norm_innerSL_le ℝ

theorem IsUniformlyElliptic.trace_le (h : L.IsUniformlyElliptic lam Lam s) {x : E} (hx : x ∈ s) :
    L.a x (innerBilin E) ≤ Lam :=
  calc L.a x (innerBilin E) ≤ ‖L.a x‖ * ‖innerBilin E‖ :=
        (le_abs_self _).trans ((L.a x).le_opNorm _)
    _ ≤ Lam * 1 := mul_le_mul (h.norm_a_le x hx) norm_innerBilin_le (norm_nonneg _) Lam.2
    _ = Lam := mul_one _

theorem IsHolderElliptic.trace_le (h : L.IsHolderElliptic lam Lam α s) {x : E} (hx : x ∈ s) :
    L.a x (innerBilin E) ≤ Lam :=
  h.isUniformlyElliptic.trace_le hx

/-- The change of `L u` when the coefficients are frozen at `x`. All entries of the jet of `u` are
bounded by `T` in a ball with the centre `x` and radius at most `1`. -/
private theorem abs_frozen_le (hα' : α < 1) {x : E} {r T : ℝ} (hr : r ≤ 1)
    (hL : L.IsHolderElliptic lam Lam α (ball x r)) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u (ball x r))
    (h₀ : ∀ z ∈ ball x r, |u z| ≤ T) (h₁ : ∀ z ∈ ball x r, ‖fderiv ℝ u z‖ ≤ T)
    (h₂ : ∀ z ∈ ball x r, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ T) {N : ℝ≥0}
    (hN : HolderOnWith N α (L.app u) (ball x r)) {z : E} (hz : z ∈ ball x r) :
    |L.a x (fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x)| ≤
      (N + 5 * Lam * T) * ‖z - x‖ ^ (α : ℝ) := by
  have hr0 : 0 < r := pos_of_mem_ball hz
  have hx : x ∈ ball x r := mem_ball_self hr0
  have hT : 0 ≤ T := (abs_nonneg _).trans (h₀ x hx)
  have hLam : (0 : ℝ) ≤ Lam := Lam.2
  set δ := ‖z - x‖ with hδ
  have hδ1 : δ ≤ 1 := (mem_ball_iff_norm.1 hz).le.trans hr
  have hδα0 : 0 ≤ δ ^ (α : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hδα : δ ≤ δ ^ (α : ℝ) := by
    rcases (norm_nonneg (z - x)).eq_or_lt with h | h
    · rw [hδ, ← h]; positivity
    · simpa using Real.rpow_le_rpow_of_exponent_ge h hδ1 (show (α : ℝ) ≤ 1 from hα'.le)
  have hd : ∀ w ∈ ball x r, ContDiffAt ℝ 2 u w := fun w hw =>
    hu.contDiffAt (isOpen_ball.mem_nhds hw)
  have e₀ : |u z - u x| ≤ T * δ :=
    (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => ((hd w hw).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) h₁ hx hz
  have e₁ : ‖fderiv ℝ u z - fderiv ℝ u x‖ ≤ T * δ :=
    (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => (hd w hw).differentiableAt_fderiv.hasFDerivAt.hasFDerivWithinAt) h₂ hx hz
  have ha := holderOnWith_iff_norm_sub_le.1 hL.holder_a x hx z hz
  have hb := holderOnWith_iff_norm_sub_le.1 hL.holder_b z hz x hx
  have hc := holderOnWith_iff_norm_sub_le.1 hL.holder_c z hz x hx
  have hf := holderOnWith_iff_norm_sub_le.1 hN z hz x hx
  rw [dist_comm] at ha
  rw [dist_eq_norm, ← hδ] at ha hb hc hf
  rw [Real.norm_eq_abs] at hc hf
  have hTδ : T * δ ≤ T * δ ^ (α : ℝ) := mul_le_mul_of_nonneg_left hδα hT
  have t₁ : |(L.a x - L.a z) (fderiv ℝ (fderiv ℝ u) z)| ≤ Lam * δ ^ (α : ℝ) * T :=
    ((L.a x - L.a z).le_opNorm _).trans
      (mul_le_mul ha (h₂ z hz) (norm_nonneg _) (by positivity))
  have t₂ : |(fderiv ℝ u z - fderiv ℝ u x) (L.b z)| ≤ T * δ ^ (α : ℝ) * Lam :=
    ((fderiv ℝ u z - fderiv ℝ u x).le_opNorm _).trans
      (mul_le_mul (e₁.trans hTδ) (hL.norm_b_le z hz) (norm_nonneg _) (by positivity))
  have t₃ : |fderiv ℝ u x (L.b z - L.b x)| ≤ T * (Lam * δ ^ (α : ℝ)) :=
    ((fderiv ℝ u x).le_opNorm _).trans (mul_le_mul (h₁ x hx) hb (norm_nonneg _) hT)
  have t₄ : |(L.c z - L.c x) * u z| ≤ Lam * δ ^ (α : ℝ) * T := by
    rw [abs_mul]
    exact mul_le_mul hc (h₀ z hz) (abs_nonneg _) (by positivity)
  have t₅ : |L.c x * (u z - u x)| ≤ Lam * (T * δ ^ (α : ℝ)) := by
    rw [abs_mul]
    exact mul_le_mul (hL.abs_c_le x hx) (e₀.trans hTδ) (abs_nonneg _) hLam
  have key : L.a x (fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x) =
      (L.a x - L.a z) (fderiv ℝ (fderiv ℝ u) z) + (L.app u z - L.app u x)
        - (fderiv ℝ u z - fderiv ℝ u x) (L.b z) - fderiv ℝ u x (L.b z - L.b x)
        - (L.c z - L.c x) * u z - L.c x * (u z - u x) := by
    rw [bilinFunctional_sub, map_sub (fderiv ℝ u x)]
    simp only [sub_apply, app]
    ring
  rw [key]
  have t₁ := abs_le.1 t₁
  have t₂ := abs_le.1 t₂
  have t₃ := abs_le.1 t₃
  have t₄ := abs_le.1 t₄
  have t₅ := abs_le.1 t₅
  have hf := abs_le.1 hf
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- One step of the iteration: the Hölder constant of `D² u` in `ball x₀ s` is estimated by the one
in the larger ball `ball x₀ (s + d)` with the factor `1 / 2`. -/
private theorem exists_step (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hl : 0 < lam) (Lam : ℝ≥0) (hα : 0 < α) (hα' : α < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (L : SecondOrderOp E) (x₀ : E) (s d M T : ℝ) (N : ℝ≥0) (u : E → ℝ),
      0 < d → d ≤ 1 → 0 ≤ M → L.IsHolderElliptic lam Lam α (ball x₀ (s + d)) →
      ContDiffOn ℝ 2 u (ball x₀ (s + d)) →
      (∀ z ∈ ball x₀ (s + d), ∀ w ∈ ball x₀ (s + d),
        ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) w‖ ≤ M * ‖z - w‖ ^ (α : ℝ)) →
      (∀ z ∈ ball x₀ (s + d), |u z| ≤ T) → (∀ z ∈ ball x₀ (s + d), ‖fderiv ℝ u z‖ ≤ T) →
      (∀ z ∈ ball x₀ (s + d), ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ T) →
      HolderOnWith N α (L.app u) (ball x₀ (s + d)) →
      ∀ x ∈ ball x₀ s, ∀ y ∈ ball x₀ s,
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          (M / 2 + A * d ^ (-(α : ℝ)) * (N + T)) * ‖x - y‖ ^ (α : ℝ) := by
  obtain ⟨K, hK2, C, hC, H⟩ := EllipticFunctional.exists_norm_sub_le_half E hl Lam hα hα'
  have hK0 : 0 < K := by linarith
  set k := (3 * K) ^ (α : ℝ) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨2 * k + C * (1 + 5 * Lam) * k, by positivity, ?_⟩
  intro L x₀ s d M T N u hd hd1 hM hL hu hD h₀ h₁ h₂ hN x hx y hy
  have hss : ball x₀ s ⊆ ball x₀ (s + d) := ball_subset_ball (by linarith)
  have hT : 0 ≤ T := (abs_nonneg _).trans (h₀ x (hss hx))
  set r := ‖x - y‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrα : 0 ≤ r ^ (α : ℝ) := Real.rpow_nonneg hr0 _
  have hdα : 1 ≤ d ^ (-(α : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (neg_nonpos.2 α.2)
  rcases lt_or_ge d (3 * K * r) with hcase | hcase
  · -- points at a large distance
    have h1 : 1 ≤ d ^ (-(α : ℝ)) * (k * r ^ (α : ℝ)) := by
      have h2 : k * r ^ (α : ℝ) = (3 * K * r) ^ (α : ℝ) :=
        (Real.mul_rpow (by positivity) hr0).symm
      have h3 : d ^ (α : ℝ) ≤ (3 * K * r) ^ (α : ℝ) := Real.rpow_le_rpow hd.le hcase.le α.2
      have h4 : d ^ (-(α : ℝ)) * d ^ (α : ℝ) = 1 := by rw [← Real.rpow_add hd]; simp
      rw [h2, ← h4]
      gcongr
    have h5 : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ 2 * T :=
      (norm_sub_le _ _).trans (by linarith [h₂ x (hss hx), h₂ y (hss hy)])
    have h6 : 2 * T ≤ 2 * T * (d ^ (-(α : ℝ)) * (k * r ^ (α : ℝ))) :=
      le_mul_of_one_le_right (by positivity) h1
    have h7 : 0 ≤ (M / 2 + (2 * k * N + C * (1 + 5 * Lam) * k * (N + T)) * d ^ (-(α : ℝ))) *
        r ^ (α : ℝ) := by positivity
    calc _ ≤ 2 * T * (d ^ (-(α : ℝ)) * (k * r ^ (α : ℝ))) := h5.trans h6
      _ ≤ 2 * T * (d ^ (-(α : ℝ)) * (k * r ^ (α : ℝ))) + (M / 2 + (2 * k * N +
          C * (1 + 5 * Lam) * k * (N + T)) * d ^ (-(α : ℝ))) * r ^ (α : ℝ) := by linarith
      _ = _ := by ring
  · -- points at a small distance: freeze the coefficients at `x`
    have hsub : ball x (3 * K * r) ⊆ ball x₀ (s + d) := fun z hz => by
      have h1 := dist_triangle z x x₀
      rw [mem_ball] at hz hx ⊢
      linarith
    have h1 := H (L.a x) (hL.elliptic x (hss hx)) (hL.trace_le (hss hx)) u x y M
      ((N + 5 * Lam * T) * (k * r ^ (α : ℝ))) (hu.mono hsub)
      (fun z hz w hw => hD z (hsub hz) w (hsub hw)) (fun z hz => ?_) hM (by positivity)
    · have h2 : (N : ℝ) + 5 * Lam * T ≤ (1 + 5 * Lam) * (N + T) := by
        have h3 : 0 ≤ 5 * (Lam : ℝ) * N := by positivity
        linarith
      have h4 : 0 ≤ 2 * k * (N + T) * d ^ (-(α : ℝ)) * r ^ (α : ℝ) := by positivity
      calc _ ≤ M * r ^ (α : ℝ) / 2 + C * ((N + 5 * Lam * T) * (k * r ^ (α : ℝ))) := h1
        _ ≤ M * r ^ (α : ℝ) / 2 + C * ((1 + 5 * Lam) * (N + T) * (k * r ^ (α : ℝ))) := by gcongr
        _ ≤ M * r ^ (α : ℝ) / 2 +
            C * ((1 + 5 * Lam) * (N + T) * (k * r ^ (α : ℝ))) * d ^ (-(α : ℝ)) :=
          add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hdα)
        _ ≤ M * r ^ (α : ℝ) / 2 +
            C * ((1 + 5 * Lam) * (N + T) * (k * r ^ (α : ℝ))) * d ^ (-(α : ℝ)) +
              2 * k * (N + T) * d ^ (-(α : ℝ)) * r ^ (α : ℝ) := by linarith
        _ = _ := by ring
    · refine (abs_frozen_le hα' (hcase.trans hd1) (hL.mono hsub) (hu.mono hsub)
        (fun w hw => h₀ w (hsub hw)) (fun w hw => h₁ w (hsub hw)) (fun w hw => h₂ w (hsub hw))
        (hN.mono hsub) hz).trans ?_
      rw [← Real.mul_rpow (by positivity) hr0]
      gcongr
      exact (mem_ball_iff_norm.1 hz).le

/-- **Interior Schauder estimate.** Given the constant of ellipticity `lam`, the bound `Lam` of the
coefficients and of their Hölder constants, and the exponent `0 < α < 1`, there is `C` such that for
every ball of radius `ρ ≤ 1` and every `u` which is `C²` there, with `|u| ≤ S`, and such that `N`
bounds `L u` and its Hölder constant: on the ball of radius `ρ / 2` the first and second derivatives
of `u` and the Hölder constant of the second one are at most `C ρ ^ (-(2 + α)) (S + N)`. Only for
the Hölder constant and the term with `S` is this the power given by scaling; for the other terms
smaller powers of `1 / ρ` would do.

`D² u` is assumed to be Hölder continuous, with any constants, on the smaller concentric balls. -/
theorem exists_interior_estimate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hl : 0 < lam) (Lam : ℝ≥0) (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ≥0, ∀ (L : SecondOrderOp E) (x₀ : E) (ρ S N : ℝ≥0) (u : E → ℝ), 0 < ρ → ρ ≤ 1 →
      L.IsHolderElliptic lam Lam α (ball x₀ ρ) → ContDiffOn ℝ 2 u (ball x₀ ρ) →
      (∀ s < (ρ : ℝ), ∃ M, HolderOnWith M α (fderiv ℝ (fderiv ℝ u)) (ball x₀ s)) →
      (∀ x ∈ ball x₀ ρ, |u x| ≤ S) → (∀ x ∈ ball x₀ ρ, |L.app u x| ≤ N) →
      HolderOnWith N α (L.app u) (ball x₀ ρ) →
      (∀ x ∈ ball x₀ (ρ / 2), ‖fderiv ℝ u x‖ ≤ C * ρ ^ (-(2 + α : ℝ)) * (S + N)) ∧
      (∀ x ∈ ball x₀ (ρ / 2), ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * ρ ^ (-(2 + α : ℝ)) * (S + N)) ∧
      HolderOnWith (C * ρ ^ (-(2 + α : ℝ)) * (S + N)) α (fderiv ℝ (fderiv ℝ u))
        (ball x₀ (ρ / 2)) := by
  have hα0 : (0 : ℝ) < α := hα
  obtain ⟨A, hA0, hA⟩ := exists_step E hl Lam hα hα'
  obtain ⟨C₁, hC₁⟩ := exists_const_of_le_mul_add_rpow (θ := 3 / 4) (p := 2 + α) (by norm_num)
    (by norm_num) (by positivity)
  -- the choice of `κ`
  obtain ⟨κ, ⟨hκ0, hκ1⟩, hκ⟩ : ∃ κ ∈ Ioo (0 : ℝ) 1, A * κ ^ (α : ℝ) ≤ 1 / 4 := by
    have h1 : Tendsto (fun κ : ℝ => A * κ ^ (α : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : ContinuousAt (fun κ : ℝ => A * κ ^ (α : ℝ)) 0 :=
        continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hα0.le))
      have h3 := h2.tendsto
      simp only [mul_zero, Real.zero_rpow hα0.ne'] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h4 : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    obtain ⟨κ, h5, h6⟩ :=
      (h4.and (h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
    exact ⟨κ, h5, h6⟩
  set A' := (A + 4 * A / κ ^ 2) * 3 ^ (2 + α : ℝ) with hA'
  have hA'0 : 0 ≤ A' := by positivity
  set C₂ := |C₁| * A' * 8 ^ (2 + α : ℝ) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨⟨C₂ + 64, by positivity⟩, ?_⟩
  intro L x₀ ρ S N u hρ hρ1 hL hu hmem hS hN hNh
  have hρ0 : (0 : ℝ) < ρ := hρ
  have hρ1' : (ρ : ℝ) ≤ 1 := hρ1
  set D := fderiv ℝ (fderiv ℝ u) with hD
  -- the least Hölder constant on `ball x₀ s`
  set M : ℝ → ℝ := fun s => nnHolderNorm α ((ball x₀ s).domRestrict D) with hM
  have hMh : ∀ s < (ρ : ℝ), HolderOnWith (nnHolderNorm α ((ball x₀ s).domRestrict D)) α D
      (ball x₀ s) := fun s hs => by
    obtain ⟨M', hM'⟩ := hmem s hs
    exact HolderWith.restrict_iff.1 (HolderWith.restrict_iff.2 hM').memHolder.holderWith
  have hMh' : ∀ s < (ρ : ℝ), ∀ z ∈ ball x₀ s, ∀ w ∈ ball x₀ s,
      ‖D z - D w‖ ≤ M s * ‖z - w‖ ^ (α : ℝ) := fun s hs z hz w hw => by
    rw [← dist_eq_norm z w]
    exact holderOnWith_iff_norm_sub_le.1 (hMh s hs) z hz w hw
  have hMle : ∀ s < (ρ : ℝ), ∀ M' : ℝ, 0 ≤ M' → (∀ z ∈ ball x₀ s, ∀ w ∈ ball x₀ s,
      ‖D z - D w‖ ≤ M' * ‖z - w‖ ^ (α : ℝ)) → M s ≤ M' := fun s hs M' hM'0 hM' => by
    have h1 : HolderOnWith ⟨M', hM'0⟩ α D (ball x₀ s) :=
      holderOnWith_iff_norm_sub_le.2 fun z hz w hw => by rw [dist_eq_norm]; exact hM' z hz w hw
    exact NNReal.coe_le_coe.2 (HolderWith.restrict_iff.2 h1).nnholderNorm_le
  have hM0 : ∀ s, 0 ≤ M s := fun s => NNReal.coe_nonneg _
  -- the interpolation inequalities
  have hint : ∀ t < (ρ : ℝ), ∀ μ, 0 < μ → μ ≤ 1 → ∀ z, ball z μ ⊆ ball x₀ t →
      |u z| ≤ 4 * S / μ ^ 2 + M t * μ ^ (α : ℝ) ∧
      ‖fderiv ℝ u z‖ ≤ 4 * S / μ ^ 2 + M t * μ ^ (α : ℝ) ∧
      ‖D z‖ ≤ 4 * S / μ ^ 2 + M t * μ ^ (α : ℝ) := by
    intro t ht μ hμ hμ1 z hz
    have hzt : z ∈ ball x₀ t := hz (mem_ball_self hμ)
    have hsub : ball z μ ⊆ ball x₀ ρ := hz.trans (ball_subset_ball ht.le)
    have h1 : ∀ w ∈ ball z μ, ‖D w - D z‖ ≤ M t * ‖w - z‖ ^ (α : ℝ) := fun w hw =>
      hMh' t ht w (hz hw) z hzt
    have h2 := norm_fderiv_fderiv_le_interp hμ (hM0 t) hα0.le (hu.mono hsub)
      (fun w hw => hS w (hsub hw)) h1
    have h3 := norm_fderiv_le_interp hμ (hM0 t) hα0.le (hu.mono hsub)
      (fun w hw => hS w (hsub hw)) h1
    have hS0 : (0 : ℝ) ≤ S := S.2
    have hMμ : 0 ≤ M t * μ ^ (α : ℝ) := mul_nonneg (hM0 t) (Real.rpow_nonneg hμ.le _)
    have h4 : (S : ℝ) ≤ S / μ := by
      rw [le_div_iff₀ hμ]; exact mul_le_of_le_one_right hS0 hμ1
    have h5 : (S : ℝ) / μ ≤ 4 * S / μ ^ 2 := by
      rw [div_le_div_iff₀ hμ (by positivity)]
      nlinarith [mul_nonneg hS0 hμ.le, mul_nonneg (mul_nonneg hS0 hμ.le) (sub_nonneg.2 hμ1)]
    have h6 : μ ^ (1 + (α : ℝ)) ≤ μ ^ (α : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hμ hμ1 (by linarith)
    have h7 := mul_le_mul_of_nonneg_left h6 (hM0 t)
    exact ⟨(hS z (hsub (mem_ball_self hμ))).trans (by linarith), by linarith, h2⟩
  -- the inequality to iterate
  have hiter : ∀ s ∈ Icc (3 / 4 * ρ : ℝ) (7 / 8 * ρ), ∀ t ∈ Icc (3 / 4 * ρ : ℝ) (7 / 8 * ρ),
      s < t → M s ≤ 3 / 4 * M t + A' * (S + N) * (t - s) ^ (-(2 + α : ℝ)) + 0 := by
    intro s hs t ht hst
    have htρ : t < ρ := by linarith [ht.2]
    set d := (t - s) / 3 with hd
    have hd0 : 0 < d := by rw [hd]; linarith
    have hd1 : d ≤ 1 := by rw [hd]; linarith [ht.2, hs.1]
    set μ := κ * d with hμ
    have hμ0 : 0 < μ := by positivity
    have hμd : μ ≤ d := mul_le_of_le_one_left hd0.le hκ1.le
    set T := 4 * S / μ ^ 2 + M t * μ ^ (α : ℝ) with hT
    have hT0 : 0 ≤ T := by have := hM0 t; positivity
    have hjet : ∀ z ∈ ball x₀ (s + d), |u z| ≤ T ∧ ‖fderiv ℝ u z‖ ≤ T ∧ ‖D z‖ ≤ T := by
      intro z hz
      refine hint t htρ μ hμ0 (hμd.trans hd1) z fun w hw => ?_
      have h1 := dist_triangle w z x₀
      rw [mem_ball] at hw hz ⊢
      have : t = s + 3 * d := by rw [hd]; ring
      linarith
    have hsub : ball x₀ (s + d) ⊆ ball x₀ t := ball_subset_ball (by rw [hd]; linarith)
    have hsubρ : ball x₀ (s + d) ⊆ ball x₀ ρ := hsub.trans (ball_subset_ball htρ.le)
    have hdα : 0 < d ^ (-(α : ℝ)) := Real.rpow_pos_of_pos hd0 _
    have h1 := hMle s (hst.trans htρ) (M t / 2 + A * d ^ (-(α : ℝ)) * (N + T))
      (by have := hM0 t; positivity)
      (hA L x₀ s d (M t) T N u hd0 hd1 (hM0 t) (hL.mono hsubρ) (hu.mono hsubρ)
        (fun z hz w hw => hMh' t htρ z (hsub hz) w (hsub hw)) (fun z hz => (hjet z hz).1)
        (fun z hz => (hjet z hz).2.1) (fun z hz => (hjet z hz).2.2) (hNh.mono hsubρ))
    -- the terms on the right side
    have h2 : d ^ (-(2 + α : ℝ)) = 3 ^ (2 + α : ℝ) * (t - s) ^ (-(2 + α : ℝ)) := by
      rw [hd, Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
        div_inv_eq_mul, mul_comm]
    have h3 : d ^ (-(2 + α : ℝ)) = d ^ (-(α : ℝ)) / d ^ 2 := by
      rw [neg_add, add_comm, Real.rpow_add hd0, Real.rpow_neg hd0.le 2, div_eq_mul_inv]
      norm_num
    have h4 : A * d ^ (-(α : ℝ)) * (M t * μ ^ (α : ℝ)) = A * κ ^ (α : ℝ) * M t := by
      have h5 : d ^ (-(α : ℝ)) * d ^ (α : ℝ) = 1 := by rw [← Real.rpow_add hd0]; simp
      rw [hμ, Real.mul_rpow hκ0.le hd0.le]
      linear_combination (A * M t * κ ^ (α : ℝ)) * h5
    have h6 : A * κ ^ (α : ℝ) * M t ≤ 1 / 4 * M t := mul_le_mul_of_nonneg_right hκ (hM0 t)
    have h7 : A * d ^ (-(α : ℝ)) * (4 * S / μ ^ 2) =
        4 * A / κ ^ 2 * S * d ^ (-(2 + α : ℝ)) := by
      rw [h3, hμ]; field_simp
    have h8 : d ^ (-(α : ℝ)) ≤ d ^ (-(2 + α : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by linarith)
    have h9 : A * d ^ (-(α : ℝ)) * N ≤ A * N * d ^ (-(2 + α : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h8 (mul_nonneg hA0 N.coe_nonneg)
      linarith
    have h10 : 0 ≤ (4 * A / κ ^ 2 * N + A * S) * d ^ (-(2 + α : ℝ)) := by
      have := Real.rpow_nonneg hd0.le (-(2 + α : ℝ))
      positivity
    have h11 : A' * (S + N) * (t - s) ^ (-(2 + α : ℝ)) =
        (A + 4 * A / κ ^ 2) * (S + N) * d ^ (-(2 + α : ℝ)) := by
      rw [h2, hA']; ring
    rw [h11]
    calc M s ≤ M t / 2 + A * d ^ (-(α : ℝ)) * (N + T) := h1
      _ = M t / 2 + A * d ^ (-(α : ℝ)) * N + A * d ^ (-(α : ℝ)) * (4 * S / μ ^ 2) +
          A * d ^ (-(α : ℝ)) * (M t * μ ^ (α : ℝ)) := by rw [hT]; ring
      _ ≤ _ := by
          rw [h4, h7]
          linarith
  have hmono : ∀ s ∈ Icc (3 / 4 * ρ : ℝ) (7 / 8 * ρ), M s ≤ M (7 / 8 * ρ) := fun s hs =>
    hMle s (by linarith [hs.2]) _ (hM0 _) fun z hz w hw =>
      hMh' _ (by linarith) z (ball_subset_ball hs.2 hz) w (ball_subset_ball hs.2 hw)
  have hfin := hC₁ M (3 / 4 * ρ) (7 / 8 * ρ) (A' * (S + N)) 0 (M (7 / 8 * ρ)) (by linarith)
    (by positivity) le_rfl hmono hiter
  set P := (ρ : ℝ) ^ (-(2 + α : ℝ)) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hρ0 _
  have hMfin : M (3 / 4 * ρ) ≤ C₂ * P * (S + N) := by
    have h1 : (7 / 8 * ρ - 3 / 4 * ρ : ℝ) ^ (-(2 + α : ℝ)) = 8 ^ (2 + α : ℝ) * P := by
      rw [show (7 / 8 * ρ - 3 / 4 * ρ : ℝ) = ρ / 8 by ring,
        Real.div_rpow hρ0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8),
        div_inv_eq_mul, mul_comm]
    rw [h1, add_zero] at hfin
    calc M (3 / 4 * ρ) ≤ C₁ * (A' * (S + N) * (8 ^ (2 + α : ℝ) * P)) := hfin
      _ ≤ |C₁| * (A' * (S + N) * (8 ^ (2 + α : ℝ) * P)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = _ := by rw [hC₂]; ring
  -- the derivatives at the points of the ball of radius `ρ / 2`
  have hder : ∀ x ∈ ball x₀ (ρ / 2 : ℝ), ‖fderiv ℝ u x‖ ≤ (C₂ + 64) * P * (S + N) ∧
      ‖D x‖ ≤ (C₂ + 64) * P * (S + N) := by
    intro x hx
    have h1 := hint (3 / 4 * ρ) (by linarith) (ρ / 4) (by positivity) (by linarith) x
      fun w hw => by
        have h1 := dist_triangle w x x₀
        rw [mem_ball] at hw hx ⊢
        linarith
    have h2 : (ρ / 4 : ℝ) ^ (α : ℝ) ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) α.2
    have h3 : M (3 / 4 * ρ) * (ρ / 4 : ℝ) ^ (α : ℝ) ≤ C₂ * P * (S + N) :=
      (mul_le_of_le_one_right (hM0 _) h2).trans hMfin
    have h4 : 1 / (ρ : ℝ) ^ 2 ≤ P := by
      have h5 : (ρ : ℝ) ^ (-2 : ℝ) ≤ P :=
        Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1' (by linarith)
      rwa [Real.rpow_neg hρ0.le, Real.rpow_two, ← one_div] at h5
    have h6 : 4 * (S : ℝ) / (ρ / 4) ^ 2 ≤ 64 * P * (S + N) := by
      calc 4 * (S : ℝ) / (ρ / 4) ^ 2 = 64 * S * (1 / (ρ : ℝ) ^ 2) := by field_simp; ring
        _ ≤ 64 * S * P := by gcongr
        _ ≤ 64 * S * P + 64 * P * N := le_add_of_nonneg_right (by positivity)
        _ = _ := by ring
    exact ⟨h1.2.1.trans (by linarith), h1.2.2.trans (by linarith)⟩
  refine ⟨fun x hx => (hder x hx).1, fun x hx => (hder x hx).2, ?_⟩
  refine holderOnWith_iff_norm_sub_le.2 fun z hz w hw => ?_
  have hsub : ball x₀ (ρ / 2 : ℝ) ⊆ ball x₀ (3 / 4 * ρ : ℝ) := ball_subset_ball (by linarith)
  have h1 := hMh' (3 / 4 * ρ) (by linarith) z (hsub hz) w (hsub hw)
  rw [dist_eq_norm]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
  refine hMfin.trans ?_
  push_cast
  change C₂ * P * (S + N) ≤ (C₂ + 64) * P * (S + N)
  gcongr
  linarith

/-- **Schauder estimate at a fixed distance from the boundary.** The constant `C` depends on `lam`,
`Lam`, `α` and on the radius `r`, but not on `K`, `Ω`, the operator and the function. -/
theorem exists_estimate_of_ball_subset (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hl : 0 < lam) (Lam : ℝ≥0) (hα : 0 < α) (hα' : α < 1) {r : ℝ≥0}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ C : ℝ≥0, ∀ (Ω K : Set E), (∀ x ∈ K, ball x r ⊆ Ω) → ∀ (L : SecondOrderOp E) (S N : ℝ≥0)
      (u : E → ℝ), L.IsHolderElliptic lam Lam α Ω → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, ∃ δ > 0, ∃ M : ℝ≥0, HolderOnWith M α (fderiv ℝ (fderiv ℝ u)) (ball x δ)) →
      (∀ x ∈ Ω, |u x| ≤ S) → (∀ x ∈ Ω, |L.app u x| ≤ N) → HolderOnWith N α (L.app u) Ω →
      (∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ C * (S + N)) ∧
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + N)) ∧
      HolderOnWith (C * (S + N)) α (fderiv ℝ (fderiv ℝ u)) K := by
  obtain ⟨C, hC⟩ := exists_interior_estimate E hl Lam hα hα'
  set P := C * r ^ (-(2 + α : ℝ)) with hP
  set q := 2 * (r / 2) ^ (-(α : ℝ)) with hq
  have hr2 : 0 < r / 2 := by positivity
  refine ⟨P * (1 + q), ?_⟩
  intro Ω K hKΩ L S N u hL hu hmem hS hN hNh
  have h := fun x (hx : x ∈ K) => hC L x r S N u hr hr1 (hL.mono (hKΩ x hx)) (hu.mono (hKΩ x hx))
    (fun s hs => by
      obtain ⟨M, hM⟩ := (isCompact_closedBall x s).exists_holderOnWith hα fun y hy =>
        hmem y (hKΩ x hx (closedBall_subset_ball hs hy))
      exact ⟨M, hM.mono ball_subset_closedBall⟩)
    (fun y hy => hS y (hKΩ x hx hy)) (fun y hy => hN y (hKΩ x hx hy)) (hNh.mono (hKΩ x hx))
  have hx0 : ∀ x : E, x ∈ ball x (r / 2 : ℝ) := fun x => mem_ball_self (by exact_mod_cast hr2)
  have hle : (P : ℝ) * (S + N) ≤ (P * (1 + q) : ℝ≥0) * (S + N) := by
    push_cast
    have : 0 ≤ (P : ℝ) * q * (S + N) := by positivity
    linarith
  have hP' : (P : ℝ) = C * (r : ℝ) ^ (-(2 + α : ℝ)) := by rw [hP]; push_cast; rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_, holderOnWith_iff_norm_sub_le.2 fun x hx y hy => ?_⟩
  · refine le_trans ?_ hle
    rw [hP']
    exact (h x hx).1 x (hx0 x)
  · refine le_trans ?_ hle
    rw [hP']
    exact (h x hx).2.1 x (hx0 x)
  have hd : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  rcases lt_or_ge (dist x y) (r / 2) with hxy | hxy
  · refine (holderOnWith_iff_norm_sub_le.1 (h x hx).2.2 x (hx0 x) y
      (by rwa [mem_ball, dist_comm])).trans (mul_le_mul_of_nonneg_right ?_ hd)
    push_cast
    push_cast at hle
    rw [hP'] at hle ⊢
    exact hle
  · have h1 : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ 2 * (P * (S + N)) := by
      refine (norm_sub_le _ _).trans ?_
      have h2 := (h x hx).2.1 x (hx0 x)
      have h3 := (h y hy).2.1 y (hx0 y)
      rw [← hP'] at h2 h3
      linarith
    have hr2' : (0 : ℝ) < r / 2 := by exact_mod_cast hr2
    have h2 : (2 : ℝ) ≤ q * dist x y ^ (α : ℝ) := by
      have h3 : (1 : ℝ) = (r / 2 : ℝ) ^ (-(α : ℝ)) * (r / 2 : ℝ) ^ (α : ℝ) := by
        rw [← Real.rpow_add hr2']; simp
      have h4 : (r / 2 : ℝ) ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) := Real.rpow_le_rpow hr2'.le hxy α.2
      have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hr2'.le (-(α : ℝ)))
      rw [← h3] at h5
      rw [hq]
      push_cast
      linarith
    have hPS : 0 ≤ (P : ℝ) * (S + N) := by positivity
    push_cast
    calc ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ 2 * (P * (S + N)) := h1
      _ ≤ q * dist x y ^ (α : ℝ) * (P * (S + N)) := mul_le_mul_of_nonneg_right h2 hPS
      _ ≤ q * dist x y ^ (α : ℝ) * (P * (S + N)) + P * (S + N) * dist x y ^ (α : ℝ) :=
          le_add_of_nonneg_right (mul_nonneg hPS hd)
      _ = _ := by ring

/-- **Schauder estimate on the whole space.** -/
theorem exists_global_estimate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hl : 0 < lam) (Lam : ℝ≥0) (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ≥0, ∀ (L : SecondOrderOp E) (S N : ℝ≥0) (u : E → ℝ),
      L.IsHolderElliptic lam Lam α univ → ContDiff ℝ 2 u →
      (∀ x, ∃ δ > 0, ∃ M : ℝ≥0, HolderOnWith M α (fderiv ℝ (fderiv ℝ u)) (ball x δ)) →
      (∀ x, |u x| ≤ S) → (∀ x, |L.app u x| ≤ N) → HolderWith N α (L.app u) →
      (∀ x, ‖fderiv ℝ u x‖ ≤ C * (S + N)) ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + N)) ∧
      HolderWith (C * (S + N)) α (fderiv ℝ (fderiv ℝ u)) := by
  obtain ⟨C, hC⟩ := exists_estimate_of_ball_subset E hl Lam hα hα' one_pos le_rfl
  refine ⟨C, fun L S N u hL hu hmem hS hN hNh => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hC univ univ (fun _ _ => subset_univ _) L S N u hL hu.contDiffOn
    (fun x _ => hmem x) (fun x _ => hS x) (fun x _ => hN x) (holderOnWith_univ.2 hNh)
  exact ⟨fun x => h1 x (mem_univ x), fun x => h2 x (mem_univ x), holderOnWith_univ.1 h3⟩

/-- **Schauder estimate on compact subsets.** The constant does not depend on the operator and the
function. -/
theorem exists_local_estimate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hl : 0 < lam) (Lam : ℝ≥0) (hα : 0 < α) (hα' : α < 1) {Ω K : Set E}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ (L : SecondOrderOp E) (S N : ℝ≥0) (u : E → ℝ),
      L.IsHolderElliptic lam Lam α Ω → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, ∃ δ > 0, ∃ M : ℝ≥0, HolderOnWith M α (fderiv ℝ (fderiv ℝ u)) (ball x δ)) →
      (∀ x ∈ Ω, |u x| ≤ S) → (∀ x ∈ Ω, |L.app u x| ≤ N) → HolderOnWith N α (L.app u) Ω →
      (∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ C * (S + N)) ∧
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + N)) ∧
      HolderOnWith (C * (S + N)) α (fderiv ℝ (fderiv ℝ u)) K := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hr : 0 < min δ.toNNReal 1 := lt_min (Real.toNNReal_pos.2 hδ) one_pos
  obtain ⟨C, hC⟩ := exists_estimate_of_ball_subset E hl Lam hα hα' hr (min_le_right _ _)
  refine ⟨C, hC Ω K fun x hx => ?_⟩
  refine (ball_subset_ball ?_).trans ((ball_subset_thickening hx δ).trans
    ((thickening_subset_cthickening δ K).trans hδΩ))
  rw [NNReal.coe_min, Real.coe_toNNReal _ hδ.le]
  exact min_le_left _ _

/-! ### Examples -/

section Examples

open EllipticFunctional

variable [FiniteDimensional ℝ E]

/-- The Laplacian satisfies the conditions, with a bound of the coefficients that depends only on
the dimension. -/
theorem isHolderElliptic_laplacian (s : Set E) (α : ℝ≥0) :
    (laplacian E).IsHolderElliptic 1 ‖laplace E‖₊ α s where
  elliptic _ _ := ellipticFunctional_laplace
  norm_a_le _ _ := le_rfl
  norm_b_le _ _ := by simp [laplacian]
  abs_c_le _ _ := by simp [laplacian]
  holder_a := holderOnWith_iff_norm_sub_le.2 fun x _ y _ => by
    simp only [laplacian, sub_self, norm_zero]; positivity
  holder_b := holderOnWith_iff_norm_sub_le.2 fun x _ y _ => by
    simp only [laplacian, sub_self, norm_zero]; positivity
  holder_c := holderOnWith_iff_norm_sub_le.2 fun x _ y _ => by
    simp only [laplacian, sub_self, norm_zero]; positivity

omit [FiniteDimensional ℝ E] in
/-- The second derivative of `x ↦ ℓ x ^ 2 - m x ^ 2` for covectors `ℓ`, `m`. -/
theorem fderiv_fderiv_sq_sub_sq (ℓ m : E →L[ℝ] ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ fun x => ℓ x ^ 2 - m x ^ 2) x =
      (2 : ℝ) • (ℓ.smulRight ℓ - m.smulRight m) := by
  have h1 : (fderiv ℝ fun x => ℓ x ^ 2 - m x ^ 2) =
      fun x => ((2 : ℝ) • (ℓ.smulRight ℓ - m.smulRight m)) x := by
    funext y
    rw [((ℓ.hasFDerivAt.pow 2).fun_sub (m.hasFDerivAt.pow 2)).fderiv]
    ext v
    simp
    ring
  rw [h1]
  exact ContinuousLinearMap.fderiv _

/-- The interior estimate for the harmonic function `u x = ℓ x ^ 2 - m x ^ 2`, `‖ℓ‖ = ‖m‖ = 1`, on
the ball of radius `ρ` about `0`: here `S = ρ ^ 2` and `N = 0`. For a unit vector `e` with
`ℓ e = 1`, `m e = 0` the second derivative in the direction `e` is `2` for every `ρ`, and the right
side is `C ρ ^ (-(2 + α)) ρ ^ 2`, with one constant `C` for all `ρ`. A bound `C ρ ^ (-p) (S + N)`
with `p < 2` would be false. -/
example (hα : 0 < α) (hα' : α < 1) {ℓ m : E →L[ℝ] ℝ} (hℓ : ‖ℓ‖ = 1) (hm : ‖m‖ = 1) {e : E}
    (he : ‖e‖ = 1) (hℓe : ℓ e = 1) (hme : m e = 0) : ∃ C : ℝ≥0, ∀ ρ : ℝ≥0, 0 < ρ → ρ ≤ 1 →
      fderiv ℝ (fderiv ℝ fun x => ℓ x ^ 2 - m x ^ 2) 0 e e = 2 ∧
      (2 : ℝ) ≤ C * (ρ : ℝ) ^ (-(2 + α : ℝ)) * (ρ : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := exists_interior_estimate E one_pos ‖laplace E‖₊ hα hα'
  refine ⟨C, fun ρ hρ hρ1 => ?_⟩
  have h1 : fderiv ℝ (fderiv ℝ fun x => ℓ x ^ 2 - m x ^ 2) 0 e e = 2 := by
    rw [fderiv_fderiv_sq_sub_sq]
    simp [hℓe, hme]
  refine ⟨h1, ?_⟩
  have h2 : (laplacian E).app (fun x => ℓ x ^ 2 - m x ^ 2) = fun _ => 0 := by
    funext x
    simp only [app, laplacian, fderiv_fderiv_sq_sub_sq, map_smul, map_zero, zero_mul, add_zero]
    rw [bilinFunctional_sub, laplace_smulRight, laplace_smulRight, hℓ, hm, sub_self, smul_zero]
  have hbound : ∀ x ∈ ball (0 : E) ρ, |ℓ x ^ 2 - m x ^ 2| ≤ (ρ ^ 2 : ℝ≥0) := fun x hx => by
    have h3 : ∀ k : E →L[ℝ] ℝ, ‖k‖ = 1 → k x ^ 2 ≤ (ρ : ℝ) ^ 2 := fun k hk => by
      have h4 := k.le_opNorm x
      rw [hk, one_mul, Real.norm_eq_abs] at h4
      rw [← sq_abs]
      have h5 : ‖x‖ < ρ := mem_ball_zero_iff.1 hx
      gcongr
      exact h4.trans h5.le
    push_cast
    exact abs_le.2 ⟨by linarith [h3 m hm, sq_nonneg (ℓ x)], by linarith [h3 ℓ hℓ, sq_nonneg (m x)]⟩
  obtain ⟨-, h3, -⟩ := hC (laplacian E) 0 ρ (ρ ^ 2) 0 (fun x => ℓ x ^ 2 - m x ^ 2) hρ hρ1
    (isHolderElliptic_laplacian _ α) ((ℓ.contDiff.pow 2).sub (m.contDiff.pow 2)).contDiffOn
    (fun s _ => ⟨0, holderOnWith_iff_norm_sub_le.2 fun x _ y _ => by
      rw [fderiv_fderiv_sq_sub_sq, fderiv_fderiv_sq_sub_sq, sub_self, norm_zero]; positivity⟩)
    hbound (fun x _ => by rw [h2]; simp)
    (holderOnWith_iff_norm_sub_le.2 fun x _ y _ => by rw [h2]; simp)
  have h4 := h3 0 (mem_ball_self (by positivity))
  have h5 := (fderiv ℝ (fderiv ℝ fun x => ℓ x ^ 2 - m x ^ 2) 0).le_opNorm₂ e e
  rw [h1, he, mul_one, mul_one, Real.norm_of_nonneg zero_le_two] at h5
  simpa using h5.trans h4

/-- The global estimate for the functions `u x = cos (k ℓ x)`, `‖ℓ‖ = 1`, `k ≥ 1`, on the whole
space: `|u| ≤ 1`, and `N = 2 k ^ (2 + α)` bounds `Δ u = -k ^ 2 u` and its Hölder constant. The norm
of the second derivative at `0` is `k ^ 2`, and the right side is `C (1 + 2 k ^ (2 + α))`, with one
constant `C` for all `k`. -/
example (hα : 0 < α) (hα' : α < 1) {ℓ : E →L[ℝ] ℝ} (hℓ : ‖ℓ‖ = 1) :
    ∃ C : ℝ≥0, ∀ k : ℝ≥0, 1 ≤ k →
      ‖fderiv ℝ (fderiv ℝ fun x => Real.cos (((k : ℝ) • ℓ) x)) 0‖ = (k : ℝ) ^ 2 ∧
      (k : ℝ) ^ 2 ≤ C * (1 + 2 * (k : ℝ) ^ (2 + α : ℝ)) := by
  obtain ⟨C, hC⟩ := exists_global_estimate E one_pos ‖laplace E‖₊ hα hα'
  refine ⟨C, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := hk
  have hk0 : (0 : ℝ) < k := one_pos.trans_le hk1
  set m : E →L[ℝ] ℝ := (k : ℝ) • ℓ with hm
  have hmn : ‖m‖ = k := by rw [hm, norm_smul, hℓ, mul_one, Real.norm_of_nonneg hk0.le]
  have h1 : ‖fderiv ℝ (fderiv ℝ fun x => Real.cos (m x)) 0‖ = (k : ℝ) ^ 2 := by
    rw [fderiv_fderiv_cos_clm, norm_smul, ContinuousLinearMap.norm_smulRight_apply, hmn]
    simp
    ring
  have hkα : (k : ℝ) ^ (2 + α : ℝ) = (k : ℝ) ^ 2 * (k : ℝ) ^ (α : ℝ) := by
    rw [Real.rpow_add hk0, Real.rpow_two]
  have hkα1 : 1 ≤ (k : ℝ) ^ (α : ℝ) := Real.one_le_rpow hk1 α.2
  have hle : ∀ x y : E,
      |Real.cos (m x) - Real.cos (m y)| ≤ 2 * ((k : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ)) :=
    fun x y => by
      refine (abs_cos_sub_cos_le_rpow hα' _ _).trans ?_
      rw [← Real.mul_rpow hk0.le dist_nonneg]
      have h2 := m.le_opNorm (x - y)
      rw [hmn, map_sub, Real.norm_eq_abs, ← dist_eq_norm] at h2
      gcongr
  have happ : (laplacian E).app (fun x => Real.cos (m x)) =
      fun x => -(k : ℝ) ^ 2 * Real.cos (m x) := by
    funext x
    simp only [app, laplacian, fderiv_fderiv_cos_clm, map_smul, map_zero, zero_mul, add_zero]
    rw [laplace_smulRight, hmn, smul_eq_mul]
    ring
  obtain ⟨-, h2, -⟩ := hC (laplacian E) 1 (2 * k ^ (2 + α : ℝ)) (fun x => Real.cos (m x))
    (isHolderElliptic_laplacian _ α) (Real.contDiff_cos.comp m.contDiff)
    (fun x => ⟨1, one_pos, k ^ 2 * (2 * k ^ (α : ℝ)), holderOnWith_iff_norm_sub_le.2
      fun x _ y _ => by
        have h3 : -Real.cos (m x) • m.smulRight m - -Real.cos (m y) • m.smulRight m =
            (Real.cos (m y) - Real.cos (m x)) • m.smulRight m := by
          rw [← sub_smul]; congr 1; ring
        rw [fderiv_fderiv_cos_clm, fderiv_fderiv_cos_clm, h3, norm_smul,
          ContinuousLinearMap.norm_smulRight_apply, hmn, Real.norm_eq_abs, abs_sub_comm]
        push_cast
        calc |Real.cos (m x) - Real.cos (m y)| * ((k : ℝ) * k)
            ≤ 2 * ((k : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ)) * ((k : ℝ) * k) := by
              gcongr; exact hle x y
          _ = _ := by ring⟩)
    (fun x => by simpa using Real.abs_cos_le_one (m x))
    (fun x => by
      rw [happ, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      push_cast
      rw [hkα]
      have h3 : (k : ℝ) ^ 2 * |Real.cos (m x)| ≤ (k : ℝ) ^ 2 * 1 := by
        gcongr; exact Real.abs_cos_le_one _
      have h4 : (k : ℝ) ^ 2 * 1 ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ (α : ℝ) := by gcongr
      have h5 : 0 ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ (α : ℝ) := by positivity
      linarith)
    (holderWith_iff_norm_sub_le.2 fun x y => by
      rw [happ]
      simp only [← mul_sub]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      push_cast
      rw [hkα]
      calc (k : ℝ) ^ 2 * |Real.cos (m x) - Real.cos (m y)|
          ≤ (k : ℝ) ^ 2 * (2 * ((k : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ))) := by
            gcongr; exact hle x y
        _ = _ := by ring)
  refine ⟨h1, ?_⟩
  have h3 := h2 0
  rw [h1] at h3
  simpa using h3

end Examples

end SecondOrderOp
