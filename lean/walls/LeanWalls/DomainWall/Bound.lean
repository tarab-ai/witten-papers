/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanWalls.DomainWall.Approx

/-!
# Lemma 3.2: the bound for `g_R`

Context: pure mathematics (an elliptic equation of Monge-Ampere type, maximum principles).
Paper: `papers/domain-wall/domain-wall.tex`, Lemma 3.2 (label `l2`).

* `lemma_3_2`: `|v|² < e^{2h/a}`, `|w|² < e^{-2h/a}` and the consequences for `∇ g_R`.
* `lemma_3_2_margin`: the same with a factor `s < 1` that is explicit in `a` and `R` (this is
  stronger than the statement of the paper); `exists_margin`: such an `s` exists.

Difference to the paper: the paper counts the arcs of `∂D_R` on which `g_R - V` has a sign
(its remark (T), with sectors at a critical point and the Jordan curve theorem). Here the proof is a
maximum principle for a function of two points `z₁`, `z₂` with `h₁ < h₂`: the function
`g (z₂) - g (z₁) - S (z₁, z₂)` is not positive (`IsApprox.sub_le_ss`), where `S (z₁, z₂)` is the
maximum of `V_κ (z₂) - V_κ (z₁)` over the family `V_κ = -κ x + (a/4) (s P + κ² / (s P))` of
solutions, `P = e^{2h/a}`. The bound is the limit `z₂ → z₁`.
-/

open Filter Set Metric
open scoped Topology

namespace DomainWall

variable {a R s : ℝ} {g : Plane → ℝ} {z : Plane}

/-! ### The exponentials `P = e^{2h/a}`, `u = 1/P` -/

/-- `P = e^{2h/a}`. -/
noncomputable def pp (a h : ℝ) : ℝ := Real.exp (2 * h / a)

/-- `u = e^{-2h/a}`. -/
noncomputable def uu (a h : ℝ) : ℝ := Real.exp (-(2 * h / a))

theorem pp_pos (a h : ℝ) : 0 < pp a h := Real.exp_pos _

theorem uu_pos (a h : ℝ) : 0 < uu a h := Real.exp_pos _

theorem pp_mul_uu (a h : ℝ) : pp a h * uu a h = 1 := by
  rw [pp, uu, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem two_mul_cosh (a h : ℝ) : 2 * Real.cosh (2 * h / a) = pp a h + uu a h := by
  rw [Real.cosh_eq, pp, uu]
  ring

theorem cc_eq (a h : ℝ) : cc a h = a / 4 * (pp a h + uu a h) := by
  rw [cc, ← two_mul_cosh]
  ring

theorem hasDerivAt_pp (a h : ℝ) : HasDerivAt (pp a) (2 / a * pp a h) h := by
  have h1 : HasDerivAt (fun h : ℝ => 2 * h / a) (2 / a) h := by
    simpa using ((hasDerivAt_id h).const_mul 2).div_const a
  exact ((Real.hasDerivAt_exp _).comp h h1).congr_deriv (mul_comm _ _)

theorem hasDerivAt_uu (a h : ℝ) : HasDerivAt (uu a) (-(2 / a) * uu a h) h := by
  have h1 : HasDerivAt (fun h : ℝ => -(2 * h / a)) (-(2 / a)) h := by
    simpa using (((hasDerivAt_id h).const_mul 2).div_const a).fun_neg
  exact ((Real.hasDerivAt_exp _).comp h h1).congr_deriv (mul_comm _ _)

theorem contDiff_uu (a : ℝ) : ContDiff ℝ 2 (uu a) := by
  unfold uu
  fun_prop

theorem contDiff_pp (a : ℝ) : ContDiff ℝ 2 (pp a) := by
  unfold pp
  fun_prop

theorem pp_lt_pp (ha : 0 < a) {h h' : ℝ} (hh : h < h') : pp a h < pp a h' :=
  Real.exp_lt_exp.2 (by gcongr)

theorem uu_lt_uu (ha : 0 < a) {h h' : ℝ} (hh : h < h') : uu a h' < uu a h :=
  Real.exp_lt_exp.2 (by gcongr)

theorem pp_neg (a h : ℝ) : pp a (-h) = uu a h := by
  rw [pp, uu]
  congr 1
  ring

/-! ### The solutions `V_κ` -/

/-- `V_κ = -κ x + (a/4) (s P + κ² u / s) + C`. -/
noncomputable def vv (a s κ C : ℝ) (z : Plane) : ℝ :=
  -κ * z 0 + (a / 4 * (s * pp a (z 1) + κ ^ 2 / s * uu a (z 1)) + C)

theorem contDiff_vv (a s κ C : ℝ) : ContDiff ℝ 2 (vv a s κ C) :=
  contDiff_linear_add (φ := fun h => a / 4 * (s * pp a h + κ ^ 2 / s * uu a h) + C) (-κ)
    ((contDiff_const.mul ((contDiff_const.mul (contDiff_pp a)).add
      (contDiff_const.mul (contDiff_uu a)))).add contDiff_const)

private theorem hasDerivAt_vv₁ (ha : 0 < a) (s κ C h : ℝ) :
    HasDerivAt (fun h => a / 4 * (s * pp a h + κ ^ 2 / s * uu a h) + C)
      (2⁻¹ * (s * pp a h - κ ^ 2 / s * uu a h)) h := by
  refine ((((hasDerivAt_pp a h).const_mul s).add
    ((hasDerivAt_uu a h).const_mul (κ ^ 2 / s))).const_mul (a / 4)).add_const C |>.congr_deriv ?_
  field_simp
  ring

private theorem hasDerivAt_vv₂ (s κ h : ℝ) :
    HasDerivAt (fun h => 2⁻¹ * (s * pp a h - κ ^ 2 / s * uu a h))
      (a⁻¹ * (s * pp a h + κ ^ 2 / s * uu a h)) h := by
  refine ((((hasDerivAt_pp a h).const_mul s).sub
    ((hasDerivAt_uu a h).const_mul (κ ^ 2 / s))).const_mul 2⁻¹).congr_deriv ?_
  ring

/-- `V_κ` solves (MA). -/
theorem opE_vv (ha : 0 < a) (hs : 0 < s) (κ C : ℝ) (z : Plane) : opE a (vv a s κ C) z = 0 := by
  refine (opE_linear_add a (-κ) (hasDerivAt_vv₁ ha s κ C) (hasDerivAt_vv₂ s κ (z 1))).trans ?_
  have h1 := pp_pos a (z 1)
  have h2 := uu_pos a (z 1)
  have h3 : (-κ) ^ 2 + (2⁻¹ * (s * pp a (z 1) - κ ^ 2 / s * uu a (z 1))) ^ 2 =
      (2⁻¹ * (s * pp a (z 1) + κ ^ 2 / s * uu a (z 1))) ^ 2 := by
    have : s * pp a (z 1) * (κ ^ 2 / s * uu a (z 1)) = κ ^ 2 := by
      calc _ = s / s * κ ^ 2 * (pp a (z 1) * uu a (z 1)) := by ring
        _ = κ ^ 2 := by rw [pp_mul_uu, div_self hs.ne']; ring
    linear_combination -this
  rw [h3, Real.sqrt_sq (by positivity)]
  field_simp
  ring

theorem elliptic_vv (ha : 0 < a) (hs : 0 < s) (κ C : ℝ) (z : Plane) :
    Elliptic a (vv a s κ C) z := by
  have h1 := pp_pos a (z 1)
  have h2 := uu_pos a (z 1)
  have h3 : 0 ≤ a⁻¹ * (s * pp a (z 1) + κ ^ 2 / s * uu a (z 1)) := by positivity
  have h4 := elliptic_linear_add ha (-κ) (hasDerivAt_vv₁ ha s κ C) (hasDerivAt_vv₂ s κ (z 1)) h3
  unfold vv
  exact h4

/-! ### The function of two points -/

/-- `T = (a / 2s) (u₁ - u₂)`. -/
noncomputable def tt (a s h₁ h₂ : ℝ) : ℝ := a / (2 * s) * (uu a h₁ - uu a h₂)

/-- `S (z₁, z₂) = (a/4) s (P₂ - P₁) + (x₂ - x₁)² / (2 T)`. -/
noncomputable def ss (a s : ℝ) (z₁ z₂ : Plane) : ℝ :=
  a / 4 * s * (pp a (z₂ 1) - pp a (z₁ 1)) + (z₂ 0 - z₁ 0) ^ 2 / (2 * tt a s (z₁ 1) (z₂ 1))

theorem tt_pos (ha : 0 < a) (hs : 0 < s) {h₁ h₂ : ℝ} (h : h₁ < h₂) : 0 < tt a s h₁ h₂ :=
  mul_pos (by positivity) (sub_pos.2 (uu_lt_uu ha h))

/-- (*): `S = V_κ (z₂) - V_κ (z₁) + (x₂ - x₁ + κ T)² / (2 T)` for every `κ`. -/
theorem ss_eq (hs : 0 < s) (κ C : ℝ) (z₁ z₂ : Plane)
    (hT : tt a s (z₁ 1) (z₂ 1) ≠ 0) :
    ss a s z₁ z₂ = vv a s κ C z₂ - vv a s κ C z₁
      + (z₂ 0 - z₁ 0 + κ * tt a s (z₁ 1) (z₂ 1)) ^ 2 / (2 * tt a s (z₁ 1) (z₂ 1)) := by
  have h1 : a / 4 * (κ ^ 2 / s) * (uu a (z₁ 1) - uu a (z₂ 1)) =
      κ ^ 2 * tt a s (z₁ 1) (z₂ 1) / 2 := by
    rw [tt]
    field_simp
    ring
  have h2 : (z₂ 0 - z₁ 0 + κ * tt a s (z₁ 1) (z₂ 1)) ^ 2 / (2 * tt a s (z₁ 1) (z₂ 1)) =
      (z₂ 0 - z₁ 0) ^ 2 / (2 * tt a s (z₁ 1) (z₂ 1)) + κ * (z₂ 0 - z₁ 0)
        + κ ^ 2 * tt a s (z₁ 1) (z₂ 1) / 2 := by
    field_simp
    ring
  rw [h2, ss, vv, vv, ← h1]
  ring

theorem vv_sub_le_ss (ha : 0 < a) (hs : 0 < s) (κ C : ℝ) {z₁ z₂ : Plane} (h : z₁ 1 < z₂ 1) :
    vv a s κ C z₂ - vv a s κ C z₁ ≤ ss a s z₁ z₂ := by
  have hT := tt_pos ha hs h
  rw [ss_eq hs κ C z₁ z₂ hT.ne']
  have : 0 ≤ (z₂ 0 - z₁ 0 + κ * tt a s (z₁ 1) (z₂ 1)) ^ 2 / (2 * tt a s (z₁ 1) (z₂ 1)) := by
    positivity
  linarith

theorem ss_nonneg (ha : 0 < a) (hs : 0 < s) {z₁ z₂ : Plane} (h : z₁ 1 < z₂ 1) :
    0 ≤ ss a s z₁ z₂ := by
  have hT := tt_pos ha hs h
  have := pp_lt_pp ha h
  refine add_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

/-! ### The boundary -/

/-- On `D̄_R` the numbers `P`, `u` are between `1 / P_max` and `P_max`, `P_max + 1 / P_max = R²`. -/
theorem le_of_add_inv_le {p q Pm : ℝ} (hp : 0 < p) (hPm : 1 < Pm) (hpq : p * q = 1)
    (h : p + q ≤ Pm + Pm⁻¹) : p ≤ Pm := by
  by_contra! hcon
  have h1 : q = p⁻¹ := eq_inv_of_mul_eq_one_right hpq
  have h2 : (p - Pm) * (1 - p⁻¹ * Pm⁻¹) = p + p⁻¹ - (Pm + Pm⁻¹) := by
    field_simp
    ring
  have h3 : p⁻¹ * Pm⁻¹ < 1 := by
    rw [← mul_inv]
    exact inv_lt_one_of_one_lt₀ (one_lt_mul_of_lt_of_le (hPm.trans hcon) hPm.le)
  have h4 : 0 < (p - Pm) * (1 - p⁻¹ * Pm⁻¹) := mul_pos (by linarith) (by linarith)
  rw [h2, ← h1] at h4
  linarith

/-- Step 3: the second point is on the boundary. -/
theorem IsApprox.sub_le_ss_of_right (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R) {Pm : ℝ}
    (hP : 1 < Pm) (hPm : Pm + Pm⁻¹ = R ^ 2) (hs0 : 0 < s) (hs : 1 - (Pm ^ 2)⁻¹ ≤ s) {z₁ z₂ : Plane}
    (hz₁ : z₁ ∈ closure (dom a R)) (hz₂ : z₂ ∈ frontier (dom a R)) (h : z₁ 1 < z₂ 1) :
    g z₂ - g z₁ ≤ ss a s z₁ z₂ := by
  have h1 := hg.boundary z₂ hz₂
  have h2 := (hg.bounds z₁ hz₁).1
  rw [mem_closure_dom ha hR, two_mul_cosh] at hz₁
  rw [mem_frontier_dom ha hR, two_mul_cosh] at hz₂
  have hT := tt_pos ha hs0 h
  have hPP := pp_lt_pp ha h
  have e1 := pp_mul_uu a (z₁ 1)
  have e2 := pp_mul_uu a (z₂ 1)
  have l1 : pp a (z₁ 1) ≤ Pm := le_of_add_inv_le (pp_pos _ _) hP e1
    (by nlinarith [sq_nonneg (z₁ 0)])
  have l2 : pp a (z₂ 1) ≤ Pm := le_of_add_inv_le (pp_pos _ _) hP e2
    (by nlinarith [sq_nonneg (z₂ 0)])
  have l3 : (Pm ^ 2)⁻¹ ≤ uu a (z₁ 1) * uu a (z₂ 1) := by
    have : uu a (z₁ 1) * uu a (z₂ 1) = (pp a (z₁ 1) * pp a (z₂ 1))⁻¹ :=
      eq_inv_of_mul_eq_one_right (by linear_combination e1 * pp a (z₂ 1) * uu a (z₂ 1) + e2)
    rw [this]
    refine inv_anti₀ (mul_pos (pp_pos _ _) (pp_pos _ _)) ?_
    rw [pow_two]
    exact mul_le_mul l1 l2 (pp_pos _ _).le (by linarith)
  have l4 : cc a (z₂ 1) - cc a (z₁ 1) =
      a / 4 * (1 - uu a (z₁ 1) * uu a (z₂ 1)) * (pp a (z₂ 1) - pp a (z₁ 1)) := by
    rw [cc_eq, cc_eq]
    linear_combination (-(a / 4) * uu a (z₂ 1)) * e1 + (a / 4 * uu a (z₁ 1)) * e2
  have l5 : a / 4 * (1 - uu a (z₁ 1) * uu a (z₂ 1)) * (pp a (z₂ 1) - pp a (z₁ 1)) ≤
      a / 4 * s * (pp a (z₂ 1) - pp a (z₁ 1)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have l6 : 0 ≤ (z₂ 0 - z₁ 0) ^ 2 / (2 * tt a s (z₁ 1) (z₂ 1)) := by positivity
  rw [ss]
  linarith

/-- The number `λ` in Step 4: a zero of
`F (λ) = (a/4) (s - 4 x² (λ + a ε / 4)² / s) - λ (1 - P²)`, `ε = 1 - s`. -/
theorem exists_lam (ha : 0 < a) (hs0 : 0 < s) (hs1 : s ≤ 1) {x P : ℝ} (hP : 0 < P)
    (hx : |x| * a * (1 - s) < 2 * s) (h : x ≠ 0 ∨ P < 1) :
    ∃ l : ℝ, 0 ≤ l ∧
      a / 4 * (s - (2 * x * (l + a * (1 - s) / 4)) ^ 2 / s) = l * (1 - P ^ 2) := by
  set F : ℝ → ℝ := fun l =>
    a / 4 * (s - (2 * x * (l + a * (1 - s) / 4)) ^ 2 / s) - l * (1 - P ^ 2)
  have hF : Continuous F := by fun_prop
  have h0 : 0 ≤ F 0 := by
    have h1 : (2 * x * (0 + a * (1 - s) / 4)) ^ 2 ≤ s ^ 2 := by
      have h2 : 2 * x * (0 + a * (1 - s) / 4) = x * a * (1 - s) / 2 := by ring
      rw [h2]
      refine sq_le_sq' ?_ ?_ <;>
      nlinarith [neg_abs_le x, le_abs_self x, mul_nonneg ha.le (by linarith : 0 ≤ 1 - s)]
    have h2 : (2 * x * (0 + a * (1 - s) / 4)) ^ 2 / s ≤ s := by
      rw [div_le_iff₀ hs0, ← pow_two]
      exact h1
    simp only [F, zero_mul, sub_zero]
    exact mul_nonneg (by positivity) (by linarith)
  have hL : ∃ L : ℝ, 0 ≤ L ∧ F L ≤ 0 := by
    rcases lt_or_ge P 1 with hP1 | hP1
    · have h1 : 0 < 1 - P ^ 2 := by nlinarith
      refine ⟨a / 4 * s / (1 - P ^ 2), by positivity, ?_⟩
      simp only [F]
      rw [div_mul_cancel₀ _ h1.ne']
      have : 0 ≤ (2 * x * (a / 4 * s / (1 - P ^ 2) + a * (1 - s) / 4)) ^ 2 / s := by positivity
      nlinarith
    · have hx0 : x ≠ 0 := h.resolve_right (not_lt.2 hP1)
      set q := a * x ^ 2 / s with hq
      have hq0 : 0 < q := by positivity
      set B := P ^ 2 - 1
      have hB : 0 ≤ B := by simp only [B]; nlinarith
      set L := (B + a * s / 4) / q + 1
      have hL1 : 1 ≤ L := le_add_of_nonneg_left (by positivity)
      have hL2 : q * L = B + a * s / 4 + q := by
        simp only [L]
        field_simp
      refine ⟨L, by linarith, ?_⟩
      have h1 : a / 4 * ((2 * x * (L + a * (1 - s) / 4)) ^ 2 / s) =
          q * (L + a * (1 - s) / 4) ^ 2 := by
        rw [hq]
        ring
      have h2 : q * L ^ 2 ≤ q * (L + a * (1 - s) / 4) ^ 2 := by
        gcongr
        have : 0 ≤ a * (1 - s) / 4 := by
          have : 0 ≤ 1 - s := by linarith
          positivity
        linarith
      have h3 : F L = a / 4 * s - q * (L + a * (1 - s) / 4) ^ 2 + L * B := by
        simp only [F, B]
        rw [mul_sub, h1]
        ring
      rw [h3]
      have h4 : q * L ^ 2 = L * (B + a * s / 4 + q) := by rw [← hL2]; ring
      have h5 : 0 < a * s / 4 := by positivity
      nlinarith
  obtain ⟨L, hL0, hL1⟩ := hL
  obtain ⟨l, hl, hl'⟩ := intermediate_value_Icc' hL0 hF.continuousOn ⟨hL1, h0⟩
  exact ⟨l, hl.1, sub_eq_zero.1 hl'⟩

/-- Step 4: the first point is on the boundary. -/
theorem IsApprox.sub_le_ss_of_left (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R) {Pm : ℝ}
    (hP : 1 < Pm) (hPm : Pm + Pm⁻¹ = R ^ 2) (hs0 : 0 < s) (hs' : R * a * (1 - s) < 2 * s)
    (hs1 : s ≤ 1) {z₁ z₂ : Plane} (hz₁ : z₁ ∈ frontier (dom a R))
    (hz₂ : z₂ ∈ closure (dom a R)) (h : z₁ 1 < z₂ 1) : g z₂ - g z₁ ≤ ss a s z₁ z₂ := by
  have hR0 : 0 < R := (Real.sqrt_nonneg _).trans_lt hR
  have h1 := hg.boundary z₁ hz₁
  rw [mem_frontier_dom ha hR, two_mul_cosh] at hz₁
  have e1 := pp_mul_uu a (z₁ 1)
  have hu1 := uu_pos a (z₁ 1)
  have hp1 := pp_pos a (z₁ 1)
  have hx : |z₁ 0| ≤ R := abs_le_of_sq_le_sq (by nlinarith) hR0.le
  have hne : z₁ 0 ≠ 0 ∨ pp a (z₁ 1) < 1 := by
    by_contra! hcon
    obtain ⟨hx0, hp⟩ := hcon
    rw [hx0] at hz₁
    have l2 : pp a (z₂ 1) ≤ Pm := by
      rw [mem_closure_dom ha hR, two_mul_cosh] at hz₂
      exact le_of_add_inv_le (pp_pos _ _) hP (pp_mul_uu a (z₂ 1)) (by nlinarith [sq_nonneg (z₂ 0)])
    have l3 := (pp_lt_pp ha h).trans_le l2
    -- `P₁ ∈ [1, P_max)`, so `P₁ + 1 / P₁ < R²`
    have h2 : uu a (z₁ 1) = (pp a (z₁ 1))⁻¹ := eq_inv_of_mul_eq_one_right e1
    have h3 : (Pm - pp a (z₁ 1)) * (1 - (pp a (z₁ 1))⁻¹ * Pm⁻¹) =
        Pm + Pm⁻¹ - (pp a (z₁ 1) + (pp a (z₁ 1))⁻¹) := by
      field_simp
      ring
    have h4 : (pp a (z₁ 1))⁻¹ * Pm⁻¹ < 1 := by
      rw [← mul_inv]
      exact inv_lt_one_of_one_lt₀ (one_lt_mul_of_le_of_lt hp hP)
    have h5 : 0 < (Pm - pp a (z₁ 1)) * (1 - (pp a (z₁ 1))⁻¹ * Pm⁻¹) :=
      mul_pos (by linarith) (by linarith)
    rw [h3, ← h2] at h5
    linarith
  obtain ⟨l, hl0, hl⟩ := exists_lam ha hs0 hs1 hp1 (lt_of_le_of_lt (by
    have : 0 ≤ a * (1 - s) := mul_nonneg ha.le (by linarith)
    nlinarith) hs') hne
  set κ := 2 * z₁ 0 * (l + a * (1 - s) / 4) with hκ
  set C := cc a (z₁ 1) - R - vv a s κ 0 z₁
  have hC (z : Plane) : vv a s κ C z = vv a s κ 0 z + C := by
    rw [vv, vv]
    ring
  have key := hg.le_of_frontier ha hR (contDiff_vv a s κ C) (elliptic_vv ha hs0 κ C)
    (opE_vv ha hs0 κ C) (fun z hz => ?_) hz₂
  · have h2 := vv_sub_le_ss ha hs0 κ C h
    have h3 : vv a s κ C z₁ = g z₁ := by
      rw [hC, h1]
      ring
    linarith
  · rw [two_mul_cosh] at hz
    have e2 := pp_mul_uu a (z 1)
    rw [hC]
    -- the difference is a sum of two terms which are not negative
    have h2 : vv a s κ 0 z + C - (cc a (z 1) - R) =
        a * (1 - s) / 4 * (z 0 - z₁ 0) ^ 2 +
          l * ((z 0 - z₁ 0) ^ 2 + pp a (z 1) * (1 - pp a (z₁ 1) * uu a (z 1)) ^ 2) := by
      simp only [C, vv, cc_eq]
      linear_combination (-(uu a (z 1) - uu a (z₁ 1))) * hl + (a / 4 * (s - 1) - l) * (hz - hz₁)
        + (-(l * pp a (z₁ 1))) * e1
        + (l * (2 * pp a (z₁ 1) - pp a (z₁ 1) ^ 2 * uu a (z 1))) * e2
    have h3 : 0 ≤ a * (1 - s) / 4 * (z 0 - z₁ 0) ^ 2 +
        l * ((z 0 - z₁ 0) ^ 2 + pp a (z 1) * (1 - pp a (z₁ 1) * uu a (z 1)) ^ 2) := by
      have h4 : 0 ≤ 1 - s := by linarith
      have h5 := pp_pos a (z 1)
      positivity
    linarith

/-! ### Pairs of points with nearly the same height -/

theorem two_lt_sq (hR : √2 < R) : 2 < R ^ 2 :=
  (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hR)).1 hR

/-- `T ≤ R² (h₂ - h₁) / s` on `D̄_R`. -/
theorem tt_le (ha : 0 < a) (hs : 0 < s) (hR : √2 < R) {z₁ z₂ : Plane}
    (hz₁ : z₁ ∈ closure (dom a R)) (h : z₁ 1 < z₂ 1) :
    tt a s (z₁ 1) (z₂ 1) ≤ R ^ 2 * (z₂ 1 - z₁ 1) / s := by
  rw [mem_closure_dom ha hR, two_mul_cosh] at hz₁
  have hu := uu_pos a (z₁ 1)
  have h1 : uu a (z₁ 1) ≤ R ^ 2 := by nlinarith [sq_nonneg (z₁ 0), pp_pos a (z₁ 1)]
  have h2 : uu a (z₂ 1) = uu a (z₁ 1) * Real.exp (-(2 * (z₂ 1 - z₁ 1) / a)) := by
    rw [uu, uu, ← Real.exp_add]
    congr 1
    ring
  have h3 := Real.add_one_le_exp (-(2 * (z₂ 1 - z₁ 1) / a))
  have h4 : uu a (z₁ 1) - uu a (z₂ 1) ≤ R ^ 2 * (2 * (z₂ 1 - z₁ 1) / a) := by
    rw [h2]
    have h5 : 0 ≤ 2 * (z₂ 1 - z₁ 1) / a := div_nonneg (by linarith) ha.le
    nlinarith
  calc _ ≤ a / (2 * s) * (R ^ 2 * (2 * (z₂ 1 - z₁ 1) / a)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by field_simp

theorem abs_coord_sub_le (z w : Plane) (i : Fin 2) : |z i - w i| ≤ dist z w := by
  rw [dist_eq_norm]
  exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (z - w) i)

theorem dist_le_add (z w : Plane) : dist z w ≤ |z 0 - w 0| + |z 1 - w 1| := by
  rw [dist_eq_norm]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_sq_eq]
  have h1 : (z - w) 0 = z 0 - w 0 := rfl
  have h2 : (z - w) 1 = z 1 - w 1 := rfl
  rw [h1, h2, ← sq_abs (z 0 - w 0), ← sq_abs (z 1 - w 1)]
  nlinarith [abs_nonneg (z 0 - w 0), abs_nonneg (z 1 - w 1)]

/-- For `h₂ - h₁ → 0` the upper limit of `g (z₂) - g (z₁) - S (z₁, z₂)` is not positive. -/
theorem exists_near (hg : ContinuousOn g (closure (dom a R))) (ha : 0 < a) (hs : 0 < s)
    (hR : √2 < R) {m : ℝ} (hm : 0 < m) :
    ∃ τ > 0, ∀ z₁ ∈ closure (dom a R), ∀ z₂ ∈ closure (dom a R), z₁ 1 < z₂ 1 → z₂ 1 - z₁ 1 ≤ τ →
      g z₂ - g z₁ - ss a s z₁ z₂ < m := by
  have hK := isCompact_closure_dom ha hR
  have hR0 : 0 < R := (Real.sqrt_nonneg _).trans_lt hR
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hg) m hm
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg
  have hB' : ∀ z ∈ closure (dom a R), |g z| ≤ |B| := fun z hz =>
    (hB z hz).trans (le_abs_self B)
  have hτ : 0 < η ^ 2 * s / (16 * (|B| + 1) * R ^ 2) := by positivity
  refine ⟨min (η / 4) (η ^ 2 * s / (16 * (|B| + 1) * R ^ 2)), lt_min (by positivity) hτ,
    fun z₁ hz₁ z₂ hz₂ h hd => ?_⟩
  have hd1 := hd.trans (min_le_left _ _)
  have hd2 := hd.trans (min_le_right _ _)
  have hS := ss_nonneg (s := s) ha hs h
  rcases lt_or_ge |z₂ 0 - z₁ 0| (η / 2) with hx | hx
  · have h1 : dist z₂ z₁ < η := by
      refine (dist_le_add z₂ z₁).trans_lt ?_
      rw [abs_of_pos (sub_pos.2 h)]
      linarith
    have h2 := hη' z₂ hz₂ z₁ hz₁ h1
    rw [Real.dist_eq] at h2
    linarith [(abs_lt.1 h2).2]
  · have hT := tt_pos ha hs h
    have h1 : tt a s (z₁ 1) (z₂ 1) ≤ η ^ 2 / (16 * (|B| + 1)) := by
      refine (tt_le ha hs hR hz₁ h).trans ?_
      calc R ^ 2 * (z₂ 1 - z₁ 1) / s
          ≤ R ^ 2 * (η ^ 2 * s / (16 * (|B| + 1) * R ^ 2)) / s := by gcongr
        _ = _ := by field_simp
    have h2 : (η / 2) ^ 2 ≤ (z₂ 0 - z₁ 0) ^ 2 := by
      rw [← sq_abs (z₂ 0 - z₁ 0)]
      gcongr
    have h3 : 2 * (|B| + 1) ≤ (z₂ 0 - z₁ 0) ^ 2 / (2 * tt a s (z₁ 1) (z₂ 1)) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
    have h4 : 0 ≤ a / 4 * s * (pp a (z₂ 1) - pp a (z₁ 1)) :=
      mul_nonneg (by positivity) (by linarith [pp_lt_pp ha h])
    have h5 := abs_le.1 (hB' z₁ hz₁)
    have h6 := abs_le.1 (hB' z₂ hz₂)
    rw [ss]
    linarith

/-! ### The maximum argument -/

theorem continuousOn_ss (ha : 0 < a) (hs : 0 < s) :
    ContinuousOn (fun p : Plane × Plane => ss a s p.1 p.2) {p | p.1 1 < p.2 1} := by
  have h1 (i : Fin 2) : Continuous fun p : Plane × Plane => p.1 i :=
    (continuous_coord i).comp continuous_fst
  have h2 (i : Fin 2) : Continuous fun p : Plane × Plane => p.2 i :=
    (continuous_coord i).comp continuous_snd
  have h3 := (contDiff_pp a).continuous
  have h4 := (contDiff_uu a).continuous
  unfold ss
  refine ContinuousOn.add ?_ (ContinuousOn.div ?_ ?_ fun p hp => ?_)
  · exact (continuous_const.mul ((h3.comp (h2 1)).sub (h3.comp (h1 1)))).continuousOn
  · exact (((h2 0).sub (h1 0)).pow 2).continuousOn
  · exact (continuous_const.mul (continuous_const.mul
      ((h4.comp (h1 1)).sub (h4.comp (h2 1))))).continuousOn
  · exact mul_ne_zero two_ne_zero (tt_pos ha hs hp).ne'

/-- **The estimate for two points**, Steps 2 to 7: `g (z₂) - g (z₁) ≤ S (z₁, z₂)` for two points of
`D̄_R` with `h₁ < h₂`. -/
theorem IsApprox.sub_le_ss (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R) {Pm : ℝ}
    (hP : 1 < Pm) (hPm : Pm + Pm⁻¹ = R ^ 2) (hs0 : 0 < s) (hs : 1 - (Pm ^ 2)⁻¹ ≤ s)
    (hs' : R * a * (1 - s) < 2 * s) (hs1 : s ≤ 1) {z₁ z₂ : Plane} (hz₁ : z₁ ∈ closure (dom a R))
    (hz₂ : z₂ ∈ closure (dom a R)) (h : z₁ 1 < z₂ 1) : g z₂ - g z₁ ≤ ss a s z₁ z₂ := by
  by_contra! hcon
  set m := g z₂ - g z₁ - ss a s z₁ z₂ with hm
  have hm0 : 0 < m := by linarith
  obtain ⟨τ₀, hτ₀, hnear⟩ := exists_near hg.continuousOn ha hs0 hR (half_pos hm0)
  set τ := min τ₀ (z₂ 1 - z₁ 1)
  have hτ : 0 < τ := lt_min hτ₀ (by linarith)
  have hKc := isCompact_closure_dom ha hR
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (contDiff_kk a).continuous.continuousOn
  have hB' : ∀ z ∈ closure (dom a R), kk a z ≤ |B| + 1 := fun z hz => by
    have h1 := (le_abs_self _).trans ((hB z hz).trans (le_abs_self B))
    linarith
  set δ := m / (8 * (|B| + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδk : ∀ z ∈ closure (dom a R), ∀ w ∈ closure (dom a R),
      δ * (kk a z + kk a w) ≤ m / 4 := fun z hz w hw => by
    calc _ ≤ δ * ((|B| + 1) + (|B| + 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hB' z hz) (hB' w hw)) hδ.le
      _ = m / 4 := by
        rw [hδdef]
        field_simp
        ring
  -- the maximum of the perturbed function
  set K : Set (Plane × Plane) := (closure (dom a R) ×ˢ closure (dom a R)) ∩
    {p | τ ≤ p.2 1 - p.1 1}
  have hK : IsCompact K := (hKc.prod hKc).inter_right (isClosed_le continuous_const
    (((continuous_coord 1).comp continuous_snd).sub ((continuous_coord 1).comp continuous_fst)))
  set Φ : Plane × Plane → ℝ := fun p =>
    g p.2 - g p.1 - ss a s p.1 p.2 + δ * (kk a p.1 + kk a p.2) with hΦ
  have hK₁ : MapsTo Prod.fst K (closure (dom a R)) := fun p hp => hp.1.1
  have hK₂ : MapsTo Prod.snd K (closure (dom a R)) := fun p hp => hp.1.2
  have hzK : (z₁, z₂) ∈ K := ⟨⟨hz₁, hz₂⟩, show τ ≤ z₂ 1 - z₁ 1 from min_le_right _ _⟩
  have hΦc : ContinuousOn Φ K := by
    refine ContinuousOn.add (((hg.continuousOn.comp continuousOn_snd hK₂).sub
      (hg.continuousOn.comp continuousOn_fst hK₁)).sub
      ((continuousOn_ss ha hs0).mono fun p hp => ?_)) ?_
    · have h1 : τ ≤ p.2 1 - p.1 1 := hp.2
      exact sub_pos.1 (hτ.trans_le h1)
    · exact (continuous_const.mul (((contDiff_kk a).continuous.comp continuous_fst).add
        ((contDiff_kk a).continuous.comp continuous_snd))).continuousOn
  obtain ⟨p, hpK, hpmax⟩ := hK.exists_isMaxOn ⟨(z₁, z₂), hzK⟩ hΦc
  obtain ⟨y₁, y₂⟩ := p
  obtain ⟨⟨hy₁, hy₂⟩, hyτ⟩ := hpK
  have hyτ' : τ ≤ y₂ 1 - y₁ 1 := hyτ
  have hy : y₁ 1 < y₂ 1 := sub_pos.1 (hτ.trans_le hyτ')
  have hval : 3 / 4 * m ≤ g y₂ - g y₁ - ss a s y₁ y₂ := by
    have h1 : Φ (z₁, z₂) ≤ Φ (y₁, y₂) := hpmax hzK
    have h2 := hδk y₁ hy₁ y₂ hy₂
    have h3 : 0 < δ * (kk a z₁ + kk a z₂) := mul_pos hδ (add_pos (kk_pos _ _) (kk_pos _ _))
    simp only [hΦ] at h1
    linarith
  -- it is attained at points of `D_R`
  have hyτ₀ : τ < y₂ 1 - y₁ 1 := by
    refine lt_of_le_of_ne hyτ' fun h1 => ?_
    have h2 := hnear y₁ hy₁ y₂ hy₂ hy (h1 ▸ min_le_left _ _)
    linarith
  have hy₁' : y₁ ∈ dom a R := by
    by_contra h1
    have h2 : y₁ ∈ frontier (dom a R) := by
      rw [isOpen_dom.frontier_eq]
      exact ⟨hy₁, h1⟩
    linarith [hg.sub_le_ss_of_left ha hR hP hPm hs0 hs' hs1 h2 hy₂ hy]
  have hy₂' : y₂ ∈ dom a R := by
    by_contra h1
    have h2 : y₂ ∈ frontier (dom a R) := by
      rw [isOpen_dom.frontier_eq]
      exact ⟨hy₂, h1⟩
    linarith [hg.sub_le_ss_of_right ha hR hP hPm hs0 hs hy₁ h2 hy]
  have hloc : ∀ᶠ q : Plane × Plane in 𝓝 (y₁, y₂), q.1 1 < q.2 1 ∧ Φ q ≤ Φ (y₁, y₂) := by
    have h1 : Continuous fun q : Plane × Plane => q.2 1 - q.1 1 :=
      ((continuous_coord 1).comp continuous_snd).sub ((continuous_coord 1).comp continuous_fst)
    have h2 : (y₁, y₂) ∈ dom a R ×ˢ dom a R := ⟨hy₁', hy₂'⟩
    filter_upwards [(isOpen_dom.prod isOpen_dom).mem_nhds h2,
      h1.continuousAt.eventually (lt_mem_nhds hyτ₀)] with q hq hq'
    exact ⟨sub_pos.1 (hτ.trans hq'), hpmax ⟨⟨subset_closure hq.1, subset_closure hq.2⟩, hq'.le⟩⟩
  -- the solution `V_κ` with the same first derivatives
  have hT := tt_pos ha hs0 hy
  set T := tt a s (y₁ 1) (y₂ 1) with hTdef
  set κ := -(y₂ 0 - y₁ 0) / T
  have hκ : y₂ 0 - y₁ 0 + κ * T = 0 := by
    simp only [κ]
    field_simp
    ring
  set V := vv a s κ 0
  have hΦV : ∀ q : Plane × Plane, q.1 1 < q.2 1 → Φ q =
      (g q.2 - V q.2 + δ * kk a q.2) - (g q.1 - V q.1 - δ * kk a q.1) -
        (q.2 0 - q.1 0 + κ * tt a s (q.1 1) (q.2 1)) ^ 2 / (2 * tt a s (q.1 1) (q.2 1)) :=
    fun q hq => by
      simp only [hΦ]
      rw [ss_eq hs0 κ 0 q.1 q.2 (tt_pos ha hs0 hq).ne']
      ring
  have hΦp : Φ (y₁, y₂) = (g y₂ - V y₂ + δ * kk a y₂) - (g y₁ - V y₁ - δ * kk a y₁) := by
    rw [hΦV _ hy, ← hTdef, hκ]
    simp
  have hg₂ := hg.contDiffOn.contDiffAt (isOpen_dom.mem_nhds hy₂')
  have hVc : ContDiff ℝ 2 V := contDiff_vv a s κ 0
  have hW₂ : ContDiffAt ℝ 2 (fun y => g y - V y + δ * kk a y) y₂ :=
    (hg₂.sub hVc.contDiffAt).add (contDiffAt_const.mul (contDiff_kk a).contDiffAt)
  refine hg.false_of_two_point ha hVc (elliptic_vv ha hs0 κ 0) (opE_vv ha hs0 κ 0) hy₁' hy₂' hδ
    (q₁ := fun t => κ * (a / (2 * s)) * (uu a (y₁ 1 + t) - uu a (y₁ 1)))
    (q₂ := fun t => κ * (a / (2 * s)) * (uu a (y₂ 1 + t) - uu a (y₂ 1)))
    (contDiff_const.mul (((contDiff_uu a).comp (contDiff_const.add contDiff_id)).sub
      contDiff_const))
    (contDiff_const.mul (((contDiff_uu a).comp (contDiff_const.add contDiff_id)).sub
      contDiff_const)) (by simp) (by simp) ?_ ?_
  · -- the curves on which `x₂ - x₁ + κ T = 0`
    have hcu := (contDiff_uu a).continuous
    have hcurve : Tendsto (fun p : ℝ × ℝ × ℝ =>
        ((y₁ + !₂[p.1 + κ * (a / (2 * s)) * (uu a (y₁ 1 + p.2.1) - uu a (y₁ 1)), p.2.1],
          y₂ + !₂[p.1 + κ * (a / (2 * s)) * (uu a (y₂ 1 + p.2.2) - uu a (y₂ 1)), p.2.2]) :
          Plane × Plane)) (𝓝 0) (𝓝 (y₁, y₂)) := by
      have h1 : Continuous fun p : ℝ × ℝ × ℝ =>
          ((y₁ + !₂[p.1 + κ * (a / (2 * s)) * (uu a (y₁ 1 + p.2.1) - uu a (y₁ 1)), p.2.1],
            y₂ + !₂[p.1 + κ * (a / (2 * s)) * (uu a (y₂ 1 + p.2.2) - uu a (y₂ 1)), p.2.2]) :
            Plane × Plane) := by
        refine (continuous_const.add ?_).prodMk (continuous_const.add ?_) <;>
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_) <;>
        fin_cases i <;> simp <;> fun_prop
      refine h1.tendsto' 0 _ ?_
      have h0 : (!₂[(0 : ℝ), 0] : Plane) = 0 := by ext i; fin_cases i <;> rfl
      simp [h0]
    filter_upwards [hcurve.eventually hloc] with p hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [hΦV _ hp1, hΦp] at hp2
    have h1 : (y₂ + !₂[p.1 + κ * (a / (2 * s)) * (uu a (y₂ 1 + p.2.2) - uu a (y₂ 1)), p.2.2]) 0 -
        (y₁ + !₂[p.1 + κ * (a / (2 * s)) * (uu a (y₁ 1 + p.2.1) - uu a (y₁ 1)), p.2.1]) 0 +
        κ * tt a s ((y₁ + !₂[p.1 + κ * (a / (2 * s)) * (uu a (y₁ 1 + p.2.1) - uu a (y₁ 1)),
          p.2.1]) 1) ((y₂ + !₂[p.1 + κ * (a / (2 * s)) * (uu a (y₂ 1 + p.2.2) - uu a (y₂ 1)),
          p.2.2]) 1) = 0 := by
      rw [← hκ, hTdef]
      simp [tt]
      ring
    rw [h1] at hp2
    have h0 : (!₂[(0 : ℝ), 0] : Plane) = 0 := by ext i; fin_cases i <;> rfl
    simpa [h0] using hp2
  · -- the derivative in the direction of `x₂`
    set e : Plane := EuclideanSpace.single 0 1
    have h1 := (hasDerivAt_line (hW₂.differentiableAt (by simp)) e).sub
      ((hasDerivAt_pow 2 (0 : ℝ)).div_const (2 * T))
    have h2 : IsLocalMax (fun t : ℝ => (g (y₂ + t • e) - V (y₂ + t • e) + δ * kk a (y₂ + t • e))
        - t ^ 2 / (2 * T)) 0 := by
      have h3 : Tendsto (fun t : ℝ => ((y₁, y₂ + t • e) : Plane × Plane)) (𝓝 0) (𝓝 (y₁, y₂)) := by
        have : Continuous fun t : ℝ => ((y₁, y₂ + t • e) : Plane × Plane) := by fun_prop
        exact this.tendsto' 0 _ (by simp)
      filter_upwards [h3.eventually hloc] with t ht
      obtain ⟨ht1, ht2⟩ := ht
      rw [hΦV _ ht1, hΦp] at ht2
      have h4 : (y₂ + t • e) 1 = y₂ 1 := by simp [e]
      have h5 : (y₂ + t • e) 0 - y₁ 0 + κ * T = t := by
        have : (y₂ + t • e) 0 = y₂ 0 + t := by simp [e]
        rw [this]
        linarith
      simp only [h4, ← hTdef, h5] at ht2
      simp only [zero_smul, add_zero]
      norm_num
      linarith
    have h3 := h2.hasDerivAt_eq_zero h1
    simpa using h3

/-! ### Reflections -/

theorem IsApprox.differentiableAt (hg : IsApprox a R g) (hz : z ∈ dom a R) :
    DifferentiableAt ℝ g z :=
  (hg.contDiffOn.contDiffAt (isOpen_dom.mem_nhds hz)).differentiableAt (by simp)

/-- The first derivative of `g` at two points which a symmetry of `g` exchanges. -/
theorem fderiv_apply_of_symm {σ : Plane → Plane} (hg : DifferentiableAt ℝ g z)
    (hg' : DifferentiableAt ℝ g (σ z)) (hσ : ∀ᶠ y in 𝓝 z, g (σ y) = g y) {w w' : Plane}
    (h : ∀ t : ℝ, σ (z + t • w) = σ z + t • w') : fderiv ℝ g z w = fderiv ℝ g (σ z) w' := by
  have h1 : Tendsto (fun t : ℝ => z + t • w) (𝓝 0) (𝓝 z) := by
    have : Continuous fun t : ℝ => z + t • w := by fun_prop
    exact this.tendsto' 0 _ (by simp)
  refine (hasDerivAt_line hg w).unique ((hasDerivAt_line hg' w').congr_of_eventuallyEq ?_)
  filter_upwards [h1.eventually hσ] with t ht
  rw [← ht, h]

theorem neg_h_mem_dom (hz : z ∈ dom a R) : (!₂[z 0, -z 1] : Plane) ∈ dom a R := by
  have h1 : z 0 ^ 2 + 2 * Real.cosh (2 * z 1 / a) < R ^ 2 := hz
  have h2 : 2 * -z 1 / a = -(2 * z 1 / a) := by ring
  change z 0 ^ 2 + 2 * Real.cosh (2 * -z 1 / a) < R ^ 2
  rwa [h2, Real.cosh_neg]

theorem neg_x_mem_dom (hz : z ∈ dom a R) : (!₂[-z 0, z 1] : Plane) ∈ dom a R := by
  have h1 : z 0 ^ 2 + 2 * Real.cosh (2 * z 1 / a) < R ^ 2 := hz
  change (-z 0) ^ 2 + 2 * Real.cosh (2 * z 1 / a) < R ^ 2
  rwa [neg_sq]

theorem IsApprox.d1_neg_h (hg : IsApprox a R g) (hz : z ∈ dom a R) :
    d1 0 g !₂[z 0, -z 1] = d1 0 g z ∧ d1 1 g !₂[z 0, -z 1] = -d1 1 g z := by
  have h1 := hg.differentiableAt hz
  have h2 := hg.differentiableAt (neg_h_mem_dom hz)
  have h3 : ∀ᶠ y in 𝓝 z, g !₂[y 0, -y 1] = g y := by
    filter_upwards [isOpen_dom.mem_nhds hz] with y hy using hg.even_h y (subset_closure hy)
  constructor
  · refine (fderiv_apply_of_symm (σ := fun y => !₂[y 0, -y 1]) h1 h2 h3 fun t => ?_).symm
    ext i
    fin_cases i <;> simp
  · rw [d1, d1, ← map_neg]
    refine (fderiv_apply_of_symm (σ := fun y => !₂[y 0, -y 1]) h1 h2 h3 fun t => ?_).symm
    ext i
    fin_cases i <;> simp [add_comm]

theorem IsApprox.d1_neg_x (hg : IsApprox a R g) (hz : z ∈ dom a R) :
    d1 0 g !₂[-z 0, z 1] = -d1 0 g z ∧ d1 1 g !₂[-z 0, z 1] = d1 1 g z := by
  have h1 := hg.differentiableAt hz
  have h2 := hg.differentiableAt (neg_x_mem_dom hz)
  have h3 : ∀ᶠ y in 𝓝 z, g !₂[-y 0, y 1] = g y := by
    filter_upwards [isOpen_dom.mem_nhds hz] with y hy using hg.even_x y (subset_closure hy)
  constructor
  · rw [d1, d1, ← map_neg]
    refine (fderiv_apply_of_symm (σ := fun y => !₂[-y 0, y 1]) h1 h2 h3 fun t => ?_).symm
    ext i
    fin_cases i <;> simp [add_comm]
  · refine (fderiv_apply_of_symm (σ := fun y => !₂[-y 0, y 1]) h1 h2 h3 fun t => ?_).symm
    ext i
    fin_cases i <;> simp

/-! ### Lemma 3.2 -/

/-- Step 8: the estimate for two points with `z₂ = z + t (y, 1)`, `t ↓ 0`. -/
private theorem IsApprox.slope_le (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R) {Pm : ℝ}
    (hP : 1 < Pm) (hPm : Pm + Pm⁻¹ = R ^ 2) (hs0 : 0 < s) (hs : 1 - (Pm ^ 2)⁻¹ ≤ s)
    (hs' : R * a * (1 - s) < 2 * s) (hs1 : s ≤ 1) (hz : z ∈ dom a R) (y : ℝ) :
    y * d1 0 g z + d1 1 g z ≤ s * pp a (z 1) / 2 * (1 + y ^ 2) := by
  have hu := uu_pos a (z 1)
  have hp := pp_pos a (z 1)
  -- the left side
  have h1 := (hasDerivAt_line (hg.differentiableAt hz) !₂[y, 1]).tendsto_slope_zero_right
  rw [apply_eq] at h1
  have h2 := (hasDerivAt_pp a (z 1)).tendsto_slope_zero_right
  have h3 := (hasDerivAt_uu a (z 1)).tendsto_slope_zero_right
  have h4 : Tendsto (fun t => a / 4 * s * (t⁻¹ • (pp a (z 1 + t) - pp a (z 1))) +
      y ^ 2 / (2 * (a / (2 * s) * -(t⁻¹ • (uu a (z 1 + t) - uu a (z 1)))))) (𝓝[>] 0)
      (𝓝 (a / 4 * s * (2 / a * pp a (z 1)) +
        y ^ 2 / (2 * (a / (2 * s) * -(-(2 / a) * uu a (z 1)))))) := by
    refine (h2.const_mul _).add (tendsto_const_nhds.div ((h3.neg.const_mul _).const_mul 2) ?_)
    have : a / (2 * s) * -(-(2 / a) * uu a (z 1)) = uu a (z 1) / s := by
      field_simp
    rw [this]
    positivity
  have h5 : a / 4 * s * (2 / a * pp a (z 1)) +
      y ^ 2 / (2 * (a / (2 * s) * -(-(2 / a) * uu a (z 1)))) =
      s * pp a (z 1) / 2 * (1 + y ^ 2) := by
    have h6 : pp a (z 1) = (uu a (z 1))⁻¹ := eq_inv_of_mul_eq_one_left (pp_mul_uu a (z 1))
    rw [h6]
    field_simp
    ring
  rw [h5] at h4
  have h7 : (!₂[y, 1] : Plane) 0 * fderiv ℝ g z (EuclideanSpace.single 0 1) +
      (!₂[y, 1] : Plane) 1 * fderiv ℝ g z (EuclideanSpace.single 1 1) =
      y * d1 0 g z + d1 1 g z := by
    simp [d1]
  rw [h7] at h1
  refine le_of_tendsto_of_tendsto h1 h4 ?_
  have h8 : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • !₂[y, 1] ∈ dom a R := by
    have h9 : Tendsto (fun t : ℝ => z + t • (!₂[y, 1] : Plane)) (𝓝[>] 0) (𝓝 z) := by
      have : Continuous fun t : ℝ => z + t • (!₂[y, 1] : Plane) := by fun_prop
      exact (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    exact h9.eventually (isOpen_dom.mem_nhds hz)
  filter_upwards [h8, self_mem_nhdsWithin] with t ht ht0
  have ht0' : 0 < t := ht0
  have e0 : (z + t • (!₂[y, 1] : Plane)) 0 = z 0 + t * y := by simp
  have e1 : (z + t • (!₂[y, 1] : Plane)) 1 = z 1 + t := by simp
  have h9 := hg.sub_le_ss ha hR hP hPm hs0 hs hs' hs1 (subset_closure hz) (subset_closure ht)
    (by rw [e1]; linarith)
  rw [ss, e0, e1, tt] at h9
  have hT : 0 < uu a (z 1) - uu a (z 1 + t) := sub_pos.2 (uu_lt_uu ha (by linarith))
  simp only [zero_smul, add_zero, zero_add, smul_eq_mul]
  calc t⁻¹ * (g (z + t • !₂[y, 1]) - g z)
      ≤ t⁻¹ * (a / 4 * s * (pp a (z 1 + t) - pp a (z 1)) +
        (z 0 + t * y - z 0) ^ 2 / (2 * (a / (2 * s) * (uu a (z 1) - uu a (z 1 + t))))) :=
        mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = _ := by
      have h10 : -(t⁻¹ * (uu a (z 1 + t) - uu a (z 1))) =
          t⁻¹ * (uu a (z 1) - uu a (z 1 + t)) := by ring
      rw [h10]
      field_simp
      ring

private theorem IsApprox.vsq_le (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R) {Pm : ℝ}
    (hP : 1 < Pm) (hPm : Pm + Pm⁻¹ = R ^ 2) (hs0 : 0 < s) (hs : 1 - (Pm ^ 2)⁻¹ ≤ s)
    (hs' : R * a * (1 - s) < 2 * s) (hs1 : s ≤ 1) (hz : z ∈ dom a R) :
    vsq g z ≤ s * pp a (z 1) := by
  have hq : 0 < s * pp a (z 1) := mul_pos hs0 (pp_pos _ _)
  have h1 := hg.slope_le ha hR hP hPm hs0 hs hs' hs1 hz (d1 0 g z / (s * pp a (z 1)))
  set q := s * pp a (z 1)
  have h2 : d1 0 g z ^ 2 + 2 * q * d1 1 g z ≤ q ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * q)
    have h4 : 2 * q * (d1 0 g z / q * d1 0 g z + d1 1 g z) =
        2 * d1 0 g z ^ 2 + 2 * q * d1 1 g z := by
      field_simp
    have h5 : 2 * q * (q / 2 * (1 + (d1 0 g z / q) ^ 2)) = q ^ 2 + d1 0 g z ^ 2 := by
      field_simp
    linarith
  have h6 : d1 1 g z ≤ q := by nlinarith [sq_nonneg (d1 0 g z)]
  have h7 : √(d1 0 g z ^ 2 + d1 1 g z ^ 2) ≤ q - d1 1 g z :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [vsq]
  linarith

/-- **Lemma 3.2 with a margin** (new, not in the paper): `|v|² ≤ s e^{2h/a}` and
`|w|² ≤ s e^{-2h/a}` with an explicit `s < 1`; `P_max + 1 / P_max = R²`. -/
theorem lemma_3_2_margin (ha : 0 < a) (hR : √2 < R) (hg : IsApprox a R g) {s Pm : ℝ}
    (hP : 1 < Pm) (hPm : Pm + Pm⁻¹ = R ^ 2) (hs : 1 - (Pm ^ 2)⁻¹ ≤ s)
    (hs' : R * a * (1 - s) < 2 * s) (hs1 : s ≤ 1) {z : Plane} (hz : z ∈ dom a R) :
    vsq g z ≤ s * Real.exp (2 * z 1 / a) ∧ wsq g z ≤ s * Real.exp (-(2 * z 1 / a)) := by
  have hR0 : 0 < R := (Real.sqrt_nonneg _).trans_lt hR
  have hs0 : 0 < s := by
    have : 0 ≤ R * a * (1 - s) := mul_nonneg (by positivity) (by linarith)
    linarith
  refine ⟨hg.vsq_le ha hR hP hPm hs0 hs hs' hs1 hz, ?_⟩
  have h1 := hg.vsq_le ha hR hP hPm hs0 hs hs' hs1 (neg_h_mem_dom hz)
  have h2 : (!₂[z 0, -z 1] : Plane) 1 = -z 1 := rfl
  rw [vsq, (hg.d1_neg_h hz).1, (hg.d1_neg_h hz).2, neg_sq, h2, pp_neg] at h1
  exact h1

/-- An admissible `s < 1` for `lemma_3_2_margin`. -/
theorem exists_margin (ha : 0 < a) (hR : √2 < R) : ∃ s Pm : ℝ, 1 < Pm ∧ Pm + Pm⁻¹ = R ^ 2 ∧
    1 - (Pm ^ 2)⁻¹ ≤ s ∧ R * a * (1 - s) < 2 * s ∧ s < 1 := by
  have hR0 : 0 < R := (Real.sqrt_nonneg _).trans_lt hR
  have hR2 := two_lt_sq hR
  have hD : 0 < (R ^ 2) ^ 2 - 4 := by nlinarith
  have hq := Real.sq_sqrt hD.le
  have hq0 := Real.sqrt_pos.2 hD
  set q := √((R ^ 2) ^ 2 - 4)
  have hP : 1 < (R ^ 2 + q) / 2 := by linarith
  have hP' : ((R ^ 2 + q) / 2)⁻¹ = (R ^ 2 - q) / 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (-1 / 4) * hq)
  set Pm := (R ^ 2 + q) / 2
  have h1 : 0 < min (Pm ^ 2)⁻¹ (R * a + 2)⁻¹ := lt_min (by positivity) (by positivity)
  refine ⟨1 - min (Pm ^ 2)⁻¹ (R * a + 2)⁻¹, Pm, hP, ?_, ?_, ?_, ?_⟩
  · rw [hP']
    simp only [Pm]
    ring
  · linarith [min_le_left (Pm ^ 2)⁻¹ (R * a + 2)⁻¹]
  · have h2 := min_le_right (Pm ^ 2)⁻¹ (R * a + 2)⁻¹
    have h3 : (R * a + 2) * min (Pm ^ 2)⁻¹ (R * a + 2)⁻¹ ≤ 1 := by
      calc _ ≤ (R * a + 2) * (R * a + 2)⁻¹ := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    linarith
  · linarith

/-- **Lemma 3.2** (the bound). -/
theorem lemma_3_2 (ha : 0 < a) (hR : √2 < R) (hg : IsApprox a R g) {z : Plane}
    (hz : z ∈ dom a R) :
    vsq g z < Real.exp (2 * z 1 / a) ∧ wsq g z < Real.exp (-(2 * z 1 / a)) ∧ |d1 0 g z| < 1 ∧
      -(Real.exp (-(2 * z 1 / a)) / 2) < d1 1 g z ∧ d1 1 g z < Real.exp (2 * z 1 / a) / 2 := by
  obtain ⟨s, Pm, hP, hPm, hs, hs', hs1⟩ := exists_margin ha hR
  obtain ⟨h1, h2⟩ := lemma_3_2_margin ha hR hg hP hPm hs hs' hs1.le hz
  have hp := pp_pos a (z 1)
  have hu := uu_pos a (z 1)
  have hpu := pp_mul_uu a (z 1)
  change vsq g z ≤ s * pp a (z 1) at h1
  change wsq g z ≤ s * uu a (z 1) at h2
  change vsq g z < pp a (z 1) ∧ wsq g z < uu a (z 1) ∧ |d1 0 g z| < 1 ∧
    -(uu a (z 1) / 2) < d1 1 g z ∧ d1 1 g z < pp a (z 1) / 2
  have h3 : vsq g z < pp a (z 1) := h1.trans_lt (by nlinarith)
  have h4 : wsq g z < uu a (z 1) := h2.trans_lt (by nlinarith)
  set N := √(d1 0 g z ^ 2 + d1 1 g z ^ 2) with hN
  have hN2 : N ^ 2 = d1 0 g z ^ 2 + d1 1 g z ^ 2 := Real.sq_sqrt (by positivity)
  have hNle : |d1 1 g z| ≤ N := Real.abs_le_sqrt (by nlinarith [sq_nonneg (d1 0 g z)])
  have hv : vsq g z = N + d1 1 g z := rfl
  have hw : wsq g z = N - d1 1 g z := rfl
  have h5 : 0 ≤ vsq g z := by rw [hv]; linarith [neg_abs_le (d1 1 g z)]
  have h6 : 0 ≤ wsq g z := by rw [hw]; linarith [le_abs_self (d1 1 g z)]
  refine ⟨h3, h4, ?_, ?_, ?_⟩
  · refine abs_lt_of_sq_lt_sq (b := 1) ?_ zero_le_one
    calc d1 0 g z ^ 2 = vsq g z * wsq g z := by rw [hv, hw]; linear_combination -hN2
      _ < pp a (z 1) * uu a (z 1) := mul_lt_mul'' h3 h4 h5 h6
      _ = 1 ^ 2 := by rw [hpu, one_pow]
  · linarith
  · linarith

end DomainWall
