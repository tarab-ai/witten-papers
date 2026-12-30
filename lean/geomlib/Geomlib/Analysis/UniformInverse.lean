/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.FixedPointBall
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Families of equations with uniformly invertible linear parts

## Main results

* `exists_zero_of_bijective`: the equation `e + L x + Q x = 0`, where `L` is bijective with a bound
  for the inverse and `Q` is quadratic, has exactly one solution in a ball, if `e` is small.
* `exists_tendsto_zero_of_uniform_inverse`: a family of such equations between spaces that depend on
  the index, with uniform constants and `e → 0`: the solutions tend to `0`.
-/

open Filter Set Metric
open scoped Topology

/-- The equation `e + L x + Q x = 0` with a bijective `L`, `‖x‖ ≤ C ‖L x‖`, and a quadratic `Q`:
if `e` is small, there is exactly one solution in the ball of radius `ρ`, and it is of the size of
`e`. -/
theorem exists_zero_of_bijective {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : X →L[ℝ] Y} {Q : X → Y} {e : Y}
    {C Cq ρ : ℝ} (hL : Function.Bijective L) (hLC : ∀ x, ‖x‖ ≤ C * ‖L x‖) (hC : 0 ≤ C)
    (hCq : 0 ≤ Cq) (hρ : 0 ≤ ρ) (hQ0 : Q 0 = 0)
    (hQ : ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖Q x - Q y‖ ≤ Cq * (‖x‖ + ‖y‖) * ‖x - y‖)
    (h₁ : 2 * (C * Cq * ρ) < 1) (h₂ : 2 * (C * ‖e‖) ≤ ρ) :
    ∃ x, e + L x + Q x = 0 ∧ ‖x‖ ≤ 2 * (C * ‖e‖) ∧
      ∀ y, ‖y‖ ≤ ρ → e + L y + Q y = 0 → y = x := by
  let L' := LinearEquiv.ofBijective L.toLinearMap hL
  have hL' (y : Y) : L (L'.symm y) = y := L'.apply_symm_apply y
  let P : Y →L[ℝ] X := L'.symm.toLinearMap.mkContinuous C fun y => by
    have h := hLC (L'.symm y)
    rwa [hL'] at h
  have hP (y : Y) : ‖P y‖ ≤ C * ‖y‖ := by
    have h := hLC (L'.symm y)
    rwa [hL'] at h
  have hPL (x : X) : P (L x) = x := L'.symm_apply_apply x
  obtain ⟨x, ⟨hx, hx0⟩, hu⟩ := existsUnique_zero_of_approx_inverse (A := L) (P := P) (Q := Q)
    (e := e) (δ := 0) (β := C * Cq) (γ := 0) L'.symm.injective hQ0 hρ (by positivity) le_rfl (hP e)
    (by rw [show ContinuousLinearMap.id ℝ X - P ∘L L = 0 from
      ContinuousLinearMap.ext fun x => by simp [hPL], norm_zero])
    (fun x hx y hy => by
      refine (hP _).trans ((mul_le_mul_of_nonneg_left
        (hQ x y (mem_closedBall_zero_iff.1 hx) (mem_closedBall_zero_iff.1 hy)) hC).trans_eq ?_)
      ring)
    (by nlinarith) (by linarith)
  have hxρ : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.1 hx
  refine ⟨x, hx0, ?_, fun y hy h => hu y ⟨mem_closedBall_zero_iff.2 hy, h⟩⟩
  have h1 : x = -P (e + Q x) := by
    have h2 : L x = -(e + Q x) := by
      rw [eq_neg_iff_add_eq_zero, ← hx0]
      abel
    rw [← map_neg, ← h2, hPL]
  have h2 : ‖Q x‖ ≤ Cq * ‖x‖ * ‖x‖ := by
    simpa [hQ0] using hQ x 0 hxρ (by simpa using hρ)
  have h3 : ‖x‖ ≤ C * (‖e‖ + Cq * ‖x‖ * ‖x‖) := by
    conv_lhs => rw [h1, norm_neg]
    exact (hP _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) hC)
  have h4 : C * Cq * ‖x‖ * ‖x‖ ≤ C * Cq * ρ * ‖x‖ := by gcongr
  nlinarith [norm_nonneg x]

/-- **Small solutions of a family of equations** `E + L ν + Q ν = 0`, where `E → 0`, `L` has a
uniformly bounded inverse and `Q` is uniformly quadratic: for almost all indices there is exactly
one solution in a fixed ball, and it tends to `0`. -/
theorem exists_tendsto_zero_of_uniform_inverse {ι : Type*} {l : Filter ι} {H K : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
    [∀ i, NormedAddCommGroup (K i)] [∀ i, NormedSpace ℝ (K i)] (E : ∀ i, K i)
    (L : ∀ i, H i →L[ℝ] K i) (Q : ∀ i, H i → K i) (hQ0 : ∀ i, Q i 0 = 0)
    (hE : Tendsto (fun i => ‖E i‖) l (𝓝 0)) {C : ℝ}
    (hL : ∀ᶠ i in l, Function.Bijective (L i) ∧ ∀ ν, ‖ν‖ ≤ C * ‖L i ν‖) {Cq ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hQ : ∀ᶠ i in l, ∀ ν ν' : H i, ‖ν‖ ≤ ρ₀ → ‖ν'‖ ≤ ρ₀ →
      ‖Q i ν - Q i ν'‖ ≤ Cq * (‖ν‖ + ‖ν'‖) * ‖ν - ν'‖) :
    ∃ ν : ∀ i, H i, Tendsto (fun i => ‖ν i‖) l (𝓝 0) ∧ ∃ ρ > 0, ∀ᶠ i in l,
      E i + L i (ν i) + Q i (ν i) = 0 ∧ ‖ν i‖ ≤ 2 * C * ‖E i‖ ∧
        ∀ ν', ‖ν'‖ ≤ ρ → E i + L i ν' + Q i ν' = 0 → ν' = ν i := by
  set D := max C 0
  set Dq := max Cq 0
  have hD : 0 ≤ D := le_max_right _ _
  have hDq : 0 ≤ Dq := le_max_right _ _
  -- the radius
  set ρ := min ρ₀ (1 / (2 * (D * Dq + 1)))
  have hρ : 0 < ρ := lt_min hρ₀ (by positivity)
  have h₁ : 2 * (D * Dq * ρ) < 1 := by
    have h1 : ρ * (2 * (D * Dq + 1)) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    linarith
  have h₂ : ∀ᶠ i in l, 2 * (D * ‖E i‖) ≤ ρ := by
    have h1 : Tendsto (fun i => 2 * (D * ‖E i‖)) l (𝓝 0) := by
      simpa using (hE.const_mul D).const_mul 2
    exact h1.eventually_le_const hρ
  have key : ∀ᶠ i in l, ∃ ν : H i, E i + L i ν + Q i ν = 0 ∧ ‖ν‖ ≤ 2 * C * ‖E i‖ ∧
      ∀ ν', ‖ν'‖ ≤ ρ → E i + L i ν' + Q i ν' = 0 → ν' = ν := by
    filter_upwards [hL, hQ, h₂] with i ⟨h1, h2⟩ h3 h4
    obtain ⟨ν, k1, k2, k3⟩ := exists_zero_of_bijective h1 (fun x => (h2 x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) hD hDq hρ.le (hQ0 i)
      (fun x y hx hy => (h3 x y (hx.trans (min_le_left _ _)) (hy.trans (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (norm_nonneg _))) h₁ h4
    refine ⟨ν, k1, k2.trans_eq ?_, k3⟩
    rcases le_or_gt 0 C with h5 | h5
    · rw [max_eq_left h5, mul_assoc]
    · -- a negative `C`: the spaces are zero
      obtain ⟨x, hx⟩ := h1.2 (E i)
      have h6 := (norm_nonneg _).trans (h2 x)
      rw [hx] at h6
      have h7 : ‖E i‖ = 0 := by nlinarith [norm_nonneg (E i)]
      rw [h7]
      ring
  have h (i : ι) : ∃ ν : H i, (∃ ν : H i, E i + L i ν + Q i ν = 0 ∧ ‖ν‖ ≤ 2 * C * ‖E i‖ ∧
      ∀ ν', ‖ν'‖ ≤ ρ → E i + L i ν' + Q i ν' = 0 → ν' = ν) → E i + L i ν + Q i ν = 0 ∧
        ‖ν‖ ≤ 2 * C * ‖E i‖ ∧ ∀ ν', ‖ν'‖ ≤ ρ → E i + L i ν' + Q i ν' = 0 → ν' = ν := by
    by_cases hi : ∃ ν : H i, E i + L i ν + Q i ν = 0 ∧ ‖ν‖ ≤ 2 * C * ‖E i‖ ∧
        ∀ ν', ‖ν'‖ ≤ ρ → E i + L i ν' + Q i ν' = 0 → ν' = ν
    · exact ⟨hi.choose, fun _ => hi.choose_spec⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose ν hν using h
  have hν' := key.mono fun i hi => hν i hi
  refine ⟨ν, squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hν'.mono fun i hi => hi.2.1) ?_, ρ,
    hρ, hν'⟩
  simpa using hE.const_mul (2 * C)

/-- The equations `1/i + ν + ν² = 0` have solutions `ν i` which tend to `0`, and `ν i` is the only
solution in a fixed ball. -/
example : ∃ ν : ℕ → ℝ, Tendsto (fun i => ‖ν i‖) atTop (𝓝 0) ∧ ∃ ρ > 0, ∀ᶠ i : ℕ in atTop,
    1 / (i : ℝ) + ν i + ν i ^ 2 = 0 ∧ ‖ν i‖ ≤ 2 * 1 * ‖1 / (i : ℝ)‖ ∧
      ∀ ν', ‖ν'‖ ≤ ρ → 1 / (i : ℝ) + ν' + ν' ^ 2 = 0 → ν' = ν i := by
  refine exists_tendsto_zero_of_uniform_inverse (H := fun _ => ℝ) (K := fun _ => ℝ)
    (fun i : ℕ => 1 / (i : ℝ)) (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun _ ν => ν ^ 2)
    (fun _ => by simp) ?_ (.of_forall fun _ => ⟨Function.bijective_id, fun ν => by simp⟩)
    (Cq := 1) one_pos (.of_forall fun _ ν ν' _ _ => ?_)
  · simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).norm
  · rw [show ν ^ 2 - ν' ^ 2 = (ν + ν') * (ν - ν') by ring, norm_mul, one_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
