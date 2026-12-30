/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Two lemmas to absorb a term into the left side of an estimate

## Main results

* `exists_const_of_le_mul_add_rpow`: from `φ s ≤ θ φ t + a (t - s) ^ (-p) + d` for all `s < t` in an
  interval `[r₀, r₁]`, with `θ < 1` and `φ` bounded above, follows
  `φ r₀ ≤ C (a (r₁ - r₀) ^ (-p) + d)` with a constant that depends on `θ` and `p` only.
* `IsCompactOperator.exists_norm_le_add`: **Ehrling's lemma** for a compact operator `S` and an
  injective operator `j`: `‖S x‖ ≤ ε ‖x‖ + C ‖j (S x)‖`.
-/

open Set Filter
open scoped Topology

/-- **The iteration lemma.** If `φ s ≤ θ φ t + a (t - s) ^ (-p) + d` for all `s < t` in `[r₀, r₁]`,
with `θ < 1`, and if `φ` is bounded above, by any number `M`, then
`φ r₀ ≤ C (a (r₁ - r₀) ^ (-p) + d)`. The constant `C` depends on `θ` and `p` only. -/
theorem exists_const_of_le_mul_add_rpow {θ p : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ < 1) (hp : 0 ≤ p) :
    ∃ C : ℝ, ∀ (φ : ℝ → ℝ) (r₀ r₁ a d M : ℝ), r₀ < r₁ → 0 ≤ a → 0 ≤ d →
      (∀ s ∈ Icc r₀ r₁, φ s ≤ M) →
      (∀ s ∈ Icc r₀ r₁, ∀ t ∈ Icc r₀ r₁, s < t → φ s ≤ θ * φ t + a * (t - s) ^ (-p) + d) →
      φ r₀ ≤ C * (a * (r₁ - r₀) ^ (-p) + d) := by
  -- a number `τ < 1` with `θ τ ^ (-p) < 1`
  obtain ⟨τ, ⟨hτ0, hτ1⟩, hτ⟩ : ∃ τ ∈ Ioo (0 : ℝ) 1, θ * τ ^ (-p) < 1 := by
    have h2 : Tendsto (fun τ : ℝ => θ * τ ^ (-p)) (𝓝[<] 1) (𝓝 θ) := by
      have h3 := ((Real.continuousAt_rpow_const 1 (-p) (Or.inl one_ne_zero)).const_mul θ).tendsto
      rw [Real.one_rpow, mul_one] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h3 : ∀ᶠ τ : ℝ in 𝓝[<] 1, τ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    exact (h3.and (h2.eventually (gt_mem_nhds h₁))).exists
  set q := θ * τ ^ (-p) with hq
  set κ := (1 - τ) ^ (-p) with hκ
  have hq0 : 0 < 1 - q := by linarith
  have h1τ : 0 < 1 - τ := by linarith
  have hκ1 : 1 ≤ κ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1τ (by linarith) (by linarith)
  refine ⟨κ / (1 - q), fun φ r₀ r₁ a d M hr ha hd hM h => ?_⟩
  -- the supremum of `(r₁ - s) ^ p φ s`
  set ψ : ℝ → ℝ := fun s => (r₁ - s) ^ p * φ s with hψ
  have hbd : BddAbove (ψ '' Ico r₀ r₁) := by
    refine ⟨(r₁ - r₀) ^ p * |M|, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h3 : 0 ≤ r₁ - s := by linarith [hs.2]
    calc (r₁ - s) ^ p * φ s ≤ (r₁ - s) ^ p * |M| :=
          mul_le_mul_of_nonneg_left ((hM s ⟨hs.1, hs.2.le⟩).trans (le_abs_self M))
            (Real.rpow_nonneg h3 p)
      _ ≤ (r₁ - r₀) ^ p * |M| := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow h3 (by linarith [hs.1]) hp) (abs_nonneg M)
  have hr' : 0 < r₁ - r₀ := by linarith
  set P := sSup (ψ '' Ico r₀ r₁) with hP
  have hstep : ∀ s ∈ Ico r₀ r₁, ψ s ≤ q * P + (a * κ + d * (r₁ - r₀) ^ p) := by
    intro s hs
    have hs' : 0 < r₁ - s := by linarith [hs.2]
    set t := r₁ - τ * (r₁ - s) with ht
    have ht1 : r₁ - t = τ * (r₁ - s) := by rw [ht]; ring
    have ht2 : t - s = (1 - τ) * (r₁ - s) := by rw [ht]; ring
    have hts : s < t := by linarith [mul_pos h1τ hs']
    have htr : t < r₁ := by linarith [mul_pos hτ0 hs']
    have htI : t ∈ Ico r₀ r₁ := ⟨hs.1.trans hts.le, htr⟩
    have h3 := h s ⟨hs.1, hs.2.le⟩ t ⟨htI.1, htI.2.le⟩ hts
    have h4 : ψ t ≤ P := le_csSup hbd (mem_image_of_mem ψ htI)
    have hsp : 0 < (r₁ - s) ^ p := Real.rpow_pos_of_pos hs' p
    have h5 : (r₁ - s) ^ p * (θ * φ t) = q * ψ t := by
      have h6 : ψ t = τ ^ p * (r₁ - s) ^ p * φ t := by
        rw [hψ, ← Real.mul_rpow hτ0.le hs'.le, ← ht1]
      have h7 : τ ^ (-p) * τ ^ p = 1 := by rw [← Real.rpow_add hτ0]; simp
      rw [h6, hq]
      linear_combination (-(θ * (r₁ - s) ^ p * φ t)) * h7
    have h6 : (r₁ - s) ^ p * (a * (t - s) ^ (-p)) = a * κ := by
      have h7 : (r₁ - s) ^ p * (r₁ - s) ^ (-p) = 1 := by rw [← Real.rpow_add hs']; simp
      rw [ht2, Real.mul_rpow h1τ.le hs'.le, hκ]
      linear_combination (a * (1 - τ) ^ (-p)) * h7
    have h7 : (r₁ - s) ^ p * d ≤ d * (r₁ - r₀) ^ p := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs'.le (by linarith [hs.1]) hp) hd
    have h8 : q * ψ t ≤ q * P :=
      mul_le_mul_of_nonneg_left h4 (mul_nonneg h₀ (Real.rpow_nonneg hτ0.le _))
    have h9 := mul_le_mul_of_nonneg_left h3 hsp.le
    calc ψ s = (r₁ - s) ^ p * φ s := rfl
      _ ≤ (r₁ - s) ^ p * (θ * φ t + a * (t - s) ^ (-p) + d) := h9
      _ = q * ψ t + a * κ + (r₁ - s) ^ p * d := by rw [mul_add, mul_add, h5, h6]
      _ ≤ _ := by linarith
  have hmem : r₀ ∈ Ico r₀ r₁ := ⟨le_rfl, hr⟩
  have hPle : P * (1 - q) ≤ a * κ + d * (r₁ - r₀) ^ p := by
    have : P ≤ q * P + (a * κ + d * (r₁ - r₀) ^ p) := by
      refine csSup_le ⟨_, mem_image_of_mem ψ hmem⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact hstep s hs
    linarith
  have h3 : ψ r₀ ≤ (a * κ + d * (r₁ - r₀) ^ p) / (1 - q) :=
    (le_csSup hbd (mem_image_of_mem ψ hmem)).trans ((le_div_iff₀ hq0).2 hPle)
  have h4 : (r₁ - r₀) ^ (-p) * (r₁ - r₀) ^ p = 1 := by rw [← Real.rpow_add hr']; simp
  have h5 : 0 < (r₁ - r₀) ^ (-p) := Real.rpow_pos_of_pos hr' _
  calc φ r₀ = (r₁ - r₀) ^ (-p) * ψ r₀ := by rw [hψ, ← mul_assoc, h4, one_mul]
    _ ≤ (r₁ - r₀) ^ (-p) * ((a * κ + d * (r₁ - r₀) ^ p) / (1 - q)) :=
        mul_le_mul_of_nonneg_left h3 h5.le
    _ = (a * κ * (r₁ - r₀) ^ (-p) + d) / (1 - q) := by
        rw [← mul_div_assoc]
        congr 1
        linear_combination d * h4
    _ ≤ (a * κ * (r₁ - r₀) ^ (-p) + d * κ) / (1 - q) := by
        gcongr
        exact le_mul_of_one_le_right hd hκ1
    _ = κ / (1 - q) * (a * (r₁ - r₀) ^ (-p) + d) := by ring

/-- **Ehrling's lemma.** If `S` is a compact operator and `j` is injective, then for every `ε > 0`
there is `C` with `‖S x‖ ≤ ε ‖x‖ + C ‖j (S x)‖`. -/
theorem IsCompactOperator.exists_norm_le_add {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {S : X →L[ℝ] Y} (hS : IsCompactOperator S) {j : Y →L[ℝ] Z}
    (hj : Function.Injective j) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ x, ‖S x‖ ≤ ε * ‖x‖ + C * ‖j (S x)‖ := by
  obtain ⟨K, hK, hSK⟩ := hS.image_closedBall_subset_compact 1
  -- a lower bound for `j` on the part of `K` outside the ball of radius `ε`
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ y ∈ K, ε ≤ ‖y‖ → m ≤ ‖j y‖ := by
    have hK' : IsCompact (K ∩ {y | ε ≤ ‖y‖}) :=
      hK.inter_right (isClosed_le continuous_const continuous_norm)
    rcases (K ∩ {y | ε ≤ ‖y‖}).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy hy' => absurd (h ▸ ⟨hy, hy'⟩ : y ∈ (∅ : Set Y)) (notMem_empty y)⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hK'.exists_isMinOn h j.continuous.norm.continuousOn
      refine ⟨‖j y₀‖, norm_pos_iff.2 fun h0 => ?_, fun y hy hy' => hmin ⟨hy, hy'⟩⟩
      have h1 : y₀ = 0 := hj (by rw [h0, map_zero])
      have h2 : ε ≤ ‖y₀‖ := hy₀.2
      rw [h1, norm_zero] at h2
      linarith
  have hunit : ∀ x, ‖x‖ = 1 → ‖S x‖ ≤ ε + ‖S‖ / m * ‖j (S x)‖ := by
    intro x hx
    rcases le_total ε ‖S x‖ with h | h
    · have h1 := hmK (S x) (hSK (mem_image_of_mem S (by simp [hx]))) h
      have h2 : ‖S x‖ ≤ ‖S‖ := by simpa [hx] using S.le_opNorm x
      have h3 : ‖S‖ ≤ ‖S‖ / m * ‖j (S x)‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg S)
      linarith
    · have : 0 ≤ ‖S‖ / m * ‖j (S x)‖ := by positivity
      linarith
  refine ⟨‖S‖ / m, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 := hunit (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'.ne'])
    rw [map_smul, map_smul, norm_smul, norm_smul, norm_inv, norm_norm] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hx'.le
    calc ‖S x‖ = ‖x‖ * (‖x‖⁻¹ * ‖S x‖) := by field_simp
      _ ≤ ‖x‖ * (ε + ‖S‖ / m * (‖x‖⁻¹ * ‖j (S x)‖)) := h2
      _ = _ := by field_simp

/-! ### Examples -/

/-- The iteration lemma for `φ s = 2 - s` on `[0, 1]`, with `θ = 1 / 2`, `p = 1`, `a = 1`, `d = 1`.
Here `φ 0 = 2`, so the constant is at least `1`. -/
example : ∃ C : ℝ, 1 ≤ C ∧ 2 ≤ C * (1 * (1 - 0) ^ (-1 : ℝ) + 1) := by
  obtain ⟨C, hC⟩ := exists_const_of_le_mul_add_rpow (θ := 1 / 2) (p := 1) (by norm_num)
    (by norm_num) zero_le_one
  have h := hC (fun s => 2 - s) 0 1 1 1 2 one_pos zero_le_one zero_le_one
    (fun s hs => by linarith [hs.1]) fun s hs t ht hst => ?_
  · have h' : 1 ≤ C := by norm_num at h; exact h
    exact ⟨C, h', by norm_num; exact h'⟩
  · have h1 : 0 < t - s := by linarith
    have h2 : 1 ≤ (t - s) ^ (-1 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1 (by linarith [hs.1, ht.2]) (by norm_num)
    linarith [hs.1, ht.2]

/-- Ehrling's lemma for the identity of the line, `j x = x / 2` and `ε = 1 / 2`. The value at
`x = 1` shows that `C ≥ 1`. -/
example : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, ‖x‖ ≤ 1 / 2 * ‖x‖ + C * ‖(1 / 2 : ℝ) * x‖ := by
  obtain ⟨C, hC⟩ := IsCompactOperator.exists_norm_le_add (S := ContinuousLinearMap.id ℝ ℝ)
    (isCompactOperator_id_iff_locallyCompactSpace.2 inferInstance)
    (j := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (fun x y h => by simpa using h)
    (ε := 1 / 2) (by norm_num)
  refine ⟨C, ?_, fun x => by simpa using hC x⟩
  have := hC 1
  norm_num at this
  linarith
