/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Minkowski's integral inequality in `L²`

The `L²` norm of an integral is at most the integral of the `L²` norms:
`‖∫ k(·, b) dν(b)‖₂ ≤ ∫ ‖k(·, b)‖₂ dν(b)`.

## Main statements

* `ENNReal.lintegral_lintegral_sq_le`: Minkowski's integral inequality for `p = 2` and functions
  with values in `[0, ∞]`.
-/

open MeasureTheory
open scoped ENNReal

namespace ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- **Minkowski's integral inequality** for `p = 2`. -/
theorem lintegral_lintegral_sq_le [IsFiniteMeasure μ] [SFinite ν] {k : α → β → ℝ≥0∞}
    (hk : Measurable (Function.uncurry k)) :
    (∫⁻ a, (∫⁻ b, k a b ∂ν) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      ∫⁻ b, (∫⁻ a, k a b ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ∂ν := by
  set R := ∫⁻ b, (∫⁻ a, k a b ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ∂ν with hR
  let F : α → ℝ≥0∞ := fun a => ∫⁻ b, k a b ∂ν
  have hF : Measurable F := hk.lintegral_prod_right'
  -- the inequality for the truncated functions
  let G : ℕ → α → ℝ≥0∞ := fun m a => min (F a) m
  have hG : ∀ m, Measurable (G m) := fun m => hF.min measurable_const
  have h1 : ∀ m, ∫⁻ a, G m a ^ (2 : ℝ) ∂μ ≤ R ^ (2 : ℝ) := by
    intro m
    set A := ∫⁻ a, G m a ^ (2 : ℝ) ∂μ with hA
    have hAt : A ≠ ⊤ := by
      refine ((lintegral_mono fun a => ?_).trans_lt (lintegral_const_lt_top (μ := μ)
        (c := (m : ℝ≥0∞) ^ (2 : ℝ)) (by simp))).ne
      exact ENNReal.rpow_le_rpow (min_le_right _ _) (by norm_num)
    have h2 : A ≤ A ^ (1 / 2 : ℝ) * R := by
      calc A ≤ ∫⁻ a, G m a * F a ∂μ := lintegral_mono fun a => by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, pow_two]
            exact mul_le_mul' le_rfl (min_le_left _ _)
        _ = ∫⁻ a, ∫⁻ b, G m a * k a b ∂ν ∂μ := lintegral_congr fun a =>
            (lintegral_const_mul _ (hk.comp measurable_prodMk_left)).symm
        _ = ∫⁻ b, ∫⁻ a, G m a * k a b ∂μ ∂ν :=
            lintegral_lintegral_swap (((hG m).comp measurable_fst).mul hk).aemeasurable
        _ ≤ ∫⁻ b, A ^ (1 / 2 : ℝ) * (∫⁻ a, k a b ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ∂ν :=
            lintegral_mono fun b => ENNReal.lintegral_mul_le_Lp_mul_Lq μ
              Real.HolderConjugate.two_two (hG m).aemeasurable
              (hk.comp measurable_prodMk_right).aemeasurable
        _ = A ^ (1 / 2 : ℝ) * R := lintegral_const_mul _
            (((hk.pow_const _).lintegral_prod_left').pow_const _)
    rcases eq_or_ne A 0 with h0 | h0
    · rw [h0]
      exact zero_le
    have h3 : A ^ (1 / 2 : ℝ) ≠ 0 := by simp [h0, hAt]
    have h4 : A ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hAt
    have h5 : A = A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_add _ _ h0 hAt]
      norm_num
    have h6 : A ^ (1 / 2 : ℝ) ≤ R := by
      rw [← ENNReal.mul_le_mul_iff_right h3 h4, ← h5]
      exact h2
    calc A = (A ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ R ^ (2 : ℝ) := ENNReal.rpow_le_rpow h6 (by norm_num)
  have h2 : ∫⁻ a, F a ^ (2 : ℝ) ∂μ ≤ R ^ (2 : ℝ) := by
    have h3 : ∀ a, F a ^ (2 : ℝ) = ⨆ m : ℕ, G m a ^ (2 : ℝ) := by
      intro a
      refine le_antisymm ?_ (iSup_le fun m => ENNReal.rpow_le_rpow (min_le_left _ _) (by norm_num))
      rcases eq_or_ne (F a) ⊤ with h | h
      · refine le_top.trans (ENNReal.iSup_natCast.ge.trans (iSup_mono fun m => ?_))
        rw [show G m a = m by simp [G, h], show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast]
        exact_mod_cast Nat.le_self_pow two_ne_zero m
      · obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt h
        refine le_trans ?_ (le_iSup _ m)
        rw [show G m a = F a from min_eq_left hm.le]
    simp only [h3]
    rw [lintegral_iSup (fun m => (hG m).pow_const _) fun i j hij a =>
      ENNReal.rpow_le_rpow (min_le_min le_rfl (by exact_mod_cast hij)) (by norm_num)]
    exact iSup_le h1
  calc _ ≤ (R ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h2 (by norm_num)
    _ = R := by rw [← ENNReal.rpow_mul]; norm_num

end ENNReal
