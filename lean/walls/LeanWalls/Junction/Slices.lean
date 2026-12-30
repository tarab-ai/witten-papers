/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three walls that meet: the criterion on slices

Context: pure mathematics (an integral inequality for fields in a Hilbert space).
Paper: `papers/junction/junction.tex`, Lemma 4.2 (label `l:crit`), formula (crit).

* `complete_square`: the square that is completed in the proof.
* `lemma_4_2`: formula (crit), with the boundary terms.

Differences to the paper.
* `G t` is positive but need not be invertible: `G⁻¹ Z d` is replaced by a field `y` with
  `G y = Z d`.
* In the paper `A t`, `Z t` are differential operators on the slices. Here they are continuous maps
  from a space `W` of slice fields (smooth fields with a strong enough norm) to the Hilbert space.
* `d` is of class `C¹` in `t`, with values in `W`. The proof of Theorem 4.8 applies the lemma to
  `χ J_e d'`, whose derivative in `t` is only in `L²`. A step by density (smoothing in `t`) lies
  between the two; it is not in Lean.
* `κ > 0` is not needed. Fields that are `C¹` on pieces: add the formula over the pieces.
-/

open Set MeasureTheory
open scoped InnerProductSpace

namespace Junction

/-- The square that is completed: `|x + α|²_G - 2 ⟨ζ, x⟩ - κ |x|²_G` minus the terms without `x` is
`(1 - κ) |x + (α - y) / (1 - κ)|²_G`, where `ζ = G y`. -/
theorem complete_square {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : H →L[ℝ] H} (hG : G.IsPositive) {κ : ℝ} (hκ : κ < 1) (x α y : H) :
    κ * ⟪G x, x⟫_ℝ + 2 * ⟪G y, x⟫_ℝ
        + (1 - κ)⁻¹ * (2 * ⟪G y, α⟫_ℝ - ⟪y, G y⟫_ℝ - κ * ⟪G α, α⟫_ℝ) ≤
      ⟪G (x + α), x + α⟫_ℝ := by
  have h1 : 0 < 1 - κ := by linarith
  have hs (u v : H) : ⟪G u, v⟫_ℝ = ⟪G v, u⟫_ℝ := by
    rw [← real_inner_comm]
    exact (hG.isSymmetric v u).symm
  have h2 : 0 ≤ ⟪G (x + (1 - κ)⁻¹ • (α - y)), x + (1 - κ)⁻¹ • (α - y)⟫_ℝ := hG.inner_nonneg_left _
  have h3 : ⟪G (x + α), x + α⟫_ℝ - (κ * ⟪G x, x⟫_ℝ + 2 * ⟪G y, x⟫_ℝ
      + (1 - κ)⁻¹ * (2 * ⟪G y, α⟫_ℝ - ⟪y, G y⟫_ℝ - κ * ⟪G α, α⟫_ℝ)) =
      (1 - κ) * ⟪G (x + (1 - κ)⁻¹ • (α - y)), x + (1 - κ)⁻¹ • (α - y)⟫_ℝ := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hs x α, hs x y, hs α y, real_inner_comm (G y) y]
    field_simp
    ring
  have h4 := mul_nonneg h1.le h2
  linarith

/-- **Lemma 4.2** (criterion on slices, formula (crit)). `W` is the space of the slice fields
(smooth fields with any norm for which `A t`, `Z t` are continuous), `j` its inclusion in the
Hilbert space `H`. `y = G⁻¹ Z d`; `G` need not be invertible. -/
theorem lemma_4_2 {W H : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (j : W →L[ℝ] H) {κ t₀ t₁ : ℝ}
    (hκ' : κ < 1) (ht : t₀ ≤ t₁) {G : ℝ → H →L[ℝ] H} {A Z Z' : ℝ → W →L[ℝ] H} {d d' : ℝ → W}
    {y : ℝ → H} (hG : ContinuousOn G (Icc t₀ t₁)) (hGpos : ∀ t ∈ Icc t₀ t₁, (G t).IsPositive)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hZ' : ContinuousOn Z' (Icc t₀ t₁))
    (hZ : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt Z (Z' t) (Icc t₀ t₁) t)
    (hsymm : ∀ t ∈ Icc t₀ t₁, ∀ u v, ⟪Z t u, j v⟫_ℝ = ⟪j u, Z t v⟫_ℝ)
    (hd : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt d (d' t) (Icc t₀ t₁) t)
    (hd' : ContinuousOn d' (Icc t₀ t₁)) (hyc : ContinuousOn y (Icc t₀ t₁))
    (hy : ∀ t ∈ Icc t₀ t₁, G t (y t) = Z t (d t)) :
    κ * (∫ t in t₀..t₁, ⟪G t (j (d' t)), j (d' t)⟫_ℝ)
        + (⟪Z t₁ (d t₁), j (d t₁)⟫_ℝ - ⟪Z t₀ (d t₀), j (d t₀)⟫_ℝ)
        + ∫ t in t₀..t₁, ((1 - κ)⁻¹ * (2 * ⟪Z t (d t), A t (d t)⟫_ℝ - ⟪y t, Z t (d t)⟫_ℝ
            - κ * ⟪G t (A t (d t)), A t (d t)⟫_ℝ) - ⟪Z' t (d t), j (d t)⟫_ℝ) ≤
      ∫ t in t₀..t₁, ⟪G t (j (d' t) + A t (d t)), j (d' t) + A t (d t)⟫_ℝ := by
  have hdc : ContinuousOn d (Icc t₀ t₁) := fun t ht => (hd t ht).continuousWithinAt
  have hZc : ContinuousOn Z (Icc t₀ t₁) := fun t ht => (hZ t ht).continuousWithinAt
  have hjd : ContinuousOn (fun t => j (d t)) (Icc t₀ t₁) := j.continuous.comp_continuousOn hdc
  have hjd' : ContinuousOn (fun t => j (d' t)) (Icc t₀ t₁) := j.continuous.comp_continuousOn hd'
  have hAd := hA.clm_apply hdc
  have hZd := hZc.clm_apply hdc
  have hZd' := hZ'.clm_apply hdc
  have hI {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ t₁)) : IntervalIntegrable f volume t₀ t₁ :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht])
  have i1 : IntervalIntegrable (fun t => ⟪G t (j (d' t)), j (d' t)⟫_ℝ) volume t₀ t₁ :=
    hI ((hG.clm_apply hjd').inner hjd')
  have i2 : IntervalIntegrable (fun t => (1 - κ)⁻¹ * (2 * ⟪Z t (d t), A t (d t)⟫_ℝ
      - ⟪y t, Z t (d t)⟫_ℝ - κ * ⟪G t (A t (d t)), A t (d t)⟫_ℝ) - ⟪Z' t (d t), j (d t)⟫_ℝ)
      volume t₀ t₁ := hI ((((((hZd.inner hAd).const_mul 2).sub (hyc.inner hZd)).sub
    (((hG.clm_apply hAd).inner hAd).const_mul κ)).const_mul (1 - κ)⁻¹).sub (hZd'.inner hjd))
  have i3 : IntervalIntegrable (fun t => ⟪G t (j (d' t) + A t (d t)), j (d' t) + A t (d t)⟫_ℝ)
      volume t₀ t₁ := hI ((hG.clm_apply (hjd'.add hAd)).inner (hjd'.add hAd))
  have c4 : ContinuousOn (fun t => ⟪Z' t (d t), j (d t)⟫_ℝ + 2 * ⟪Z t (d t), j (d' t)⟫_ℝ)
      (Icc t₀ t₁) := (hZd'.inner hjd).add ((hZd.inner hjd').const_mul 2)
  have i4 := hI c4
  -- the boundary term
  have h1 : ∫ t in t₀..t₁, (⟪Z' t (d t), j (d t)⟫_ℝ + 2 * ⟪Z t (d t), j (d' t)⟫_ℝ) =
      ⟪Z t₁ (d t₁), j (d t₁)⟫_ℝ - ⟪Z t₀ (d t₀), j (d t₀)⟫_ℝ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun t => ⟪Z t (d t), j (d t)⟫_ℝ) ht (hZd.inner hjd) (fun t ht => ?_) i4
    have hn := Icc_mem_nhds ht.1 ht.2
    have ht' := Ioo_subset_Icc_self ht
    have h2 := ((hZ t ht').hasDerivAt hn).clm_apply ((hd t ht').hasDerivAt hn)
    have h3 := h2.inner ℝ (j.hasFDerivAt.comp_hasDerivAt t ((hd t ht').hasDerivAt hn))
    refine h3.congr_deriv ?_
    change ⟪Z t (d t), j (d' t)⟫_ℝ + ⟪Z' t (d t) + Z t (d' t), j (d t)⟫_ℝ = _
    rw [inner_add_left, hsymm t ht' (d' t) (d t), real_inner_comm (Z t (d t)) (j (d' t))]
    ring
  rw [← h1, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i1.const_mul κ) i4,
    ← intervalIntegral.integral_add ((i1.const_mul κ).add i4) i2]
  refine intervalIntegral.integral_mono_on ht (((i1.const_mul κ).add i4).add i2) i3 fun t ht => ?_
  have h2 := complete_square (hGpos t ht) hκ' (j (d' t)) (A t (d t)) (y t)
  rw [hy t ht] at h2
  linarith

theorem hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have h1 := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  have h2 : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [h2]
  refine h1.congr_deriv ?_
  have := (Real.cosh_pos t).ne'
  field_simp

/-- An example in which both sides are computed: `H = W = ℝ`, `G = 1`, `A = Z = tanh`, `d = 1`,
`κ = 1/2`. Both sides are `T - tanh T`, so the criterion is sharp here. -/
example {T : ℝ} (hT : 0 ≤ T) :
    (Real.tanh T + ∫ t in (0 : ℝ)..T, (Real.tanh t ^ 2 - (1 - Real.tanh t ^ 2)) ≤
        ∫ t in (0 : ℝ)..T, Real.tanh t ^ 2) ∧
      ∫ t in (0 : ℝ)..T, Real.tanh t ^ 2 = T - Real.tanh T ∧
      Real.tanh T + ∫ t in (0 : ℝ)..T, (Real.tanh t ^ 2 - (1 - Real.tanh t ^ 2)) =
        T - Real.tanh T := by
  have hc : Continuous Real.tanh :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_tanh t).continuousAt
  have hi : IntervalIntegrable (fun t => Real.tanh t ^ 2) volume 0 T :=
    (hc.pow 2).intervalIntegrable _ _
  have hi' : IntervalIntegrable (fun t => 1 - Real.tanh t ^ 2) volume 0 T :=
    intervalIntegrable_const.sub hi
  have h0 : ∫ t in (0 : ℝ)..T, (1 - Real.tanh t ^ 2) = Real.tanh T := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_tanh t) hi',
      Real.tanh_zero, sub_zero]
  have h1 : ∫ t in (0 : ℝ)..T, Real.tanh t ^ 2 = T - Real.tanh T := by
    rw [← h0, intervalIntegral.integral_sub intervalIntegrable_const hi]
    simp
  refine ⟨?_, h1, ?_⟩
  · have h := lemma_4_2 (W := ℝ) (H := ℝ) (ContinuousLinearMap.id ℝ ℝ) (κ := 1 / 2)
      (by norm_num) hT (G := fun _ => 1) (A := fun t => Real.tanh t • 1)
      (Z := fun t => Real.tanh t • 1) (Z' := fun t => (1 - Real.tanh t ^ 2) • 1)
      (d := fun _ => 1) (d' := fun _ => 0) (y := Real.tanh) continuousOn_const
      (fun _ _ => ContinuousLinearMap.isPositive_one) (by fun_prop) (by fun_prop)
      (fun t _ => ((hasDerivAt_tanh t).smul_const _).hasDerivWithinAt)
      (fun t _ u v => by simp; ring) (fun t _ => hasDerivWithinAt_const _ _ _) continuousOn_const
      hc.continuousOn (fun t _ => by simp)
    refine Eq.trans_le ?_ (h.trans_eq (by simp))
    simp
    refine intervalIntegral.integral_congr fun t _ => ?_
    norm_num
    ring
  · rw [intervalIntegral.integral_sub hi hi', h0, h1]
    ring

end Junction
