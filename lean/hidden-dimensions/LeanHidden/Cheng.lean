/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SpecialFunctions.BesselZeroBounds
import Geomlib.Spectral.Cheng
import LeanHidden.Density
import LeanHidden.Geodesics
import LeanHidden.OnePoint

/-!
# The bound that follows from the inequality of Cheng

Context (true and complete): pure mathematics (spectral geometry). Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 1, the sentence "Cheng's bound
`λ₁ ≤ (2 j_{n/2-1,1} / D)²` and `V ≤ ω_n Dⁿ` give `m ≤ 14.3898` for `n = 7`". Here `D` is the
diameter; `besselZero m` is the first positive zero of `J_{m/2}`, so `j_{n/2-1,1}` is
`besselZero (n - 2)`.

## Main statements

* `cheng`: the inequality of Cheng for every closed manifold of dimension `n ≥ 3`, `Ric ≥ 0`.
* `vol_real_univ_le_diam_pow`: `V ≤ ω_n Dⁿ`.
* `massNumber_le_cheng`: `m ≤ 2 j_{n/2-1,1} ω_n^{1/n}`.
* `massNumber_seven_le_cheng`: `m ≤ 14.3898` for `n = 7`.
-/

open MeasureTheory Set Filter Metric MetricMeasure
open scoped ENNReal NNReal Topology

noncomputable section

universe w

variable {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Two points of a closed manifold whose distance is the diameter; they are different. -/
theorem IsClosedRicciNonneg.exists_dist_eq_diam {n : ℕ} (hn : 0 < n)
    (hM : IsClosedRicciNonneg n M) :
    ∃ p q : M, dist p q = diam (univ : Set M) ∧ p ≠ q := by
  have : CompactSpace M := hM.1
  have : ConnectedSpace M := hM.2.1
  obtain ⟨⟨p, q⟩, -, h1⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := M × M))
    (continuous_dist (α := M)).continuousOn
  have h2 : ∀ x y : M, dist x y ≤ dist p q := fun x y => h1 (mem_univ (x, y))
  refine ⟨p, q, le_antisymm
    (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ p) (mem_univ q))
    (diam_le_of_forall_dist_le dist_nonneg fun x _ y _ => h2 x y), ?_⟩
  rintro rfl
  have := hM.isFiniteMeasure_vol
  obtain ⟨θ, hθ, -⟩ := (bishopGromov _ M hM p).exists_hasRadialProfile hn
    (hM.hasDensityAt p)
  have h3 : ∀ᵐ x ∂vol n M, False := (hθ.ae_dist_ne 0).mono fun x hx =>
    hx (le_antisymm ((h2 x p).trans_eq (dist_self p)) dist_nonneg)
  have h4 := hM.vol_real_univ_pos
  rw [ae_iff] at h3
  simp only [not_false_eq_true, ofPred_true] at h3
  rw [measureReal_def, h3] at h4
  exact lt_irrefl _ h4

/-- The diameter of a closed manifold is positive. -/
theorem IsClosedRicciNonneg.diam_pos {n : ℕ} (hn : 0 < n)
    (hM : IsClosedRicciNonneg n M) :
    0 < diam (univ : Set M) := by
  obtain ⟨p, q, h1, h2⟩ := hM.exists_dist_eq_diam hn
  exact h1 ▸ dist_pos.2 h2

/-- **The inequality of Cheng** `λ₁ ≤ (2 j_{n/2-1,1} / D)²` for a closed manifold of dimension
`n = m + 2 ≥ 3` with `Ric ≥ 0` and the diameter `D`. -/
theorem cheng {m : ℕ} (hm : 0 < m) (hM : IsClosedRicciNonneg (m + 2) M) :
    firstEigenvalue (vol (m + 2) M) ≤ (2 * besselZero m / diam (univ : Set M)) ^ 2 := by
  have := hM.isFiniteMeasure_vol
  obtain ⟨p, q, h1, h2⟩ := hM.exists_dist_eq_diam (by lia)
  obtain ⟨θ, hθ, -⟩ := (bishopGromov _ M hM p).exists_hasRadialProfile (by lia)
    (hM.hasDensityAt p)
  obtain ⟨θ', hθ', -⟩ := (bishopGromov _ M hM q).exists_hasRadialProfile (by lia)
    (hM.hasDensityAt q)
  have h3 : vol (m + 2) M ≠ 0 := fun h => by
    have := hM.vol_real_univ_pos
    simp [h] at this
  rw [← h1]
  exact firstEigenvalue_le_of_dist hm hθ hθ' h3 h2

/-- `V ≤ ω_n Dⁿ`, by Bishop and Gromov. -/
theorem vol_real_univ_le_diam_pow {n : ℕ} (hn : 0 < n) (hM : IsClosedRicciNonneg n M) :
    (vol n M).real univ ≤ omega n * diam (univ : Set M) ^ n := by
  have : CompactSpace M := hM.1
  obtain ⟨p, -⟩ := hM.exists_dist_eq_diam hn
  have h1 : closedBall p (diam (univ : Set M)) = univ := eq_univ_of_forall fun x =>
    mem_closedBall.2 (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ p))
  have h2 := hM.vol_closedBall_le hn p (hM.diam_pos hn)
  rw [h1] at h2
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (omega_pos n).le (pow_nonneg diam_nonneg n)) h2

/-- **The two inequalities give `m ≤ 2 j_{n/2-1,1} ω_n^{1/n}`**, `n = m + 2 ≥ 3`. -/
theorem massNumber_le_cheng {m : ℕ} (hm : 0 < m) (hM : IsClosedRicciNonneg (m + 2) M) :
    massNumber (m + 2) M ≤ 2 * besselZero m * omega (m + 2) ^ (1 / (m + 2 : ℕ) : ℝ) := by
  have hD := hM.diam_pos (by lia)
  have hj := besselZero_pos hm
  have h1 : √(firstEigenvalue (vol (m + 2) M)) ≤ 2 * besselZero m / diam (univ : Set M) :=
    Real.sqrt_le_iff.2 ⟨by positivity, cheng hm hM⟩
  have h2 : (vol (m + 2) M).real univ ^ (1 / (m + 2 : ℕ) : ℝ) ≤
      omega (m + 2) ^ (1 / (m + 2 : ℕ) : ℝ) * diam (univ : Set M) := by
    refine (Real.rpow_le_rpow measureReal_nonneg (vol_real_univ_le_diam_pow (by lia) hM)
      (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (omega_pos _).le (by positivity), one_div,
      Real.pow_rpow_inv_natCast hD.le (by lia)]
  calc massNumber (m + 2) M ≤ 2 * besselZero m / diam (univ : Set M) *
        (omega (m + 2) ^ (1 / (m + 2 : ℕ) : ℝ) * diam (univ : Set M)) := by
        rw [massNumber]
        gcongr
    _ = _ := by field_simp

/-- The first zero `5.763459…` of `J_{5/2}`. -/
theorem besselZero_five_mem_Ioo : besselZero 5 ∈ Ioo (5.763459 : ℝ) 5.76346 := by
  have h0 (k : ℕ) (a : ℚ) (ha : |a ^ 2| ≤ 50) :
      |radialBessel (5 + 2 + 2 * k) a - horner (7 / 2 + k) (a ^ 2) 30 0| ≤ 1 / 10 ^ 20 := by
    have h1 := abs_hyp_sub_horner_le (c := 7 / 2 + k) (u := a ^ 2)
      (by linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]) ha
    have h2 : (((5 + 2 + 2 * k : ℕ) : ℝ) / 2) = ((7 / 2 + k : ℚ) : ℝ) := by
      push_cast
      ring
    rw [radialBessel_eq_hyp (by lia), h2]
    exact_mod_cast h1
  refine ⟨lt_besselZero_of_forall_pos (by norm_num) 14 (by norm_num) fun k hk => ?_, ?_⟩
  · have h1 : ∀ k < 14, 1 / 10 ^ 20 < horner (7 / 2 + (k : ℕ)) (5.763459 ^ 2) 30 0 := by
      decide +kernel
    have h2 : ((1 / 10 ^ 20 : ℚ) : ℝ) < horner (7 / 2 + (k : ℕ)) (5.763459 ^ 2) 30 0 := by
      exact_mod_cast h1 k hk
    have h3 := (abs_le.1 (h0 k 5.763459 (by norm_num [abs_of_nonneg]))).1
    push_cast at h2 h3 ⊢
    norm_num at h2 h3 ⊢
    linarith
  · have h1 : horner (7 / 2) (5.76346 ^ 2) 30 0 < -(1 / 10 ^ 20) := by decide +kernel
    have h2 : (horner (7 / 2) (5.76346 ^ 2) 30 0 : ℝ) < ((-(1 / 10 ^ 20) : ℚ) : ℝ) := by
      exact_mod_cast h1
    have h3 := (abs_le.1 (h0 0 5.76346 (by norm_num [abs_of_nonneg]))).2
    refine (besselZero_mem_Ioo (a := 0) (by norm_num) (by simp) (by norm_num) ?_).2
    push_cast at h2 h3 ⊢
    norm_num at h2 h3 ⊢
    linarith

/-- The number `2 j_{5/2,1} ω₇^{1/7} = 14.38975…`. -/
theorem cheng_bound_seven :
    2 * besselZero 5 * omega 7 ^ (1 / (7 : ℕ) : ℝ) ∈ Ioo (14.38974 : ℝ) 14.38976 := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  obtain ⟨hj1, hj2⟩ := besselZero_five_mem_Ioo
  have hj0 : 0 < besselZero 5 := besselZero_pos (by norm_num)
  have h0 : 0 ≤ 2 * besselZero 5 * omega 7 ^ (1 / (7 : ℕ) : ℝ) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (omega_pos 7).le _)
  have h1 : (2 * besselZero 5 * omega 7 ^ (1 / (7 : ℕ) : ℝ)) ^ 7 =
      (2 * besselZero 5) ^ 7 * (16 * Real.pi ^ 3 / 105) := by
    rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (omega_pos 7).le (by norm_num), omega_seven]
  constructor
  · refine lt_of_pow_lt_pow_left₀ 7 h0 ?_
    rw [h1]
    calc (14.38974 : ℝ) ^ 7 <
        (2 * 5.763459) ^ 7 * (16 * 3.14159265358979323846 ^ 3 / 105) := by norm_num
      _ ≤ (2 * besselZero 5) ^ 7 * (16 * Real.pi ^ 3 / 105) := by gcongr
  · refine lt_of_pow_lt_pow_left₀ 7 (by norm_num) ?_
    rw [h1]
    calc (2 * besselZero 5) ^ 7 * (16 * Real.pi ^ 3 / 105) ≤
        (2 * 5.76346) ^ 7 * (16 * 3.14159265358979323847 ^ 3 / 105) := by gcongr
      _ < (14.38976 : ℝ) ^ 7 := by norm_num

/-- **`m ≤ 14.3898` for `n = 7`**, from the inequality of Cheng and `V ≤ ω₇ D⁷`. -/
theorem massNumber_seven_le_cheng (hM : IsClosedRicciNonneg 7 M) : massNumber 7 M ≤ 14.3898 :=
  (massNumber_le_cheng (m := 5) (by norm_num) hM).trans
    (cheng_bound_seven.2.le.trans (by norm_num))

end
