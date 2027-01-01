/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Measures on `ℝ` with a bounded density

A finite measure on `ℝ` that gives every interval `(r, s]` at most the mass `a (s - r)` is at most
`a` times the Lebesgue measure.

## Main statements

* `MeasureTheory.Measure.le_smul_volume_of_Ioc`: the statement above.
* `MeasureTheory.Measure.le_smul_volume_of_abs`: it is enough to know the bound for the intervals
  `(r, s]` and `[-s, -r)` with `0 ≤ r ≤ s`, if the point `0` has no mass.
-/

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

/-- A finite measure on `ℝ` that gives every interval `(r, s]` at most the mass `a (s - r)` is at
most `a` times the Lebesgue measure. -/
theorem le_smul_volume_of_Ioc {ν : Measure ℝ} [IsFiniteMeasure ν] {a : ℝ≥0}
    (h : ∀ r s, r ≤ s → ν.real (Ioc r s) ≤ a * (s - r)) : ν ≤ a • volume := by
  have h1 : ∀ r s, r ≤ s → ν.real (Iic s) = ν.real (Iic r) + ν.real (Ioc r s) := fun r s hrs => by
    rw [← measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, Iic_union_Ioc_eq_Iic hrs]
  have hG : LipschitzWith a fun t => ν.real (Iic t) := by
    refine LipschitzWith.of_le_add_mul a fun s r => ?_
    rcases le_total r s with hrs | hrs
    · rw [h1 r s hrs, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hrs)]
      gcongr
      exact h r s hrs
    · calc ν.real (Iic s) ≤ ν.real (Iic r) := measureReal_mono (Iic_subset_Iic.2 hrs)
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  let F : StieltjesFunction ℝ :=
    { toFun := fun t => a * t - ν.real (Iic t)
      mono' := fun r s hrs => by
        have h2 := h r s hrs
        have h3 := h1 r s hrs
        change a * r - ν.real (Iic r) ≤ a * s - ν.real (Iic s)
        linarith
      right_continuous' := fun t =>
        (((continuous_const.mul continuous_id).sub hG.continuous).continuousAt).continuousWithinAt }
  have h2 : F.measure + ν = a • volume := by
    refine (Measure.ext_of_Ioc (a • volume) _ fun {r s} hrs => Eq.symm ?_).symm
    have h3 := h1 r s hrs.le
    have h4 := h r s hrs.le
    rw [add_apply, F.measure_Ioc, ← ofReal_measureReal (μ := ν),
      ← ENNReal.ofReal_add _ measureReal_nonneg, smul_apply, Real.volume_Ioc,
      ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul a.coe_nonneg]
    · congr 1
      change a * s - ν.real (Iic s) - (a * r - ν.real (Iic r)) + _ = _
      linarith
    · change 0 ≤ a * s - ν.real (Iic s) - (a * r - ν.real (Iic r))
      linarith
  rw [← h2]
  exact Measure.le_add_left le_rfl

/-- It is enough to know the bound for the intervals `(r, s]` and `[-s, -r)` with `0 ≤ r ≤ s`, if
the point `0` has no mass. -/
theorem le_smul_volume_of_abs {ν : Measure ℝ} [IsFiniteMeasure ν] {a : ℝ≥0} (h0 : ν {0} = 0)
    (h : ∀ r s, 0 ≤ r → r ≤ s → ν.real (Ioc r s) ≤ a * (s - r))
    (h' : ∀ r s, 0 ≤ r → r ≤ s → ν.real (Ico (-s) (-r)) ≤ a * (s - r)) : ν ≤ a • volume := by
  have h0' : ν.real {0} = 0 := by rw [measureReal_def, h0]; rfl
  -- intervals on the negative side
  have h2 : ∀ r s, r ≤ s → s ≤ 0 → ν.real (Ioc r s) ≤ a * (s - r) := by
    intro r s hrs hs
    rcases hs.eq_or_lt with rfl | hs
    · calc ν.real (Ioc r 0) ≤ ν.real (Ico (-(-r)) (-0) ∪ {0}) := by
            refine measureReal_mono fun t ht => ?_
            rcases ht.2.eq_or_lt with rfl | h3
            · exact Or.inr rfl
            · exact Or.inl ⟨by simpa using ht.1.le, by simpa using h3⟩
        _ ≤ ν.real (Ico (-(-r)) (-0)) + ν.real {0} := measureReal_union_le _ _
        _ ≤ a * (0 - r) := by
            rw [h0', add_zero]
            simpa using h' 0 (-r) le_rfl (by linarith)
    · have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ν.real (Ioc r s) ≤ a * (s + δ - r) := by
        filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hs)] with δ hδ
        have h4 := h' (-(s + δ)) (-r) (by linarith [hδ.2]) (by linarith [hδ.1])
        rw [neg_neg, neg_neg] at h4
        have h5 : Ioc r s ⊆ Ico r (s + δ) := fun t ht => ⟨ht.1.le, by linarith [ht.2, hδ.1]⟩
        exact (measureReal_mono h5).trans (h4.trans_eq (by ring))
      have h4 : Tendsto (fun δ : ℝ => a * (s + δ - r)) (𝓝[>] 0) (𝓝 (a * (s + 0 - r))) :=
        ((by fun_prop : Continuous fun δ : ℝ => a * (s + δ - r)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      rw [add_zero] at h4
      exact ge_of_tendsto h4 h3
  refine le_smul_volume_of_Ioc fun r s hrs => ?_
  rcases le_total 0 r with hr | hr
  · exact h r s hr hrs
  rcases le_total s 0 with hs | hs
  · exact h2 r s hrs hs
  · rw [← Ioc_union_Ioc_eq_Ioc hr hs]
    refine (measureReal_union_le _ _).trans ?_
    linarith [h2 r 0 hr le_rfl, h 0 s le_rfl hs]

/-- Example: the Lebesgue measure on `[-1, 1]` with the density `2`. -/
example : (2 : ℝ≥0) • volume.restrict (Icc (-1 : ℝ) 1) ≤ (2 : ℝ≥0) • (volume : Measure ℝ) := by
  have hfin : IsFiniteMeasure ((2 : ℝ≥0) • volume.restrict (Icc (-1 : ℝ) 1)) := inferInstance
  refine le_smul_volume_of_Ioc fun r s hrs => ?_
  rw [measureReal_nnreal_smul_apply, NNReal.coe_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Real.volume_real_Ioc_of_le hrs]
  exact ENNReal.toReal_mono measure_Ioc_lt_top.ne (Measure.restrict_apply_le _ _)

end MeasureTheory.Measure
