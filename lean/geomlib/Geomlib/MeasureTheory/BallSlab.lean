/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The first coordinate on a ball

* `EuclideanSpace.volume_closedBall_inter_le`: the part of the ball of radius `L` in `ℝᵐ⁺¹` where
  the first coordinate lies in a set `S` has at most the volume `|S| · |B|`, where `B` is the ball
  of radius `L` in `ℝᵐ`.
* `EuclideanSpace.map_abs_restrict_closedBall_le`: the image of the volume of the ball under the
  absolute value of the first coordinate is at most `2 |B|` times the Lebesgue measure.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace EuclideanSpace

variable {m : ℕ}

/-- The first coordinate, and the other coordinates. -/
theorem measurePreserving_fst_tail : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
    ((y 0, WithLp.toLp 2 fun i => y i.succ) : ℝ × EuclideanSpace ℝ (Fin m))) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (m + 1))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin m))
  exact h3.comp (h2.comp h1)

theorem volume_closedBall_inter_le (L : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) L ∩ (fun y => y 0) ⁻¹' S) ≤
      volume S * volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) L) := by
  rw [← Measure.prod_prod, ← Measure.volume_eq_prod,
    ← measurePreserving_fst_tail.measure_preimage
      (hS.prod measurableSet_closedBall).nullMeasurableSet]
  refine measure_mono fun y hy => ⟨hy.2, ?_⟩
  have h1 := mem_closedBall_zero_iff.1 hy.1
  refine mem_closedBall_zero_iff.2 (le_trans ?_ h1)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem map_abs_restrict_closedBall_le (L : ℝ) :
    (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) L)).map (fun y => |y 0|) ≤
      (2 * volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) L)) • volume := by
  refine Measure.le_iff.2 fun A hA => ?_
  have h1 : Measurable fun y : EuclideanSpace ℝ (Fin (m + 1)) => |y 0| := by fun_prop
  have h2 : MeasurableSet {t : ℝ | |t| ∈ A} :=
    (by fun_prop : Measurable fun t : ℝ => |t|) hA
  rw [Measure.map_apply h1 hA, Measure.restrict_apply (h1 hA), inter_comm, smul_apply, smul_eq_mul]
  refine (volume_closedBall_inter_le L h2).trans ?_
  have h3 : volume {t : ℝ | |t| ∈ A} ≤ 2 * volume A := by
    calc volume {t : ℝ | |t| ∈ A} ≤ volume (A ∪ Neg.neg ⁻¹' A) := by
          refine measure_mono fun t ht => ?_
          rcases abs_choice t with h | h
          · exact .inl (h ▸ ht)
          · exact .inr (show -t ∈ A from h ▸ ht)
      _ ≤ volume A + volume (Neg.neg ⁻¹' A) := measure_union_le _ _
      _ = 2 * volume A := by rw [Measure.measure_preimage_neg, two_mul]
  calc _ ≤ 2 * volume A * volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) L) := by gcongr
    _ = _ := by ring

end EuclideanSpace
