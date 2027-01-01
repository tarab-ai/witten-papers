/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals of series of products

Let `F j` and `G j` be sequences of functions such that `∑ j, w j * F j x ^ 2` and
`∑ j, w j * G j x ^ 2` are bounded, with weights `w j ≥ 0`. Then the series
`∑ j, w j * (F j x * G j x)` can be integrated term by term.
-/

open MeasureTheory Filter
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {F G : ℕ → X → ℝ}
  {w : ℕ → ℝ} {C : ℝ}

/-- The sum of a convergent series of measurable functions is measurable. -/
private theorem measurable_tsum_of_summable {f : ℕ → X → ℝ} (hf : ∀ j, Measurable (f j))
    (h : ∀ x, Summable fun j => f j x) : Measurable fun x => ∑' j, f j x := by
  refine measurable_of_tendsto_metrizable
    (f := fun N x => ∑ j ∈ Finset.range N, f j x) (fun N => ?_) ?_
  · exact Finset.measurable_sum _ fun j _ => hf j
  · exact tendsto_pi_nhds.2 fun x => (h x).hasSum.tendsto_sum_nat

/-- **A series of products can be integrated term by term**, if the two series of squares are
bounded. -/
theorem hasSum_integral_mul_of_tsum_sq_le (hF : ∀ j, Measurable (F j)) (hG : ∀ j, Measurable (G j))
    (hw : ∀ j, 0 ≤ w j) (hFs : ∀ x, Summable fun j => w j * F j x ^ 2)
    (hFC : ∀ x, ∑' j, w j * F j x ^ 2 ≤ C) (hGs : ∀ x, Summable fun j => w j * G j x ^ 2)
    (hGC : ∀ x, ∑' j, w j * G j x ^ 2 ≤ C) :
    Integrable (fun x => ∑' j, w j * (F j x * G j x)) μ ∧
      HasSum (fun j => w j * ∫ x, F j x * G j x ∂μ) (∫ x, ∑' j, w j * (F j x * G j x) ∂μ) := by
  let b : ℕ → X → ℝ := fun j x => (w j * F j x ^ 2 + w j * G j x ^ 2) / 2
  have hbs (x : X) : HasSum (fun j => b j x)
      ((∑' j, w j * F j x ^ 2 + ∑' j, w j * G j x ^ 2) / 2) :=
    ((hFs x).hasSum.add (hGs x).hasSum).div_const 2
  have hb (j : ℕ) (x : X) : ‖w j * (F j x * G j x)‖ ≤ b j x := by
    rw [norm_mul, Real.norm_of_nonneg (hw j), Real.norm_eq_abs, abs_mul]
    have h1 := mul_nonneg (hw j) (sq_nonneg (|F j x| - |G j x|))
    have h2 : b j x = w j * (|F j x| ^ 2 + |G j x| ^ 2) / 2 := by
      simp only [b, sq_abs]
      ring
    rw [h2]
    linarith
  have hs (x : X) : Summable fun j => w j * (F j x * G j x) :=
    Summable.of_norm_bounded (hbs x).summable fun j => hb j x
  have hbC (x : X) : ∑' j, b j x ≤ C := by
    rw [(hbs x).tsum_eq]
    linarith [hFC x, hGC x]
  have hm (j : ℕ) : Measurable fun x => w j * (F j x * G j x) := ((hF j).mul (hG j)).const_mul _
  have hb0 (j : ℕ) (x : X) : 0 ≤ b j x := (norm_nonneg _).trans (hb j x)
  have hbm (j : ℕ) : Measurable (b j) :=
    ((((hF j).pow_const 2).const_mul _).add (((hG j).pow_const 2).const_mul _)).div_const 2
  constructor
  · refine Integrable.of_bound (measurable_tsum_of_summable hm hs).aestronglyMeasurable C
      (.of_forall fun x => ?_)
    exact (tsum_of_norm_bounded (hbs x) fun j => hb j x).trans
      ((hbs x).tsum_eq.symm.le.trans (hbC x))
  · have h1 := hasSum_integral_of_dominated_convergence (μ := μ) b
      (fun j => (hm j).aestronglyMeasurable) (fun j => .of_forall (hb j))
      (.of_forall fun x => (hbs x).summable)
      (Integrable.of_bound (measurable_tsum_of_summable hbm
        fun x => (hbs x).summable).aestronglyMeasurable C (.of_forall fun x => by
          rw [Real.norm_of_nonneg (tsum_nonneg fun j => hb0 j x)]
          exact hbC x))
      (.of_forall fun x => (hs x).hasSum)
    simpa only [integral_const_mul] using h1
