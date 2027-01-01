/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Positive semidefinite kernels

A real kernel `f : X → X → ℝ` is positive semidefinite if `∑ i, ∑ k, c i * c k * f (x i) (x k) ≥ 0`
for all finite families of points `x i` and real numbers `c i`. The double integral of a bounded
measurable positive semidefinite kernel over a finite measure is nonnegative.

## Main statements

* `IsPosSemidefKernel`: the definition.
* `isPosSemidefKernel_iff_posSemidef`: comparison with `Matrix.PosSemidef`.
* `isPosSemidefKernel_inner`: the inner product is a positive semidefinite kernel.
* `IsPosSemidefKernel.integral_integral_nonneg`: `0 ≤ ∫ p, ∫ q, f p q ∂μ ∂μ`.

The proof of the last statement takes `N` independent points `x i` with the law `μ`. The mean of
`∑ i, ∑ k, f (x i) (x k)` is `N * ∫ f p p + N * (N - 1) * ∫ ∫ f p q`; divide by `N ^ 2`.
-/

open MeasureTheory Filter Finset
open scoped Topology RealInnerProductSpace

variable {X Y : Type*}

/-- A positive semidefinite kernel. -/
def IsPosSemidefKernel {X : Type*} (f : X → X → ℝ) : Prop :=
  ∀ (N : ℕ) (x : Fin N → X) (c : Fin N → ℝ), 0 ≤ ∑ i, ∑ k, c i * c k * f (x i) (x k)

/-- A symmetric kernel is positive semidefinite if and only if all its Gram matrices are. -/
theorem isPosSemidefKernel_iff_posSemidef {f : X → X → ℝ} (hf : ∀ x y, f x y = f y x) :
    IsPosSemidefKernel f ↔
      ∀ (N : ℕ) (x : Fin N → X), (Matrix.of fun i k => f (x i) (x k)).PosSemidef := by
  refine forall_congr' fun N => forall_congr' fun x => ?_
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have h1 : (Matrix.of fun i k => f (x i) (x k)).IsHermitian :=
    Matrix.IsHermitian.ext fun i k => by simp [hf (x i) (x k)]
  simp only [h1, true_and]
  refine forall_congr' fun c => ?_
  have h2 : star c ⬝ᵥ (Matrix.of fun i k => f (x i) (x k)).mulVec c =
      ∑ i, ∑ k, c i * c k * f (x i) (x k) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, star_trivial]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [h2]

/-- The inner product is a positive semidefinite kernel. -/
theorem isPosSemidefKernel_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsPosSemidefKernel fun u v : E => ⟪u, v⟫ := by
  intro N x c
  have h : ∑ i, ∑ k, c i * c k * ⟪x i, x k⟫ = ⟪∑ i, c i • x i, ∑ i, c i • x i⟫ := by
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [real_inner_comm]
  rw [h]
  exact real_inner_self_nonneg

namespace IsPosSemidefKernel

variable {f : X → X → ℝ}

/-- The pull-back of a positive semidefinite kernel. -/
theorem comp (hf : IsPosSemidefKernel f) (w : Y → X) :
    IsPosSemidefKernel fun p q => f (w p) (w q) := fun N x c => hf N (w ∘ x) c

/-- The mean over `N` independent points. -/
private theorem mean_nonneg [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hf : IsPosSemidefKernel f) (hm : Measurable (Function.uncurry f)) {C : ℝ}
    (hC : ∀ u v, |f u v| ≤ C) (N : ℕ) :
    0 ≤ N * ∫ p, f p p ∂μ + N * (N - 1) * ∫ p, ∫ q, f p q ∂μ ∂μ := by
  classical
  set ν : Measure (Fin N → X) := Measure.pi fun _ => μ
  have hd : Measurable fun p => f p p := hm.comp (measurable_id.prodMk measurable_id)
  have hi (i k : Fin N) : Integrable (fun x : Fin N → X => f (x i) (x k)) ν := by
    refine Integrable.of_bound (C := C) ?_ (.of_forall fun x => hC _ _)
    have h1 : Measurable fun x : Fin N → X => (x i, x k) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    exact (hm.comp h1).aestronglyMeasurable
  have hdiag (i : Fin N) : ∫ x, f (x i) (x i) ∂ν = ∫ p, f p p ∂μ := by
    have h := measurePreserving_eval (fun _ : Fin N => μ) i
    rw [← h.map_eq, integral_map h.measurable.aemeasurable hd.aestronglyMeasurable]
  have hoff {i k : Fin N} (hik : i ≠ k) :
      ∫ x, f (x i) (x k) ∂ν = ∫ p, ∫ q, f p q ∂μ ∂μ := by
    have h1 : ProbabilityTheory.iIndepFun (fun (i : Fin N) (x : Fin N → X) => x i) ν :=
      ProbabilityTheory.iIndepFun_pi (X := fun _ : Fin N => (id : X → X))
        fun _ => aemeasurable_id
    have h2 := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply k).aemeasurable).1 (h1.indepFun hik)
    rw [(measurePreserving_eval (fun _ : Fin N => μ) i).map_eq,
      (measurePreserving_eval (fun _ : Fin N => μ) k).map_eq] at h2
    have h3 : Integrable (Function.uncurry f) (μ.prod μ) :=
      Integrable.of_bound (C := C) hm.aestronglyMeasurable (.of_forall fun z => hC _ _)
    rw [← integral_prod (fun z : X × X => f z.1 z.2) h3, ← h2,
      integral_map ((measurable_pi_apply i).prodMk (measurable_pi_apply k)).aemeasurable
        hm.aestronglyMeasurable]
  have h1 : 0 ≤ ∫ x, ∑ i, ∑ k, f (x i) (x k) ∂ν :=
    integral_nonneg fun x => by simpa using hf N x fun _ => 1
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k] at h1
  have h2 (i : Fin N) : ∫ x, ∑ k, f (x i) (x k) ∂ν =
      ∫ p, f p p ∂μ + (N - 1) * ∫ p, ∫ q, f p q ∂μ ∂μ := by
    rw [integral_finsetSum _ fun k _ => hi i k, ← Finset.add_sum_erase _ _ (mem_univ i), hdiag i,
      sum_congr rfl fun k hk => hoff (ne_of_mem_erase hk).symm, sum_const,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : 1 ≤ N := (Nat.zero_le _).trans_lt i.2
    push_cast [this]
    ring
  rw [sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  linarith

/-- **The double integral of a bounded positive semidefinite kernel is nonnegative.** -/
theorem integral_integral_nonneg [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (hf : IsPosSemidefKernel f) (hm : Measurable (Function.uncurry f))
    (hb : ∃ C, ∀ u v, |f u v| ≤ C) :
    0 ≤ ∫ p, ∫ q, f p q ∂μ ∂μ := by
  obtain ⟨C, hC⟩ := hb
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  set ν := (μ Set.univ)⁻¹ • μ
  -- the case of a probability measure
  have h1 : 0 ≤ ∫ p, ∫ q, f p q ∂ν ∂ν := by
    set A := ∫ p, f p p ∂ν
    set B := ∫ p, ∫ q, f p q ∂ν ∂ν
    have h2 (n : ℕ) : 0 ≤ A * (1 / ((n : ℝ) + 1)) + B := by
      have h3 := hf.mean_nonneg ν hm hC (n + 2)
      have h4 : (0 : ℝ) < n + 1 := by positivity
      have h5 : 0 ≤ ((n : ℝ) + 2) * (n + 1) * (A * (1 / ((n : ℝ) + 1)) + B) := by
        have h6 : ((n : ℝ) + 2) * (n + 1) * (A * (1 / ((n : ℝ) + 1)) + B) =
            (n + 2) * A + (n + 2) * (n + 1) * B := by
          field_simp
        rw [h6]
        push_cast at h3
        linarith
      exact nonneg_of_mul_nonneg_right h5 (by positivity)
    have h3 : Tendsto (fun n : ℕ => A * (1 / ((n : ℝ) + 1)) + B) atTop (𝓝 (A * 0 + B)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul A).add_const B
    simpa using ge_of_tendsto' h3 h2
  have h2 : ∫ p, ∫ q, f p q ∂ν ∂ν =
      (μ Set.univ)⁻¹.toReal * ((μ Set.univ)⁻¹.toReal * ∫ p, ∫ q, f p q ∂μ ∂μ) := by
    simp only [ν, integral_smul_measure, smul_eq_mul, integral_const_mul]
  rw [h2] at h1
  have h3 : 0 < (μ Set.univ)⁻¹.toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
      (ENNReal.inv_ne_top.2 (NeZero.ne _))
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h1 h3) h3

end IsPosSemidefKernel
