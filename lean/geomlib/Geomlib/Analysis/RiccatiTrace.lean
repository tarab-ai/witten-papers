/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ExtendFrom

/-!
# The trace of the equation of Riccati, integrated

Let `S` be a symmetric solution of `S' = -2 a S - S² - Q` on `(0, T)` with `S → 0` for `t → 0`, and
`tr Q = 0`. Then `-∫₀ʳ tr S = ∫₀ʳ ψ |S|²` for the weight `ψ` with `ψ' = 2 a ψ - 1`, `ψ(r) = 0`.

* `a = 1/t`, `ψ = t (1 - t/r)`: `neg_integral_trace_eq`. If `1/t + S` is the shape operator of the
  distance spheres round a point of a Ricci-flat manifold, `tr S` is the logarithmic derivative of
  the quotient of the volume density and the Euclidean one.
* `a = cot t`, `ψ = sin t sin (r - t) / sin r`: `neg_integral_trace_eq_sin`, the same for the
  comparison with the unit sphere.
-/

open MeasureTheory Set Filter Finset
open scoped Topology

/-- A function that is continuous on `(0, r]` and has a limit at `0` is integrable. -/
theorem intervalIntegrable_of_continuousOn_Ioc_of_tendsto {f : ℝ → ℝ} {r l : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (Ioc 0 r)) (h0 : Tendsto f (𝓝[>] 0) (𝓝 l)) :
    IntervalIntegrable f volume 0 r := by
  have h1 : Tendsto f (𝓝[<] r) (𝓝 (f r)) :=
    (hc r (right_mem_Ioc.2 hr)).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hr) Ioo_subset_Ioc_self))
  have h2 := continuousOn_Icc_extendFrom_Ioo (hc.mono Ioo_subset_Ioc_self) h0 h1
  rw [← uIcc_of_le hr.le] at h2
  refine h2.intervalIntegrable.congr_uIoo fun t ht => ?_
  rw [uIoo_of_le hr.le] at ht
  exact extendFrom_extends (hc.mono Ioo_subset_Ioc_self) t ht

variable {ι : Type*} [Fintype ι] {S Q : ℝ → Matrix ι ι ℝ} {T r : ℝ}

/-- **The trace of the equation of Riccati, integrated**, for a general coefficient `a` and the
weight `ψ` with `ψ' = 2 a ψ - 1`. -/
theorem neg_integral_trace_eq_of_weight {a ψ : ℝ → ℝ} (hsymm : ∀ t ∈ Ioo 0 T, (S t).IsSymm)
    (hS : ∀ t ∈ Ioo 0 T, ∀ i j,
      HasDerivAt (fun t => S t i j) (-(2 * a t) * S t i j - (S t * S t) i j - Q t i j) t)
    (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) (hQ : ∀ t ∈ Ioo 0 T, (Q t).trace = 0)
    (hr : r ∈ Ioo 0 T) (hψ : ∀ t ∈ Ioo 0 r, HasDerivAt ψ (2 * a t * ψ t - 1) t)
    (hc : ContinuousOn ψ (Icc 0 r)) (hψr : ψ r = 0) :
    -∫ t in (0 : ℝ)..r, (S t).trace = ∫ t in (0 : ℝ)..r, ψ t * ∑ i, ∑ j, S t i j ^ 2 := by
  have hsub : Ioc 0 r ⊆ Ioo 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hr.2⟩
  have hSc : ∀ i j, ContinuousOn (fun t => S t i j) (Ioc 0 r) := fun i j t ht =>
    (hS t (hsub ht) i j).continuousAt.continuousWithinAt
  have hτ0 : Tendsto (fun t => (S t).trace) (𝓝[>] 0) (𝓝 0) := by
    simpa [Matrix.trace] using tendsto_finsetSum univ fun i _ => h0 i i
  have hτc : ContinuousOn (fun t => (S t).trace) (Ioc 0 r) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuousOn_finsetSum _ fun i _ => hSc i i
  have hσ0 : Tendsto (fun t => ∑ i, ∑ j, S t i j ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ => (h0 i j).pow 2
  have hσc : ContinuousOn (fun t => ∑ i, ∑ j, S t i j ^ 2) (Ioc 0 r) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => (hSc i j).pow 2
  have hψ0 : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ 0)) :=
    (hc 0 (left_mem_Icc.2 hr.1.le)).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hr.1))
  have hi1 := intervalIntegrable_of_continuousOn_Ioc_of_tendsto hr.1 hτc hτ0
  have hi2 : IntervalIntegrable (fun t => ψ t * ∑ i, ∑ j, S t i j ^ 2) volume 0 r :=
    intervalIntegrable_of_continuousOn_Ioc_of_tendsto hr.1
      ((hc.mono Ioc_subset_Icc_self).mul hσc) (hψ0.mul hσ0)
  have hd : ∀ t ∈ Ioo 0 r, HasDerivAt (fun t => ψ t * (S t).trace)
      (-(S t).trace - ψ t * ∑ i, ∑ j, S t i j ^ 2) t := by
    intro t ht
    have ht' := hsub (Ioo_subset_Ioc_self ht)
    have h1 : HasDerivAt (fun t => (S t).trace)
        (-(2 * a t) * (S t).trace - ∑ i, ∑ j, S t i j ^ 2) t := by
      refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hS t ht' i i).congr_deriv ?_
      have h2 : ∑ i, (S t * S t) i i = ∑ i, ∑ j, S t i j ^ 2 :=
        sum_congr rfl fun i _ => by
          rw [Matrix.mul_apply]
          exact sum_congr rfl fun j _ => by rw [(hsymm t ht').apply, pow_two]
      have h3 : ∑ i, Q t i i = 0 := hQ t ht'
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, h2, h3, sub_zero]
      rfl
    refine ((hψ t ht).fun_mul h1).congr_deriv ?_
    ring
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr.1 hd (hi1.neg.sub hi2)
    (hψ0.mul hτ0) (((hc r (right_mem_Icc.2 hr.1.le)).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hr.1))).mul
        ((hτc r (right_mem_Ioc.2 hr.1)).mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hr.1) Ioo_subset_Ioc_self))))
  have h1 : ∫ t in (0 : ℝ)..r, (-(S t).trace - ψ t * ∑ i, ∑ j, S t i j ^ 2) =
      (∫ t in (0 : ℝ)..r, -(S t).trace) - ∫ t in (0 : ℝ)..r, ψ t * ∑ i, ∑ j, S t i j ^ 2 :=
    intervalIntegral.integral_sub hi1.neg hi2
  rw [hψr, mul_zero, zero_mul, sub_zero, h1, intervalIntegral.integral_neg] at key
  linarith

/-- **The trace of the equation of Riccati, integrated**: the Euclidean case. -/
theorem neg_integral_trace_eq (hsymm : ∀ t ∈ Ioo 0 T, (S t).IsSymm)
    (hS : ∀ t ∈ Ioo 0 T, ∀ i j,
      HasDerivAt (fun t => S t i j) (-(2 / t) * S t i j - (S t * S t) i j - Q t i j) t)
    (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) (hQ : ∀ t ∈ Ioo 0 T, (Q t).trace = 0)
    (hr : r ∈ Ioo 0 T) :
    -∫ t in (0 : ℝ)..r, (S t).trace =
      ∫ t in (0 : ℝ)..r, t * (1 - t / r) * ∑ i, ∑ j, S t i j ^ 2 := by
  refine neg_integral_trace_eq_of_weight (a := fun t => 1 / t) hsymm
    (fun t ht i j => by simpa only [mul_one_div] using hS t ht i j) h0 hQ hr (fun t ht => ?_)
    (by fun_prop) ?_
  · refine ((hasDerivAt_id t).fun_mul (((hasDerivAt_id t).div_const r).const_sub 1)).congr_deriv ?_
    have h1 := ht.1.ne'
    have h2 := hr.1.ne'
    simp only [id]
    field_simp
    ring
  · rw [div_self hr.1.ne', sub_self, mul_zero]

/-- **The trace of the equation of Riccati, integrated**: the comparison with the sphere. -/
theorem neg_integral_trace_eq_sin (hsymm : ∀ t ∈ Ioo 0 T, (S t).IsSymm)
    (hS : ∀ t ∈ Ioo 0 T, ∀ i j, HasDerivAt (fun t => S t i j)
      (-(2 * (Real.cos t / Real.sin t)) * S t i j - (S t * S t) i j - Q t i j) t)
    (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) (hQ : ∀ t ∈ Ioo 0 T, (Q t).trace = 0)
    (hr : r ∈ Ioo 0 T) (hrπ : r < Real.pi) :
    -∫ t in (0 : ℝ)..r, (S t).trace =
      ∫ t in (0 : ℝ)..r, Real.sin t * Real.sin (r - t) / Real.sin r * ∑ i, ∑ j, S t i j ^ 2 := by
  refine neg_integral_trace_eq_of_weight (a := fun t => Real.cos t / Real.sin t) hsymm hS h0 hQ hr
    (fun t ht => ?_) (by fun_prop) (by simp)
  have h1 := (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hrπ)).ne'
  have h2 := (Real.sin_pos_of_pos_of_lt_pi hr.1 hrπ).ne'
  refine (((Real.hasDerivAt_sin t).fun_mul
    ((Real.hasDerivAt_sin (r - t)).comp t ((hasDerivAt_id t).const_sub r))).div_const
      (Real.sin r)).congr_deriv ?_
  have h3 : Real.sin r = Real.sin t * Real.cos (r - t) + Real.cos t * Real.sin (r - t) := by
    rw [← Real.sin_add, add_sub_cancel]
  simp only [Function.comp_apply]
  field_simp
  rw [h3]
  ring

/-- An example for the hypotheses of `neg_integral_trace_eq`: `S = -t³ ± t √(5 - t⁴)`, written as a
matrix of size `2`, on `(0, 1)`. -/
example : ∃ S Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ, (∀ t ∈ Ioo (0 : ℝ) 1, (S t).IsSymm ∧ S t ≠ 0 ∧
    (Q t).trace = 0 ∧ ∀ i j,
      HasDerivAt (fun t => S t i j) (-(2 / t) * S t i j - (S t * S t) i j - Q t i j) t) ∧
    ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0) := by
  let b : ℝ → ℝ := fun t => t * √(5 - t ^ 4)
  let b' : ℝ → ℝ := fun t => √(5 - t ^ 4) + t * (-(4 * t ^ 3) / (2 * √(5 - t ^ 4)))
  let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![-t ^ 3, b t; b t, -t ^ 3]
  let S' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![-(3 * t ^ 2), b' t; b' t, -(3 * t ^ 2)]
  refine ⟨S, fun t => -(2 / t) • S t - S t * S t - S' t, fun t ht => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    simp [S, ht.1.ne'] at h1
  · have h1 : 0 ≤ 5 - t ^ 4 := by linarith [pow_le_one₀ ht.1.le ht.2.le (n := 4)]
    have h2 : b t * b t = t ^ 2 * (5 - t ^ 4) := by
      simp only [b]
      rw [mul_mul_mul_comm, Real.mul_self_sqrt h1, pow_two]
    have h3 := ht.1.ne'
    simp only [S, S', Matrix.trace_fin_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, h2]
    field_simp
    ring
  · have h1 : HasDerivAt b (b' t) t := by
      have h2 : 5 - t ^ 4 ≠ 0 := by linarith [pow_le_one₀ ht.1.le ht.2.le (n := 4)]
      refine ((hasDerivAt_id t).fun_mul (((hasDerivAt_pow 4 t).const_sub 5).sqrt h2)).congr_deriv ?_
      simp [b']
    have h2 : HasDerivAt (fun t : ℝ => -t ^ 3) (-(3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).fun_neg
    intro i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_sub_cancel]
    fin_cases i <;> fin_cases j <;> assumption
  · have h1 : Continuous b := by fun_prop
    intro i j
    have h2 : Continuous fun t => S t i j := by
      fin_cases i <;> fin_cases j <;> simp [S] <;> fun_prop
    have h3 : S 0 i j = 0 := by fin_cases i <;> fin_cases j <;> simp [S, b]
    have h4 := h2.tendsto 0
    rw [h3] at h4
    exact h4.mono_left nhdsWithin_le_nhds
