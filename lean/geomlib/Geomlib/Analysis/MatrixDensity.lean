/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# A series of positive semidefinite matrices as a measure with a matrix density

Let `B j` be positive semidefinite matrices with a convergent sum, and let `l j` be real numbers.
The measure `∑ j, B j • δ_{l j}` has values in the positive semidefinite matrices. It is written
here as `A · ρ`, with a finite measure `ρ` on the real line and a matrix density `A`.
-/

open MeasureTheory Matrix
open scoped ENNReal

/-- **A series of positive semidefinite matrices at the points `l j`** is a finite measure `ρ` on
the range of `l` with a positive semidefinite matrix density `A`. -/
theorem exists_measure_matrix_density {m : Type*} [Fintype m] {B : ℕ → Matrix m m ℝ}
    (hB : ∀ j, (B j).PosSemidef) (hs : ∀ i k, Summable fun j => B j i k) (l : ℕ → ℝ) :
    ∃ (ρ : Measure ℝ) (A : ℝ → Matrix m m ℝ), IsFiniteMeasure ρ ∧
      (∀ᵐ x ∂ρ, x ∈ Set.range l ∧ (A x).PosSemidef) ∧
      ∀ (i k : m) (g : ℝ → ℝ) (S : ℝ), HasSum (fun j => g (l j) * B j i k) S →
        Integrable (fun x => g x * A x i k) ρ ∧ ∫ x, g x * A x i k ∂ρ = S := by
  have : Countable (Set.range l) := (Set.countable_range l).to_subtype
  classical
  obtain ⟨p, hp, hp1⟩ := ENNReal.exists_pos_sum_of_countable (ε := 1) one_ne_zero (Set.range l)
  let A₀ : ℝ → Matrix m m ℝ := fun x i k => ∑' j : {j // l j = x}, B j i k
  have hsub (x : ℝ) (i k : m) : HasSum (fun j : {j // l j = x} => B j i k) (A₀ x i k) :=
    ((hs i k).subtype _).hasSum
  have hA₀ (x : ℝ) : (A₀ x).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.ext fun i k => ?_, fun v => ?_⟩
    · exact tsum_congr fun j => (hB j).1.apply i k
    · have h1 : HasSum (fun j : {j // l j = x} => star v ⬝ᵥ (B j).mulVec v)
          (star v ⬝ᵥ (A₀ x).mulVec v) := by
        simp only [dotProduct, Matrix.mulVec]
        exact hasSum_sum fun i _ => (hasSum_sum fun k _ => (hsub x i k).mul_right _).mul_left _
      refine HasSum.nonneg (fun j => ?_) h1
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.1 (hB j)).2 v
  let q : ℝ → ℝ := fun x => if hx : x ∈ Set.range l then p ⟨x, hx⟩ else 0
  have hq (x : Set.range l) : q x = p x := by simp only [q, x.2, dite_true]
  refine ⟨Measure.sum fun x : Set.range l => (p x : ℝ≥0∞) • Measure.dirac (x : ℝ),
    fun x => (q x)⁻¹ • A₀ x, ⟨?_⟩, ?_, fun i k g S hS => ?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    simpa using hp1.trans ENNReal.one_lt_top
  · refine Measure.ae_sum_iff.2 fun x => Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq]
    refine ⟨x.2, (hA₀ x).smul ?_⟩
    rw [hq]
    positivity
  · -- sum over the fibres of `l`
    have h1 : HasSum (fun z : Σ x : Set.range l, {j // l j = x} => g (l z.2) * B z.2 i k) S := by
      let e : (Σ x : Set.range l, {j // l j = x}) ≃ ℕ := Equiv.ofBijective (fun z => z.2) (by
        refine ⟨?_, fun j => ⟨⟨⟨l j, j, rfl⟩, j, rfl⟩, rfl⟩⟩
        rintro ⟨⟨x, hx⟩, j, hj⟩ ⟨⟨y, hy⟩, k, hk⟩ (h : j = k)
        subst h
        obtain rfl : x = y := hj.symm.trans hk
        rfl)
      exact (e.hasSum_iff (f := fun j => g (l j) * B j i k)).2 hS
    have h2 : HasSum (fun x : Set.range l => g x * A₀ x i k) S := by
      refine h1.sigma fun x => ?_
      have h3 := (hsub x i k).mul_left (g x)
      exact h3.congr_fun fun j => by rw [j.2]
    have h3 (x : Set.range l) : ((p x : ℝ≥0∞)).toReal • (g x * ((q x)⁻¹ • A₀ x) i k) =
        g x * A₀ x i k := by
      have : (p x : ℝ) ≠ 0 := (NNReal.coe_pos.2 (hp x)).ne'
      simp only [hq, ENNReal.coe_toReal, smul_eq_mul, Matrix.smul_apply]
      field_simp
    have h4 : Summable fun x : Set.range l =>
        ((p x : ℝ≥0∞)).toReal * ‖g x * ((q x)⁻¹ • A₀ x) i k‖ := by
      refine h2.summable.norm.congr fun x => ?_
      rw [← h3, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    refine ⟨integrable_sum_dirac (fun x => ENNReal.coe_ne_top) h4, ?_⟩
    have h5 := hasSum_integral_sum_dirac (x := fun x : Set.range l => (x : ℝ))
      (f := fun x => g x * ((q x)⁻¹ • A₀ x) i k) (fun x => ENNReal.coe_ne_top) h4
    simp only [h3] at h5
    exact h5.unique h2
