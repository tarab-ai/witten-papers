/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# A measure on a bounded interval is determined by its moments

Context (true and complete): pure mathematics, measure theory. Nothing here concerns cryptography or
security.

## Main statements

* `MeasureTheory.Measure.ext_of_forall_integral_pow_eq`: two finite measures on `ℝ` that vanish
  outside `[a, b]` and have the same moments `∫ xʲ` are equal. The proof uses the theorem of
  Weierstrass.
-/

open Set MeasureTheory
open scoped BoundedContinuousFunction Polynomial

/-- **A finite measure on `[a, b]` is determined by its moments.** -/
theorem MeasureTheory.Measure.ext_of_forall_integral_pow_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) (hν : ∀ᵐ x ∂ν, x ∈ Icc a b)
    (h : ∀ j : ℕ, ∫ x, x ^ j ∂μ = ∫ x, x ^ j ∂ν) : μ = ν := by
  -- continuous functions are integrable
  have hi : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], (∀ᵐ x ∂κ, x ∈ Icc a b) → ∀ g : ℝ → ℝ,
      Continuous g → Integrable g κ := fun κ _ hκ g hg => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hg.continuousOn
    exact (integrable_const C).mono' hg.aestronglyMeasurable (hκ.mono hC)
  -- the integrals of polynomials agree
  have hp : ∀ p : ℝ[X], ∫ x, p.eval x ∂μ = ∫ x, p.eval x ∂ν := fun p => by
    simp only [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum _ fun j _ => hi μ hμ _ (by fun_prop),
      integral_finsetSum _ fun j _ => hi ν hν _ (by fun_prop)]
    simp only [integral_const_mul, h]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  refine eq_of_forall_dist_le fun ε hε => ?_
  set C := μ.real univ + ν.real univ + 1
  have hC : 0 < C := by positivity
  obtain ⟨p, hpf⟩ := exists_polynomial_near_of_continuousOn a b f f.continuous.continuousOn (ε / C)
    (by positivity)
  have hb : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], (∀ᵐ x ∂κ, x ∈ Icc a b) →
      |∫ x, p.eval x ∂κ - ∫ x, f x ∂κ| ≤ ε / C * κ.real univ := fun κ _ hκ => by
    rw [← integral_sub (hi κ hκ _ p.continuous) (hi κ hκ _ f.continuous)]
    exact norm_integral_le_of_norm_le_const (hκ.mono fun x hx =>
      (Real.norm_eq_abs _).trans_le (hpf x hx).le)
  have h1 := hb μ hμ
  have h2 := hb ν hν
  rw [hp p] at h1
  rw [Real.dist_eq]
  calc |∫ x, f x ∂μ - ∫ x, f x ∂ν|
      ≤ ε / C * μ.real univ + ε / C * ν.real univ := by
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    _ = ε * ((μ.real univ + ν.real univ) / C) := by ring
    _ ≤ ε * 1 := by
        refine mul_le_mul_of_nonneg_left ((div_le_one hC).2 ?_) hε.le
        simp [C]
    _ = ε := mul_one ε
