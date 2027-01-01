/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The real hypergeometric function `₀F₁`

`hyp c u = ₀F₁(; c; -u/4) = ∑ (-u/4)^k / (k! (c)_k)` for real `c > 0`: derivative, the relation
between neighbouring functions, and the error of its partial sums. The partial sums are computed
with rational numbers by the scheme of Horner.
-/

open Finset
open scoped ContDiff

noncomputable section

namespace MetricMeasure

/-- `₀F₁(; c; -u/4) = ∑ (-u/4)^k / (k! (c)_k)`. -/
def hyp (c u : ℝ) : ℝ := ∑' k : ℕ, (-u / 4) ^ k / (k.factorial * (ascPochhammer ℝ k).eval c)

/-- `1 - u/(4 (k+1) (c+k)) (1 - u/(4 (k+2) (c+k+1)) (1 - …))`; for `k = 0` these are the partial
sums of `₀F₁(; c; -u/4)`. -/
def horner (c u : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n + 1, k => 1 - u / (4 * (k + 1) * (c + k)) * horner c u n (k + 1)

variable {c : ℝ}

/-! ### Comparison with the regularised function of Mathlib -/

private theorem ascPochhammer_mul_gamma (hc : 0 < c) (k : ℕ) :
    (ascPochhammer ℝ k).eval c * Real.Gamma c = Real.Gamma (c + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity), mul_comm]

/-- `₀F₁(; c; -u/4)` is `Γ(c)` times the regularised function. -/
theorem ofReal_hyp (hc : 0 < c) (u : ℝ) : ((hyp c u : ℝ) : ℂ) =
    (Real.Gamma c : ℂ) * Complex.regularizedHGFun 0 {(c : ℂ)} ((-u / 4 : ℝ) : ℂ) := by
  rw [Complex.regularizedHGFun, FormalMultilinearSeries.sum, hyp, Complex.ofReal_tsum,
    ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h1 := Real.Gamma_pos_of_pos hc
  have h2 : (Real.Gamma c : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have h3 : Complex.Gamma (c + k) = ((ascPochhammer ℝ k).eval c * Real.Gamma c : ℝ) := by
    rw [ascPochhammer_mul_gamma hc, ← Complex.Gamma_ofReal]
    push_cast
    rfl
  simp only [Complex.regularizedHGFunSeries_coeff, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
    Multiset.prod_singleton, h3, smul_eq_mul]
  push_cast
  field_simp

private theorem hyp_eq (hc : 0 < c) (u : ℝ) : hyp c u =
    Real.Gamma c * (Complex.regularizedHGFun 0 {(c : ℂ)} ((-u / 4 : ℝ) : ℂ)).re := by
  rw [← Complex.re_ofReal_mul, ← ofReal_hyp hc, Complex.ofReal_re]

@[simp]
theorem hyp_zero (c : ℝ) : hyp c 0 = 1 := by
  rw [hyp, tsum_eq_single 0 fun k hk => by simp [hk]]
  simp

/-- `d/du ₀F₁(; c; -u/4) = -₀F₁(; c + 1; -u/4) / (4 c)`. -/
theorem hasDerivAt_hyp (hc : 0 < c) (u : ℝ) :
    HasDerivAt (hyp c) (-(hyp (c + 1) u / (4 * c))) u := by
  have h := Complex.hasDerivAt_regularizedHGFun (a := 0) (b := {(c : ℂ)})
    (z := ((-u / 4 : ℝ) : ℂ)) (by simp)
  have h1 : (0 : Multiset ℂ).map (· + 1) = 0 := rfl
  have h2 : ({(c : ℂ)} : Multiset ℂ).map (· + 1) = {((c + 1 : ℝ) : ℂ)} := by simp
  rw [h1, h2, Multiset.prod_zero, one_mul] at h
  have h3 : HasDerivAt (fun u : ℝ => -u / 4) (-1 / 4) u :=
    ((hasDerivAt_id u).fun_neg).div_const 4
  have h4 := (h.real_of_complex.comp u h3).const_mul (Real.Gamma c)
  have h5 : hyp c = fun u =>
      Real.Gamma c * (Complex.regularizedHGFun 0 {(c : ℂ)} ((-u / 4 : ℝ) : ℂ)).re :=
    funext (hyp_eq hc)
  rw [h5, hyp_eq (by positivity : 0 < c + 1), Real.Gamma_add_one hc.ne']
  refine h4.congr_deriv ?_
  field_simp

theorem contDiff_hyp (hc : 0 < c) : ContDiff ℝ ∞ (hyp c) := by
  have h5 : hyp c = fun u =>
      Real.Gamma c * (Complex.regularizedHGFun 0 {(c : ℂ)} ((-u / 4 : ℝ) : ℂ)).re :=
    funext (hyp_eq hc)
  have h6 : ContDiff ℝ ∞ fun x : ℝ => (Complex.regularizedHGFun 0 {(c : ℂ)} (x : ℂ)).re := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    exact ((Complex.analyticAt_regularizedHGFun_zero (b := {(c : ℂ)}) (x : ℂ)).contDiffAt
      (n := ∞)).real_of_complex
  rw [h5]
  exact contDiff_const.mul (h6.comp (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => -u / 4))

/-- The relation between three neighbouring functions. -/
theorem hyp_eq_sub (hc : 0 < c) (u : ℝ) :
    hyp c u = hyp (c + 1) u - u / (4 * c * (c + 1)) * hyp (c + 2) u := by
  have h := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (c : ℂ) ((-u / 4 : ℝ) : ℂ)
  have h1 := ofReal_hyp hc u
  have h2 := ofReal_hyp (by positivity : 0 < c + 1) u
  have h3 := ofReal_hyp (by positivity : 0 < c + 2) u
  have h4 : c + 2 = c + 1 + 1 := by ring
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hc1 : (c + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < c + 1).ne'
  rw [Real.Gamma_add_one hc.ne'] at h2
  rw [h4, Real.Gamma_add_one (by positivity), Real.Gamma_add_one hc.ne', ← h4] at h3
  rw [← Complex.ofReal_inj]
  push_cast at h h1 h2 h3 ⊢
  rw [h1, h2, h3, h]
  field_simp
  ring

/-! ### The partial sums and their error -/

private def term (c u : ℝ) (k : ℕ) : ℝ :=
  (-u / 4) ^ k / (k.factorial * (ascPochhammer ℝ k).eval c)

private theorem term_succ (hc : 0 < c) (u : ℝ) (k : ℕ) :
    term c u (k + 1) = -(u / (4 * (k + 1) * (c + k))) * term c u k := by
  have h1 : 0 < (ascPochhammer ℝ k).eval c := ascPochhammer_pos k c hc
  rw [term, term, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private theorem term_mul_horner {c u : ℚ} (hc : 0 < c) (n k : ℕ) :
    term c u k * horner c u n k = ∑ m ∈ range (n + 1), term c u (k + m) := by
  induction n generalizing k with
  | zero => simp [horner]
  | succ n ih =>
    have h := term_succ (c := c) (by exact_mod_cast hc) u k
    rw [sum_range_succ', horner]
    have h1 : ∑ m ∈ range (n + 1), term c u (k + (m + 1)) = term c u (k + 1) *
        horner c u n (k + 1) := by
      rw [ih]
      exact sum_congr rfl fun m _ => by rw [add_assoc, add_comm 1 m]
    rw [h1, h, add_zero]
    push_cast
    ring

/-- The scheme of Horner gives the partial sums. -/
theorem horner_eq_sum {c u : ℚ} (hc : 0 < c) (n : ℕ) : ((horner c u n 0 : ℚ) : ℝ) =
    ∑ k ∈ range (n + 1), (-(u : ℝ) / 4) ^ k / (k.factorial * (ascPochhammer ℝ k).eval (c : ℝ)) := by
  have h := term_mul_horner (u := u) hc n 0
  simpa [term] using h

/-- The error of a partial sum is at most twice the next term, as soon as the quotients of
consecutive terms are at most `1/2`. -/
theorem abs_hyp_sub_sum_le (hc : 0 < c) {u : ℝ} {N : ℕ} (hu : |u| ≤ 2 * ((N + 1) * (c + N))) :
    |hyp c u - ∑ k ∈ range N, (-u / 4) ^ k / (k.factorial * (ascPochhammer ℝ k).eval c)| ≤
      2 * ((|u| / 4) ^ N / (N.factorial * (ascPochhammer ℝ N).eval c)) := by
  have h1 : ∀ i : ℕ, ‖term c u (i + N)‖ ≤ |term c u N| * (1 / 2) ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [add_right_comm, term_succ hc, norm_mul, pow_succ, ← mul_assoc, mul_comm]
      refine mul_le_mul ih ?_ (norm_nonneg _) (by positivity)
      push_cast
      rw [norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 4 *
        ((i : ℝ) + N + 1) * (c + (i + N))), div_le_iff₀ (by positivity)]
      refine hu.trans ?_
      have : (N + 1) * (c + N) ≤ ((i : ℝ) + N + 1) * (c + (i + N)) := by
        gcongr <;> linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      linarith
  have h2 : HasSum (fun i : ℕ => |term c u N| * (1 / 2) ^ i) (|term c u N| * 2) :=
    hasSum_geometric_two.mul_left _
  have h3 : Summable (term c u) :=
    (summable_nat_add_iff N).1 (Summable.of_norm_bounded h2.summable h1)
  have h4 : hyp c u - ∑ k ∈ range N, term c u k = ∑' i, term c u (i + N) := by
    rw [sub_eq_iff_eq_add', h3.sum_add_tsum_nat_add N]
    rfl
  have h5 := tsum_of_norm_bounded h2 h1
  have h6 : |term c u N| = (|u| / 4) ^ N / (N.factorial * (ascPochhammer ℝ N).eval c) := by
    have := ascPochhammer_pos N c hc
    rw [term, abs_div, abs_pow, abs_div, abs_neg, abs_of_pos (by positivity : 0 <
      (N.factorial * (ascPochhammer ℝ N).eval c : ℝ))]
    norm_num
  rw [← h4, h6, Real.norm_eq_abs, mul_comm] at h5
  exact h5

/-- For `c ≥ 1/2` and `|u| ≤ 50` the scheme of Horner with `30` steps has an error of at most
`10⁻²⁰`. -/
theorem abs_hyp_sub_horner_le {c u : ℚ} (hc : 1 / 2 ≤ c) (hu : |u| ≤ 50) :
    |hyp c u - horner c u 30 0| ≤ 1 / 10 ^ 20 := by
  have hc' : (1 / 2 : ℝ) ≤ c := by
    have : ((1 / 2 : ℚ) : ℝ) ≤ c := by exact_mod_cast hc
    simpa using this
  have hu' : |(u : ℝ)| ≤ 50 := by exact_mod_cast hu
  have hc0 : (0 : ℝ) < c := by linarith
  rw [horner_eq_sum (by linarith)]
  refine (abs_hyp_sub_sum_le (N := 31) hc0 ?_).trans ?_
  · push_cast
    nlinarith
  have h1 : ∀ k : ℕ, (ascPochhammer ℝ k).eval (1 / 2 : ℝ) ≤ (ascPochhammer ℝ k).eval (c : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      have := ascPochhammer_pos k (1 / 2 : ℝ) (by norm_num)
      have := this.le.trans ih
      gcongr
  have h2 : (0 : ℝ) < (ascPochhammer ℝ 31).eval (1 / 2 : ℝ) := ascPochhammer_pos _ _ (by norm_num)
  calc 2 * ((|(u : ℝ)| / 4) ^ 31 / (Nat.factorial 31 * (ascPochhammer ℝ 31).eval (c : ℝ)))
      ≤ 2 * ((50 / 4) ^ 31 / (Nat.factorial 31 * (ascPochhammer ℝ 31).eval (1 / 2 : ℝ))) := by
        gcongr
        exact h1 31
    _ ≤ 1 / 10 ^ 20 := by
        norm_num [ascPochhammer_succ_eval, Nat.factorial]

end MetricMeasure
