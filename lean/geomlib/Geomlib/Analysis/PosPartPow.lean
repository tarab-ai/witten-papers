import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Powers of the positive part

Context: pure mathematics. Nothing here concerns cryptography or security.

## Main statements

* `hasDerivAt_max_zero_pow`: the derivative of `max x 0 ^ (n + 2)` is `(n + 2) max x 0 ^ (n + 1)`.
* `contDiff_max_zero_pow`: `max x 0 ^ (n + 1)` is of class `C^n`.
-/

open Set Filter
open scoped Topology ContDiff

/-- The power `n + 2` of the positive part is differentiable, also at `0`. -/
theorem hasDerivAt_max_zero_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => max y 0 ^ (n + 2)) ((n + 2) * max x 0 ^ (n + 1)) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have e : (fun y : ℝ => max y 0 ^ (n + 2)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [max_eq_right (mem_Iio.1 hy).le]
    rw [max_eq_right h.le]
    exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e).congr_deriv (by simp)
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun y : ℝ => max y 0 ^ (n + 2)) =O[𝓝 0] fun y : ℝ => y ^ (n + 2) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
      rw [one_mul, norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rcases le_total y 0 with hy | hy
      · simp [max_eq_right hy]
      · simp [max_eq_left hy]
    have h2 : (fun y : ℝ => y ^ (n + 2)) =o[𝓝 0] fun y : ℝ => y := by
      simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := n + 2) (by omega)
    simpa using h1.trans_isLittleO h2
  · have e : (fun y : ℝ => max y 0 ^ (n + 2)) =ᶠ[𝓝 x] fun y => y ^ (n + 2) := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      rw [max_eq_left (mem_Ioi.1 hy).le]
    rw [max_eq_left h.le]
    exact ((hasDerivAt_pow (n + 2) x).congr_of_eventuallyEq e).congr_deriv (by push_cast; simp)

/-- The power `n + 1` of the positive part is of class `C^n`. -/
theorem contDiff_max_zero_pow (n : ℕ) : ContDiff ℝ n fun x : ℝ => max x 0 ^ (n + 1) := by
  induction n with
  | zero => exact contDiff_zero.2 (by fun_prop)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_max_zero_pow n x).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun y : ℝ => max y 0 ^ (n + 1 + 1)) =
      fun x : ℝ => ((n : ℝ) + 2) * max x 0 ^ (n + 1)
      from funext fun x => (hasDerivAt_max_zero_pow n x).deriv]
    exact ContDiff.mul contDiff_const ih

/-- An example: `max x 0 ^ 3` is of class `C²`, and its derivative at `2` is `12`. -/
example : ContDiff ℝ 2 (fun x : ℝ => max x 0 ^ 3) ∧
    HasDerivAt (fun x : ℝ => max x 0 ^ 3) 12 2 :=
  ⟨contDiff_max_zero_pow 2, (hasDerivAt_max_zero_pow 1 2).congr_deriv (by norm_num)⟩
