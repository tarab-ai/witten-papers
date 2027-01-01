import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A trace inequality for antisymmetric complex matrices

Context: pure mathematics. Nothing here concerns cryptography or security.

The singular values of an antisymmetric matrix come in equal pairs. So
`2 Tr (A†A)² ≤ (Tr A†A)²`. The proof here uses no singular values: the difference is a third of the
sum over `i, j, k, l` of `|A_ij A_kl - A_ik A_jl + A_il A_jk|²`.

## Main statements

* `Matrix.trace_conjTranspose_mul_self_re_nonneg`: `0 ≤ Tr A†A`.
* `Matrix.two_mul_trace_sq_le_of_transpose_eq_neg`: `2 Tr (A†A)² ≤ (Tr A†A)²` if `Aᵀ = -A`.
-/

open Matrix Finset
open scoped ComplexConjugate

namespace Matrix

variable {n : Type*} [Fintype n]

private theorem trace_eq_sum (A : Matrix n n ℂ) :
    (Aᴴ * A).trace = ∑ i, ∑ j, A i j * conj (A i j) := by
  rw [trace, sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

private theorem trace_eq_ofReal (A : Matrix n n ℂ) :
    (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_eq_sum]
  push_cast
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => Complex.mul_conj' _

/-- `Tr A†A` is the sum of the squares `|A_ij|²`. -/
theorem trace_conjTranspose_mul_self_re (A : Matrix n n ℂ) :
    (Aᴴ * A).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [trace_eq_ofReal, Complex.ofReal_re]

/-- `Tr A†A ≥ 0`. -/
theorem trace_conjTranspose_mul_self_re_nonneg (A : Matrix n n ℂ) : 0 ≤ (Aᴴ * A).trace.re := by
  rw [trace_conjTranspose_mul_self_re]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _

private theorem sum_swap_mid (f : n → n → n → n → ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i k j l = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l :=
  sum_congr rfl fun _ _ => sum_comm

private theorem sum_swap_last (f : n → n → n → n → ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j l k = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

/-- `Tr (A†A)²` as a sum over four indices. -/
private theorem trace_sq_eq_sum {A : Matrix n n ℂ} (hA : ∀ i j, A j i = -A i j) :
    ((Aᴴ * A) * (Aᴴ * A)).trace =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * conj (A i k) * conj (A j l) := by
  have h1 : ((Aᴴ * A) * (Aᴴ * A)).trace =
      ∑ k, ∑ j, ∑ i, ∑ l, A i j * A k l * conj (A i k) * conj (A j l) := by
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
      sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
      sum_congr rfl fun l _ => ?_
    rw [hA k l, hA j l, map_neg]
    ring
  rw [h1, sum_comm]
  calc _ = ∑ j, ∑ i, ∑ k, ∑ l, A i j * A k l * conj (A i k) * conj (A j l) :=
        sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

/-- **The trace inequality.** For an antisymmetric complex matrix `2 Tr (A†A)² ≤ (Tr A†A)²`. -/
theorem two_mul_trace_sq_le_of_transpose_eq_neg {A : Matrix n n ℂ} (h : Aᵀ = -A) :
    2 * ((Aᴴ * A) * (Aᴴ * A)).trace.re ≤ (Aᴴ * A).trace.re ^ 2 := by
  have hA : ∀ i j, A j i = -A i j := fun i j => congr_fun (congr_fun h i) j
  have hS := trace_eq_ofReal A
  have hT := trace_sq_eq_sum hA
  set F : n → n → n → n → ℂ := fun i j k l => A i j * A k l * conj (A i k) * conj (A j l) with hF
  set T := ((Aᴴ * A) * (Aᴴ * A)).trace
  set S := ∑ i, ∑ j, ‖A i j‖ ^ 2
  have hT' : ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = T := hT.symm
  let E : n → n → n → n → ℂ := fun i j k l => A i j * A k l * (conj (A i j) * conj (A k l))
  have hE : ∑ i, ∑ j, ∑ k, ∑ l, E i j k l = (S : ℂ) * S := by
    rw [← hS, trace_eq_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by simp only [E]; ring
  -- the sum of squares
  have h1 : ∀ i j k l, ((‖A i j * A k l - A i k * A j l + A i l * A j k‖ ^ 2 : ℝ) : ℂ) =
      E i j k l + E i k j l + E i l j k - F i j k l - F i k j l - F i j l k - F i l j k -
        F i k l j - F i l k j := by
    intro i j k l
    push_cast
    rw [← Complex.mul_conj']
    simp only [E, hF, map_add, map_sub, map_mul, hA k l, hA j k, hA j l, map_neg]
    ring
  have e1 := sum_swap_mid E
  have e2 := (sum_swap_last fun i j k l => E i k j l).trans e1
  have f1 := sum_swap_mid F
  have f2 := sum_swap_last F
  have f3 := (sum_swap_last fun i j k l => F i k j l).trans f1
  have f4 := (sum_swap_mid fun i j k l => F i j l k).trans f2
  have f5 := (sum_swap_mid fun i j k l => F i l j k).trans f3
  have h2 : ((∑ i, ∑ j, ∑ k, ∑ l, ‖A i j * A k l - A i k * A j l + A i l * A j k‖ ^ 2 : ℝ) : ℂ) =
      3 * (S * S) - 6 * T := by
    push_cast only [Complex.ofReal_sum]
    simp only [h1, sum_sub_distrib, sum_add_distrib]
    simp only [e1, e2, f1, f2, f3, f4, f5, hE, hT']
    ring
  have h3 := congrArg Complex.re h2
  rw [Complex.ofReal_re] at h3
  have h4 : 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, ‖A i j * A k l - A i k * A j l + A i l * A j k‖ ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => sum_nonneg fun l _ =>
      sq_nonneg _
  rw [h3] at h4
  have h5 : (3 * ((S : ℂ) * S) - 6 * T).re = 3 * (S * S) - 6 * T.re := by
    simp
  rw [h5] at h4
  rw [hS, Complex.ofReal_re]
  linarith

/-- An example: for the matrix with the entries `1`, `-1` both sides are equal to `4`. -/
example : 2 * (((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![0, 1; -1, 0]) *
    ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![0, 1; -1, 0])).trace.re = 4 := by
  rw [trace, Fin.sum_univ_two]
  simp only [diag_apply, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  norm_num

end Matrix
