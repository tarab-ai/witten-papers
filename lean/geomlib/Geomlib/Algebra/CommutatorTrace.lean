/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The trace of `∑ [Mⱼ, Mⱼᴴ]` on an invariant subspace

Let `V` be a subspace that is invariant under the matrices `M j`. Then the trace of `P (∑ j, [M j,
(M j)ᴴ])`, where `P` is the orthogonal projection on `V`, is `≥ 0`, and it is zero if and only if
the orthogonal complement of `V` is invariant too. This is the inequality of semistability that
belongs to a solution of a moment map equation.

The subspace is given by a matrix `T` whose columns are an orthonormal basis, `Tᴴ * T = 1`; it is
invariant if `M j * T = T * m j`, and its complement is invariant if `Tᴴ * M j = m j * Tᴴ`.

## Main results

* `Matrix.conjTranspose_mul_commutator_mul`: `Tᴴ [M, Mᴴ] T = [m, mᴴ] + R Rᴴ`, `R = Tᴴ M - m Tᴴ`.
* `Matrix.re_trace_commutator_nonneg`: the inequality.
* `Matrix.re_trace_commutator_eq_zero_iff`: the case of equality.
-/

namespace Matrix

variable {𝕜 n k ι : Type*} [RCLike 𝕜] [Fintype n] [Fintype k] [DecidableEq k] [Fintype ι]

/-- The compression of `[M, Mᴴ]` to a subspace that is invariant under `M`. -/
theorem conjTranspose_mul_commutator_mul {T : Matrix n k 𝕜} (hT : Tᴴ * T = 1) {M : Matrix n n 𝕜}
    {m : Matrix k k 𝕜} (h : M * T = T * m) :
    Tᴴ * (M * Mᴴ - Mᴴ * M) * T =
      m * mᴴ - mᴴ * m + (Tᴴ * M - m * Tᴴ) * (Tᴴ * M - m * Tᴴ)ᴴ := by
  have h1 : Tᴴ * M * T = m := by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hT, Matrix.one_mul]
  have h2 : Tᴴ * Mᴴ * T = mᴴ := by
    rw [← h1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h3 : Tᴴ * (Mᴴ * M) * T = mᴴ * m := by
    calc Tᴴ * (Mᴴ * M) * T = (M * T)ᴴ * (M * T) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = mᴴ * (Tᴴ * T) * m := by rw [h, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hT, Matrix.mul_one]
  have h4 : (Tᴴ * M - m * Tᴴ) * (Tᴴ * M - m * Tᴴ)ᴴ = Tᴴ * (M * Mᴴ) * T - m * mᴴ := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have e1 : Tᴴ * M * (T * mᴴ) = m * mᴴ := by rw [← Matrix.mul_assoc, h1]
    have e2 : m * Tᴴ * (Mᴴ * T) = m * mᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, h2]
    have e3 : m * Tᴴ * (T * mᴴ) = m * mᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, hT, Matrix.one_mul]
    rw [e1, e2, e3, sub_self, sub_zero]; simp only [Matrix.mul_assoc]
  rw [h4, Matrix.mul_sub, Matrix.sub_mul, h3]
  abel

/-- The trace of `∑ [M j, (M j)ᴴ]` on an invariant subspace is a sum of squares. -/
theorem trace_commutator_eq {T : Matrix n k 𝕜} (hT : Tᴴ * T = 1) {M : ι → Matrix n n 𝕜}
    {m : ι → Matrix k k 𝕜} (h : ∀ j, M j * T = T * m j) :
    (Tᴴ * (∑ j, (M j * (M j)ᴴ - (M j)ᴴ * M j)) * T).trace =
      ∑ j, ((Tᴴ * M j - m j * Tᴴ) * (Tᴴ * M j - m j * Tᴴ)ᴴ).trace := by
  rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_mul_commutator_mul hT (h j), trace_add, trace_sub, trace_mul_comm, sub_self,
    zero_add]

omit [DecidableEq k] in
private theorem re_trace_self_nonneg (R : Matrix k n 𝕜) : 0 ≤ RCLike.re (R * Rᴴ).trace := by
  open scoped ComplexOrder in
  exact (RCLike.nonneg_iff.1 (posSemidef_self_mul_conjTranspose R).trace_nonneg).1

omit [DecidableEq k] in
private theorem eq_zero_of_re_trace {R : Matrix k n 𝕜} (h : RCLike.re (R * Rᴴ).trace = 0) :
    R = 0 := by
  open scoped ComplexOrder in
  have h1 := RCLike.nonneg_iff.1 (posSemidef_self_mul_conjTranspose R).trace_nonneg
  exact trace_mul_conjTranspose_self_eq_zero_iff.1 (RCLike.ext (by rw [h, map_zero])
    (by rw [h1.2, map_zero]))

/-- On an invariant subspace the trace of `∑ [M j, (M j)ᴴ]` is `≥ 0`. -/
theorem re_trace_commutator_nonneg {T : Matrix n k 𝕜} (hT : Tᴴ * T = 1) {M : ι → Matrix n n 𝕜}
    {m : ι → Matrix k k 𝕜} (h : ∀ j, M j * T = T * m j) :
    0 ≤ RCLike.re (Tᴴ * (∑ j, (M j * (M j)ᴴ - (M j)ᴴ * M j)) * T).trace := by
  rw [trace_commutator_eq hT h, map_sum]
  exact Finset.sum_nonneg fun j _ => re_trace_self_nonneg _

/-- The trace of `∑ [M j, (M j)ᴴ]` on an invariant subspace is zero if and only if the orthogonal
complement is invariant. -/
theorem re_trace_commutator_eq_zero_iff {T : Matrix n k 𝕜} (hT : Tᴴ * T = 1)
    {M : ι → Matrix n n 𝕜} {m : ι → Matrix k k 𝕜} (h : ∀ j, M j * T = T * m j) :
    RCLike.re (Tᴴ * (∑ j, (M j * (M j)ᴴ - (M j)ᴴ * M j)) * T).trace = 0 ↔
      ∀ j, Tᴴ * M j = m j * Tᴴ := by
  rw [trace_commutator_eq hT h, map_sum,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ => re_trace_self_nonneg _]
  constructor
  · exact fun h0 j => sub_eq_zero.1 (eq_zero_of_re_trace (h0 j (Finset.mem_univ j)))
  · intro h0 j _
    rw [h0 j, sub_self, Matrix.zero_mul, trace_zero, map_zero]

/-- An example: the line of the first basis vector is invariant under `E₁₂`, its complement is not,
and the trace is `1`. -/
example :
    let T : Matrix (Fin 2) (Fin 1) 𝕜 := !![1; 0]
    let N : Unit → Matrix (Fin 2) (Fin 2) 𝕜 := fun _ => !![0, 1; 0, 0]
    Tᴴ * T = 1 ∧ (∀ j, N j * T = T * (0 : Matrix (Fin 1) (Fin 1) 𝕜)) ∧
      RCLike.re (Tᴴ * (∑ j, (N j * (N j)ᴴ - (N j)ᴴ * N j)) * T).trace = 1 := by
  intro T N
  refine ⟨?_, fun j => ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [T, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [T, N, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [T, N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.vecMul, dotProduct]

end Matrix
