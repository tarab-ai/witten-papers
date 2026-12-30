/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The exponential of a matrix and intertwining matrices

If a rectangular matrix `M` intertwines `A` and `B`, `A * M = M * B`, then it intertwines `exp A`
and `exp B`; for square matrices this is `SemiconjBy.exp_right`. Two special cases: an eigenvector
of `A` is an eigenvector of `exp A`, and an eigenvector of `M ↦ A * M - M * A` is an eigenvector of
the conjugation with `exp A`.

## Main statements

* `Matrix.exp_mul_eq_mul_exp`: the general statement.
* `Matrix.exp_mulVec_of_mulVec_eq_smul`: eigenvectors.
* `Matrix.exp_mul_of_commutator_eq_smul`: eigenvectors of the commutator with `A`.
-/

open NormedSpace

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A matrix that intertwines `A` and `B` intertwines `exp A` and `exp B`. -/
theorem exp_mul_eq_mul_exp {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} {M : Matrix m n 𝕜}
    (h : A * M = M * B) : exp A * M = M * exp B := by
  have hpow : ∀ k : ℕ, A ^ k * M = M * B ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        ← pow_succ]
  have hA : HasSum (fun k : ℕ => (k.factorial⁻¹ : 𝕜) • A ^ k) (exp A) := by
    open scoped Norms.Operator in exact exp_series_hasSum_exp' A
  have hB : HasSum (fun k : ℕ => (k.factorial⁻¹ : 𝕜) • B ^ k) (exp B) := by
    open scoped Norms.Operator in exact exp_series_hasSum_exp' B
  have h1 : HasSum (fun k : ℕ => (k.factorial⁻¹ : 𝕜) • A ^ k * M) (exp A * M) :=
    hA.map (AddMonoidHom.mk' (fun N : Matrix m m 𝕜 => N * M) fun N N' => Matrix.add_mul N N' M)
      (continuous_id.matrix_mul continuous_const)
  have h2 : HasSum (fun k : ℕ => M * ((k.factorial⁻¹ : 𝕜) • B ^ k)) (M * exp B) :=
    hB.map (AddMonoidHom.mk' (fun N : Matrix n n 𝕜 => M * N) fun N N' => Matrix.mul_add M N N')
      (continuous_const.matrix_mul continuous_id)
  simp only [Matrix.smul_mul, Matrix.mul_smul, hpow] at h1 h2
  exact h1.unique h2

/-- An eigenvector of `A` is an eigenvector of `exp A`. -/
theorem exp_mulVec_of_mulVec_eq_smul {A : Matrix n n 𝕜} {v : n → 𝕜} {μ : 𝕜}
    (h : A *ᵥ v = μ • v) : exp A *ᵥ v = exp μ • v := by
  have h1 : A * replicateCol Unit v = replicateCol Unit v * diagonal fun _ => μ := by
    ext i j
    have := congrFun h i
    rw [mul_diagonal, replicateCol_apply, mul_comm]
    exact this
  have h2 := exp_mul_eq_mul_exp h1
  rw [exp_diagonal] at h2
  ext i
  have := congrFun₂ h2 i ()
  rw [mul_diagonal, replicateCol_apply, mul_comm, Pi.coe_exp] at this
  exact this

/-- If `A * M - M * A = μ • M`, then `exp A * M * (exp A)⁻¹ = exp μ • M`. -/
theorem exp_mul_of_commutator_eq_smul {A M : Matrix n n 𝕜} {μ : 𝕜}
    (h : A * M - M * A = μ • M) : exp A * M = exp μ • (M * exp A) := by
  have h1 : A * M = M * (A + diagonal fun _ => μ) := by
    rw [Matrix.mul_add, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, ← h]; abel
  rw [exp_mul_eq_mul_exp h1, exp_add_of_commute _ _ (by
    rw [← smul_one_eq_diagonal]; exact (Commute.one_right A).smul_right μ), exp_diagonal]
  have h2 : diagonal (exp fun _ : n => μ) = exp μ • (1 : Matrix n n 𝕜) := by
    rw [smul_one_eq_diagonal]; congr 1; ext i; rw [Pi.coe_exp]
  rw [h2, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]

/-- An example: `(1, -i)` is an eigenvector of the rotation of the plane by the angle `θ`, for the
eigenvalue `exp (i θ)`. -/
example (θ : ℝ) : exp (!![0, -(θ : ℂ); θ, 0]) *ᵥ ![1, -Complex.I] =
    exp (θ * Complex.I) • ![1, -Complex.I] :=
  exp_mulVec_of_mulVec_eq_smul (by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc])

end Matrix
