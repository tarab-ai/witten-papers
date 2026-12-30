/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.PauliString
import LeanD0D4.Fields

/-!
# Gamma matrices

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Real symmetric matrices `γ_K` with the Clifford relations `γ_K γ_L + γ_L γ_K = 2 δ_KL` (`IsGamma`),
and consequences for every such family. Then the matrices of the three papers:

  * `gam3 ε`   three matrices of size 4,  `gam5 ε`  five matrices of size 8, `ε = ± 1`
  * `Gam`      nine matrices of size 16

They are given by two tables of numbers each: the entry `(i, j)` of `γ` is `± 1` if `j = i xor v`,
with the sign `(-1)^(number of binary digits that i and u have in common)`, and `0` else.

Papers: papers/one-bound-state, papers/no-bound-states, papers/e8-wall. The papers allow every choice of
matrices with the Clifford relations; here they are fixed.
-/

open Finset
open scoped Matrix

namespace LeanD0D4

variable {κ σ : Type*} [DecidableEq κ] [Fintype σ] [DecidableEq σ]

/-- Real symmetric matrices with `γ_K γ_L + γ_L γ_K = 2 δ_KL`. -/
structure IsGamma (γ : κ → Matrix σ σ ℝ) : Prop where
  symm : ∀ K, (γ K)ᵀ = γ K
  anticomm : ∀ K L, γ K * γ L + γ L * γ K = if K = L then (2 : ℝ) • 1 else 0

/-- `(M a) (N b)ᵗ = M (a bᵗ) Nᵗ` -/
theorem vecMulVec_mulVec (M N : Matrix σ σ ℝ) (a b : σ → ℝ) :
    Matrix.vecMulVec (M *ᵥ a) (N *ᵥ b) = M * Matrix.vecMulVec a b * Nᵀ := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

namespace IsGamma

variable {γ : κ → Matrix σ σ ℝ}

theorem mul_self (hγ : IsGamma γ) (K : κ) : γ K * γ K = 1 := by
  have h := hγ.anticomm K K
  rw [ite_eq_left rfl, ← two_smul ℝ] at h
  exact smul_right_injective _ (two_ne_zero' ℝ) h

theorem mul_comm_of_ne (hγ : IsGamma γ) {K L : κ} (h : K ≠ L) : γ K * γ L = -(γ L * γ K) :=
  eq_neg_of_add_eq_zero_left ((hγ.anticomm K L).trans (ite_eq_right h))

theorem mul_swap (hγ : IsGamma γ) (K L : κ) :
    γ K * γ L = (if K = L then (2 : ℝ) else 0) • 1 - γ L * γ K := by
  rw [eq_sub_iff_add_eq, hγ.anticomm]
  split_ifs <;> simp

/-- `⟨M a, N b⟩ = ⟨a, Mᵀ N b⟩` -/
theorem _root_.LeanD0D4.mulVec_dot_mulVec (M N : Matrix σ σ ℝ) (a b : σ → ℝ) :
    M *ᵥ a ⬝ᵥ N *ᵥ b = a ⬝ᵥ (Mᵀ * N) *ᵥ b := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec]

theorem _root_.LeanD0D4.dot_transpose (M : Matrix σ σ ℝ) (a b : σ → ℝ) :
    a ⬝ᵥ Mᵀ *ᵥ b = b ⬝ᵥ M *ᵥ a := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]

/-- The expectation value of a skew matrix is `0`. -/
theorem _root_.LeanD0D4.dot_self_of_skew {M : Matrix σ σ ℝ} (hM : Mᵀ = -M) (a : σ → ℝ) :
    a ⬝ᵥ M *ᵥ a = 0 := by
  have h := dot_transpose M a a
  rw [hM, Matrix.neg_mulVec, dotProduct_neg] at h
  linarith

theorem transpose_spinRep [Fintype κ] (hγ : IsGamma γ) (R : Matrix κ κ ℝ) :
    (spinRep γ R)ᵀ = spinRep γ Rᵀ := by
  simp only [spinRep, Matrix.transpose_smul, Matrix.transpose_sum, Matrix.transpose_mul, hγ.symm,
    Matrix.transpose_apply]
  rw [sum_comm]

/-- The vectors `γ_K a` are orthogonal, and have the length of `a`. -/
theorem dot_mulVec (hγ : IsGamma γ) (a : σ → ℝ) (K L : κ) :
    γ K *ᵥ a ⬝ᵥ γ L *ᵥ a = if K = L then a ⬝ᵥ a else 0 := by
  rw [mulVec_dot_mulVec, hγ.symm]
  split_ifs with h
  · rw [h, hγ.mul_self, Matrix.one_mulVec]
  · refine dot_self_of_skew ?_ a
    rw [Matrix.transpose_mul, hγ.symm, hγ.symm, hγ.mul_comm_of_ne h, neg_neg]

/-- The symmetric part of a product of three matrices. -/
theorem triple_add_reverse (hγ : IsGamma γ) (M K L : κ) :
    γ M * γ K * γ L + γ L * γ K * γ M = (2 : ℝ) • ((if M = K then (1 : ℝ) else 0) • γ L -
      (if M = L then (1 : ℝ) else 0) • γ K + (if K = L then (1 : ℝ) else 0) • γ M) := by
  have h1 := hγ.mul_swap M K
  have h2 := hγ.mul_swap M L
  have h3 := hγ.mul_swap K L
  rw [h1, sub_mul, mul_assoc, h2, mul_sub, ← mul_assoc, h3]
  split_ifs <;> simp [sub_mul] <;> module

/-- A product of three different matrices is skew. -/
theorem transpose_triple (hγ : IsGamma γ) {K L M : κ} (h1 : K ≠ L) (h2 : K ≠ M) (h3 : L ≠ M) :
    (γ K * γ L * γ M)ᵀ = -(γ K * γ L * γ M) := by
  have h := hγ.triple_add_reverse K L M
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at h
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hγ.symm, hγ.symm, hγ.symm, ← mul_assoc]
  exact eq_neg_of_add_eq_zero_right (h.trans (by simp))

/-- The expectation value of a product of three matrices. -/
theorem dot_triple (hγ : IsGamma γ) (a : σ → ℝ) (M K L : κ) :
    γ M *ᵥ a ⬝ᵥ (γ K * γ L) *ᵥ a = (if M = K then (1 : ℝ) else 0) * (a ⬝ᵥ γ L *ᵥ a) -
      (if M = L then (1 : ℝ) else 0) * (a ⬝ᵥ γ K *ᵥ a) +
      (if K = L then (1 : ℝ) else 0) * (a ⬝ᵥ γ M *ᵥ a) := by
  rw [mulVec_dot_mulVec, hγ.symm, ← mul_assoc]
  have h1 : a ⬝ᵥ (γ L * γ K * γ M) *ᵥ a = a ⬝ᵥ (γ M * γ K * γ L) *ᵥ a := by
    rw [← dot_transpose]
    simp only [Matrix.transpose_mul, hγ.symm, mul_assoc]
  have h2 := congrArg (fun X => a ⬝ᵥ X *ᵥ a) (hγ.triple_add_reverse M K L)
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, h1] at h2
  linarith

end IsGamma

/-- **The Fierz identity** of the family `γ`: for every symmetric `P` and every `L`

`∑ K, (γ_L γ_K P γ_K + γ_K P γ_K γ_L) - γ_L P - P γ_L = tr(P) γ_L - tr(γ_L P)`.

It holds only in special dimensions, for instance for three, five and nine matrices of the sizes
`4`, `8`, `16`. For `P = a aᵗ` it implies `∑ K, ⟨a, γ_K a⟩² = |a|⁴`. -/
def Fierz [Fintype κ] (γ : κ → Matrix σ σ ℝ) : Prop :=
  ∀ P : Matrix σ σ ℝ, Pᵀ = P → ∀ L, ∑ K, (γ L * (γ K * P * γ K) + γ K * P * γ K * γ L) -
    γ L * P - P * γ L = P.trace • γ L - (γ L * P).trace • 1

/-- Three real symmetric matrices of size 4 with the Clifford relations, one choice for each sign
`ε = ± 1` of the family. -/
def gam3 (ε : ℝ) (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  ε • PauliString.string 2 4 ℝ (![1, 0, 3] i) (![0, 1, 3] i)

/-- Five real symmetric matrices of size 8 with the Clifford relations, one choice for each sign
`ε = ± 1` of the family; `γ_1 γ_2 γ_3 γ_4 γ_5 = -ε`. -/
def gam5 (ε : ℝ) (i : Fin 5) : Matrix (Fin 8) (Fin 8) ℝ :=
  ε • PauliString.string 3 8 ℝ (![1, 3, 5, 7, 0] i) (![6, 0, 2, 5, 1] i)

/-- `T = γ_1 γ_2 γ_3` for the three matrices of size 4. -/
def T3 (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := gam3 ε 0 * gam3 ε 1 * gam3 ε 2

/-- `T = γ_1 γ_2 γ_3` for the five matrices of size 8. -/
def T5 (ε : ℝ) : Matrix (Fin 8) (Fin 8) ℝ := gam5 ε 0 * gam5 ε 1 * gam5 ε 2

/-- The masses `s = (2, 2, 2)`. -/
def s3 (_ : Fin 3) : ℝ := 2

/-- The masses `s = (2, 2, 2, -1, -1)`. -/
def s5 : Fin 5 → ℝ := ![2, 2, 2, -1, -1]

/-- Three imaginary units `j_1, j_2, j_3` with `j_1 j_2 = -j_3` which commute with the five matrices
of size 8 (`unit5_mul`, `unit5_prod`, `unit5_comm`): a basis of the Lie algebra `sp(1)` of the
paper. -/
def unit5 (α : Fin 3) : Matrix (Fin 8) (Fin 8) ℝ :=
  PauliString.string 3 8 ℝ (![2, 4, 6] α) (![3, 7, 4] α)

/-- Nine real symmetric matrices of size 16 with the Clifford relations. -/
def Gam (K : Fin 9) : Matrix (Fin 16) (Fin 16) ℝ :=
  PauliString.string 4 16 ℝ (![1, 3, 5, 7, 0, 9, 11, 13, 15] K) (![14, 8, 10, 5, 1, 0, 3, 7, 12] K)

end LeanD0D4
