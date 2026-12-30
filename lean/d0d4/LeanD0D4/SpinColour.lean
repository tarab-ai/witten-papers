/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.Gamma

/-!
# Products of a spin matrix and a colour map

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The map `M ⊗ A` on `U^κ` for a real matrix `M` and a linear map `A` of `U`, and the rules of
calculation. They reduce identities between operators on the bosons and fermions of a model to
identities between small matrices and identities in the Lie algebra.

  * `tens M A`          `(M ⊗ A) z = (∑ K, M α K • A (z K))_α`, bilinear in `M` and `A`
  * `tens_comp`         `(M ⊗ A) (N ⊗ B) = M N ⊗ A B`
  * `adjoint_tens`      `(M ⊗ A)ᵗ = Mᵗ ⊗ Aᵗ`
  * `trace_tens`        `tr (M ⊗ A) = tr M tr A`
  * `spin_eq_tens`, `adAll_eq_tens`   the maps `spin M` and `C.adAll u` in this form

Paper: papers/no-bound-states (Section 3).
-/

open Finset InnerProductSpace
open scoped Matrix
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {κ σ τ : Type*} [Fintype κ] [Fintype σ] [Fintype τ]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-- The map `M ⊗ A`: `((M ⊗ A) z)_α = ∑ K, M α K • A (z K)`. -/
noncomputable def tens : Matrix σ κ ℝ →ₗ[ℝ] (U →L[ℝ] U) →ₗ[ℝ] Bos κ U →L[ℝ] Bos σ U :=
  LinearMap.mk₂ ℝ
    (fun M A => LinearMap.toContinuousLinearMap
      { toFun := fun z => WithLp.toLp 2 fun α => ∑ K, M α K • A (z K)
        map_add' := fun z w => by
          ext α
          simp [smul_add, sum_add_distrib]
        map_smul' := fun c z => by
          ext α
          simp [smul_sum, smul_comm c] })
    (fun M N A => by
      ext z α
      simp [add_smul, sum_add_distrib])
    (fun c M A => by
      ext z α
      simp [smul_sum, mul_smul])
    (fun M A B => by
      ext z α
      simp [smul_add, sum_add_distrib])
    (fun c M A => by
      ext z α
      simp [smul_sum, smul_comm c])

@[simp]
theorem tens_apply (M : Matrix σ κ ℝ) (A : U →L[ℝ] U) (z : Bos κ U) (α : σ) :
    tens M A z α = ∑ K, M α K • A (z K) := rfl

theorem tens_comp (M : Matrix τ σ ℝ) (N : Matrix σ κ ℝ) (A B : U →L[ℝ] U) :
    tens M A ∘L tens N B = tens (M * N) (A ∘L B) := by
  ext z α
  simp only [ContinuousLinearMap.comp_apply, tens_apply, map_sum, map_smul, smul_sum,
    Matrix.mul_apply, sum_smul, smul_smul]
  exact sum_comm

theorem spin_eq_tens (M : Matrix σ κ ℝ) :
    (spin M : Bos κ U →L[ℝ] Bos σ U) = tens M (ContinuousLinearMap.id ℝ U) := rfl

theorem tens_one_id [DecidableEq κ] :
    tens (1 : Matrix κ κ ℝ) (ContinuousLinearMap.id ℝ U) = ContinuousLinearMap.id ℝ (Bos κ U) := by
  rw [← spin_eq_tens, spin_one]

theorem adAll_eq_tens [DecidableEq κ] (C : SkewBracket U) (u : U) :
    (C.adAll u : Bos κ U →L[ℝ] Bos κ U) = tens (1 : Matrix κ κ ℝ) (C.ad u) := by
  ext z K
  simp [Matrix.one_apply]

theorem spin_comp_adAll (C : SkewBracket U) (M : Matrix σ κ ℝ) (u : U) :
    spin M ∘L C.adAll u = tens M (C.ad u) := by
  classical
  rw [adAll_eq_tens, spin_eq_tens, tens_comp, Matrix.mul_one,
    ContinuousLinearMap.id_comp]

theorem adjoint_tens (M : Matrix σ κ ℝ) (A : U →L[ℝ] U) :
    adjoint (tens M A) = tens Mᵀ (adjoint A) := by
  refine ContinuousLinearMap.ext fun w => ext_inner_right ℝ fun z => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, tens_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Matrix.transpose_apply, ContinuousLinearMap.adjoint_inner_left, conj_trivial]
  exact sum_comm

theorem trace_tens (M : Matrix κ κ ℝ) (A : U →L[ℝ] U) :
    LinearMap.trace ℝ (Bos κ U) (tens M A).toLinearMap =
      M.trace * LinearMap.trace ℝ U A.toLinearMap := by
  classical
  set b := stdOrthonormalBasis ℝ U
  rw [LinearMap.trace_eq_sum_inner _ (Pi.orthonormalBasis fun _ : κ => b),
    LinearMap.trace_eq_sum_inner _ b, Matrix.trace, sum_mul_sum, Fintype.sum_sigma]
  refine sum_congr rfl fun K _ => sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.coe_coe, PiLp.inner_apply, sum_eq_single K]
  · rw [tens_apply, sum_eq_single K]
    · simp [Pi.orthonormalBasis_apply, inner_smul_right]
    · intro L _ hL
      simp [Pi.orthonormalBasis_apply, hL]
    · simp
  · intro L _ hL
    simp [Pi.orthonormalBasis_apply, hL]
  · simp

theorem trace_spin (M : Matrix κ κ ℝ) :
    LinearMap.trace ℝ (Bos κ U) (spin M).toLinearMap = M.trace * Module.finrank ℝ U := by
  rw [spin_eq_tens, trace_tens, show (ContinuousLinearMap.id ℝ U).toLinearMap = LinearMap.id from
    rfl, LinearMap.trace_id]

/-- Two maps with `Aᵗ A = Bᵗ B` have `|A v| = |B v|`. -/
theorem norm_eq_of_adjoint_comp_self {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A B : E →L[ℝ] F} (h : adjoint A ∘L A = adjoint B ∘L B) (v : E) : ‖A v‖ = ‖B v‖ := by
  have h1 (A : E →L[ℝ] F) : ‖A v‖ ^ 2 = ⟪v, (adjoint A ∘L A) v⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h1, h1, h])

/-! ### Examples -/

/-- The trace of the identity is the dimension. -/
example : LinearMap.trace ℝ (Bos (Fin 3) U)
    (tens (1 : Matrix (Fin 3) (Fin 3) ℝ) (ContinuousLinearMap.id ℝ U)).toLinearMap =
      3 * Module.finrank ℝ U := by
  rw [trace_tens]
  simp

end LeanD0D4
