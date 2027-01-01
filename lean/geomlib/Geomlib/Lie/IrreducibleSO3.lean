/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lie.InnerQuotient
import Geomlib.Lie.SpecialOrthogonalConnected
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The representation of `SO(3)` on the trace-free symmetric matrices

`Q ∈ SO(3)` acts on the five-dimensional space of the trace-free symmetric `3 × 3` matrices by
`M ↦ Q M Qᵀ`. In the orthonormal basis `symBasis` this gives a homomorphism `ρ : SO(3) → SO(5)`. The
norm of matrices is the Frobenius norm.

## Main definitions

* `Matrix.symSqHom`: the homomorphism `ρ`; `Matrix.sum_symSqHom_smul` says that it is the action.
* `Matrix.irreducibleSO3`: its image in `SO(5)`.

## Main statements

* `Matrix.trace_symSq`: `tr ρ(Q) = t² - t - 1` for `t = tr Q`.
* `Matrix.norm_symSq_sub_one_sq`: `|ρ(Q) - 1|² = (2 + tr Q) |Q - 1|²`.
* `Matrix.symSq_exp`: `ρ(exp X) = exp(dρ X)`.
* `Matrix.norm_symSqDeriv_sq`: `|dρ X|² = 5 |X|²`.
* `Matrix.isExpChart_symSqChart`: the exponential chart of the image.
-/

open Set Filter Metric NormedSpace Module MeasureTheory MetricMeasure
open scoped Topology NNReal ENNReal

noncomputable section

/-- A differentiable one-parameter group in a Banach algebra is an exponential. -/
theorem eq_exp_smul_of_hasDerivAt {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {f : ℝ → A} {D : A} (h0 : f 0 = 1) (hf : ∀ s t, f (s + t) = f s * f t)
    (hD : HasDerivAt f D 0) (t : ℝ) : f t = exp (t • D) := by
  have h1 : ∀ s, HasDerivAt f (f s * D) s := fun s => by
    have h2 : HasDerivAt (fun t => f (t - s)) D s := by
      have h3 : HasDerivAt f D (s - s) := by rwa [sub_self]
      exact h3.comp_sub_const s s
    have h4 := h2.const_mul (f s)
    refine h4.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change f t = f s * f (t - s)
    rw [← hf, add_sub_cancel]
  have h2 : ∀ s, HasDerivAt (fun t : ℝ => f t * exp (t • (-D))) 0 s := fun s => by
    have h3 := (h1 s).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-D) s)
    convert h3 using 1
    noncomm_ring
  have h3 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt)
    (fun s => (h2 s).deriv) t 0
  simp only [zero_smul, exp_zero, h0, mul_one] at h3
  have h4 : exp (t • (-D)) * exp (t • D) = 1 := by
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    rw [← exp_add_of_commute ((((Commute.refl D).neg_left).smul_left t).smul_right t), smul_neg,
      neg_add_cancel, exp_zero]
  calc f t = f t * (exp (t • (-D)) * exp (t • D)) := by rw [h4, mul_one]
    _ = exp (t • D) := by rw [← mul_assoc, h3, one_mul]

namespace Matrix

/-! ### An orthonormal basis of the trace-free symmetric matrices -/

/-- Five orthogonal trace-free symmetric matrices with integral entries. -/
def symBasisInt : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![1, 0, 0; 0, -1, 0; 0, 0, 0], !![1, 0, 0; 0, 1, 0; 0, 0, -2], !![0, 1, 0; 1, 0, 0; 0, 0, 0],
    !![0, 0, 1; 0, 0, 0; 1, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 1, 0]]

/-- The squares of the norms of the matrices `symBasisInt`. -/
def symNorm : Fin 5 → ℝ := ![2, 6, 2, 2, 2]

/-- The squares of the norms are positive. -/
theorem symNorm_pos (a : Fin 5) : 0 < symNorm a := by
  fin_cases a <;> simp [symNorm]

/-- An orthonormal basis of the space of the trace-free symmetric `3 × 3` matrices, for the inner
product `tr (M N)`. -/
def symBasis (a : Fin 5) : Matrix (Fin 3) (Fin 3) ℝ := (√(symNorm a))⁻¹ • symBasisInt a

/-- The matrices `symBasis a` are symmetric. -/
theorem symBasis_transpose (a : Fin 5) : (symBasis a)ᵀ = symBasis a := by
  rw [symBasis, transpose_smul]
  congr 1
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [symBasisInt]

/-- The matrices `symBasis a` are trace-free. -/
theorem trace_symBasis (a : Fin 5) : (symBasis a).trace = 0 := by
  rw [symBasis, trace_smul]
  refine smul_eq_zero_of_right _ ?_
  fin_cases a <;> simp [symBasisInt, trace, Fin.sum_univ_three]
  norm_num

/-- The matrices `symBasis a` are orthonormal. -/
theorem trace_symBasis_mul (a c : Fin 5) :
    (symBasis a * symBasis c).trace = (1 : Matrix (Fin 5) (Fin 5) ℝ) a c := by
  have h1 : (symBasisInt a * symBasisInt c).trace = if a = c then symNorm a else 0 := by
    fin_cases a <;> fin_cases c <;>
      simp [symBasisInt, symNorm, trace, Fin.sum_univ_three] <;> norm_num
  rw [symBasis, symBasis, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, h1,
    Matrix.one_apply]
  split_ifs with h
  · subst h
    have h2 := Real.mul_self_sqrt (symNorm_pos a).le
    have h3 := Real.sqrt_pos.2 (symNorm_pos a)
    simp only [smul_eq_mul]
    field_simp
    linarith
  · simp

/-- The basis in terms of the integral matrices. -/
theorem symBasis_mul_mul (a : Fin 5) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    symBasis a * M * symBasis a = (symNorm a)⁻¹ • (symBasisInt a * M * symBasisInt a) := by
  rw [symBasis, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
    Real.mul_self_sqrt (symNorm_pos a).le]

/-- The sum `∑ bₐ M bₐ` over the orthonormal basis. -/
theorem sum_symBasis_mul_mul (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ a, symBasis a * M * symBasis a =
      (1 / 2 : ℝ) • (Mᵀ + M.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ)) - (1 / 3 : ℝ) • M := by
  simp only [symBasis_mul_mul, Fin.sum_univ_five]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symBasisInt, symNorm, Matrix.mul_apply, Fin.sum_univ_three, trace, vecMul, dotProduct] <;>
    ring

/-- A trace-free symmetric matrix is a combination of the basis. -/
theorem sum_trace_smul_symBasis {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ = M) (h : M.trace = 0) :
    ∑ a, (symBasis a * M).trace • symBasis a = M := by
  have h1 : ∀ a, (symBasis a * M).trace • symBasis a =
      (symNorm a)⁻¹ • ((symBasisInt a * M).trace • symBasisInt a) := fun a => by
    rw [symBasis, Matrix.smul_mul, trace_smul, smul_eq_mul, smul_smul, smul_smul,
      mul_right_comm, ← mul_inv, Real.mul_self_sqrt (symNorm_pos a).le]
  have h2 : ∀ i j, M i j = M j i := fun i j => congrFun (congrFun hM j) i
  have h3 : M 2 2 = -M 0 0 - M 1 1 := by
    rw [trace, Fin.sum_univ_three] at h
    simp only [diag_apply] at h
    linarith
  simp only [h1, Fin.sum_univ_five]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symBasisInt, symNorm, Fin.sum_univ_three, trace, vecMul, dotProduct, h2 1 0, h2 2 0,
      h2 2 1, h3] <;> ring

/-! ### The representation -/

/-- The action `M ↦ Q M Qᵀ` on the trace-free symmetric matrices, in the basis `symBasis`. -/
def symSq (Q : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  of fun a c => (symBasis a * (Q * symBasis c * Qᵀ)).trace

/-- The entries of `symSq Q`. -/
theorem symSq_apply (Q : Matrix (Fin 3) (Fin 3) ℝ) (a c : Fin 5) :
    symSq Q a c = (symBasis a * (Q * symBasis c * Qᵀ)).trace := rfl

/-- The matrix `1` acts as `1`. -/
theorem symSq_one : symSq 1 = 1 := by
  ext a c
  rw [symSq_apply, Matrix.one_mul, transpose_one, Matrix.mul_one, trace_symBasis_mul]

/-- The action is multiplicative. -/
theorem symSq_mul (P : Matrix (Fin 3) (Fin 3) ℝ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Qᵀ * Q = 1) : symSq (P * Q) = symSq P * symSq Q := by
  ext a c
  have h1 : (Q * symBasis c * Qᵀ)ᵀ = Q * symBasis c * Qᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, symBasis_transpose, Matrix.mul_assoc]
  have h2 : (Q * symBasis c * Qᵀ).trace = 0 := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul, trace_symBasis]
  rw [Matrix.mul_apply, symSq_apply, transpose_mul]
  have h3 : P * Q * symBasis c * (Qᵀ * Pᵀ) = P * (Q * symBasis c * Qᵀ) * Pᵀ := by
    simp only [Matrix.mul_assoc]
  rw [h3]
  conv_lhs => rw [← sum_trace_smul_symBasis h1 h2]
  simp only [Finset.mul_sum, Finset.sum_mul, trace_sum, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, smul_eq_mul, symSq_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- The transposed matrix acts by the transposed map. -/
theorem symSq_transpose (Q : Matrix (Fin 3) (Fin 3) ℝ) : (symSq Q)ᵀ = symSq Qᵀ := by
  ext a c
  rw [transpose_apply, symSq_apply, symSq_apply, transpose_transpose]
  calc (symBasis c * (Q * symBasis a * Qᵀ)).trace
      = (symBasis c * Q * (symBasis a * Qᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = (symBasis a * Qᵀ * (symBasis c * Q)).trace := trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-! ### The traces -/

/-- The trace of the square of a rotation. -/
theorem trace_mul_self {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    (Q * Q).trace = Q.trace ^ 2 - 2 * Q.trace := by
  obtain ⟨h1, h2⟩ := mem_specialOrthogonalGroup_iff_transpose.1 hQ
  have h3 : Q.adjugate = Qᵀ := by
    calc Q.adjugate = Qᵀ * Q * Q.adjugate := by rw [h1, Matrix.one_mul]
      _ = Qᵀ := by rw [Matrix.mul_assoc, mul_adjugate, h2, one_smul, Matrix.mul_one]
  have h4 : Q 1 1 * Q 2 2 - Q 1 2 * Q 2 1 + (Q 0 0 * Q 2 2 - Q 0 2 * Q 2 0) +
      (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) = Q 0 0 + Q 1 1 + Q 2 2 := by
    have h5 := congrArg trace h3
    rw [trace_transpose, adjugate_fin_three] at h5
    simpa [trace, Fin.sum_univ_three] using h5
  simp only [trace, Fin.sum_univ_three, diag_apply, Matrix.mul_apply]
  linear_combination -2 * h4

/-- The character of the representation: `t² - t - 1`, if `t` is the trace of the rotation. -/
theorem trace_symSq {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    (symSq Q).trace = Q.trace ^ 2 - Q.trace - 1 := by
  have h1 : (symSq Q).trace = ((∑ a, symBasis a * Q * symBasis a) * Qᵀ).trace := by
    rw [Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [diag_apply, symSq_apply]
    simp only [Matrix.mul_assoc]
  have h2 : (Qᵀ * Qᵀ).trace = Q.trace ^ 2 - 2 * Q.trace := by
    rw [← transpose_mul, trace_transpose, trace_mul_self hQ]
  rw [h1, sum_symBasis_mul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, trace_smul, trace_add, trace_smul, h2,
    mul_transpose_of_mem hQ, trace_transpose, trace_one, Fintype.card_fin]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- An orthogonal matrix acts by an orthogonal map. -/
theorem symSq_orthogonal {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) :
    (symSq Q)ᵀ * symSq Q = 1 := by
  rw [symSq_transpose, ← symSq_mul _ hQ, hQ, symSq_one]

/-! ### The homomorphism `SO(3) → SO(5)` -/

/-- `tr (B Q C Qᵀ)` is continuous in `Q`. -/
theorem continuous_trace_mul {n : Type*} [Fintype n] (B C : Matrix n n ℝ) :
    Continuous fun Q : Matrix n n ℝ => (B * (Q * C * Qᵀ)).trace :=
  Continuous.matrix_trace (continuous_const.matrix_mul
    ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_transpose))

/-- `symSq` is continuous. -/
theorem continuous_symSq : Continuous symSq :=
  continuous_matrix fun a c => continuous_trace_mul (symBasis a) (symBasis c)

/-- The determinant is `1`, because `SO(3)` is connected. -/
theorem det_symSq {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) : (symSq Q).det = 1 := by
  have h1 : IsPreconnected (specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) :=
    isPathConnected_specialOrthogonalGroup.isConnected.isPreconnected
  have h2 : ∀ Q ∈ specialOrthogonalGroup (Fin 3) ℝ, (symSq Q).det ^ 2 = 1 := fun Q hQ => by
    have h3 := congrArg det (symSq_orthogonal (mem_specialOrthogonalGroup_iff_transpose.1 hQ).1)
    rwa [det_mul, det_transpose, det_one, ← sq] at h3
  have h3 : Continuous fun Q : Matrix (Fin 3) (Fin 3) ℝ => (symSq Q).det :=
    Continuous.matrix_det continuous_symSq
  have h4 := (h1.image _ h3.continuousOn).ordConnected
  by_contra h
  have h5 : (symSq Q).det = -1 := (sq_eq_one_iff.1 (h2 Q hQ)).resolve_left h
  have h6 : (0 : ℝ) ∈ (fun Q : Matrix (Fin 3) (Fin 3) ℝ => (symSq Q).det) ''
      (specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
    refine h4.out ⟨Q, hQ, h5⟩ ⟨1, one_mem _, (congrArg det symSq_one).trans det_one⟩
      ⟨by norm_num, by norm_num⟩
  obtain ⟨P, hP, h7⟩ := h6
  have h8 := h2 P hP
  change (symSq P).det = 0 at h7
  rw [h7] at h8
  norm_num at h8

/-- **The representation of `SO(3)` on the trace-free symmetric `3 × 3` matrices**, as a
homomorphism to `SO(5)`: in the orthonormal basis `symBasis`, `Q` acts by `M ↦ Q M Qᵀ`. -/
def symSqHom : specialOrthogonalGroup (Fin 3) ℝ →* specialOrthogonalGroup (Fin 5) ℝ where
  toFun Q := ⟨symSq Q.1, mem_specialOrthogonalGroup_iff_transpose.2
    ⟨symSq_orthogonal (mem_specialOrthogonalGroup_iff_transpose.1 Q.2).1, det_symSq Q.2⟩⟩
  map_one' := Subtype.ext symSq_one
  map_mul' _ Q := Subtype.ext
    (symSq_mul _ (mem_specialOrthogonalGroup_iff_transpose.1 Q.2).1)

/-- The matrix of `symSqHom Q`. -/
theorem coe_symSqHom (Q : specialOrthogonalGroup (Fin 3) ℝ) :
    (symSqHom Q : Matrix (Fin 5) (Fin 5) ℝ) = symSq Q := rfl

/-- The coordinates of `Q M Qᵀ` are given by the matrix `symSqHom Q`. -/
theorem sum_symSqHom_smul (Q : specialOrthogonalGroup (Fin 3) ℝ) (v : Fin 5 → ℝ) :
    ∑ a, ((symSqHom Q : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ v) a • symBasis a =
      (Q : Matrix (Fin 3) (Fin 3) ℝ) * (∑ c, v c • symBasis c) *
        (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  have hQ := (mem_specialOrthogonalGroup_iff_transpose.1 Q.2).1
  set M : Matrix (Fin 3) (Fin 3) ℝ := ∑ c, v c • symBasis c with hM
  have h1 : Mᵀ = M := by simp only [hM, transpose_sum, transpose_smul, symBasis_transpose]
  have h2 : M.trace = 0 := by simp only [hM, trace_sum, trace_smul, trace_symBasis, smul_zero,
    Finset.sum_const_zero]
  rw [← sum_trace_smul_symBasis (M := (Q : Matrix (Fin 3) (Fin 3) ℝ) * M *
    (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)
    (by rw [transpose_mul, transpose_mul, transpose_transpose, h1, Matrix.mul_assoc])
    (by rw [trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul, h2])]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp only [hM, Finset.mul_sum, Finset.sum_mul, trace_sum, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, smul_eq_mul, mulVec, dotProduct, coe_symSqHom, symSq_apply]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-! ### The distance -/

open scoped Matrix.Norms.Frobenius

/-- `SO(n)` contains the transposed matrices of its elements. -/
theorem transpose_mem_specialOrthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ specialOrthogonalGroup n ℝ) :
    Qᵀ ∈ specialOrthogonalGroup n ℝ := by
  rw [← fixing_empty] at hQ ⊢
  exact transpose_mem_fixing hQ

/-- `|Q - 1|² = 2 (n - tr Q)` for an orthogonal matrix. -/
theorem norm_sub_one_sq {n : Type*} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Qᵀ * Q = 1) : ‖Q - 1‖ ^ 2 = 2 * (Fintype.card n - Q.trace) := by
  rw [norm_sq_eq_trace, transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, hQ,
    Matrix.mul_one, Matrix.one_mul, trace_sub, trace_sub, trace_sub, trace_transpose, trace_one]
  ring

/-- **The distance in the representation**: `|ρ(Q) - 1|² = (2 + tr Q) |Q - 1|²`. -/
theorem norm_symSq_sub_one_sq {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ‖symSq Q - 1‖ ^ 2 = (2 + Q.trace) * ‖Q - 1‖ ^ 2 := by
  have h1 := (mem_specialOrthogonalGroup_iff_transpose.1 hQ).1
  rw [norm_sub_one_sq (symSq_orthogonal h1), norm_sub_one_sq h1, trace_symSq hQ, Fintype.card_fin,
    Fintype.card_fin]
  push_cast
  ring

/-- The trace of a rotation is at most `3` and at least `-1`. -/
theorem trace_mem_Icc {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) : Q.trace ∈ Icc (-1 : ℝ) 3 := by
  have h1 := (mem_specialOrthogonalGroup_iff_transpose.1 hQ).1
  have h2 := norm_sub_one_sq h1
  have h3 : ‖Q * Q - 1‖ ^ 2 = 2 * (3 - (Q * Q).trace) := by
    have h4 := norm_sub_one_sq (Q := Q * Q) (by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ Q Q, h1, Matrix.one_mul, h1])
    rw [h4, Fintype.card_fin]
    norm_num
  rw [trace_mul_self hQ] at h3
  rw [Fintype.card_fin] at h2
  push_cast at h2
  have h4 := sq_nonneg ‖Q - 1‖
  have h5 := sq_nonneg ‖Q * Q - 1‖
  constructor
  · by_contra h
    push Not at h
    nlinarith
  · linarith

/-- The distance in the representation: `|ρ(P) - ρ(Q)|² = (2 + tr Qᵀ P) |P - Q|²`. -/
theorem norm_symSq_sub {P Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P ∈ specialOrthogonalGroup (Fin 3) ℝ) (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ‖symSq P - symSq Q‖ ^ 2 = (2 + (Qᵀ * P).trace) * ‖P - Q‖ ^ 2 := by
  have hQ1 := (mem_specialOrthogonalGroup_iff_transpose.1 hQ).1
  have hP1 := (mem_specialOrthogonalGroup_iff_transpose.1 hP).1
  have hQ2 := mul_transpose_of_mem hQ
  have h1 : P - Q = Q * (Qᵀ * P - 1) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hQ2, Matrix.one_mul, Matrix.mul_one]
  have h2 : symSq P - symSq Q = symSq Q * (symSq (Qᵀ * P) - 1) := by
    rw [Matrix.mul_sub, symSq_mul _ hP1, ← Matrix.mul_assoc, ← symSq_mul _ (by
      rwa [transpose_transpose]), hQ2, symSq_one, Matrix.one_mul, Matrix.mul_one]
  have h3 : Qᵀ * P ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    mul_mem (transpose_mem_specialOrthogonalGroup hQ) hP
  rw [h2, norm_mul_left_of_orthogonal (symSq_orthogonal hQ1), norm_symSq_sub_one_sq h3, h1,
    norm_mul_left_of_orthogonal hQ1]

/-- The representation does not decrease the distances. -/
theorem norm_sub_le_norm_symSq_sub {P Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P ∈ specialOrthogonalGroup (Fin 3) ℝ) (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ‖P - Q‖ ≤ ‖symSq P - symSq Q‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_symSq_sub hP hQ]
  have h1 := (trace_mem_Icc (mul_mem (transpose_mem_specialOrthogonalGroup hQ) hP)).1
  nlinarith [sq_nonneg ‖P - Q‖]

/-- Different rotations act differently. -/
theorem symSq_injOn : InjOn symSq (specialOrthogonalGroup (Fin 3) ℝ) := fun P hP Q hQ h => by
  have h1 := norm_sub_le_norm_symSq_sub hP hQ
  rw [h, sub_self, norm_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-! ### The derivative of the representation -/

-- the topology of the matrices is here that of the Frobenius norm
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

/-- The derivative of the representation `symSq` at `1`. -/
def symSqDeriv (X : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  of fun a c => (symBasis a * (X * symBasis c + symBasis c * Xᵀ)).trace

/-- The entries of the derivative. -/
theorem symSqDeriv_apply (X : Matrix (Fin 3) (Fin 3) ℝ) (a c : Fin 5) :
    symSqDeriv X a c = (symBasis a * (X * symBasis c + symBasis c * Xᵀ)).trace := rfl

/-- `symSqDeriv X` is the derivative of `symSq (exp (t X))` at `t = 0`. -/
theorem hasDerivAt_symSq_exp (X : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => symSq (exp (t • X))) (symSqDeriv X) 0 := by
  have : CompleteSpace (Matrix (Fin 3) (Fin 3) ℝ) := FiniteDimensional.completeSpace ℝ _
  have h1 : HasDerivAt (fun t : ℝ => (exp (t • X) : Matrix (Fin 3) (Fin 3) ℝ)) X 0 := by
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
    rwa [zero_smul, exp_zero, Matrix.one_mul] at h2
  let Tr : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toContinuousLinearMap (transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap
  have h3 : HasDerivAt (fun t : ℝ => (exp (t • X) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) Xᵀ 0 :=
    Tr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  let E : Fin 5 → Fin 5 → (ℝ →L[ℝ] Matrix (Fin 5) (Fin 5) ℝ) := fun a c =>
    LinearMap.toContinuousLinearMap (singleLinearMap ℝ a c)
  let L : Fin 5 → (Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ) := fun a => LinearMap.toContinuousLinearMap
    ((traceLinearMap (Fin 3) ℝ ℝ).comp (LinearMap.mulLeft ℝ (symBasis a)))
  have h4 : ∀ a c, HasDerivAt (fun t : ℝ => E a c (symSq (exp (t • X)) a c))
      (E a c (symSqDeriv X a c)) 0 := fun a c => by
    have h5 := (h1.mul_const (symBasis c)).mul h3
    have h6 := ((E a c).comp (L a)).hasFDerivAt.comp_hasDerivAt 0 h5
    have h7 : (exp ((0 : ℝ) • X) : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by rw [zero_smul, exp_zero]
    rw [h7, transpose_one, Matrix.mul_one, Matrix.one_mul] at h6
    exact h6
  have h7 := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun c _ => h4 a c
  convert h7 using 1
  · funext t
    exact matrix_eq_sum_single _
  · exact matrix_eq_sum_single _

/-- The representation of an exponential is the exponential of the derivative. -/
theorem symSq_exp {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : Xᵀ = -X) :
    symSq (exp X) = exp (symSqDeriv X) := by
  have : CompleteSpace (Matrix (Fin 5) (Fin 5) ℝ) := FiniteDimensional.completeSpace ℝ _
  have : CompleteSpace (Matrix (Fin 3) (Fin 3) ℝ) := FiniteDimensional.completeSpace ℝ _
  have hs : ∀ t : ℝ, (t • X)ᵀ = -(t • X) := fun t => by rw [transpose_smul, hX, smul_neg]
  have h1 := eq_exp_smul_of_hasDerivAt (f := fun t : ℝ => symSq (exp (t • X))) (by
    have h2 : (exp ((0 : ℝ) • X) : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by rw [zero_smul, exp_zero]
    rw [h2, symSq_one]) (fun s t => by
    have h2 : (exp ((s + t) • X) : Matrix (Fin 3) (Fin 3) ℝ) = exp (s • X) * exp (t • X) := by
      rw [add_smul]
      exact NormedSpace.exp_add_of_commute (((Commute.refl X).smul_left s).smul_right t)
    rw [h2]
    exact symSq_mul _ (mem_specialOrthogonalGroup_iff_transpose.1
      (exp_mem_specialOrthogonalGroup (hs t))).1) (hasDerivAt_symSq_exp X) 1
  simpa using h1

/-! ### The exponential chart of `SO(3)` -/

/-- The skew `3 × 3` matrices. The factor `1 / √2` makes the map an isometry for the Frobenius
norm. -/
def skewThree : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun y := (√2)⁻¹ • !![0, -y 2, y 1; y 2, 0, -y 0; -y 1, y 0, 0]
  map_add' z w := by
    rw [← smul_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c z := by
    rw [RingHom.id_apply, smul_comm]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  norm_map' y := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖(√2)⁻¹ • !![0, -y 2, y 1; y 2, 0, -y 0; -y 1, y 0, 0]‖ ^ 2 = _
    rw [norm_smul, mul_pow, norm_sq_eq_sum, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt zero_le_two]
    simp [Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
    ring

/-- The value of `skewThree`. -/
theorem skewThree_apply (y : EuclideanSpace ℝ (Fin 3)) :
    skewThree y = (√2)⁻¹ • !![0, -y 2, y 1; y 2, 0, -y 0; -y 1, y 0, 0] := rfl

/-- The matrices `skewThree y` are skew. -/
theorem skewThree_transpose (y : EuclideanSpace ℝ (Fin 3)) :
    (skewThree y)ᵀ = -skewThree y := by
  rw [skewThree_apply, transpose_smul, ← smul_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every skew `3 × 3` matrix is a `skewThree y`. -/
theorem exists_skewThree_eq {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : Wᵀ = -W) :
    ∃ y, skewThree y = W := by
  have h1 : ∀ i j, W i j = -W j i := fun i j => congrFun (congrFun hW j) i
  have h2 : ∀ i, W i i = 0 := fun i => by linarith [h1 i i]
  refine ⟨WithLp.toLp 2 ![√2 * W 2 1, √2 * W 0 2, √2 * W 1 0], ?_⟩
  rw [skewThree_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h2]
  · exact (h1 0 1).symm
  · exact (h1 1 2).symm
  · exact (h1 2 0).symm

/-- The exponential chart of `SO(3)`. -/
theorem isExpChart_so3 : IsExpChart (fixing (∅ : Set (Fin 3))) skewThree :=
  isExpChart_fixing fun W => ⟨by
    rintro ⟨z, rfl⟩
    exact ⟨skewThree_transpose z, fun i hi => hi.elim⟩, fun h => exists_skewThree_eq h.1⟩

/-! ### The Lie algebra of the image -/

/-- The derivative is additive. -/
theorem symSqDeriv_add (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    symSqDeriv (X + Y) = symSqDeriv X + symSqDeriv Y := by
  ext a c
  rw [Matrix.add_apply]
  simp only [symSqDeriv_apply, ← trace_add, ← Matrix.mul_add]
  congr 2
  rw [transpose_add]
  noncomm_ring

/-- The derivative is homogeneous. -/
theorem symSqDeriv_smul (r : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    symSqDeriv (r • X) = r • symSqDeriv X := by
  ext a c
  rw [Matrix.smul_apply]
  simp only [symSqDeriv_apply, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
    trace_smul]

/-- The derivative at a skew matrix is skew. -/
theorem symSqDeriv_transpose {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : Xᵀ = -X) :
    (symSqDeriv X)ᵀ = -symSqDeriv X := by
  ext a c
  rw [transpose_apply, Matrix.neg_apply, symSqDeriv_apply, symSqDeriv_apply, hX]
  simp only [Matrix.mul_add, Matrix.mul_neg, trace_add, trace_neg]
  have h1 : ∀ a c, (symBasis a * (symBasis c * X)).trace = (symBasis c * (X * symBasis a)).trace :=
    fun a c => by rw [trace_mul_comm, Matrix.mul_assoc]
  rw [h1 c a, h1 a c]
  ring

/-- The entries of the derivative by the integral matrices. -/
theorem symSqDeriv_eq (X : Matrix (Fin 3) (Fin 3) ℝ) (a c : Fin 5) :
    symSqDeriv X a c = (√(symNorm a))⁻¹ * (√(symNorm c))⁻¹ *
      (symBasisInt a * (X * symBasisInt c + symBasisInt c * Xᵀ)).trace := by
  rw [symSqDeriv_apply, symBasis, symBasis, Matrix.mul_smul X, Matrix.smul_mul _ _ Xᵀ,
    ← smul_add, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The derivative of the representation multiplies the norms of the skew matrices by `√5`. -/
theorem norm_symSqDeriv_sq {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : Xᵀ = -X) :
    ‖symSqDeriv X‖ ^ 2 = 5 * ‖X‖ ^ 2 := by
  have h1 : ∀ i j, X i j = -X j i := fun i j => congrFun (congrFun hX j) i
  have h2 : ∀ i, X i i = 0 := fun i => by linarith [h1 i i]
  rw [norm_sq_eq_sum, norm_sq_eq_sum]
  simp only [symSqDeriv_eq, mul_pow, inv_pow, Real.sq_sqrt (symNorm_pos _).le]
  simp only [Fin.sum_univ_five, Fin.sum_univ_three, trace, diag_apply, Matrix.mul_apply,
    Matrix.add_apply, transpose_apply, h2, h1 1 0, h1 2 0, h1 2 1]
  simp [symNorm, symBasisInt]
  ring

/-- The norm of the derivative in the coordinates of `SO(3)`. -/
theorem norm_symSqDeriv_skewThree (y : EuclideanSpace ℝ (Fin 3)) :
    ‖symSqDeriv (skewThree y)‖ = √5 * ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_symSqDeriv_sq (skewThree_transpose y), mul_pow, Real.sq_sqrt (by norm_num),
    skewThree.norm_map]

/-- The Lie algebra of the image of `SO(3)`, with a linear isometry from `ℝ³`. -/
def symSqChart : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] Matrix (Fin 5) (Fin 5) ℝ where
  toFun y := (√5)⁻¹ • symSqDeriv (skewThree y)
  map_add' x y := by rw [map_add, symSqDeriv_add, smul_add]
  map_smul' c x := by rw [map_smul, symSqDeriv_smul, RingHom.id_apply, smul_comm]
  norm_map' y := by
    change ‖(√5)⁻¹ • symSqDeriv (skewThree y)‖ = ‖y‖
    rw [norm_smul, norm_symSqDeriv_skewThree, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg 5),
      inv_mul_cancel_left₀ (by positivity)]

/-- `symSqChart y` is the derivative at a skew matrix. -/
theorem symSqChart_apply (y : EuclideanSpace ℝ (Fin 3)) :
    symSqChart y = symSqDeriv (skewThree ((√5)⁻¹ • y)) := by
  rw [map_smul, symSqDeriv_smul]
  rfl

/-! ### The image of `SO(3)` in `SO(5)` -/

/-- **The irreducible subgroup `SO(3)` of `SO(5)`**: the image of `symSqHom`. -/
def irreducibleSO3 : Submonoid (Matrix (Fin 5) (Fin 5) ℝ) where
  carrier := symSq '' specialOrthogonalGroup (Fin 3) ℝ
  one_mem' := ⟨1, one_mem _, symSq_one⟩
  mul_mem' := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨P * Q, mul_mem hP hQ, symSq_mul P (mem_specialOrthogonalGroup_iff_transpose.1 hQ).1⟩

/-- The elements of the image. -/
theorem mem_irreducibleSO3 {g : Matrix (Fin 5) (Fin 5) ℝ} :
    g ∈ irreducibleSO3 ↔ ∃ Q ∈ specialOrthogonalGroup (Fin 3) ℝ, symSq Q = g := Iff.rfl

/-- The image is contained in `SO(5)`. -/
theorem irreducibleSO3_le : irreducibleSO3 ≤ fixing (∅ : Set (Fin 5)) := by
  rintro _ ⟨Q, hQ, rfl⟩
  rw [fixing_empty]
  exact (symSqHom ⟨Q, hQ⟩).2

/-- The exponential chart of the image. -/
theorem isExpChart_symSqChart : IsExpChart irreducibleSO3 symSqChart where
  exp_mem y := by
    rw [symSqChart_apply, ← symSq_exp (skewThree_transpose _)]
    exact ⟨_, exp_mem_specialOrthogonalGroup (skewThree_transpose _), rfl⟩
  image_mem s hs := by
    have h1 : {y : EuclideanSpace ℝ (Fin 3) | √5 • y ∈ s} ∈ 𝓝 0 := by
      have h2 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) => √5 • y) 0 := by fun_prop
      refine h2.preimage_mem_nhds ?_
      rwa [smul_zero]
    have h2 := isExpChart_so3.image_mem _ h1
    rw [mem_nhdsWithin_iff] at h2 ⊢
    obtain ⟨ε, hε, h2⟩ := h2
    refine ⟨ε, hε, ?_⟩
    rintro _ ⟨hg, Q, hQ, rfl⟩
    have h3 : Q ∈ ball (1 : Matrix (Fin 3) (Fin 3) ℝ) ε := by
      rw [mem_ball_iff_norm] at hg ⊢
      have h4 := norm_sub_le_norm_symSq_sub hQ (one_mem _)
      rw [symSq_one] at h4
      exact h4.trans_lt hg
    obtain ⟨y, hy, h4⟩ := h2 ⟨h3, by rwa [fixing_empty]⟩
    refine ⟨√5 • y, hy, ?_⟩
    change exp (symSqChart (√5 • y)) = symSq Q
    rw [symSqChart_apply, inv_smul_smul₀ (by positivity), ← symSq_exp (skewThree_transpose _)]
    exact congrArg symSq h4

end Matrix
