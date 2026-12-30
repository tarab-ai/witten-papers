/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.Sl2Trace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Real orthogonal representations of `su(2)`

Let `A 0`, `A 1`, `A 2` be skew maps of a Euclidean space `E` with `[A (c + 1), A (c + 2)] = 2 A c`:
an orthogonal representation of `su(2)`. In the complexification `ℂ ⊗ E` the operator
`e = A 0 + i A 1` raises the weights of `i A 2`. Its kernel contains one line of each irreducible
summand. So its dimension is a trace over the real space `E`:

`dim ker (A 0 + i A 1) = tr (1 - ∑ a, (A a)²) ^ (-1/2)`.

## Main statements

* `finrank_ker_baseChange_add_I_smul_eq_sum`: this formula, for an orthonormal basis of eigenvectors
  of `-∑ a, (A a)²`.
* `finrank_ker_le_finrank_ker_baseChange`: `dim ker (A 2) ≤ dim ker (A 0 + i A 1)`.
-/

open Module Finset
open scoped InnerProductSpace TensorProduct Matrix

/-- The dimension of the kernel does not change under the extension of the scalars. -/
theorem LinearMap.finrank_ker_baseChange {K L V W : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    finrank L (LinearMap.ker (f.baseChange L)) = finrank K (LinearMap.ker f) := by
  have h : LinearMap.ker (f.baseChange L) =
      LinearMap.range ((LinearMap.ker f).subtype.baseChange L) := 
    Module.Flat.ker_lTensor_eq (R := K) (S := L) (M := L) f
  have h1 : Function.Injective ((LinearMap.ker f).subtype.baseChange L) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := L) _ (LinearMap.ker f).injective_subtype
  rw [h, LinearMap.finrank_range_of_inj h1, finrank_baseChange]

/-- Two maps with the same matrix in two bases have kernels of the same dimension. -/
theorem LinearMap.finrank_ker_eq_of_toMatrix_eq {K V W ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (b : Basis ι K V)
    (b' : Basis ι K W) {f : End K V} {g : End K W}
    (h : LinearMap.toMatrix b b f = LinearMap.toMatrix b' b' g) :
    finrank K (LinearMap.ker f) = finrank K (LinearMap.ker g) := by
  have := b.finiteDimensional_of_finite
  have := b'.finiteDimensional_of_finite
  have h1 := f.finrank_range_add_finrank_ker
  have h2 := g.finrank_range_add_finrank_ker
  have h3 := Matrix.rank_eq_finrank_range_toLin (LinearMap.toMatrix b b f) b b
  have h4 := Matrix.rank_eq_finrank_range_toLin (LinearMap.toMatrix b' b' g) b' b'
  rw [Matrix.toLin_toMatrix] at h3 h4
  rw [finrank_eq_card_basis b] at h1
  rw [finrank_eq_card_basis b'] at h2
  rw [h] at h3
  omega

/-! ### The matrices -/

section matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real matrix as a map of `ℂⁿ`. -/
private noncomputable def cplx : Matrix ι ι ℝ →ₐ[ℝ] End ℂ (EuclideanSpace ℂ ι) :=
  ((Matrix.toLinAlgEquiv (EuclideanSpace.basisFun ι ℂ).toBasis).toAlgHom.restrictScalars ℝ).comp
    (Algebra.ofId ℝ ℂ).mapMatrix

private theorem cplx_apply (N : Matrix ι ι ℝ) : cplx N =
    Matrix.toLinAlgEquiv (EuclideanSpace.basisFun ι ℂ).toBasis (N.map (algebraMap ℝ ℂ)) := rfl

/-- The raising operator `(M₀ + i M₁) / 2`. -/
private noncomputable def raising (M : Fin 3 → Matrix ι ι ℝ) : End ℂ (EuclideanSpace ℂ ι) :=
  (1 / 2 : ℂ) • (cplx (M 0) + Complex.I • cplx (M 1))

/-- The matrices of an orthogonal representation of `su(2)` give a unitary representation of `sl₂`
on `ℂⁿ`, with `h = i M₂` and `e = (M₀ + i M₁) / 2`. Its Casimir operator is `-∑ a, (M a)²`. -/
private theorem exists_sl2Relations {M : Fin 3 → Matrix ι ι ℝ} (hM : ∀ c, (M c)ᵀ = -M c)
    (hbr : ∀ c, M (c + 1) * M (c + 2) - M (c + 2) * M (c + 1) = (2 : ℝ) • M c) :
    ∃ f : End ℂ (EuclideanSpace ℂ ι), Sl2Relations (Complex.I • cplx (M 2)) (raising M) f ∧
      (∀ x y, ⟪raising M x, y⟫_ℂ = ⟪x, f y⟫_ℂ) ∧
      Sl2Relations.casimir (Complex.I • cplx (M 2)) (raising M) f = cplx (-∑ a, M a * M a) := by
  have hin (c : Fin 3) (x y : EuclideanSpace ℂ ι) : ⟪cplx (M c) x, y⟫_ℂ = -⟪x, cplx (M c) y⟫_ℂ := by
    have h1 : cplx (M c) = Matrix.toEuclideanLin ((M c).map (algebraMap ℝ ℂ)) := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      rfl
    have h2 : ((M c).map (algebraMap ℝ ℂ))ᴴ = -(M c).map (algebraMap ℝ ℂ) := by
      ext i j
      have h3 := congrFun (congrFun (hM c) i) j
      rw [Matrix.transpose_apply, Matrix.neg_apply] at h3
      simp [Matrix.conjTranspose_apply, h3]
    rw [h1, ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, h2,
      map_neg, LinearMap.neg_apply, inner_neg_right]
  have hb (c : Fin 3) : cplx (M (c + 1)) * cplx (M (c + 2)) - cplx (M (c + 2)) * cplx (M (c + 1)) =
      (2 : ℂ) • cplx (M c) := by
    rw [← map_mul, ← map_mul, ← map_sub, hbr, map_smul]
    ext x : 1
    exact (Complex.coe_smul 2 (cplx (M c) x)).symm
  have h0 := hb 2
  have h1 := hb 0
  have h2 := hb 1
  simp only [zero_add, Fin.isValue, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl] at h0 h1 h2
  rw [raising]
  refine ⟨-(1 / 2 : ℂ) • (cplx (M 0) - Complex.I • cplx (M 1)), ⟨?_, ?_, ?_⟩, fun x y => ?_, ?_⟩
  · calc _ = (Complex.I / 2) • (cplx (M 0) * cplx (M 1) - cplx (M 1) * cplx (M 0)) := by
          simp only [mul_add, mul_sub, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
            smul_sub, smul_smul]
          module
      _ = _ := by
          rw [h0]
          module
  · calc _ = (Complex.I / 2) • (cplx (M 2) * cplx (M 0) - cplx (M 0) * cplx (M 2)) +
            (Complex.I * Complex.I / 2) • (cplx (M 2) * cplx (M 1) - cplx (M 1) * cplx (M 2)) := by
          simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
          module
      _ = _ := by
          rw [h2, ← neg_sub (cplx (M 1) * cplx (M 2)), h1, Complex.I_mul_I]
          module
  · calc _ = -(Complex.I / 2) • (cplx (M 2) * cplx (M 0) - cplx (M 0) * cplx (M 2)) +
            (Complex.I * Complex.I / 2) • (cplx (M 2) * cplx (M 1) - cplx (M 1) * cplx (M 2)) := by
          simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
          module
      _ = _ := by
          rw [h2, ← neg_sub (cplx (M 1) * cplx (M 2)), h1, Complex.I_mul_I]
          module
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, inner_smul_left,
      inner_smul_right, inner_add_left, inner_sub_right, hin]
    simp only [Complex.conj_I, map_div₀, map_one, Complex.conj_ofNat]
    ring
  · rw [Sl2Relations.casimir, Fin.sum_univ_three]
    simp only [map_neg, map_add, map_mul]
    simp only [mul_add, mul_sub, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_sub, smul_smul]
    match_scalars <;> ring_nf <;> simp only [Complex.I_sq]

end matrices

/-! ### The kernel of the raising operator -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Fin 3 → E →ₗ[ℝ] E}

/-- The dimensions of the kernels, computed with matrices. -/
private theorem finrank_ker_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) :
    finrank ℂ (LinearMap.ker ((A 0).baseChange ℂ + Complex.I • (A 1).baseChange ℂ)) =
      finrank ℂ (LinearMap.ker (raising fun a => LinearMap.toMatrix b.toBasis b.toBasis (A a))) ∧
    finrank ℝ (LinearMap.ker (A 2)) = finrank ℂ (LinearMap.ker
      (Complex.I • cplx (LinearMap.toMatrix b.toBasis b.toBasis (A 2)))) := by
  have hm (N : Matrix ι ι ℝ) : LinearMap.toMatrix (EuclideanSpace.basisFun ι ℂ).toBasis
      (EuclideanSpace.basisFun ι ℂ).toBasis (cplx N) = N.map (algebraMap ℝ ℂ) :=
    LinearMap.toMatrix_toLin _ _ _
  have h1 (T : End ℂ (EuclideanSpace ℂ ι)) {c : ℂ} (hc : c ≠ 0) :
      LinearMap.ker (c • T) = LinearMap.ker T := LinearMap.ker_smul T c hc
  constructor
  · rw [raising, h1 _ (by norm_num)]
    refine LinearMap.finrank_ker_eq_of_toMatrix_eq (Algebra.TensorProduct.basis ℂ b.toBasis)
      (EuclideanSpace.basisFun ι ℂ).toBasis ?_
    rw [map_add, map_add, map_smul, map_smul, hm, hm, LinearMap.toMatrix_baseChange,
      LinearMap.toMatrix_baseChange]
  · rw [h1 _ Complex.I_ne_zero, ← LinearMap.finrank_ker_baseChange (L := ℂ)]
    refine LinearMap.finrank_ker_eq_of_toMatrix_eq (Algebra.TensorProduct.basis ℂ b.toBasis)
      (EuclideanSpace.basisFun ι ℂ).toBasis ?_
    rw [hm, LinearMap.toMatrix_baseChange]

private theorem transpose_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {T : E →ₗ[ℝ] E} (hT : ∀ x y, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ) :
    (LinearMap.toMatrix b.toBasis b.toBasis T)ᵀ = -LinearMap.toMatrix b.toBasis b.toBasis T := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
  rw [real_inner_comm, hT]

private theorem toMatrix_bracket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E)
    (hbr : ∀ c, A (c + 1) ∘ₗ A (c + 2) - A (c + 2) ∘ₗ A (c + 1) = (2 : ℝ) • A c) (c : Fin 3) :
    let M := fun a => LinearMap.toMatrix b.toBasis b.toBasis (A a)
    M (c + 1) * M (c + 2) - M (c + 2) * M (c + 1) = (2 : ℝ) • M c := by
  intro M
  simp only [M]
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, ← map_sub, hbr, map_smul]

/-- **The number of irreducible summands of an orthogonal representation of `su(2)`.** Let `A c` be
skew maps of a Euclidean space with `[A (c + 1), A (c + 2)] = 2 A c`, and `b` an orthonormal basis
of eigenvectors of `-∑ a, (A a)²` with the eigenvalues `c i`. Then the kernel of `A 0 + i A 1` in
the complexification has the dimension `∑ i, 1 / √(1 + c i)`. -/
theorem finrank_ker_baseChange_add_I_smul_eq_sum (hA : ∀ a x y, ⟪A a x, y⟫_ℝ = -⟪x, A a y⟫_ℝ)
    (hbr : ∀ c, A (c + 1) ∘ₗ A (c + 2) - A (c + 2) ∘ₗ A (c + 1) = (2 : ℝ) • A c) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) {c : ι → ℝ}
    (hb : ∀ i, -∑ a, A a (A a (b i)) = c i • b i) :
    (finrank ℂ (LinearMap.ker ((A 0).baseChange ℂ + Complex.I • (A 1).baseChange ℂ)) : ℝ) =
      ∑ i, 1 / √(1 + c i) := by
  classical
  obtain ⟨f, H, hef, hC⟩ := exists_sl2Relations (fun a => transpose_toMatrix b (hA a))
    (toMatrix_bracket b hbr)
  rw [(finrank_ker_eq b).1]
  refine H.finrank_ker_e_eq_sum hef (EuclideanSpace.basisFun ι ℂ).toBasis fun i => ?_
  have h1 : -∑ a, LinearMap.toMatrix b.toBasis b.toBasis (A a) *
      LinearMap.toMatrix b.toBasis b.toBasis (A a) = Matrix.diagonal c := by
    simp only [← LinearMap.toMatrix_comp]
    rw [← map_sum, ← map_neg]
    ext j i
    rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, Matrix.diagonal_apply]
    have h2 : (-∑ a, A a ∘ₗ A a) (b i) = c i • b i := by
      rw [← hb]
      simp
    rw [h2, map_smul, PiLp.smul_apply, b.repr_self]
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]
  rw [hC, h1, cplx_apply, Matrix.toLinAlgEquiv_self]
  rw [sum_eq_single i (fun j _ hj => by simp [Matrix.diagonal_apply_ne _ hj]) (by simp)]
  simp

/-- The kernel of `A 2` has at most the dimension of the kernel of `A 0 + i A 1`. -/
theorem finrank_ker_le_finrank_ker_baseChange [FiniteDimensional ℝ E]
    (hA : ∀ a x y, ⟪A a x, y⟫_ℝ = -⟪x, A a y⟫_ℝ)
    (hbr : ∀ c, A (c + 1) ∘ₗ A (c + 2) - A (c + 2) ∘ₗ A (c + 1) = (2 : ℝ) • A c) :
    finrank ℝ (LinearMap.ker (A 2)) ≤
      finrank ℂ (LinearMap.ker ((A 0).baseChange ℂ + Complex.I • (A 1).baseChange ℂ)) := by
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨f, H, hef, -⟩ := exists_sl2Relations (fun a => transpose_toMatrix b (hA a))
    (toMatrix_bracket b hbr)
  rw [(finrank_ker_eq b).1, (finrank_ker_eq b).2]
  exact H.finrank_ker_h_le hef

/-! ### Examples -/

/-- The trivial representation on `ℝⁿ` has `n` irreducible summands. -/
example (n : ℕ) : (finrank ℂ (LinearMap.ker ((0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _).baseChange ℂ +
    Complex.I • (0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).baseChange ℂ)) : ℝ) =
      n := by
  have h := finrank_ker_baseChange_add_I_smul_eq_sum
    (A := fun _ => (0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)) (by simp) (by simp)
    (EuclideanSpace.basisFun (Fin n) ℝ) (c := 0) (by simp)
  simpa using h

/-- The generators of the rotations of `ℝ³`, multiplied by `2`. -/
private def rotMatrix : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![0, 0, 0; 0, 0, -2; 0, 2, 0], !![0, 0, 2; 0, 0, 0; -2, 0, 0], !![0, -2, 0; 2, 0, 0; 0, 0, 0]]

private theorem rotMatrix_comp (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.toEuclideanLin M ∘ₗ Matrix.toEuclideanLin N = Matrix.toEuclideanLin (M * N) := by
  ext x : 1
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem rotMatrix_skew (a : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪Matrix.toEuclideanLin (rotMatrix a) x, y⟫_ℝ =
      -⟪x, Matrix.toEuclideanLin (rotMatrix a) y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← inner_neg_right, ← LinearMap.neg_apply, ← map_neg]
  congr 3
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [rotMatrix]

private theorem rotMatrix_bracket (c : Fin 3) :
    Matrix.toEuclideanLin (rotMatrix (c + 1)) ∘ₗ Matrix.toEuclideanLin (rotMatrix (c + 2)) -
      Matrix.toEuclideanLin (rotMatrix (c + 2)) ∘ₗ Matrix.toEuclideanLin (rotMatrix (c + 1)) =
        (2 : ℝ) • Matrix.toEuclideanLin (rotMatrix c) := by
  rw [rotMatrix_comp, rotMatrix_comp, ← map_sub, ← map_smul]
  congr 1
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;> simp [rotMatrix]

/-- The rotations of `ℝ³`, multiplied by `2`, are an irreducible representation: the eigenvalue of
`-∑ a, (A a)²` is `8`, and the kernel of `A 0 + i A 1` is a line, since `3 / √9 = 1`. -/
private theorem finrank_ker_rotMatrix :
    finrank ℂ (LinearMap.ker ((Matrix.toEuclideanLin (rotMatrix 0)).baseChange ℂ +
      Complex.I • (Matrix.toEuclideanLin (rotMatrix 1)).baseChange ℂ)) = 1 := by
  have h := finrank_ker_baseChange_add_I_smul_eq_sum
    (A := fun c => Matrix.toEuclideanLin (rotMatrix c)) rotMatrix_skew rotMatrix_bracket
    (EuclideanSpace.basisFun (Fin 3) ℝ) (c := fun _ => 8) (fun i => by
      simp only [← LinearMap.comp_apply, rotMatrix_comp]
      rw [← LinearMap.sum_apply, ← map_sum, ← LinearMap.neg_apply, ← map_neg]
      have h1 : -∑ a, rotMatrix a * rotMatrix a = (8 : ℝ) • 1 := by
        ext i j
        rw [Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp [rotMatrix] <;> norm_num
      rw [h1, map_smul]
      ext j
      simp)
  have h9 : √(1 + 8 : ℝ) = 3 := by
    rw [show (1 + 8 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h9] at h
  simp only [one_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h
  exact h

/-- **The axis of a rotation is a line**: by `finrank_ker_le_finrank_ker_baseChange` the kernel of
`A 2` has at most the dimension 1, and it contains the third basis vector. So here the two
dimensions are equal. -/
example : finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (rotMatrix 2))) = 1 := by
  refine le_antisymm ((finrank_ker_le_finrank_ker_baseChange
    (A := fun c => Matrix.toEuclideanLin (rotMatrix c)) rotMatrix_skew rotMatrix_bracket).trans_eq
      finrank_ker_rotMatrix) (Submodule.one_le_finrank_iff.2 fun h => ?_)
  have h1 : EuclideanSpace.single 2 1 ∈ LinearMap.ker (Matrix.toEuclideanLin (rotMatrix 2)) := by
    ext i
    fin_cases i <;> simp [rotMatrix, Matrix.toLpLin_apply]
  rw [h, Submodule.mem_bot] at h1
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h1
