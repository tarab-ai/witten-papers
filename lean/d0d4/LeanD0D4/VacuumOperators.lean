/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.Sl2Compact
import LeanD0D4.FewerVacuum

/-!
# Operators at a vacuum of the models with three and five matrices

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

A vacuum of the massive models is a homomorphism `ρ : su(2) → 𝔤`, given by three elements `q_c` with
`[q_1, q_2] = 2 q_3` and cyclic. This file contains the algebra of the operators that occur in the
quadratic model at a vacuum.

  * `IsVacuum`, `casimir`       the vacuum, and the operator `𝒞 = -∑ (ad q_c)²`
  * `spinOrbit`                 the operator `X = ∑ T γ_c ⊗ ad q_c`, with `(X + 1)² = 1 + 𝒞`
  * `orbitMap`                  the orbit directions `w ↦ (ad q_c w)_c`
  * `IsPolarPair`               the maps `Λ = (1 + 𝒞)^(1/2)` and `Λ⁻¹`; they exist
                                (`IsVacuum.exists_isPolarPair`)
  * `polar`, `VacModel.polar_sq`   the map `Λ + J (X + 1) Λ⁻¹` has the square `(X + 1 + J)²`
  * `quadPot`                   the derivative of the potential of the supercharge at the vacuum
  * `sliceForm`                 a symmetric form on the bosons that vanishes on the orbit
                                directions, with its trace (`VacModel.trace_sliceForm`)

Paper: papers/no-bound-states, Section 3 (Lemma 3.1).
-/

open Finset InnerProductSpace
open scoped Matrix
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

/-- **A vacuum**: a homomorphism `ρ : su(2) → 𝔤` in the form `[q_1, q_2] = 2 q_3` and cyclic. -/
def IsVacuum (C : MetricLie 𝔤) (q : Fin 3 → 𝔤) : Prop :=
  ∀ c, C.br (q (c + 1)) (q (c + 2)) = (2 : ℝ) • q c

/-- `𝒞 = -∑ c, (ad q_c)²` -/
noncomputable def casimir (C : MetricLie 𝔤) (q : Fin 3 → 𝔤) : 𝔤 →L[ℝ] 𝔤 :=
  -∑ c, C.ad (q c) ∘L C.ad (q c)

variable {C : MetricLie 𝔤} {q : Fin 3 → 𝔤}

theorem IsVacuum.ad_comp_sub (hq : IsVacuum C q) (c : Fin 3) :
    C.ad (q (c + 1)) ∘L C.ad (q (c + 2)) - C.ad (q (c + 2)) ∘L C.ad (q (c + 1)) =
      (2 : ℝ) • C.ad (q c) := by
  rw [← C.ad_smul, ← hq c]
  ext x
  exact (C.jacobi _ _ _).symm

private theorem fin3 : ∀ c : Fin 3, c + 1 + 2 = c ∧ c + 1 + 1 = c + 2 ∧ c + 2 + 1 = c ∧
    c + 2 + 2 = c + 1 ∧ c + 2 ≠ c + 1 := by decide

/-- `𝒞` commutes with `ad q_c`. -/
theorem IsVacuum.ad_comp_casimir (hq : IsVacuum C q) (c : Fin 3) :
    C.ad (q c) ∘L casimir C q = casimir C q ∘L C.ad (q c) := by
  have h1 := hq.ad_comp_sub c
  have h2 := hq.ad_comp_sub (c + 1)
  have h3 := hq.ad_comp_sub (c + 2)
  obtain ⟨e1, e2, e3, e4, -⟩ := fin3 c
  have h4 (f : Fin 3 → 𝔤 →L[ℝ] 𝔤) : ∑ a, f a = f c + f (c + 1) + f (c + 2) := by
    rw [Fin.sum_univ_three]
    fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceAdd] <;> abel
  rw [e1, e2] at h2
  rw [e3, e4] at h3
  rw [casimir, h4]
  generalize C.ad (q c) = x at *
  generalize C.ad (q (c + 1)) = y at *
  generalize C.ad (q (c + 2)) = z at *
  change x * -(x * x + y * y + z * z) = -(x * x + y * y + z * z) * x
  change y * z - z * y = _ at h1
  change z * x - x * z = _ at h2
  change x * y - y * x = _ at h3
  have h5 : z * x = x * z + (2 : ℝ) • y := by rw [← h2]; abel
  have h6 : x * y = y * x + (2 : ℝ) • z := by rw [← h3]; abel
  have h7 : x * (y * y) = y * y * x + (2 : ℝ) • (y * z) + (2 : ℝ) • (z * y) := by
    rw [← mul_assoc, h6, add_mul, mul_assoc, h6, mul_add, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have h8 : z * z * x = x * (z * z) + (2 : ℝ) • (y * z) + (2 : ℝ) • (z * y) := by
    rw [mul_assoc, h5, mul_add, ← mul_assoc, h5, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [mul_neg, neg_mul, mul_add, mul_add, add_mul, add_mul, h7, h8, mul_assoc x x x]
  abel

variable {d N : ℕ} {γ : Fin d → Matrix (Fin N) (Fin N) ℝ} {s : Fin d → ℝ}
  {T X M : Matrix (Fin N) (Fin N) ℝ} {W : Matrix (Fin d) (Fin d) ℝ} {u : Fin N → ℝ}

/-- `X = ∑ c, T γ_c ⊗ ad q_c`, the sum over the first three matrices. -/
noncomputable def spinOrbit (C : MetricLie 𝔤) (γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (T : Matrix (Fin N) (Fin N) ℝ) (h : 3 ≤ d) (q : Fin 3 → 𝔤) :
    Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤 :=
  ∑ c, tens (T * γ (Fin.castLE h c)) (C.ad (q c))

/-- A sum over all pairs of indices, ordered by the cyclic permutations. -/
theorem sum_pair_eq {A : Type*} [AddCommGroup A] (F : Fin 3 → Fin 3 → A) :
    ∑ c, ∑ c', F c c' = ∑ c, (F c c + (F (c + 1) (c + 2) + F (c + 2) (c + 1))) := by
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add]
  abel

theorem VacModel.castLE_ne (H : VacModel γ s T X M W u) {c c' : Fin 3} (h : c ≠ c') :
    Fin.castLE H.three_le c ≠ Fin.castLE H.three_le c' :=
  fun h' => h (Fin.castLE_injective _ h')

theorem VacModel.low_comm (H : VacModel γ s T X M W u) (c : Fin 3) :
    γ (Fin.castLE H.three_le c) * T = T * γ (Fin.castLE H.three_le c) := H.T_low _ c.2

/-- The product of `γ_c ⊗ ad q_c` with itself, applied to `P ⊗ 1`. -/
theorem VacModel.sum_pair (H : VacModel γ s T X M W u) (hq : IsVacuum C q) {κ : Type*} [Fintype κ]
    (P : Matrix (Fin N) κ ℝ) :
    ∑ c, ∑ c', tens (γ (Fin.castLE H.three_le c) * (γ (Fin.castLE H.three_le c') * P))
      (C.ad (q c) ∘L C.ad (q c')) = -tens P (casimir C q) +
        (2 : ℝ) • ∑ c, tens (T * (γ (Fin.castLE H.three_le c) * P)) (C.ad (q c)) := by
  rw [sum_pair_eq, casimir, map_neg, neg_neg, map_sum, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  congr 1
  · rw [← Matrix.mul_assoc, H.gamma.mul_self, Matrix.one_mul]
  · have h1 := H.prod c
    have h2 : γ (Fin.castLE H.three_le (c + 2)) * γ (Fin.castLE H.three_le (c + 1)) =
        -(T * γ (Fin.castLE H.three_le c)) := by
      rw [H.gamma.mul_comm_of_ne (H.castLE_ne (fin3 c).2.2.2.2), h1]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, h2, Matrix.neg_mul, map_neg,
      _root_.LinearMap.neg_apply, ← sub_eq_add_neg, ← map_sub, hq.ad_comp_sub, map_smul,
      Matrix.mul_assoc]

/-- `X (∑ c, γ_c P ⊗ ad q_c) = -T P ⊗ 𝒞 - 2 ∑ c, γ_c P ⊗ ad q_c`. -/
theorem VacModel.spinOrbit_comp (H : VacModel γ s T X M W u) (hq : IsVacuum C q) {κ : Type*}
    [Fintype κ] (P : Matrix (Fin N) κ ℝ) :
    spinOrbit C γ T H.three_le q ∘L
        ∑ c, tens (γ (Fin.castLE H.three_le c) * P) (C.ad (q c)) =
      -tens (T * P) (casimir C q) -
        (2 : ℝ) • ∑ c, tens (γ (Fin.castLE H.three_le c) * P) (C.ad (q c)) := by
  have h1 : spinOrbit C γ T H.three_le q ∘L
      ∑ c, tens (γ (Fin.castLE H.three_le c) * P) (C.ad (q c)) =
        tens T (ContinuousLinearMap.id ℝ 𝔤) ∘L ∑ c, ∑ c',
          tens (γ (Fin.castLE H.three_le c) * (γ (Fin.castLE H.three_le c') * P))
            (C.ad (q c) ∘L C.ad (q c')) := by
    rw [spinOrbit, ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
    refine sum_congr rfl fun c _ => ?_
    rw [ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.comp_finsetSum]
    refine sum_congr rfl fun c' _ => ?_
    rw [tens_comp, tens_comp, Matrix.mul_assoc, ContinuousLinearMap.id_comp]
  rw [h1, H.sum_pair hq, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_finsetSum, tens_comp,
    ContinuousLinearMap.id_comp]
  have h2 (c : Fin 3) : tens T (ContinuousLinearMap.id ℝ 𝔤) ∘L
      tens (T * (γ (Fin.castLE H.three_le c) * P)) (C.ad (q c)) =
        -tens (γ (Fin.castLE H.three_le c) * P) (C.ad (q c)) := by
    rw [tens_comp, ← Matrix.mul_assoc, H.T_mul_self, Matrix.neg_mul, Matrix.one_mul, map_neg,
      _root_.LinearMap.neg_apply, ContinuousLinearMap.id_comp]
  simp only [h2, sum_neg_distrib, smul_neg]
  rw [← sub_eq_add_neg]

/-- `(X + 1)² = 1 ⊗ (1 + 𝒞)` -/
theorem VacModel.spinOrbit_sq (H : VacModel γ s T X M W u) (hq : IsVacuum C q) :
    (1 + spinOrbit C γ T H.three_le q) * (1 + spinOrbit C γ T H.three_le q) =
      1 + tens 1 (casimir C q) := by
  have h1 := H.spinOrbit_comp hq T
  have h2 : ∑ c, tens (γ (Fin.castLE H.three_le c) * T) (C.ad (q c)) =
      spinOrbit C γ T H.three_le q := by
    rw [spinOrbit]
    exact sum_congr rfl fun c _ => by rw [H.low_comm]
  rw [h2, H.T_mul_self, map_neg, _root_.LinearMap.neg_apply, neg_neg] at h1
  change spinOrbit C γ T H.three_le q * spinOrbit C γ T H.three_le q = _ at h1
  rw [mul_add, mul_one, add_mul, one_mul, h1]
  module

/-! ### The matrices of the vectors `γ_i u` -/

/-- The matrix with the columns `γ_i u`. -/
def spinMat (γ : Fin d → Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) : Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of fun α K => (γ K *ᵥ u) α

/-- The vector `u` as a matrix with one column. -/
def colMat (u : Fin N → ℝ) : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun α _ => u α

/-- The projection `½ (1 - T X)`. It is `1` on `γ_1 u, γ_2 u, γ_3 u`, and `0` on `γ_4 u, γ_5 u`. -/
noncomputable def lowProj (T X : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • (1 - T * X)

theorem vertex_eq_tens (γ : Fin d → Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    (vertex (fun K => γ K *ᵥ u) : Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin N) 𝔤) =
      tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤) := rfl

theorem mul_colMat (A : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    A * colMat u = colMat (A *ᵥ u) := by
  ext α i
  simp [Matrix.mul_apply, colMat, Matrix.mulVec, dotProduct]

theorem spinMat_mul_single (γ : Fin d → Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) (K : Fin d) :
    spinMat γ u * Matrix.single K 0 (1 : ℝ) = γ K * colMat u := by
  rw [mul_colMat]
  ext α i
  simp [Subsingleton.elim i 0, spinMat, colMat]

theorem VacModel.spinMat_transpose_mul (H : VacModel γ s T X M W u) :
    (spinMat γ u)ᵀ * spinMat γ u = 1 := by
  ext K L
  have h := H.gamma.dot_mulVec u K L
  rw [H.unit] at h
  rw [Matrix.one_apply]
  exact h

/-- `⟨γ_i u, T u⟩ = 0`, because `T u = X u` and `γ_i X` is skew. -/
theorem VacModel.spinMat_transpose_mul_T (H : VacModel γ s T X M W u) :
    (spinMat γ u)ᵀ * (T * colMat u) = 0 := by
  rw [mul_colMat, ← H.X_u]
  ext K i
  have h1 : (γ K * X)ᵀ = -(γ K * X) := by
    rw [Matrix.transpose_mul, H.X_skew, H.gamma.symm, neg_mul, H.X_comm]
  have h2 := dot_self_of_skew h1 u
  rw [← H.gamma.symm K, ← mulVec_dot_mulVec] at h2
  exact h2

/-- `T X` on the vectors `γ_i u`. -/
theorem VacModel.unit_mulVec (H : VacModel γ s T X M W u) (K : Fin d) :
    (T * X) *ᵥ (γ K *ᵥ u) = if K.val < 3 then -(γ K *ᵥ u) else γ K *ᵥ u := by
  have h1 : T * X * γ K = T * γ K * X := by rw [mul_assoc, H.X_comm, mul_assoc]
  rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, H.X_u, Matrix.mulVec_mulVec]
  split_ifs with hK
  · rw [← H.T_low K hK, mul_assoc, H.T_mul_self, mul_neg_one, Matrix.neg_mulVec]
  · rw [show T * γ K = -(γ K * T) by rw [H.T_high K (not_lt.1 hK), neg_neg], neg_mul, mul_assoc,
      H.T_mul_self, mul_neg_one, neg_neg]

theorem VacModel.lowProj_mul_spinMat (H : VacModel γ s T X M W u) :
    lowProj T X * spinMat γ u =
      spinMat γ u * Matrix.diagonal fun i : Fin d => if i.val < 3 then (1 : ℝ) else 0 := by
  ext α K
  have h1 : (lowProj T X * spinMat γ u) α K = (lowProj T X *ᵥ (γ K *ᵥ u)) α := rfl
  rw [h1, Matrix.mul_diagonal, lowProj, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    H.unit_mulVec K]
  change _ = (γ K *ᵥ u) α * _
  split_ifs
  · simp
    ring
  · simp

theorem VacModel.lowProj_mul_low (H : VacModel γ s T X M W u) (c : Fin 3) :
    lowProj T X * (γ (Fin.castLE H.three_le c) * colMat u) =
      γ (Fin.castLE H.three_le c) * colMat u := by
  rw [← spinMat_mul_single, ← Matrix.mul_assoc, H.lowProj_mul_spinMat, Matrix.mul_assoc]
  congr 1
  ext i j
  rw [Matrix.diagonal_mul]
  by_cases h : i = Fin.castLE H.three_le c
  · subst h
    simp
  · rw [Matrix.single_apply_of_row_ne (Ne.symm h), mul_zero]

theorem VacModel.lowProj_mul_T (H : VacModel γ s T X M W u) :
    lowProj T X * (T * colMat u) = T * colMat u := by
  have h1 : T * X * (T * colMat u) = -(T * colMat u) := by
    rw [← Matrix.mul_assoc, mul_assoc T, H.X_T, ← mul_assoc, H.T_mul_self, neg_one_mul,
      Matrix.neg_mul, mul_colMat, mul_colMat, H.X_u]
  rw [lowProj, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, h1]
  module

/-- `T X` and `½ (1 - T X)` are symmetric and commute with `T γ_c`. -/
theorem VacModel.unit_comm (H : VacModel γ s T X M W u) :
    (T * X)ᵀ = T * X ∧ ∀ c : Fin 3, T * X * (T * γ (Fin.castLE H.three_le c)) =
      T * γ (Fin.castLE H.three_le c) * (T * X) := by
  refine ⟨by rw [Matrix.transpose_mul, H.T_skew, H.X_skew, neg_mul_neg, H.X_T], fun c => ?_⟩
  have h1 := H.low_comm c
  set g := γ (Fin.castLE H.three_le c)
  have h2 : X * g = g * X := H.X_comm _
  calc T * X * (T * g) = T * (X * T) * g := by simp only [mul_assoc]
    _ = T * T * (X * g) := by rw [H.X_T]; simp only [mul_assoc]
    _ = T * (T * g) * X := by rw [h2]; simp only [mul_assoc]
    _ = T * g * (T * X) := by
      rw [mul_assoc T g, ← mul_assoc g, h1]
      simp only [mul_assoc]

theorem VacModel.lowProj_comm (H : VacModel γ s T X M W u) :
    (lowProj T X)ᵀ = lowProj T X ∧ ∀ c : Fin 3, lowProj T X * (T * γ (Fin.castLE H.three_le c)) =
      T * γ (Fin.castLE H.three_le c) * lowProj T X := by
  obtain ⟨h1, h2⟩ := H.unit_comm
  refine ⟨by rw [lowProj, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, h1],
    fun c => ?_⟩
  rw [lowProj, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one, h2]

/-! ### The polar form -/

/-- `Λ + J (X + 1) Λ⁻¹`. The maps `Λ`, `R = Λ⁻¹` of the Lie algebra are arguments. -/
noncomputable def polar (C : MetricLie 𝔤) (γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (T : Matrix (Fin N) (Fin N) ℝ) (h : 3 ≤ d) (q : Fin 3 → 𝔤) (J : Matrix (Fin N) (Fin N) ℝ)
    (Λ R : 𝔤 →L[ℝ] 𝔤) : Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤 :=
  tens 1 Λ + tens J R ∘L (1 + spinOrbit C γ T h q)

private theorem mul_sq_eq_one {A : Type*} [Ring A] {y l r : A} (h1 : y * y = l * l)
    (h3 : r * l = 1) (h4 : y * r = r * y) : r * y * (r * y) = 1 := by
  calc r * y * (r * y) = r * (y * r) * y := by simp only [mul_assoc]
    _ = r * r * (y * y) := by rw [h4]; simp only [mul_assoc]
    _ = r * (r * l) * l := by rw [h1]; simp only [mul_assoc]
    _ = 1 := by rw [h3, mul_one, h3]

private theorem sq_polar {A : Type*} [Ring A] {y l r j : A} (h1 : y * y = l * l) (h2 : l * r = 1)
    (h3 : r * l = 1) (h4 : y * r = r * y) (h5 : j * y = y * j) (h6 : j * r = r * j)
    (h7 : j * l = l * j) : (l + j * r * y) * (l + j * r * y) = (y + j) * (y + j) := by
  have h8 : l * (j * r * y) = j * y := by
    rw [mul_assoc, ← mul_assoc, ← h7, mul_assoc, ← mul_assoc l, h2, one_mul]
  have h9 : j * r * y * l = j * y := by
    rw [mul_assoc j, ← h4, mul_assoc, mul_assoc, h3, mul_one]
  have h10 := mul_sq_eq_one h1 h3 h4
  have h11 : j * r * y * (j * r * y) = j * j := by
    calc j * r * y * (j * r * y) = j * (r * (y * j) * (r * y)) := by simp only [mul_assoc]
      _ = j * (r * j * y * (r * y)) := by rw [← h5]; simp only [mul_assoc]
      _ = j * j * (r * y * (r * y)) := by rw [← h6]; simp only [mul_assoc]
      _ = j * j := by rw [h10, mul_one]
  rw [mul_add, add_mul, add_mul, h8, h9, h11, mul_add, add_mul, add_mul, h1, h5]

/-- What `Λ` and `R` have to satisfy: `Λ² = 1 + 𝒞`, `R = Λ⁻¹`, both symmetric, `Λ ≥ 1`, and `R`
commutes with the vacuum. -/
structure IsPolarPair (C : MetricLie 𝔤) (q : Fin 3 → 𝔤) (Λ R : 𝔤 →L[ℝ] 𝔤) : Prop where
  sq : Λ ∘L Λ = ContinuousLinearMap.id ℝ 𝔤 + casimir C q
  mul_inv : Λ ∘L R = ContinuousLinearMap.id ℝ 𝔤
  inv_mul : R ∘L Λ = ContinuousLinearMap.id ℝ 𝔤
  adjoint_eq : adjoint Λ = Λ
  adjoint_inv : adjoint R = R
  comm : ∀ c, C.ad (q c) ∘L R = R ∘L C.ad (q c)
  one_le : ∀ x, ‖x‖ ^ 2 ≤ ⟪Λ x, x⟫_ℝ

variable {Λ R : 𝔤 →L[ℝ] 𝔤} {J : Matrix (Fin N) (Fin N) ℝ}

theorem IsPolarPair.inv_comp_casimir (hΛ : IsPolarPair C q Λ R) : R ∘L casimir C q = Λ - R := by
  have h4 : casimir C q = Λ ∘L Λ - ContinuousLinearMap.id ℝ 𝔤 := by
    rw [hΛ.sq, add_sub_cancel_left]
  rw [h4, ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_assoc, hΛ.inv_mul,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

theorem IsPolarPair.norm_inv_le (hΛ : IsPolarPair C q Λ R) (x : 𝔤) : ‖R x‖ ≤ ‖x‖ := by
  have h1 := hΛ.one_le (R x)
  rw [← ContinuousLinearMap.comp_apply, hΛ.mul_inv, ContinuousLinearMap.id_apply, pow_two] at h1
  rcases (norm_nonneg (R x)).eq_or_lt with h | h
  · exact h ▸ norm_nonneg x
  · exact le_of_mul_le_mul_right (h1.trans (real_inner_le_norm _ _)) h

/-- The pair exists, and the trace of `Λ⁻¹` is the sum of `(1 + c_i)^(-1/2)` over the eigenvalues
`c_i` of `𝒞`. -/
theorem IsVacuum.exists_isPolarPair (hq : IsVacuum C q) :
    ∃ (Λ R : 𝔤 →L[ℝ] 𝔤) (b : OrthonormalBasis (Fin (Module.finrank ℝ 𝔤)) ℝ 𝔤)
      (c : Fin (Module.finrank ℝ 𝔤) → ℝ), IsPolarPair C q Λ R ∧
        (∀ i, casimir C q (b i) = c i • b i) ∧
          LinearMap.trace ℝ 𝔤 R.toLinearMap = ∑ i, 1 / √(1 + c i) := by
  have h1 (x y : 𝔤) : ⟪casimir C q x, y⟫_ℝ = ∑ a, ⟪C.ad (q a) x, C.ad (q a) y⟫_ℝ := by
    rw [casimir, _root_.neg_apply, _root_.sum_apply, inner_neg_left, sum_inner, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ => by
      rw [ContinuousLinearMap.comp_apply, C.ad_apply, C.inner_br, neg_neg, C.ad_apply, C.ad_apply]
  have hs : (casimir C q).toLinearMap.IsSymmetric := fun x y => by
    rw [ContinuousLinearMap.coe_coe, h1, real_inner_comm, h1]
    exact sum_congr rfl fun a _ => real_inner_comm _ _
  set b := hs.eigenvectorBasis rfl
  set c := hs.eigenvalues rfl
  have hb (i) : casimir C q (b i) = c i • b i := hs.apply_eigenvectorBasis rfl i
  have hc (i) : 0 ≤ c i := by
    have h := h1 (b i) (b i)
    rw [hb, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow,
      mul_one] at h
    rw [h]
    exact sum_nonneg fun a _ => real_inner_self_nonneg
  have hC : casimir C q = b.diag c := OrthonormalBasis.eq_diag hb
  have h2 (i) : √(1 + c i) * √(1 + c i) = 1 + c i := Real.mul_self_sqrt (by linarith [hc i])
  have h3 (i) : √(1 + c i) ≠ 0 := (Real.sqrt_pos.2 (by linarith [hc i])).ne'
  refine ⟨b.diag fun i => √(1 + c i), b.diag fun i => 1 / √(1 + c i), b, c, ⟨?_, ?_, ?_,
    OrthonormalBasis.adjoint_diag, OrthonormalBasis.adjoint_diag, fun a => ?_, fun x => ?_⟩, hb,
    OrthonormalBasis.trace_diag⟩
  · rw [OrthonormalBasis.diag_comp_diag, hC, ← OrthonormalBasis.diag_one (b := b),
      ← OrthonormalBasis.diag_add]
    simp only [h2]
  · rw [OrthonormalBasis.diag_comp_diag, ← OrthonormalBasis.diag_one (b := b)]
    simp only [mul_one_div_cancel (h3 _)]
  · rw [OrthonormalBasis.diag_comp_diag, ← OrthonormalBasis.diag_one (b := b)]
    simp only [one_div_mul_cancel (h3 _)]
  · exact OrthonormalBasis.diag_commute (fun t => 1 / √(1 + t))
      (by rw [← hC]; exact hq.ad_comp_casimir a)
  · rw [OrthonormalBasis.inner_diag_self, ← b.sum_sq_inner_right x]
    exact sum_le_sum fun i _ => le_mul_of_one_le_left (sq_nonneg _)
      (Real.one_le_sqrt.2 (by linarith [hc i]))

theorem tens_comp_spinOrbit {τ : Type*} [Fintype τ] (h : 3 ≤ d) (A : Matrix τ (Fin N) ℝ)
    (B : 𝔤 →L[ℝ] 𝔤) : tens A B ∘L (1 + spinOrbit C γ T h q) =
      tens A B + ∑ c, tens (A * (T * γ (Fin.castLE h c))) (B ∘L C.ad (q c)) := by
  rw [ContinuousLinearMap.comp_add, spinOrbit, ContinuousLinearMap.comp_finsetSum]
  simp only [tens_comp]
  rfl

/-- `(Λ + J (X + 1) Λ⁻¹)² = (X + 1 + J)²`, and both maps are symmetric. -/
theorem VacModel.polar_sq (H : VacModel γ s T X M W u) (hq : IsVacuum C q)
    (hΛ : IsPolarPair C q Λ R) (hJ : Jᵀ = J) (hJc : ∀ c : Fin 3,
      J * (T * γ (Fin.castLE H.three_le c)) = T * γ (Fin.castLE H.three_le c) * J) :
    adjoint (polar C γ T H.three_le q J Λ R) = polar C γ T H.three_le q J Λ R ∧
    adjoint (1 + spinOrbit C γ T H.three_le q + tens J (ContinuousLinearMap.id ℝ 𝔤)) =
      1 + spinOrbit C γ T H.three_le q + tens J (ContinuousLinearMap.id ℝ 𝔤) ∧
    polar C γ T H.three_le q J Λ R ∘L polar C γ T H.three_le q J Λ R =
      (1 + spinOrbit C γ T H.three_le q + tens J (ContinuousLinearMap.id ℝ 𝔤)) ∘L
        (1 + spinOrbit C γ T H.three_le q + tens J (ContinuousLinearMap.id ℝ 𝔤)) := by
  have hg (c : Fin 3) :
      (T * γ (Fin.castLE H.three_le c))ᵀ = -(T * γ (Fin.castLE H.three_le c)) := by
    rw [Matrix.transpose_mul, H.T_skew, H.gamma.symm, mul_neg, H.low_comm]
  have h1 : (tens 1 (ContinuousLinearMap.id ℝ 𝔤) : Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤) = 1 :=
    tens_one_id
  refine ⟨?_, ?_, ?_⟩
  · rw [polar, tens_comp_spinOrbit, map_add, map_add, map_sum, adjoint_tens, adjoint_tens,
      Matrix.transpose_one, hΛ.adjoint_eq, hΛ.adjoint_inv, hJ]
    congr 2
    refine sum_congr rfl fun c _ => ?_
    rw [adjoint_tens, Matrix.transpose_mul, hJ, hg, ContinuousLinearMap.adjoint_comp,
      hΛ.adjoint_inv, C.adjoint_ad, ContinuousLinearMap.neg_comp, hΛ.comm, Matrix.neg_mul, ← hJc,
      map_neg, map_neg, _root_.LinearMap.neg_apply, neg_neg]
  · rw [map_add, map_add, adjoint_tens, hJ, ContinuousLinearMap.adjoint_id, spinOrbit, map_sum]
    congr 2
    · exact ContinuousLinearMap.adjoint_id
    · refine sum_congr rfl fun c _ => ?_
      rw [adjoint_tens, hg, C.adjoint_ad, map_neg, map_neg, _root_.LinearMap.neg_apply, neg_neg]
  · have h2 : tens J R = (tens J (ContinuousLinearMap.id ℝ 𝔤) * tens 1 R :
        Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤) := by
      change _ = tens J _ ∘L tens 1 R
      rw [tens_comp, mul_one, ContinuousLinearMap.id_comp]
    rw [polar, h2]
    refine sq_polar (A := Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [H.spinOrbit_sq hq]
      change _ = tens 1 Λ ∘L tens 1 Λ
      rw [tens_comp, mul_one, hΛ.sq, map_add, h1]
    · change tens 1 Λ ∘L tens 1 R = 1
      rw [tens_comp, mul_one, hΛ.mul_inv, h1]
    · change tens 1 R ∘L tens 1 Λ = 1
      rw [tens_comp, mul_one, hΛ.inv_mul, h1]
    · change (1 + spinOrbit C γ T H.three_le q) ∘L tens 1 R =
        tens 1 R ∘L (1 + spinOrbit C γ T H.three_le q)
      rw [tens_comp_spinOrbit, ContinuousLinearMap.add_comp, spinOrbit,
        ContinuousLinearMap.finsetSum_comp]
      congr 1
      refine sum_congr rfl fun c _ => ?_
      rw [tens_comp, mul_one, one_mul, hΛ.comm]
    · change tens J (ContinuousLinearMap.id ℝ 𝔤) ∘L (1 + spinOrbit C γ T H.three_le q) =
        (1 + spinOrbit C γ T H.three_le q) ∘L tens J (ContinuousLinearMap.id ℝ 𝔤)
      rw [tens_comp_spinOrbit, ContinuousLinearMap.add_comp, spinOrbit,
        ContinuousLinearMap.finsetSum_comp]
      congr 1
      refine sum_congr rfl fun c _ => ?_
      rw [tens_comp, hJc, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    · change tens J (ContinuousLinearMap.id ℝ 𝔤) ∘L tens 1 R =
        tens 1 R ∘L tens J (ContinuousLinearMap.id ℝ 𝔤)
      rw [tens_comp, tens_comp, mul_one, one_mul, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_id]
    · change tens J (ContinuousLinearMap.id ℝ 𝔤) ∘L tens 1 Λ =
        tens 1 Λ ∘L tens J (ContinuousLinearMap.id ℝ 𝔤)
      rw [tens_comp, tens_comp, mul_one, one_mul, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_id]

/-- The trace of a compression of the polar form. -/
theorem trace_comp_polar_comp (h : 3 ≤ d) (hΛ : IsPolarPair C q Λ R) {κ : Type*} [Fintype κ]
    (A : Matrix κ (Fin N) ℝ) (B : Matrix (Fin N) κ ℝ) :
    LinearMap.trace ℝ (Bos κ 𝔤) (tens A (ContinuousLinearMap.id ℝ 𝔤) ∘L polar C γ T h q J Λ R ∘L
      tens B (ContinuousLinearMap.id ℝ 𝔤)).toLinearMap =
        (A * B).trace * LinearMap.trace ℝ 𝔤 Λ.toLinearMap +
          (A * J * B).trace * LinearMap.trace ℝ 𝔤 R.toLinearMap := by
  have h1 : tens A (ContinuousLinearMap.id ℝ 𝔤) ∘L polar C γ T h q J Λ R ∘L
      tens B (ContinuousLinearMap.id ℝ 𝔤) = tens (A * B) Λ + (tens (A * J * B) R +
        ∑ c, tens (A * (J * (T * γ (Fin.castLE h c))) * B) (R ∘L C.ad (q c))) := by
    rw [polar, tens_comp_spinOrbit]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum, tens_comp,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, Matrix.one_mul, Matrix.mul_assoc]
  have h2 (c : Fin 3) : LinearMap.trace ℝ 𝔤 (R ∘L C.ad (q c)).toLinearMap = 0 :=
    trace_comp_of_symm_of_skew hΛ.adjoint_inv (C.adjoint_ad _)
  rw [h1]
  change LinearMap.trace ℝ _ ((tens (A * B) Λ).toLinearMap + ((tens (A * J * B) R).toLinearMap +
    (∑ c, tens (A * (J * (T * γ (Fin.castLE h c))) * B) (R ∘L C.ad (q c))).toLinearMap)) = _
  rw [ContinuousLinearMap.toLinearMap_sum, map_add, map_add, map_sum, trace_tens, trace_tens]
  simp only [trace_tens, h2, mul_zero, sum_const_zero, add_zero]

/-- `(X + 1) Λ⁻¹` preserves the norm. -/
theorem VacModel.norm_unit_part (H : VacModel γ s T X M W u) (hq : IsVacuum C q)
    (hΛ : IsPolarPair C q Λ R) (v : Bos (Fin N) 𝔤) :
    ‖tens (1 : Matrix (Fin N) (Fin N) ℝ) R ((1 + spinOrbit C γ T H.three_le q) v)‖ = ‖v‖ := by
  have h1 : adjoint (1 + spinOrbit C γ T H.three_le q) = 1 + spinOrbit C γ T H.three_le q := by
    have h := (H.polar_sq hq hΛ (J := 0) (by simp) (by simp)).2.1
    rwa [map_zero, _root_.LinearMap.zero_apply, add_zero] at h
  let r : Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤 := tens 1 R
  let l : Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤 := tens 1 Λ
  let y : Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤 := 1 + spinOrbit C γ T H.three_le q
  have h2 : adjoint r = r := by rw [adjoint_tens, Matrix.transpose_one, hΛ.adjoint_inv]
  have h3 : y ∘L r = r ∘L y := by
    rw [tens_comp_spinOrbit, ContinuousLinearMap.add_comp, spinOrbit,
      ContinuousLinearMap.finsetSum_comp]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    rw [tens_comp, mul_one, one_mul, hΛ.comm]
  have h4 : r ∘L l = 1 := by
    rw [tens_comp, mul_one, hΛ.inv_mul]
    exact tens_one_id
  have h5 : y ∘L y = l ∘L l := by
    rw [tens_comp, mul_one, hΛ.sq, map_add, tens_one_id]
    exact H.spinOrbit_sq hq
  have h6 : adjoint (r ∘L y) ∘L (r ∘L y) = adjoint (ContinuousLinearMap.id ℝ (Bos (Fin N) 𝔤)) ∘L
      ContinuousLinearMap.id ℝ (Bos (Fin N) 𝔤) := by
    rw [ContinuousLinearMap.adjoint_comp, show adjoint y = y from h1, h2, h3,
      ContinuousLinearMap.adjoint_id]
    exact mul_sq_eq_one (A := Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤) h5 h4 h3
  exact norm_eq_of_adjoint_comp_self h6 v

/-! ### The orbit directions -/

/-- `w ↦ (ad q_1 w, ad q_2 w, ad q_3 w, 0, …)`: the tangent vectors of the orbit of the vacuum, up
to the sign. The elements of the Lie algebra are written as vectors with one component. -/
noncomputable def orbitMap (C : MetricLie 𝔤) (h : 3 ≤ d) (q : Fin 3 → 𝔤) :
    Bos (Fin 1) 𝔤 →L[ℝ] Bos (Fin d) 𝔤 :=
  ∑ c, tens (Matrix.single (Fin.castLE h c) 0 1) (C.ad (q c))

/-- The derivative of the potential of the supercharge at the vacuum:
`T (X + 1 + ½ (1 - T X_u)) E - u ⊗ (orbitMap)ᵗ` with `E z = ∑ i, γ_i u ⊗ z_i`. -/
noncomputable def quadPot (C : MetricLie 𝔤) (γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (T X : Matrix (Fin N) (Fin N) ℝ) (h : 3 ≤ d) (q : Fin 3 → 𝔤) (u : Fin N → ℝ) :
    Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin N) 𝔤 :=
  tens T (ContinuousLinearMap.id ℝ 𝔤) ∘L
      ((1 + spinOrbit C γ T h q + tens (lowProj T X) (ContinuousLinearMap.id ℝ 𝔤)) ∘L
        tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤)) -
    tens (colMat u) (ContinuousLinearMap.id ℝ 𝔤) ∘L adjoint (orbitMap C h q)

theorem spinMat_comp_orbitMap (h : 3 ≤ d) (γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (u : Fin N → ℝ) :
    tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤) ∘L orbitMap C h q =
      ∑ c, tens (γ (Fin.castLE h c) * colMat u) (C.ad (q c)) := by
  rw [orbitMap, ContinuousLinearMap.comp_finsetSum]
  exact sum_congr rfl fun c _ => by
    rw [tens_comp, spinMat_mul_single, ContinuousLinearMap.id_comp]

theorem adjoint_orbitMap (h : 3 ≤ d) : adjoint (orbitMap C h q) =
    -∑ c, tens (Matrix.single 0 (Fin.castLE h c) 1) (C.ad (q c)) := by
  rw [orbitMap, map_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun c _ => by
    rw [adjoint_tens, C.adjoint_ad, map_neg, Matrix.transpose_single]

theorem adjoint_orbitMap_comp (h : 3 ≤ d) :
    adjoint (orbitMap C h q) ∘L orbitMap C h q = tens 1 (casimir C q) := by
  rw [adjoint_orbitMap, orbitMap, ContinuousLinearMap.neg_comp, casimir, map_neg, map_sum,
    ContinuousLinearMap.finsetSum_comp]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [ContinuousLinearMap.comp_finsetSum, sum_eq_single c (fun c' _ h' => ?_) (by simp), tens_comp]
  · have h1 : Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : ℝ) = 1 := by
      ext i j
      simp [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.one_apply]
    rw [Matrix.single_mul_single_same, one_mul, h1]
  · rw [tens_comp, Matrix.single_mul_single_of_ne _ _ _ _
      fun h'' => h' (Fin.castLE_injective _ h'').symm, map_zero, _root_.LinearMap.zero_apply]

/-- `(X + 1) E` on the orbit directions. -/
theorem VacModel.spinOrbit_orbit (H : VacModel γ s T X M W u) (hq : IsVacuum C q) :
    (1 + spinOrbit C γ T H.three_le q) ∘L
        (tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤) ∘L orbitMap C H.three_le q) =
      -tens (T * colMat u) (casimir C q) -
        tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤) ∘L orbitMap C H.three_le q := by
  rw [spinMat_comp_orbitMap, ContinuousLinearMap.add_comp, H.spinOrbit_comp hq]
  change ContinuousLinearMap.id ℝ _ ∘L _ + _ = _
  rw [ContinuousLinearMap.id_comp]
  module

/-- What commutes with the vacuum commutes with the orbit map. -/
theorem tens_comp_orbitMap (h : 3 ≤ d) {B : 𝔤 →L[ℝ] 𝔤}
    (hB : ∀ c, C.ad (q c) ∘L B = B ∘L C.ad (q c)) :
    tens 1 B ∘L orbitMap C h q = orbitMap C h q ∘L tens 1 B := by
  rw [orbitMap, ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
  exact sum_congr rfl fun c _ => by rw [tens_comp, tens_comp, Matrix.one_mul, Matrix.mul_one, hB]

/-- **The potential vanishes on the orbit directions.** -/
theorem VacModel.quadPot_orbit (H : VacModel γ s T X M W u) (hq : IsVacuum C q) :
    quadPot C γ T X H.three_le q u ∘L orbitMap C H.three_le q = 0 := by
  have h1 : tens (lowProj T X) (ContinuousLinearMap.id ℝ 𝔤) ∘L
      (tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤) ∘L orbitMap C H.three_le q) =
        tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤) ∘L orbitMap C H.three_le q := by
    rw [spinMat_comp_orbitMap, ContinuousLinearMap.comp_finsetSum]
    exact sum_congr rfl fun c _ => by
      rw [tens_comp, H.lowProj_mul_low, ContinuousLinearMap.id_comp]
  rw [quadPot, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, adjoint_orbitMap_comp,
    ContinuousLinearMap.add_comp _ (tens (lowProj T X) _), H.spinOrbit_orbit hq, h1, sub_add_cancel,
    ContinuousLinearMap.comp_neg, tens_comp, tens_comp, ← Matrix.mul_assoc, H.T_mul_self,
    Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one, map_neg, _root_.LinearMap.neg_apply, neg_neg,
    sub_self]

/-- The compressed polar form, corrected on the orbit directions so that it vanishes there. -/
noncomputable def sliceForm (C : MetricLie 𝔤) (γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (T X : Matrix (Fin N) (Fin N) ℝ) (h : 3 ≤ d) (q : Fin 3 → 𝔤) (u : Fin N → ℝ)
    (Λ R : 𝔤 →L[ℝ] 𝔤) : Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin d) 𝔤 :=
  tens (spinMat γ u)ᵀ (ContinuousLinearMap.id ℝ 𝔤) ∘L polar C γ T h q (lowProj T X) Λ R ∘L
      tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤) -
    orbitMap C h q ∘L tens 1 R ∘L adjoint (orbitMap C h q)

theorem VacModel.sliceForm_orbit (H : VacModel γ s T X M W u) (hq : IsVacuum C q)
    (hΛ : IsPolarPair C q Λ R) :
    sliceForm C γ T X H.three_le q u Λ R ∘L orbitMap C H.three_le q = 0 := by
  set E : Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin N) 𝔤 := tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤)
  set O := orbitMap C H.three_le q
  have h1 : tens (lowProj T X) R ∘L (E ∘L O) = tens 1 R ∘L (E ∘L O) := by
    rw [spinMat_comp_orbitMap, ContinuousLinearMap.comp_finsetSum,
      ContinuousLinearMap.comp_finsetSum]
    exact sum_congr rfl fun c _ => by rw [tens_comp, tens_comp, H.lowProj_mul_low, Matrix.one_mul]
  have h2 (B : 𝔤 →L[ℝ] 𝔤) : tens (spinMat γ u)ᵀ (ContinuousLinearMap.id ℝ 𝔤) ∘L
      (tens 1 B ∘L (E ∘L O)) = tens 1 B ∘L O := by
    rw [← ContinuousLinearMap.comp_assoc (tens 1 B), ← ContinuousLinearMap.comp_assoc, tens_comp,
      tens_comp, Matrix.one_mul, H.spinMat_transpose_mul, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp]
  have h3 := hΛ.inv_comp_casimir
  have h5 (c : Fin 3) : C.ad (q c) ∘L (R ∘L casimir C q) = (R ∘L casimir C q) ∘L C.ad (q c) := by
    rw [← ContinuousLinearMap.comp_assoc, hΛ.comm, ContinuousLinearMap.comp_assoc,
      hq.ad_comp_casimir, ContinuousLinearMap.comp_assoc]
  have h6 : (tens (spinMat γ u)ᵀ (ContinuousLinearMap.id ℝ 𝔤) ∘L
      polar C γ T H.three_le q (lowProj T X) Λ R ∘L E) ∘L O =
        tens 1 Λ ∘L O - tens 1 R ∘L O := by
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, polar,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc (tens (lowProj T X) R),
      H.spinOrbit_orbit hq, ContinuousLinearMap.comp_sub, h1, ContinuousLinearMap.comp_neg,
      tens_comp, H.lowProj_mul_T, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub, h2,
      h2, ContinuousLinearMap.comp_neg, tens_comp, H.spinMat_transpose_mul_T, map_zero,
      _root_.LinearMap.zero_apply, neg_zero, zero_sub, sub_eq_add_neg]
  rw [sliceForm, ContinuousLinearMap.sub_comp, h6, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, adjoint_orbitMap_comp, tens_comp, Matrix.one_mul,
    ← tens_comp_orbitMap H.three_le h5, h3, map_sub, ContinuousLinearMap.sub_comp, sub_self]

/-- The trace of the form on the slice. -/
theorem VacModel.trace_sliceForm (H : VacModel γ s T X M W u) (hΛ : IsPolarPair C q Λ R) :
    LinearMap.trace ℝ _ (sliceForm C γ T X H.three_le q u Λ R).toLinearMap =
      (d - 1) * LinearMap.trace ℝ 𝔤 Λ.toLinearMap + 4 * LinearMap.trace ℝ 𝔤 R.toLinearMap := by
  have h1 : LinearMap.trace ℝ _ (orbitMap C H.three_le q ∘L tens 1 R ∘L
      adjoint (orbitMap C H.three_le q)).toLinearMap =
      LinearMap.trace ℝ 𝔤 Λ.toLinearMap - LinearMap.trace ℝ 𝔤 R.toLinearMap := by
    rw [FieldContent.trace_comp_comm_clm, ContinuousLinearMap.comp_assoc, adjoint_orbitMap_comp,
      tens_comp, Matrix.one_mul, trace_tens, hΛ.inv_comp_casimir, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_one, one_mul]
    exact map_sub _ _ _
  have h2 : ∑ i : Fin d, (if i.val < 3 then (1 : ℝ) else 0) = 3 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le H.three_le
    subst hn
    rw [Fin.sum_univ_add, Fin.sum_univ_three]
    simp
    norm_num
  rw [sliceForm]
  change LinearMap.trace ℝ _ ((tens (spinMat γ u)ᵀ _ ∘L _ ∘L tens (spinMat γ u) _).toLinearMap -
    (orbitMap C H.three_le q ∘L tens 1 R ∘L adjoint (orbitMap C H.three_le q)).toLinearMap) = _
  rw [map_sub, h1, trace_comp_polar_comp H.three_le hΛ, Matrix.mul_assoc _ (lowProj T X),
    H.lowProj_mul_spinMat, ← Matrix.mul_assoc, H.spinMat_transpose_mul, Matrix.one_mul,
    Matrix.trace_one, Fintype.card_fin, Matrix.trace_diagonal, h2]
  ring

end LeanD0D4
