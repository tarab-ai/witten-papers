/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.Colour

/-!
# The Lie algebra `so(k)` and the traceless symmetric matrices

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

`so(k)` is the space of the real antisymmetric `k × k` matrices with the scalar product `tr(Aᵗ B)`,
and `Sym²` the space of the real symmetric matrices with trace `0`, on which `so(k)` acts by the
commutator. An antisymmetric matrix `A` stands for the Hermitian matrix `i A`; the bracket
`-i [z, z']` of Hermitian matrices is then `[A, A']` on `so(k)` and `[A, X]` on `Sym²`.

  * `SoAlg k`, `SymMat k`     the two spaces
  * `wallColour k`            the Lie algebra `so(k)` with its action on `Sym²`
  * `wallColour_mom`          the moment map is `-[X, Y]`
  * `wallLie k`               the bracket of `so(k) ⊕ Sym²` satisfies the Jacobi identity: this is
                              the Lie algebra `su(k)`

Paper: papers/e8-wall, Section 2.
-/

open Finset InnerProductSpace
open scoped Matrix

namespace LeanD0D4

noncomputable section

/-- Real matrices with the scalar product `tr(Aᵗ B)`. -/
abbrev RMat (k : ℕ) := EuclideanSpace ℝ (Fin k × Fin k)

namespace RMat

variable {k : ℕ}

/-- The matrix with the given entries. -/
def toMat : RMat k →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ where
  toFun A := Matrix.of fun i j => A (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A matrix as an element of the Euclidean space. -/
def ofMat (A : Matrix (Fin k) (Fin k) ℝ) : RMat k := WithLp.toLp 2 fun p => A p.1 p.2

theorem toMat_injective : Function.Injective (toMat (k := k)) := fun A B h => by
  ext p
  exact congrFun (congrFun h p.1) p.2

theorem inner_eq (A B : RMat k) : ⟪A, B⟫_ℝ = (A.toMatᵀ * B.toMat).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_comm _ _

end RMat

/-! ### Commutators -/

section commutator

variable {n : Type*} [Fintype n]

/-- `[X, ·]` is skew for the scalar product `tr(Yᵗ Z)`, if `X` is antisymmetric. -/
theorem trace_lie_mul {X : Matrix n n ℝ} (hX : Xᵀ = -X) (Y Z : Matrix n n ℝ) :
    ((X * Y - Y * X)ᵀ * Z).trace = -(Yᵀ * (X * Z - Z * X)).trace := by
  have h1 : (X * Yᵀ * Z).trace = (Yᵀ * Z * X).trace := by
    rw [mul_assoc, Matrix.trace_mul_comm]
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hX]
  simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_neg, neg_mul, Matrix.trace_neg, ← mul_assoc,
    h1]
  ring

theorem trace_lie (X Y : Matrix n n ℝ) : (X * Y - Y * X).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

end commutator

/-! ### The two spaces -/

/-- `so(k)`: the antisymmetric matrices. -/
def soSub (k : ℕ) : Submodule ℝ (RMat k) where
  carrier := {A | A.toMatᵀ = -A.toMat}
  add_mem' h h' := by
    rw [Set.mem_ofPred_eq] at h h' ⊢
    rw [map_add, Matrix.transpose_add, h, h', neg_add]
  zero_mem' := by simp
  smul_mem' c A h := by
    rw [Set.mem_ofPred_eq] at h ⊢
    rw [map_smul, Matrix.transpose_smul, h, smul_neg]

/-- The symmetric matrices with trace `0`. -/
def symSub (k : ℕ) : Submodule ℝ (RMat k) where
  carrier := {A | A.toMatᵀ = A.toMat ∧ A.toMat.trace = 0}
  add_mem' h h' := by
    rw [Set.mem_ofPred_eq] at h h' ⊢
    rw [map_add, Matrix.transpose_add, h.1, h'.1, Matrix.trace_add, h.2, h'.2, add_zero]
    exact ⟨rfl, rfl⟩
  zero_mem' := by simp
  smul_mem' c A h := by
    rw [Set.mem_ofPred_eq] at h ⊢
    rw [map_smul, Matrix.transpose_smul, h.1, Matrix.trace_smul, h.2, smul_zero]
    exact ⟨rfl, rfl⟩

/-- `so(k)` as a type of its own, so that the instances are found at once. -/
def SoAlg (k : ℕ) : Type := ↥(soSub k)

instance (k : ℕ) : NormedAddCommGroup (SoAlg k) :=
  inferInstanceAs (NormedAddCommGroup ↥(soSub k))
instance (k : ℕ) : InnerProductSpace ℝ (SoAlg k) :=
  inferInstanceAs (InnerProductSpace ℝ ↥(soSub k))
instance (k : ℕ) : FiniteDimensional ℝ (SoAlg k) :=
  inferInstanceAs (FiniteDimensional ℝ ↥(soSub k))

/-- `Sym²`, the traceless symmetric matrices, as a type of its own. -/
def SymMat (k : ℕ) : Type := ↥(symSub k)

instance (k : ℕ) : NormedAddCommGroup (SymMat k) :=
  inferInstanceAs (NormedAddCommGroup ↥(symSub k))
instance (k : ℕ) : InnerProductSpace ℝ (SymMat k) :=
  inferInstanceAs (InnerProductSpace ℝ ↥(symSub k))
instance (k : ℕ) : FiniteDimensional ℝ (SymMat k) :=
  inferInstanceAs (FiniteDimensional ℝ ↥(symSub k))

variable {k : ℕ}

namespace SoAlg

/-- The matrix. -/
def mat : SoAlg k →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ := RMat.toMat ∘ₗ (soSub k).subtype

/-- An antisymmetric matrix as an element of `so(k)`. -/
def mk (A : Matrix (Fin k) (Fin k) ℝ) (h : Aᵀ = -A) : SoAlg k := ⟨RMat.ofMat A, h⟩

@[simp]
theorem mat_mk (A : Matrix (Fin k) (Fin k) ℝ) (h : Aᵀ = -A) : (mk A h).mat = A := rfl

theorem transpose_mat (x : SoAlg k) : x.matᵀ = -x.mat := x.2

theorem ext {x y : SoAlg k} (h : x.mat = y.mat) : x = y := Subtype.ext (RMat.toMat_injective h)

theorem inner_eq (x y : SoAlg k) : ⟪x, y⟫_ℝ = (x.matᵀ * y.mat).trace := RMat.inner_eq x.1 y.1

end SoAlg

namespace SymMat

/-- The matrix. -/
def mat : SymMat k →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ := RMat.toMat ∘ₗ (symSub k).subtype

/-- A symmetric matrix with trace `0` as an element of `Sym²`. -/
def mk (A : Matrix (Fin k) (Fin k) ℝ) (h : Aᵀ = A) (h' : A.trace = 0) : SymMat k :=
  ⟨RMat.ofMat A, h, h'⟩

@[simp]
theorem mat_mk (A : Matrix (Fin k) (Fin k) ℝ) (h : Aᵀ = A) (h' : A.trace = 0) :
    (mk A h h').mat = A := rfl

theorem transpose_mat (x : SymMat k) : x.matᵀ = x.mat := x.2.1

theorem ext {x y : SymMat k} (h : x.mat = y.mat) : x = y := Subtype.ext (RMat.toMat_injective h)

theorem inner_eq (x y : SymMat k) : ⟪x, y⟫_ℝ = (x.matᵀ * y.mat).trace := RMat.inner_eq x.1 y.1

end SymMat

/-! ### The brackets -/

/-- **The colour of the model at the wall**: `so(k)` with its action on `Sym²` by the commutator. -/
def wallColour (k : ℕ) : ColourData (SoAlg k) (SymMat k) where
  br := LinearMap.mk₂ ℝ (fun x y => SoAlg.mk (x.mat * y.mat - y.mat * x.mat) (by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, x.transpose_mat,
        y.transpose_mat]
      noncomm_ring))
    (fun x x' y => SoAlg.ext (by simp only [map_add, SoAlg.mat_mk]; noncomm_ring))
    (fun c x y => SoAlg.ext (by simp [smul_sub]))
    (fun x y y' => SoAlg.ext (by simp only [map_add, SoAlg.mat_mk]; noncomm_ring))
    (fun c x y => SoAlg.ext (by simp [smul_sub]))
  act := LinearMap.mk₂ ℝ (fun x y => SymMat.mk (x.mat * y.mat - y.mat * x.mat) (by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, x.transpose_mat,
        y.transpose_mat]
      noncomm_ring) (trace_lie _ _))
    (fun x x' y => SymMat.ext (by simp only [map_add, SymMat.mat_mk]; noncomm_ring))
    (fun c x y => SymMat.ext (by simp [smul_sub]))
    (fun x y y' => SymMat.ext (by simp only [map_add, SymMat.mat_mk]; noncomm_ring))
    (fun c x y => SymMat.ext (by simp [smul_sub]))
  br_self x := SoAlg.ext (by simp)
  jacobi x y z := SoAlg.ext (by
    simp only [LinearMap.mk₂_apply, map_sub, SoAlg.mat_mk]
    noncomm_ring)
  inner_br x y z := by
    rw [SoAlg.inner_eq, SoAlg.inner_eq]
    exact trace_lie_mul x.transpose_mat y.mat z.mat
  act_br x y w := SymMat.ext (by
    simp only [LinearMap.mk₂_apply, map_sub, SymMat.mat_mk, SoAlg.mat_mk]
    noncomm_ring)
  inner_act x v w := by
    rw [SymMat.inner_eq, SymMat.inner_eq]
    exact trace_lie_mul x.transpose_mat v.mat w.mat

theorem mat_wallColour_br (x y : SoAlg k) :
    ((wallColour k).br x y).mat = x.mat * y.mat - y.mat * x.mat := rfl

theorem mat_wallColour_act (x : SoAlg k) (y : SymMat k) :
    ((wallColour k).act x y).mat = x.mat * y.mat - y.mat * x.mat := rfl

/-- **The moment map** is the commutator, up to the sign: `mom(X, Y) = -[X, Y]`. -/
theorem wallColour_mom (X Y : SymMat k) :
    ((wallColour k).mom X Y).mat = -(X.mat * Y.mat - Y.mat * X.mat) := by
  have h1 : (-(X.mat * Y.mat - Y.mat * X.mat))ᵀ = - -(X.mat * Y.mat - Y.mat * X.mat) := by
    rw [Matrix.transpose_neg, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      X.transpose_mat, Y.transpose_mat]
    noncomm_ring
  have h2 := (wallColour k).mom_eq_of_inner (v := X) (w := Y) (t := SoAlg.mk _ h1) fun T => by
    rw [SoAlg.inner_eq, SymMat.inner_eq, SoAlg.mat_mk, mat_wallColour_act]
    have h3 : (X.mat * T.mat * Y.mat).trace = (T.mat * Y.mat * X.mat).trace := by
      rw [mul_assoc, Matrix.trace_mul_comm]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, T.transpose_mat,
      X.transpose_mat]
    simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_neg, neg_mul, Matrix.trace_neg,
      ← mul_assoc, h3]
    ring
  rw [h2, SoAlg.mat_mk]

/-- **The Jacobi identity in `so(k) ⊕ Sym²`**. This Lie algebra is `su(k)`: the pair `(A, X)` stands
for the Hermitian matrix `i A + X`. -/
def wallLie (k : ℕ) : MetricLie (WithLp 2 (SoAlg k × SymMat k)) where
  toSkewBracket := (wallColour k).tot
  jacobi u v w := by
    refine WithLp.ofLp_injective 2 (Prod.ext (SoAlg.ext ?_) (SymMat.ext ?_))
    · change ((wallColour k).br ((wallColour k).br u.fst v.fst + (wallColour k).mom u.snd v.snd)
          w.fst + (wallColour k).mom ((wallColour k).act u.fst v.snd -
            (wallColour k).act v.fst u.snd) w.snd).mat =
        (((wallColour k).br u.fst ((wallColour k).br v.fst w.fst + (wallColour k).mom v.snd w.snd) +
          (wallColour k).mom u.snd ((wallColour k).act v.fst w.snd -
            (wallColour k).act w.fst v.snd)) -
        ((wallColour k).br v.fst ((wallColour k).br u.fst w.fst + (wallColour k).mom u.snd w.snd) +
          (wallColour k).mom v.snd ((wallColour k).act u.fst w.snd -
            (wallColour k).act w.fst u.snd))).mat
      simp only [map_add, LinearMap.add_apply, map_sub, mat_wallColour_br, mat_wallColour_act,
        wallColour_mom]
      noncomm_ring
    · change ((wallColour k).act ((wallColour k).br u.fst v.fst + (wallColour k).mom u.snd v.snd)
          w.snd - (wallColour k).act w.fst ((wallColour k).act u.fst v.snd -
            (wallColour k).act v.fst u.snd)).mat =
        (((wallColour k).act u.fst ((wallColour k).act v.fst w.snd -
            (wallColour k).act w.fst v.snd) -
          (wallColour k).act ((wallColour k).br v.fst w.fst + (wallColour k).mom v.snd w.snd)
            u.snd) -
        ((wallColour k).act v.fst ((wallColour k).act u.fst w.snd -
            (wallColour k).act w.fst u.snd) -
          (wallColour k).act ((wallColour k).br u.fst w.fst + (wallColour k).mom u.snd w.snd)
            v.snd)).mat
      simp only [map_add, LinearMap.add_apply, map_sub, mat_wallColour_br, mat_wallColour_act,
        wallColour_mom]
      noncomm_ring

/-- For `k = 2` the moment map is not `0`. -/
example : ∃ X Y : SymMat 2, (wallColour 2).mom X Y ≠ 0 := by
  let X : SymMat 2 := SymMat.mk !![1, 0; 0, -1] (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by simp [Matrix.trace_fin_two])
  let Y : SymMat 2 := SymMat.mk !![0, 1; 1, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by simp [Matrix.trace_fin_two])
  refine ⟨X, Y, fun h => ?_⟩
  have h1 := congrArg (fun x => x.mat 0 1) h
  simp only [wallColour_mom] at h1
  norm_num [X, Y, Matrix.mul_apply, Fin.sum_univ_two] at h1

end

end LeanD0D4
