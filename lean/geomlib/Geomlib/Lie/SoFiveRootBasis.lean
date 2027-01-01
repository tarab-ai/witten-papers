/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lie.SoFiveFrame
import Mathlib.Basic.Real.Basic

/-!
# The root basis of an orthogonal representation of `so(5)`

`S` is a linear map from the real `5 × 5` matrices to the real `s × s` matrices whose restriction to
the skew matrices is an orthogonal representation of `so(5)`. Its complexification has a root basis.
The elements are given by pairs of integral matrices, twice the real and twice the imaginary part,
so that the relations can be checked by computation.

## Main definitions

* `Matrix.cpxRep S a b`: the value of the complexification at `a + i b`.
* `Matrix.intRep S a b`: the value at `(a + i b) / 2`, for integral matrices `a`, `b`.
* `Matrix.SoFive.t₁`, …, `Matrix.SoFive.e₄`: the integral matrices.

## Main statement

* `Matrix.isSoFiveFrame_intRep`: the relations of `IsSoFiveFrame` hold.
-/

open Matrix

noncomputable section

namespace Matrix

/-- The value of the complexified representation at `a + i b`. -/
def cpxRep {s : ℕ} (S : Matrix (Fin 5) (Fin 5) ℝ →ₗ[ℝ] Matrix (Fin s) (Fin s) ℝ)
    (a b : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin s) (Fin s) ℂ :=
  (S a).map Complex.ofRealHom + Complex.I • (S b).map Complex.ofRealHom

namespace SoFive

/-- Twice the real and the imaginary part of `T₁`. -/
def t₁ : Fin 2 → Matrix (Fin 5) (Fin 5) ℤ :=
  ![!![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0],
    !![0, 0, 2, 0, 0; 0, 0, 0, 0, 0; -2, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]]

/-- Twice the real and the imaginary part of `T₂`. -/
def t₂ : Fin 2 → Matrix (Fin 5) (Fin 5) ℤ :=
  ![!![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 2; 0, 0, 0, -2, 0]]

/-- Twice the real and the imaginary part of `E₁`. -/
def e₁ : Fin 2 → Matrix (Fin 5) (Fin 5) ℤ :=
  ![!![0, 0, 0, 1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1; -1, 0, 0, 0, 0; 0, 0, -1, 0, 0],
    !![0, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, 0, -1, 0; 0, 0, 1, 0, 0; -1, 0, 0, 0, 0]]

/-- Twice the real and the imaginary part of `E₂`. -/
def e₂ : Fin 2 → Matrix (Fin 5) (Fin 5) ℤ :=
  ![!![0, 0, 0, 0, 0; 0, 0, 0, 2, 0; 0, 0, 0, 0, 0; 0, -2, 0, 0, 0; 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0; 0, 0, 0, 0, -2; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 2, 0, 0, 0]]

/-- Twice the real and the imaginary part of `E₃`. -/
def e₃ : Fin 2 → Matrix (Fin 5) (Fin 5) ℤ :=
  ![!![0, 0, 0, 1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, -1; -1, 0, 0, 0, 0; 0, 0, 1, 0, 0],
    !![0, 0, 0, 0, -1; 0, 0, 0, 0, 0; 0, 0, 0, -1, 0; 0, 0, 1, 0, 0; 1, 0, 0, 0, 0]]

/-- Twice the real and the imaginary part of `E₄`. -/
def e₄ : Fin 2 → Matrix (Fin 5) (Fin 5) ℤ :=
  ![!![0, -2, 0, 0, 0; 2, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0; 0, 0, -2, 0, 0; 0, 2, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]]

end SoFive

open SoFive

variable {s : ℕ} {S : Matrix (Fin 5) (Fin 5) ℝ →ₗ[ℝ] Matrix (Fin s) (Fin s) ℝ}

/-- The adjoint of a value of the complexification. -/
theorem star_cpxRep (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X) {a b : Matrix (Fin 5) (Fin 5) ℝ}
    (ha : aᵀ = -a) (hb : bᵀ = -b) : star (cpxRep S a b) = cpxRep S (-a) b := by
  have h : ∀ M : Matrix (Fin s) (Fin s) ℝ, star (M.map Complex.ofRealHom) =
      (Mᵀ).map Complex.ofRealHom := fun M => by
    ext i j
    simp [star_apply]
  rw [cpxRep, cpxRep, star_add, star_smul, h, h, hT a ha, hT b hb, map_neg]
  ext i j
  simp

/-- The commutator of two values of the complexification. -/
theorem cpxRep_comm (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X)
    {a b a' b' : Matrix (Fin 5) (Fin 5) ℝ}
    (ha : aᵀ = -a) (hb : bᵀ = -b) (ha' : a'ᵀ = -a') (hb' : b'ᵀ = -b') :
    cpxRep S a b * cpxRep S a' b' = cpxRep S a' b' * cpxRep S a b +
      cpxRep S ((a * a' - a' * a) - (b * b' - b' * b)) ((a * b' - b' * a) + (b * a' - a' * b)) := by
  simp only [cpxRep, map_sub S (a * a' - a' * a), map_add S (a * b' - b' * a), hbr _ _ ha ha',
    hbr _ _ hb hb', hbr _ _ ha hb', hbr _ _ hb ha']
  have h1 : ∀ M N : Matrix (Fin s) (Fin s) ℝ, (M * N).map Complex.ofRealHom =
      M.map Complex.ofRealHom * N.map Complex.ofRealHom := fun M N => Matrix.map_mul
  have h2 : ∀ M N : Matrix (Fin s) (Fin s) ℝ, (M - N).map Complex.ofRealHom =
      M.map Complex.ofRealHom - N.map Complex.ofRealHom := fun M N =>
    Matrix.map_sub _ (map_sub _) M N
  have h3 : ∀ M N : Matrix (Fin s) (Fin s) ℝ, (M + N).map Complex.ofRealHom =
      M.map Complex.ofRealHom + N.map Complex.ofRealHom := fun M N =>
    Matrix.map_add _ (map_add _) M N
  simp only [h1, h2, h3, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  abel

/-- The value of the complexified representation at `(a + i b) / 2`, for integral matrices. -/
def intRep {s : ℕ} (S : Matrix (Fin 5) (Fin 5) ℝ →ₗ[ℝ] Matrix (Fin s) (Fin s) ℝ)
    (a b : Matrix (Fin 5) (Fin 5) ℤ) : Matrix (Fin s) (Fin s) ℂ :=
  cpxRep S ((1 / 2 : ℝ) • a.map (Int.castRingHom ℝ)) ((1 / 2 : ℝ) • b.map (Int.castRingHom ℝ))

/-- `intRep S` is additive. -/
theorem intRep_add (a b a' b' : Matrix (Fin 5) (Fin 5) ℤ) :
    intRep S (a + a') (b + b') = intRep S a b + intRep S a' b' := by
  simp only [intRep, cpxRep, Matrix.map_add _ (map_add (Int.castRingHom ℝ)), smul_add, map_add,
    Matrix.map_add _ (map_add Complex.ofRealHom)]
  abel

/-- `intRep S` is linear over `ℤ`. -/
theorem intRep_smul (r : ℤ) (a b : Matrix (Fin 5) (Fin 5) ℤ) :
    intRep S (r • a) (r • b) = r • intRep S a b := by
  have h : ∀ M : Matrix (Fin 5) (Fin 5) ℤ, (r • M).map (Int.castRingHom ℝ) =
      (r : ℝ) • M.map (Int.castRingHom ℝ) := fun M => by
    ext i j
    simp [Matrix.smul_apply, -zsmul_eq_mul]
  have h' : ∀ M : Matrix (Fin s) (Fin s) ℝ, ((r : ℝ) • M).map Complex.ofRealHom =
      (r : ℂ) • M.map Complex.ofRealHom := fun M => by ext i j; simp
  simp only [intRep, cpxRep, h, smul_comm _ (r : ℝ), map_smul, h', smul_comm Complex.I, ← smul_add]
  exact Int.cast_smul_eq_zsmul ℂ _ _

/-- The value of `intRep S` at `0`. -/
theorem intRep_zero : intRep S 0 0 = 0 := by
  have := intRep_smul (S := S) 0 0 0
  rwa [zero_smul, zero_smul] at this

/-- The adjoint of a value of `intRep S`. -/
theorem star_intRep (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X) {a b : Matrix (Fin 5) (Fin 5) ℤ}
    (ha : aᵀ = -a) (hb : bᵀ = -b) : star (intRep S a b) = intRep S (-a) b := by
  have h : ∀ {M : Matrix (Fin 5) (Fin 5) ℤ}, Mᵀ = -M → ((1 / 2 : ℝ) • M.map (Int.castRingHom ℝ))ᵀ =
      -((1 / 2 : ℝ) • M.map (Int.castRingHom ℝ)) := fun {M} hM => by
    rw [transpose_smul, ← transpose_map, hM, ← smul_neg]
    congr 1
  rw [intRep, star_cpxRep hT (h ha) (h hb), intRep]
  congr 1
  rw [← smul_neg]
  congr 1

/-- The commutator of two values of `intRep S`, if the commutator of the integral matrices is
`2 (a'' + i b'')`. -/
theorem intRep_comm (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X)
    {a b a' b' : Matrix (Fin 5) (Fin 5) ℤ} (a'' b'' : Matrix (Fin 5) (Fin 5) ℤ)
    (ha : aᵀ = -a) (hb : bᵀ = -b) (ha' : a'ᵀ = -a') (hb' : b'ᵀ = -b')
    (h1 : (a * a' - a' * a) - (b * b' - b' * b) = 2 • a'')
    (h2 : (a * b' - b' * a) + (b * a' - a' * b) = 2 • b'') :
    intRep S a b * intRep S a' b' = intRep S a' b' * intRep S a b + intRep S a'' b'' := by
  have h : ∀ {M : Matrix (Fin 5) (Fin 5) ℤ}, Mᵀ = -M → ((1 / 2 : ℝ) • M.map (Int.castRingHom ℝ))ᵀ =
      -((1 / 2 : ℝ) • M.map (Int.castRingHom ℝ)) := fun {M} hM => by
    rw [transpose_smul, ← transpose_map, hM, ← smul_neg]
    congr 1
  have h3 : ∀ M N : Matrix (Fin 5) (Fin 5) ℤ, (1 / 2 : ℝ) • M.map (Int.castRingHom ℝ) *
      (1 / 2 : ℝ) • N.map (Int.castRingHom ℝ) = (1 / 4 : ℝ) • (M * N).map (Int.castRingHom ℝ) :=
    fun M N => by
      rw [smul_mul_smul_comm, Matrix.map_mul]
      norm_num
  have h4 : ∀ {M N : Matrix (Fin 5) (Fin 5) ℤ}, M = 2 • N →
      (1 / 4 : ℝ) • M.map (Int.castRingHom ℝ) = (1 / 2 : ℝ) • N.map (Int.castRingHom ℝ) :=
    fun {M N} hM => by
    rw [hM]
    ext i j
    simp [Matrix.smul_apply, -nsmul_eq_mul]
    ring
  rw [intRep, intRep, cpxRep_comm hbr (h ha) (h hb) (h ha') (h hb')]
  simp only [h3, ← smul_sub, ← smul_add]
  congr 1
  rw [intRep, ← h4 h1, ← h4 h2]
  congr 2 <;>
    simp only [Matrix.map_sub _ (map_sub (Int.castRingHom ℝ)),
      Matrix.map_add _ (map_add (Int.castRingHom ℝ))]

/-- The relation `T₁T₂` of `IsSoFiveFrame`. -/
private theorem rel_T₁T₂
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (t₁ 0) (t₁ 1) * intRep S (t₂ 0) (t₂ 1) =
      intRep S (t₂ 0) (t₂ 1) * intRep S (t₁ 0) (t₁ 1) := by
  have e := intRep_comm hbr (a := (t₁ 0)) (b := (t₁ 1)) (a' := (t₂ 0)) (b' := (t₂ 1))
    0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rwa [intRep_zero, add_zero] at e

/-- The relation `T₁E₁` of `IsSoFiveFrame`. -/
private theorem rel_T₁E₁
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (t₁ 0) (t₁ 1) * intRep S (e₁ 0) (e₁ 1) =
      intRep S (e₁ 0) (e₁ 1) * intRep S (t₁ 0) (t₁ 1) + intRep S (e₁ 0) (e₁ 1) := by
  have e := intRep_comm hbr (a := (t₁ 0)) (b := (t₁ 1)) (a' := (e₁ 0)) (b' := (e₁ 1))
    (e₁ 0) (e₁ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact e

/-- The relation `T₁E₂` of `IsSoFiveFrame`. -/
private theorem rel_T₁E₂
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (t₁ 0) (t₁ 1) * intRep S (e₂ 0) (e₂ 1) =
      intRep S (e₂ 0) (e₂ 1) * intRep S (t₁ 0) (t₁ 1) := by
  have e := intRep_comm hbr (a := (t₁ 0)) (b := (t₁ 1)) (a' := (e₂ 0)) (b' := (e₂ 1))
    0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rwa [intRep_zero, add_zero] at e

/-- The relation `T₁E₃` of `IsSoFiveFrame`. -/
private theorem rel_T₁E₃
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (t₁ 0) (t₁ 1) * intRep S (e₃ 0) (e₃ 1) =
      intRep S (e₃ 0) (e₃ 1) * intRep S (t₁ 0) (t₁ 1) + intRep S (e₃ 0) (e₃ 1) := by
  have e := intRep_comm hbr (a := (t₁ 0)) (b := (t₁ 1)) (a' := (e₃ 0)) (b' := (e₃ 1))
    (e₃ 0) (e₃ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact e

/-- The relation `T₁E₄` of `IsSoFiveFrame`. -/
private theorem rel_T₁E₄
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (t₁ 0) (t₁ 1) * intRep S (e₄ 0) (e₄ 1) =
      intRep S (e₄ 0) (e₄ 1) * intRep S (t₁ 0) (t₁ 1) + intRep S (e₄ 0) (e₄ 1) := by
  have e := intRep_comm hbr (a := (t₁ 0)) (b := (t₁ 1)) (a' := (e₄ 0)) (b' := (e₄ 1))
    (e₄ 0) (e₄ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact e

/-- The relation `T₂E₁` of `IsSoFiveFrame`. -/
private theorem rel_T₂E₁
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (t₂ 0) (t₂ 1) * intRep S (e₁ 0) (e₁ 1) =
      intRep S (e₁ 0) (e₁ 1) * intRep S (t₂ 0) (t₂ 1) - intRep S (e₁ 0) (e₁ 1) := by
  have e := intRep_comm hbr (a := (t₂ 0)) (b := (t₂ 1)) (a' := (e₁ 0)) (b' := (e₁ 1))
    ((-1 : ℤ) • e₁ 0) ((-1 : ℤ) • e₁ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [intRep_smul] at e
  rw [e]
  noncomm_ring

/-- The relation `T₂E₂` of `IsSoFiveFrame`. -/
private theorem rel_T₂E₂
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (t₂ 0) (t₂ 1) * intRep S (e₂ 0) (e₂ 1) =
      intRep S (e₂ 0) (e₂ 1) * intRep S (t₂ 0) (t₂ 1) + intRep S (e₂ 0) (e₂ 1) := by
  have e := intRep_comm hbr (a := (t₂ 0)) (b := (t₂ 1)) (a' := (e₂ 0)) (b' := (e₂ 1))
    (e₂ 0) (e₂ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact e

/-- The relation `T₂E₃` of `IsSoFiveFrame`. -/
private theorem rel_T₂E₃
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (t₂ 0) (t₂ 1) * intRep S (e₃ 0) (e₃ 1) =
      intRep S (e₃ 0) (e₃ 1) * intRep S (t₂ 0) (t₂ 1) + intRep S (e₃ 0) (e₃ 1) := by
  have e := intRep_comm hbr (a := (t₂ 0)) (b := (t₂ 1)) (a' := (e₃ 0)) (b' := (e₃ 1))
    (e₃ 0) (e₃ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact e

/-- The relation `T₂E₄` of `IsSoFiveFrame`. -/
private theorem rel_T₂E₄
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (t₂ 0) (t₂ 1) * intRep S (e₄ 0) (e₄ 1) =
      intRep S (e₄ 0) (e₄ 1) * intRep S (t₂ 0) (t₂ 1) := by
  have e := intRep_comm hbr (a := (t₂ 0)) (b := (t₂ 1)) (a' := (e₄ 0)) (b' := (e₄ 1))
    0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rwa [intRep_zero, add_zero] at e

/-- The relation `E₁E₂` of `IsSoFiveFrame`. -/
private theorem rel_E₁E₂
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₁ 0) (e₁ 1) * intRep S (e₂ 0) (e₂ 1) =
      intRep S (e₂ 0) (e₂ 1) * intRep S (e₁ 0) (e₁ 1) + intRep S (e₄ 0) (e₄ 1) := by
  have e := intRep_comm hbr (a := (e₁ 0)) (b := (e₁ 1)) (a' := (e₂ 0)) (b' := (e₂ 1))
    (e₄ 0) (e₄ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact e

/-- The relation `E₂E₄` of `IsSoFiveFrame`. -/
private theorem rel_E₂E₄
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₂ 0) (e₂ 1) * intRep S (e₄ 0) (e₄ 1) =
      intRep S (e₄ 0) (e₄ 1) * intRep S (e₂ 0) (e₂ 1) + 2 * intRep S (e₃ 0) (e₃ 1) := by
  have e := intRep_comm hbr (a := (e₂ 0)) (b := (e₂ 1)) (a' := (e₄ 0)) (b' := (e₄ 1))
    ((2 : ℤ) • e₃ 0) ((2 : ℤ) • e₃ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [intRep_smul] at e
  rw [e]
  noncomm_ring

/-- The relation `E₁E₃` of `IsSoFiveFrame`. -/
private theorem rel_E₁E₃
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₁ 0) (e₁ 1) * intRep S (e₃ 0) (e₃ 1) =
      intRep S (e₃ 0) (e₃ 1) * intRep S (e₁ 0) (e₁ 1) := by
  have e := intRep_comm hbr (a := (e₁ 0)) (b := (e₁ 1)) (a' := (e₃ 0)) (b' := (e₃ 1))
    0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rwa [intRep_zero, add_zero] at e

/-- The relation `E₁E₄` of `IsSoFiveFrame`. -/
private theorem rel_E₁E₄
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₁ 0) (e₁ 1) * intRep S (e₄ 0) (e₄ 1) =
      intRep S (e₄ 0) (e₄ 1) * intRep S (e₁ 0) (e₁ 1) := by
  have e := intRep_comm hbr (a := (e₁ 0)) (b := (e₁ 1)) (a' := (e₄ 0)) (b' := (e₄ 1))
    0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rwa [intRep_zero, add_zero] at e

/-- The relation `E₂E₃` of `IsSoFiveFrame`. -/
private theorem rel_E₂E₃
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₂ 0) (e₂ 1) * intRep S (e₃ 0) (e₃ 1) =
      intRep S (e₃ 0) (e₃ 1) * intRep S (e₂ 0) (e₂ 1) := by
  have e := intRep_comm hbr (a := (e₂ 0)) (b := (e₂ 1)) (a' := (e₃ 0)) (b' := (e₃ 1))
    0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rwa [intRep_zero, add_zero] at e

/-- The relation `E₃E₄` of `IsSoFiveFrame`. -/
private theorem rel_E₃E₄
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₃ 0) (e₃ 1) * intRep S (e₄ 0) (e₄ 1) =
      intRep S (e₄ 0) (e₄ 1) * intRep S (e₃ 0) (e₃ 1) := by
  have e := intRep_comm hbr (a := (e₃ 0)) (b := (e₃ 1)) (a' := (e₄ 0)) (b' := (e₄ 1))
    0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rwa [intRep_zero, add_zero] at e

/-- The relation `E₁F₁` of `IsSoFiveFrame`. -/
private theorem rel_E₁F₁
    (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X)
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₁ 0) (e₁ 1) * star (intRep S (e₁ 0) (e₁ 1)) =
      star (intRep S (e₁ 0) (e₁ 1)) * intRep S (e₁ 0) (e₁ 1) + intRep S (t₁ 0) (t₁ 1) -
        intRep S (t₂ 0) (t₂ 1) := by
  rw [star_intRep hT (by decide) (by decide)]
  have e := intRep_comm hbr (a := (e₁ 0)) (b := (e₁ 1)) (a' := (-e₁ 0)) (b' := (e₁ 1))
    (t₁ 0 + (-1 : ℤ) • t₂ 0) (t₁ 1 + (-1 : ℤ) • t₂ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [intRep_add, intRep_smul] at e
  rw [e]
  noncomm_ring

/-- The relation `E₂F₂` of `IsSoFiveFrame`. -/
private theorem rel_E₂F₂
    (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X)
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₂ 0) (e₂ 1) * star (intRep S (e₂ 0) (e₂ 1)) =
      star (intRep S (e₂ 0) (e₂ 1)) * intRep S (e₂ 0) (e₂ 1) + 2 * intRep S (t₂ 0) (t₂ 1) := by
  rw [star_intRep hT (by decide) (by decide)]
  have e := intRep_comm hbr (a := (e₂ 0)) (b := (e₂ 1)) (a' := (-e₂ 0)) (b' := (e₂ 1))
    ((2 : ℤ) • t₂ 0) ((2 : ℤ) • t₂ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [intRep_smul] at e
  rw [e]
  noncomm_ring

/-- The relation `E₃F₃` of `IsSoFiveFrame`. -/
private theorem rel_E₃F₃
    (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X)
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₃ 0) (e₃ 1) * star (intRep S (e₃ 0) (e₃ 1)) =
      star (intRep S (e₃ 0) (e₃ 1)) * intRep S (e₃ 0) (e₃ 1) + intRep S (t₁ 0) (t₁ 1) +
        intRep S (t₂ 0) (t₂ 1) := by
  rw [star_intRep hT (by decide) (by decide)]
  have e := intRep_comm hbr (a := (e₃ 0)) (b := (e₃ 1)) (a' := (-e₃ 0)) (b' := (e₃ 1))
    (t₁ 0 + t₂ 0) (t₁ 1 + t₂ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [e, intRep_add, add_assoc]

/-- The relation `E₄F₄` of `IsSoFiveFrame`. -/
private theorem rel_E₄F₄
    (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X)
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₄ 0) (e₄ 1) * star (intRep S (e₄ 0) (e₄ 1)) =
      star (intRep S (e₄ 0) (e₄ 1)) * intRep S (e₄ 0) (e₄ 1) + 2 * intRep S (t₁ 0) (t₁ 1) := by
  rw [star_intRep hT (by decide) (by decide)]
  have e := intRep_comm hbr (a := (e₄ 0)) (b := (e₄ 1)) (a' := (-e₄ 0)) (b' := (e₄ 1))
    ((2 : ℤ) • t₁ 0) ((2 : ℤ) • t₁ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [intRep_smul] at e
  rw [e]
  noncomm_ring

/-- The relation `E₁F₂` of `IsSoFiveFrame`. -/
private theorem rel_E₁F₂
    (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X)
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₁ 0) (e₁ 1) * star (intRep S (e₂ 0) (e₂ 1)) =
      star (intRep S (e₂ 0) (e₂ 1)) * intRep S (e₁ 0) (e₁ 1) := by
  rw [star_intRep hT (by decide) (by decide)]
  have e := intRep_comm hbr (a := (e₁ 0)) (b := (e₁ 1)) (a' := (-e₂ 0)) (b' := (e₂ 1))
    0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rwa [intRep_zero, add_zero] at e

/-- The relation `E₁F₃` of `IsSoFiveFrame`. -/
private theorem rel_E₁F₃
    (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X)
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₁ 0) (e₁ 1) * star (intRep S (e₃ 0) (e₃ 1)) =
      star (intRep S (e₃ 0) (e₃ 1)) * intRep S (e₁ 0) (e₁ 1) := by
  rw [star_intRep hT (by decide) (by decide)]
  have e := intRep_comm hbr (a := (e₁ 0)) (b := (e₁ 1)) (a' := (-e₃ 0)) (b' := (e₃ 1))
    0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rwa [intRep_zero, add_zero] at e

/-- The relation `E₄F₁` of `IsSoFiveFrame`. -/
private theorem rel_E₄F₁
    (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X)
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₄ 0) (e₄ 1) * star (intRep S (e₁ 0) (e₁ 1)) =
      star (intRep S (e₁ 0) (e₁ 1)) * intRep S (e₄ 0) (e₄ 1) - intRep S (e₂ 0) (e₂ 1) := by
  rw [star_intRep hT (by decide) (by decide)]
  have e := intRep_comm hbr (a := (e₄ 0)) (b := (e₄ 1)) (a' := (-e₁ 0)) (b' := (e₁ 1))
    ((-1 : ℤ) • e₂ 0) ((-1 : ℤ) • e₂ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [intRep_smul] at e
  rw [e]
  noncomm_ring

/-- The relation `E₃F₂` of `IsSoFiveFrame`. -/
private theorem rel_E₃F₂
    (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X)
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₃ 0) (e₃ 1) * star (intRep S (e₂ 0) (e₂ 1)) =
      star (intRep S (e₂ 0) (e₂ 1)) * intRep S (e₃ 0) (e₃ 1) - intRep S (e₄ 0) (e₄ 1) := by
  rw [star_intRep hT (by decide) (by decide)]
  have e := intRep_comm hbr (a := (e₃ 0)) (b := (e₃ 1)) (a' := (-e₂ 0)) (b' := (e₂ 1))
    ((-1 : ℤ) • e₄ 0) ((-1 : ℤ) • e₄ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [intRep_smul] at e
  rw [e]
  noncomm_ring

/-- The relation `E₄F₂` of `IsSoFiveFrame`. -/
private theorem rel_E₄F₂
    (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X)
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₄ 0) (e₄ 1) * star (intRep S (e₂ 0) (e₂ 1)) =
      star (intRep S (e₂ 0) (e₂ 1)) * intRep S (e₄ 0) (e₄ 1) + 2 * intRep S (e₁ 0) (e₁ 1) := by
  rw [star_intRep hT (by decide) (by decide)]
  have e := intRep_comm hbr (a := (e₄ 0)) (b := (e₄ 1)) (a' := (-e₂ 0)) (b' := (e₂ 1))
    ((2 : ℤ) • e₁ 0) ((2 : ℤ) • e₁ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [intRep_smul] at e
  rw [e]
  noncomm_ring

/-- The relation `E₃F₄` of `IsSoFiveFrame`. -/
private theorem rel_E₃F₄
    (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X)
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    intRep S (e₃ 0) (e₃ 1) * star (intRep S (e₄ 0) (e₄ 1)) =
      star (intRep S (e₄ 0) (e₄ 1)) * intRep S (e₃ 0) (e₃ 1) + intRep S (e₂ 0) (e₂ 1) := by
  rw [star_intRep hT (by decide) (by decide)]
  have e := intRep_comm hbr (a := (e₃ 0)) (b := (e₃ 1)) (a' := (-e₄ 0)) (b' := (e₄ 1))
    (e₂ 0) (e₂ 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact e

/-- **The root basis of a real orthogonal representation of `so(5)`.** -/
theorem isSoFiveFrame_intRep (hT : ∀ X, Xᵀ = -X → (S X)ᵀ = -S X)
    (hbr : ∀ X Y, Xᵀ = -X → Yᵀ = -Y → S (X * Y - Y * X) = S X * S Y - S Y * S X) :
    IsSoFiveFrame (intRep S (t₁ 0) (t₁ 1)) (intRep S (t₂ 0) (t₂ 1)) (intRep S (e₁ 0) (e₁ 1))
      (intRep S (e₂ 0) (e₂ 1)) (intRep S (e₃ 0) (e₃ 1)) (intRep S (e₄ 0) (e₄ 1)) where
  star_T₁ := by rw [star_intRep hT (by decide) (by decide), show -t₁ 0 = t₁ 0 by decide]
  star_T₂ := by rw [star_intRep hT (by decide) (by decide), show -t₂ 0 = t₂ 0 by decide]
  T₁T₂ := rel_T₁T₂ hbr
  T₁E₁ := rel_T₁E₁ hbr
  T₁E₂ := rel_T₁E₂ hbr
  T₁E₃ := rel_T₁E₃ hbr
  T₁E₄ := rel_T₁E₄ hbr
  T₂E₁ := rel_T₂E₁ hbr
  T₂E₂ := rel_T₂E₂ hbr
  T₂E₃ := rel_T₂E₃ hbr
  T₂E₄ := rel_T₂E₄ hbr
  E₁E₂ := rel_E₁E₂ hbr
  E₂E₄ := rel_E₂E₄ hbr
  E₁E₃ := rel_E₁E₃ hbr
  E₁E₄ := rel_E₁E₄ hbr
  E₂E₃ := rel_E₂E₃ hbr
  E₃E₄ := rel_E₃E₄ hbr
  E₁F₁ := rel_E₁F₁ hT hbr
  E₂F₂ := rel_E₂F₂ hT hbr
  E₃F₃ := rel_E₃F₃ hT hbr
  E₄F₄ := rel_E₄F₄ hT hbr
  E₁F₂ := rel_E₁F₂ hT hbr
  E₁F₃ := rel_E₁F₃ hT hbr
  E₄F₁ := rel_E₄F₁ hT hbr
  E₃F₂ := rel_E₃F₂ hT hbr
  E₄F₂ := rel_E₄F₂ hT hbr
  E₃F₄ := rel_E₃F₄ hT hbr

end Matrix
