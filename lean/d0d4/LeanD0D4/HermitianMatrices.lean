/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.Colour

/-!
# The Lie algebra `u(k)` and the matrices of the hypermultiplets

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

`u(k)` is the real space of the Hermitian `k × k` matrices with the scalar product `tr(x y)` and the
bracket `-i [x, y]`. One matrix `y_M` of the hypermultiplets is a Hermitian `(k + N) × (k + N)`
matrix which is `0` in the `N × N` block and has trace `0` in the `k × k` block; the off-diagonal
block contains the strings between the D0-branes and the D4-branes.

  * `CMat n`, `CMat.toMat`       complex matrices as a Euclidean space
  * `UAlg k`, `HypMat k N`       the two spaces
  * `d4Colour`                   the Lie algebra `u(k)` with its action on the matrices `y`
  * `d4Colour_mom`               the moment map is the `k × k` block of `-i [y, y']`
  * `stringPart`, `stringJ`      the off-diagonal part of `y`, and its multiplication by `i`

Paper: papers/one-bound-state, Section 2.
-/

open Finset InnerProductSpace
open scoped Matrix

namespace LeanD0D4

noncomputable section

/-- Complex matrices with the scalar product `Re tr(Aᴴ B)`. -/
abbrev CMat (n : Type*) [Fintype n] := EuclideanSpace ℂ (n × n)

namespace CMat

variable {n : Type*} [Fintype n]

/-- The matrix. -/
def toMat : CMat n →ₗ[ℝ] Matrix n n ℂ where
  toFun A := Matrix.of fun i j => A (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The vector of the entries of a matrix. -/
def ofMat (A : Matrix n n ℂ) : CMat n := WithLp.toLp 2 fun p => A p.1 p.2

theorem toMat_injective : Function.Injective (toMat (n := n)) := fun A B h => by
  ext p
  exact congrFun (congrFun h p.1) p.2

/-- The scalar product is `Re tr(Aᴴ B)`. -/
theorem inner_eq (A B : CMat n) : ⟪A, B⟫_ℝ = (A.toMatᴴ * B.toMat).trace.re := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, sum_comm, Matrix.trace, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.inner, Matrix.conjTranspose_apply, mul_comm]
  rfl

end CMat

/-! ### Commutators -/

section commutator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The bracket `-i [X, Y]`. -/
def comm (X Y : Matrix n n ℂ) : Matrix n n ℂ := (-Complex.I) • (X * Y - Y * X)

theorem comm_add_left (X X' Y : Matrix n n ℂ) : comm (X + X') Y = comm X Y + comm X' Y := by
  simp only [comm, add_mul, mul_add]
  module

theorem comm_add_right (X Y Y' : Matrix n n ℂ) : comm X (Y + Y') = comm X Y + comm X Y' := by
  simp only [comm, add_mul, mul_add]
  module

theorem comm_smul_left (c : ℝ) (X Y : Matrix n n ℂ) : comm (c • X) Y = c • comm X Y := by
  simp only [comm, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_comm c]

theorem comm_smul_right (c : ℝ) (X Y : Matrix n n ℂ) : comm X (c • Y) = c • comm X Y := by
  simp only [comm, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_comm c]

theorem comm_self (X : Matrix n n ℂ) : comm X X = 0 := by
  rw [comm, sub_self, smul_zero]

/-- The Jacobi identity. -/
theorem comm_jacobi (X Y Z : Matrix n n ℂ) :
    comm (comm X Y) Z = comm X (comm Y Z) - comm Y (comm X Z) := by
  simp only [comm, Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul, mul_assoc]
  module

theorem isHermitian_comm {X Y : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (comm X Y).IsHermitian := by
  rw [Matrix.IsHermitian, comm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX.eq, hY.eq, star_neg, Complex.star_def,
    Complex.conj_I]
  module

theorem trace_comm (X Y : Matrix n n ℂ) : (comm X Y).trace = 0 := by
  rw [comm, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]

/-- `-i [X, ·]` is skew for the scalar product `Re tr(Yᴴ Z)`, if `X` is Hermitian. -/
theorem trace_comm_mul {X : Matrix n n ℂ} (hX : X.IsHermitian) (Y Z : Matrix n n ℂ) :
    ((comm X Y)ᴴ * Z).trace = -(Yᴴ * comm X Z).trace := by
  have h1 : (Yᴴ * Z * X).trace = (X * Yᴴ * Z).trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc]
  simp only [comm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    hX.eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, sub_mul, mul_sub, Matrix.trace_sub, ← mul_assoc, h1, smul_eq_mul]
  ring

end commutator

/-! ### The two spaces -/

/-- `u(k)`: the Hermitian matrices. -/
def uSub (k : ℕ) : Submodule ℝ (CMat (Fin k)) where
  carrier := {A | A.toMat.IsHermitian}
  add_mem' h h' := by
    rw [Set.mem_ofPred_eq, map_add]
    exact Matrix.IsHermitian.add h h'
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero]
    exact Matrix.isHermitian_zero
  smul_mem' c A h := by
    rw [Set.mem_ofPred_eq, map_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial]
    exact congrArg _ h

/-- The same space as a type of its own, so that the instances are found at once. -/
def UAlg (k : ℕ) : Type := ↥(uSub k)

instance (k : ℕ) : NormedAddCommGroup (UAlg k) := inferInstanceAs (NormedAddCommGroup ↥(uSub k))
instance (k : ℕ) : InnerProductSpace ℝ (UAlg k) := inferInstanceAs (InnerProductSpace ℝ ↥(uSub k))
instance (k : ℕ) : FiniteDimensional ℝ (UAlg k) := inferInstanceAs (FiniteDimensional ℝ ↥(uSub k))

/-- The space of one matrix `y_M` of the hypermultiplets: Hermitian `(k + N) × (k + N)` matrices,
zero in the block of the flavour, traceless in the block of `u(k)`. -/
def hypSub (k N : ℕ) : Submodule ℝ (CMat (Fin k ⊕ Fin N)) where
  carrier := {A | A.toMat.IsHermitian ∧ A.toMat.toBlocks₂₂ = 0 ∧ A.toMat.toBlocks₁₁.trace = 0}
  add_mem' h h' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add]
      exact Matrix.IsHermitian.add h.1 h'.1
    · rw [map_add]
      exact (congrArg₂ (· + ·) h.2.1 h'.2.1).trans (add_zero _)
    · rw [map_add]
      exact (Matrix.trace_add _ _).trans ((congrArg₂ (· + ·) h.2.2 h'.2.2).trans (add_zero _))
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero]
    exact ⟨Matrix.isHermitian_zero, rfl, Matrix.trace_zero _ _⟩
  smul_mem' c A h := by
    refine ⟨?_, ?_, ?_⟩
    · rw [map_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial]
      exact congrArg _ h.1
    · rw [map_smul]
      exact (congrArg (c • ·) h.2.1).trans (smul_zero _)
    · rw [map_smul]
      exact (Matrix.trace_smul _ _).trans ((congrArg (c • ·) h.2.2).trans (smul_zero _))

/-- The same space as a type of its own, so that the instances are found at once. -/
def HypMat (k N : ℕ) : Type := ↥(hypSub k N)

instance (k N : ℕ) : NormedAddCommGroup (HypMat k N) :=
  inferInstanceAs (NormedAddCommGroup ↥(hypSub k N))
instance (k N : ℕ) : InnerProductSpace ℝ (HypMat k N) :=
  inferInstanceAs (InnerProductSpace ℝ ↥(hypSub k N))
instance (k N : ℕ) : FiniteDimensional ℝ (HypMat k N) :=
  inferInstanceAs (FiniteDimensional ℝ ↥(hypSub k N))

variable {k N : ℕ}

namespace UAlg

/-- The matrix of an element of `u(k)`. -/
def mat : UAlg k →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ := CMat.toMat ∘ₗ (uSub k).subtype

/-- The element of `u(k)` with a given matrix. -/
def mk (A : Matrix (Fin k) (Fin k) ℂ) (h : A.IsHermitian) : UAlg k := ⟨CMat.ofMat A, h⟩

@[simp]
theorem mat_mk (A : Matrix (Fin k) (Fin k) ℂ) (h : A.IsHermitian) : (mk A h).mat = A := rfl

theorem isHermitian (x : UAlg k) : x.mat.IsHermitian := x.2

theorem ext {x y : UAlg k} (h : x.mat = y.mat) : x = y :=
  Subtype.ext (CMat.toMat_injective h)

theorem inner_eq (x y : UAlg k) : ⟪x, y⟫_ℝ = (x.matᴴ * y.mat).trace.re := CMat.inner_eq x.1 y.1

end UAlg

namespace HypMat

/-- The matrix `y` of size `k + N`. -/
def mat : HypMat k N →ₗ[ℝ] Matrix (Fin k ⊕ Fin N) (Fin k ⊕ Fin N) ℂ :=
  CMat.toMat ∘ₗ (hypSub k N).subtype

/-- The element with a given matrix. -/
def mk (A : Matrix (Fin k ⊕ Fin N) (Fin k ⊕ Fin N) ℂ) (h1 : A.IsHermitian)
    (h2 : A.toBlocks₂₂ = 0) (h3 : A.toBlocks₁₁.trace = 0) : HypMat k N := ⟨CMat.ofMat A, h1, h2, h3⟩

@[simp]
theorem mat_mk (A : Matrix (Fin k ⊕ Fin N) (Fin k ⊕ Fin N) ℂ) (h1 : A.IsHermitian)
    (h2 : A.toBlocks₂₂ = 0) (h3 : A.toBlocks₁₁.trace = 0) : (mk A h1 h2 h3).mat = A := rfl

theorem isHermitian (y : HypMat k N) : y.mat.IsHermitian := y.2.1

theorem toBlocks₂₂ (y : HypMat k N) : y.mat.toBlocks₂₂ = 0 := y.2.2.1

theorem ext {x y : HypMat k N} (h : x.mat = y.mat) : x = y :=
  Subtype.ext (CMat.toMat_injective h)

theorem inner_eq (x y : HypMat k N) : ⟪x, y⟫_ℝ = (x.matᴴ * y.mat).trace.re := CMat.inner_eq x.1 y.1

/-- `y` in blocks: `Y`, the strings `f`, and `fᴴ`. -/
theorem mat_eq (y : HypMat k N) :
    y.mat = Matrix.fromBlocks y.mat.toBlocks₁₁ y.mat.toBlocks₁₂ y.mat.toBlocks₁₂ᴴ 0 := by
  have h := Matrix.isHermitian_fromBlocks_iff.1
    ((Matrix.fromBlocks_toBlocks y.mat).symm ▸ y.isHermitian)
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks y.mat, y.toBlocks₂₂, ← h.2.1]

end HypMat

/-! ### The action of `u(k)` -/

/-- The block matrix `x ⊕ 0`. -/
def upper (N : ℕ) : Matrix (Fin k) (Fin k) ℂ →ₗ[ℝ] Matrix (Fin k ⊕ Fin N) (Fin k ⊕ Fin N) ℂ where
  toFun x := Matrix.fromBlocks x 0 0 0
  map_add' x y := by simp [Matrix.fromBlocks_add]
  map_smul' c x := by simp [Matrix.fromBlocks_smul]

theorem isHermitian_upper {x : Matrix (Fin k) (Fin k) ℂ} (hx : x.IsHermitian) :
    (upper N x).IsHermitian :=
  Matrix.isHermitian_fromBlocks_iff.2 ⟨hx, by simp, by simp, Matrix.isHermitian_zero⟩

/-- `-i [x ⊕ 0, y]` in blocks. -/
theorem comm_upper (x Y : Matrix (Fin k) (Fin k) ℂ) (f : Matrix (Fin k) (Fin N) ℂ)
    (f' : Matrix (Fin N) (Fin k) ℂ) (D : Matrix (Fin N) (Fin N) ℂ) :
    comm (upper N x) (Matrix.fromBlocks Y f f' D) =
      Matrix.fromBlocks (comm x Y) ((-Complex.I) • (x * f)) (Complex.I • (f' * x)) 0 := by
  simp [comm, upper, Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add, Matrix.fromBlocks_smul, add_comm]

theorem comm_upper_upper (x y : Matrix (Fin k) (Fin k) ℂ) :
    comm (upper N x) (upper N y) = upper N (comm x y) := by
  have h := comm_upper (N := N) x y 0 0 0
  simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero] at h
  exact h

/-- `tr((x ⊕ 0) A)` contains only the block of `u(k)`. -/
theorem trace_upper_mul (x : Matrix (Fin k) (Fin k) ℂ)
    (A : Matrix (Fin k ⊕ Fin N) (Fin k ⊕ Fin N) ℂ) :
    ((upper N x)ᴴ * A).trace = (xᴴ * A.toBlocks₁₁).trace := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks A]
  simp [upper, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.trace_fromBlocks]

/-- The action of `u(k)` on the matrices of the hypermultiplets: `-i [x ⊕ 0, y]`. -/
def hypAct (x : UAlg k) (y : HypMat k N) : HypMat k N :=
  HypMat.mk (comm (upper N x.mat) y.mat)
    (isHermitian_comm (isHermitian_upper x.isHermitian) y.isHermitian)
    (by rw [y.mat_eq, comm_upper, Matrix.toBlocks_fromBlocks₂₂])
    (by rw [y.mat_eq, comm_upper, Matrix.toBlocks_fromBlocks₁₁, trace_comm])

/-- `u(k)` with the bracket `-i [x, y]`, acting on the matrices `y` by `-i [x ⊕ 0, y]`. -/
def d4Colour (k N : ℕ) : ColourData (UAlg k) (HypMat k N) where
  br := LinearMap.mk₂ ℝ
    (fun x y => UAlg.mk (comm x.mat y.mat) (isHermitian_comm x.isHermitian y.isHermitian))
    (fun x x' y => UAlg.ext (by simp [comm_add_left]))
    (fun c x y => UAlg.ext (by simp [comm_smul_left]))
    (fun x y y' => UAlg.ext (by simp [comm_add_right]))
    (fun c x y => UAlg.ext (by simp [comm_smul_right]))
  br_self x := UAlg.ext (by simp [comm_self])
  inner_br x y z := by
    rw [UAlg.inner_eq, UAlg.inner_eq, ← Complex.neg_re]
    exact congrArg Complex.re (trace_comm_mul x.isHermitian y.mat z.mat)
  jacobi x y z := UAlg.ext (by
    rw [map_sub]
    exact comm_jacobi x.mat y.mat z.mat)
  act := LinearMap.mk₂ ℝ hypAct
    (fun x x' y => HypMat.ext (by simp [hypAct, comm_add_left]))
    (fun c x y => HypMat.ext (by simp [hypAct, comm_smul_left]))
    (fun x y y' => HypMat.ext (by simp [hypAct, comm_add_right]))
    (fun c x y => HypMat.ext (by simp [hypAct, comm_smul_right]))
  act_br x y v := HypMat.ext (by
    rw [map_sub]
    change comm (upper N (comm x.mat y.mat)) v.mat = _
    rw [← comm_upper_upper]
    exact comm_jacobi _ _ _)
  inner_act x v w := by
    rw [HypMat.inner_eq, HypMat.inner_eq, ← Complex.neg_re]
    exact congrArg Complex.re (trace_comm_mul (isHermitian_upper x.isHermitian) v.mat w.mat)

@[simp]
theorem mat_d4Colour_br (x y : UAlg k) : ((d4Colour k N).br x y).mat = comm x.mat y.mat := rfl

@[simp]
theorem mat_d4Colour_act (x : UAlg k) (y : HypMat k N) :
    ((d4Colour k N).act x y).mat = comm (upper N x.mat) y.mat := rfl

/-- **The moment map** is the projection of the commutator: the `k × k` block of `-i [y, y']`. -/
theorem d4Colour_mom (y y' : HypMat k N) :
    ((d4Colour k N).mom y y').mat = (comm y.mat y'.mat).toBlocks₁₁ := by
  have h1 : ((comm y.mat y'.mat).toBlocks₁₁).IsHermitian := by
    have h := isHermitian_comm y.isHermitian y'.isHermitian
    rw [← Matrix.fromBlocks_toBlocks (comm y.mat y'.mat)] at h
    exact (Matrix.isHermitian_fromBlocks_iff.1 h).1
  have h2 := (d4Colour k N).mom_eq_of_inner (v := y) (w := y') (t := UAlg.mk _ h1) fun T => by
    rw [UAlg.inner_eq, HypMat.inner_eq, UAlg.mat_mk, ← trace_upper_mul, mat_d4Colour_act]
    have h3 := trace_comm_mul y.isHermitian (upper N T.mat) y'.mat
    rw [show comm (upper N T.mat) y.mat = -comm y.mat (upper N T.mat) by
      simp only [comm]
      module, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, h3, neg_neg]
  rw [h2, UAlg.mat_mk]

/-! ### The strings -/

/-- The element of `HypMat k N` with the strings `f`, zero in the block of `u(k)`. -/
def offDiag : Matrix (Fin k) (Fin N) ℂ →ₗ[ℝ] HypMat k N where
  toFun f := HypMat.mk (Matrix.fromBlocks 0 f fᴴ 0) (Matrix.isHermitian_fromBlocks_iff.2
    ⟨Matrix.isHermitian_zero, rfl, Matrix.conjTranspose_conjTranspose f, Matrix.isHermitian_zero⟩)
    (Matrix.toBlocks_fromBlocks₂₂ _ _ _ _)
    (by rw [Matrix.toBlocks_fromBlocks₁₁, Matrix.trace_zero])
  map_add' f f' := HypMat.ext (by
    rw [map_add]
    change Matrix.fromBlocks 0 (f + f') (f + f')ᴴ 0 =
      Matrix.fromBlocks 0 f fᴴ 0 + Matrix.fromBlocks 0 f' f'ᴴ 0
    rw [Matrix.fromBlocks_add, Matrix.conjTranspose_add, add_zero, add_zero])
  map_smul' c f := HypMat.ext (by
    rw [map_smul]
    change Matrix.fromBlocks 0 (c • f) (c • f)ᴴ 0 = c • Matrix.fromBlocks 0 f fᴴ 0
    rw [Matrix.fromBlocks_smul, Matrix.conjTranspose_smul, star_trivial, smul_zero, smul_zero])

/-- The off-diagonal block of `y`. -/
def stringBlock : HypMat k N →ₗ[ℝ] Matrix (Fin k) (Fin N) ℂ where
  toFun y := y.mat.toBlocks₁₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The strings: the off-diagonal part of `y`. -/
def stringPart : HypMat k N →ₗ[ℝ] HypMat k N := offDiag ∘ₗ stringBlock

/-- The multiplication of the strings by `i`: `f ↦ i f` for the off-diagonal block `f`. -/
def stringJ : HypMat k N →ₗ[ℝ] HypMat k N :=
  offDiag ∘ₗ (Complex.I • stringBlock)

theorem mat_stringPart (y : HypMat k N) : (stringPart y).mat =
    Matrix.fromBlocks 0 y.mat.toBlocks₁₂ y.mat.toBlocks₁₂ᴴ 0 := rfl

theorem mat_stringJ (y : HypMat k N) : (stringJ y).mat =
    Matrix.fromBlocks 0 (Complex.I • y.mat.toBlocks₁₂) (Complex.I • y.mat.toBlocks₁₂)ᴴ 0 := rfl

theorem toBlocks₁₂_act (x : UAlg k) (y : HypMat k N) :
    ((d4Colour k N).act x y).mat.toBlocks₁₂ = (-Complex.I) • (x.mat * y.mat.toBlocks₁₂) := by
  rw [mat_d4Colour_act, y.mat_eq, comm_upper, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₁₂]

/-- The strings are a subrepresentation. -/
theorem stringPart_act (x : UAlg k) (y : HypMat k N) :
    stringPart ((d4Colour k N).act x y) = (d4Colour k N).act x (stringPart y) := HypMat.ext (by
  rw [mat_stringPart, toBlocks₁₂_act, mat_d4Colour_act, mat_stringPart, comm_upper]
  simp [comm, x.isHermitian.eq])

/-- The gauge group commutes with the multiplication of the strings by `i`. -/
theorem stringJ_act (x : UAlg k) (y : HypMat k N) :
    stringJ ((d4Colour k N).act x y) = (d4Colour k N).act x (stringJ y) := HypMat.ext (by
  rw [mat_stringJ, toBlocks₁₂_act, mat_d4Colour_act, mat_stringJ, comm_upper]
  simp [comm, x.isHermitian.eq, smul_smul])

/-- The moment map is not `0`: for the strings `f` and `i f` it is `-2 f fᴴ`. -/
example (f : Matrix (Fin k) (Fin N) ℂ) :
    ((d4Colour k N).mom (offDiag f) (offDiag (Complex.I • f))).mat = (-2 : ℂ) • (f * fᴴ) := by
  have h (g : Matrix (Fin k) (Fin N) ℂ) : (offDiag g).mat = Matrix.fromBlocks 0 g gᴴ 0 := rfl
  rw [d4Colour_mom, h, h, comm, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext i j
  simp [Matrix.toBlocks₁₁]
  ring_nf
  simp

/-- An identity `∑ M, c_M q(y_M) = j(y)` for the strings, in terms of the off-diagonal blocks. -/
theorem sum_stringPart_eq_iff {ι : Type*} [Fintype ι] (c : ι → ℝ) (y : ι → HypMat k N)
    (w : HypMat k N) : ∑ M, c M • stringPart (y M) = stringJ w ↔
      ∀ a b, ∑ M, (c M : ℂ) * (y M).mat (.inl a) (.inr b) =
        Complex.I * w.mat (.inl a) (.inr b) := by
  have h1 : (∑ M, c M • stringPart (y M)).mat = Matrix.fromBlocks 0
      (∑ M, c M • (y M).mat.toBlocks₁₂) (∑ M, c M • (y M).mat.toBlocks₁₂)ᴴ 0 := by
    rw [map_sum]
    ext i j
    rw [Matrix.sum_apply]
    rcases i with i | i <;> rcases j with j | j <;> simp [mat_stringPart, Matrix.sum_apply]
  have h2 : ∑ M, c M • stringPart (y M) = stringJ w ↔
      ∑ M, c M • (y M).mat.toBlocks₁₂ = Complex.I • w.mat.toBlocks₁₂ := by
    refine ⟨fun h => ?_, fun h => HypMat.ext ?_⟩
    · have h3 := congrArg (fun v => v.mat.toBlocks₁₂) h
      simp only [h1, mat_stringJ, Matrix.toBlocks_fromBlocks₁₂] at h3
      exact h3
    · rw [h1, mat_stringJ, h]
  rw [h2, ← Matrix.ext_iff]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rfl

end

end LeanD0D4
