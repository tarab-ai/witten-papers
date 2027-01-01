/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.OrthonormalTrace
import Geomlib.Lie.NormalCoset
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed

/-!
# The derivative of a matrix representation

`G` is a group of matrices with an exponential chart `κ : E → A`, where `E` is the Lie algebra, and
`U : G → Matrix m m ℝ` is a representation whose entries are differentiable at `1` in the chart. Its
derivative is a representation of the Lie algebra.

## Main definition

* `repDeriv hG U`: the derivative at `1`, a linear map from `E` to the matrices.

## Main statements

* `apply_exp_smul_eq_exp`: `U (exp (t z)) = exp (t S z)` for the derivative `S`.
* `repDeriv_transpose`: the matrices `S z` are skew, if the matrices `U g` are orthogonal.
* `repDeriv_ad_mul`: `S (Ad g z) U(g) = U(g) S z`.
* `repDeriv_br`: `S [x, y] = [S x, S y]`.
* `sum_repDeriv_mul_comm`: the Casimir operator commutes with the representation.
-/

open Set Filter Module NormedSpace
open scoped Topology

noncomputable section

namespace Matrix

variable {m : Type*} [Fintype m] {f g : ℝ → Matrix m m ℝ} {D D' : Matrix m m ℝ} {x : ℝ}

/-- A function with values in the matrices is differentiable, if its entries are. -/
theorem hasDerivAt_of_apply (h : ∀ i j, HasDerivAt (fun t => f t i j) (D i j) x) :
    HasDerivAt f D x :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h i j

/-- The derivative of an entry. -/
theorem _root_.HasDerivAt.matrix_apply (h : HasDerivAt f D x) (i j : m) :
    HasDerivAt (fun t => f t i j) (D i j) x :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) j

/-- The derivative of a product of two functions with values in the matrices. -/
theorem _root_.HasDerivAt.matrix_mul [DecidableEq m] (h : HasDerivAt f D x)
    (h' : HasDerivAt g D' x) : HasDerivAt (fun t => f t * g t) (D * g x + f x * D') x := by
  open scoped Matrix.Norms.Operator in exact h.mul h'

/-- The derivative of a constant matrix. -/
theorem hasDerivAt_const_matrix (M : Matrix m m ℝ) (x : ℝ) : HasDerivAt (fun _ : ℝ => M) 0 x :=
  hasDerivAt_of_apply fun i j => hasDerivAt_const x (M i j)

/-- The derivative of the transposed matrix. -/
theorem _root_.HasDerivAt.matrix_transpose (h : HasDerivAt f D x) :
    HasDerivAt (fun t => (f t)ᵀ) Dᵀ x :=
  hasDerivAt_of_apply fun i j => h.matrix_apply j i

/-- The derivative of `t ↦ f(t) v`. -/
theorem _root_.HasDerivAt.matrix_mulVec_apply (h : HasDerivAt f D x) (v : m → ℝ) (i : m) :
    HasDerivAt (fun t => (f t *ᵥ v) i) ((D *ᵥ v) i) x :=
  HasDerivAt.fun_sum fun j _ => (h.matrix_apply i j).mul_const (v j)

/-- The derivative of `t ↦ exp (t X)`. -/
theorem hasDerivAt_exp_smul [DecidableEq m] (X : Matrix m m ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => exp (t • X)) (exp (x • X) * X) x := by
  open scoped Matrix.Norms.Operator in exact hasDerivAt_exp_smul_const (𝕂 := ℝ) X x

end Matrix

open Matrix

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {G : Submonoid A} {κ : E →ₗᵢ[ℝ] A} (hG : IsExpChart G κ)
  {m : Type*} (U : G → Matrix m m ℝ)

/-- The derivative at `1` of a function on the group with values in the matrices, in the exponential
chart. -/
def repDeriv : E →ₗ[ℝ] Matrix m m ℝ where
  toFun z := of fun i j => fderiv ℝ (fun z => U (hG.map z) i j) 0 z
  map_add' x y := by ext i j; simp
  map_smul' r x := by ext i j; simp

/-- The value of the derivative. -/
theorem repDeriv_apply (z : E) (i j : m) :
    repDeriv hG U z i j = fderiv ℝ (fun z => U (hG.map z) i j) 0 z := rfl

variable {hG U} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
/-- `S z` is the velocity of the curve `t ↦ U (exp (t z))` at `0`. -/
theorem hasDerivAt_repDeriv
    (hd : ∀ i j, DifferentiableAt ℝ (fun z => U (hG.map z) i j) 0) (z : E) :
    HasDerivAt (fun t : ℝ => U (hG.map (t • z))) (repDeriv hG U z) 0 :=
  hasDerivAt_of_apply fun i j => by
    have h1 : HasDerivAt (fun t : ℝ => t • z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
    have h2 : HasFDerivAt (fun z => U (hG.map z) i j)
        (fderiv ℝ (fun z => U (hG.map z) i j) 0) ((0 : ℝ) • z) := by
      rw [zero_smul]
      exact (hd i j).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1

variable [FiniteDimensional ℝ A] (h1 : U 1 = 1) (hmul : ∀ g g', U (g * g') = U g * U g')
  (hd : ∀ i j, DifferentiableAt ℝ (fun z => U (hG.map z) i j) 0)

include h1 hmul hd

/-- **A representation on a one-parameter group**: `U (exp (t z)) = exp (t S z)`. -/
theorem apply_exp_smul_eq_exp (z : E) (t : ℝ) :
    U (hG.map (t • z)) = exp (t • repDeriv hG U z) := by
  have h := hasDerivAt_repDeriv hd z
  open scoped Matrix.Norms.Operator in
  exact eq_exp_smul_of_hasDerivAt (f := fun t : ℝ => U (hG.map (t • z)))
    (by rw [zero_smul, hG.map_zero, h1]) (fun s t => by rw [hG.map_add_smul, hmul]) h t

/-- `U (exp z) = exp (S z)`. -/
theorem apply_exp_eq_exp (z : E) : U (hG.map z) = exp (repDeriv hG U z) := by
  simpa using apply_exp_smul_eq_exp h1 hmul hd z 1

omit [FiniteDimensional ℝ A] hmul in
/-- The derivative of an orthogonal representation consists of skew matrices. -/
theorem repDeriv_transpose (ho : ∀ g, (U g)ᵀ * U g = 1) (z : E) :
    (repDeriv hG U z)ᵀ = -repDeriv hG U z := by
  have h := hasDerivAt_repDeriv hd z
  have h2 := h.matrix_transpose.matrix_mul h
  simp only [ho, zero_smul, hG.map_zero, h1, transpose_one, Matrix.mul_one, Matrix.one_mul] at h2
  exact eq_neg_of_add_eq_zero_left (h2.unique (hasDerivAt_const_matrix 1 0))

variable {Ad : G → E →ₗᵢ[ℝ] E} {br : E →ₗ[ℝ] E →ₗ[ℝ] E}

omit h1 [Fintype m] [DecidableEq m] hmul hd in
/-- `g exp z = exp (Ad g z) g`. -/
theorem IsAdjoint.mul_map (h : IsAdjoint G κ Ad br) (g : G) (z : E) :
    g * hG.map z = hG.map (Ad g z) * g := by
  have := FiniteDimensional.completeSpace ℝ A
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have h2 : SemiconjBy (g : A) (κ z) (κ (Ad g z)) := (h.ad_mul g z).symm
  exact Subtype.ext h2.exp_right

omit h1 in
/-- The derivative is equivariant: `S (Ad g z) U(g) = U(g) S z`. -/
theorem repDeriv_ad_mul (h : IsAdjoint G κ Ad br) (g : G) (z : E) :
    repDeriv hG U (Ad g z) * U g = U g * repDeriv hG U z := by
  have h2 := (hasDerivAt_repDeriv hd (Ad g z)).matrix_mul (hasDerivAt_const_matrix (U g) 0)
  have h3 := (hasDerivAt_const_matrix (U g) 0).matrix_mul (hasDerivAt_repDeriv hd z)
  rw [Matrix.mul_zero, add_zero] at h2
  rw [Matrix.zero_mul, zero_add] at h3
  have h4 : ∀ t : ℝ, U (hG.map (t • Ad g z)) * U g = U g * U (hG.map (t • z)) := fun t => by
    rw [← hmul, ← hmul, h.mul_map, map_smul]
  simp only [h4] at h2
  exact h2.unique h3

/-- **The derivative is a representation of the Lie algebra**: `S [x, y] = [S x, S y]`. -/
theorem repDeriv_br [FiniteDimensional ℝ E] (h : IsAdjoint G κ Ad br) (x y : E) :
    repDeriv hG U (br x y) =
      repDeriv hG U x * repDeriv hG U y - repDeriv hG U y * repDeriv hG U x := by
  have hx := hasDerivAt_repDeriv hd x
  have hS : HasDerivAt (fun t : ℝ => repDeriv hG U (Ad (hG.map (t • x)) y))
      (repDeriv hG U (br x y)) 0 := by
    open scoped Matrix.Norms.Operator in
    exact (LinearMap.toContinuousLinearMap (repDeriv hG U)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h.hasDerivAt_ad_apply hG x y)
  have h2 := hS.matrix_mul hx
  have h3 := hx.matrix_mul (hasDerivAt_const_matrix (repDeriv hG U y) 0)
  simp only [repDeriv_ad_mul hmul hd h] at h2
  have h4 := h2.unique h3
  rw [zero_smul, hG.map_zero, h1, h.ad_one, Matrix.mul_one, Matrix.mul_zero, add_zero] at h4
  exact eq_sub_of_add_eq h4

omit h1 in
/-- **The Casimir operator commutes with the representation.** -/
theorem sum_repDeriv_mul_comm [FiniteDimensional ℝ E] (h : IsAdjoint G κ Ad br) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) (g : G) :
    (∑ i, repDeriv hG U (b i) * repDeriv hG U (b i)) * U g =
      U g * ∑ i, repDeriv hG U (b i) * repDeriv hG U (b i) := by
  let D : E →ₗ[ℝ] E →ₗ[ℝ] Matrix m m ℝ :=
    (LinearMap.mul ℝ (Matrix m m ℝ)).compl₁₂ (repDeriv hG U) (repDeriv hG U)
  have h2 := b.sum_apply_apply_eq
    (b.map ((Ad g).toLinearIsometryEquiv rfl)) D
  have h3 : ∑ i, repDeriv hG U (b i) * repDeriv hG U (b i) =
      ∑ i, repDeriv hG U (Ad g (b i)) * repDeriv hG U (Ad g (b i)) := h2
  conv_lhs => rw [h3]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc, repDeriv_ad_mul hmul hd h, ← Matrix.mul_assoc, repDeriv_ad_mul hmul hd h,
    Matrix.mul_assoc]
