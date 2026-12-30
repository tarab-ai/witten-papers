/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.OrthonormalTrace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic

/-!
# Representations of a real Clifford algebra by symmetric operators

Let `Θ` be a real inner product space and `S` a complex one. A linear map `θ` from `Θ` to the
operators of `S` is a *Clifford representation* if `θ(v) θ(w) + θ(w) θ(v) = ⟪v, w⟫` and all `θ(v)`
are symmetric (`IsCliffordRep`). So `θ(v)² = ‖v‖² / 2`. In quantum mechanics these are the operators
of real fermions with values in `Θ`.

A linear map `B : Θ → Θ` gives the operator `∑ e, θ(e) θ(B e)`, the sum over an orthonormal basis
(`cliffordBilin`). For symmetric `B` it is the number `tr B / 2`, and for skew `B` half of it
generates the rotation `B`: `[½ ∑ θ(e) θ(B e), θ(v)] = -θ(B v)`.

## Main definitions

* `IsCliffordRep θ`.
* `cliffordBilin θ`: the linear map `B ↦ ∑ e, θ(e) θ(B e)`.
* `IsCliffordRep.toCliffordAlgebra`: the representation of Mathlib's `CliffordAlgebra`.
* `jordanWigner ι`: the representation of `ℝ^ι` on the functions of the subsets of `ι`.

## Main statements

* `cliffordBilin_eq_sum`: every orthonormal basis can be used.
* `IsCliffordRep.cliffordBilin_of_symm`, `IsCliffordRep.cliffordBilin_eq_skew`: the symmetric part.
* `IsCliffordRep.half_cliffordBilin_mul_sub`: the commutator with `θ(v)`.
* `IsCliffordRep.norm_cliffordBilin_apply_le`: the bound `½ ∑ ‖B e‖`.
* `isCliffordRep_jordanWigner`, `exists_isCliffordRep`: such representations exist.
-/

open Finset
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

variable {Θ Θ' S : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [NormedAddCommGroup Θ'] [InnerProductSpace ℝ Θ']
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- `θ` is a representation of the real Clifford algebra of `Θ` by symmetric operators:
`θ(v) θ(w) + θ(w) θ(v) = ⟪v, w⟫`, and `⟪θ(v) x, y⟫ = ⟪x, θ(v) y⟫`. -/
structure IsCliffordRep (θ : Θ →ₗ[ℝ] S →L[ℂ] S) : Prop where
  anticomm : ∀ v w, θ v * θ w + θ w * θ v = ((⟪v, w⟫_ℝ : ℝ) : ℂ) • 1
  inner_left : ∀ v x y, ⟪θ v x, y⟫_ℂ = ⟪x, θ v y⟫_ℂ

/-- The operator `∑ e, θ(e) θ(B e)` for a linear map `B` of `Θ`, linear in `B`. By
`cliffordBilin_eq_sum` the sum can be taken over every orthonormal basis. -/
noncomputable def cliffordBilin [FiniteDimensional ℝ Θ] (θ : Θ →ₗ[ℝ] S →L[ℂ] S) :
    (Θ →L[ℝ] Θ) →ₗ[ℝ] S →L[ℂ] S where
  toFun B := ∑ i, θ (stdOrthonormalBasis ℝ Θ i) * θ (B (stdOrthonormalBasis ℝ Θ i))
  map_add' B C := by simp [mul_add, sum_add_distrib]
  map_smul' c B := by simp [smul_sum]

/-- The operator `∑ e, θ(e) θ(B e)` in an arbitrary orthonormal basis. -/
theorem cliffordBilin_eq_sum [FiniteDimensional ℝ Θ] (θ : Θ →ₗ[ℝ] S →L[ℂ] S) (B : Θ →L[ℝ] Θ)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Θ) :
    cliffordBilin θ B = ∑ i, θ (b i) * θ (B (b i)) :=
  (stdOrthonormalBasis ℝ Θ).sum_apply_apply_eq b
    ((LinearMap.mul ℝ (S →L[ℂ] S)).compl₁₂ θ (θ ∘ₗ B.toLinearMap))

namespace IsCliffordRep

variable {θ : Θ →ₗ[ℝ] S →L[ℂ] S}

/-! ### The operators `θ(v)` -/

theorem anticomm_apply (hθ : IsCliffordRep θ) (v w : Θ) (x : S) :
    θ v (θ w x) + θ w (θ v x) = ⟪v, w⟫_ℝ • x := by
  simpa using congr($(hθ.anticomm v w) x)

theorem apply_apply_eq (hθ : IsCliffordRep θ) (v w : Θ) (x : S) :
    θ v (θ w x) = ⟪v, w⟫_ℝ • x - θ w (θ v x) :=
  eq_sub_of_add_eq (hθ.anticomm_apply v w x)

/-- `θ(v)² = ‖v‖² / 2`. -/
theorem apply_self_apply (hθ : IsCliffordRep θ) (v : Θ) (x : S) :
    θ v (θ v x) = (‖v‖ ^ 2 / 2) • x := by
  have h := hθ.anticomm_apply v v x
  rw [← two_smul ℝ, real_inner_self_eq_norm_sq] at h
  rw [div_eq_inv_mul, mul_smul, ← h, smul_smul]
  norm_num

/-- `θ(v)² = ‖v‖² / 2`. -/
theorem mul_self (hθ : IsCliffordRep θ) (v : Θ) : θ v * θ v = (‖v‖ ^ 2 / 2) • 1 := by
  ext x
  simpa using hθ.apply_self_apply v x

theorem norm_apply_sq (hθ : IsCliffordRep θ) (v : Θ) (x : S) :
    ‖θ v x‖ ^ 2 = ‖v‖ ^ 2 / 2 * ‖x‖ ^ 2 := by
  have h : ⟪θ v x, θ v x⟫_ℂ = ((‖v‖ ^ 2 / 2 * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hθ.inner_left, hθ.apply_self_apply, inner_smul_right_eq_smul,
      inner_self_eq_norm_sq_to_K, Complex.real_smul]
    push_cast
    rfl
  rw [inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by simpa using h)

/-- `‖θ(v) x‖ = ‖v‖ ‖x‖ / √2`. -/
theorem norm_apply (hθ : IsCliffordRep θ) (v : Θ) (x : S) : ‖θ v x‖ = ‖v‖ * ‖x‖ / √2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hθ.norm_apply_sq, div_pow, mul_pow,
    Real.sq_sqrt zero_le_two]
  ring

theorem norm_apply_apply (hθ : IsCliffordRep θ) (v w : Θ) (x : S) :
    ‖θ v (θ w x)‖ = ‖v‖ * ‖w‖ / 2 * ‖x‖ := by
  rw [hθ.norm_apply, hθ.norm_apply, mul_div_assoc', div_div, Real.mul_self_sqrt zero_le_two]
  ring

theorem isSelfAdjoint [CompleteSpace S] (hθ : IsCliffordRep θ) (v : Θ) : IsSelfAdjoint (θ v) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y => hθ.inner_left v x y

/-- It is enough to have the relations for an orthonormal basis. -/
theorem of_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ Θ)
    (h : ∀ i j, θ (b i) * θ (b j) + θ (b j) * θ (b i) = if i = j then 1 else 0)
    (h' : ∀ i x y, ⟪θ (b i) x, y⟫_ℂ = ⟪x, θ (b i) y⟫_ℂ) : IsCliffordRep θ where
  anticomm v w := by
    have hv (v : Θ) : θ v = ∑ i, ⟪b i, v⟫_ℝ • θ (b i) := by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, b.repr_apply_apply]
    have h2 : ∑ i, ∑ j, (⟪b i, v⟫_ℝ * ⟪b j, w⟫_ℝ) • (θ (b i) * θ (b j) + θ (b j) * θ (b i)) =
        ⟪v, w⟫_ℝ • 1 := by
      simp only [h, smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true, ← sum_smul]
      rw [← b.sum_inner_mul_inner v w]
      simp only [real_inner_comm v]
    rw [Complex.coe_smul, ← h2, hv v, hv w]
    simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, smul_add, sum_add_distrib,
      smul_smul, smul_sum]
    congr 1
    rw [sum_comm]
    simp only [mul_comm]
  inner_left v x y := by
    have hv : θ v = ∑ i, ⟪b i, v⟫_ℝ • θ (b i) := by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, b.repr_apply_apply]
    rw [hv]
    simp only [_root_.sum_apply, _root_.smul_apply, sum_inner, inner_sum, inner_smul_left_eq_smul,
      inner_smul_right_eq_smul, h']

/-- The restriction to a subspace, or the transport by an isometry. -/
theorem comp_isometry (hθ : IsCliffordRep θ) (f : Θ' →ₗᵢ[ℝ] Θ) :
    IsCliffordRep (θ ∘ₗ f.toLinearMap) where
  anticomm v w := by simpa using hθ.anticomm (f v) (f w)
  inner_left v := hθ.inner_left (f v)

/-! ### Comparison with Mathlib's Clifford algebra -/

/-- The representation of the Clifford algebra of the quadratic form `‖v‖² / 2`. -/
noncomputable def toCliffordAlgebra (hθ : IsCliffordRep θ) :
    CliffordAlgebra ((1 / 2 : ℝ) • LinearMap.BilinMap.toQuadraticMap (innerₗ Θ)) →ₐ[ℝ]
      S →L[ℂ] S :=
  CliffordAlgebra.lift _ ⟨θ, fun v => by
    rw [hθ.mul_self, Algebra.algebraMap_eq_smul_one]
    simp [div_eq_inv_mul]⟩

@[simp]
theorem toCliffordAlgebra_ι (hθ : IsCliffordRep θ) (v : Θ) :
    hθ.toCliffordAlgebra (CliffordAlgebra.ι _ v) = θ v :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-! ### The operators `∑ e, θ(e) θ(B e)` -/

variable [FiniteDimensional ℝ Θ]

theorem _root_.cliffordBilin_apply (θ : Θ →ₗ[ℝ] S →L[ℂ] S) (B : Θ →L[ℝ] Θ) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ Θ) (x : S) :
    cliffordBilin θ B x = ∑ i, θ (b i) (θ (B (b i)) x) := by
  simp [cliffordBilin_eq_sum θ B b, _root_.sum_apply]

/-- For the transposed map the two factors are exchanged. -/
theorem _root_.cliffordBilin_adjoint (θ : Θ →ₗ[ℝ] S →L[ℂ] S) (B : Θ →L[ℝ] Θ) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ Θ) :
    cliffordBilin θ (adjoint B) = ∑ i, θ (B (b i)) * θ (b i) := by
  have h (i : ι) : θ (adjoint B (b i)) = ∑ j, ⟪b i, B (b j)⟫_ℝ • θ (b j) := by
    conv_lhs => rw [← b.sum_repr (adjoint B (b i)), map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm]
  have h' (j : ι) : θ (B (b j)) = ∑ i, ⟪b i, B (b j)⟫_ℝ • θ (b i) := by
    conv_lhs => rw [← b.sum_repr (B (b j)), map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, b.repr_apply_apply]
  rw [cliffordBilin_eq_sum θ _ b]
  simp only [h, h', mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
  exact sum_comm

/-- The sum for `B` and the transposed of `B` is the trace of `B`. -/
theorem cliffordBilin_add_adjoint (hθ : IsCliffordRep θ) (B : Θ →L[ℝ] Θ) :
    cliffordBilin θ B + cliffordBilin θ (adjoint B) = LinearMap.trace ℝ Θ B.toLinearMap • 1 := by
  rw [cliffordBilin_adjoint θ B (stdOrthonormalBasis ℝ Θ),
    cliffordBilin_eq_sum θ B (stdOrthonormalBasis ℝ Θ), ← sum_add_distrib,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ Θ), sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [hθ.anticomm]
  ext x
  simp

/-- For a symmetric map the operator is the number `tr B / 2`. -/
theorem cliffordBilin_of_symm (hθ : IsCliffordRep θ) {B : Θ →L[ℝ] Θ} (hB : adjoint B = B) :
    cliffordBilin θ B = (LinearMap.trace ℝ Θ B.toLinearMap / 2) • 1 := by
  have h := hθ.cliffordBilin_add_adjoint B
  rw [hB, ← two_smul ℝ] at h
  rw [div_eq_inv_mul, mul_smul, ← h, smul_smul]
  norm_num

/-- Only the skew part of `B` and the trace count. -/
theorem cliffordBilin_eq_skew (hθ : IsCliffordRep θ) (B : Θ →L[ℝ] Θ) :
    cliffordBilin θ B = (1 / 2 : ℝ) • cliffordBilin θ (B - adjoint B) +
      (LinearMap.trace ℝ Θ B.toLinearMap / 2) • 1 := by
  have h : (LinearMap.trace ℝ Θ B.toLinearMap / 2) • (1 : S →L[ℂ] S) =
      (1 / 2 : ℝ) • (cliffordBilin θ B + cliffordBilin θ (adjoint B)) := by
    rw [hθ.cliffordBilin_add_adjoint, smul_smul]
    ring_nf
  rw [h, map_sub]
  module

/-- The commutator with `θ(v)`: half of `∑ e, θ(e) θ(B e)` generates the rotation `B`. -/
theorem half_cliffordBilin_mul_sub (hθ : IsCliffordRep θ) {B : Θ →L[ℝ] Θ} (hB : adjoint B = -B)
    (v : Θ) : ((1 / 2 : ℝ) • cliffordBilin θ B) * θ v - θ v * ((1 / 2 : ℝ) • cliffordBilin θ B) =
      -θ (B v) := by
  set b := stdOrthonormalBasis ℝ Θ with hb
  have h1 : ∑ i, ⟪B (b i), v⟫_ℝ • θ (b i) = -θ (B v) := by
    have h : adjoint B v = ∑ i, ⟪B (b i), v⟫_ℝ • b i := by
      conv_lhs => rw [← b.sum_repr (adjoint B v)]
      exact sum_congr rfl fun i _ => by
        rw [b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [← map_neg, ← _root_.neg_apply, ← hB, h, map_sum]
    simp only [map_smul]
  have h2 : ∑ i, ⟪b i, v⟫_ℝ • θ (B (b i)) = θ (B v) := by
    conv_rhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, b.repr_apply_apply]
  have h (i) : θ (b i) * θ (B (b i)) * θ v = θ v * (θ (b i) * θ (B (b i))) +
      (⟪B (b i), v⟫_ℝ • θ (b i) - ⟪b i, v⟫_ℝ • θ (B (b i))) := by
    ext x
    change θ (b i) (θ (B (b i)) (θ v x)) = θ v (θ (b i) (θ (B (b i)) x)) +
      (⟪B (b i), v⟫_ℝ • θ (b i) x - ⟪b i, v⟫_ℝ • θ (B (b i)) x)
    rw [hθ.apply_apply_eq (B (b i)) v, map_sub, ContinuousLinearMap.map_smul_of_tower,
      hθ.apply_apply_eq (b i) v]
    abel
  rw [cliffordBilin_eq_sum θ B b, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum]
  simp only [h, sum_add_distrib, sum_sub_distrib, h1, h2]
  module

/-- For skew `B` the operator `i ∑ e, θ(e) θ(B e)` is symmetric. -/
theorem inner_cliffordBilin_left (hθ : IsCliffordRep θ) {B : Θ →L[ℝ] Θ} (hB : adjoint B = -B)
    (x y : S) : ⟪cliffordBilin θ B x, y⟫_ℂ = -⟪x, cliffordBilin θ B y⟫_ℂ := by
  have h : ⟪cliffordBilin θ B x, y⟫_ℂ = ⟪x, cliffordBilin θ (adjoint B) y⟫_ℂ := by
    rw [cliffordBilin_adjoint θ B (stdOrthonormalBasis ℝ Θ),
      cliffordBilin_eq_sum θ B (stdOrthonormalBasis ℝ Θ)]
    simp [_root_.sum_apply, sum_inner, inner_sum, hθ.inner_left]
  rw [h, hB, map_neg, _root_.neg_apply, inner_neg_right]

/-- The bound by the lengths of the vectors `B e` for one orthonormal basis. -/
theorem norm_cliffordBilin_apply_le (hθ : IsCliffordRep θ) (B : Θ →L[ℝ] Θ) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Θ) (x : S) :
    ‖cliffordBilin θ B x‖ ≤ (∑ i, ‖B (b i)‖) / 2 * ‖x‖ := by
  rw [cliffordBilin_apply θ B b, sum_div, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [hθ.norm_apply_apply, b.norm_eq_one, one_mul]

/-- A rotation by a right angle in a plane: the square of the operator is `-1`, so the generator
`-(i/2) ∑ e, θ(e) θ(B e)` of the rotation has only the eigenvalues `± 1/2`. -/
theorem cliffordBilin_mul_self_of_plane (hθ : IsCliffordRep θ) (b : OrthonormalBasis (Fin 2) ℝ Θ)
    {B : Θ →L[ℝ] Θ} (h0 : B (b 0) = b 1) (h1 : B (b 1) = -b 0) :
    cliffordBilin θ B * cliffordBilin θ B = -1 := by
  have h01 : ⟪b 0, b 1⟫_ℝ = 0 := b.inner_eq_zero (by decide)
  ext x
  change cliffordBilin θ B (cliffordBilin θ B x) = -x
  simp only [cliffordBilin_apply θ B b, Fin.sum_univ_two, h0, h1, map_neg, _root_.neg_apply]
  have hc (y : S) : θ (b 1) (θ (b 0) y) = -θ (b 0) (θ (b 1) y) := by
    rw [hθ.apply_apply_eq, real_inner_comm, h01, zero_smul, zero_sub]
  have hs (i) (y : S) : θ (b i) (θ (b i) y) = (1 / 2 : ℝ) • y := by
    rw [hθ.apply_self_apply, b.norm_eq_one, one_pow]
  simp only [hc, hs, neg_neg, map_add, map_neg, ContinuousLinearMap.map_smul_of_tower]
  module

end IsCliffordRep

/-! ### The representation of Jordan and Wigner -/

section JordanWigner

variable {ι : Type*} [LinearOrder ι]

/-- The sign `(-1) ^ #{i ∈ A | i < j}`. -/
def jordanWignerSign (A : Finset ι) (j : ι) : ℝ := ∏ i ∈ A, if i < j then -1 else 1

theorem jordanWignerSign_mul_self (A : Finset ι) (j : ι) :
    jordanWignerSign A j * jordanWignerSign A j = 1 := by
  rw [jordanWignerSign, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => by split_ifs <;> norm_num

theorem jordanWignerSign_symmDiff (A : Finset ι) (j k : ι) :
    jordanWignerSign (symmDiff A {j}) k = jordanWignerSign A k * if j < k then -1 else 1 := by
  by_cases hj : j ∈ A
  · have h : symmDiff A {j} = A.erase j := by
      ext i
      by_cases hi : i = j <;> simp [mem_symmDiff, hi, hj]
    rw [h, jordanWignerSign, jordanWignerSign, ← mul_prod_erase A _ hj, mul_comm, ← mul_assoc]
    split_ifs <;> simp
  · have h : symmDiff A {j} = insert j A := by
      ext i
      by_cases hi : i = j <;> simp [mem_symmDiff, hi, hj]
    rw [h, jordanWignerSign, prod_insert hj, mul_comm, jordanWignerSign]

variable [Fintype ι]

/-- One of the operators of Jordan and Wigner: it exchanges `A` and `A ∆ {j}`, with a sign and the
factor `1 / √2`. -/
noncomputable def jordanWignerOp (j : ι) :
    EuclideanSpace ℂ (Finset ι) →L[ℂ] EuclideanSpace ℂ (Finset ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun A =>
        (((√2)⁻¹ * jordanWignerSign A j : ℝ) : ℂ) * x (symmDiff A {j})
      map_add' := fun x y => by ext A; simp [mul_add]
      map_smul' := fun c x => by ext A; simp [mul_left_comm] }

theorem jordanWignerOp_apply (j : ι) (x : EuclideanSpace ℂ (Finset ι)) (A : Finset ι) :
    jordanWignerOp j x A = (((√2)⁻¹ * jordanWignerSign A j : ℝ) : ℂ) * x (symmDiff A {j}) := rfl

theorem jordanWignerOp_anticomm (j k : ι) :
    jordanWignerOp j * jordanWignerOp k + jordanWignerOp k * jordanWignerOp j =
      if j = k then 1 else 0 := by
  have hs : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
  have h (j k : ι) (x : EuclideanSpace ℂ (Finset ι)) (A : Finset ι) :
      (jordanWignerOp j * jordanWignerOp k) x A = ((1 / 2 * (jordanWignerSign A j *
        (jordanWignerSign A k * if j < k then -1 else 1)) : ℝ) : ℂ) *
          x (symmDiff A (symmDiff {j} {k})) := by
    change jordanWignerOp j (jordanWignerOp k x) A = _
    rw [jordanWignerOp_apply, jordanWignerOp_apply, jordanWignerSign_symmDiff, symmDiff_assoc,
      ← mul_assoc, ← Complex.ofReal_mul, ← hs]
    congr 2
    ring
  ext x A
  change (jordanWignerOp j * jordanWignerOp k) x A + (jordanWignerOp k * jordanWignerOp j) x A = _
  rw [h, h, symmDiff_comm ({k} : Finset ι) {j}, ← add_mul, ← Complex.ofReal_add]
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · rw [ite_eq_left hjk, ite_eq_right hjk.not_gt, ite_eq_right hjk.ne]
    simp only [_root_.zero_apply, PiLp.zero_apply]
    convert zero_mul _
    norm_num
    ring
  · have hA := jordanWignerSign_mul_self A j
    simp only [lt_self_iff_false, ite_false, mul_one, hA, symmDiff_self, ite_true]
    rw [symmDiff_bot]
    norm_num
  · rw [ite_eq_left hjk, ite_eq_right hjk.not_gt, ite_eq_right hjk.ne']
    simp only [_root_.zero_apply, PiLp.zero_apply]
    convert zero_mul _
    norm_num
    ring

theorem inner_jordanWignerOp_left (j : ι) (x y : EuclideanSpace ℂ (Finset ι)) :
    ⟪jordanWignerOp j x, y⟫_ℂ = ⟪x, jordanWignerOp j y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_nbij' (fun A => symmDiff A {j}) (fun A => symmDiff A {j}) (by simp) (by simp)
    (fun A _ => symmDiff_symmDiff_cancel_right _ _)
    (fun A _ => symmDiff_symmDiff_cancel_right _ _) fun A _ => ?_
  rw [jordanWignerOp_apply, jordanWignerOp_apply, jordanWignerSign_symmDiff,
    ite_eq_right (lt_irrefl j), mul_one, symmDiff_symmDiff_cancel_right]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

variable (ι) in
/-- The representation of Jordan and Wigner: the Clifford algebra of `ℝ^ι` acts on the functions of
the subsets of `ι`. -/
noncomputable def jordanWigner : EuclideanSpace ℝ ι →ₗ[ℝ]
    EuclideanSpace ℂ (Finset ι) →L[ℂ] EuclideanSpace ℂ (Finset ι) where
  toFun v := ∑ j, v j • jordanWignerOp j
  map_add' v w := by simp [add_smul, sum_add_distrib]
  map_smul' c v := by simp [smul_sum, mul_smul]

theorem jordanWigner_single (j : ι) :
    jordanWigner ι (EuclideanSpace.single j 1) = jordanWignerOp j := by
  simp [jordanWigner, ite_smul]

theorem isCliffordRep_jordanWigner : IsCliffordRep (jordanWigner ι) := by
  refine .of_orthonormalBasis (EuclideanSpace.basisFun ι ℝ) (fun i j => ?_) fun i x y => ?_
  · simp only [EuclideanSpace.basisFun_apply, jordanWigner_single]
    exact jordanWignerOp_anticomm i j
  · simp only [EuclideanSpace.basisFun_apply, jordanWigner_single]
    exact inner_jordanWignerOp_left i x y

/-- Every finite-dimensional space `Θ` has a Clifford representation on a finite-dimensional complex
Hilbert space. -/
theorem exists_isCliffordRep (Θ : Type*) [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] :
    ∃ θ : Θ →ₗ[ℝ] EuclideanSpace ℂ (Finset (Fin (Module.finrank ℝ Θ))) →L[ℂ]
      EuclideanSpace ℂ (Finset (Fin (Module.finrank ℝ Θ))), IsCliffordRep θ :=
  ⟨_, isCliffordRep_jordanWigner.comp_isometry
    (stdOrthonormalBasis ℝ Θ).repr.toLinearIsometry⟩

end JordanWigner

/-! ### Examples -/

/-- The sum `∑ e, θ(e)²` is half of the dimension. -/
example [FiniteDimensional ℝ Θ] {θ : Θ →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) :
    cliffordBilin θ (.id ℝ Θ) = ((Module.finrank ℝ Θ : ℝ) / 2) • 1 := by
  rw [hθ.cliffordBilin_of_symm ContinuousLinearMap.adjoint_id]
  congr 2
  exact LinearMap.trace_id ℝ Θ

/-- All hypotheses together: the plane, its rotation by a right angle and the representation of
Jordan and Wigner on a space of dimension four. The operator is not `0`. -/
example : ∃ B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), adjoint B = -B ∧
    cliffordBilin (jordanWigner (Fin 2)) B * cliffordBilin (jordanWigner (Fin 2)) B = -1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap (b.toBasis.constr ℝ ![b 1, -b 0])
  have h (i) : B (b i) = ![b 1, -b 0] i := by
    rw [← b.coe_toBasis]
    exact b.toBasis.constr_basis ℝ _ i
  have h0 : B (b 0) = b 1 := h 0
  have h1 : B (b 1) = -b 0 := h 1
  refine ⟨B, ?_, isCliffordRep_jordanWigner.cliffordBilin_mul_self_of_plane b h0 h1⟩
  have h01 : ⟪b 0, b 1⟫_ℝ = 0 := b.inner_eq_zero (by decide)
  have h10 : ⟪b 1, b 0⟫_ℝ = 0 := b.inner_eq_zero (by decide)
  refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => b.toBasis.ext_elem fun j => ?_)
  rw [b.coe_toBasis_repr_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b.repr_apply_apply,
    b.coe_toBasis]
  change ⟪b j, adjoint B (b i)⟫_ℝ = ⟪b j, -B (b i)⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_right, inner_neg_right]
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h01, h10, inner_neg_left, inner_neg_right]
