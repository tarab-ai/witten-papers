/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.OrthonormalTrace
import Geomlib.Forms.OneWedge
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Positivity.Finset

/-!
# The inner product of alternating maps

Let `V` be a Euclidean space and `F` a normed space. The norm of a continuous alternating map
`α : V [⋀^Fin n]→L[ℝ] F` that is used for differential forms on a Riemannian manifold is

`|α|² = (1 / n!) ∑ ‖α (b i₁, …, b iₙ)‖²`,

the sum over all `n`-tuples of vectors of an orthonormal basis `b`. The factor corrects the
repetitions: the sum over increasing tuples, without the factor, is the same. This is `formNorm`. If
`F` is an inner product space over `𝕜 = ℝ` or `ℂ`, then `formInner 𝕜 α β` is the inner product.

## Main statements

* `formInner_eq`, `formNorm_sq_eq`: every orthonormal basis may be used.
* `formInner_oneWedge`: `ℓ ∧ ·` and the contraction with the vector `v` that represents `ℓ` are
  adjoint: `⟪ℓ ∧ α, β⟫ = ⟪α, ι_v β⟫`.
* `formNorm_oneWedge_sq_add`: `|ℓ ∧ α|² + |ι_v α|² = |ℓ|² |α|²`; so `formNorm_oneWedge_le` and
  `formNorm_curryLeft_le`.
* `norm_le_formNorm`, `formNorm_le`: comparison with the operator norm.
* `formInner_comp_linearIsometryEquiv`, `formNorm_comp_linearIsometryEquiv`: invariance.
* `FormFibre V F n`: the alternating maps with this inner product, as a type of its own.
-/

open ContinuousAlternatingMap (oneWedge oneWedge_apply curryLeft_apply_apply curryLeft_oneWedge
  curryLeft_oneWedge_zero curryLeft_curryLeft_comm)
open Finset
open scoped Nat

variable {𝕜 : Type*} [RCLike 𝕜] {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-! ### The sum over all tuples -/

section altSum

variable [InnerProductSpace 𝕜 F]

/-- The sum over all tuples, for a family `b` of vectors. An auxiliary notion for the proofs. -/
private noncomputable def altSum (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] (b : ι → V)
    (α β : V [⋀^Fin n]→L[ℝ] F) : 𝕜 :=
  ∑ i : Fin n → ι, inner 𝕜 (α (b ∘ i)) (β (b ∘ i))

private theorem altSum_succ (b : ι → V) (α β : V [⋀^Fin (n + 1)]→L[ℝ] F) :
    altSum 𝕜 b α β = ∑ i, altSum 𝕜 b (α.curryLeft (b i)) (β.curryLeft (b i)) := by
  unfold altSum
  rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have : b ∘ (Fin.consEquiv fun _ => ι) (i, j) = Matrix.vecCons (b i) (b ∘ j) := by
    funext k
    refine Fin.cases rfl (fun k => rfl) k
  rw [this]
  rfl

variable [IsScalarTower ℝ 𝕜 F]

private theorem inner_smul_left_real (r : ℝ) (x y : F) :
    inner 𝕜 (r • x) y = (r : 𝕜) * inner 𝕜 x y := by
  rw [← algebraMap_smul 𝕜 r x, inner_smul_left, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]

private theorem inner_smul_right_real (r : ℝ) (x y : F) :
    inner 𝕜 x (r • y) = (r : 𝕜) * inner 𝕜 x y := by
  rw [← algebraMap_smul 𝕜 r y, inner_smul_right, RCLike.algebraMap_eq_ofReal]

/-- The map `(u, w) ↦ altSum b (ι_u α) (ι_w β)`. -/
private noncomputable def altSumBilin (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] (b : ι → V) (α β : V [⋀^Fin (n + 1)]→L[ℝ] F) : V →ₗ[ℝ] V →ₗ[ℝ] 𝕜 :=
  LinearMap.mk₂ ℝ (fun u w => altSum 𝕜 b (α.curryLeft u) (β.curryLeft w))
    (fun u u' w => by simp [altSum, inner_add_left, sum_add_distrib])
    (fun c u w => by simp [altSum, inner_smul_left_real, mul_sum, Algebra.smul_def])
    (fun u w w' => by simp [altSum, inner_add_right, sum_add_distrib])
    (fun c u w => by simp [altSum, inner_smul_right_real, mul_sum, Algebra.smul_def])

private theorem altSum_basis_eq (b : OrthonormalBasis ι ℝ V) (b' : OrthonormalBasis ι' ℝ V) :
    ∀ {n : ℕ} (α β : V [⋀^Fin n]→L[ℝ] F), altSum 𝕜 b α β = altSum 𝕜 b' α β
  | 0, α, β => by
    simp only [altSum, univ_unique, sum_singleton]
    congr 2 <;> exact Subsingleton.elim _ _
  | n + 1, α, β => by
    rw [altSum_succ, altSum_succ]
    simp only [altSum_basis_eq b b']
    exact b.sum_apply_apply_eq b' (altSumBilin 𝕜 b' α β)

/-- `ℓ ∧ ·` and the contraction with the vector that represents `ℓ` are adjoint, before the
normalisation. -/
private theorem altSum_oneWedge (b : OrthonormalBasis ι ℝ V) {ℓ : V →L[ℝ] ℝ} {u : V}
    (hu : ∀ w, ℓ w = inner ℝ u w) : ∀ {n : ℕ} (α : V [⋀^Fin n]→L[ℝ] F)
      (β : V [⋀^Fin (n + 1)]→L[ℝ] F),
      altSum 𝕜 b (oneWedge ℓ α) β = (n + 1) * altSum 𝕜 b α (β.curryLeft u)
  | 0, α, β => by
    rw [altSum_succ, ← b.sum_smul_eq_of_forall_inner hu]
    simp [curryLeft_oneWedge_zero, altSum, inner_smul_left_real, inner_smul_right_real, inner_sum,
      _root_.sum_apply]
  | n + 1, α, β => by
    have hA : ∀ (c : ℝ) (x y : V [⋀^Fin (n + 1)]→L[ℝ] F),
        altSum 𝕜 b (c • x) y = c * altSum 𝕜 b x y := by
      intro c x y
      simp [altSum, inner_smul_left_real, mul_sum]
    have hS : ∀ (x x' y : V [⋀^Fin (n + 1)]→L[ℝ] F),
        altSum 𝕜 b (x - x') y = altSum 𝕜 b x y - altSum 𝕜 b x' y := by
      intro x x' y
      simp [altSum, inner_sub_left]
    have e1 : ∑ i, (ℓ (b i) : 𝕜) * altSum 𝕜 b α (β.curryLeft (b i)) =
        altSum 𝕜 b α (β.curryLeft u) := by
      rw [← b.sum_smul_eq_of_forall_inner hu]
      simp only [map_sum, altSum, map_smul, mul_sum, _root_.sum_apply, inner_sum,
        _root_.smul_apply, inner_smul_right_real]
      rw [sum_comm]
    have e2 : ∑ i, altSum 𝕜 b (α.curryLeft (b i)) ((β.curryLeft (b i)).curryLeft u) =
        -altSum 𝕜 b α (β.curryLeft u) := by
      rw [altSum_succ, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [curryLeft_curryLeft_comm]
      simp [altSum]
    rw [altSum_succ]
    simp only [curryLeft_oneWedge, hS, hA, altSum_oneWedge b hu, sum_sub_distrib, ← mul_sum]
    rw [e1, e2]
    push_cast
    ring

omit [IsScalarTower ℝ 𝕜 F] in
private theorem altSum_self (b : ι → V) (α : V [⋀^Fin n]→L[ℝ] F) :
    altSum 𝕜 b α α = ((∑ i : Fin n → ι, ‖α (b ∘ i)‖ ^ 2 : ℝ) : 𝕜) := by
  simp [altSum, inner_self_eq_norm_sq_to_K]

end altSum

/-! ### The inner product and the norm -/

variable [FiniteDimensional ℝ V]

/-- **The inner product of alternating maps**: `(1 / n!) ∑ ⟪α (b i₁, …), β (b i₁, …)⟫`, the sum over
all tuples of vectors of an orthonormal basis. By `formInner_eq` the basis does not matter. -/
noncomputable def formInner (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    (α β : V [⋀^Fin n]→L[ℝ] F) : 𝕜 :=
  (n ! : 𝕜)⁻¹ * ∑ i : Fin n → Fin (Module.finrank ℝ V),
    inner 𝕜 (α (stdOrthonormalBasis ℝ V ∘ i)) (β (stdOrthonormalBasis ℝ V ∘ i))

/-- **The norm of an alternating map** that belongs to `formInner`. The definition makes sense for
values in every normed space; that the basis does not matter is true for values in an inner product
space (`formNorm_sq_eq`). -/
noncomputable def formNorm (α : V [⋀^Fin n]→L[ℝ] F) : ℝ :=
  √((n ! : ℝ)⁻¹ * ∑ i : Fin n → Fin (Module.finrank ℝ V), ‖α (stdOrthonormalBasis ℝ V ∘ i)‖ ^ 2)

theorem formNorm_nonneg (α : V [⋀^Fin n]→L[ℝ] F) : 0 ≤ formNorm α := Real.sqrt_nonneg _

private theorem formNorm_sq (α : V [⋀^Fin n]→L[ℝ] F) : formNorm α ^ 2 =
    (n ! : ℝ)⁻¹ * ∑ i : Fin n → Fin (Module.finrank ℝ V),
      ‖α (stdOrthonormalBasis ℝ V ∘ i)‖ ^ 2 := Real.sq_sqrt (by positivity)

/-- `formNorm α ^ 2 ≤ (dim V) ^ n / n! * ‖α‖ ^ 2`, with the operator norm on the right. -/
theorem formNorm_le (α : V [⋀^Fin n]→L[ℝ] F) :
    formNorm α ^ 2 ≤ (n ! : ℝ)⁻¹ * (Module.finrank ℝ V : ℝ) ^ n * ‖α‖ ^ 2 := by
  rw [formNorm_sq, mul_assoc]
  gcongr
  have h : ∀ i : Fin n → Fin (Module.finrank ℝ V),
      ‖α (stdOrthonormalBasis ℝ V ∘ i)‖ ^ 2 ≤ ‖α‖ ^ 2 := by
    intro i
    gcongr
    refine (α.le_opNorm _).trans_eq ?_
    simp
  calc _ ≤ ∑ _i : Fin n → Fin (Module.finrank ℝ V), ‖α‖ ^ 2 := sum_le_sum fun i _ => h i
    _ = _ := by simp

section inner

variable [InnerProductSpace 𝕜 F]

/-- **`⟪α, α⟫ = |α|²`**. -/
theorem formInner_self (α : V [⋀^Fin n]→L[ℝ] F) : formInner 𝕜 α α = (formNorm α : 𝕜) ^ 2 := by
  rw [← RCLike.ofReal_pow, formNorm_sq]
  simp [formInner, inner_self_eq_norm_sq_to_K]

/-- The real inner product of `F` gives the real part of `formInner 𝕜`: the inner products of `F`
over `ℝ` and over `𝕜` have the same norm. -/
theorem formInner_real_eq_re {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [InnerProductSpace 𝕜 F] (α β : V [⋀^Fin n]→L[ℝ] F) :
    formInner ℝ α β = RCLike.re (formInner 𝕜 α β) := by
  have h : ∀ x y : F, inner ℝ x y = RCLike.re (inner 𝕜 x y) := fun x y => by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  have h1 : ((n ! : 𝕜)⁻¹) = (((n ! : ℝ)⁻¹ : ℝ) : 𝕜) := by push_cast; rfl
  rw [formInner, formInner, h1, RCLike.re_ofReal_mul, map_sum]
  simp only [h]

theorem formNorm_sq_eq_re (α : V [⋀^Fin n]→L[ℝ] F) :
    formNorm α ^ 2 = RCLike.re (formInner 𝕜 α α) := by
  rw [formInner_self, ← RCLike.ofReal_pow, RCLike.ofReal_re]

theorem formInner_conj_symm (α β : V [⋀^Fin n]→L[ℝ] F) :
    starRingEnd 𝕜 (formInner 𝕜 β α) = formInner 𝕜 α β := by simp [formInner]

theorem formInner_add_left (α α' β : V [⋀^Fin n]→L[ℝ] F) :
    formInner 𝕜 (α + α') β = formInner 𝕜 α β + formInner 𝕜 α' β := by
  simp [formInner, inner_add_left, sum_add_distrib, mul_add]

theorem formInner_add_right (α β β' : V [⋀^Fin n]→L[ℝ] F) :
    formInner 𝕜 α (β + β') = formInner 𝕜 α β + formInner 𝕜 α β' := by
  simp [formInner, inner_add_right, sum_add_distrib, mul_add]

theorem formInner_smul_left [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (α β : V [⋀^Fin n]→L[ℝ] F) :
    formInner 𝕜 (c • α) β = starRingEnd 𝕜 c * formInner 𝕜 α β := by
  simp only [formInner, _root_.smul_apply, inner_smul_left, ← mul_sum]
  ring

theorem formInner_smul_right [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (α β : V [⋀^Fin n]→L[ℝ] F) :
    formInner 𝕜 α (c • β) = c * formInner 𝕜 α β := by
  simp only [formInner, _root_.smul_apply, inner_smul_right, ← mul_sum]
  ring

variable [IsScalarTower ℝ 𝕜 F]

private theorem formInner_eq_altSum (b : OrthonormalBasis ι ℝ V) (α β : V [⋀^Fin n]→L[ℝ] F) :
    formInner 𝕜 α β = (n ! : 𝕜)⁻¹ * altSum 𝕜 b α β := by
  rw [altSum_basis_eq b (stdOrthonormalBasis ℝ V)]
  rfl

/-- **Every orthonormal basis may be used.** -/
theorem formInner_eq (b : OrthonormalBasis ι ℝ V) (α β : V [⋀^Fin n]→L[ℝ] F) :
    formInner 𝕜 α β =
      (n ! : 𝕜)⁻¹ * ∑ i : Fin n → ι, inner 𝕜 (α (b ∘ i)) (β (b ∘ i)) :=
  formInner_eq_altSum b α β

variable (𝕜) in
include 𝕜 in
/-- Every orthonormal basis may be used for the norm. -/
theorem formNorm_sq_eq (b : OrthonormalBasis ι ℝ V) (α : V [⋀^Fin n]→L[ℝ] F) :
    formNorm α ^ 2 = (n ! : ℝ)⁻¹ * ∑ i : Fin n → ι, ‖α (b ∘ i)‖ ^ 2 := by
  have h := formInner_self (𝕜 := 𝕜) α
  rw [formInner_eq_altSum b, altSum_self] at h
  refine RCLike.ofReal_injective (K := 𝕜) ?_
  push_cast at h ⊢
  exact h.symm

/-- In degree `0` the norm is the norm of the value. -/
theorem formNorm_of_isEmpty (α : V [⋀^Fin 0]→L[ℝ] F) : formNorm α = ‖α ![]‖ := by
  have h : ∀ v : Fin 0 → V, α v = α ![] := fun v => congrArg α (Subsingleton.elim _ _)
  rw [← Real.sqrt_sq (formNorm_nonneg α), formNorm_sq]
  simp [h]

/-- In degree `n + 1`: `(n + 1) ⟪α, β⟫ = ∑ ⟪ι_{b i} α, ι_{b i} β⟫`. -/
theorem succ_mul_formInner (b : OrthonormalBasis ι ℝ V) (α β : V [⋀^Fin (n + 1)]→L[ℝ] F) :
    (n + 1 : 𝕜) * formInner 𝕜 α β =
      ∑ i, formInner 𝕜 (α.curryLeft (b i)) (β.curryLeft (b i)) := by
  simp only [formInner_eq_altSum b, ← mul_sum]
  rw [← altSum_succ, Nat.factorial_succ]
  have h1 : (n + 1 : 𝕜) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast
  field_simp

/-- **`ℓ ∧ ·` and the contraction with the vector `v` that represents `ℓ` are adjoint**:
`⟪ℓ ∧ α, β⟫ = ⟪α, ι_v β⟫`. -/
theorem formInner_oneWedge {ℓ : V →L[ℝ] ℝ} {v : V} (hv : ∀ w, ℓ w = inner ℝ v w)
    (α : V [⋀^Fin n]→L[ℝ] F) (β : V [⋀^Fin (n + 1)]→L[ℝ] F) :
    formInner 𝕜 (oneWedge ℓ α) β = formInner 𝕜 α (β.curryLeft v) := by
  have b := stdOrthonormalBasis ℝ V
  rw [formInner_eq_altSum b, formInner_eq_altSum b, altSum_oneWedge b hv, Nat.factorial_succ]
  have h1 : (n + 1 : 𝕜) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast
  field_simp

end inner

/-! ### The vector that represents a linear form -/

/-- The vector that represents the linear form `ℓ`: `ℓ w = ⟪oneFormSharp ℓ, w⟫`. In Mathlib this is
`(InnerProductSpace.toDual ℝ V).symm ℓ`, which asks for an instance `CompleteSpace V`. -/
noncomputable def oneFormSharp (ℓ : V →L[ℝ] ℝ) : V :=
  ∑ i, ℓ (stdOrthonormalBasis ℝ V i) • stdOrthonormalBasis ℝ V i

theorem inner_oneFormSharp (ℓ : V →L[ℝ] ℝ) (w : V) : inner ℝ (oneFormSharp ℓ) w = ℓ w := by
  conv_rhs => rw [← (stdOrthonormalBasis ℝ V).sum_repr w]
  rw [oneFormSharp, sum_inner, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, map_smul, OrthonormalBasis.repr_apply_apply, smul_eq_mul, mul_comm]

theorem oneFormSharp_eq_iff {ℓ : V →L[ℝ] ℝ} {v : V} :
    oneFormSharp ℓ = v ↔ ∀ w, ℓ w = inner ℝ v w :=
  ⟨fun h w => by rw [← h, inner_oneFormSharp], fun h =>
    (stdOrthonormalBasis ℝ V).sum_smul_eq_of_forall_inner h⟩

theorem oneFormSharp_eq_toDual_symm [CompleteSpace V] (ℓ : V →L[ℝ] ℝ) :
    oneFormSharp ℓ = (InnerProductSpace.toDual ℝ V).symm ℓ :=
  oneFormSharp_eq_iff.2 fun w => by simp

omit [FiniteDimensional ℝ V] in
/-- The norm of a linear form is the norm of the vector that represents it. -/
theorem norm_eq_of_forall_inner {ℓ : V →L[ℝ] ℝ} {v : V} (hv : ∀ w, ℓ w = inner ℝ v w) :
    ‖ℓ‖ = ‖v‖ := by
  have h : ℓ = innerSL ℝ v := by
    ext w
    simp [hv]
  rw [h, innerSL_apply_norm]

theorem norm_oneFormSharp (ℓ : V →L[ℝ] ℝ) : ‖oneFormSharp ℓ‖ = ‖ℓ‖ :=
  (norm_eq_of_forall_inner fun w => (inner_oneFormSharp ℓ w).symm).symm

/-! ### The wedge product with a linear form -/

section inner

variable [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

variable (𝕜) in
include 𝕜 in
/-- **`|ℓ ∧ α|² + |ι_v α|² = |ℓ|² |α|²`**, where `v` represents `ℓ`. -/
theorem formNorm_oneWedge_sq_add {ℓ : V →L[ℝ] ℝ} {v : V} (hv : ∀ w, ℓ w = inner ℝ v w)
    (α : V [⋀^Fin (n + 1)]→L[ℝ] F) :
    formNorm (oneWedge ℓ α) ^ 2 + formNorm (α.curryLeft v) ^ 2 = ‖ℓ‖ ^ 2 * formNorm α ^ 2 := by
  have h1 : formInner 𝕜 (oneWedge ℓ α) (oneWedge ℓ α) =
      ((ℓ v : ℝ) : 𝕜) * formInner 𝕜 α α - formInner 𝕜 (α.curryLeft v) (α.curryLeft v) := by
    have h2 : ∀ β : V [⋀^Fin (n + 1)]→L[ℝ] F, formInner 𝕜 α (ℓ v • α - β) =
        ((ℓ v : ℝ) : 𝕜) * formInner 𝕜 α α - formInner 𝕜 α β := by
      intro β
      simp only [formInner, _root_.sub_apply, _root_.smul_apply,
        inner_sub_right, inner_smul_right_real, sum_sub_distrib, ← mul_sum]
      ring
    rw [formInner_oneWedge hv, curryLeft_oneWedge, h2, ← formInner_conj_symm α (oneWedge ℓ _),
      formInner_oneWedge hv, formInner_conj_symm]
  rw [formInner_self, formInner_self, formInner_self] at h1
  have h3 : formNorm (oneWedge ℓ α) ^ 2 =
      ℓ v * formNorm α ^ 2 - formNorm (α.curryLeft v) ^ 2 := by exact_mod_cast h1
  rw [h3, hv, real_inner_self_eq_norm_sq, norm_eq_of_forall_inner hv]
  ring

variable (𝕜) in
include 𝕜 in
/-- In degree `0`: `|ℓ ∧ α| = |ℓ| |α|`. -/
theorem formNorm_oneWedge_of_isEmpty (ℓ : V →L[ℝ] ℝ) (α : V [⋀^Fin 0]→L[ℝ] F) :
    formNorm (oneWedge ℓ α) = ‖ℓ‖ * formNorm α := by
  have hv := fun w => (inner_oneFormSharp ℓ w).symm
  have h1 : formInner 𝕜 (oneWedge ℓ α) (oneWedge ℓ α) =
      ((ℓ (oneFormSharp ℓ) : ℝ) : 𝕜) * formInner 𝕜 α α := by
    rw [formInner_oneWedge hv, curryLeft_oneWedge_zero]
    simp only [formInner, _root_.smul_apply, inner_smul_right_real, ← mul_sum]
    ring
  rw [formInner_self, formInner_self] at h1
  have h2 : formNorm (oneWedge ℓ α) ^ 2 = ℓ (oneFormSharp ℓ) * formNorm α ^ 2 := by
    exact_mod_cast h1
  rw [hv, real_inner_self_eq_norm_sq, norm_oneFormSharp, ← mul_pow] at h2
  exact (sq_eq_sq₀ (formNorm_nonneg _)
    (mul_nonneg (norm_nonneg _) (formNorm_nonneg _))).1 h2

variable (𝕜) in
include 𝕜 in
/-- **`|ℓ ∧ α| ≤ |ℓ| |α|`**, with the constant `1`. -/
theorem formNorm_oneWedge_le (ℓ : V →L[ℝ] ℝ) (α : V [⋀^Fin n]→L[ℝ] F) :
    formNorm (oneWedge ℓ α) ≤ ‖ℓ‖ * formNorm α := by
  rcases n with _ | n
  · exact (formNorm_oneWedge_of_isEmpty 𝕜 ℓ α).le
  · refine (sq_le_sq₀ (formNorm_nonneg _)
      (mul_nonneg (norm_nonneg _) (formNorm_nonneg _))).1 ?_
    rw [mul_pow, ← formNorm_oneWedge_sq_add 𝕜 (fun w => (inner_oneFormSharp ℓ w).symm)]
    exact le_add_of_nonneg_right (sq_nonneg _)

variable (𝕜) in
include 𝕜 in
/-- **`|ι_v α| ≤ |v| |α|`**. -/
theorem formNorm_curryLeft_le (v : V) (α : V [⋀^Fin (n + 1)]→L[ℝ] F) :
    formNorm (α.curryLeft v) ≤ ‖v‖ * formNorm α := by
  have hv : ∀ w, innerSL ℝ v w = inner ℝ v w := fun w => rfl
  refine (sq_le_sq₀ (formNorm_nonneg _)
    (mul_nonneg (norm_nonneg _) (formNorm_nonneg _))).1 ?_
  rw [mul_pow, ← norm_eq_of_forall_inner hv, ← formNorm_oneWedge_sq_add 𝕜 hv]
  exact le_add_of_nonneg_left (sq_nonneg _)

variable (𝕜) in
include 𝕜 in
theorem norm_apply_le_formNorm : ∀ {n : ℕ} (α : V [⋀^Fin n]→L[ℝ] F) (v : Fin n → V),
    ‖α v‖ ≤ formNorm α * ∏ i, ‖v i‖
  | 0, α, v => by simp [formNorm_of_isEmpty, Subsingleton.elim v ![]]
  | n + 1, α, v => by
    have h1 : α v = α.curryLeft (v 0) (Fin.tail v) := by
      rw [curryLeft_apply_apply]
      exact congrArg α (Fin.cons_self_tail v).symm
    rw [h1, Fin.prod_univ_succ]
    refine (norm_apply_le_formNorm (α.curryLeft (v 0)) (Fin.tail v)).trans ?_
    refine (mul_le_mul_of_nonneg_right (formNorm_curryLeft_le 𝕜 (v 0) α)
      (prod_nonneg fun _ _ => norm_nonneg _)).trans_eq ?_
    simp only [Fin.tail]
    ring

variable (𝕜) in
include 𝕜 in
/-- **The operator norm is at most `formNorm`**, for values in an inner product space. -/
theorem norm_le_formNorm (α : V [⋀^Fin n]→L[ℝ] F) : ‖α‖ ≤ formNorm α :=
  α.opNorm_le_bound (formNorm_nonneg α) (norm_apply_le_formNorm 𝕜 α)

end inner

/-- The operator norm is at most a constant times `formNorm`, for values in every normed space. -/
theorem norm_le_mul_formNorm (α : V [⋀^Fin n]→L[ℝ] F) :
    ‖α‖ ≤ √((n ! : ℝ) * (Module.finrank ℝ V : ℝ) ^ n) * formNorm α := by
  refine α.opNorm_le_bound (mul_nonneg (Real.sqrt_nonneg _) (formNorm_nonneg α)) fun v => ?_
  set b := stdOrthonormalBasis ℝ V with hb
  have h1 : α v = ∑ i : Fin n → Fin (Module.finrank ℝ V),
      (∏ k, inner ℝ (b (i k)) (v k)) • α (b ∘ i) := by
    have h2 : v = fun k => ∑ j, inner ℝ (b j) (v k) • b j := by
      funext k
      conv_lhs => rw [← b.sum_repr (v k)]
      simp [b.repr_apply_apply]
    conv_lhs => rw [h2]
    refine (α.toMultilinearMap.map_sum fun k j => inner ℝ (b j) (v k) • b j).trans ?_
    refine sum_congr rfl fun i _ => ?_
    exact α.toMultilinearMap.map_smul_univ (fun k => inner ℝ (b (i k)) (v k)) (b ∘ i)
  have h3 : ∀ i : Fin n → Fin (Module.finrank ℝ V),
      ‖(∏ k, inner ℝ (b (i k)) (v k)) • α (b ∘ i)‖ ≤ (∏ k, ‖v k‖) * ‖α (b ∘ i)‖ := by
    intro i
    rw [norm_smul, norm_prod]
    gcongr with k _
    exact (norm_inner_le_norm _ _).trans_eq (by simp)
  have h4 : ∑ i : Fin n → Fin (Module.finrank ℝ V), ‖α (b ∘ i)‖ ≤
      √((n ! : ℝ) * (Module.finrank ℝ V : ℝ) ^ n) * formNorm α := by
    rw [formNorm, ← hb, ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    refine (sq_sum_le_card_mul_sum_sq (s := univ)).trans_eq ?_
    have h5 : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    field_simp
  rw [h1]
  calc _ ≤ ∑ i : Fin n → Fin (Module.finrank ℝ V), (∏ k, ‖v k‖) * ‖α (b ∘ i)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun i _ => h3 i)
    _ = (∏ k, ‖v k‖) * ∑ i : Fin n → Fin (Module.finrank ℝ V), ‖α (b ∘ i)‖ := (mul_sum ..).symm
    _ ≤ (∏ k, ‖v k‖) * (√((n ! : ℝ) * (Module.finrank ℝ V : ℝ) ^ n) * formNorm α) := by gcongr
    _ = _ := mul_comm _ _

/-! ### Isometries -/

section isometry

variable [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {V' : Type*} [NormedAddCommGroup V']
  [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

/-- **The inner product is invariant under linear isometries.** -/
theorem formInner_comp_linearIsometryEquiv (L : V' ≃ₗᵢ[ℝ] V) (α β : V [⋀^Fin n]→L[ℝ] F) :
    formInner 𝕜 (α.compContinuousLinearMap (L : V' →L[ℝ] V))
      (β.compContinuousLinearMap (L : V' →L[ℝ] V)) = formInner 𝕜 α β := by
  rw [formInner_eq (stdOrthonormalBasis ℝ V'), formInner_eq ((stdOrthonormalBasis ℝ V').map L)]
  rfl

variable (𝕜) in
include 𝕜 in
theorem formNorm_comp_linearIsometryEquiv (L : V' ≃ₗᵢ[ℝ] V) (α : V [⋀^Fin n]→L[ℝ] F) :
    formNorm (α.compContinuousLinearMap (L : V' →L[ℝ] V)) = formNorm α := by
  have h := formInner_comp_linearIsometryEquiv (𝕜 := 𝕜) L α α
  rw [formInner_self, formInner_self] at h
  exact (sq_eq_sq₀ (formNorm_nonneg _) (formNorm_nonneg _)).1 (by exact_mod_cast h)

end isometry

/-! ### The alternating maps as an inner product space -/

/-- The alternating maps in the coordinates of an orthonormal basis, a linear map into a sum of
copies of `F`. The norm there is `formNorm`. -/
private noncomputable def formCoord (V F : Type*) (n : ℕ) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    V [⋀^Fin n]→L[ℝ] F →+ PiLp 2 fun _ : Fin n → Fin (Module.finrank ℝ V) => F where
  toFun α := WithLp.toLp 2 fun i => (√(n ! : ℝ))⁻¹ • α (stdOrthonormalBasis ℝ V ∘ i)
  map_zero' := by
    ext i
    simp
  map_add' α β := by
    ext i
    simp

private theorem norm_formCoord (α : V [⋀^Fin n]→L[ℝ] F) : ‖formCoord V F n α‖ = formNorm α := by
  rw [PiLp.norm_eq_of_L2, formNorm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change ‖(√(n ! : ℝ))⁻¹ • α (stdOrthonormalBasis ℝ V ∘ i)‖ ^ 2 = _
  rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _)]

@[simp]
theorem formNorm_eq_zero_iff {α : V [⋀^Fin n]→L[ℝ] F} : formNorm α = 0 ↔ α = 0 := by
  constructor
  · intro h
    have h1 := norm_le_mul_formNorm α
    rw [h, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  · rintro rfl
    rw [← norm_formCoord, map_zero, norm_zero]

@[simp]
theorem formNorm_zero : formNorm (0 : V [⋀^Fin n]→L[ℝ] F) = 0 := formNorm_eq_zero_iff.2 rfl

/-- **The triangle inequality.** -/
theorem formNorm_add_le (α β : V [⋀^Fin n]→L[ℝ] F) :
    formNorm (α + β) ≤ formNorm α + formNorm β := by
  simp only [← norm_formCoord, map_add]
  exact norm_add_le _ _

theorem formNorm_neg (α : V [⋀^Fin n]→L[ℝ] F) : formNorm (-α) = formNorm α := by
  simp only [← norm_formCoord, map_neg, norm_neg]

theorem formNorm_sub_le (α β : V [⋀^Fin n]→L[ℝ] F) :
    formNorm (α - β) ≤ formNorm α + formNorm β := by
  simp only [← norm_formCoord, map_sub]
  exact norm_sub_le _ _

/-- The scalars may be real numbers, or complex numbers if `F` is a complex space. -/
theorem formNorm_smul {R : Type*} [NormedField R] [NormedSpace R F] [SMulCommClass ℝ R F] (c : R)
    (α : V [⋀^Fin n]→L[ℝ] F) : formNorm (c • α) = ‖c‖ * formNorm α := by
  refine (sq_eq_sq₀ (formNorm_nonneg _)
    (mul_nonneg (norm_nonneg _) (formNorm_nonneg _))).1 ?_
  rw [mul_pow, formNorm_sq, formNorm_sq]
  simp only [_root_.smul_apply, norm_smul, mul_pow, ← mul_sum]
  ring

/-- **The space of the values of a differential form** of degree `n`, with the inner product
`formInner` and the norm `formNorm`: a type of its own, since Mathlib uses the operator norm for
`V [⋀^Fin n]→L[ℝ] F`. The two norms are equivalent (`FormFibre.equivL`). -/
def FormFibre (V F : Type*) (n : ℕ) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Type _ := V [⋀^Fin n]→L[ℝ] F

namespace FormFibre

omit [FiniteDimensional ℝ V] in
instance : AddCommGroup (FormFibre V F n) := inferInstanceAs (AddCommGroup (V [⋀^Fin n]→L[ℝ] F))

noncomputable instance : NormedAddCommGroup (FormFibre V F n) :=
  NormedAddCommGroup.induced _ _ (formCoord V F n) <|
    (injective_iff_map_eq_zero (formCoord V F n)).2 fun α h =>
      formNorm_eq_zero_iff.1 (by rw [← norm_formCoord, h, norm_zero])

theorem norm_eq_formNorm (α : FormFibre V F n) : ‖α‖ = formNorm (V := V) (F := F) α :=
  norm_formCoord _

instance {R : Type*} [NormedField R] [NormedSpace R F] [SMulCommClass ℝ R F] :
    Module R (FormFibre V F n) := inferInstanceAs (Module R (V [⋀^Fin n]→L[ℝ] F))

instance {R : Type*} [NormedField R] [NormedSpace R F] [SMulCommClass ℝ R F] :
    NormedSpace R (FormFibre V F n) where
  norm_smul_le c α := by
    rw [norm_eq_formNorm, norm_eq_formNorm]
    exact (formNorm_smul (V := V) (F := F) c α).le

noncomputable instance [InnerProductSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    InnerProductSpace 𝕜 (FormFibre V F n) where
  inner α β := formInner 𝕜 (V := V) (F := F) α β
  norm_sq_eq_re_inner α := (congrArg (· ^ 2) (norm_eq_formNorm α)).trans (formNorm_sq_eq_re _)
  conj_inner_symm _ _ := formInner_conj_symm _ _
  add_left _ _ _ := formInner_add_left _ _ _
  smul_left _ _ _ := formInner_smul_left _ _ _

theorem inner_eq_formInner [InnerProductSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (α β : FormFibre V F n) :
    inner 𝕜 α β = formInner 𝕜 (V := V) (F := F) α β := rfl

/-- The identity as a continuous linear equivalence from `FormFibre V F n` to the space of
alternating maps with the operator norm. -/
noncomputable def equivL (V F : Type*) (n : ℕ) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    FormFibre V F n ≃L[ℝ] V [⋀^Fin n]→L[ℝ] F :=
  let i : FormFibre V F n ≃ₗ[ℝ] V [⋀^Fin n]→L[ℝ] F := LinearEquiv.refl ℝ _
  i.toContinuousLinearEquivOfBounds (√((n ! : ℝ) * (Module.finrank ℝ V : ℝ) ^ n))
    (√((n ! : ℝ)⁻¹ * (Module.finrank ℝ V : ℝ) ^ n))
    (fun α => by
      rw [norm_eq_formNorm]
      exact norm_le_mul_formNorm _)
    fun α => by
      rw [norm_eq_formNorm]
      refine (sq_le_sq₀ (formNorm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact formNorm_le _

@[simp]
theorem equivL_apply (α : FormFibre V F n) : equivL V F n α = α := rfl

@[simp]
theorem equivL_symm_apply (α : V [⋀^Fin n]→L[ℝ] F) : (equivL V F n).symm α = α := rfl

instance [CompleteSpace F] : CompleteSpace (FormFibre V F n) :=
  (completeSpace_congr (e := (equivL V F n).toEquiv) (equivL V F n).isUniformEmbedding).2
    inferInstance

instance [FiniteDimensional ℝ F] : FiniteDimensional ℝ (FormFibre V F n) := by
  -- the values on the vectors of a basis determine the form
  let A : FormFibre V F n →ₗ[ℝ] (Fin n → Fin (Module.finrank ℝ V)) → F :=
    LinearMap.pi fun i => (ContinuousAlternatingMap.apply ℝ V F
      (stdOrthonormalBasis ℝ V ∘ i)).toLinearMap ∘ₗ (equivL V F n).toLinearMap
  refine FiniteDimensional.of_injective A ((injective_iff_map_eq_zero A).2 fun α h => ?_)
  refine formNorm_eq_zero_iff.1 ((sq_eq_zero_iff).1 ((formNorm_sq (equivL V F n α)).trans ?_))
  rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
  rw [show equivL V F n α (stdOrthonormalBasis ℝ V ∘ i) = 0 from congrFun h i, norm_zero, sq,
    mul_zero]

end FormFibre

section

variable [InnerProductSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

@[simp]
theorem formInner_zero_left (β : V [⋀^Fin n]→L[ℝ] F) : formInner 𝕜 0 β = 0 :=
  inner_zero_left (E := FormFibre V F n) β

@[simp]
theorem formInner_zero_right (α : V [⋀^Fin n]→L[ℝ] F) : formInner 𝕜 α 0 = 0 :=
  inner_zero_right (E := FormFibre V F n) α

theorem formInner_sub_left (α α' β : V [⋀^Fin n]→L[ℝ] F) :
    formInner 𝕜 (α - α') β = formInner 𝕜 α β - formInner 𝕜 α' β :=
  inner_sub_left (E := FormFibre V F n) α α' β

theorem formInner_sub_right (α β β' : V [⋀^Fin n]→L[ℝ] F) :
    formInner 𝕜 α (β - β') = formInner 𝕜 α β - formInner 𝕜 α β' :=
  inner_sub_right (E := FormFibre V F n) α β β'

theorem continuous_formInner_left (β : V [⋀^Fin n]→L[ℝ] F) :
    Continuous fun α : V [⋀^Fin n]→L[ℝ] F => formInner 𝕜 α β :=
  Continuous.inner (E := FormFibre V F n) (FormFibre.equivL V F n).symm.continuous
    continuous_const

end

/-- **The inequality of Cauchy and Schwarz.** -/
theorem norm_formInner_le [InnerProductSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (α β : V [⋀^Fin n]→L[ℝ] F) : ‖formInner 𝕜 α β‖ ≤ formNorm α * formNorm β := by
  refine (norm_inner_le_norm (𝕜 := 𝕜) (E := FormFibre V F n) α β).trans_eq ?_
  exact congrArg₂ (· * ·) (FormFibre.norm_eq_formNorm α) (FormFibre.norm_eq_formNorm β)
