/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.LinearAlgebra.CrossProductForm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cross products on Euclidean vector spaces

Context (true and complete): pure mathematics. Nothing here concerns cryptography or security.

A cross product on a real inner product space `V` is a bilinear map `P : V × V → V` such that
`P u v` is orthogonal to `u` and `v`, and `|P u v|² = |u|² |v|² - ⟪u, v⟫²`. `CrossProductForm.lean`
treats the same objects by the coefficients of the `3`-form `⟪P u v, w⟫`; here no basis is used, so
that a cross product can be moved to other spaces.

## Main statements

* `IsVectorCrossProduct.apply_apply`: `u × (u × v) = ⟪u, v⟫ u - |u|² v`.
* `IsVectorCrossProduct.apply_apply_add`: the polarised form.
* `IsVectorCrossProduct.conj`: a cross product can be moved with a linear isometry.
* `IsVectorCrossProduct.map_apply`: an isometry that preserves the `3`-form preserves the product.
* `IsCrossProductForm.isVectorCrossProduct`: the cross product of a form in coordinates.
-/

open scoped RealInnerProductSpace

noncomputable section

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

/-- `P` is a **cross product**: `P u v` is orthogonal to `u` and `v`, and its length is the area of
the parallelogram of `u` and `v`. -/
structure IsVectorCrossProduct (P : V →ₗ[ℝ] V →ₗ[ℝ] V) : Prop where
  inner_left : ∀ u v, ⟪P u v, u⟫ = 0
  inner_right : ∀ u v, ⟪P u v, v⟫ = 0
  norm_sq : ∀ u v, ‖P u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2

namespace IsVectorCrossProduct

variable {P : V →ₗ[ℝ] V →ₗ[ℝ] V}

/-- `u × u = 0`. -/
theorem self (h : IsVectorCrossProduct P) (u : V) : P u u = 0 := by
  have h1 := h.norm_sq u u
  rw [real_inner_self_eq_norm_sq] at h1
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h1.trans (by ring)))

/-- `v × u = -(u × v)`. -/
theorem swap (h : IsVectorCrossProduct P) (u v : V) : P v u = -P u v := by
  have h1 := h.self (u + v)
  simp only [map_add, LinearMap.add_apply, h.self, zero_add, add_zero] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- The form `⟪u × v, w⟫` is antisymmetric in `v` and `w`. -/
theorem inner_swap_right (h : IsVectorCrossProduct P) (u v w : V) :
    ⟪P u w, v⟫ = -⟪P u v, w⟫ := by
  have h1 := h.inner_right u (v + w)
  simp only [map_add, inner_add_left, inner_add_right, h.inner_right, zero_add, add_zero] at h1
  linarith

/-- The form `⟪u × v, w⟫` does not change under a cyclic permutation. -/
theorem inner_cyclic (h : IsVectorCrossProduct P) (u v w : V) : ⟪P v w, u⟫ = ⟪P u v, w⟫ := by
  rw [h.inner_swap_right v u w, h.swap u v, inner_neg_left, neg_neg]

/-- `v ↦ u × v` is antisymmetric. -/
theorem inner_apply_left (h : IsVectorCrossProduct P) (u v w : V) :
    ⟪P u v, w⟫ = -⟪v, P u w⟫ := by
  rw [real_inner_comm (P u w) v, h.inner_swap_right]

/-- `⟪u × v, u × w⟫ = |u|² ⟪v, w⟫ - ⟪u, v⟫ ⟪u, w⟫`. -/
theorem inner_apply_apply (h : IsVectorCrossProduct P) (u v w : V) :
    ⟪P u v, P u w⟫ = ‖u‖ ^ 2 * ⟪v, w⟫ - ⟪u, v⟫ * ⟪u, w⟫ := by
  have h1 := h.norm_sq u (v + w)
  rw [map_add, norm_add_sq_real, norm_add_sq_real, h.norm_sq, h.norm_sq, inner_add_right] at h1
  linarith

/-- `u × (u × v) = ⟪u, v⟫ u - |u|² v`. -/
theorem apply_apply (h : IsVectorCrossProduct P) (u v : V) :
    P u (P u v) = ⟪u, v⟫ • u - ‖u‖ ^ 2 • v := by
  refine ext_inner_right ℝ fun w => ?_
  rw [h.inner_apply_left, h.inner_apply_apply, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left]
  ring

/-- `u × (v × w) + v × (u × w) = ⟪u, w⟫ v + ⟪v, w⟫ u - 2 ⟪u, v⟫ w`. -/
theorem apply_apply_add (h : IsVectorCrossProduct P) (u v w : V) :
    P u (P v w) + P v (P u w) = ⟪u, w⟫ • v + ⟪v, w⟫ • u - (2 * ⟪u, v⟫) • w := by
  have h1 := h.apply_apply (u + v) w
  simp only [map_add, LinearMap.add_apply, h.apply_apply, norm_add_sq_real, inner_add_left] at h1
  have h2 : P u (P v w) + P v (P u w) = (⟪u, w⟫ • u - ‖u‖ ^ 2 • w + P v (P u w) +
      (P u (P v w) + (⟪v, w⟫ • v - ‖v‖ ^ 2 • w))) -
        (⟪u, w⟫ • u - ‖u‖ ^ 2 • w) - (⟪v, w⟫ • v - ‖v‖ ^ 2 • w) := by abel
  rw [h2, h1]
  module

/-- The cross product, moved with a linear isometry. -/
def conj (P : V →ₗ[ℝ] V →ₗ[ℝ] V) (e : V ≃ₗᵢ[ℝ] W) : W →ₗ[ℝ] W →ₗ[ℝ] W :=
  LinearMap.mk₂ ℝ (fun u v => e (P (e.symm u) (e.symm v))) (by simp) (by simp) (by simp) (by simp)

/-- The value of the moved cross product. -/
theorem conj_apply (P : V →ₗ[ℝ] V →ₗ[ℝ] V) (e : V ≃ₗᵢ[ℝ] W) (u v : W) :
    conj P e u v = e (P (e.symm u) (e.symm v)) := rfl

/-- A cross product can be moved with a linear isometry. -/
theorem isVectorCrossProduct_conj (h : IsVectorCrossProduct P) (e : V ≃ₗᵢ[ℝ] W) :
    IsVectorCrossProduct (conj P e) where
  inner_left u v := by
    have h1 := (e.inner_map_map (P (e.symm u) (e.symm v)) (e.symm u)).trans (h.inner_left _ _)
    rwa [e.apply_symm_apply] at h1
  inner_right u v := by
    have h1 := (e.inner_map_map (P (e.symm u) (e.symm v)) (e.symm v)).trans (h.inner_right _ _)
    rwa [e.apply_symm_apply] at h1
  norm_sq u v := by
    rw [conj_apply, e.norm_map, h.norm_sq, e.symm.norm_map, e.symm.norm_map, e.symm.inner_map_map]

/-- **A surjective isometry that preserves the `3`-form preserves the cross product.** -/
theorem map_apply {A : V → V} (hA : ∀ u v, ⟪A u, A v⟫ = ⟪u, v⟫)
    (hs : Function.Surjective A) (h : ∀ u v w, ⟪P (A u) (A v), A w⟫ = ⟪P u v, w⟫) (u v : V) :
    P (A u) (A v) = A (P u v) := by
  refine ext_inner_right ℝ fun w => ?_
  obtain ⟨w, rfl⟩ := hs w
  rw [h, hA]

end IsVectorCrossProduct

/-! ### The cross product of a form in coordinates -/

open Matrix

variable {ι : Type*} [Fintype ι] {c : ι → ι → ι → ℝ}

/-- The product `u × v` with `⟪u × v, w⟫ = ∑ cᵢⱼₖ uᵢ vⱼ wₖ`. -/
def formCross (c : ι → ι → ι → ℝ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.mk₂ ℝ (fun u v => WithLp.toLp 2 (crossMatrix c u.ofLp *ᵥ v.ofLp))
    (fun u u' v => by
      ext i
      simp [crossMatrix, mulVec, dotProduct, add_mul, Finset.sum_add_distrib])
    (fun r u v => by
      ext i
      simp [crossMatrix, mulVec, dotProduct, Finset.mul_sum, mul_assoc, Finset.sum_mul])
    (fun u v v' => by
      ext i
      simp [mulVec_add])
    (fun r u v => by
      ext i
      simp [mulVec_smul])

/-- The product of a form, with the matrix of the multiplication by `u`. -/
theorem formCross_apply (u v : EuclideanSpace ℝ ι) :
    formCross c u v = WithLp.toLp 2 (crossMatrix c u.ofLp *ᵥ v.ofLp) := rfl

/-- `⟪u × v, w⟫` is the form. -/
theorem inner_formCross (u v w : EuclideanSpace ℝ ι) :
    ⟪formCross c u v, w⟫ = ∑ i, ∑ j, ∑ k, c i j k * (u i * v j * w k) := by
  rw [sum_eq_crossMatrix, formCross_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

variable [DecidableEq ι]

/-- The product of `IsCrossProductForm` is a cross product. -/
theorem IsCrossProductForm.isVectorCrossProduct (h : IsCrossProductForm c) :
    IsVectorCrossProduct (formCross c) := by
  have h1 (u v w : EuclideanSpace ℝ ι) : ⟪formCross c u v, w⟫ = -⟪v, formCross c u w⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, formCross_apply, formCross_apply, dotProduct_mulVec,
      ← mulVec_transpose, h.transpose_crossMatrix, neg_mulVec, neg_dotProduct]
  have h2 (u v : EuclideanSpace ℝ ι) : ⟪formCross c u v, u⟫ = 0 := by
    rw [h1, formCross_apply, h.mulVec_self, WithLp.toLp_zero, inner_zero_right, neg_zero]
  refine ⟨h2, fun u v => ?_, fun u v => ?_⟩
  · have h3 := h1 u v v
    rw [real_inner_comm] at h3
    rw [real_inner_comm]
    linarith
  · have h3 : formCross c u (formCross c u v) = ⟪u, v⟫ • u - ‖u‖ ^ 2 • v := by
      rw [formCross_apply, formCross_apply, mulVec_mulVec, h.mul_self, sub_mulVec, smul_mulVec,
        one_mulVec, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      ext i
      simp [vecMulVec_mulVec, dotProduct_comm v.ofLp]
    rw [← real_inner_self_eq_norm_sq, h1, h3, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm u v]
    ring

end
