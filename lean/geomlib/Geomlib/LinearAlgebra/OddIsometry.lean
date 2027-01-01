/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Linear isometries in odd dimensions

Context (true and complete): pure mathematics. Nothing here concerns cryptography or security.

An orthogonal matrix of odd size and determinant `1` has the eigenvalue `1`. So the square of a
linear isometry `g` of a Euclidean space of odd dimension fixes a vector. If a group of linear
isometries acts freely on the unit sphere, then `g² = 1` for its elements, and it is contained in
`{1, -1}`.

## Main statements

* `LinearIsometryEquiv.exists_apply_apply_eq_self`: `g²` has a fixed vector.
* `LinearIsometryEquiv.eq_one_or_eq_neg_of_odd`: a group that acts freely on a sphere of even
  dimension is contained in `{1, -1}`.
-/

open Module Matrix

/-- An orthogonal matrix of odd size and determinant `1` has the eigenvalue `1`. -/
theorem Matrix.exists_mulVec_eq_self_of_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hι : Odd (Fintype.card ι)) (hM : M * Mᵀ = 1) (hd : M.det = 1) :
    ∃ v ≠ 0, M *ᵥ v = v := by
  have h1 : (M - 1).det = -(M - 1).det := by
    have h2 : M - 1 = M * (1 - M)ᵀ := by
      rw [transpose_sub, transpose_one, mul_sub, mul_one, hM]
    nth_rewrite 1 [h2]
    rw [det_mul, hd, one_mul, det_transpose, ← neg_sub, det_neg, hι.neg_one_pow, neg_one_mul]
  obtain ⟨v, hv, hv'⟩ := exists_mulVec_eq_zero_iff.2 (self_eq_neg.1 h1)
  exact ⟨v, hv, by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at hv'⟩

namespace LinearIsometryEquiv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In odd dimensions the square of a linear isometry has a fixed vector. -/
theorem exists_apply_apply_eq_self (hV : Odd (finrank ℝ V)) (g : V ≃ₗᵢ[ℝ] V) :
    ∃ v ≠ 0, g (g v) = v := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos hV.pos
  let b := stdOrthonormalBasis ℝ V
  let M := LinearMap.toMatrix b.toBasis b.toBasis g.toLinearEquiv.toLinearMap
  have h1 : M * Mᵀ = 1 := (mem_unitaryGroup_iff.1 (g.toMatrix_mem_unitaryGroup b b) :)
  have h2 : (M * M) * (M * M)ᵀ = 1 := by
    rw [transpose_mul, ← mul_assoc, mul_assoc M M, h1, mul_one, h1]
  have h3 : (M * M).det = 1 := by
    have h4 := congrArg det h1
    rwa [det_mul, det_transpose, det_one, ← det_mul] at h4
  obtain ⟨v, hv, hv'⟩ := exists_mulVec_eq_self_of_odd (by rwa [Fintype.card_fin]) h2 h3
  have h4 (u : V) : b.repr (g u) = WithLp.toLp 2 (M *ᵥ (b.repr u).ofLp) := by
    ext i
    exact (congrFun (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis
      g.toLinearEquiv.toLinearMap u) i).symm
  refine ⟨b.repr.symm (WithLp.toLp 2 v), fun h5 => hv ?_, b.repr.injective ?_⟩
  · rw [LinearIsometryEquiv.map_eq_zero_iff] at h5
    exact (WithLp.toLp_eq_zero 2).1 h5
  · rw [h4, h4, b.repr.apply_symm_apply]
    exact congrArg (WithLp.toLp 2) ((mulVec_mulVec _ _ _).trans hv')

/-- **A group of linear isometries of a Euclidean space of odd dimension that acts freely on the
unit sphere is contained in `{1, -1}`.** -/
theorem eq_one_or_eq_neg_of_odd (hV : Odd (finrank ℝ V)) {Γ : Subgroup (V ≃ₗᵢ[ℝ] V)}
    (hΓ : ∀ g ∈ Γ, g ≠ 1 → ∀ v, g v = v → v = 0) {g : V ≃ₗᵢ[ℝ] V} (hg : g ∈ Γ) :
    g = 1 ∨ g = LinearIsometryEquiv.neg ℝ := by
  refine or_iff_not_imp_left.2 fun h1 => LinearIsometryEquiv.ext fun v => ?_
  obtain ⟨u, hu, hu'⟩ := exists_apply_apply_eq_self hV g
  have h2 : g * g = 1 := by
    by_contra h3
    exact hu (hΓ _ (mul_mem hg hg) h3 u hu')
  have h3 : g (g v) = v := LinearIsometryEquiv.congr_fun h2 v
  have h4 : g v + v = 0 := hΓ g hg h1 _ (by rw [map_add, h3, add_comm])
  exact eq_neg_of_add_eq_zero_left h4

end LinearIsometryEquiv
