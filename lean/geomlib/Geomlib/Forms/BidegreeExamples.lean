/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Bidegree

/-!
# Examples for the components of bidegree `(q, p)`

The three-dimensional space with the coordinates `t, x, y` is the orthogonal sum of the line and the
plane. For `α = dt ∧ (2 dx + 3 dy) + 6 dx ∧ dy`:

* `|α|² = 49`, computed in the standard basis (`BidegreeExamples.formNorm_alpha`);
* the components are `2 dx + 3 dy` in bidegree `(1, 1)`, with the square of the norm 13, and
  `6 dx ∧ dy` in bidegree `(0, 2)`, with 36, and 0 in bidegree `(2, 0)`. So `49 = 13 + 36`, without
  a factor;
* if the plane is taken first, then the component of bidegree `(1, 1)` changes its sign.
-/

open ContinuousAlternatingMap

namespace BidegreeExamples

/-- The line. -/
noncomputable def lineInc : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun s := !₂[s, 0, 0]
  map_add' s t := by ext k; fin_cases k <;> simp
  map_smul' c s := by ext k; fin_cases k <;> simp
  norm_map' s := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]

/-- The plane. -/
noncomputable def planeInc : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := !₂[0, v 0, v 1]
  map_add' s t := by ext k; fin_cases k <;> simp
  map_smul' c s := by ext k; fin_cases k <;> simp
  norm_map' s := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]

theorem lineInc_orthogonal (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (lineInc s) (planeInc v) = 0 := by
  simp [lineInc, planeInc, PiLp.inner_apply, Fin.sum_univ_three]

theorem exists_eq_add (u : EuclideanSpace ℝ (Fin 3)) : ∃ s v, u = lineInc s + planeInc v :=
  ⟨u 0, !₂[u 1, u 2], by ext k; fin_cases k <;> simp [lineInc, planeInc]⟩

/-- The coordinate `k` as a form of degree 1. -/
noncomputable def dcoord (k : Fin 3) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ :=
  oneWedge (EuclideanSpace.proj k) (constOfIsEmpty ℝ _ (Fin 0) 1)

/-- The form `dt ∧ (2 dx + 3 dy) + 6 dx ∧ dy`. -/
noncomputable def alpha : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ :=
  oneWedge (EuclideanSpace.proj 0) ((2 : ℝ) • dcoord 1 + (3 : ℝ) • dcoord 2) +
    (6 : ℝ) • oneWedge (EuclideanSpace.proj 1) (dcoord 2)

theorem alpha_apply (u : Fin 2 → EuclideanSpace ℝ (Fin 3)) : alpha u =
    u 0 0 * (2 * u 1 1 + 3 * u 1 2) - u 1 0 * (2 * u 0 1 + 3 * u 0 2) +
      6 * (u 0 1 * u 1 2 - u 1 1 * u 0 2) := by
  simp [alpha, dcoord, oneWedge_apply, Fin.sum_univ_two, Fin.removeNth_apply]
  ring

/-- The norm, computed in the standard basis: `4 + 9 + 36 = 49`. -/
theorem formNorm_alpha : formNorm alpha ^ 2 = 49 := by
  rw [formNorm_sq_eq ℝ (EuclideanSpace.basisFun (Fin 3) ℝ),
    ← (piFinTwoEquiv fun _ => Fin 3).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, alpha_apply]
  norm_num

/-- The component of bidegree `(1, 1)` is `dt ⊗ (2 dx + 3 dy)`. -/
theorem bidegree_one_one (s : Fin 1 → ℝ) (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    bidegree lineInc.toContinuousLinearMap planeInc.toContinuousLinearMap
      (rfl : 1 + 1 = 2) alpha s v = s 0 * (2 * v 0 0 + 3 * v 0 1) := by
  rw [bidegree_apply_apply, alpha_apply]
  change lineInc (s 0) 0 * (2 * planeInc (v 0) 1 + 3 * planeInc (v 0) 2) -
    planeInc (v 0) 0 * (2 * lineInc (s 0) 1 + 3 * lineInc (s 0) 2) +
      6 * (lineInc (s 0) 1 * planeInc (v 0) 2 - planeInc (v 0) 1 * lineInc (s 0) 2) = _
  simp [lineInc, planeInc]

/-- **The sign**: with the plane first, the component of bidegree `(1, 1)` is
`-(2 dx + 3 dy) ⊗ dt`. -/
theorem bidegree_one_one_swap (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (s : Fin 1 → ℝ) :
    bidegree planeInc.toContinuousLinearMap lineInc.toContinuousLinearMap
      (rfl : 1 + 1 = 2) alpha v s = -(2 * v 0 0 + 3 * v 0 1) * s 0 := by
  rw [bidegree_apply_apply, alpha_apply]
  change planeInc (v 0) 0 * (2 * lineInc (s 0) 1 + 3 * lineInc (s 0) 2) -
    lineInc (s 0) 0 * (2 * planeInc (v 0) 1 + 3 * planeInc (v 0) 2) +
      6 * (planeInc (v 0) 1 * lineInc (s 0) 2 - lineInc (s 0) 1 * planeInc (v 0) 2) = _
  simp [lineInc, planeInc]
  ring

/-- The component of bidegree `(0, 2)` is `6 dx ∧ dy`. -/
theorem bidegree_zero_two (s : Fin 0 → ℝ) (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    bidegree lineInc.toContinuousLinearMap planeInc.toContinuousLinearMap
      (rfl : 0 + 2 = 2) alpha s v = 6 * (v 0 0 * v 1 1 - v 1 0 * v 0 1) := by
  rw [bidegree_apply_apply, alpha_apply]
  change planeInc (v 0) 0 * (2 * planeInc (v 1) 1 + 3 * planeInc (v 1) 2) -
    planeInc (v 1) 0 * (2 * planeInc (v 0) 1 + 3 * planeInc (v 0) 2) +
      6 * (planeInc (v 0) 1 * planeInc (v 1) 2 - planeInc (v 1) 1 * planeInc (v 0) 2) = _
  simp [planeInc]

/-- The square of the norm of the component `dt ⊗ (2 dx + 3 dy)` is 13. -/
theorem formNorm_one_one :
    formNorm (fibreBidegree lineInc planeInc (rfl : 1 + 1 = 2) alpha) ^ 2 = 13 := by
  have h (s : Fin 1 → ℝ) : formNorm (bidegree lineInc.toContinuousLinearMap
      planeInc.toContinuousLinearMap (rfl : 1 + 1 = 2) alpha s) ^ 2 = 13 * s 0 ^ 2 := by
    rw [formNorm_sq_eq ℝ (EuclideanSpace.basisFun (Fin 2) ℝ),
      ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
    simp only [bidegree_one_one]
    simp [Fin.sum_univ_two, mul_pow]
    ring
  rw [formNorm_sq_eq ℝ (OrthonormalBasis.singleton Unit ℝ)]
  simp only [norm_fibreBidegree_apply, h]
  simp

/-- The square of the norm of the component `6 dx ∧ dy` is 36. -/
theorem formNorm_zero_two :
    formNorm (fibreBidegree lineInc planeInc (rfl : 0 + 2 = 2) alpha) ^ 2 = 36 := by
  rw [formNorm_of_isEmpty, norm_fibreBidegree_apply,
    formNorm_sq_eq ℝ (EuclideanSpace.basisFun (Fin 2) ℝ),
    ← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [bidegree_zero_two]
  simp [Fin.sum_univ_two]
  norm_num

/-- **The formula for the norm, with numbers**: `49 = 36 + 13 + 0`. The norms on both sides are
computed from their definitions, so the component of bidegree `(2, 0)` is zero by the theorem. -/
example : formNorm (fibreBidegree lineInc planeInc (rfl : 2 + 0 = 2) alpha) = 0 := by
  have h := formNorm_sq_eq_sum_bidegree lineInc_orthogonal exists_eq_add alpha
  rw [formNorm_alpha, show (Finset.univ : Finset (Finset.antidiagonal 2)) =
    {⟨(0, 2), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(2, 0), by decide⟩} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
  have h1 := formNorm_one_one
  have h2 := formNorm_zero_two
  have h3 : formNorm (fibreBidegree lineInc planeInc (rfl : 2 + 0 = 2) alpha) ^ 2 = 0 := by
    linarith
  exact pow_eq_zero_iff two_ne_zero |>.1 h3

end BidegreeExamples
