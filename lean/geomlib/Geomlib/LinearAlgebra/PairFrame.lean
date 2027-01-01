/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Quaternion

/-!
# The algebra of the nearly Kähler metric of `S³ × S³`

The elements of `ℝ⁶` are written as `(S, T)` with `S, T ∈ ℝ³`. Here are the coefficients of the
Levi-Civita connection of the homogeneous nearly Kähler metric of `S³ × S³` in an orthonormal
frame,

`Λ (S, T) (S', T') = (3/2 S × S' + 1/2 T × T', 5/2 S × T' + 1/2 T × S')`,

and the almost complex structure `J (S, T) = (-T, S)`. The corresponding pair of imaginary
quaternions is `X = (3 S + √3 T) / 2`, `Y = (3 S - √3 T) / 2`.

## Main statements

* `PairFrame.sum_ricci`: the trace of the curvature is `5` times the inner product.
* `PairFrame.conn_complex`: `Λ U (J U) = J (Λ U U)`; `PairFrame.exists_conn_complex_ne`.
* `PairFrame.inner_conn`: the relation between `Λ` and the products of quaternions.
-/

open scoped Quaternion RealInnerProductSpace
open WithLp

noncomputable section

namespace PairFrame

/-- The space `ℝ⁶`; the coordinates are `(S₀, S₁, S₂, T₀, T₁, T₂)`. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 6)

/-- The scalar product in the coordinates. -/
theorem inner_eq (U V : Space) : (⟪U, V⟫ : ℝ) =
    U 0 * V 0 + U 1 * V 1 + U 2 * V 2 + U 3 * V 3 + U 4 * V 4 + U 5 * V 5 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_six, Real.inner_apply]

/-- The coefficients of the connection. -/
def conn : Space →ₗ[ℝ] Space →ₗ[ℝ] Space :=
  LinearMap.mk₂ ℝ (fun U V => !₂[
      3 / 2 * (U 1 * V 2 - U 2 * V 1) + 1 / 2 * (U 4 * V 5 - U 5 * V 4),
      3 / 2 * (U 2 * V 0 - U 0 * V 2) + 1 / 2 * (U 5 * V 3 - U 3 * V 5),
      3 / 2 * (U 0 * V 1 - U 1 * V 0) + 1 / 2 * (U 3 * V 4 - U 4 * V 3),
      5 / 2 * (U 1 * V 5 - U 2 * V 4) + 1 / 2 * (U 4 * V 2 - U 5 * V 1),
      5 / 2 * (U 2 * V 3 - U 0 * V 5) + 1 / 2 * (U 5 * V 0 - U 3 * V 2),
      5 / 2 * (U 0 * V 4 - U 1 * V 3) + 1 / 2 * (U 3 * V 1 - U 4 * V 0)])
    (fun U U' V => by ext i; fin_cases i <;> simp <;> ring)
    (fun c U V => by ext i; fin_cases i <;> simp <;> ring)
    (fun U V V' => by ext i; fin_cases i <;> simp <;> ring)
    (fun c U V => by ext i; fin_cases i <;> simp <;> ring)

/-- The connection coefficients in the coordinates. -/
theorem conn_apply (U V : Space) : conn U V = !₂[
    3 / 2 * (U 1 * V 2 - U 2 * V 1) + 1 / 2 * (U 4 * V 5 - U 5 * V 4),
    3 / 2 * (U 2 * V 0 - U 0 * V 2) + 1 / 2 * (U 5 * V 3 - U 3 * V 5),
    3 / 2 * (U 0 * V 1 - U 1 * V 0) + 1 / 2 * (U 3 * V 4 - U 4 * V 3),
    5 / 2 * (U 1 * V 5 - U 2 * V 4) + 1 / 2 * (U 4 * V 2 - U 5 * V 1),
    5 / 2 * (U 2 * V 3 - U 0 * V 5) + 1 / 2 * (U 5 * V 0 - U 3 * V 2),
    5 / 2 * (U 0 * V 4 - U 1 * V 3) + 1 / 2 * (U 3 * V 1 - U 4 * V 0)] := rfl

/-- The almost complex structure `J (S, T) = (-T, S)`. -/
def complex : Space →ₗ[ℝ] Space where
  toFun U := !₂[-U 3, -U 4, -U 5, U 0, U 1, U 2]
  map_add' U V := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c U := by ext i; fin_cases i <;> simp

/-- The almost complex structure in the coordinates. -/
theorem complex_apply (U : Space) : complex U = !₂[-U 3, -U 4, -U 5, U 0, U 1, U 2] := rfl

/-- `J² = -1`. -/
theorem complex_complex (U : Space) : complex (complex U) = -U := by
  ext i
  fin_cases i <;> simp [complex_apply]

/-- `J` is orthogonal. -/
theorem norm_complex (U : Space) : ‖complex U‖ = ‖U‖ := by
  rw [@norm_eq_sqrt_real_inner _ _ _, @norm_eq_sqrt_real_inner _ _ _, inner_eq, inner_eq]
  simp only [complex_apply, PiLp.toLp_apply, Matrix.cons_val]
  ring_nf

/-- The form `∇ω` is alternating. -/
theorem conn_complex (U : Space) : conn U (complex U) = complex (conn U U) := by
  ext i
  fin_cases i <;> simp [conn_apply, complex_apply] <;> ring

/-- The form `∇ω` is not `0`. -/
theorem exists_conn_complex_ne : ∃ U V, conn U (complex V) ≠ complex (conn U V) := by
  refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, fun h => ?_⟩
  have h1 := congrArg (fun W : Space => W 5) h
  norm_num [conn_apply, complex_apply] at h1

/-- **The trace of the curvature is `5` times the inner product.** -/
theorem sum_ricci (V W : Space) : ∑ i, (⟪conn (EuclideanSpace.basisFun (Fin 6) ℝ i) (conn V W) -
      conn V (conn (EuclideanSpace.basisFun (Fin 6) ℝ i) W) -
      conn (conn (EuclideanSpace.basisFun (Fin 6) ℝ i) V -
        conn V (EuclideanSpace.basisFun (Fin 6) ℝ i)) W,
      EuclideanSpace.basisFun (Fin 6) ℝ i⟫ : ℝ) = 5 * ⟪V, W⟫ := by
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, Fin.sum_univ_six,
    inner_eq V W, conn_apply]
  simp
  ring

/-! ### The quaternions -/

/-- The imaginary quaternion `X = (3 S + √3 T) / 2`. -/
def left (U : Space) : ℍ :=
  ⟨0, (3 * U 0 + √3 * U 3) / 2, (3 * U 1 + √3 * U 4) / 2, (3 * U 2 + √3 * U 5) / 2⟩

/-- The imaginary quaternion `Y = (3 S - √3 T) / 2`. -/
def right (U : Space) : ℍ :=
  ⟨0, (3 * U 0 - √3 * U 3) / 2, (3 * U 1 - √3 * U 4) / 2, (3 * U 2 - √3 * U 5) / 2⟩

/-- `X` is additive. -/
theorem left_add (U V : Space) : left (U + V) = left U + left V := by
  ext <;> simp [left] <;> ring

/-- `X` is homogeneous. -/
theorem left_smul (c : ℝ) (U : Space) : left (c • U) = c • left U := by
  ext <;> simp [left] <;> ring

/-- `Y` is additive. -/
theorem right_add (U V : Space) : right (U + V) = right U + right V := by
  ext <;> simp [right] <;> ring

/-- `Y` is homogeneous. -/
theorem right_smul (c : ℝ) (U : Space) : right (c • U) = c • right U := by
  ext <;> simp [right] <;> ring

/-- `X` is imaginary. -/
theorem star_left (U : Space) : star (left U) = -left U := by ext <;> simp [left]

/-- `Y` is imaginary. -/
theorem star_right (U : Space) : star (right U) = -right U := by ext <;> simp [right]

/-- `√3 √3 = 3`. -/
private theorem sqrt_three : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)

/-- The metric in terms of the two quaternions. -/
theorem inner_sub_add (U V : Space) : (⟪left U - right U, left V - right V⟫ : ℝ) +
    ⟪right U, right V⟫ + ⟪left U, left V⟫ = 9 / 2 * ⟪U, V⟫ := by
  rw [inner_eq]
  simp only [Quaternion.inner_def, left, right]
  simp
  linear_combination (3 / 2 * (U 3 * V 3 + U 4 * V 4 + U 5 * V 5)) * sqrt_three

/-- The inner product for the product of the round metrics. -/
theorem inner_add_inner (U V : Space) : (⟪left U, left V⟫ : ℝ) + ⟪right U, right V⟫ =
    9 / 2 * (U 0 * V 0 + U 1 * V 1 + U 2 * V 2) +
      3 / 2 * (U 3 * V 3 + U 4 * V 4 + U 5 * V 5) := by
  simp only [Quaternion.inner_def, left, right]
  simp
  linear_combination (1 / 2 * (U 3 * V 3 + U 4 * V 4 + U 5 * V 5)) * sqrt_three

/-- **The coefficients `Λ` in terms of the quaternions.** For `U = (X, Y)`, `W = (X', Y')` and
`T = (X'', Y'')` the three terms are the scalar products of the derivatives of `a (X' - Y') b̄`,
`b Y'` and `-X' ā` in the direction `U` with the same expressions for `T`. -/
theorem inner_conn (U W T : Space) :
    (⟪left U * (left W - right W) - (left W - right W) * right U, left T - right T⟫ : ℝ) +
      ⟪right U * right W, right T⟫ + ⟪left W * left U, -left T⟫ = 9 / 2 * ⟪conn U W, T⟫ := by
  rw [inner_eq, conn_apply]
  simp only [Quaternion.inner_def, left, right]
  simp
  linear_combination (3 / 4 * (5 * U 0 * (T 5 * W 4 - T 4 * W 5) +
    5 * U 1 * (T 3 * W 5 - T 5 * W 3) + 5 * U 2 * (T 4 * W 3 - T 3 * W 4) +
    U 3 * (T 5 * W 1 - T 4 * W 2 + T 2 * W 4 - T 1 * W 5) +
    U 4 * (T 3 * W 2 - T 5 * W 0 + T 0 * W 5 - T 2 * W 3) +
    U 5 * (T 4 * W 0 - T 3 * W 1 + T 1 * W 3 - T 0 * W 4))) * sqrt_three

end PairFrame

end
