/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.QuaternionBasis
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Two anticommuting complex structures

A real vector space with two anticommuting complex structures `I`, `J` is a module over the
quaternions. So its dimension is divisible by 4.

* `LinearMap.four_dvd_finrank`: the statement.
-/

open scoped Quaternion

/-- **The dimension of a real vector space with two anticommuting complex structures is divisible
by 4.** -/
theorem LinearMap.four_dvd_finrank {V : Type*} [AddCommGroup V] [Module ℝ V]
    {I J : V →ₗ[ℝ] V} (hI : ∀ v, I (I v) = -v) (hJ : ∀ v, J (J v) = -v)
    (hIJ : ∀ v, J (I v) = -I (J v)) : 4 ∣ Module.finrank ℝ V := by
  let q : QuaternionAlgebra.Basis (Module.End ℝ V) (-1 : ℝ) 0 (-1) :=
    { i := I
      j := J
      k := I * J
      i_mul_i := by ext v; simp [hI]
      j_mul_j := by ext v; simp [hJ]
      i_mul_j := rfl
      j_mul_i := by ext v; simp [hIJ] }
  let f : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V := q.liftHom
  let : Module ℍ[ℝ] V := Module.compHom V f.toRingHom
  have : IsScalarTower ℝ ℍ[ℝ] V := ⟨fun c x v => by
    change f (c • x) v = c • f x v
    rw [map_smul]
    rfl⟩
  rw [← Module.finrank_mul_finrank ℝ ℍ[ℝ] V, Quaternion.finrank_eq_four]
  exact Dvd.intro _ rfl

/-- The multiplications with `i` and `j` on the quaternions. -/
example : 4 ∣ Module.finrank ℝ ℍ[ℝ] :=
  LinearMap.four_dvd_finrank (I := LinearMap.mulLeft ℝ ⟨0, 1, 0, 0⟩)
    (J := LinearMap.mulLeft ℝ ⟨0, 0, 1, 0⟩) (fun v => by ext <;> simp) (fun v => by ext <;> simp)
    (fun v => by ext <;> simp)
