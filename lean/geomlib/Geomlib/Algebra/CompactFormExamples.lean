/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.CompactForm
import Geomlib.Algebra.EigenvalueGrading
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The compact form `su(2)` of `sl₂`

The Killing form of `sl₂` is computed in coordinates. Over the complex numbers the Hermitian adjoint
gives a compact form. The matrix `E₀₁` is distinguished, and all distinguished elements are
conjugate to it.

## Main statements

* `LieAlgebra.SpecialLinear.killingForm_fin_two`.
* `LieAlgebra.CompactForm.slTwo`, `LieAlgebra.distinguished_slTwoE`.
* `LieAlgebra.card_distinguished_slTwo`: there is one class of distinguished elements.
-/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace LieAlgebra

namespace SpecialLinear
variable {R : Type*} [CommRing R]

theorem sl_fin_two_apply_one_one (x : sl (Fin 2) R) : x.1 1 1 = -x.1 0 0 := by
  have h : x.1.trace = 0 := x.2
  rw [trace_fin_two] at h
  linear_combination h

variable (R) in
/-- The coordinates `(x₀₀, x₀₁, x₁₀)` on `sl₂`. -/
def slTwoCoord : sl (Fin 2) R ≃ₗ[R] (Fin 3 → R) where
  toFun x := ![x.1 0 0, x.1 0 1, x.1 1 0]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  invFun v := ⟨!![v 0, v 1; v 2, -v 0], by
    show trace (!![v 0, v 1; v 2, -v 0]) = 0
    simp [trace_fin_two]⟩
  left_inv x := Subtype.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl_fin_two_apply_one_one])
  right_inv v := by ext i; fin_cases i <;> simp

theorem finrank_sl_fin_two [Nontrivial R] : Module.finrank R (sl (Fin 2) R) = 3 := by
  simp [(slTwoCoord R).finrank_eq]

/-- The Killing form of `sl₂` is `4 tr (x y)`, here in coordinates. -/
theorem killingForm_fin_two (x y : sl (Fin 2) R) : killingForm R (sl (Fin 2) R) x y =
    8 * x.1 0 0 * y.1 0 0 + 4 * (x.1 0 1 * y.1 1 0 + x.1 1 0 * y.1 0 1) := by
  rw [LieModule.traceForm_apply_apply,
    LinearMap.trace_eq_matrix_trace R (Module.Basis.ofEquivFun (slTwoCoord R))]
  simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag, LinearMap.toMatrix_apply,
    Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun, LinearMap.comp_apply,
    LieModule.toEnd_apply_apply]
  simp [slTwoCoord, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, sl_fin_two_apply_one_one,
    Matrix.vecMul, dotProduct]
  ring

end SpecialLinear

open SpecialLinear

/-- The compact form `su(2)` of `sl₂`, given by the Hermitian adjoint. -/
def CompactForm.slTwo : CompactForm (sl (Fin 2) ℂ) where
  dag :=
    { toFun := fun x => ⟨x.1ᴴ, by
        show trace x.1ᴴ = 0
        rw [trace_conjTranspose, show x.1.trace = 0 from x.2, star_zero]⟩
      map_add' := fun x y => Subtype.ext (conjTranspose_add _ _)
      map_smul' := fun c x => Subtype.ext (conjTranspose_smul _ _) }
  dag_dag x := Subtype.ext (conjTranspose_conjTranspose _)
  dag_lie x y := Subtype.ext (by
    show (x.1 * y.1 - y.1 * x.1)ᴴ = y.1ᴴ * x.1ᴴ - x.1ᴴ * y.1ᴴ
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul])
  pos x hx := by
    rw [killingForm_fin_two]
    show 0 < (8 * x.1 0 0 * star (x.1 0 0) +
      4 * (x.1 0 1 * star (x.1 0 1) + x.1 1 0 * star (x.1 1 0))).re
    have h1 : ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) := fun z => Complex.mul_conj z
    rw [mul_assoc, h1, h1, h1]
    have h2 : 0 < 8 * Complex.normSq (x.1 0 0) +
        4 * (Complex.normSq (x.1 0 1) + Complex.normSq (x.1 1 0)) := by
      by_contra h0
      have p0 := Complex.normSq_nonneg (x.1 0 0)
      have p1 := Complex.normSq_nonneg (x.1 0 1)
      have p2 := Complex.normSq_nonneg (x.1 1 0)
      have q0 : x.1 0 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      have q1 : x.1 0 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      have q2 : x.1 1 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
      refine hx (Subtype.ext ?_)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [q0, q1, q2, sl_fin_two_apply_one_one]
    exact_mod_cast h2

/-- The matrix `E₀₁`, the raising operator of `sl₂`. -/
def slTwoE : sl (Fin 2) ℂ := single 0 1 (by decide) 1

theorem slTwoE_ne_zero : slTwoE ≠ 0 := fun h => by
  have h1 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
  simp [slTwoE] at h1

theorem distinguished_slTwoE : Distinguished CompactForm.slTwo slTwoE := by
  refine ⟨Subtype.ext ?_, fun q h1 h2 => Subtype.ext ?_⟩
  · show (slTwoE.1 * slTwoE.1ᴴ - slTwoE.1ᴴ * slTwoE.1) * slTwoE.1 -
      slTwoE.1 * (slTwoE.1 * slTwoE.1ᴴ - slTwoE.1ᴴ * slTwoE.1) = (2 : ℂ) • slTwoE.1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [slTwoE, Matrix.mul_apply, Matrix.single_apply]
    norm_num
  · have h3 : q.1 * slTwoE.1 - slTwoE.1 * q.1 = 0 := congrArg Subtype.val h1
    have h4 : q.1 * slTwoE.1ᴴ - slTwoE.1ᴴ * q.1 = 0 := congrArg Subtype.val h2
    have a1 := congrFun (congrFun h3 0) 0
    have a2 := congrFun (congrFun h3 0) 1
    have a3 := congrFun (congrFun h4 0) 0
    simp [slTwoE, Matrix.mul_apply, Matrix.single_apply, sl_fin_two_apply_one_one] at a1 a2 a3
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a1, a2, a3, sl_fin_two_apply_one_one]

/-- `sl₂` has one class of distinguished elements under the automorphisms of the compact form. -/
theorem card_distinguished_slTwo : Nat.card {S : Set (sl (Fin 2) ℂ) //
    ∃ e, Distinguished CompactForm.slTwo e ∧
      S = {x | ∃ φ ∈ compactAut CompactForm.slTwo, x = φ e}} = 1 := by
  have : Nontrivial (sl (Fin 2) ℂ) := ⟨_, _, slTwoE_ne_zero⟩
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨_, slTwoE, distinguished_slTwoE, rfl⟩⟩⟩
  rintro ⟨S, e, he, rfl⟩ ⟨S', e', he', rfl⟩
  obtain ⟨ψ, hψ, rfl⟩ := exists_mem_compactAut_apply_eq CompactForm.slTwo finrank_sl_fin_two he he'
    he.ne_zero he'.ne_zero
  refine Subtype.ext (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ * ψ⁻¹, mul_mem hφ (inv_mem hψ), congrArg φ (ψ.symm_apply_apply e).symm⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ * ψ, mul_mem hφ hψ, rfl⟩

/-! ### The hypotheses of the general theorems on `sl₂`-triples can hold -/

/-- The triple `(H, E, F)` of `sl₂`, on `sl₂` itself: every matrix of weight 2 is `[E, ξ]` with `ξ`
of weight 0. -/
example (b : sl (Fin 2) ℂ) (hb : ⁅⁅slTwoE, CompactForm.slTwo.dag slTwoE⁆, b⁆ = (2 : ℂ) • b) :
    ∃ ξ : sl (Fin 2) ℂ, ⁅⁅slTwoE, CompactForm.slTwo.dag slTwoE⁆, ξ⁆ = 0 ∧ ⁅slTwoE, ξ⁆ = b := by
  obtain ⟨ξ, h1, h2⟩ := (distinguished_slTwoE.isSl2Triple slTwoE_ne_zero).exists_lie_e_eq (K := ℂ)
    distinguished_slTwoE.eq_zero_of_lie_eq_zero (m := 2) (by norm_num) (by exact_mod_cast hb)
  exact ⟨ξ, by simpa using h1, h2⟩

/-- The real part of the eigenvalues of `ad X` is given by the bracket with an element of `sl₂`. -/
example (X : sl (Fin 2) ℂ) : ∃ G : sl (Fin 2) ℂ, ∀ (μ : ℂ) (a : sl (Fin 2) ℂ), ⁅X, a⁆ = μ • a →
    ⁅G, a⁆ = (μ.re : ℂ) • a :=
  have := CompactForm.slTwo.isKilling
  IsKilling.exists_lie_eq_smul X
    (Complex.ofRealHom.toAddMonoidHom.comp Complex.reAddGroupHom)

end LieAlgebra
