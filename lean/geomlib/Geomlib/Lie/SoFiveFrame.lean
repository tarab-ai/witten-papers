/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.NoncommRing

/-!
# Root bases of `so(5, ℂ)` in a ring with a star operation

`so(5)` has rank `2` and the positive roots `(1, -1)`, `(0, 1)`, `(1, 1)`, `(1, 0)`. In an
orthogonal representation the root vector of `-α` is the adjoint of the root vector of `α`. We list
the commutation relations of a basis that is adapted to the roots, for elements of any ring with a
star operation, and two symmetries of the list: the reversal of the roots and the reflection that
exchanges the two coordinates up to the sign.

## Main definitions

* `IsSoFiveFrame T₁ T₂ E₁ E₂ E₃ E₄`: the relations.
* `IsSoFiveFrame.casimir`: twice the Casimir operator.

## Main statements

* `IsSoFiveFrame.neg`, `IsSoFiveFrame.swap`: the two symmetries; `casimir_neg`, `casimir_swap`: they
  do not change the Casimir operator.
* `IsSoFiveFrame.casimir_eq`: the Casimir operator in the normal order.

An example is `Matrix.isSoFiveFrame_intRep`, in `Geomlib/Lie/SoFiveRootBasis.lean`.
-/

open Matrix

noncomputable section

/-- **A root basis of `so(5, ℂ)`** in a ring with a star operation. `T₁, T₂` is a basis of a Cartan
subalgebra, `E₁, E₂, E₃, E₄` are the positive root vectors, for the roots `(1, -1)`, `(0, 1)`,
`(1, 1)` and `(1, 0)`, and the negative root vectors are `star Eᵢ`. -/
structure IsSoFiveFrame {A : Type*} [Ring A] [StarRing A] (T₁ T₂ E₁ E₂ E₃ E₄ : A) : Prop where
  star_T₁ : star T₁ = T₁
  star_T₂ : star T₂ = T₂
  T₁T₂ : T₁ * T₂ = T₂ * T₁
  T₁E₁ : T₁ * E₁ = E₁ * T₁ + E₁
  T₁E₂ : T₁ * E₂ = E₂ * T₁
  T₁E₃ : T₁ * E₃ = E₃ * T₁ + E₃
  T₁E₄ : T₁ * E₄ = E₄ * T₁ + E₄
  T₂E₁ : T₂ * E₁ = E₁ * T₂ - E₁
  T₂E₂ : T₂ * E₂ = E₂ * T₂ + E₂
  T₂E₃ : T₂ * E₃ = E₃ * T₂ + E₃
  T₂E₄ : T₂ * E₄ = E₄ * T₂
  E₁E₂ : E₁ * E₂ = E₂ * E₁ + E₄
  E₂E₄ : E₂ * E₄ = E₄ * E₂ + 2 * E₃
  E₁E₃ : E₁ * E₃ = E₃ * E₁
  E₁E₄ : E₁ * E₄ = E₄ * E₁
  E₂E₃ : E₂ * E₃ = E₃ * E₂
  E₃E₄ : E₃ * E₄ = E₄ * E₃
  E₁F₁ : E₁ * star E₁ = star E₁ * E₁ + T₁ - T₂
  E₂F₂ : E₂ * star E₂ = star E₂ * E₂ + 2 * T₂
  E₃F₃ : E₃ * star E₃ = star E₃ * E₃ + T₁ + T₂
  E₄F₄ : E₄ * star E₄ = star E₄ * E₄ + 2 * T₁
  E₁F₂ : E₁ * star E₂ = star E₂ * E₁
  E₁F₃ : E₁ * star E₃ = star E₃ * E₁
  E₄F₁ : E₄ * star E₁ = star E₁ * E₄ - E₂
  E₃F₂ : E₃ * star E₂ = star E₂ * E₃ - E₄
  E₄F₂ : E₄ * star E₂ = star E₂ * E₄ + 2 * E₁
  E₃F₄ : E₃ * star E₄ = star E₄ * E₃ + E₂

namespace IsSoFiveFrame

variable {A : Type*} [Ring A] [StarRing A] {T₁ T₂ E₁ E₂ E₃ E₄ : A}

/-- Twice the Casimir operator, in the form that is symmetric in the roots. -/
def casimir (T₁ T₂ E₁ E₂ E₃ E₄ : A) : A :=
  2 * (T₁ * T₁) + 2 * (T₂ * T₂) + 2 * (E₁ * star E₁ + star E₁ * E₁) +
    (E₂ * star E₂ + star E₂ * E₂) + 2 * (E₃ * star E₃ + star E₃ * E₃) +
    (E₄ * star E₄ + star E₄ * E₄)

/-- The reversal of all roots. -/
theorem neg (h : IsSoFiveFrame T₁ T₂ E₁ E₂ E₃ E₄) :
    IsSoFiveFrame (-T₁) (-T₂) (star E₁) (star E₂) (star E₃) (-star E₄) where
  star_T₁ := by simp only [star_neg, h.star_T₁]
  star_T₂ := by simp only [star_neg, h.star_T₂]
  T₁T₂ := by
    have e := h.T₁T₂
    linear_combination (norm := noncomm_ring) e
  T₁E₁ := by
    have e := congrArg star h.T₁E₁
    simp only [star_mul, star_add, h.star_T₁] at e
    linear_combination (norm := noncomm_ring) e
  T₁E₂ := by
    have e := congrArg star h.T₁E₂
    simp only [star_mul, h.star_T₁] at e
    linear_combination (norm := noncomm_ring) e
  T₁E₃ := by
    have e := congrArg star h.T₁E₃
    simp only [star_mul, star_add, h.star_T₁] at e
    linear_combination (norm := noncomm_ring) e
  T₁E₄ := by
    have e := congrArg star h.T₁E₄
    simp only [star_mul, star_add, h.star_T₁] at e
    linear_combination (norm := noncomm_ring) -e
  T₂E₁ := by
    have e := congrArg star h.T₂E₁
    simp only [star_mul, star_sub, h.star_T₂] at e
    linear_combination (norm := noncomm_ring) e
  T₂E₂ := by
    have e := congrArg star h.T₂E₂
    simp only [star_mul, star_add, h.star_T₂] at e
    linear_combination (norm := noncomm_ring) e
  T₂E₃ := by
    have e := congrArg star h.T₂E₃
    simp only [star_mul, star_add, h.star_T₂] at e
    linear_combination (norm := noncomm_ring) e
  T₂E₄ := by
    have e := congrArg star h.T₂E₄
    simp only [star_mul, h.star_T₂] at e
    linear_combination (norm := noncomm_ring) -e
  E₁E₂ := by
    have e := congrArg star h.E₁E₂
    simp only [star_mul, star_add] at e
    linear_combination (norm := noncomm_ring) -e
  E₂E₄ := by
    have e := congrArg star h.E₂E₄
    simp only [star_mul, star_add, star_ofNat] at e
    linear_combination (norm := noncomm_ring) e
  E₁E₃ := by
    have e := congrArg star h.E₁E₃
    simp only [star_mul] at e
    linear_combination (norm := noncomm_ring) -e
  E₁E₄ := by
    have e := congrArg star h.E₁E₄
    simp only [star_mul] at e
    linear_combination (norm := noncomm_ring) e
  E₂E₃ := by
    have e := congrArg star h.E₂E₃
    simp only [star_mul] at e
    linear_combination (norm := noncomm_ring) -e
  E₃E₄ := by
    have e := congrArg star h.E₃E₄
    simp only [star_mul] at e
    linear_combination (norm := noncomm_ring) e
  E₁F₁ := by
    have e := h.E₁F₁
    simp only [star_star]
    linear_combination (norm := noncomm_ring) -e
  E₂F₂ := by
    have e := h.E₂F₂
    simp only [star_star]
    linear_combination (norm := noncomm_ring) -e
  E₃F₃ := by
    have e := h.E₃F₃
    simp only [star_star]
    linear_combination (norm := noncomm_ring) -e
  E₄F₄ := by
    have e := h.E₄F₄
    simp only [star_star, star_neg]
    linear_combination (norm := noncomm_ring) -e
  E₁F₂ := by
    have e := congrArg star h.E₁F₂
    simp only [star_mul, star_star] at e
    simp only [star_star]
    linear_combination (norm := noncomm_ring) -e
  E₁F₃ := by
    have e := congrArg star h.E₁F₃
    simp only [star_mul, star_star] at e
    simp only [star_star]
    linear_combination (norm := noncomm_ring) -e
  E₄F₁ := by
    have e := congrArg star h.E₄F₁
    simp only [star_mul, star_sub, star_star] at e
    simp only [star_star]
    linear_combination (norm := noncomm_ring) e
  E₃F₂ := by
    have e := congrArg star h.E₃F₂
    simp only [star_mul, star_sub, star_star] at e
    simp only [star_star]
    linear_combination (norm := noncomm_ring) -e
  E₄F₂ := by
    have e := congrArg star h.E₄F₂
    simp only [star_mul, star_add, star_ofNat, star_star] at e
    simp only [star_star]
    linear_combination (norm := noncomm_ring) e
  E₃F₄ := by
    have e := congrArg star h.E₃F₄
    simp only [star_mul, star_add, star_star] at e
    simp only [star_star, star_neg]
    linear_combination (norm := noncomm_ring) e

/-- The reflection `(a, b) ↦ (-b, -a)`. -/
theorem swap (h : IsSoFiveFrame T₁ T₂ E₁ E₂ E₃ E₄) :
    IsSoFiveFrame (-T₂) (-T₁) E₁ (star E₄) (-star E₃) (-star E₂) where
  star_T₁ := by simp only [star_neg, h.star_T₂]
  star_T₂ := by simp only [star_neg, h.star_T₁]
  T₁T₂ := by
    have e := h.T₁T₂
    linear_combination (norm := noncomm_ring) -e
  T₁E₁ := by
    have e := h.T₂E₁
    linear_combination (norm := noncomm_ring) -e
  T₁E₂ := by
    have e := congrArg star h.T₂E₄
    simp only [star_mul, h.star_T₂] at e
    linear_combination (norm := noncomm_ring) e
  T₁E₃ := by
    have e := congrArg star h.T₂E₃
    simp only [star_mul, star_add, h.star_T₂] at e
    linear_combination (norm := noncomm_ring) -e
  T₁E₄ := by
    have e := congrArg star h.T₂E₂
    simp only [star_mul, star_add, h.star_T₂] at e
    linear_combination (norm := noncomm_ring) -e
  T₂E₁ := by
    have e := h.T₁E₁
    linear_combination (norm := noncomm_ring) -e
  T₂E₂ := by
    have e := congrArg star h.T₁E₄
    simp only [star_mul, star_add, h.star_T₁] at e
    linear_combination (norm := noncomm_ring) e
  T₂E₃ := by
    have e := congrArg star h.T₁E₃
    simp only [star_mul, star_add, h.star_T₁] at e
    linear_combination (norm := noncomm_ring) -e
  T₂E₄ := by
    have e := congrArg star h.T₁E₂
    simp only [star_mul, h.star_T₁] at e
    linear_combination (norm := noncomm_ring) -e
  E₁E₂ := by
    have e := congrArg star h.E₄F₁
    simp only [star_mul, star_sub, star_star] at e
    linear_combination (norm := noncomm_ring) e
  E₂E₄ := by
    have e := congrArg star h.E₂E₄
    simp only [star_mul, star_add, star_ofNat] at e
    linear_combination (norm := noncomm_ring) -e
  E₁E₃ := by
    have e := h.E₁F₃
    linear_combination (norm := noncomm_ring) -e
  E₁E₄ := by
    have e := h.E₁F₂
    linear_combination (norm := noncomm_ring) -e
  E₂E₃ := by
    have e := congrArg star h.E₃E₄
    simp only [star_mul] at e
    linear_combination (norm := noncomm_ring) -e
  E₃E₄ := by
    have e := congrArg star h.E₂E₃
    simp only [star_mul] at e
    linear_combination (norm := noncomm_ring) e
  E₁F₁ := by
    have e := h.E₁F₁
    linear_combination (norm := noncomm_ring) e
  E₂F₂ := by
    have e := h.E₄F₄
    simp only [star_star]
    linear_combination (norm := noncomm_ring) -e
  E₃F₃ := by
    have e := h.E₃F₃
    simp only [star_star, star_neg]
    linear_combination (norm := noncomm_ring) -e
  E₄F₄ := by
    have e := h.E₂F₂
    simp only [star_star, star_neg]
    linear_combination (norm := noncomm_ring) -e
  E₁F₂ := by
    have e := h.E₁E₄
    simp only [star_star]
    linear_combination (norm := noncomm_ring) e
  E₁F₃ := by
    have e := h.E₁E₃
    simp only [star_star, star_neg]
    linear_combination (norm := noncomm_ring) -e
  E₄F₁ := by
    have e := congrArg star h.E₁E₂
    simp only [star_mul, star_add] at e
    linear_combination (norm := noncomm_ring) -e
  E₃F₂ := by
    have e := congrArg star h.E₃F₄
    simp only [star_mul, star_add, star_star] at e
    simp only [star_star]
    linear_combination (norm := noncomm_ring) e
  E₄F₂ := by
    have e := h.E₄F₂
    simp only [star_star]
    linear_combination (norm := noncomm_ring) e
  E₃F₄ := by
    have e := congrArg star h.E₃F₂
    simp only [star_mul, star_sub, star_star] at e
    simp only [star_star, star_neg]
    linear_combination (norm := noncomm_ring) -e

/-- The reversal of the roots does not change the Casimir operator. -/
theorem casimir_neg : casimir (-T₁) (-T₂) (star E₁) (star E₂) (star E₃) (-star E₄) =
    casimir T₁ T₂ E₁ E₂ E₃ E₄ := by
  simp only [casimir, star_star, star_neg]
  noncomm_ring

/-- The reflection does not change the Casimir operator. -/
theorem casimir_swap : casimir (-T₂) (-T₁) E₁ (star E₄) (-star E₃) (-star E₂) =
    casimir T₁ T₂ E₁ E₂ E₃ E₄ := by
  simp only [casimir, star_star, star_neg]
  noncomm_ring

/-- The Casimir operator for the order with the positive roots `Eᵢ`. -/
theorem casimir_eq (h : IsSoFiveFrame T₁ T₂ E₁ E₂ E₃ E₄) : casimir T₁ T₂ E₁ E₂ E₃ E₄ =
    2 * (T₁ * T₁) + 6 * T₁ + 2 * (T₂ * T₂) + 2 * T₂ + 4 * (star E₁ * E₁) + 2 * (star E₂ * E₂) +
      4 * (star E₃ * E₃) + 2 * (star E₄ * E₄) := by
  rw [casimir, h.E₁F₁, h.E₂F₂, h.E₃F₃, h.E₄F₄]
  noncomm_ring

end IsSoFiveFrame
