/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lie.SoFiveFrame
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Vectors that are fixed by the principal `so(3)` of `so(5)`

`T₁, T₂, E₁, …, E₄` is a root basis of `so(5)` in the `s × s` matrices over `ℂ`, for a
representation with the scalar Casimir operator `C` in which `T₁` has integral eigenvalues. The
principal `so(3)` is spanned by `2 T₁ + T₂`, `2 E₁ + √3 E₂` and its adjoint. If it kills a vector
`X ≠ 0`, then `C = 0` or `C ≥ 16`.

Proof. Let `0 < C < 16`. By positivity the weights `(p, q)` have `|p|, |q| ≤ 2`, and `(2, ± 2)` does
not occur. On the kernel of `2 T₁ + T₂` this leaves the weights `(0, 0)`, `(1, -2)`, `(-1, 2)`. The
equations for the other two elements of `so(3)`, sorted by weights, and the commutation relations
give linear equations whose only solution is `0` (`IsSoFiveFrame.core`).

## Main statements

* `IsSoFiveFrame.casimir_normSq`, `IsSoFiveFrame.casimir_normSq_top`: positivity.
* `IsSoFiveFrame.eq_zero_of_three`, `IsSoFiveFrame.eq_zero_of_two`: the bounds of the weights.
* `IsSoFiveFrame.eq_zero_of_principal`: the theorem.
-/

open Matrix Module
open scoped ComplexOrder

noncomputable section

namespace IsSoFiveFrame

/-! ### The algebraic core -/

/-- The relations of a root basis and of a vector with the weights `(0, 0)`, `(1, -2)` that is
killed by the principal `so(3)` force `E₁ E₃ x = 0`. The elements `x` and `u` of the ring play the
role of vectors. -/
theorem core {A : Type*} [Ring A] [Algebra ℚ A] {T1 T2 E1 E2 E3 E4 F1 F2 x u : A}
    (h12 : E1 * E2 - E2 * E1 = E4) (h24 : E2 * E4 - E4 * E2 = 2 * E3)
    (h14 : E1 * E4 = E4 * E1) (h34 : E3 * E4 = E4 * E3) (h13 : E1 * E3 = E3 * E1)
    (h23 : E2 * E3 = E3 * E2)
    (k11 : E1 * F1 - F1 * E1 = T1 - T2) (k22 : E2 * F2 - F2 * E2 = 2 * T2)
    (k12 : E1 * F2 = F2 * E1) (k21 : E2 * F1 = F1 * E2)
    (k42 : E4 * F2 - F2 * E4 = 2 * E1) (k32 : E3 * F2 - F2 * E3 = -E4)
    (k41 : E4 * F1 - F1 * E4 = -E2) (k31 : E3 * F1 = F1 * E3)
    (hx2 : T2 * x = 0)
    (r1 : E1 * x = -(E2 * u)) (r2 : 3 * (F2 * x) = -(4 * (F1 * u)))
    (v1 : E1 * (E1 * x) = 0) (v2 : E3 * (E4 * (E2 * x)) = 0) (v3 : E4 * u = 0)
    (v4 : E4 * (E4 * (E1 * x)) = 0) (v5 : E3 * (E4 * (E1 * x)) = 0)
    (w1 : T1 * (E1 * (E3 * x)) = 2 * (E1 * (E3 * x))) (w2 : T2 * (E1 * (E3 * x)) = 0)
    (da : F2 * (E2 * (E1 * (E3 * x))) = 2 * (E1 * (E3 * x)))
    (db : F2 * (E2 * (E4 * (E4 * x))) = 2 * (E4 * (E4 * x))) :
    E1 * (E3 * x) = 0 := by
  have i : 4 * (F1 * (E1 * x)) = 3 * (F2 * (E2 * x)) := by
    linear_combination (norm := noncomm_ring) 4 * F1 * r1 - E2 * r2 + 3 * k22 * x + 4 * k21 * u
      + 6 * hx2
  generalize ha : E1 * (E3 * x) = a at *
  generalize hb : E4 * (E4 * x) = b at *
  obtain ⟨k, hk⟩ : ∃ k, k = E2 * (E4 * (E1 * x)) := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ k', k' = F2 * (E3 * (E4 * x)) := ⟨_, rfl⟩
  have p1 : E1 * (E3 * (E2 * x)) = E3 * (E4 * x) + E2 * a := by
    rw [← ha]
    linear_combination (norm := noncomm_ring) h13 * E2 * x + E3 * h12 * x - h23 * E1 * x
      - E2 * h13 * x
  have p2 : E4 * (E1 * (E2 * x)) = b + k - 2 * a := by
    rw [← ha, hk, ← hb]
    linear_combination (norm := noncomm_ring) E4 * h12 * x - h24 * E1 * x + 2 * h13 * x
  have p3 : E4 * (E4 * (E2 * x)) = E2 * b - 4 * (E3 * (E4 * x)) := by
    rw [← hb]
    linear_combination (norm := noncomm_ring) - E4 * h24 * x - h24 * E4 * x + 2 * h34 * x
  have e1 : E1 * (E3 * (F2 * (E2 * x))) = 4 * a - b + k' - k := by
    have : E1 * (E3 * (F2 * (E2 * x))) = F2 * (E1 * (E3 * (E2 * x))) - E4 * (E1 * (E2 * x)) := by
      linear_combination (norm := noncomm_ring) E1 * k32 * E2 * x + k12 * E3 * E2 * x - h14 * E2 * x
    rw [this, p1, p2, mul_add, da, hk']
    noncomm_ring
  have e1' : E1 * (E3 * (F1 * (E1 * x))) = 2 * a := by
    rw [← ha] at w1 w2 ⊢
    linear_combination (norm := noncomm_ring) E1 * k31 * E1 * x + k11 * E3 * E1 * x
      + F1 * h13 * E1 * x + F1 * E3 * v1 + w1 - w2 - T1 * h13 * x + T2 * h13 * x
  have e2 : E4 * (E4 * (F2 * (E2 * x))) = 6 * b - 8 * a - 4 * k' + 4 * k := by
    have : E4 * (E4 * (F2 * (E2 * x))) =
        F2 * (E4 * (E4 * (E2 * x))) + 4 * (E4 * (E1 * (E2 * x))) := by
      linear_combination (norm := noncomm_ring) E4 * k42 * E2 * x + k42 * E4 * E2 * x
        + 2 * h14 * E2 * x
    rw [this, p2, p3, mul_sub, db, hk']
    noncomm_ring
  have e2' : E4 * (E4 * (F1 * (E1 * x))) = 2 * a - 2 * k := by
    rw [← ha, hk]
    linear_combination (norm := noncomm_ring) E4 * k41 * E1 * x + k41 * E4 * E1 * x + F1 * v4
      + h24 * E1 * x - 2 * h13 * x
  have e3 : F2 * (E3 * (E4 * (F2 * (E2 * x)))) = 6 * k' + 4 * a - 2 * b := by
    have : F2 * (E3 * (E4 * (F2 * (E2 * x)))) = F2 * (F2 * (E3 * (E4 * (E2 * x))))
        - F2 * (E4 * (E4 * (E2 * x))) + 2 * (F2 * (E1 * (E3 * (E2 * x)))) := by
      linear_combination (norm := noncomm_ring) F2 * E3 * k42 * E2 * x + F2 * k32 * E4 * E2 * x
        - 2 * F2 * h13 * E2 * x
    rw [this, v2, p1, p3, mul_sub, mul_add, db, da, hk']
    noncomm_ring
  have e3' : F2 * (E3 * (E4 * (F1 * (E1 * x)))) = -(2 * a) := by
    rw [← da, ← ha]
    linear_combination (norm := noncomm_ring) F2 * E3 * k41 * E1 * x + F2 * k31 * E4 * E1 * x
      + F2 * F1 * v5 + F2 * h23 * E1 * x + F2 * E2 * h13 * x
  have hka : k = -(2 * a) := by
    rw [hk, ← ha]
    linear_combination (norm := noncomm_ring) E2 * E4 * r1 + 2 * E3 * r1 + 2 * h13 * x
      + E2 * h24 * u - E2 * E2 * v3 + 2 * h23 * u
  have f1 : 4 * (2 * a) = 3 * (4 * a - b + k' - k) := by
    rw [← e1, ← e1']
    linear_combination (norm := noncomm_ring) E1 * E3 * i
  have f2 : 4 * (2 * a - 2 * k) = 3 * (6 * b - 8 * a - 4 * k' + 4 * k) := by
    rw [← e2, ← e2']
    linear_combination (norm := noncomm_ring) E4 * E4 * i
  have f3 : 4 * (-(2 * a)) = 3 * (6 * k' + 4 * a - 2 * b) := by
    rw [← e3, ← e3']
    linear_combination (norm := noncomm_ring) F2 * E3 * E4 * i
  have f : 24 • a = 0 := by
    subst hka
    linear_combination (norm := noncomm_ring) 14 * f1 + 2 * f2 - f3
  have f' : (24 : ℚ) • a = 0 := by rw [ofNat_smul_eq_nsmul]; exact f
  rw [← one_smul ℚ a, show (1 : ℚ) = 24⁻¹ * 24 by norm_num, mul_smul, f', smul_zero]

/-! ### Positivity -/

variable {s : ℕ} {T₁ T₂ E₁ E₂ E₃ E₄ X : Matrix (Fin s) (Fin s) ℂ} {C p r : ℝ}

/-- The square of the norm of a matrix. -/
def normSq (X : Matrix (Fin s) (Fin s) ℂ) : ℝ := (trace (star X * X)).re

/-- The square of the norm is not negative. -/
theorem normSq_nonneg (X : Matrix (Fin s) (Fin s) ℂ) : 0 ≤ normSq X :=
  (Complex.nonneg_iff.1 (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).1

/-- Only the matrix `0` has the norm `0`. -/
theorem normSq_eq_zero : normSq X = 0 ↔ X = 0 := by
  have h := Complex.nonneg_iff.1 (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg
  refine ⟨fun h1 => Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext h1 h.2.symm),
    fun h1 => by simp [normSq, h1]⟩

/-- The square of the norm of a real multiple. -/
theorem normSq_smul (r : ℝ) (X : Matrix (Fin s) (Fin s) ℂ) :
    normSq ((r : ℂ) • X) = r ^ 2 * normSq X := by
  simp [normSq, star_smul, pow_two]
  ring

/-- `|E X|² = tr (X* E* E X)`. -/
theorem normSq_mul (E X : Matrix (Fin s) (Fin s) ℂ) :
    normSq (E * X) = (trace (star X * (star E * E * X))).re := by
  rw [normSq, star_mul]
  congr 2
  noncomm_ring

variable (h : IsSoFiveFrame T₁ T₂ E₁ E₂ E₃ E₄)
  (hC : casimir T₁ T₂ E₁ E₂ E₃ E₄ = ((2 * C : ℝ) : ℂ) • 1)

include h hC

/-- If the Casimir operator is the number `C`, then `2 C |X|²` is the sum of the squares of the
norms of the images of `X`. -/
theorem casimir_normSq (X : Matrix (Fin s) (Fin s) ℂ) : 2 * C * normSq X =
    2 * normSq (T₁ * X) + 2 * normSq (T₂ * X) + 2 * (normSq (star E₁ * X) + normSq (E₁ * X)) +
      (normSq (star E₂ * X) + normSq (E₂ * X)) + 2 * (normSq (star E₃ * X) + normSq (E₃ * X)) +
      (normSq (star E₄ * X) + normSq (E₄ * X)) := by
  have h1 := congrArg (fun M => (trace (star X * (M * X))).re) hC
  simp only [casimir] at h1
  simp only [normSq_mul, star_star, h.star_T₁, h.star_T₂]
  have h2 : (trace (star X * ((((2 * C : ℝ) : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ)) * X))).re =
      2 * C * normSq X := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, normSq]
  rw [← h2, ← h1]
  simp only [two_mul, Matrix.add_mul, Matrix.mul_add, trace_add, Complex.add_re]

/-- An eigenvalue of `T₁` has `p² ≤ C`. -/
theorem eq_zero_of_lt_sq (hX : T₁ * X = (p : ℂ) • X) (hp : C < p ^ 2) : X = 0 := by
  have h1 := casimir_normSq h hC X
  rw [hX, normSq_smul] at h1
  have n := fun M : Matrix (Fin s) (Fin s) ℂ => normSq_nonneg (M * X)
  refine normSq_eq_zero.1 (le_antisymm ?_ (normSq_nonneg X))
  nlinarith [n T₂, n (star E₁), n E₁, n (star E₂), n E₂, n (star E₃), n E₃, n (star E₄), n E₄,
    normSq_nonneg X]

/-- The Casimir operator on a vector of `T₁`-weight `p` that is killed by `E₁, E₃, E₄`. -/
theorem casimir_normSq_top (hX : T₁ * X = (p : ℂ) • X) (h1 : E₁ * X = 0) (h3 : E₃ * X = 0)
    (h4 : E₄ * X = 0) : 2 * C * normSq X = (2 * p ^ 2 + 6 * p) * normSq X +
      2 * normSq (T₂ * X) + normSq (star E₂ * X) + normSq (E₂ * X) := by
  have e := casimir_normSq h hC X
  have r1 : normSq (star E₁ * X) + normSq (star E₃ * X) = 2 * p * normSq X := by
    have e1 : normSq (star E₁ * X) + normSq (star E₃ * X) =
        (trace (star X * ((E₁ * star E₁ + E₃ * star E₃) * X))).re := by
      simp only [normSq_mul, star_star, Matrix.add_mul, Matrix.mul_add, trace_add, Complex.add_re]
    have e2 : (E₁ * star E₁ + E₃ * star E₃) * X = ((2 * p : ℝ) : ℂ) • X := by
      rw [h.E₁F₁, h.E₃F₃]
      have : (star E₁ * E₁ + T₁ - T₂ + (star E₃ * E₃ + T₁ + T₂)) * X =
          star E₁ * (E₁ * X) + star E₃ * (E₃ * X) + (T₁ * X + T₁ * X) := by noncomm_ring
      rw [this, h1, h3, hX, Matrix.mul_zero, Matrix.mul_zero, zero_add, zero_add, ← two_smul ℂ,
        smul_smul]
      push_cast
      rfl
    rw [e1, e2, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, normSq]
  have r4 : normSq (star E₄ * X) = 2 * p * normSq X := by
    have e2 : E₄ * star E₄ * X = ((2 * p : ℝ) : ℂ) • X := by
      rw [h.E₄F₄]
      have : (star E₄ * E₄ + 2 * T₁) * X = star E₄ * (E₄ * X) + (T₁ * X + T₁ * X) := by
        noncomm_ring
      rw [this, h4, hX, Matrix.mul_zero, zero_add, ← two_smul ℂ, smul_smul]
      push_cast
      rfl
    rw [normSq_mul, star_star, e2, Matrix.mul_smul, trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, normSq]
  have z : normSq (0 : Matrix (Fin s) (Fin s) ℂ) = 0 := normSq_eq_zero.2 rfl
  rw [hX, normSq_smul, h1, h3, h4, z] at e
  linear_combination e + 2 * r1 + r4

omit hC in
/-- `|F₂ X|² - |E₂ X|² = 2 q |X|²` for a vector of `T₂`-weight `q`. -/
theorem normSq_star_E₂ (hX : T₂ * X = (r : ℂ) • X) :
    normSq (star E₂ * X) = normSq (E₂ * X) + 2 * r * normSq X := by
  have e2 : E₂ * star E₂ * X = star E₂ * E₂ * X + ((2 * r : ℝ) : ℂ) • X := by
    rw [h.E₂F₂]
    have : (star E₂ * E₂ + 2 * T₂) * X = star E₂ * E₂ * X + (T₂ * X + T₂ * X) := by noncomm_ring
    rw [this, hX, ← two_smul ℂ, smul_smul]
    push_cast
    rfl
  rw [normSq_mul, star_star, e2, Matrix.mul_add, trace_add, Complex.add_re, Matrix.mul_smul,
    trace_smul, smul_eq_mul, Complex.re_ofReal_mul, normSq_mul, normSq]

/-! ### Weights -/

omit hC in
/-- The weights of the images of a weight vector under the positive root vectors. -/
theorem wt (X : Matrix (Fin s) (Fin s) ℂ) {a b : ℂ} (h1 : T₁ * X = a • X) (h2 : T₂ * X = b • X) :
    (T₁ * (E₁ * X) = (a + 1) • (E₁ * X) ∧ T₂ * (E₁ * X) = (b - 1) • (E₁ * X)) ∧
    (T₁ * (E₂ * X) = a • (E₂ * X) ∧ T₂ * (E₂ * X) = (b + 1) • (E₂ * X)) ∧
    (T₁ * (E₃ * X) = (a + 1) • (E₃ * X) ∧ T₂ * (E₃ * X) = (b + 1) • (E₃ * X)) ∧
    (T₁ * (E₄ * X) = (a + 1) • (E₄ * X) ∧ T₂ * (E₄ * X) = b • (E₄ * X)) := by
  have k : ∀ {T E : Matrix (Fin s) (Fin s) ℂ} {p d : ℂ}, T * E = E * T + d • E → T * X = p • X →
      T * (E * X) = (p + d) • (E * X) := fun {T E p d} hT hX => by
    rw [← Matrix.mul_assoc, hT, Matrix.add_mul, Matrix.mul_assoc, hX, Matrix.mul_smul,
      Matrix.smul_mul, add_smul]
  refine ⟨⟨k (by rw [h.T₁E₁, one_smul]) h1, ?_⟩, ⟨?_, k (by rw [h.T₂E₂, one_smul]) h2⟩,
    ⟨k (by rw [h.T₁E₃, one_smul]) h1, k (by rw [h.T₂E₃, one_smul]) h2⟩,
    ⟨k (by rw [h.T₁E₄, one_smul]) h1, ?_⟩⟩
  · rw [sub_eq_add_neg]
    exact k (by rw [h.T₂E₁, neg_smul, one_smul, sub_eq_add_neg]) h2
  · simpa using k (d := 0) (by rw [h.T₁E₂, zero_smul, add_zero]) h1
  · simpa using k (d := 0) (by rw [h.T₂E₄, zero_smul, add_zero]) h2

variable (hC' : C < 16)

include hC'

/-- The number `4` is not an eigenvalue of `T₁`. -/
theorem eq_zero_of_four (hX : T₁ * X = (4 : ℂ) • X) : X = 0 :=
  eq_zero_of_lt_sq h hC (p := 4) (by simpa using hX) (by norm_num; exact hC')

/-- The weights of `T₁` are at most `2`. -/
theorem eq_zero_of_three (hX : T₁ * X = (3 : ℂ) • X) : X = 0 := by
  have k : ∀ {E : Matrix (Fin s) (Fin s) ℂ}, T₁ * E = E * T₁ + E → E * X = 0 := fun {E} hE => by
    refine eq_zero_of_four h hC hC' ?_
    rw [← Matrix.mul_assoc, hE, Matrix.add_mul, Matrix.mul_assoc, hX, Matrix.mul_smul]
    module
  have e := casimir_normSq_top h hC (p := 3) (X := X) (by simpa using hX) (k h.T₁E₁) (k h.T₁E₃)
    (k h.T₁E₄)
  refine normSq_eq_zero.1 (le_antisymm ?_ (normSq_nonneg X))
  nlinarith [normSq_nonneg (T₂ * X), normSq_nonneg (star E₂ * X), normSq_nonneg (E₂ * X),
    normSq_nonneg X]

/-- There are no weights `(2, q)` with `|q| ≥ 2`. -/
theorem eq_zero_of_two (h1 : T₁ * X = (2 : ℂ) • X) (h2 : T₂ * X = (r : ℂ) • X) (hr : 2 ≤ |r|) :
    X = 0 := by
  have k : ∀ {E : Matrix (Fin s) (Fin s) ℂ}, T₁ * E = E * T₁ + E → E * X = 0 := fun {E} hE => by
    refine eq_zero_of_three h hC hC' ?_
    rw [← Matrix.mul_assoc, hE, Matrix.add_mul, Matrix.mul_assoc, h1, Matrix.mul_smul]
    module
  have e := casimir_normSq_top h hC (p := 2) (X := X) (by simpa using h1) (k h.T₁E₁) (k h.T₁E₃)
    (k h.T₁E₄)
  rw [h2, normSq_smul, normSq_star_E₂ h h2] at e
  have e' := normSq_star_E₂ h h2
  refine normSq_eq_zero.1 (le_antisymm ?_ (normSq_nonneg X))
  have n1 := normSq_nonneg X
  have n2 := normSq_nonneg (E₂ * X)
  have n3 := normSq_nonneg (star E₂ * X)
  by_contra hn
  have n4 : 0 < normSq X := not_le.1 hn
  rcases le_abs.1 hr with hr | hr
  · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hr) (by linarith : 0 ≤ r + 3)) n1]
  · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hr) (by linarith : 0 ≤ -r + 3)) n1]

/-- `F₂ E₂ = C - 10` on the vectors of the weights `(2, 0)` and `(2, -1)`. -/
theorem star_E₂_E₂ (h1 : T₁ * X = (2 : ℂ) • X) {b : ℂ} (h2 : T₂ * X = b • X)
    (hb : b * b + b = 0) : star E₂ * (E₂ * X) = ((C : ℂ) - 10) • X := by
  have k : ∀ {E : Matrix (Fin s) (Fin s) ℂ}, T₁ * E = E * T₁ + E → E * X = 0 := fun {E} hE => by
    refine eq_zero_of_three h hC hC' ?_
    rw [← Matrix.mul_assoc, hE, Matrix.add_mul, Matrix.mul_assoc, h1, Matrix.mul_smul]
    module
  have e := congrArg (fun M => M * X) (h.casimir_eq.symm.trans hC)
  have e1 : (2 * (T₁ * T₁) + 6 * T₁ + 2 * (T₂ * T₂) + 2 * T₂ + 4 * (star E₁ * E₁) +
      2 * (star E₂ * E₂) + 4 * (star E₃ * E₃) + 2 * (star E₄ * E₄)) * X =
      (2 : ℂ) • (T₁ * (T₁ * X)) + (6 : ℂ) • (T₁ * X) + (2 : ℂ) • (T₂ * (T₂ * X)) +
        (2 : ℂ) • (T₂ * X) + (4 : ℂ) • (star E₁ * (E₁ * X)) + (2 : ℂ) • (star E₂ * (E₂ * X)) +
        (4 : ℂ) • (star E₃ * (E₃ * X)) + (2 : ℂ) • (star E₄ * (E₄ * X)) := by
    simp only [ofNat_smul_eq_nsmul]
    noncomm_ring
  simp only [e1, k h.T₁E₁, k h.T₁E₃, k h.T₁E₄, h1, h2, Matrix.mul_smul, Matrix.mul_zero,
    smul_zero, add_zero, Matrix.smul_mul, Matrix.one_mul] at e
  push_cast at e
  have e2 : (2 : ℂ) • (star E₂ * (E₂ * X)) = (2 : ℂ) • (((C : ℂ) - 10) • X) := by
    linear_combination (norm := skip) e
    match_scalars
    · ring
    · linear_combination (-2) * hb
  exact smul_right_injective _ two_ne_zero e2

/-- If there is a vector of weight `(2, -1)`, then `C = 12`. -/
theorem eq_twelve (h1 : T₁ * X = (2 : ℂ) • X) (h2 : T₂ * X = (-1 : ℂ) • X) (hX : X ≠ 0) :
    C = 12 := by
  have e := star_E₂_E₂ h hC hC' h1 h2 (by norm_num)
  have e1 : star E₂ * X = 0 := by
    have w := (wt h.neg X (a := -2) (b := 1) (by rw [Matrix.neg_mul, h1, neg_smul])
      (by rw [Matrix.neg_mul, h2, neg_smul, neg_neg])).2.1
    refine eq_zero_of_two h hC hC' (r := -2) ?_ ?_ (by norm_num)
    · have := w.1
      rw [Matrix.neg_mul, neg_smul] at this
      exact neg_injective this
    · have := w.2
      rw [Matrix.neg_mul, neg_eq_iff_eq_neg] at this
      rw [this, ← neg_smul]
      norm_num
  have e2 : star E₂ * (E₂ * X) = E₂ * (star E₂ * X) - (2 : ℂ) • (T₂ * X) := by
    have : star E₂ * (E₂ * X) = (star E₂ * E₂ + 2 * T₂) * X - (2 : ℕ) • (T₂ * X) := by
      noncomm_ring
    rw [this, ← h.E₂F₂, Matrix.mul_assoc, two_smul, two_smul]
  rw [e2, e1, h2, Matrix.mul_zero] at e
  have e3 : ((C : ℂ) - 12) • X = 0 := by
    linear_combination (norm := module) -e
  have e4 := (smul_eq_zero.1 e3).resolve_right hX
  exact_mod_cast sub_eq_zero.1 e4

/-- **There is no weight `(1, -2)`** in a vector that the principal `so(3)` kills. -/
theorem eq_zero_of_one {x u : Matrix (Fin s) (Fin s) ℂ} (hx1 : T₁ * x = 0) (hx2 : T₂ * x = 0)
    (hu1 : T₁ * u = u) (hu2 : T₂ * u = (-2 : ℂ) • u) (r1 : E₁ * x = -(E₂ * u))
    (r2 : 3 * (star E₂ * x) = -(4 * (star E₁ * u))) : u = 0 := by
  by_contra hu0
  have Wx := wt h x (a := 0) (b := 0) (by rw [hx1, zero_smul]) (by rw [hx2, zero_smul])
  have Wu := wt h u (a := 1) (b := -2) (by rw [hu1, one_smul]) hu2
  -- the reflected root basis, in which `u` has the weight `(2, -1)`
  have hC12 : C = 12 := eq_twelve h.swap (casimir_swap.trans hC) hC' (X := u)
    (by rw [Matrix.neg_mul, hu2, neg_smul, neg_neg])
    (by rw [Matrix.neg_mul, hu1, neg_smul, one_smul]) hu0
  have two : ∀ {Y : Matrix (Fin s) (Fin s) ℂ} {a b : ℂ}, T₁ * Y = a • Y → T₂ * Y = b • Y → a = 2 →
      (b = 2 ∨ b = -2) → Y = 0 := fun {Y a b} h1 h2 ha hb => by
    subst ha
    rcases hb with rfl | rfl
    · exact eq_zero_of_two h hC hC' h1 (r := 2) (by simpa using h2) (by norm_num)
    · exact eq_zero_of_two h hC hC' h1 (r := -2) (by simpa using h2) (by norm_num)
  have three : ∀ {Y : Matrix (Fin s) (Fin s) ℂ} {a : ℂ}, T₁ * Y = a • Y → a = 3 → Y = 0 :=
    fun {Y a} h1 ha => eq_zero_of_three h hC hC' (ha ▸ h1)
  have cas : ∀ {Y : Matrix (Fin s) (Fin s) ℂ} {a b : ℂ}, T₁ * Y = a • Y → T₂ * Y = b • Y → a = 2 →
      b * b + b = 0 → star E₂ * (E₂ * Y) = 2 * Y := fun {Y a b} h1 h2 ha hb => by
    subst ha
    rw [star_E₂_E₂ h hC hC' h1 h2 hb, hC12, two_mul, ← two_smul ℂ]
    norm_num
  have W1 := wt h _ Wx.1.1 Wx.1.2
  have W2 := wt h _ Wx.2.1.1 Wx.2.1.2
  have W3 := wt h _ Wx.2.2.1.1 Wx.2.2.1.2
  have W4 := wt h _ Wx.2.2.2.1 Wx.2.2.2.2
  have W14 := wt h _ W1.2.2.2.1 W1.2.2.2.2
  have W24 := wt h _ W2.2.2.2.1 W2.2.2.2.2
  have a0 : E₁ * (E₃ * x) = 0 := by
    refine core (T1 := T₁) (T2 := T₂) (F1 := star E₁) (F2 := star E₂) (E4 := E₄) (u := u)
      (by rw [h.E₁E₂]; abel) (by rw [h.E₂E₄]; abel) h.E₁E₄ h.E₃E₄ h.E₁E₃ h.E₂E₃
      (by rw [h.E₁F₁]; abel) (by rw [h.E₂F₂]; abel) h.E₁F₂ ?_ (by rw [h.E₄F₂]; abel)
      (by rw [h.E₃F₂]; abel) (by rw [h.E₄F₁]; abel) ?_ hx2 r1 r2
      (two W1.1.1 W1.1.2 (by norm_num) (by norm_num))
      (two W24.2.2.1.1 W24.2.2.1.2 (by norm_num) (by norm_num))
      (two Wu.2.2.2.1 Wu.2.2.2.2 (by norm_num) (by norm_num))
      (three W14.2.2.2.1 (by norm_num)) (three W14.2.2.1.1 (by norm_num)) ?_ ?_
      (cas W3.1.1 W3.1.2 (by norm_num) (by norm_num))
      (cas W4.2.2.2.1 W4.2.2.2.2 (by norm_num) (by norm_num))
    · have := congrArg star h.E₁F₂
      simpa only [star_mul, star_star] using this
    · have := congrArg star h.E₁F₃
      simpa only [star_mul, star_star] using this
    · rw [W3.1.1, two_mul, ← two_smul ℂ]; norm_num
    · rw [W3.1.2]; norm_num
  have b0 : E₂ * (E₃ * u) = 0 := by
    have : E₂ * (E₃ * u) = -(E₁ * (E₃ * x)) := by
      linear_combination (norm := noncomm_ring) h.E₂E₃ * u + h.E₁E₃ * x + E₃ * r1
    rw [this, a0, neg_zero]
  have c0 : E₃ * u = 0 := by
    have := cas Wu.2.2.1.1 Wu.2.2.1.2 (by norm_num) (by norm_num)
    rw [b0, Matrix.mul_zero, two_mul, ← two_smul ℂ] at this
    exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero
  have d0 : star E₃ * u = 0 := by
    have := (wt h.neg u (a := -1) (b := 2) (by rw [Matrix.neg_mul, hu1, neg_smul, one_smul])
      (by rw [Matrix.neg_mul, hu2, neg_smul, neg_neg])).2.2.1.2
    refine eq_zero_of_three h.swap (casimir_swap.trans hC) hC' ?_
    rw [this]
    norm_num
  have e0 : E₃ * (star E₃ * u) = star E₃ * (E₃ * u) + T₁ * u + T₂ * u := by
    rw [← Matrix.mul_assoc, h.E₃F₃]
    noncomm_ring
  rw [d0, c0, hu1, hu2, Matrix.mul_zero, Matrix.mul_zero, zero_add] at e0
  refine hu0 ?_
  linear_combination (norm := module) e0

/-! ### The theorem -/

omit hC hC' h in
/-- If the Hermitian matrix `T` commutes with `S` and has only the eigenvalues `0, 1, -1` on the
kernel of `S`, then `T³ = T` there. -/
theorem cube_eq {T S : Matrix (Fin s) (Fin s) ℂ} (hT : star T = T) (hS : T * S = S * T)
    (hp : ∀ (p : ℝ) (w : Fin s → ℂ), w ≠ 0 → T *ᵥ w = (p : ℂ) • w → S *ᵥ w = 0 →
      p = 0 ∨ p = 1 ∨ p = -1) (hX : S * X = 0) : T * (T * (T * X)) = T * X := by
  set t := Matrix.toEuclideanLin T with ht
  set K := LinearMap.ker (Matrix.toEuclideanLin S) with hK
  have hsym : t.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hT
  have hinv : ∀ w ∈ K, t w ∈ K := fun w hw => by
    rw [hK, LinearMap.mem_ker] at hw ⊢
    have h1 : S *ᵥ (T *ᵥ w.ofLp) = T *ᵥ (S *ᵥ w.ofLp) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hS]
    have h2 : S *ᵥ w.ofLp = 0 := congrArg WithLp.ofLp hw
    rw [h2, Matrix.mulVec_zero] at h1
    exact congrArg (WithLp.toLp 2) h1
  have hsym' := hsym.restrict_invariant hinv
  have htop := Submodule.orthogonal_eq_bot_iff.1 hsym'.orthogonalComplement_iSup_eigenspaces_eq_bot
  have key : ∀ w : K, t.restrict hinv (t.restrict hinv (t.restrict hinv w)) =
      t.restrict hinv w := fun w => by
    refine Submodule.iSup_induction (fun μ => End.eigenspace (t.restrict hinv) μ)
      (motive := fun w => t.restrict hinv (t.restrict hinv (t.restrict hinv w)) =
        t.restrict hinv w) (htop ▸ Submodule.mem_top : w ∈ _) (fun μ w hw => ?_) (by simp)
      fun a b ha hb => by simp only [map_add, ha, hb]
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    have he := End.mem_eigenspace_iff.1 hw
    have hμ : μ = (μ.re : ℂ) :=
      (Complex.conj_eq_iff_re.1 (hsym'.conj_eigenvalue_eq_self
        (End.hasEigenvalue_of_hasEigenvector ⟨hw, hw0⟩))).symm
    have h1 : T *ᵥ (w : EuclideanSpace ℂ (Fin s)).ofLp =
        (μ.re : ℂ) • (w : EuclideanSpace ℂ (Fin s)).ofLp := by
      rw [← hμ]
      exact congrArg (fun z : K => (z : EuclideanSpace ℂ (Fin s)).ofLp) he
    have h2 : S *ᵥ (w : EuclideanSpace ℂ (Fin s)).ofLp = 0 :=
      congrArg WithLp.ofLp (LinearMap.mem_ker.1 w.2)
    have h3 := hp μ.re _ (fun h0 => hw0 (Subtype.ext (congrArg (WithLp.toLp 2) h0))) h1 h2
    have h4 : μ * μ * μ = μ := by
      rcases h3 with h3 | h3 | h3 <;> rw [hμ, h3] <;> norm_num
    rw [he, map_smul, he, map_smul, map_smul, he, smul_smul, smul_smul, h4]
  ext i j
  have h1 : WithLp.toLp 2 (fun i => X i j) ∈ K := by
    rw [hK, LinearMap.mem_ker]
    exact congrArg (WithLp.toLp 2) (funext fun i => congrFun (congrFun hX i) j)
  exact congrFun (congrArg (fun z : K => (z : EuclideanSpace ℂ (Fin s)).ofLp) (key ⟨_, h1⟩)) i

/-- **A spherical representation of `(SO(5), SO(3))` has Casimir operator `0` or at least `16`.**
`X` is a vector (a matrix with equal columns) that is killed by the principal `so(3)`, which is
spanned by `2 T₁ + T₂`, `2 E₁ + √3 E₂` and the adjoint of the last one. The operators `T₁` and `T₂`
have integral eigenvalues, because the representation is one of the group `SO(5)`. -/
theorem eq_zero_of_principal (hC0 : 0 < C)
    (hint : ∀ (p : ℝ) (w : Fin s → ℂ), w ≠ 0 → T₁ *ᵥ w = (p : ℂ) • w → ∃ m : ℤ, p = m)
    (h0 : (2 * T₁ + T₂) * X = 0) (h1 : 2 * (E₁ * X) + ((√3 : ℝ) : ℂ) • (E₂ * X) = 0)
    (h2 : 2 * (star E₁ * X) + ((√3 : ℝ) : ℂ) • (star E₂ * X) = 0) : X = 0 := by
  have h3 : T₁ * (T₁ * (T₁ * X)) = T₁ * X := by
    refine cube_eq h.star_T₁ (S := 2 * T₁ + T₂) ?_ (fun p w hw e1 e2 => ?_) h0
    · linear_combination (norm := noncomm_ring) h.T₁T₂
    · obtain ⟨m, rfl⟩ := hint p w hw e1
      by_contra hm
      have hm2 : 2 ≤ |m| := by
        by_contra hm3
        have : m = 0 ∨ m = 1 ∨ m = -1 := by
          have := abs_lt.1 (not_le.1 hm3)
          omega
        exact hm (by exact_mod_cast this)
      have e3 : T₂ *ᵥ w = ((-(2 * m) : ℝ) : ℂ) • w := by
        rw [Matrix.add_mulVec, two_mul, Matrix.add_mulVec, e1] at e2
        push_cast at e2 ⊢
        linear_combination (norm := module) e2
      have e4 : Matrix.replicateCol (Fin s) w = 0 := by
        refine eq_zero_of_lt_sq h.swap (casimir_swap.trans hC) (p := 2 * m) ?_ ?_
        · ext i j
          have := congrFun e3 i
          rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.smul_apply]
          change -((T₂ *ᵥ w) i) = _ • w i
          rw [this]
          push_cast
          simp
        · have : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm2
          rw [mul_pow, ← sq_abs (m : ℝ)]
          nlinarith
      refine hw (funext fun i => ?_)
      exact congrFun (congrFun e4 i) i
  set Y₁ := T₁ * X with hY₁
  set Y₂ := T₁ * Y₁ with hY₂
  have s1 : T₂ * X = (-2 : ℂ) • Y₁ := by
    have : (2 * T₁ + T₂) * X = (2 : ℂ) • Y₁ + T₂ * X := by rw [two_smul, hY₁]; noncomm_ring
    rw [this] at h0
    linear_combination (norm := module) h0
  have s2 : T₂ * Y₁ = (-2 : ℂ) • Y₂ := by
    rw [hY₁, ← Matrix.mul_assoc, ← h.T₁T₂, Matrix.mul_assoc, s1, Matrix.mul_smul]
  have s3 : T₂ * Y₂ = (-2 : ℂ) • Y₁ := by
    rw [hY₂, ← Matrix.mul_assoc, ← h.T₁T₂, Matrix.mul_assoc, s2, Matrix.mul_smul, h3]
  have t : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have t' : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by exact_mod_cast t
  have t0 : ((√3 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at t'
    norm_num at t'
  set d : ℂ := ((√3 : ℝ) : ℂ) with hd
  -- the components of the weights `(0, 0)`, `(1, -2)`, `(-1, 2)`
  set x := X - Y₂ with hx
  set u := Y₂ + Y₁ with hu
  set m := Y₂ - Y₁ with hm
  have x1 : T₁ * x = 0 := by rw [hx, Matrix.mul_sub, h3, ← hY₁, sub_self]
  have x2 : T₂ * x = 0 := by rw [hx, Matrix.mul_sub, s1, s3, sub_self]
  have u1 : T₁ * u = u := by rw [hu, Matrix.mul_add, h3, ← hY₂, add_comm]
  have u2 : T₂ * u = (-2 : ℂ) • u := by rw [hu, Matrix.mul_add, s2, s3]; module
  have m1 : T₁ * m = -m := by rw [hm, Matrix.mul_sub, h3, ← hY₂]; abel
  have m2 : T₂ * m = (2 : ℂ) • m := by rw [hm, Matrix.mul_sub, s2, s3]; module
  have hX : X = x + (2⁻¹ : ℂ) • u + (2⁻¹ : ℂ) • m := by rw [hx, hu, hm]; module
  have hn := casimir_neg.trans hC
  have Wx := wt h x (a := 0) (b := 0) (by rw [x1, zero_smul]) (by rw [x2, zero_smul])
  have Wu := wt h u (a := 1) (b := -2) (by rw [u1, one_smul]) u2
  have Wm := wt h m (a := -1) (b := 2) (by rw [m1, neg_smul, one_smul]) m2
  have Wx' := wt h.neg x (a := 0) (b := 0) (by rw [Matrix.neg_mul, x1, zero_smul, neg_zero])
    (by rw [Matrix.neg_mul, x2, zero_smul, neg_zero])
  have Wu' := wt h.neg u (a := -1) (b := 2) (by rw [Matrix.neg_mul, u1, neg_smul, one_smul])
    (by rw [Matrix.neg_mul, u2]; module)
  have Wm' := wt h.neg m (a := 1) (b := -2) (by rw [Matrix.neg_mul, m1, neg_neg, one_smul])
    (by rw [Matrix.neg_mul, m2]; module)
  -- the vectors with a `T₂`-weight `3` or `-3` vanish
  have v1 : E₁ * u = 0 := eq_zero_of_three h.swap (casimir_swap.trans hC) hC'
    (by rw [Matrix.neg_mul, Wu.1.2]; module)
  have v2 : E₂ * m = 0 := eq_zero_of_three h.neg.swap (casimir_swap.trans hn) hC'
    (by rw [neg_neg, Wm.2.1.2]; module)
  have v3 : star E₁ * m = 0 := eq_zero_of_three h.neg.swap (casimir_swap.trans hn) hC' (by
    have := Wm'.1.2
    rw [Matrix.neg_mul] at this
    rw [neg_neg, ← neg_neg (T₂ * _), this]; module)
  have v4 : star E₂ * u = 0 := eq_zero_of_three h.swap (casimir_swap.trans hC) hC'
    (by rw [Wu'.2.1.2]; module)
  -- the parts of the two equations for the weights of `T₁`
  have P : ∀ {Y Z : Matrix (Fin s) (Fin s) ℂ} {a : ℂ}, a ≠ 0 → T₁ * Y = a • Y → T₁ * Z = 0 →
      Y + Z = 0 → Y = 0 ∧ Z = 0 := fun {Y Z a} ha hY hZ hYZ => by
    have e := congrArg (T₁ * ·) hYZ
    simp only [Matrix.mul_add, hY, hZ, add_zero, Matrix.mul_zero] at e
    have e1 := (smul_eq_zero.1 e).resolve_left ha
    exact ⟨e1, by rwa [e1, zero_add] at hYZ⟩
  obtain ⟨p1, p2⟩ := P (Y := (2 : ℂ) • (E₁ * x) + (d / 2) • (E₂ * u))
    (Z := E₁ * m + d • (E₂ * x)) (a := 1) one_ne_zero
    (by rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Wx.1.1, Wu.2.1.1]; module)
    (by rw [Matrix.mul_add, Matrix.mul_smul, Wm.1.1, Wx.2.1.1]; module) (by
      rw [hX, two_mul] at h1
      simp only [Matrix.mul_add, Matrix.mul_smul, v1, v2] at h1
      linear_combination (norm := module) h1)
  obtain ⟨p3, p4⟩ := P (Y := (2 : ℂ) • (star E₁ * x) + (d / 2) • (star E₂ * m))
    (Z := star E₁ * u + d • (star E₂ * x)) (a := -1) (by norm_num)
    (by
      have e1 := Wx'.1.1
      have e2 := Wm'.2.1.1
      rw [Matrix.neg_mul, neg_eq_iff_eq_neg] at e1 e2
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, e1, e2]; module)
    (by
      have e1 := Wu'.1.1
      have e2 := Wx'.2.1.1
      rw [Matrix.neg_mul, neg_eq_iff_eq_neg] at e1 e2
      rw [Matrix.mul_add, Matrix.mul_smul, e1, e2]; module) (by
      rw [hX, two_mul] at h2
      simp only [Matrix.mul_add, Matrix.mul_smul, v3, v4] at h2
      linear_combination (norm := module) h2)
  -- the weights `(1, -2)` and `(-1, 2)` do not occur
  have k3 : ∀ Y : Matrix (Fin s) (Fin s) ℂ, 3 * Y = (3 : ℂ) • Y := fun Y => by
    rw [ofNat_smul_eq_nsmul]; noncomm_ring
  have k4 : ∀ Y : Matrix (Fin s) (Fin s) ℂ, 4 * Y = (4 : ℂ) • Y := fun Y => by
    rw [ofNat_smul_eq_nsmul]; noncomm_ring
  have d4 : d / 4 ≠ 0 := div_ne_zero t0 (by norm_num)
  have u0 : u = 0 := by
    refine (smul_eq_zero.1 (eq_zero_of_one h hC hC' (x := x) (u := (d / 4) • u) x1 x2
      (by rw [Matrix.mul_smul, u1]) (by rw [Matrix.mul_smul, u2, smul_comm]) ?_ ?_)).resolve_left d4
    · rw [Matrix.mul_smul]
      linear_combination (norm := module) (2⁻¹ : ℂ) • p1
    · rw [k3, k4, Matrix.mul_smul, ← t']
      linear_combination (norm := module) d • p4
  have m0 : m = 0 := by
    refine (smul_eq_zero.1 (eq_zero_of_one h.neg hn hC' (x := x) (u := (d / 4) • m)
      (by rw [Matrix.neg_mul, x1, neg_zero]) (by rw [Matrix.neg_mul, x2, neg_zero])
      (by rw [Matrix.neg_mul, Matrix.mul_smul, m1, smul_neg, neg_neg])
      (by rw [Matrix.neg_mul, Matrix.mul_smul, m2]; module) ?_ ?_)).resolve_left d4
    · rw [Matrix.mul_smul]
      linear_combination (norm := module) (2⁻¹ : ℂ) • p3
    · rw [k3, k4, Matrix.mul_smul, ← t', star_star, star_star]
      linear_combination (norm := module) d • p2
  have hXx : X = x := by rw [hX, u0, m0]; simp
  rw [u0, Matrix.mul_zero, smul_zero, add_zero] at p1
  rw [m0, Matrix.mul_zero, zero_add] at p2
  have q1 : E₁ * x = 0 := (smul_eq_zero.1 p1).resolve_left two_ne_zero
  have q2 : E₂ * x = 0 := (smul_eq_zero.1 p2).resolve_left t0
  have q4 : E₄ * x = 0 := by
    have : E₄ * x = E₁ * (E₂ * x) - E₂ * (E₁ * x) := by
      linear_combination (norm := noncomm_ring) -h.E₁E₂ * x
    rw [this, q1, q2, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
  have q3 : E₃ * x = 0 := by
    have : (2 : ℂ) • (E₃ * x) = E₂ * (E₄ * x) - E₄ * (E₂ * x) := by
      rw [two_smul]
      linear_combination (norm := noncomm_ring) -h.E₂E₄ * x
    rw [q2, q4, Matrix.mul_zero, Matrix.mul_zero, sub_zero] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have e := casimir_normSq_top h hC (p := 0) (X := x) (by rw [x1]; simp) q1 q3 q4
  have e' := normSq_star_E₂ h (r := 0) (X := x) (by rw [x2]; simp)
  have z : normSq (0 : Matrix (Fin s) (Fin s) ℂ) = 0 := normSq_eq_zero.2 rfl
  rw [e', x2, q2, z] at e
  rw [hXx]
  refine normSq_eq_zero.1 ?_
  have : 2 * C * normSq x = 0 := by linear_combination e
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

end IsSoFiveFrame
