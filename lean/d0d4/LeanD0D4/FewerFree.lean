/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordChargeBound
import LeanD0D4.FewerStates

/-!
# The charge of the free model (claim 8.4, Lemma 3.1)

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Paper: papers/no-bound-states, Section 3, **Lemma 3.1**, last statement: the zero vectors of the free
model `D_u(1, 1)` on a Cartan subalgebra `𝔱` have the charge `S ≥ dim 𝔱`.

  * `zeroLie`       the bracket of a commutative Lie algebra
  * `free_charge`   the statement for square-integrable zero vectors

## What is assumed

Nothing beyond the statement.

## Differences to the paper

* The bound for smooth functions is in `FewerVacuum.lean`. Here it is extended to the zero vectors
  in the domain of the closed operator, by `CliffordModel.le_charge_of_mem_ker`; the charge is an
  eigenvalue in the weak sense. That there is a zero vector with `S = dim 𝔱` is
  `exists_free_zero_three`, `exists_free_zero_five` there.
* `D_u(0, 1)` in place of `D_u(1, 1)`: for a commutative Lie algebra the operators are equal.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel
open scoped Matrix ContDiff

namespace LeanD0D4

variable {d N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] {Q : Theory d N}

/-- The bracket of a commutative Lie algebra. -/
def zeroLie (𝔱 : Type*) [NormedAddCommGroup 𝔱] [InnerProductSpace ℝ 𝔱] : MetricLie 𝔱 where
  br := 0
  br_self := fun _ => rfl
  inner_br := fun x y z => by simp
  jacobi := fun _ _ _ => by simp

/-- `γ_3 u = δ u` for the unit vector of the theory with five matrices. -/
theorem gam5_mulVec_u5 {ε δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) :
    gam5 ε 2 *ᵥ u5 ε δ = δ • u5 ε δ := by
  have h1 : gam5 ε 2 * gam5 ε 2 = 1 := (isGamma_gam5 hε).mul_self 2
  have h2 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  rw [u5, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h1,
    Matrix.one_mulVec, smul_comm δ,
    smul_add δ, smul_smul δ, h2, one_smul, add_comm]

section lemma31

variable {𝔱 : Type*} [NormedAddCommGroup 𝔱] [InnerProductSpace ℝ 𝔱] [FiniteDimensional ℝ 𝔱]

/-- A bound for the charge number `i` on test functions gives the bound for the zero vectors of the
free model. -/
private theorem le_charge_of_free (hQ : Q.IsGood) {θ : Bos (Fin N) 𝔱 →ₗ[ℝ] S →L[ℂ] S}
    (hθ : IsCliffordRep θ) {c : Fin Q.n → ℝ} {F : States (Bos (Fin d) 𝔱) S} (hF : F ≠ 0)
    (h1 : F ∈ ((Q.D (zeroLie 𝔱) θ 0 1 Q.u).closedOp volume).ker) (h2 : F ∈ Q.charge θ c)
    (i : Fin Q.n) {r K : ℝ} (h : ∀ φ : Bos (Fin d) 𝔱 → S, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      r * ∫ x, ‖φ x‖ ^ 2 ≤ (∫ x, ⟪φ x, rotOp θ (spin (Q.A i)) (spin (Q.B i)) φ x⟫_ℂ).re +
        K * ∫ x, ‖(Q.D (zeroLie 𝔱) θ 0 1 Q.u).apply φ x‖ ^ 2) : r ≤ c i :=
  le_charge_of_mem_ker hθ hQ.norm_E (contDiff_fewV hQ.gamma Q.u).continuous
    (adjoint_spin_skew (hQ.skew_A i)) h h1 (Submodule.mem_iInf _ |>.1 h2 i) hF

/- The two bounds are proved in `FewerVacuum.lean` for the measurable sets of the product `𝔱ᵈ`; the
Borel sets are the same. -/
private theorem free_bound_three {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {θ : Bos (Fin 4) 𝔱 →ₗ[ℝ] S →L[ℂ] S}
    (hθ : IsCliffordRep θ) {φ : Bos (Fin 3) 𝔱 → S} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    [m : MeasurableSpace (Bos (Fin 3) 𝔱)] [hm : BorelSpace (Bos (Fin 3) 𝔱)] :
    Module.finrank ℝ 𝔱 * ∫ x, ‖φ x‖ ^ 2 ≤
      (∫ x, ⟪φ x, rotOp θ (spin (-rotOf (gam3 ε) s3 (T3 ε) (Pi.single 0 1)))
        (spin (-spinRep (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) (Pi.single 0 1)) - T3 ε)) φ x⟫_ℂ).re +
        1 * ∫ x, ‖(fewD (zeroLie 𝔱) θ (gam3 ε) s3 (T3 ε) 0 1 (Pi.single 0 1)).apply φ x‖ ^ 2 := by
  have := FiniteDimensional.completeSpace ℂ S
  let : MeasurableSpace 𝔱 := borel 𝔱
  have : BorelSpace 𝔱 := ⟨rfl⟩
  obtain rfl : m = WithLp.measurableSpace 2 (Fin 3 → 𝔱) :=
    hm.measurable_eq.trans (PiLp.borelSpace 2).measurable_eq.symm
  rw [one_mul]
  exact free_charge_bound_three (C := zeroLie 𝔱) (fun _ _ => rfl) hθ hε 0
    (isGood_theory3 hε).norm_u hφ hc

private theorem half_bound {r a b c : ℝ} (h : 2 * r * a ≤ 2 * b + c) : r * a ≤ b + 1 / 2 * c := by
  linarith

private theorem free_bound_five {ε δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    {θ : Bos (Fin 8) 𝔱 →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {φ : Bos (Fin 5) 𝔱 → S}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    [m : MeasurableSpace (Bos (Fin 5) 𝔱)] [hm : BorelSpace (Bos (Fin 5) 𝔱)] :
    Module.finrank ℝ 𝔱 * ∫ x, ‖φ x‖ ^ 2 ≤ (∫ x, ⟪φ x, rotOp θ (spin (vacRot ε δ))
      (spin (spinRep (gam5 ε) (vacRot ε δ))) φ x⟫_ℂ).re + 1 / 2 *
        ∫ x, ‖(fewD (zeroLie 𝔱) θ (gam5 ε) s5 (T5 ε) 0 1 (u5 ε δ)).apply φ x‖ ^ 2 := by
  have := FiniteDimensional.completeSpace ℂ S
  let : MeasurableSpace 𝔱 := borel 𝔱
  have : BorelSpace 𝔱 := ⟨rfl⟩
  obtain rfl : m = WithLp.measurableSpace 2 (Fin 5 → 𝔱) :=
    hm.measurable_eq.trans (PiLp.borelSpace 2).measurable_eq.symm
  exact half_bound (free_charge_bound_five (C := zeroLie 𝔱) (fun _ _ => rfl) hθ hε hδ 0
    (isGood_theory5 hε hδ).norm_u (gam5_mulVec_u5 hε hδ) hφ hc)

/-- **Lemma 3.1 of the paper, last statement**: the zero vectors of the free model on `𝔱` have
the charge `S ≥ dim 𝔱`. -/
theorem free_charge (hQ : Q.IsOne) {θ : Bos (Fin N) 𝔱 →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ)
    {c : Fin Q.n → ℝ} {F : States (Bos (Fin d) 𝔱) S} (hF : F ≠ 0)
    (h1 : F ∈ ((Q.D (zeroLie 𝔱) θ 0 1 Q.u).closedOp volume).ker) (h2 : F ∈ Q.charge θ c) :
    ∀ i, i.val = 0 → (Module.finrank ℝ 𝔱 : ℝ) ≤ c i := by
  intro i hi
  have hG := hQ.isGood
  cases hQ with
  | three hε =>
    exact le_charge_of_free hG hθ hF h1 h2 i fun φ hφ hc => free_bound_three hε hθ hφ hc
  | five hε hδ =>
    obtain rfl : i = (0 : Fin 2) := Fin.ext hi
    exact le_charge_of_free hG hθ hF h1 h2 (0 : Fin 2) fun φ hφ hc =>
      free_bound_five hε hδ hθ hφ hc

end lemma31

end LeanD0D4
