/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordRotations
import LeanD0D4.Gamma

/-!
# States of the models: rotations, gauge transformations, and the parity

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The spaces of states which are invariant under rotations and gauge transformations, and the parity,
the element `-1` of the spin group, for a model with the fields `F`.

  * `FieldContent.rotSpace`, `FieldContent.gaugeSpace`   the spaces of states in `L²`
  * `FieldContent.parity`                                the rotation by `2π` on the values
  * `FieldContent.isParity_parity`                       it is a parity
  * `FieldContent.rotSpace_le_evenStates`                rotation invariant states are even

Papers: papers/one-bound-state Section 3, papers/bound-states-groups Section 2.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel
open scoped Matrix
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

noncomputable instance (κ U : Type*) [Fintype κ] [NormedAddCommGroup U] :
    MeasurableSpace (Bos κ U) := borel _

instance (κ U : Type*) [Fintype κ] [NormedAddCommGroup U] : BorelSpace (Bos κ U) := ⟨rfl⟩

/-- The spin representation of the generator of the rotations in the plane `(K, M)`. -/
theorem IsGamma.spinRep_single_sub {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ]
    [DecidableEq σ] {γ : κ → Matrix σ σ ℝ} (hγ : IsGamma γ) {K M : κ} (h : K ≠ M) :
    spinRep γ (Matrix.single K M 1 - Matrix.single M K 1) = (1 / 2 : ℝ) • (γ K * γ M) := by
  have h1 (K M : κ) : ∑ i, ∑ j, (Matrix.single K M (1 : ℝ) : Matrix κ κ ℝ) i j • (γ i * γ j) =
      γ K * γ M := by
    rw [sum_eq_single K (fun i _ hi => sum_eq_zero fun j _ => ?_) (by simp),
      sum_eq_single M (fun j _ hj => ?_) (by simp)]
    · simp
    · simp [hj.symm]
    · simp [hi.symm]
  rw [spinRep]
  simp only [Matrix.sub_apply, sub_smul, sum_sub_distrib, h1]
  rw [hγ.mul_comm_of_ne h.symm]
  module

namespace FieldContent

variable {U Z Θ S : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z]
  [BorelSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  {κ σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ]

/-- The parity: the rotation by `2π` with the generator `R` on the fermions, that is, the element
`-1` of the spin group, on the values of the states. -/
noncomputable def parity (F : FieldContent κ σ U Z Θ) (θ : Θ →ₗ[ℝ] S →L[ℂ] S)
    (γ : κ → Matrix σ σ ℝ) (R : Matrix κ κ ℝ) : S →L[ℂ] S :=
  NormedSpace.exp (Real.pi • cliffordBilin θ (F.onFer (spin (spinRep γ R))))

/-- The states on which `J(R)` has the value `s`. -/
noncomputable def rotSpace (F : FieldContent κ σ U Z Θ) (θ : Θ →ₗ[ℝ] S →L[ℂ] S)
    (γ : κ → Matrix σ σ ℝ) (R : Matrix κ κ ℝ) (s : ℝ) : Submodule ℂ (States Z S) :=
  chargeSpace θ (F.onBos (spin R)) (F.onFer (spin (spinRep γ R))) s

/-- The gauge-invariant states: `G(u) ψ = 0` for all `u` in the set `T` of generators. -/
noncomputable def gaugeSpace (F : FieldContent κ σ U Z Θ) (C : SkewBracket U)
    (θ : Θ →ₗ[ℝ] S →L[ℂ] S) (T : Set U) : Submodule ℂ (States Z S) :=
  ⨅ u ∈ T, chargeSpace θ (F.onBos (C.adAll u)) (F.onFer (C.adAll u)) 0

variable (F : FieldContent κ σ U Z Θ) {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {γ : κ → Matrix σ σ ℝ}

omit [MeasurableSpace Z] [BorelSpace Z] in
theorem adjoint_onFer_spinRep (hγ : IsGamma γ) {R : Matrix κ κ ℝ} (hR : Rᵀ = -R) :
    adjoint (F.onFer (spin (spinRep γ R))) = -F.onFer (spin (spinRep γ R)) := by
  rw [adjoint_onFer, adjoint_spin, hγ.transpose_spinRep, hR, spinRep_neg, spin_neg, onFer_neg]

omit [MeasurableSpace Z] [BorelSpace Z] [DecidableEq κ] [DecidableEq σ] in
theorem adjoint_onBos_spin {R : Matrix κ κ ℝ} (hR : Rᵀ = -R) :
    adjoint (F.onBos (spin R)) = -F.onBos (spin R) := by
  rw [adjoint_onBos, adjoint_spin, hR, spin_neg]
  ext1 z
  simp

omit [MeasurableSpace Z] [BorelSpace Z] in
/-- **`-1` of the spin group is a parity**, if the number of the fermions is divisible by 4 and the
rotation in the plane `(K, M)` maps the fermions of the model to themselves. -/
theorem isParity_parity (hθ : IsCliffordRep θ) (hγ : IsGamma γ) {K M : κ} (hKM : K ≠ M)
    (hF : ∀ ψ, spin (γ K * γ M) (F.fer ψ) ∈ Set.range F.fer) (h4 : 4 ∣ Module.finrank ℝ Θ) :
    IsParity θ (F.parity θ γ (Matrix.single K M 1 - Matrix.single M K 1)) := by
  refine isParity_exp hθ (F.adjoint_onFer_spinRep hγ (by simp)) (fun ψ => ?_) h4
  have h1 : (γ K * γ M) * (γ K * γ M) = -1 := by
    rw [mul_assoc, ← mul_assoc (γ M), hγ.mul_comm_of_ne hKM.symm, neg_mul, mul_neg, mul_assoc,
      hγ.mul_self, mul_one, hγ.mul_self]
  rw [hγ.spinRep_single_sub hKM, spin_smul, onFer_smul]
  simp only [_root_.smul_apply, map_smul]
  have h2 : F.onFer (spin (γ K * γ M)) (F.onFer (spin (γ K * γ M)) ψ) = -ψ := by
    rw [onFer_apply, onFer_apply, F.fer_toFer (hF ψ)]
    have h3 := congr($(spin_comp (U := U) (γ K * γ M) (γ K * γ M)) (F.fer ψ))
    rw [ContinuousLinearMap.comp_apply, h1, spin_neg, spin_one] at h3
    rw [h3]
    exact (map_neg _ _).trans (congrArg _ (F.toFer_fer ψ))
  rw [h2]
  module

/-- States that are invariant under the rotations of a plane are even, if the plane is mapped to
itself on the bosons `Z` of the model. -/
theorem rotSpace_le_evenStates (hθ : IsCliffordRep θ) (hγ : IsGamma γ) {K M : κ}
    (h : F.onBos (spin (Matrix.single K M 1 - Matrix.single M K 1)) *
      F.onBos (spin (Matrix.single K M 1 - Matrix.single M K 1)) *
        F.onBos (spin (Matrix.single K M 1 - Matrix.single M K 1)) =
          -F.onBos (spin (Matrix.single K M 1 - Matrix.single M K 1))) :
    F.rotSpace θ γ (Matrix.single K M 1 - Matrix.single M K 1) 0 ≤
      evenStates (F.parity θ γ (Matrix.single K M 1 - Matrix.single M K 1)) :=
  chargeSpace_le_evenStates hθ (F.adjoint_onBos_spin (by simp)) h
    (F.adjoint_onFer_spinRep hγ (by simp))

end FieldContent

end LeanD0D4
