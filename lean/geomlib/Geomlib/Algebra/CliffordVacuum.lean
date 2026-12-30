/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.CliffordRep

/-!
# The vacuum of a complex structure in a Clifford representation

Let `θ` be a Clifford representation of a Euclidean space `Θ` on `S`, and `J` an orthogonal complex
structure of `Θ`. The operators `θ(v) + i θ(J v)` anticommute with each other. So there is a vector
`ψ ≠ 0` in `S` which all of them annihilate, a *vacuum* for `J`. The operator of a skew map that
commutes with `J`, a unitary transformation of `(Θ, J)`, acts on it by a number.

* `IsCliffordRep.annihilator_anticomm`: the operators `θ(v) + i θ(J v)` anticommute.
* `IsCliffordRep.exists_vacuum`: a vacuum exists.
* `IsCliffordRep.cliffordBilin_vacuum`: the number is `-i tr(J A) / 2`.
-/

open Finset
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

variable {Θ S : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {J : Θ →L[ℝ] Θ}

/-- The operators `θ(v) + i θ(J v)` anticommute. -/
theorem IsCliffordRep.annihilator_anticomm (hθ : IsCliffordRep θ) (hJ : adjoint J = -J)
    (hJJ : ∀ v, J (J v) = -v) (v w : Θ) (x : S) :
    (θ v + Complex.I • θ (J v)) ((θ w + Complex.I • θ (J w)) x) =
      -(θ w + Complex.I • θ (J w)) ((θ v + Complex.I • θ (J v)) x) := by
  have h1 (v w : Θ) : ⟪J v, w⟫_ℝ = -⟪v, J w⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hJ, neg_apply, inner_neg_right]
  have h2 := hθ.anticomm_apply v w x
  have h3 := hθ.anticomm_apply v (J w) x
  have h4 := hθ.anticomm_apply (J v) w x
  have h5 := hθ.anticomm_apply (J v) (J w) x
  rw [h1, hJJ, inner_neg_right, neg_neg] at h5
  rw [h1] at h4
  simp only [add_apply, smul_apply, map_add, map_smul, smul_add, smul_smul, Complex.I_mul_I]
  simp only [← Complex.coe_smul, Complex.ofReal_neg] at h2 h3 h4 h5
  linear_combination (norm := module) h2 + Complex.I • h3 + Complex.I • h4 - h5

/-- **A vacuum**: for an orthogonal complex structure `J` there is a vector `ψ ≠ 0` with
`θ(v) ψ = -i θ(J v) ψ` for all `v`. -/
theorem IsCliffordRep.exists_vacuum [Nontrivial S] (hθ : IsCliffordRep θ) (hJ : adjoint J = -J)
    (hJJ : ∀ v, J (J v) = -v) : ∃ ψ : S, ψ ≠ 0 ∧ ∀ v, θ v ψ = -(Complex.I • θ (J v) ψ) := by
  classical
  set b := stdOrthonormalBasis ℝ Θ
  have h1 (s : Finset (Fin (Module.finrank ℝ Θ))) :
      ∃ ψ : S, ψ ≠ 0 ∧ ∀ i ∈ s, (θ (b i) + Complex.I • θ (J (b i))) ψ = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨ψ, hψ⟩ := exists_ne (0 : S)
      exact ⟨ψ, hψ, by simp⟩
    | insert j s _ ih =>
      obtain ⟨ψ, hψ, h⟩ := ih
      by_cases h0 : (θ (b j) + Complex.I • θ (J (b j))) ψ = 0
      · exact ⟨ψ, hψ, fun i hi => (mem_insert.1 hi).elim (fun h' => h' ▸ h0) (h i)⟩
      · refine ⟨_, h0, fun i hi => ?_⟩
        rcases mem_insert.1 hi with rfl | hi
        · have h2 := hθ.annihilator_anticomm hJ hJJ (b i) (b i) ψ
          have h3 : (2 : ℂ) • (θ (b i) + Complex.I • θ (J (b i)))
              ((θ (b i) + Complex.I • θ (J (b i))) ψ) = 0 := by
            rw [two_smul]
            nth_rewrite 1 [h2]
            exact neg_add_cancel _
          exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
        · rw [hθ.annihilator_anticomm hJ hJJ, h i hi, map_zero, neg_zero]
  obtain ⟨ψ, hψ, h⟩ := h1 univ
  refine ⟨ψ, hψ, fun v => ?_⟩
  have h2 : (θ v + Complex.I • θ (J v)) ψ = 0 := by
    have h3 : (θ v + Complex.I • θ (J v)) ψ =
        ∑ i, b.repr v i • (θ (b i) + Complex.I • θ (J (b i))) ψ := by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, add_apply, smul_apply, _root_.sum_apply, smul_add,
        sum_add_distrib, smul_sum, smul_comm Complex.I]
    rw [h3]
    exact sum_eq_zero fun i _ => by rw [h i (mem_univ i), smul_zero]
  exact eq_neg_of_add_eq_zero_left h2

/-- On a vacuum `ψ` for `J` a skew map `A` that commutes with `J` acts by a number. -/
theorem IsCliffordRep.cliffordBilin_vacuum (hθ : IsCliffordRep θ) (hJ : adjoint J = -J)
    {A : Θ →L[ℝ] Θ} (hA : adjoint A = -A) (hAJ : J ∘L A = A ∘L J) {ψ : S}
    (hψ : ∀ v, θ v ψ = -(Complex.I • θ (J v) ψ)) :
    cliffordBilin θ A ψ =
      -(Complex.I • (LinearMap.trace ℝ Θ (J ∘L A).toLinearMap / 2) • ψ) := by
  have h1 : cliffordBilin θ A ψ = -(Complex.I • cliffordBilin θ (J ∘L A) ψ) := by
    rw [cliffordBilin_apply θ A (stdOrthonormalBasis ℝ Θ),
      cliffordBilin_apply θ (J ∘L A) (stdOrthonormalBasis ℝ Θ), smul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hψ, map_neg, map_smul]
    rfl
  have h2 : adjoint (J ∘L A) = J ∘L A := by
    rw [ContinuousLinearMap.adjoint_comp, hJ, hA, hAJ]
    ext x
    simp
  rw [h1, hθ.cliffordBilin_of_symm h2]
  rfl

/-! ### Examples -/

/-- The operator of the complex structure itself: on a vacuum it is `i dim Θ / 2`. -/
example [Nontrivial S] (hθ : IsCliffordRep θ) (hJ : adjoint J = -J) (hJJ : ∀ v, J (J v) = -v) :
    ∃ ψ : S, ψ ≠ 0 ∧
      cliffordBilin θ J ψ = (Complex.I * ((Module.finrank ℝ Θ : ℝ) / 2 : ℝ)) • ψ := by
  obtain ⟨ψ, hψ, h⟩ := hθ.exists_vacuum hJ hJJ
  refine ⟨ψ, hψ, ?_⟩
  have h1 : (J ∘L J).toLinearMap = -LinearMap.id := LinearMap.ext hJJ
  rw [hθ.cliffordBilin_vacuum hJ hJ rfl h, h1, map_neg, LinearMap.trace_id, mul_smul,
    Complex.coe_smul, neg_div, neg_smul, smul_neg, neg_neg]

/-- The hypotheses hold for the plane `ℂ` with the multiplication by `i`. -/
example : ∃ J : ℂ →L[ℝ] ℂ, adjoint J = -J ∧ ∀ v, J (J v) = -v := by
  refine ⟨Complex.I • ContinuousLinearMap.id ℝ ℂ, ?_, fun v => ?_⟩
  · refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [Complex.inner]
    ring
  · simp [← mul_assoc]
