/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.CliffordVacuum
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Clifford representations of an orthogonal sum

A Clifford representation `θ` of an orthogonal sum `Θ₁ ⊕ Θ₂` restricts to Clifford representations
of `Θ₁` and `Θ₂` on the same space, which anticommute with each other. For complex structures of the
two summands there is a common vacuum.

* `WithLp.inlIsometry`, `WithLp.inrIsometry`: the isometric inclusions of the summands.
* `IsCliffordRep.inl`, `IsCliffordRep.inr`: the two restrictions are Clifford representations.
* `IsCliffordRep.anticomm_inl_inr`: they anticommute.
* `IsCliffordRep.exists_vacuum_prod`: a common vacuum exists.
-/

open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

section inclusions

variable (𝕜 E F : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The isometric inclusion `v ↦ (v, 0)` into the orthogonal sum. -/
noncomputable def WithLp.inlIsometry : E →ₗᵢ[𝕜] WithLp 2 (E × F) where
  toLinearMap := (WithLp.linearEquiv 2 𝕜 (E × F)).symm.toLinearMap ∘ₗ LinearMap.inl 𝕜 E F
  norm_map' v := congrArg NNReal.toReal (WithLp.nnNorm_toLp_inl 2 E F v)

/-- The isometric inclusion `w ↦ (0, w)` into the orthogonal sum. -/
noncomputable def WithLp.inrIsometry : F →ₗᵢ[𝕜] WithLp 2 (E × F) where
  toLinearMap := (WithLp.linearEquiv 2 𝕜 (E × F)).symm.toLinearMap ∘ₗ LinearMap.inr 𝕜 E F
  norm_map' w := congrArg NNReal.toReal (WithLp.nnNorm_toLp_inr 2 E F w)

variable {𝕜 E F}

@[simp]
theorem WithLp.inlIsometry_apply (v : E) :
    WithLp.inlIsometry 𝕜 E F v = WithLp.toLp 2 (v, 0) := rfl

@[simp]
theorem WithLp.inrIsometry_apply (w : F) :
    WithLp.inrIsometry 𝕜 E F w = WithLp.toLp 2 (0, w) := rfl

end inclusions

namespace IsCliffordRep

variable {Θ₁ Θ₂ S : Type*} [NormedAddCommGroup Θ₁] [InnerProductSpace ℝ Θ₁]
  [NormedAddCommGroup Θ₂] [InnerProductSpace ℝ Θ₂]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] {θ : WithLp 2 (Θ₁ × Θ₂) →ₗ[ℝ] S →L[ℂ] S}

/-- The restriction to the first summand. -/
theorem inl (hθ : IsCliffordRep θ) :
    IsCliffordRep (θ ∘ₗ (WithLp.inlIsometry ℝ Θ₁ Θ₂).toLinearMap) :=
  hθ.comp_isometry _

/-- The restriction to the second summand. -/
theorem inr (hθ : IsCliffordRep θ) :
    IsCliffordRep (θ ∘ₗ (WithLp.inrIsometry ℝ Θ₁ Θ₂).toLinearMap) :=
  hθ.comp_isometry _

/-- The operators of the two summands anticommute. -/
theorem anticomm_inl_inr (hθ : IsCliffordRep θ) (v : Θ₁) (w : Θ₂) (x : S) :
    θ (WithLp.toLp 2 (v, 0)) (θ (WithLp.toLp 2 (0, w)) x) =
      -θ (WithLp.toLp 2 (0, w)) (θ (WithLp.toLp 2 (v, 0)) x) := by
  have h := hθ.anticomm_apply (WithLp.toLp 2 (v, 0)) (WithLp.toLp 2 (0, w)) x
  have h0 : ⟪(WithLp.toLp 2 (v, 0) : WithLp 2 (Θ₁ × Θ₂)), WithLp.toLp 2 (0, w)⟫_ℝ = 0 := by
    simp [WithLp.prod_inner_apply]
  rw [h0, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **A common vacuum** for complex structures `J₁`, `J₂` of the two summands. -/
theorem exists_vacuum_prod [FiniteDimensional ℝ Θ₁] [FiniteDimensional ℝ Θ₂] [Nontrivial S]
    (hθ : IsCliffordRep θ) {J₁ : Θ₁ →L[ℝ] Θ₁} (hJ₁ : adjoint J₁ = -J₁)
    (hJJ₁ : ∀ v, J₁ (J₁ v) = -v) {J₂ : Θ₂ →L[ℝ] Θ₂} (hJ₂ : adjoint J₂ = -J₂)
    (hJJ₂ : ∀ w, J₂ (J₂ w) = -w) :
    ∃ ψ : S, ψ ≠ 0 ∧
      (∀ v, θ (WithLp.toLp 2 (v, 0)) ψ = -(Complex.I • θ (WithLp.toLp 2 (J₁ v, 0)) ψ)) ∧
      ∀ w, θ (WithLp.toLp 2 (0, w)) ψ = -(Complex.I • θ (WithLp.toLp 2 (0, J₂ w)) ψ) := by
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ Θ₁ Θ₂
  set J : WithLp 2 (Θ₁ × Θ₂) →L[ℝ] WithLp 2 (Θ₁ × Θ₂) :=
    e.symm.toContinuousLinearMap ∘L (J₁.prodMap J₂) ∘L e.toContinuousLinearMap
  have hJ (x : WithLp 2 (Θ₁ × Θ₂)) : J x = WithLp.toLp 2 (J₁ x.fst, J₂ x.snd) := rfl
  have h1 : adjoint J = -J := by
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left, hJ, hJ,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪x.fst, J₁ y.fst⟫_ℝ + ⟪x.snd, J₂ y.snd⟫_ℝ = -(⟪J₁ x.fst, y.fst⟫_ℝ + ⟪J₂ x.snd, y.snd⟫_ℝ)
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left J₂,
      hJ₁, hJ₂, neg_apply, neg_apply, inner_neg_left, inner_neg_left, neg_add]
  have h2 (x : WithLp 2 (Θ₁ × Θ₂)) : J (J x) = -x := by
    rw [hJ, hJ]
    change WithLp.toLp 2 (J₁ (J₁ x.fst), J₂ (J₂ x.snd)) = _
    rw [hJJ₁, hJJ₂]
    rfl
  obtain ⟨ψ, h0, hψ⟩ := hθ.exists_vacuum h1 h2
  refine ⟨ψ, h0, fun v => ?_, fun w => ?_⟩
  · have h3 := hψ (WithLp.toLp 2 (v, 0))
    rw [hJ] at h3
    simpa using h3
  · have h3 := hψ (WithLp.toLp 2 (0, w))
    rw [hJ] at h3
    simpa using h3

end IsCliffordRep

/-- For `ℂ ⊕ ℂ` and the multiplication by `i` in both summands. -/
example {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [Nontrivial S]
    {θ : WithLp 2 (ℂ × ℂ) →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) : ∃ ψ : S, ψ ≠ 0 ∧
      (∀ v, θ (WithLp.toLp 2 (v, 0)) ψ =
        -(Complex.I • θ (WithLp.toLp 2 (Complex.I * v, 0)) ψ)) ∧
      ∀ w, θ (WithLp.toLp 2 (0, w)) ψ =
        -(Complex.I • θ (WithLp.toLp 2 (0, Complex.I * w)) ψ) := by
  obtain ⟨J, hJ⟩ : ∃ J : ℂ →L[ℝ] ℂ, ∀ v, J v = Complex.I * v :=
    ⟨Complex.I • ContinuousLinearMap.id ℝ ℂ, fun _ => rfl⟩
  have h1 : adjoint J = -J := by
    refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, hJ, hJ]
    simp [Complex.inner]
    ring
  have h2 (v : ℂ) : J (J v) = -v := by
    rw [hJ, hJ, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  obtain ⟨ψ, h0, h3, h4⟩ := hθ.exists_vacuum_prod h1 h2 h1 h2
  simp only [hJ] at h3 h4
  exact ⟨ψ, h0, h3, h4⟩
