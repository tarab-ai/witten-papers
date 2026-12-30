/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.SkewTrace
import LeanD0D4.Graded
import LeanD0D4.Singlets

/-!
# Gauge invariant functions in models with two kinds of fields

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

  * `FieldContent.exists_structure`          a complex structure with an invariant vacuum
  * `FieldContent.exists_radial`             radial functions with values in one line
  * `FieldContent.exists_invariant`          the general theorem
  * `Grading.spin_mem`, `Grading.adAll_mem`  maps of the fermions of the model
  * `Grading.Adapted.exists_invariant`       a smooth gauge invariant function with compact support
                                             which is not `0`

It follows that the hypothesis "on gauge invariants" of the theorems on these models is not empty.

Papers: papers/one-bound-state Section 2, papers/domain-wall Section 2.
-/

open Finset InnerProductSpace
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

section general

variable {κ σ U Z Θ S : Type*} [Fintype κ] [Fintype σ] [DecidableEq σ] [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {F : FieldContent κ σ U Z Θ} {θ : Θ →ₗ[ℝ] S →L[ℂ] S}

theorem FieldContent.onFer_onFer {B : Bos σ U →L[ℝ] Bos σ U}
    (hB : ∀ ψ, B (F.fer ψ) ∈ Set.range F.fer) (A : Bos σ U →L[ℝ] Bos σ U) :
    F.onFer A ∘L F.onFer B = F.onFer (A ∘L B) := by
  ext1 ψ
  rw [ContinuousLinearMap.comp_apply, FieldContent.onFer_apply, FieldContent.onFer_apply,
    F.fer_toFer (hB ψ)]
  rfl

theorem FieldContent.onFer_sq {M : Matrix σ σ ℝ} (hM : M * M = -1)
    (m : ∀ ψ, spin M (F.fer ψ) ∈ Set.range F.fer) :
    F.onFer (spin M) ∘L F.onFer (spin M) = -ContinuousLinearMap.id ℝ Θ := by
  rw [FieldContent.onFer_onFer m, spin_comp, hM, spin_neg, spin_one, FieldContent.onFer_neg]
  ext1 ψ
  exact congrArg Neg.neg (F.toFer_fer ψ)

/-- The trace which gives the charge of a vacuum is `0`. -/
theorem FieldContent.trace_onFer_eq_zero {C : SkewBracket U} {M₁ M₂ : Matrix σ σ ℝ}
    (h2 : M₂ * M₂ = -1) (h12 : M₂ * M₁ = -(M₁ * M₂))
    (m1 : ∀ ψ, spin M₁ (F.fer ψ) ∈ Set.range F.fer) (m2 : ∀ ψ, spin M₂ (F.fer ψ) ∈ Set.range F.fer)
    {u : U} (mu : ∀ ψ, C.adAll u (F.fer ψ) ∈ Set.range F.fer) :
    LinearMap.trace ℝ Θ (F.onFer (spin M₁) ∘L F.onFer (C.adAll u)).toLinearMap = 0 := by
  refine LinearMap.trace_comp_eq_zero_of_anticomm (A := (F.onFer (C.adAll u)).toLinearMap)
    (B := (F.onFer (spin M₂)).toLinearMap) (J := (F.onFer (spin M₁)).toLinearMap) ?_ ?_ ?_
  · exact congrArg ContinuousLinearMap.toLinearMap (FieldContent.onFer_sq h2 m2)
  · have h : F.onFer (spin M₂) ∘L F.onFer (spin M₁) =
        -(F.onFer (spin M₁) ∘L F.onFer (spin M₂)) := by
      rw [FieldContent.onFer_onFer m1, FieldContent.onFer_onFer m2, spin_comp, spin_comp, h12,
        spin_neg, FieldContent.onFer_neg]
    exact congrArg ContinuousLinearMap.toLinearMap h
  · have h : F.onFer (spin M₂) ∘L F.onFer (C.adAll u) =
        F.onFer (C.adAll u) ∘L F.onFer (spin M₂) := by
      rw [FieldContent.onFer_onFer mu, FieldContent.onFer_onFer m2, SkewBracket.adAll_comp_spin]
    exact congrArg ContinuousLinearMap.toLinearMap h

/-- A complex structure `J` of the fermions that commutes with the gauge transformations `A` of a
set `s`, with `tr(J A) = 0`: the vacuum of `J` is invariant. -/
theorem FieldContent.exists_structure (F : FieldContent κ σ U Z Θ) {C : SkewBracket U}
    {M₁ M₂ : Matrix σ σ ℝ} (hs : M₁ᵀ = -M₁) (h1 : M₁ * M₁ = -1)
    (h2 : M₂ * M₂ = -1) (h12 : M₂ * M₁ = -(M₁ * M₂))
    (m1 : ∀ ψ, spin M₁ (F.fer ψ) ∈ Set.range F.fer) (m2 : ∀ ψ, spin M₂ (F.fer ψ) ∈ Set.range F.fer)
    {s : Set U} (mu : ∀ u ∈ s, ∀ ψ, C.adAll u (F.fer ψ) ∈ Set.range F.fer) :
    ∃ J : Θ →L[ℝ] Θ, adjoint J = -J ∧ (∀ ψ, J (J ψ) = -ψ) ∧ ∀ u ∈ s,
      J ∘L F.onFer (C.adAll u) = F.onFer (C.adAll u) ∘L J ∧
        LinearMap.trace ℝ Θ (J ∘L F.onFer (C.adAll u)).toLinearMap = 0 := by
  refine ⟨F.onFer (spin M₁), ?_, fun ψ => congrArg (fun A : Θ →L[ℝ] Θ => A ψ)
    (FieldContent.onFer_sq h1 m1), fun u hu => ⟨?_,
      FieldContent.trace_onFer_eq_zero h2 h12 m1 m2 (mu u hu)⟩⟩
  · rw [FieldContent.adjoint_onFer, adjoint_spin, hs, spin_neg, FieldContent.onFer_neg]
  · rw [FieldContent.onFer_onFer (mu u hu), FieldContent.onFer_onFer m1,
      SkewBracket.adAll_comp_spin]

theorem FieldContent.adjoint_onFer_adAll (F : FieldContent κ σ U Z Θ) (C : SkewBracket U) (u : U) :
    adjoint (F.onFer (C.adAll u)) = -F.onFer (C.adAll u) := by
  rw [FieldContent.adjoint_onFer, SkewBracket.adjoint_adAll, FieldContent.onFer_neg]

/-- A vector which is invariant under the gauge transformations of a set `s`. -/
theorem FieldContent.exists_invariant_vector [Nontrivial S] {C : SkewBracket U}
    (hθ : IsCliffordRep θ) {M₁ M₂ : Matrix σ σ ℝ} (hs : M₁ᵀ = -M₁) (h1 : M₁ * M₁ = -1)
    (h2 : M₂ * M₂ = -1) (h12 : M₂ * M₁ = -(M₁ * M₂))
    (m1 : ∀ ψ, spin M₁ (F.fer ψ) ∈ Set.range F.fer) (m2 : ∀ ψ, spin M₂ (F.fer ψ) ∈ Set.range F.fer)
    {s : Set U} (mu : ∀ u ∈ s, ∀ ψ, C.adAll u (F.fer ψ) ∈ Set.range F.fer) :
    ∃ v : S, v ≠ 0 ∧ ∀ u ∈ s, cliffordBilin θ (F.onFer (C.adAll u)) v = 0 := by
  obtain ⟨J, hJ, hJJ, h⟩ := F.exists_structure hs h1 h2 h12 m1 m2 mu
  obtain ⟨v, hv0, hv⟩ := hθ.exists_vacuum hJ hJJ
  refine ⟨v, hv0, fun u hu => ?_⟩
  rw [hθ.cliffordBilin_vacuum hJ (F.adjoint_onFer_adAll C u) (h u hu).1 hv, (h u hu).2]
  simp

/-- A vector `v ≠ 0` gives a smooth function `φ` with compact support, not `0`, with values in the
line of `v`. It is invariant under every gauge transformation whose fermionic part annihilates `v`,
since `φ` depends on the bosons only by their norm. -/
theorem FieldContent.exists_radial (F : FieldContent κ σ U Z Θ) (C : SkewBracket U)
    (θ : Θ →ₗ[ℝ] S →L[ℂ] S) {v : S} (hv0 : v ≠ 0) :
    ∃ φ : Z → S, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ ≠ 0 ∧ (∀ z, ∃ c : ℝ, φ z = c • v) ∧
      ∀ u, cliffordBilin θ (F.onFer (C.adAll u)) v = 0 → ∀ z, F.G C θ u φ z = 0 := by
  obtain ⟨χ, _, hχ, hc, _, hχ1, _, _, hrad⟩ := exists_radial_cutoff_seq Z
  refine ⟨fun z => χ 0 z • v, (hχ 0).smul contDiff_const, (hc 0).smul_right, fun h => ?_,
    fun z => ⟨_, rfl⟩, fun u hA z => ?_⟩
  · have h2 := congrFun h 0
    simp [hχ1 0 0, hv0] at h2
  · have h2 : rotOp θ (F.onBos (C.adAll u)) (F.onFer (C.adAll u)) (fun _ : Z => v) z = 0 := by
      simp [rotOp, hA]
    have h3 : adjoint (F.onBos (C.adAll u)) = -F.onBos (C.adAll u) := by
      rw [FieldContent.adjoint_onBos, SkewBracket.adjoint_adAll]
      ext1 z
      simp
    rw [FieldContent.G, rotOp_fun_smul ((hχ 0).differentiable (by simp) z)
      (differentiableAt_const _) (hrad 0 z _ h3), h2, smul_zero]

/-- **Gauge invariant functions exist**: if two anticommuting complex structures `M₁`, `M₂` of the
spinors and the gauge transformations of a set `s` map the fermions to fermions, then there is a
smooth function with compact support, not `0`, which is invariant under the gauge transformations
of `s`. -/
theorem FieldContent.exists_invariant [Nontrivial S] {C : SkewBracket U}
    (hθ : IsCliffordRep θ) {M₁ M₂ : Matrix σ σ ℝ} (hs : M₁ᵀ = -M₁) (h1 : M₁ * M₁ = -1)
    (h2 : M₂ * M₂ = -1) (h12 : M₂ * M₁ = -(M₁ * M₂))
    (m1 : ∀ ψ, spin M₁ (F.fer ψ) ∈ Set.range F.fer) (m2 : ∀ ψ, spin M₂ (F.fer ψ) ∈ Set.range F.fer)
    {s : Set U} (mu : ∀ u ∈ s, ∀ ψ, C.adAll u (F.fer ψ) ∈ Set.range F.fer) :
    ∃ φ : Z → S, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ ≠ 0 ∧
      ∀ u ∈ s, ∀ z, F.G C θ u φ z = 0 := by
  obtain ⟨v, hv0, hA⟩ := FieldContent.exists_invariant_vector hθ hs h1 h2 h12 m1 m2 mu
  obtain ⟨φ, hφ, hc, h0, _, h⟩ := F.exists_radial C θ hv0
  exact ⟨φ, hφ, hc, h0, fun u hu => h u (hA u hu)⟩

end general

theorem sum_mulVec_comm {σ V : Type*} [Fintype σ] [AddCommGroup V] [Module ℝ V]
    {P M : Matrix σ σ ℝ} (hP : P * M = M * P) (x : σ → V) (α : σ) :
    ∑ β, P α β • ∑ δ, M β δ • x δ = ∑ β, M α β • ∑ δ, P β δ • x δ := by
  have h (P Q : Matrix σ σ ℝ) : ∑ β, P α β • ∑ δ, Q β δ • x δ = ∑ δ, (P * Q) α δ • x δ := by
    simp only [smul_sum, Matrix.mul_apply, sum_smul, smul_smul]
    exact sum_comm
  rw [h, h, hP]

namespace Grading

variable {κ σ 𝔤 W : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
variable [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {G : Grading κ σ W} {C : ColourData 𝔤 W} {γ : κ → Matrix σ σ ℝ}

/-- A matrix that commutes with `Pf` and `Js` maps the fermions to fermions. -/
theorem spin_mem {M : Matrix σ σ ℝ} (h1 : G.Pf * M = M * G.Pf) (h2 : G.Js * M = M * G.Js)
    {ψ : Bos σ (WithLp 2 (𝔤 × W))} (hψ : ψ ∈ G.ferSub 𝔤) : spin M ψ ∈ G.ferSub 𝔤 := by
  have e1 (β : σ) : (spin M ψ β).fst = ∑ δ, M β δ • (ψ δ).fst := by simp [fst_sum]
  have e2 (β : σ) : (spin M ψ β).snd = ∑ δ, M β δ • (ψ δ).snd := by simp [snd_sum]
  refine ⟨fun α => ?_, fun α => ?_, fun α => ?_⟩
  · simp only [e1]
    rw [sum_mulVec_comm h1]
    simp only [hψ.1]
  · simp only [e2]
    rw [sum_mulVec_comm h1]
    simp only [hψ.2.1, smul_zero, sum_const_zero]
  · simp only [e2, map_sum, map_smul]
    rw [sum_mulVec_comm h2 fun δ => G.q (ψ δ).snd]
    simp only [hψ.2.2]

/-- A gauge transformation maps the fermions to fermions. -/
theorem Adapted.adAll_mem (hG : G.Adapted C γ) (T : 𝔤) {ψ : Bos σ (WithLp 2 (𝔤 × W))}
    (hψ : ψ ∈ G.ferSub 𝔤) : C.tot.adAll (WithLp.toLp 2 (T, 0)) ψ ∈ G.ferSub 𝔤 := by
  have e1 (β : σ) : (C.tot.adAll (WithLp.toLp 2 (T, 0)) ψ β).fst = C.br T (ψ β).fst := by
    have h : C.mom 0 (ψ β).snd = 0 := by simpa using C.mom_smul_left 0 0 (ψ β).snd
    simp [h]
  have e2 (β : σ) : (C.tot.adAll (WithLp.toLp 2 (T, 0)) ψ β).snd = C.act T (ψ β).snd := by
    simp
  refine ⟨fun α => ?_, fun α => ?_, fun α => ?_⟩
  · simp only [e1, ← map_smul, ← map_sum, hψ.1]
  · simp only [e2, ← map_smul, ← map_sum, hψ.2.1, map_zero]
  · simp only [e2, hG.q_act, hG.j_act, ← map_smul (C.act T), ← map_sum (C.act T), hψ.2.2]

/-- **Gauge invariant functions exist** in every model with two kinds of fields for which there are
two anticommuting complex structures `M₁`, `M₂` of the spinors which commute with `Pf` and `Js`: a
smooth function with compact support which is not `0`. -/
theorem Adapted.exists_invariant (hG : G.Adapted C γ) {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [Nontrivial S] {θ : G.ferSub 𝔤 →ₗ[ℝ] S →L[ℂ] S}
    (hθ : IsCliffordRep θ) {M₁ M₂ : Matrix σ σ ℝ} (hs : M₁ᵀ = -M₁) (h1 : M₁ * M₁ = -1)
    (h2 : M₂ * M₂ = -1) (h12 : M₂ * M₁ = -(M₁ * M₂)) (hP1 : G.Pf * M₁ = M₁ * G.Pf)
    (hP2 : G.Pf * M₂ = M₂ * G.Pf) (hJ1 : G.Js * M₁ = M₁ * G.Js) (hJ2 : G.Js * M₂ = M₂ * G.Js) :
    ∃ φ : G.bosSub 𝔤 → S, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ ≠ 0 ∧
      ∀ T z, (G.content 𝔤).G C.tot θ (WithLp.toLp 2 (T, 0)) φ z = 0 := by
  obtain ⟨φ, hφ, hc, h0, h⟩ := FieldContent.exists_invariant
    (F := G.content 𝔤) (C := C.tot) hθ hs h1 h2 h12
    (fun ψ => mem_range_fer.2 (spin_mem hP1 hJ1 ψ.2))
    (fun ψ => mem_range_fer.2 (spin_mem hP2 hJ2 ψ.2))
    (s := Set.range fun T => WithLp.toLp 2 (T, 0)) (by
      rintro _ ⟨T, rfl⟩ ψ
      exact mem_range_fer.2 (hG.adAll_mem T ψ.2))
  exact ⟨φ, hφ, hc, h0, fun T z => h _ ⟨T, rfl⟩ z⟩

end Grading

end LeanD0D4
