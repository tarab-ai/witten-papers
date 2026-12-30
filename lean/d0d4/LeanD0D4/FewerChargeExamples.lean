/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.FewerChargeBound

/-!
# Examples for the charge of the zero vectors

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

  * `isVacuum_su2`, `centralizerDim_su2`   the vacuum `q_c = 2 e_c` of `su(2)` has `dim 𝔤^e = 1`
  * `centralizerDim_zero`, `slice_zero`    the vacuum `q = 0` has `dim 𝔤^e = dim 𝔤`, and the slice
                                           is the whole space
  * `exists_zero_three`, `exists_zero_five`   for a commutative Lie algebra and `q = 0` there is a
                                           zero vector with the charge `dim 𝔤^e`: the hypotheses of
                                           Lemma 3.1 can be satisfied, and its bound is attained.
                                           For the vacuum of `su(2)` no zero vector is given here

Paper: papers/no-bound-states, Section 3 (Lemma 3.1).
-/

open Finset InnerProductSpace MeasureTheory
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

/-! ### The vacuum of `su(2)` -/

/-- The vacuum `q_c = 2 e_c` of `su(2)`: the identical representation. -/
noncomputable def su2Vac (c : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single c 2

theorem isVacuum_su2 : IsVacuum su2 su2Vac := fun c => by
  ext i
  fin_cases c <;> fin_cases i <;> simp [su2, su2Vac, cross_apply]

theorem centralizerDim_su2 : centralizerDim su2 su2Vac = 1 := by
  have h := centralizerDim_eq_sum isVacuum_su2 (EuclideanSpace.basisFun (Fin 3) ℝ)
    (c := fun _ => 8) fun i => by
      ext j
      rw [Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [su2, su2Vac, cross_apply] <;> norm_num
  have h1 : √(1 + 8) = (3 : ℝ) := by
    rw [show (1 + 8 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1] at h
  norm_num at h
  exact_mod_cast h

/-- At this vacuum the bound of Lemma 3.1 is `S + (D_u⁰)² ≥ 1`. -/
example {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
    {θ : Bos (Fin 4) (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ)
    {μ : Measure (slice su2 3 su2Vac)} [μ.IsAddHaarMeasure] {φ : slice su2 3 su2Vac → S}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ z, ‖φ z‖ ^ 2 ∂μ ≤ (∫ z, ⟪φ z, charge3 su2 θ 1 su2Vac (Pi.single 0 1) φ z⟫_ℂ ∂μ).re +
      ∫ z, ‖(quadD su2 θ (gam3 1) s3 (T3 1) su2Vac (Pi.single 0 1)).apply φ z‖ ^ 2 ∂μ := by
  have h := charge_bound_three hθ (.inl rfl) isVacuum_su2 (u := Pi.single 0 1) (by simp) (μ := μ)
    hφ hc
  rwa [centralizerDim_su2, Nat.cast_one, one_mul] at h

/-! ### The vacuum `q = 0` -/

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {C : MetricLie 𝔤}

theorem isVacuum_zero (C : MetricLie 𝔤) : IsVacuum C 0 := fun c => by simp

theorem centralizerDim_zero (C : MetricLie 𝔤) : centralizerDim C 0 = Module.finrank ℝ 𝔤 := by
  have h := centralizerDim_eq_sum (isVacuum_zero C) (stdOrthonormalBasis ℝ 𝔤) (c := fun _ => 0)
    fun i => by simp
  rw [add_zero, Real.sqrt_one, one_div_one, sum_const, card_univ, Fintype.card_fin, nsmul_one] at h
  exact_mod_cast h

theorem vacPt_zero (d : ℕ) : vacPt d (0 : Fin 3 → 𝔤) = 0 := by
  ext i
  simp [vacPt]

theorem slice_zero (C : MetricLie 𝔤) (d : ℕ) : slice C d 0 = ⊤ := by
  rw [slice, vacPt_zero]
  simp

section transport

variable {d : ℕ} {Θ S : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [FiniteDimensional ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {θ : Θ →ₗ[ℝ] S →L[ℂ] S}

private theorem subtypeL_adjoint_zero (x : Bos (Fin d) 𝔤) :
    (slice C d 0).subtypeL (adjoint (slice C d 0).subtypeL x) = x := by
  rw [Submodule.adjoint_subtypeL]
  exact Submodule.starProjection_eq_self_iff.2 (by rw [slice_zero]; trivial)

/-- Functions on the whole space as functions on the slice at `q = 0`: the first order operators and
the rotations correspond. -/
theorem superOp_slice_zero (E : Bos (Fin d) 𝔤 →L[ℝ] Θ) (V : Bos (Fin d) 𝔤 → Θ)
    {ψ : Bos (Fin d) 𝔤 → S} (hψ : Differentiable ℝ ψ) (z : slice C d 0) :
    (superOp θ (E ∘L (slice C d 0).subtypeL) fun z => V z).apply (fun z => ψ z) z =
      (superOp θ E V).apply ψ z := by
  let L : slice C d 0 ≃ₗᵢ[ℝ] Bos (Fin d) 𝔤 := LinearIsometryEquiv.ofTop _ _ (slice_zero C d)
  have h1 (v : slice C d 0) : fderiv ℝ (fun z : slice C d 0 => ψ z) z v = fderiv ℝ ψ z v := by
    have h2 := ((hψ z).hasFDerivAt.comp z (slice C d 0).subtypeL.hasFDerivAt).fderiv
    exact DFunLike.congr_fun h2 v
  rw [superOp_apply _ _ _ (stdOrthonormalBasis ℝ (slice C d 0)),
    superOp_apply _ _ _ ((stdOrthonormalBasis ℝ (slice C d 0)).map L)]
  simp only [h1]
  rfl

theorem rotOp_slice_zero (A : Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin d) 𝔤) (B : Θ →L[ℝ] Θ)
    {ψ : Bos (Fin d) 𝔤 → S} (hψ : Differentiable ℝ ψ) (z : slice C d 0) :
    rotOp θ (adjoint (slice C d 0).subtypeL ∘L A ∘L (slice C d 0).subtypeL) B (fun z => ψ z) z =
      rotOp θ A B ψ z := by
  have h2 := ((hψ z).hasFDerivAt.comp z (slice C d 0).subtypeL.hasFDerivAt).fderiv
  have h3 := DFunLike.congr_fun h2 (adjoint (slice C d 0).subtypeL (A z))
  rw [ContinuousLinearMap.comp_apply, subtypeL_adjoint_zero] at h3
  exact congrArg (fun v => -(Complex.I • (v + (1 / 2 : ℝ) • cliffordBilin θ B (ψ z)))) h3

end transport

variable [MeasurableSpace 𝔤] [BorelSpace 𝔤] {S : Type*} [NormedAddCommGroup S]
  [InnerProductSpace ℂ S]

/-- The Lebesgue measure of the whole space, on the slice at `q = 0`. -/
private theorem exists_measure (C : MetricLie 𝔤) (d : ℕ) : ∃ μ : Measure (slice C d 0),
    μ.IsAddHaarMeasure ∧ ∀ ψ : Bos (Fin d) 𝔤 → S, MemLp ψ 2 volume →
      MemLp (fun z : slice C d 0 => ψ z) 2 μ := by
  let L : slice C d 0 ≃ₗᵢ[ℝ] Bos (Fin d) 𝔤 := LinearIsometryEquiv.ofTop _ _ (slice_zero C d)
  let e : Bos (Fin d) 𝔤 ≃ᵐ slice C d 0 := L.symm.toHomeomorph.toMeasurableEquiv
  refine ⟨Measure.map e volume, ?_, fun ψ hψ => ?_⟩
  · exact L.symm.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  · rw [e.memLp_map_measure_iff]
    exact hψ

private theorem fderiv_fewV_zero {d N : ℕ} {γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    (hγ : IsGamma γ) (hC : ∀ x y, C.br x y = 0) (s : Fin d → ℝ) (T : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin N → ℝ) (z : Bos (Fin d) 𝔤) :
    fderiv ℝ (fewV C γ s T 1 1 u) (vacPt d 0) z = fewV C γ s T 1 1 u z := by
  have h1 : fewV C γ s T 1 1 u = vertex (fun K => s K • (γ K * T) *ᵥ u) := by
    funext x
    rw [fewV_of_abelian hC hγ, one_smul]
  rw [h1, ContinuousLinearMap.fderiv]

/-- **The bound is attained, `d = 3`**: for a commutative Lie algebra and `q = 0` there is a zero
vector as in `lemma_3_1_three` with the charge `dim 𝔤^e`. -/
theorem exists_zero_three [Nontrivial S] (hC : ∀ x y, C.br x y = 0)
    {θ : Bos (Fin 4) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {u : Fin 4 → ℝ} (hu : u ⬝ᵥ u = 1) : ∃ μ : Measure (slice C 3 0), μ.IsAddHaarMeasure ∧
      ∃ ψ : slice C 3 0 → S, ContDiff ℝ ∞ ψ ∧ MemLp ψ 2 μ ∧ ψ ≠ 0 ∧
        (∀ z, (quadD C θ (gam3 ε) s3 (T3 ε) 0 u).apply ψ z = 0) ∧
          ∀ z, charge3 C θ ε 0 u ψ z = (centralizerDim C 0 : ℝ) • ψ z := by
  obtain ⟨μ, hμ, hL⟩ := exists_measure (S := S) C 3
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_free_zero_three hC hθ hε 1 hu
  have hd := h1.differentiable (by simp)
  refine ⟨μ, hμ, fun z => ψ z, h1.comp (slice C 3 0).subtypeL.contDiff, hL ψ h2, fun h => h3 ?_,
    fun z => ?_, fun z => ?_⟩
  · funext x
    exact congrFun h ⟨x, by rw [slice_zero]; trivial⟩
  · rw [quadD]
    simp only [fderiv_fewV_zero (isGamma_gam3 hε) hC]
    exact (superOp_slice_zero _ _ hd z).trans (h4 z)
  · have h6 : gaugePar (gam3 ε) u (vacPt 3 (0 : Fin 3 → 𝔤)) = 0 := by rw [vacPt_zero, map_zero]
    have h7 (A B : Matrix (Fin 4) (Fin 4) ℝ) : A + A - (3 : ℝ) • A - B = -B - A := by module
    rw [charge3_eq, h6, h7, C.adAll_zero, C.adAll_zero, sub_zero, sub_zero, rotOp_slice_zero _ _ hd,
      centralizerDim_zero, ← h5, zero_sub]

/-- **The bound is attained, `d = 5`**: for a commutative Lie algebra and `q = 0` there is a zero
vector as in `lemma_3_1_five` with the charge `dim 𝔤^e`. -/
theorem exists_zero_five [Nontrivial S] (hC : ∀ x y, C.br x y = 0)
    {θ : Bos (Fin 8) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {ε δ : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hδ : δ = 1 ∨ δ = -1) {u : Fin 8 → ℝ} (hu : u ⬝ᵥ u = 1) (hu3 : gam5 ε 2 *ᵥ u = δ • u) :
    ∃ μ : Measure (slice C 5 0), μ.IsAddHaarMeasure ∧
      ∃ ψ : slice C 5 0 → S, ContDiff ℝ ∞ ψ ∧ MemLp ψ 2 μ ∧ ψ ≠ 0 ∧
        (∀ z, (quadD C θ (gam5 ε) s5 (T5 ε) 0 u).apply ψ z = 0) ∧
          ∀ z, charge5 C θ ε δ 0 ψ z = (centralizerDim C 0 : ℝ) • ψ z := by
  obtain ⟨μ, hμ, hL⟩ := exists_measure (S := S) C 5
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_free_zero_five hC hθ hε hδ 1 hu hu3
  have hd := h1.differentiable (by simp)
  refine ⟨μ, hμ, fun z => ψ z, h1.comp (slice C 5 0).subtypeL.contDiff, hL ψ h2, fun h => h3 ?_,
    fun z => ?_, fun z => ?_⟩
  · funext x
    exact congrFun h ⟨x, by rw [slice_zero]; trivial⟩
  · rw [quadD]
    simp only [fderiv_fewV_zero (isGamma_gam5 hε) hC]
    exact (superOp_slice_zero _ _ hd z).trans (h4 z)
  · rw [charge5, sliceRot, Pi.zero_apply, smul_zero, C.adAll_zero, C.adAll_zero, add_zero, add_zero,
      rotOp_slice_zero _ _ hd, centralizerDim_zero, ← h5]

end LeanD0D4
