/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordSquares
import Geomlib.Operators.DiracHardy
import Geomlib.Sobolev.FourierComparison

/-!
# The Hardy inequality for the free supercharge

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

  * `freeCharge`   `D⁰ = ∑ a, θ_a p_a` with `p = -i ∂`, for a function with a weak derivative
  * `lemma_4_9`    **Lemma 4.9**: `‖|x| D⁰F‖ ≥ (D - 2)/(2√2) ‖F‖`
  * an example     the inequality on `ℝ³` with the Pauli matrices, `θ_a = σ_a / √2`

Paper: papers/no-bound-states, Section 4 (Lemma 4.9).

## What is assumed

Nothing.

## Differences to the paper

  * The paper takes `F ∈ H¹` with compact support off `0`. The condition on the support is not
    needed.
  * The proof is different: the paper decomposes `D⁰` in polar coordinates, here the inequality
    comes from the general theorem on operators of Dirac type in `geomlib`.
  * `(θ_a)` are bounded self-adjoint operators on a complex Hilbert space.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel
open scoped ContDiff

namespace LeanD0D4

variable {D : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- `D⁰F = ∑ a, θ_a p_a F` with `p = -i ∂`, for a function `F` with the weak derivative `F'`. -/
noncomputable def freeCharge (θ : Fin D → S →L[ℂ] S)
    (F' : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ] S)
    (x : EuclideanSpace ℝ (Fin D)) : S :=
  ∑ a, (-Complex.I) • θ a (F' x (EuclideanSpace.single a 1))

/-- The linear map `v ↦ ∑ a, v_a θ_a`. -/
private noncomputable def cliffordMap (θ : Fin D → S →L[ℂ] S) :
    EuclideanSpace ℝ (Fin D) →ₗ[ℝ] S →L[ℂ] S :=
  ∑ a, (EuclideanSpace.proj (𝕜 := ℝ) a : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).toLinearMap.smulRight
    (θ a)

private theorem cliffordMap_apply (θ : Fin D → S →L[ℂ] S) (v : EuclideanSpace ℝ (Fin D)) :
    cliffordMap θ v = ∑ a, v a • θ a := by
  simp [cliffordMap]

private theorem isCliffordRep_cliffordMap [CompleteSpace S] {θ : Fin D → S →L[ℂ] S}
    (hs : ∀ a, IsSelfAdjoint (θ a))
    (hθ : ∀ a b, θ a ∘L θ b + θ b ∘L θ a = if a = b then ContinuousLinearMap.id ℂ S else 0) :
    IsCliffordRep (cliffordMap θ) where
  anticomm v w := by
    have h1 (a b : Fin D) : θ a * θ b + θ b * θ a = if a = b then 1 else 0 := hθ a b
    rw [cliffordMap_apply, cliffordMap_apply, sum_mul_sum, sum_mul_sum,
      sum_comm (f := fun a b => w a • θ a * v b • θ b), ← sum_add_distrib]
    have h2 (a : Fin D) : ∑ b, v a • θ a * w b • θ b + ∑ b, w b • θ b * v a • θ a =
        (v a * w a) • (1 : S →L[ℂ] S) := by
      rw [← sum_add_distrib, sum_eq_single a]
      · rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (w a), ← smul_add, h1,
          ite_eq_left rfl]
      · intro b _ hb
        rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (w b), ← smul_add, h1,
          ite_eq_right (Ne.symm hb), smul_zero]
      · simp
    rw [sum_congr rfl fun a _ => h2 a, ← sum_smul, Complex.coe_smul, PiLp.inner_apply]
    congr 1
    exact sum_congr rfl fun a _ => by simp [mul_comm]
  inner_left v x y := by
    rw [cliffordMap_apply, _root_.sum_apply, _root_.sum_apply, sum_inner, inner_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [_root_.smul_apply, _root_.smul_apply, ← Complex.coe_smul, ← Complex.coe_smul,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    congr 1
    exact (hs a).isSymmetric x y

/-- **Lemma 4.9, the Hardy inequality for the free supercharge.** For `F ∈ H¹(ℝ^D)` with values in a
Clifford module, `{θ_a, θ_b} = δ_ab`: `‖|x| D⁰F‖ ≥ (D - 2)/(2√2) ‖F‖`. -/
theorem lemma_4_9 [CompleteSpace S] {θ : Fin D → S →L[ℂ] S} (hs : ∀ a, IsSelfAdjoint (θ a))
    (hθ : ∀ a b, θ a ∘L θ b + θ b ∘L θ a = if a = b then ContinuousLinearMap.id ℂ S else 0)
    {F : EuclideanSpace ℝ (Fin D) → S}
    {F' : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ] S} (hF : MemH1 F F' volume) :
    ENNReal.ofReal (((D : ℝ) - 2) / (2 * √2)) * eLpNorm F 2 volume ≤
      eLpNorm (fun x => ‖x‖ • freeCharge θ F' x) 2 volume := by
  let D₀ : FirstOrder ℂ (EuclideanSpace ℝ (Fin D)) S S :=
    superOp (cliffordMap θ) (ContinuousLinearMap.id ℝ _) 0
  have h1 : D₀.IsDiracType (1 / 2) :=
    isDiracType_superOp (isCliffordRep_cliffordMap hs hθ) (fun _ => rfl) 0
  have h2 (x : EuclideanSpace ℝ (Fin D)) : D₀.applyWith F F' x = freeCharge θ F' x := by
    rw [FirstOrder.applyWith, superOp_potential, Pi.zero_apply, map_zero, _root_.zero_apply,
      add_zero, FirstOrder.symbol_eq_sum_symbolVec (EuclideanSpace.basisFun (Fin D) ℝ), freeCharge]
    refine sum_congr rfl fun a _ => ?_
    rw [symbolVec_superOp, _root_.smul_apply, ContinuousLinearMap.id_apply,
      EuclideanSpace.basisFun_apply, cliffordMap_apply,
      sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have h3 : D₀.potential = 0 := by
    funext x
    exact map_zero _
  have h4 : MemLp (D₀.applyWith F F') 2 volume := by
    have h5 : D₀.applyWith F F' = fun x => D₀.symbol (F' x) := by
      funext x
      rw [FirstOrder.applyWith, h3, Pi.zero_apply, _root_.zero_apply, add_zero]
    rw [h5]
    exact (D₀.symbol.restrictScalars ℝ).comp_memLp' hF.memLp_deriv
  have h5 := FirstOrder.mem_graph_closedOp_of_hasWeakFDeriv (μ := volume)
    (.of_continuous D₀ (h3 ▸ continuous_const)) hF.hasWeakFDeriv hF.memLp.coeFn_toLp h4.coeFn_toLp
  have h6 := h1.hardy h3 h5
  rw [eLpNorm_congr_ae hF.memLp.coeFn_toLp, finrank_euclideanSpace_fin] at h6
  have h7 : ((D : ℝ) - 2) / 2 * √(1 / 2) = ((D : ℝ) - 2) / (2 * √2) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp
  rw [h7] at h6
  refine h6.trans (le_of_eq (eLpNorm_congr_ae ?_))
  filter_upwards [h4.coeFn_toLp] with x hx
  rw [hx, h2]

/-! ### Example: the Pauli matrices -/

/-- The hypotheses hold for `θ_a = σ_a / √2` on `ℂ²`, and for the Schwartz functions `F`: here
`‖|x| D⁰F‖ ≥ ‖F‖ / (2√2)`. -/
example : ∃ θ : Fin 3 → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
    (∀ a, IsSelfAdjoint (θ a)) ∧
    (∀ a b, θ a ∘L θ b + θ b ∘L θ a = if a = b then ContinuousLinearMap.id ℂ _ else 0) ∧
    ∀ F : SchwartzMap (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℂ (Fin 2)),
      ENNReal.ofReal ((3 - 2) / (2 * √2)) * eLpNorm F 2 volume ≤
        eLpNorm (fun x => ‖x‖ • freeCharge θ (fderiv ℝ F) x) 2 volume := by
  let θ (a : Fin 3) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ((1 / √2 : ℝ) : ℂ) • FirstOrder.pauliCLM (EuclideanSpace.single a 1)
  have h1 (a : Fin 3) : IsSelfAdjoint (θ a) := by
    refine ContinuousLinearMap.isSelfAdjoint_iff'.2 ?_
    rw [map_smulₛₗ, FirstOrder.adjoint_pauliCLM, Complex.conj_ofReal]
  have h2 (a b : Fin 3) : θ a ∘L θ b + θ b ∘L θ a =
      if a = b then ContinuousLinearMap.id ℂ _ else 0 := by
    have h3 : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt zero_le_two]
      norm_num
    simp only [θ, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, h3]
    rw [← smul_add, FirstOrder.pauliCLM_comp_add, smul_smul]
    split_ifs with h
    · subst h
      simp
    · have h4 : ⟪(EuclideanSpace.single a 1 : EuclideanSpace ℝ (Fin 3)),
          EuclideanSpace.single b 1⟫_ℝ = 0 := by
        simp [EuclideanSpace.inner_single_left, h]
      rw [h4]
      simp
  exact ⟨θ, h1, h2, fun F => by simpa using lemma_4_9 h1 h2 (F.memH1 (μ := volume))⟩

end LeanD0D4
