/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordRotations

/-!
# The spin representation of the Lie algebra of skew maps

Context (true and complete): pure mathematics, linear algebra. For a Clifford representation `θ` of
`Θ` on `S` and skew maps `B` the operators `-½ cliffordBilin θ B` are a representation of the Lie
algebra `so(Θ)` on `S`.

## Main statements

* `IsCliffordRep.half_cliffordBilin_commutator`:
  `[½ θ(B), ½ θ(B₁)] = -½ θ([B, B₁])` for the bilinears `θ(B)`, if `B` is skew.
* `IsCliffordRep.commute_cliffordBilin_iff`: on `S ≠ 0` the bilinears of two skew maps commute if
  and only if the maps commute. One direction is `IsCliffordRep.commute_cliffordBilin`.
-/

open Finset InnerProductSpace CliffordModel
open ContinuousLinearMap (adjoint)

variable {Θ S : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] {θ : Θ →ₗ[ℝ] S →L[ℂ] S}

/-- **The commutator of two bilinears** is the bilinear of the commutator, up to the sign: the maps
`B ↦ -½ θ(B)` are a representation of the Lie algebra of the skew maps. -/
theorem IsCliffordRep.half_cliffordBilin_commutator (hθ : IsCliffordRep θ) {B : Θ →L[ℝ] Θ}
    (hB : adjoint B = -B) (B₁ : Θ →L[ℝ] Θ) :
    ((1 / 2 : ℝ) • cliffordBilin θ B) * ((1 / 2 : ℝ) • cliffordBilin θ B₁) -
      ((1 / 2 : ℝ) • cliffordBilin θ B₁) * ((1 / 2 : ℝ) • cliffordBilin θ B) =
        -((1 / 2 : ℝ) • cliffordBilin θ (B * B₁ - B₁ * B)) := by
  set b := stdOrthonormalBasis ℝ Θ
  set X := (1 / 2 : ℝ) • cliffordBilin θ B with hX
  have h1 (v : Θ) : X * θ v = θ v * X - θ (B v) :=
    sub_eq_iff_eq_add'.1 (hθ.half_cliffordBilin_mul_sub hB v) |>.trans (sub_eq_add_neg _ _).symm
  have h2 : cliffordBilin θ (B₁ ∘L adjoint B) = ∑ i, θ (B (b i)) * θ (B₁ (b i)) :=
    cliffordBilin_comp_adjoint θ B B₁ b
  have h3 : B₁ ∘L adjoint B = -(B₁ * B) := by
    rw [hB, ContinuousLinearMap.comp_neg]
    rfl
  have h4 : X * cliffordBilin θ B₁ - cliffordBilin θ B₁ * X =
      -cliffordBilin θ (B * B₁ - B₁ * B) := by
    rw [cliffordBilin_eq_sum θ B₁ b, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have h5 (i) : X * (θ (b i) * θ (B₁ (b i))) - θ (b i) * θ (B₁ (b i)) * X =
        -(θ (B (b i)) * θ (B₁ (b i))) - θ (b i) * θ ((B * B₁) (b i)) := by
      rw [← mul_assoc, h1, sub_mul, mul_assoc, h1, mul_sub, mul_assoc]
      change _ = _ - θ (b i) * θ (B (B₁ (b i)))
      abel
    rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← h2,
      ← cliffordBilin_eq_sum θ _ b, h3, map_neg, neg_neg, map_sub, neg_sub]
  rw [mul_smul_comm, smul_mul_assoc _ _ X, ← smul_sub, h4, smul_neg]

/-- **The spin representation is faithful**: on `S ≠ 0` the bilinears of two skew maps commute if
and only if the maps commute. -/
theorem IsCliffordRep.commute_cliffordBilin_iff [Nontrivial S] (hθ : IsCliffordRep θ)
    {B B₁ : Θ →L[ℝ] Θ} (hB : adjoint B = -B) (hB₁ : adjoint B₁ = -B₁) :
    Commute (cliffordBilin θ B) (cliffordBilin θ B₁) ↔ Commute B B₁ := by
  refine ⟨fun h => ?_, hθ.commute_cliffordBilin hB⟩
  have h1 := hθ.half_cliffordBilin_commutator hB B₁
  rw [((h.smul_left (1 / 2 : ℝ)).smul_right (1 / 2 : ℝ)).eq, sub_self, eq_comm, neg_eq_zero] at h1
  have hC : adjoint (B * B₁ - B₁ * B) = -(B * B₁ - B₁ * B) := by
    change adjoint (B ∘L B₁ - B₁ ∘L B) = -(B ∘L B₁ - B₁ ∘L B)
    rw [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hB, hB₁]
    simp
  refine sub_eq_zero.1 (ContinuousLinearMap.ext fun v => ?_)
  have h2 := hθ.half_cliffordBilin_mul_sub hC v
  rw [h1, zero_mul, mul_zero, sub_self, eq_comm, neg_eq_zero] at h2
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  have h3 := hθ.apply_self_apply ((B * B₁ - B₁ * B) v) x
  rw [h2, _root_.zero_apply, eq_comm, smul_eq_zero] at h3
  simpa using h3.resolve_right hx

/-- **Example.** The generators of the rotations of `ℝ³` around two axes do not commute, and neither
do their operators in a spin representation. -/
example [Nontrivial S] {θ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) :
    ¬Commute (cliffordBilin θ (Matrix.toEuclideanCLM (𝕜 := ℝ) !![0, -1, 0; 1, 0, 0; 0, 0, 0]))
      (cliffordBilin θ (Matrix.toEuclideanCLM (𝕜 := ℝ) !![0, 0, 0; 0, 0, -1; 0, 1, 0])) := by
  have h (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : star M = -M) :
      adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) M) = -Matrix.toEuclideanCLM (𝕜 := ℝ) M := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, hM, map_neg]
  rw [hθ.commute_cliffordBilin_iff (h _ ?_) (h _ ?_)]
  · intro h1
    have h2 := (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).injective
      ((map_mul _ _ _).trans (h1.eq.trans (map_mul _ _ _).symm))
    replace h2 := congrFun (congrFun h2 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h2
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
