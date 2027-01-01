/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Two anticommuting complex structures on a Euclidean space of dimension 4

Context (true and complete): pure mathematics. Nothing here concerns cryptography or security.

Let `J₁`, `J₂` be orthogonal maps of a Euclidean space `E` of dimension 4 with `J₁² = J₂² = -1` and
`J₁ J₂ = -J₂ J₁`. Then `E` is the space of the quaternions, `J₁` and `J₂` are the left
multiplications by `i` and `j`, and a linear map that commutes with `J₁` and `J₂` is a right
multiplication. After a conjugation of the quaternions it is a left multiplication.

## Main statements

* `exists_quaternion_frame`: the identification with the quaternions.
* `exists_quaternion_of_commute`: a group of linear isometries of `E` that commute with `J₁` and
  `J₂` is a group of unit quaternions that acts by left multiplication.
-/

open Module
open scoped RealInnerProductSpace Quaternion

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J₁ J₂ : E →ₗ[ℝ] E}

/-- An isometry with the square `-1` is antisymmetric. -/
theorem inner_apply_eq_neg_of_sq_eq_neg {J : E →ₗ[ℝ] E} (h : ∀ v, J (J v) = -v)
    (hn : ∀ v, ‖J v‖ = ‖v‖) (u v : E) : ⟪J u, v⟫ = -⟪u, J v⟫ := by
  have h1 : ⟪J (J u), J v⟫ = ⟪J u, v⟫ := LinearIsometry.inner_map_map ⟨J, hn⟩ (J u) v
  rw [← h1, h, inner_neg_left]

/-- **The quaternions from two anticommuting complex structures.** For a unit vector `v₀` the map
`x ↦ x v₀` from the quaternions to `E` is an isometry. -/
theorem exists_quaternion_frame (hE : finrank ℝ E = 4) (h₁ : ∀ v, J₁ (J₁ v) = -v)
    (h₂ : ∀ v, J₂ (J₂ v) = -v) (h₁₂ : ∀ v, J₁ (J₂ v) = -J₂ (J₁ v)) (n₁ : ∀ v, ‖J₁ v‖ = ‖v‖)
    (n₂ : ∀ v, ‖J₂ v‖ = ‖v‖) {v₀ : E} (h₀ : ‖v₀‖ = 1) :
    ∃ K : E ≃ₗᵢ[ℝ] ℍ[ℝ], ∀ x : ℍ[ℝ],
      K.symm x = x.re • v₀ + x.imI • J₁ v₀ + x.imJ • J₂ v₀ + x.imK • J₁ (J₂ v₀) := by
  have a₁ := inner_apply_eq_neg_of_sq_eq_neg h₁ n₁
  have a₂ := inner_apply_eq_neg_of_sq_eq_neg h₂ n₂
  have e₁ (v : E) : ⟪v, J₁ v⟫ = 0 := by linarith [a₁ v v, real_inner_comm v (J₁ v)]
  have e₂ (v : E) : ⟪v, J₂ v⟫ = 0 := by linarith [a₂ v v, real_inner_comm v (J₂ v)]
  have e₃ : ⟪J₁ v₀, J₂ v₀⟫ = 0 := by
    have h3 : ⟪J₁ v₀, J₂ v₀⟫ = -⟪v₀, J₁ (J₂ v₀)⟫ := a₁ _ _
    have h4 : ⟪J₂ v₀, J₁ v₀⟫ = -⟪v₀, J₂ (J₁ v₀)⟫ := a₂ _ _
    rw [h₁₂, inner_neg_right, neg_neg] at h3
    linarith [real_inner_comm (J₁ v₀) (J₂ v₀)]
  have e₄ : ⟪v₀, J₁ (J₂ v₀)⟫ = 0 := by linarith [a₁ v₀ (J₂ v₀)]
  have e₅ : ⟪J₁ v₀, J₁ (J₂ v₀)⟫ = 0 :=
    (LinearIsometry.inner_map_map ⟨J₁, n₁⟩ v₀ (J₂ v₀)).trans (e₂ v₀)
  have e₆ : ⟪J₂ v₀, J₁ (J₂ v₀)⟫ = 0 := e₁ _
  have hb : Orthonormal ℝ ![v₀, J₁ v₀, J₂ v₀, J₁ (J₂ v₀)] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [n₁, n₂, h₀]
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | simpa using by first | assumption | exact e₁ _ | exact e₂ _
        | (rw [real_inner_comm]; simpa using by first | assumption | exact e₁ _ | exact e₂ _)
  let b : OrthonormalBasis (Fin 4) ℝ E :=
    (basisOfOrthonormalOfCardEqFinrank hb (by rw [hE, Fintype.card_fin])).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hb' : ⇑b = ![v₀, J₁ v₀, J₂ v₀, J₁ (J₂ v₀)] := by
    rw [Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  refine ⟨b.repr.trans Quaternion.linearIsometryEquivTuple.symm, fun x => ?_⟩
  change b.repr.symm (Quaternion.linearIsometryEquivTuple x) = _
  rw [← b.sum_repr_symm, Fin.sum_univ_four, hb']
  rfl

/-- **Isometries that commute with two anticommuting complex structures are unit quaternions.** -/
theorem exists_quaternion_of_commute (hE : finrank ℝ E = 4) (h₁ : ∀ v, J₁ (J₁ v) = -v)
    (h₂ : ∀ v, J₂ (J₂ v) = -v) (h₁₂ : ∀ v, J₁ (J₂ v) = -J₂ (J₁ v)) (n₁ : ∀ v, ‖J₁ v‖ = ‖v‖)
    (n₂ : ∀ v, ‖J₂ v‖ = ‖v‖) (Γ : Subgroup (E ≃ₗᵢ[ℝ] E)) (c₁ : ∀ g ∈ Γ, ∀ v, g (J₁ v) = J₁ (g v))
    (c₂ : ∀ g ∈ Γ, ∀ v, g (J₂ v) = J₂ (g v)) :
    ∃ (L : E ≃ₗᵢ[ℝ] ℍ[ℝ]) (ρ : Γ →* unitary ℍ[ℝ]), Function.Injective ρ ∧
      ∀ (g : Γ) v, L (g.1 v) = (ρ g : ℍ[ℝ]) * L v := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v₀, h₀⟩ := exists_norm_eq E zero_le_one
  obtain ⟨K, hK⟩ := exists_quaternion_frame hE h₁ h₂ h₁₂ n₁ n₂ h₀
  -- the two structures are left multiplications
  have k₁ (x : ℍ[ℝ]) : J₁ (K.symm x) = K.symm (⟨0, 1, 0, 0⟩ * x) := by
    rw [hK, hK]
    simp only [map_add, map_smul, h₁, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]
    module
  have k₂ (x : ℍ[ℝ]) : J₂ (K.symm x) = K.symm (⟨0, 0, 1, 0⟩ * x) := by
    have h3 : J₂ (J₁ (J₂ v₀)) = J₁ v₀ := by
      rw [← neg_neg (J₂ (J₁ (J₂ v₀))), ← h₁₂, h₂, map_neg, neg_neg]
    have h4 : J₂ (J₁ v₀) = -J₁ (J₂ v₀) := by rw [h₁₂, neg_neg]
    rw [hK, hK]
    simp only [map_add, map_smul, h₂, h3, h4, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]
    module
  have k₀ : K v₀ = 1 := by
    rw [← K.symm.injective.eq_iff, K.symm_apply_apply, hK]
    simp
  -- an isometry of the group is a right multiplication
  have key (g : Γ) (v : E) : K (g.1 v) = K v * K (g.1 v₀) := by
    obtain ⟨x, rfl⟩ := K.symm.surjective v
    have h3 : ∀ y : ℍ[ℝ], K (J₁ (K.symm y)) = ⟨0, 1, 0, 0⟩ * y := fun y => by
      rw [k₁, K.apply_symm_apply]
    have h4 : ∀ y : ℍ[ℝ], K (J₂ (K.symm y)) = ⟨0, 0, 1, 0⟩ * y := fun y => by
      rw [k₂, K.apply_symm_apply]
    have h5 : ∀ w, K (J₁ w) = ⟨0, 1, 0, 0⟩ * K w := fun w => by rw [← h3, K.symm_apply_apply]
    have h6 : ∀ w, K (J₂ w) = ⟨0, 0, 1, 0⟩ * K w := fun w => by rw [← h4, K.symm_apply_apply]
    rw [K.apply_symm_apply, hK]
    simp only [map_add, map_smul, c₁ g.1 g.2, c₂ g.1 g.2, h5, h6]
    ext <;> simp <;> ring
  have hq (g : Γ) : ‖K (g.1 v₀)‖ = 1 := by rw [K.norm_map, LinearIsometryEquiv.norm_map, h₀]
  let L : E ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    { toFun := fun v => star (K v)
      invFun := fun x => K.symm (star x)
      left_inv := fun v => by simp
      right_inv := fun x => by simp
      map_add' := fun u v => by simp
      map_smul' := fun c v => by simp
      norm_map' := fun v => by simp }
  have hL (v : E) : L v = star (K v) := rfl
  let ρ : Γ →* unitary ℍ[ℝ] :=
    { toFun := fun g => ⟨star (K (g.1 v₀)), by
        rw [Unitary.mem_iff, star_star, Quaternion.self_mul_star, Quaternion.star_mul_self,
          Quaternion.normSq_eq_norm_mul_self, hq]
        simp⟩
      map_one' := Subtype.ext (by simp [k₀])
      map_mul' := fun g h => Subtype.ext (by
        change star (K (g.1 (h.1 v₀))) = star (K (g.1 v₀)) * star (K (h.1 v₀))
        rw [key g, star_mul]) }
  have hρ (g : Γ) (v : E) : L (g.1 v) = (ρ g : ℍ[ℝ]) * L v := by
    change star (K (g.1 v)) = star (K (g.1 v₀)) * star (K v)
    rw [key g, star_mul]
  refine ⟨L, ρ, fun g h hgh => Subtype.ext (LinearIsometryEquiv.ext fun v => L.injective ?_), hρ⟩
  rw [hρ, hρ, hgh]

end
