/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Rayleigh

/-!
# Upper bounds for the lowest eigenvalue from one frequency

A frequency `ξ ≠ 0` of the dual lattice gives an eigenfunction of the flat orbifold, the mean of the
exponential `wave ξ` over the group, if this mean is not `0`. So the lowest eigenvalue is at most
`4π² |ξ|²`.

## Main statements

* `FlatOrbifold.eigenvalue_one_le_of_average_wave_ne_zero`.
* `FlatOrbifold.eigenvalue_one_le_of_forall_wave_eq`: it is enough that `wave ξ` has the same value
  at the points `γ x`, for one `x` and all `γ` in the group.
-/

open Module Real LatticeFourier

namespace FlatOrbifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ]

/-- If the mean of `wave ξ` over the group is not `0` at a point, the lowest eigenvalue is at most
`4π² |ξ|²`. -/
theorem eigenvalue_one_le_of_average_wave_ne_zero {ξ : E} (hξ : ξ ∈ dual (translationLattice Γ))
    (h0 : ξ ≠ 0) {x : E} (hx : average Γ (wave ξ) x ≠ 0) :
    eigenvalue Γ 1 ≤ 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
  have h1 : average Γ (wave ξ) ∈ eigenspace Γ (4 * π ^ 2 * ‖ξ‖ ^ 2) :=
    average_mem_eigenspace (wave_mem_eigenspace_translations ⟨hξ, rfl⟩)
  have h2 : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  refine eigenvalue_one_le_of_finrank_ne_zero (by positivity) fun h3 => hx ?_
  have h4 : eigenspace Γ (4 * π ^ 2 * ‖ξ‖ ^ 2) = ⊥ := Submodule.finrank_eq_zero.1 h3
  rw [h4] at h1
  exact congrFun ((Submodule.mem_bot ℂ).1 h1) x

/-- If `wave ξ` has the same value at all points `γ x`, the lowest eigenvalue is at most
`4π² |ξ|²`. -/
theorem eigenvalue_one_le_of_forall_wave_eq {ξ : E} (hξ : ξ ∈ dual (translationLattice Γ))
    (h0 : ξ ≠ 0) {x : E} (hx : ∀ γ ∈ Γ, wave ξ (γ x) = wave ξ x) :
    eigenvalue Γ 1 ≤ 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
  refine eigenvalue_one_le_of_average_wave_ne_zero Γ hξ h0 (x := x) ?_
  rw [average_apply, Finset.sum_congr rfl fun A _ => hx _ (rep_mem Γ A), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (card_pointGroup_ne_zero Γ), wave]
  exact Complex.exp_ne_zero _

end FlatOrbifold
