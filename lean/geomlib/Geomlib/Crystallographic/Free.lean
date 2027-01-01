/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Quotient
import Geomlib.Spectral.LimitSpaces
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Flat manifolds: crystallographic groups without fixed points

If no element of `Γ` except `1` has a fixed point, the projection `E → E / Γ` is a covering map, all
small balls of `E / Γ` are Euclidean, and the fundamental group of `E / Γ` is `Γ`.

## Main statements

* `FlatOrbifold.Orbifold.exists_isEuclideanBall_mk`: a ball round the image of a point without
  stabiliser is Euclidean.
* `FlatOrbifold.Orbifold.fundamentalGroupEquiv`: the fundamental group of `E / Γ`.
* `FlatOrbifold.Orbifold.infinite_fundamentalGroup_torus`: the fundamental group of a flat torus is
  infinite.
-/

open Set Metric Module

noncomputable section

namespace FlatOrbifold

namespace Orbifold

/-- **A ball round the image of a point without stabiliser is Euclidean.** -/
theorem exists_isEuclideanBall_mk {n : ℕ}
    {Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))}
    [IsCrystallographic Γ] {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ γ ∈ Γ, γ ≠ 1 → γ x ≠ x) :
    ∃ r > 0, IsEuclideanBall n (mk Γ x) r := by
  obtain ⟨r, hr, h⟩ := exists_isometry_ball hx
  have h1 : (fun v => v + x) '' ball (0 : EuclideanSpace ℝ (Fin n)) r = ball x r := by
    rw [image_add_right, preimage_add_right_ball]
    simp
  refine ⟨r, hr, fun v => mk Γ (v + x), by simp, ?_, fun v hv w hw => ?_⟩
  · rw [← image_mk_ball, ← h1, image_image]
  · have h2 : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, v + x ∈ ball x r := fun v hv =>
      h1 ▸ mem_image_of_mem _ hv
    rw [(h _ (h2 v hv) _ (h2 w hw)).1, dist_add_right]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} [IsCrystallographic Γ]

/-- **The projection is a covering map**, if no element of `Γ` except `1` has a fixed point. -/
theorem isQuotientCoveringMap_mk (hΓ : ∀ γ ∈ Γ, γ ≠ 1 → ∀ x, γ x ≠ x) :
    IsQuotientCoveringMap (mk Γ) Γ := by
  have := FiniteDimensional.proper ℝ E
  have := IsCrystallographic.discrete (Γ := Γ)
  have : IsCancelSMul Γ E := isCancelSMul_iff_eq_one_of_smul_eq.2 fun γ x h => by
    by_contra h1
    exact hΓ γ γ.2 (fun h2 => h1 (Subtype.ext h2)) x h
  have ho : IsOpenMap (mk Γ) := fun U hU => isOpen_iff.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, h⟩ := isOpen_iff.1 hU x hx
    exact ⟨r, hr, image_mk_ball (Γ := Γ) x r ▸ image_mono h⟩
  have hq := ho.isQuotientMap (continuous_mk Γ) (mk_surjective Γ)
  exact hq.isQuotientCoveringMap_of_properlyDiscontinuousSMul mk_eq_mk

/-- **The fundamental group of a flat manifold `E / Γ` is `Γ`** (with the opposite product). -/
def fundamentalGroupEquiv (hΓ : ∀ γ ∈ Γ, γ ≠ 1 → ∀ x, γ x ≠ x) (x : E) :
    FundamentalGroup (Orbifold Γ) (mk Γ x) ≃* Γᵐᵒᵖ :=
  (isQuotientCoveringMap_mk hΓ).fundamentalGroupEquiv ⟨x, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Translations have no fixed points. -/
theorem translations_apply_ne {L : Submodule ℤ E} :
    ∀ γ ∈ translations L, γ ≠ 1 → ∀ x, γ x ≠ x := by
  rintro γ ⟨v, -, hv⟩ h1 x h2
  refine h1 (AffineIsometryEquiv.ext fun y => ?_)
  rw [hv, add_eq_right] at h2
  rw [hv, h2, zero_add]
  rfl

/-- **The fundamental group of a flat torus is infinite.** -/
theorem infinite_fundamentalGroup_torus [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (q : Orbifold (translations L)) :
    Infinite (FundamentalGroup (Orbifold (translations L)) q) := by
  obtain ⟨x, rfl⟩ := mk_surjective _ q
  have h1 : Infinite L := by
    have h2 : Nontrivial L := by
      by_contra h3
      rw [not_nontrivial_iff_subsingleton, Submodule.subsingleton_iff_eq_bot] at h3
      have h4 := IsZLattice.span_top (K := ℝ) (L := L)
      rw [h3] at h4
      simp at h4
    exact Module.Free.infinite ℤ L
  have h2 : Infinite (translations L) := Infinite.of_injective _ (translationsEquiv L).injective
  exact Infinite.of_injective _ ((fundamentalGroupEquiv translations_apply_ne x).symm.injective.comp
    MulOpposite.op_injective)

end Orbifold

end FlatOrbifold

end
