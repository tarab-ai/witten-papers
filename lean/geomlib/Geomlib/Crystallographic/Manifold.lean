/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Quotient
import Geomlib.Manifold.Riemannian.Descent
import Geomlib.Manifold.Riemannian.Einstein
import Geomlib.Manifold.Riemannian.Gauss

/-!
# Flat manifolds

If a crystallographic group `Γ` acts without fixed points, then the quotient of the Euclidean space
by `Γ`, with the distance of the orbits, is a closed flat Riemannian manifold. For the translations
by a lattice this is the flat torus.

## Main statements

* `ricciNonneg_vectorSpace`, `ricciFlat_vectorSpace`: a Euclidean space is flat.
* `FlatOrbifold.isLocalHomeomorph_mk`, `FlatOrbifold.hasIsometricTransitions_mk`: the projection.
* `FlatOrbifold.exists_isRiemannianManifold`: the quotient is a flat Riemannian manifold.
* `FlatOrbifold.isClosedRicciNonneg`: it is a closed manifold with `Ric ≥ 0`.
* `FlatOrbifold.isClosedRicciFlat`: it is a closed Ricci-flat manifold.
* `FlatOrbifold.isClosedRicciNonneg_translations`, `FlatOrbifold.isClosedRicciFlat_translations`:
  the flat torus.
-/

open Set Filter Module Bundle Metric
open scoped Manifold Topology ContDiff

section vectorSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (V) in
/-- A Euclidean space has `Ric = 0`. -/
theorem ricciFlat_vectorSpace : RicciFlat 𝓘(ℝ, V) V := fun x v w =>
  Finset.sum_eq_zero fun i _ => by rw [curvatureAt_vectorSpace, inner_zero_left]

variable (V) in
/-- A Euclidean space has `Ric ≥ 0`. -/
theorem ricciNonneg_vectorSpace : RicciNonneg 𝓘(ℝ, V) V := fun x v =>
  (ricciFlat_vectorSpace V x v v).ge

end vectorSpace

namespace FlatOrbifold

open Orbifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)} [IsCrystallographic Γ]

theorem isOpenMap_mk : IsOpenMap (mk Γ) :=
  isOpenMap_iff_nhds_le.2 fun x => by
    refine (nhds_basis_ball.le_basis_iff (nhds_basis_ball.map _)).2 fun r hr => ⟨r, hr, ?_⟩
    rw [image_mk_ball]

/-- If `Γ` acts without fixed points, the projection to the quotient is a local homeomorphism. -/
theorem isLocalHomeomorph_mk (h : ∀ γ ∈ Γ, γ ≠ 1 → ∀ x, γ x ≠ x) : IsLocalHomeomorph (mk Γ) :=
  isLocalHomeomorph_of_isometry_ball isOpenMap_mk fun x =>
    let ⟨r, hr, h1⟩ := exists_isometry_ball fun γ hγ h1 => h γ hγ h1 x
    ⟨r, hr, fun y hy z hz => (h1 y hy z hz).1⟩

omit [FiniteDimensional ℝ E] [IsCrystallographic Γ] in
/-- Two points of an orbit are related by an isometry of the group. -/
theorem hasIsometricTransitions_mk : HasIsometricTransitions 𝓘(ℝ, E) (mk Γ) := by
  intro x y hxy
  obtain ⟨γ, rfl⟩ := mk_eq_mk.1 hxy.symm
  have h1 : ∀ z, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (γ : E ≃ᵃⁱ[ℝ] E) z
      ((γ : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv : E →L[ℝ] E) := fun z =>
    ((γ : E ≃ᵃⁱ[ℝ] E).toAffineIsometry.toContinuousAffineMap.hasFDerivAt).hasMFDerivAt
  refine ⟨(γ : E ≃ᵃⁱ[ℝ] E), rfl, ?_, .of_forall fun z => mk_smul γ z, fun u v => ?_⟩
  · exact ((γ : E ≃ᵃⁱ[ℝ] E).toAffineIsometry.toContinuousAffineMap.contDiff).contMDiff x
  · rw [(h1 x).mfderiv]
    exact (γ : E ≃ᵃⁱ[ℝ] E).linearIsometryEquiv.inner_map_map u v

/-- **The quotient of a Euclidean space by a crystallographic group without fixed points** is a flat
Riemannian manifold, and the projection is a local isometry. -/
theorem exists_isRiemannianManifold (h : ∀ γ ∈ Γ, γ ≠ 1 → ∀ x, γ x ≠ x) {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] (L : E ≃L[ℝ] E') :
    ∃ (_ : ChartedSpace E' (Orbifold Γ)) (_ : IsManifold 𝓘(ℝ, E') ∞ (Orbifold Γ))
      (_ : RiemannianBundle fun y : Orbifold Γ => TangentSpace 𝓘(ℝ, E') y)
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ E'
        fun y : Orbifold Γ => TangentSpace 𝓘(ℝ, E') y)
      (_ : IsRiemannianManifold 𝓘(ℝ, E') (Orbifold Γ)),
      IsLocalRiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E') (mk Γ) :=
  (isLocalHomeomorph_mk h).exists_isRiemannianManifold (mk_surjective Γ)
    hasIsometricTransitions_mk L (fun x y => by simpa using lipschitzWith_mk Γ x y)
    fun x y c hc => by
      obtain ⟨γ, hγ⟩ := exists_dist_mk_eq (Γ := Γ) x y
      refine ⟨x, γ • y, rfl, mk_smul γ y, ?_⟩
      rw [edist_dist, ← hγ, ← edist_dist]
      exact hc.le

/-- **Closed flat manifolds** are closed manifolds with `Ric ≥ 0`. -/
theorem isClosedRicciNonneg (h : ∀ γ ∈ Γ, γ ≠ 1 → ∀ x, γ x ≠ x) {n : ℕ} (hn : finrank ℝ E = n) :
    IsClosedRicciNonneg n (Orbifold Γ) := by
  have : ConnectedSpace (Orbifold Γ) := (mk_surjective Γ).connectedSpace (continuous_mk Γ)
  obtain ⟨i1, i2, i3, i4, i5, h3⟩ := exists_isRiemannianManifold h
    (ContinuousLinearEquiv.ofFinrankEq (by simp [hn]) : E ≃L[ℝ] EuclideanSpace ℝ (Fin n))
  exact ⟨inferInstance, inferInstance, i1, i2, i3, i4, i5,
    (h3.ricciNonneg_iff (mk_surjective Γ)).2 (ricciNonneg_vectorSpace E)⟩

/-- **Closed flat manifolds** are closed Ricci-flat manifolds. -/
theorem isClosedRicciFlat (h : ∀ γ ∈ Γ, γ ≠ 1 → ∀ x, γ x ≠ x) {n : ℕ} (hn : finrank ℝ E = n) :
    IsClosedRicciFlat n (Orbifold Γ) := by
  have : ConnectedSpace (Orbifold Γ) := (mk_surjective Γ).connectedSpace (continuous_mk Γ)
  obtain ⟨i1, i2, i3, i4, i5, h3⟩ := exists_isRiemannianManifold h
    (ContinuousLinearEquiv.ofFinrankEq (by simp [hn]) : E ≃L[ℝ] EuclideanSpace ℝ (Fin n))
  exact isClosedRicciFlat_iff.2 ⟨inferInstance, inferInstance, i1, i2, i3, i4, i5,
    (h3.ricciFlat_iff (mk_surjective Γ)).2 (ricciFlat_vectorSpace E)⟩

omit [FiniteDimensional ℝ E] in
/-- A translation that is not the identity has no fixed point. -/
theorem apply_ne_of_mem_translations {L : Submodule ℤ E} :
    ∀ γ ∈ translations L, γ ≠ 1 → ∀ x, γ x ≠ x := by
  rintro γ ⟨v, -, hv⟩ h1 x h2
  refine h1 (AffineIsometryEquiv.ext fun y => ?_)
  rw [hv, add_eq_right] at h2
  rw [hv, h2, zero_add]
  rfl

/-- **The flat torus** of a lattice is a closed manifold with `Ric ≥ 0`. -/
theorem isClosedRicciNonneg_translations (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {n : ℕ} (hn : finrank ℝ E = n) : IsClosedRicciNonneg n (Orbifold (translations L)) :=
  isClosedRicciNonneg apply_ne_of_mem_translations hn

/-- **The flat torus** of a lattice is a closed Ricci-flat manifold. -/
theorem isClosedRicciFlat_translations (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {n : ℕ} (hn : finrank ℝ E = n) : IsClosedRicciFlat n (Orbifold (translations L)) :=
  isClosedRicciFlat apply_ne_of_mem_translations hn

end FlatOrbifold
