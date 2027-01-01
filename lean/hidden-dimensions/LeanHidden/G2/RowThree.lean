/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.KillingHopf
import LeanHidden.G2.ConeHolonomy
import LeanHidden.G2.Cross
import LeanHidden.G2.FreeQuotientFrame

/-!
# Theorem 7.1 (ii): the row `k = 3`

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 7.1 (ii).

## Main definitions

* `IsADELink Γ Z`: `Z = S³ / Γ` for a group `Γ` of unit quaternions.

## Main statements

* `exists_quaternion_of_fixed`: a group in `G₂` that fixes three orthonormal vectors and acts freely
  on their complement is a group of unit quaternions.
* `exists_isADELink`: if the holonomy group of `ℝ³ × C(Z)` is in `G₂` and `Ric = 2`, then `Z` is the
  sphere or one of these quotients.
-/

open Set Module Bundle Manifold MetricMeasure InnerProductGeometry
open scoped Manifold ContDiff Quaternion

noncomputable section

/-- **`Z = S³ / Γ`** for a group `Γ` of unit quaternions, `SU(2) = Sp(1)`, that acts by left
multiplication on the sphere `S³ ⊆ ℍ` with the distance along great circles. -/
def IsADELink (Γ : Subgroup (unitary ℍ[ℝ])) (Z : Type*) [MetricSpace Z] : Prop :=
  ∃ q : UnitSphere ℍ[ℝ] → Z, Function.Surjective q ∧ ∀ x y : UnitSphere ℍ[ℝ],
    dist (q x) (q y) = ⨅ g : Γ, InnerProductGeometry.angle x.1 ((g.1 : ℍ[ℝ]) * y.1)

/-- **A finite group in `G₂` that fixes three orthonormal vectors and acts freely on their
complement** is a group of unit quaternions acting by left multiplication. -/
theorem exists_quaternion_of_fixed
    {e : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4))}
    {Γ : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))} (hΓ : Γ ≠ ⊥)
    (hfree : ∀ g ∈ Γ, g ≠ 1 → ∀ v, g v = v → v = 0)
    (h : ∀ g ∈ Γ, ∃ A ∈ g2, ∀ a v, e (A (e.symm (WithLp.toLp 2 (a, v)))) =
      WithLp.toLp 2 (a, g v)) :
    ∃ (L : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] ℍ[ℝ]) (ρ : Γ →* unitary ℍ[ℝ]), Function.Injective ρ ∧
      ∀ (g : Γ) v, L (g.1 v) = (ρ g : ℍ[ℝ]) * L v := by
  obtain ⟨g₀, hg₀, hg₀'⟩ := Γ.bot_or_exists_ne_one.resolve_left hΓ
  refine exists_quaternion_of_preservesCross
    (isVectorCrossProduct_g2Cross.isVectorCrossProduct_conj e) finrank_euclideanSpace_fin
    (a := EuclideanSpace.single 0 1) (b := EuclideanSpace.single 1 1) (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left]) Γ
    (fun v hv => hfree g₀ hg₀ hg₀' v (hv g₀ hg₀)) fun g hg => ?_
  obtain ⟨A, hA, hA'⟩ := h g hg
  exact (preservesCross_of_mem_g2 hA hA').1

section rows

variable {Z : Type} [MetricSpace Z] [CompactSpace Z] [ConnectedSpace Z] [MeasurableSpace Z]
  [BorelSpace Z]

/-- **The first row**, `k = 3`. -/
theorem exists_isADELink [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
    [IsManifold (𝓡 3) ∞ Z] [RiemannianBundle fun x : Z => TangentSpace (𝓡 3) x]
    [IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      fun x : Z => TangentSpace (𝓡 3) x] [IsRiemannianManifold (𝓡 3) Z] (h : HasLinkRicci 3 Z)
    (hG : ∀ z : Z, HasG2ConeHolonomy (𝓡 3) 3 z) (hZ : linkRatio 3 Z ≠ 1) :
    ∃ Γ : Subgroup (unitary ℍ[ℝ]), Finite Γ ∧ Γ ≠ ⊥ ∧ IsADELink Γ Z ∧
      linkRatio 3 Z = (Nat.card Γ : ℝ)⁻¹ := by
  obtain ⟨Γ, q, _, hq, hl⟩ := killingHopfSphere 3 Z (by norm_num) h.hasCurvatureOne
  have h1 : linkRatio 3 Z = (Nat.card Γ : ℝ)⁻¹ := hq.linkRatio_eq (by norm_num)
  have hΓ : Γ ≠ ⊥ := fun h2 => hZ (by rw [h1, h2, Subgroup.card_bot, Nat.cast_one, inv_one])
  -- the group is in `G₂`
  let z : Z := Classical.arbitrary Z
  obtain ⟨f, hf⟩ := hq.exists_frame (by norm_num) hl z
  obtain ⟨e, he⟩ := hG z
  obtain ⟨L, ρ, hρ, hL⟩ := exists_quaternion_of_fixed
    (e := e.trans (LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ _) f.symm)) hΓ hq.eq_zero
    fun g hg => by
      obtain ⟨A, hA, hA'⟩ := hf g hg
      obtain ⟨g', hg', hg''⟩ := he A hA
      refine ⟨g', hg', fun a v => ?_⟩
      have h3 := hg'' a (f v)
      rw [hA'] at h3
      change WithLp.toLp 2 ((e (g' (e.symm (WithLp.toLp 2 (a, f v))))).fst,
        f.symm (e (g' (e.symm (WithLp.toLp 2 (a, f v))))).snd) = _
      rw [h3, WithLp.toLp_fst, WithLp.toLp_snd, f.symm_apply_apply]
  have h2 : Nat.card ρ.range = Nat.card Γ :=
    (Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv).symm
  have : Finite ρ.range := Finite.of_equiv _ (MonoidHom.ofInjective hρ).toEquiv
  refine ⟨ρ.range, this, fun h3 => hΓ ?_, ⟨fun x => q ((UnitSphere.map L).symm x),
    hq.surjective.comp (UnitSphere.map L).symm.surjective, fun x y => ?_⟩, by rw [h2, h1]⟩
  · rw [h3, Subgroup.card_bot] at h2
    exact Subgroup.card_eq_one.1 h2.symm
  · rw [hq.dist_eq]
    refine (MonoidHom.ofInjective hρ).toEquiv.iInf_congr fun g => ?_
    obtain ⟨x, rfl⟩ := (UnitSphere.map L).surjective x
    obtain ⟨y, rfl⟩ := (UnitSphere.map L).surjective y
    rw [IsometryEquiv.symm_apply_apply, IsometryEquiv.symm_apply_apply]
    change angle (L x.1) ((ρ g : ℍ[ℝ]) * L y.1) = _
    rw [← hL]
    exact L.toLinearIsometry.angle_map x.1 (g.1 y.1)

end rows

end
