/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.LinearAlgebra.OddIsometry
import Geomlib.Manifold.Riemannian.ConeNearlyKaehler
import Geomlib.Manifold.Riemannian.KillingHopf
import LeanHidden.G2.ConeHolonomy
import LeanHidden.G2.Cross
import LeanHidden.G2.FreeQuotientFrame

/-!
# Theorem 7.1 (ii): the row `k = 0`

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 7.1 (ii).

Bär's theorem is not quoted: the one direction that is needed, "holonomy in `G₂` implies nearly
Kähler", is proved.

## Main statements

* `hasNearlyKaehler_of_hasG2ConeHolonomy`: if the holonomy group of `C(Z)` is in `G₂`, then `Z` is
  strictly nearly Kähler.
* `linkRatio_eq_one_of_hasCurvatureOne`: if the holonomy group of `C(Z)` is in `G₂` and `Z` has
  constant curvature, then `Z` has the volume of the sphere.
-/

open Set Module Bundle Manifold MetricMeasure
open scoped Manifold ContDiff

noncomputable section

/-- The map `-1` is not in `g2`. -/
theorem not_mem_g2_of_eq_neg {g : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7)}
    (h : ∀ u, g u = -u) : g ∉ g2 := by
  intro hg
  have h1 (u v) : g2Cross u v = 0 := by
    have h2 := g2Cross_apply_of_mem hg u v
    rw [h, h, h, map_neg, map_neg, LinearMap.neg_apply, neg_neg] at h2
    have h3 : (2 : ℝ) • g2Cross u v = 0 := by rw [two_smul, ← sub_neg_eq_add, ← h2, sub_self]
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have h2 := isVectorCrossProduct_g2Cross.norm_sq (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1)
  rw [h1] at h2
  simp [EuclideanSpace.inner_single_left] at h2

section rows

variable {Z : Type} [MetricSpace Z] [CompactSpace Z] [ConnectedSpace Z] [MeasurableSpace Z]
  [BorelSpace Z]

/-- For `k = 0` a link of constant curvature is the round sphere, because every element of
`G₂ ⊆ SO(7)` has the eigenvalue `1`. -/
theorem linkRatio_eq_one_of_hasCurvatureOne [ChartedSpace (EuclideanSpace ℝ (Fin 6)) Z]
    [IsManifold (𝓡 6) ∞ Z] [RiemannianBundle fun x : Z => TangentSpace (𝓡 6) x]
    [IsContMDiffRiemannianBundle (𝓡 6) ∞ (EuclideanSpace ℝ (Fin 6))
      fun x : Z => TangentSpace (𝓡 6) x] [IsRiemannianManifold (𝓡 6) Z] (h : HasCurvatureOne 6 Z)
    (hG : ∀ z : Z, HasG2ConeHolonomy (𝓡 6) 0 z) : linkRatio 6 Z = 1 := by
  obtain ⟨Γ, q, _, hq, hl⟩ := killingHopfSphere 6 Z (by norm_num) h
  have hΓ : Γ = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall Γ).2 fun g hg => ?_
    refine (LinearIsometryEquiv.eq_one_or_eq_neg_of_odd
      (by rw [finrank_euclideanSpace_fin]; decide) hq.eq_zero hg).resolve_right fun hg' => ?_
    let z : Z := Classical.arbitrary Z
    obtain ⟨f, hf⟩ := hq.exists_frame (by norm_num) hl z
    obtain ⟨e, he⟩ := hG z
    obtain ⟨A, hA, hA'⟩ := hf g hg
    obtain ⟨g', hg2, he'⟩ := he A hA
    refine not_mem_g2_of_eq_neg (fun u => e.injective ?_) hg2
    have h1 : A (e u).snd = -(e u).snd := by
      obtain ⟨v, hv⟩ := f.surjective (e u).snd
      rw [← hv, hA', hg']
      exact map_neg f v
    have h2 := he' (e u).fst (e u).snd
    rw [show WithLp.toLp 2 ((e u).fst, (e u).snd) = e u from rfl, e.symm_apply_apply, h1] at h2
    rw [h2, map_neg]
    exact WithLp.ofLp_injective 2 (Prod.ext (Subsingleton.elim _ _) rfl)
  rw [hq.linkRatio_eq (by norm_num), hΓ, Subgroup.card_bot, Nat.cast_one, inv_one]

end rows

/-- **The third row**, `k = 0`: the link of a cone with holonomy in `G₂` is nearly Kähler. -/
theorem hasNearlyKaehler_of_hasG2ConeHolonomy {Z : Type} [MetricSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 6)) Z] [IsManifold (𝓡 6) ∞ Z]
    [RiemannianBundle fun x : Z => TangentSpace (𝓡 6) x]
    [IsContMDiffRiemannianBundle (𝓡 6) ∞ (EuclideanSpace ℝ (Fin 6))
      fun x : Z => TangentSpace (𝓡 6) x] [CompactSpace Z] [ConnectedSpace Z]
    (h : ∀ z : Z, HasG2ConeHolonomy (𝓡 6) 0 z) : HasNearlyKaehler 6 Z := by
  let z : Z := Classical.arbitrary Z
  obtain ⟨e, he⟩ := h z
  let σ := LinearIsometryEquiv.withLpUniqueProd 2 ℝ (EuclideanSpace ℝ (Fin 0))
    (ConeTangent (𝓡 6) z)
  refine hasNearlyKaehler_of_crossProduct (by norm_num) (z₀ := z)
    (P₀ := IsVectorCrossProduct.conj (IsVectorCrossProduct.conj g2Cross e) σ)
    ((isVectorCrossProduct_g2Cross.isVectorCrossProduct_conj e).isVectorCrossProduct_conj σ)
    fun A hA u v w => ?_
  obtain ⟨g, hg, hg'⟩ := he A hA
  obtain ⟨h1, h2⟩ := preservesCross_of_mem_g2 hg hg'
  have h3 := congrArg WithLp.snd (h1 (σ.symm u) (σ.symm v))
  exact (congrArg (fun x => inner ℝ x (A w)) h3).trans
    (LinearIsometry.inner_map_map ⟨A.toLinearMap, h2⟩ _ w)

end
