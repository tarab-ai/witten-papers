/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.SixSphere
import LeanHidden.RicciFlat.Einstein

/-!
# The links of Theorem 7.1: nearly Kähler manifolds and quotients of spheres

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 7.1 (ii) and Proposition 7.3. "Nearly
Kähler" means strictly nearly Kähler here, `∇ω ≠ 0`.

Nothing is quoted. `HasNearlyKaehler`, `HasLinkRicci`, `HasCurvatureOne` and `linkRatio` are in
`Geomlib.Manifold.Riemannian.NearlyKaehler`; the quotients `S^m / Γ` and their volumes
(`IsFreeQuotient`, `IsFreeQuotient.linkRatio_eq`) are in `Geomlib.Spectral.SphereFreeQuotient`;
`HasLinkRicci.hasCurvatureOne`, for the dimension 3, is in
`Geomlib.Manifold.Riemannian.ConstantCurvature`.

## Main definitions

* `IsClosedNearlyKaehler Z`: closed strictly nearly Kähler 6-manifolds with `Ric = 5`.
* `thetaNK`: the number `Θ_NK`, as a supremum over manifolds.

## Main statements

* `IsClosedNearlyKaehler.linkRatio_le`: **Proposition 7.3** for these manifolds.
* `thetaNK_le`: **Proposition 7.3**, second sentence.
* `linkRatio_le_thetaNK`: every manifold of the class gives a lower bound of `Θ_NK`.
* `isClosedNearlyKaehler_roundSphere`: `S⁶` is of the class `IsClosedNearlyKaehler`. It has constant
  curvature, so it is not in the set of `thetaNK`. This set is not empty: `S³ × S³` with its
  homogeneous nearly Kähler metric is in it, `nonempty_thetaNK_set` in
  `LeanHidden.G2.KnownLinks`, and `le_thetaNK` there is the lower bound that it gives.
-/

open Set Metric Module Bundle Manifold MeasureTheory MetricMeasure
open scoped Manifold ContDiff

noncomputable section

/-- `Z` is a closed (strictly) nearly Kähler 6-manifold, scaled to `Ric = 5`. -/
def IsClosedNearlyKaehler (Z : Type*) [MetricSpace Z] : Prop :=
  CompactSpace Z ∧ ConnectedSpace Z ∧
    HasRiemannianStructure 6 Z (HasLinkRicci 6 Z ∧ HasNearlyKaehler 6 Z)

/-- **`Θ_NK`**: the supremum of `vol(Z) / vol(S⁶)` over the closed nearly Kähler 6-manifolds with
`Ric = 5` that are not of constant curvature. -/
def thetaNK : ℝ :=
  sSup {θ : ℝ | ∃ (Z : Type) (_ : MetricSpace Z) (_ : MeasurableSpace Z) (_ : BorelSpace Z),
    IsClosedNearlyKaehler Z ∧ ¬ IsClosedConstantCurvature 6 Z ∧ θ = linkRatio 6 Z}

/-- A closed nearly Kähler manifold with `Ric = 5` is a closed Einstein manifold. -/
theorem IsClosedNearlyKaehler.isClosedEinstein {Z : Type*} [MetricSpace Z]
    (h : IsClosedNearlyKaehler Z) : IsClosedEinstein 6 5 Z := by
  obtain ⟨h1, h2, _, _, _, _, h3, h4, -⟩ := h
  refine ⟨h1, h2, _, ‹_›, _, ‹_›, h3, fun x u v => (h4 x u v).trans ?_⟩
  norm_num

/-- **Proposition 7.3** for the nearly Kähler manifolds. -/
theorem IsClosedNearlyKaehler.linkRatio_le {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (h : IsClosedNearlyKaehler Z) (h' : ¬ IsClosedConstantCurvature 6 Z) :
    linkRatio 6 Z ≤ 1 - 1.1e-7 := by
  have h1 : 0 < (vol 6 (sphere (0 : EuclideanSpace ℝ (Fin 7)) 1)).real univ := by
    rw [RicciFlat.vol_sphere_six]
    exact mul_pos (by norm_num) (omega_pos 7)
  exact (div_le_iff₀ h1).2 (RicciFlat.proposition_7_3 h.isClosedEinstein h')

/-- Example: the round sphere `S⁶` is a closed nearly Kähler manifold with `Ric = 5`. -/
theorem isClosedNearlyKaehler_roundSphere : IsClosedNearlyKaehler (RoundSphere 6) :=
  ⟨inferInstance, UnitSphere.connectedSpace (n := 6) (by norm_num), _, inferInstance, _,
    inferInstance, UnitSphere.isRiemannianManifold (by norm_num),
    (hasCurvatureOne_roundSphere 6).hasLinkRicci, hasNearlyKaehler_roundSphere⟩

/-- **Proposition 7.3, second sentence.** -/
theorem thetaNK_le : thetaNK ≤ 1 - 1.1e-7 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨Z, _, _, _, h, h', rfl⟩
  exact h.linkRatio_le h'

/-- A nearly Kähler manifold of the set gives a lower bound of the supremum. -/
theorem linkRatio_le_thetaNK {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (h : IsClosedNearlyKaehler Z) (h' : ¬ IsClosedConstantCurvature 6 Z) :
    linkRatio 6 Z ≤ thetaNK := by
  refine le_csSup ⟨1 - 1.1e-7, ?_⟩ ⟨Z, _, _, ‹_›, h, h', rfl⟩
  rintro _ ⟨W, _, _, _, h, h', rfl⟩
  exact h.linkRatio_le h'

end
