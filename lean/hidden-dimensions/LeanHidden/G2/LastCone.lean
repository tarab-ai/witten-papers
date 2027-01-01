/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.KillingHopf
import LeanHidden.G2.ConeVolume
import LeanHidden.G2.TangentCones

/-!
# Theorem 7.1 (ii) without the holonomy group

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 7.1 (ii). From a singular point of a limit
of closed manifolds with holonomy group `G₂` one reaches, by repeated passage to tangent cones, a
cone `ℝᵏ × C(Z)`, `k ≤ 3`, where `Z` is a closed Einstein manifold that does not have the volume of
the sphere. The density of the point is at most `vol(Z) / vol(S^{6-k})`, and for `k = 3` this is at
most `1/2`. The rows of the table for `k ≤ 2` need the holonomy group.

## What is quoted

* `ColdingVolumePointed`, `AndersonRegular`, `TangentConeIsCone`, `CheegerNaber`, `AndersonCone`.

## Main statements

* `HasCurvatureOne.linkRatio_le_half`: a closed manifold of curvature `1` that has not the volume of
  the sphere has at most half of it.
* `IsG2Limit.exists_einstein_cone`: the last cone.
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure
open scoped ENNReal Topology Manifold ContDiff

noncomputable section

/-- **A closed manifold of curvature `1`** that has less than the volume of the sphere has at most
half of it: it is `S^m / Γ`. -/
theorem HasCurvatureOne.linkRatio_le_half {m : ℕ}
    (hm : 2 ≤ m) {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    [ConnectedSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Z] [IsManifold (𝓡 m) ∞ Z]
    [RiemannianBundle fun x : Z => TangentSpace (𝓡 m) x]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      fun x : Z => TangentSpace (𝓡 m) x] [IsRiemannianManifold (𝓡 m) Z]
    (h : HasCurvatureOne m Z) (h1 : linkRatio m Z < 1) : linkRatio m Z ≤ 1 / 2 := by
  obtain ⟨Γ, q, _, hq, -⟩ := killingHopfSphere m Z hm h
  have h2 := hq.linkRatio_eq (by omega)
  have h3 : 0 < Nat.card Γ := Nat.card_pos
  have h4 : Nat.card Γ ≠ 1 := fun h4 => by
    rw [h2, h4] at h1
    norm_num at h1
  have h5 : (2 : ℝ) ≤ Nat.card Γ := by exact_mod_cast (by omega : 2 ≤ Nat.card Γ)
  rw [h2, one_div]
  exact inv_anti₀ two_pos h5

variable {X : Type} [MetricSpace X]

/-- **Theorem 7.1 (ii) without the holonomy group**: from a singular point `x` of density `d`
one reaches a cone `ℝᵏ × C(Z)`, `k ≤ 3`, with a closed Einstein manifold `Z` of dimension `6 - k`,
`Ric = 5 - k`, that does not have the volume of the sphere, and `d ≤ vol(Z) / vol(S^{6-k})`. For
`k = 3` this is at most `1/2`. -/
theorem IsG2Limit.exists_einstein_cone (colding : ColdingVolumePointed.{0, 0} 7)
    (regular : AndersonRegular.{0, 0} 7) (cone : TangentConeIsCone.{0, 0} 7)
    (cheeger_naber : CheegerNaber.{0, 0} 7) (anderson : AndersonCone.{0, 0} 7)
    {x₀ x : X} [MeasurableSpace X]
    [BorelSpace X] (h : IsG2Limit X x₀) (hx : ¬ IsRegularPoint 7 x) {d : ℝ}
    (hd : HasDensityAt 7 (vol 7 X) x d) :
    ∃ (k : ℕ) (Y : Type) (_ : MetricSpace Y) (y : Y) (Z : Type) (_ : MetricSpace Z)
      (_ : MeasurableSpace Z) (_ : BorelSpace Z), k ≤ 3 ∧ IsIteratedCone x Y y ∧
      ¬ IsRegularPoint 7 y ∧ IsConeProduct k Z y ∧ IsClosedEinstein (6 - k) (5 - k) Z ∧
      d ≤ linkRatio (6 - k) Z ∧ linkRatio (6 - k) Z ≤ 1 - gap ∧
      (k = 3 → linkRatio (6 - k) Z ≤ 1 / 2) := by
  obtain ⟨k, Y, _, _, _, y, Z, _, φ, d', hk, h1, h2, h3, h4, h5, h6, h7⟩ :=
    h.exists_last_cone colding regular cone cheeger_naber hx hd
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  obtain ⟨M, _, _, _, p, f, v, hM, h8⟩ := (h.of_point x).of_isIteratedCone h1
  have hkm : k + (6 - k) + 1 = 7 := by omega
  -- `Z` is a closed Einstein manifold
  have hZ : IsClosedEinstein (6 - k) (5 - k) Z := by
    have h9 := (anderson M p Y y f v k (6 - k) Z φ hkm (by omega) h8 h2 h4).1
    have h10 : (((6 - k : ℕ) : ℝ) - 1) = 5 - k := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rwa [h10] at h9
  have hlink : linkRatio (6 - k) Z = d' := by
    obtain ⟨_, -, _, _, _, _, i5, -⟩ := hZ
    rw [← h5 1 one_pos]
    exact (IsConeParam.ballRatio_eq hkm (by omega)
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, i5, trivial⟩ h2 one_pos).symm
  refine ⟨k, Y, inferInstance, y, Z, inferInstance, inferInstance, inferInstance, hk, h1, h3,
    ⟨φ, h2⟩, hZ, h6.trans_eq hlink.symm, hlink.trans_le h7, fun hk3 => ?_⟩
  subst hk3
  have h9 : linkRatio 3 Z < 1 := hlink.trans_lt (by linarith [gap_pos])
  obtain ⟨_, _, _, _, _, _, _, hRic⟩ := hZ
  refine HasCurvatureOne.linkRatio_le_half (by norm_num) (Z := Z) ?_ h9
  refine HasLinkRicci.hasCurvatureOne fun x u v => (hRic x u v).trans ?_
  norm_num

end
