/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Tensor
import Geomlib.Spectral.FirstEigenvalue

/-!
# Nearly Kähler manifolds, and the curvature of links of Ricci-flat cones

Context (true and complete): pure mathematics, Riemannian geometry.

`Z` is a smooth Riemannian manifold of dimension `n`. The metric cone over `Z` is Ricci-flat if and
only if `Ric = n - 1`, and it is flat if and only if all sectional curvatures of `Z` are `1`.

## Main definitions

* `twoForm n Z J`: the two-form `ω(u, v) = ⟪J u, v⟫` of a field `J` of endomorphisms.
* `HasNearlyKaehler n Z`: `Z` has a strictly nearly Kähler structure.
* `HasLinkRicci n Z`: `Ric = n - 1`.
* `HasCurvatureOne n Z`: all sectional curvatures are `1`.
* `linkRatio m Z`: the volume of `Z`, divided by that of the unit sphere `S^m`.
-/

open Set Metric Module Bundle Manifold MetricMeasure
open scoped Manifold ContDiff

noncomputable section

section structures

variable (n : ℕ) (Z : Type*) [MetricSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Z]
  [IsManifold (𝓡 n) ∞ Z] [RiemannianBundle fun x : Z => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : Z => TangentSpace (𝓡 n) x]

/-- The two-form `ω(u, v) = ⟪J u, v⟫`. -/
def twoForm (J : ∀ x : Z, TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x) (x : Z)
    (a : Fin 2 → TangentSpace (𝓡 n) x) : ℝ := inner ℝ (J x (a 0)) (a 1)

/-- A (strictly) **nearly Kähler** structure: a smooth orthogonal almost complex structure `J` such
that `ω(u, v) = ⟪J u, v⟫` has `(∇_u ω)(u, v) = 0` for all `u`, `v`, and `∇ω ≠ 0`. -/
def HasNearlyKaehler : Prop :=
  ∃ J : ∀ x : Z, TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x,
    (∀ x u, J x (J x u) = -u) ∧ (∀ x u, ‖J x u‖ = ‖u‖) ∧
    (∀ X : ∀ x : Z, TangentSpace (𝓡 n) x,
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) Z)) →
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, J x (X x)⟩ : TangentBundle (𝓡 n) Z))) ∧
    (∀ (x : Z) (u v : TangentSpace (𝓡 n) x), nablaAt (𝓡 n) (twoForm n Z J) x ![u, u, v] = 0) ∧
    ∃ (x : Z) (a : Fin 3 → TangentSpace (𝓡 n) x), nablaAt (𝓡 n) (twoForm n Z J) x a ≠ 0

/-- The Ricci tensor is `n - 1` times the metric. This is the condition that the cone `C(Z)` is
Ricci-flat. -/
def HasLinkRicci : Prop :=
  ∀ (x : Z) (u v : TangentSpace (𝓡 n) x), ricciAt (𝓡 n) x u v = (n - 1 : ℝ) * inner ℝ u v

/-- All sectional curvatures are equal to `1`, as in `IsClosedConstantCurvature`. -/
def HasCurvatureOne : Prop :=
  ∀ (x : Z) (u v : TangentSpace (𝓡 n) x),
    riemannAt (𝓡 n) x ![u, v, u, v] = ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2

end structures

/-- `vol(Z) / vol(S^m)`. -/
def linkRatio (m : ℕ) (Z : Type*) [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] : ℝ :=
  (vol m Z).real univ / (vol m (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).real univ

end
