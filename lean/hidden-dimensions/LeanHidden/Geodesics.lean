/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.GeodesicPolar
import Geomlib.Manifold.Riemannian.LaplacianComparison
import Geomlib.Manifold.Riemannian.Rauch
import LeanHidden.Common
import LeanHidden.Three.Quoted

/-!
# Bishop and Gromov, and the comparison of the Laplacian

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`. The two statements `BishopGromov n` and
`LaplacianComparison n` follow, for all `n`, from the theorem on geodesic polar coordinates,
`GeodesicPolarCoordinates n`, which is proved in `geomlib` (`geodesicPolarCoordinates`). Rauch's
theorem is `rauch` in `geomlib`.

## Main statements

* `GeodesicPolarCoordinates.bishopGromov`: the inequality of Bishop and Gromov.
* `GeodesicPolarCoordinates.laplacianComparison`: the comparison of the Laplacian.
* `bishopGromov`, `laplacianComparison`: the same without a hypothesis.
-/

open MetricMeasure

universe w

/-- **The inequality of Bishop and Gromov** for closed manifolds with `Ric ≥ 0`, from geodesic polar
coordinates. -/
theorem GeodesicPolarCoordinates.bishopGromov {n : ℕ} (h : GeodesicPolarCoordinates.{w} n) :
    BishopGromov.{w} n := by
  intro M _ _ _ hM p
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro r R s S _ _ _ _ _
    simp
  · obtain ⟨_, _, _, _, _, _, _, hRic⟩ := hM
    obtain ⟨e, he, hc, hR⟩ := h M p
    exact hc.isBishopGromovAt he hn hR hRic

/-- **The comparison of the Laplacian** for closed manifolds with `Ric ≥ 0`, from geodesic polar
coordinates. -/
theorem GeodesicPolarCoordinates.laplacianComparison {n : ℕ}
    (h : GeodesicPolarCoordinates.{w} n) : LaplacianComparison.{w} n := by
  intro hn M _ _ _ hM p u hu h0
  obtain ⟨_, _, _, _, _, _, _, hRic⟩ := hM
  obtain ⟨e, he, hc, hR⟩ := h M p
  exact hc.neg_integral_le_dirichlet he hn hR hRic hu h0

/-- **The inequality of Bishop and Gromov** for closed manifolds with `Ric ≥ 0`. -/
theorem bishopGromov (n : ℕ) : BishopGromov.{w} n := (geodesicPolarCoordinates n).bishopGromov

/-- **The comparison of the Laplacian** for closed manifolds with `Ric ≥ 0`. -/
theorem laplacianComparison (n : ℕ) : LaplacianComparison.{w} n :=
  (geodesicPolarCoordinates n).laplacianComparison
