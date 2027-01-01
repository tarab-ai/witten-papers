/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.CutLocus
import Geomlib.Manifold.Riemannian.GeodesicComplete
import Geomlib.Manifold.Riemannian.HessianRiccati

/-!
# Geodesic polar coordinates

Context (true and complete): pure mathematics, Riemannian geometry.

## Main statement

* `geodesicPolarCoordinates`: on a complete connected Riemannian manifold every point has an
  exponential map; the cut locus has measure `0`; and the equation of Riccati holds along the
  geodesics from the point, up to the first conjugate point.
-/

universe w

/-- **Geodesic polar coordinates** (Gauss, Hopf and Rinow, Jacobi, Riccati). -/
theorem geodesicPolarCoordinates (n : ℕ) : GeodesicPolarCoordinates.{w} n := by
  intro M _ _ _ _ _ _ _ _ _ _ p
  obtain ⟨e, he⟩ := exists_isExpAt (n := n) p
  exact ⟨e, he, he.hasCutLocus, he.hasRiccati⟩
