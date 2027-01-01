/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.CheegerYau
import LeanHidden.Three.Quoted

/-!
# The lower bound of Cheeger and Yau for the heat kernel

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns cryptography
or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 5.3, rule (R5), and Remark 3.8.

`CheegerYau n` (`LeanHidden/Three/Quoted.lean`) is a theorem: the general statement is
`IsClosedRicciNonneg.integral_integral_mul_euclideanHeatKernel_le` in `geomlib`.
-/

universe w

/-- **The lower bound of Cheeger and Yau for the heat kernel**: `CheegerYau n` holds for all
`n`. -/
theorem cheegerYau (n : ℕ) : CheegerYau.{w} n :=
  fun _ _ _ _ hM _ _ hφ _ _ ha hb hab hbb _ hτ =>
    hM.integral_integral_mul_euclideanHeatKernel_le hφ ha hb hab hbb hτ
