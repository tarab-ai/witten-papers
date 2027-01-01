/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Quotient
import Geomlib.Crystallographic.Trace
import LeanHidden.Common

/-!
# The number `m` of a flat orbifold

Context (true and complete): pure mathematics, spectral geometry of flat orbifolds. Nothing here
concerns cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 3, Theorem 3.1 and Corollary 3.2. A flat
orbifold is `O = ℝⁿ / Γ` with a crystallographic group `Γ`; fixed points are allowed. `O` is a
compact metric space, so the number `m(O) = √λ₁ V^{1/n}` is defined in `LeanHidden/Common.lean` by
the infimum of the Rayleigh quotients and the Hausdorff measure. Here it is proved to be the number
which is computed from the list of the eigenvalues of the Laplace operator on the `Γ`-invariant
functions and from the volume of a fundamental domain. Nothing is assumed.

## Main statements

* `FlatOrbifold.massNumber_orbifold`: the two numbers are equal.
* `FlatOrbifold.massNumber_le`: Corollary 3.2. Theorem 3.1 is `FlatOrbifold.trace_formula` and
  `FlatOrbifold.trace_inequality` in `Geomlib/Crystallographic/Trace.lean`.
-/

open Module Real
open scoped SchwartzMap FourierTransform ComplexOrder

namespace FlatOrbifold

variable {n : ℕ} (Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)))
  [IsCrystallographic Γ]

/-- **The number `m` of the metric measure space `ℝⁿ / Γ`** is the number `√λ₁ V^(1/n)` with the
eigenvalue `λ₁` from the list and the volume `V` of a fundamental domain. -/
theorem massNumber_orbifold (hn : n ≠ 0) : massNumber n (Orbifold Γ) = mass Γ := by
  rw [massNumber, firstEigenvalue_orbifold Γ hn, vol_real_univ_orbifold, mass,
    finrank_euclideanSpace_fin]

/-- **Corollary 3.2** (Cohn and Elkies, for flat orbifolds). -/
theorem massNumber_le (hn : n ≠ 0) {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) (hpos : ∀ x, 0 ≤ 𝓕 f x) (h0 : 0 < 𝓕 f 0) {r : ℝ}
    (hr : 0 ≤ r) (hneg : ∀ x, r ≤ ‖x‖ → f x ≤ 0) :
    massNumber n (Orbifold Γ) ≤ 2 * π * r * ((f 0).re / (𝓕 f 0).re) ^ (1 / n : ℝ) := by
  have : NeZero n := ⟨hn⟩
  rw [massNumber_orbifold Γ hn]
  simpa using mass_le Γ hf hpos h0 hr hneg

end FlatOrbifold
