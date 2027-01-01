import Geomlib.Analysis.SpecialFunctions.RadialBessel
import Geomlib.Manifold.Riemannian.OneDimensional
import Geomlib.Spectral.Circle
import LeanHidden.Common

/-!
# The bound with one point in dimension one

Context: pure mathematics (spectral geometry). Section 2 of the paper "One limit for the hidden
dimensions". A closed manifold of dimension `1` is a circle, and its number `m` is `m*₁ = 2π`.
-/

open MeasureTheory Set MetricMeasure
open scoped Real

theorem massBound_one : massBound 1 = 2 * π := by
  rw [massBound, besselZero_one, omega_one, Nat.cast_one, div_one, Real.rpow_one, mul_comm]

/-- **Theorem 2.1**, equality for the circle. -/
theorem massNumber_addCircle {L : ℝ} [hL : Fact (0 < L)] :
    massNumber 1 (AddCircle L) = massBound 1 := by
  have hL0 : 0 < L := hL.out
  rw [massBound_one, massNumber, firstEigenvalue_addCircle, vol_real_univ_addCircle,
    Real.sqrt_sq (by positivity), Nat.cast_one, div_one, Real.rpow_one, div_mul_cancel₀ _ hL0.ne']

/-- **Theorem 2.1**, equality for `n = 1`. -/
theorem massNumber_eq_massBound_one {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (hM : IsClosedRicciNonneg 1 M) : massNumber 1 M = massBound 1 := by
  obtain ⟨L, hL, ⟨e⟩⟩ := nonempty_isometryEquiv_addCircle hM
  have : Fact (0 < L) := ⟨hL⟩
  rw [← massNumber_addCircle (L := L), massNumber, massNumber, firstEigenvalue_vol_congr e,
    vol_real_univ_congr e]
