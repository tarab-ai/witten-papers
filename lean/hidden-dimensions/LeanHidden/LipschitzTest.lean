import Geomlib.Spectral.LipschitzTest
import LeanHidden.OnePoint

/-!
# Lemma 4.1 as a bound for `m`

Context: pure mathematics (spectral geometry). Lemma 4.1 of the paper "One limit for the hidden
dimensions": `firstEigenvalue_le_of_map_le` in the library is the statement for `λ₁`, for every
metric space with a finite measure. Here is the consequence for the number `m`.
-/

open MeasureTheory Set MetricMeasure
open scoped NNReal

/-- **Lemma 4.1 for `m`**: if `f` is `1`-Lipschitz and `f_* vol` has a density `≤ a`, then
`m ≤ π a / V^{(n-1)/n}`. -/
theorem massNumber_le_of_map_le {n : ℕ} (hn : 0 < n) {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [IsFiniteMeasure (vol n X)] {f : X → ℝ}
    (hf : LipschitzWith 1 f) {a : ℝ≥0} (ha : (vol n X).map f ≤ a • volume) :
    massNumber n X ≤ Real.pi * a / (vol n X).real univ ^ ((n - 1) / n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rcases (measureReal_nonneg (μ := vol n X) (s := univ)).eq_or_lt with hV | hV
  · rw [massNumber, ← hV, Real.zero_rpow (by positivity), mul_zero]
    positivity
  have h0 : vol n X ≠ 0 := by
    intro h0
    rw [h0] at hV
    simp at hV
  have h1 := Real.sqrt_le_sqrt (firstEigenvalue_le_of_map_le h0 hf ha)
  rw [← mul_pow, ← div_pow, Real.sqrt_sq (by positivity)] at h1
  have h2 : (vol n X).real univ ^ ((n - 1) / n : ℝ) * (vol n X).real univ ^ (1 / n : ℝ) =
      (vol n X).real univ := by
    rw [← Real.rpow_add hV, ← add_div, sub_add_cancel, div_self hn', Real.rpow_one]
  rw [massNumber, le_div_iff₀ (by positivity), mul_assoc, mul_comm (_ ^ (1 / n : ℝ)), h2]
  rwa [← le_div_iff₀ hV]
