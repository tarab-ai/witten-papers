import Geomlib.Analysis.SpecialFunctions.RadialBessel
import Geomlib.Spectral.OnePoint
import LeanHidden.Common

/-!
# The bound with one point: the number `m` for metric spaces, and the value of the bound

Context: pure mathematics (spectral geometry). Section 2 of the paper "One limit for the hidden
dimensions". This file has the parts that need no manifold: `m` does not depend on the scale, the
bound of Theorem 2.1 from formula (2.2), and the value of `m*₇`.
-/

open MeasureTheory Set MetricMeasure
open scoped ENNReal NNReal

noncomputable section

theorem massBound_pos {n : ℕ} (hn : 0 < n) : 0 < massBound n :=
  mul_pos (besselZero_pos hn) (Real.rpow_pos_of_pos (omega_pos n) _)

theorem massNumber_nonneg (n : ℕ) (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    0 ≤ massNumber n X :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg measureReal_nonneg _)

/-- The number `m` does not depend on the scale; `V` and `λ₁` change by `cⁿ` and `c⁻²`. -/
theorem massNumber_of_homothety {n : ℕ} (hn : 0 < n) {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ Y) {c : ℝ} (hc : 0 < c) (h : ∀ x y, dist (e x) (e y) = c * dist x y) :
    (vol n Y).real univ = c ^ n * (vol n X).real univ ∧
      firstEigenvalue (vol n Y) = firstEigenvalue (vol n X) / c ^ 2 ∧
      massNumber n Y = massNumber n X := by
  have h1 := vol_real_univ_of_homothety e hc h n
  have h2 := firstEigenvalue_vol_of_homothety e hc h n
  refine ⟨h1, h2, ?_⟩
  rw [massNumber, massNumber, h1, h2, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hc.le,
    Real.mul_rpow (by positivity) measureReal_nonneg, one_div,
    Real.pow_rpow_inv_natCast hc.le hn.ne']
  field_simp

/-- An upper bound for `λ₁` as a bound for `m`. -/
theorem massNumber_le_of_firstEigenvalue_le {n : ℕ} (hn : 0 < n) {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : vol n X ≠ 0 → IsFiniteMeasure (vol n X) → firstEigenvalue (vol n X) ≤
      c ^ 2 * (d / (vol n X).real univ) ^ (2 / n : ℝ)) :
    massNumber n X ≤ c * d ^ (1 / n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rcases (measureReal_nonneg (μ := vol n X) (s := univ)).eq_or_lt with hV | hV
  · rw [massNumber, ← hV, Real.zero_rpow (by positivity), mul_zero]
    positivity
  have h0 : vol n X ≠ 0 := by
    intro h0
    rw [h0] at hV
    simp at hV
  have h1 : IsFiniteMeasure (vol n X) := ⟨by
    by_contra! h1
    rw [measureReal_def, top_le_iff.1 h1] at hV
    simp at hV⟩
  have h2 : (d / (vol n X).real univ) ^ (2 / n : ℝ) =
      ((d / (vol n X).real univ) ^ (1 / n : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have h3 := Real.sqrt_le_sqrt (h h0 h1)
  rw [h2, ← mul_pow, Real.sqrt_sq (by positivity)] at h3
  calc massNumber n X ≤ c * (d / (vol n X).real univ) ^ (1 / n : ℝ) *
        (vol n X).real univ ^ (1 / n : ℝ) := by
        rw [massNumber]
        gcongr
    _ = c * d ^ (1 / n : ℝ) := by
        rw [mul_assoc, ← Real.mul_rpow (by positivity) hV.le, div_mul_cancel₀ _ hV.ne']

/-- **Theorem 2.1 from formula (2.2)**: the only facts about the space `X` are formula (2.2) with a
function `θ ≤ 1` that does not increase, and the triangle inequality. -/
theorem massNumber_le_of_hasRadialProfile {n : ℕ} (hn : 0 < n) {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : X} {θ : ℝ → ℝ}
    (h : HasRadialProfile n (vol n X) p θ) (h1 : ∀ r, 0 < r → θ r ≤ 1) :
    massNumber n X ≤ massBound n := by
  refine massNumber_le_of_firstEigenvalue_le hn (besselZero_pos hn).le (omega_pos n).le
    fun h2 _ => ?_
  simpa using firstEigenvalue_le_of_hasRadialProfile hn h h1 h2

/-- `(m*₇)⁷ = j₇⁷ · 16 π³ / 105`. -/
theorem massBound_seven_pow : massBound 7 ^ 7 = besselZero 7 ^ 7 * (16 * Real.pi ^ 3 / 105) := by
  have h1 : (omega 7 ^ (1 / (7 : ℕ) : ℝ)) ^ 7 = omega 7 := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (omega_pos 7).le (by norm_num)
  rw [massBound, mul_pow, h1, omega_seven]

/-- The value of `m*₇`. -/
theorem massBound_seven : massBound 7 ∈ Ioo (8.72345878 : ℝ) 8.72345879 := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  obtain ⟨hj1, hj2⟩ := besselZero_seven
  have h0 := (massBound_pos (n := 7) (by norm_num)).le
  have hj0 : 0 < besselZero 7 := besselZero_pos (by norm_num)
  constructor
  · refine lt_of_pow_lt_pow_left₀ 7 h0 ?_
    rw [massBound_seven_pow]
    calc (8.72345878 : ℝ) ^ 7 <
        6.9879320005 ^ 7 * (16 * 3.14159265358979323846 ^ 3 / 105) := by norm_num
      _ ≤ besselZero 7 ^ 7 * (16 * Real.pi ^ 3 / 105) := by gcongr
  · refine lt_of_pow_lt_pow_left₀ 7 (by norm_num) ?_
    rw [massBound_seven_pow]
    calc besselZero 7 ^ 7 * (16 * Real.pi ^ 3 / 105) ≤
        6.9879320006 ^ 7 * (16 * 3.14159265358979323847 ^ 3 / 105) := by gcongr
      _ < (8.72345879 : ℝ) ^ 7 := by norm_num
