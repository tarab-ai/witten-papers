/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.SpherePairNearlyKaehler
import LeanHidden.G2.Table

/-!
# The known nearly Kähler manifolds and the bound `8.2416`

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 7, the paragraph "The known nearly Kähler
links" before Proposition 7.3. The homogeneous nearly Kähler metric of `S³ × S³` has the density
`10 π / (27 √3) = 0.67177…`, so the set in the definition of `Θ_NK` is not empty and
`Θ_NK ≥ 10 π / (27 √3)`. The densities `15/32`, `5/8`, `10 π / (27 √3)`, `0.5929`, `0.5752` give the
bounds `7.8286`, `8.1570`, `8.2416`, `8.0958`, `8.0608`. If no nearly Kähler manifold has a larger
density than `S³ × S³`, then every singular limit has `m < 8.2416`.

The manifold `SpherePair` and its volume are in `Geomlib.Spectral.SpherePairNearlyKaehler`. The
densities `15/32` of `SU(3)/T²`, `5/8` of `ℂP³` and the numerical densities `0.5929`, `0.5752` are
numbers here: that they are the volumes of nearly Kähler manifolds is not in this file.

## What is quoted

For `IsSingularG2Limit.massNumber_lt_of_known`, as for `IsSingularG2Limit.massNumber_le`:
`ColdingVolumePointed`, `CheegerColdingEigenvalue`, `AndersonRegular`, `TangentConeIsCone`,
`CheegerNaber`, `AndersonCone`, `CalabiYauConeVolume`. Nothing for the other statements.

## Main statements

* `isClosedNearlyKaehler_spherePair`: `S³ × S³` is in the class `IsClosedNearlyKaehler`, and it is
  not of constant curvature (`SpherePair.not_isClosedConstantCurvature`).
* `le_thetaNK`, `lt_massBound_mul_thetaNK_rpow`: `Θ_NK ≥ 10 π / (27 √3)`, `8.2415 < m*₇ Θ_NK^{1/7}`.
* `known_link_numbers`: **the numbers of the paragraph**.
* `thetaNK_eq_of_known`, `IsSingularG2Limit.massNumber_lt_of_known`: **the last sentence**.
-/

open MeasureTheory Set MetricMeasure

noncomputable section

/-! ### The manifold `S³ × S³` -/

/-- **`S³ × S³` with its homogeneous nearly Kähler metric** is a closed nearly Kähler manifold with
`Ric = 5`. -/
theorem isClosedNearlyKaehler_spherePair : IsClosedNearlyKaehler SpherePair :=
  ⟨inferInstance, inferInstance, SpherePair.hasRiemannianStructure⟩

/-- **The set in the definition of `Θ_NK` is not empty.** -/
theorem nonempty_thetaNK_set : {θ : ℝ | ∃ (Z : Type) (_ : MetricSpace Z) (_ : MeasurableSpace Z)
    (_ : BorelSpace Z), IsClosedNearlyKaehler Z ∧ ¬ IsClosedConstantCurvature 6 Z ∧
      θ = linkRatio 6 Z}.Nonempty :=
  ⟨_, SpherePair, _, _, inferInstance, isClosedNearlyKaehler_spherePair,
    SpherePair.not_isClosedConstantCurvature, rfl⟩

/-- **`Θ_NK ≥ 10 π / (27 √3)`.** -/
theorem le_thetaNK : 10 * Real.pi / (27 * √3) ≤ thetaNK := by
  rw [← SpherePair.linkRatio_eq]
  exact linkRatio_le_thetaNK isClosedNearlyKaehler_spherePair
    SpherePair.not_isClosedConstantCurvature

/-! ### The numbers -/

/-- `m < m*₇ d^{1/7}` follows from `m¹⁴ < d² j¹⁴ ω₇²`. -/
theorem lt_massBound_seven_mul_rpow {d m : ℝ} (hd : 0 ≤ d)
    (h : m ^ 14 < d ^ 2 * (besselZero 7 ^ 14 * omega 7 ^ 2)) :
    m < massBound 7 * d ^ (1 / 7 : ℝ) := by
  have h0 : 0 ≤ massBound 7 * d ^ (1 / 7 : ℝ) :=
    mul_nonneg (massBound_pos (by norm_num)).le (Real.rpow_nonneg hd _)
  refine lt_of_pow_lt_pow_left₀ 14 h0 (lt_of_lt_of_eq h ?_)
  have key : ∀ a : ℝ, 0 ≤ a → (a ^ (1 / 7 : ℝ)) ^ 14 = a ^ 2 := fun a ha => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, ← Real.rpow_natCast]
    norm_num
  have h3 : massBound 7 = besselZero 7 * omega 7 ^ (1 / 7 : ℝ) := by
    rw [massBound]
    norm_num
  rw [h3, mul_pow, mul_pow, key d hd, key (omega 7) (omega_pos 7).le]
  ring

/-- Bounds of `j¹⁴ ω₇²`. -/
private theorem pow_bounds :
    6.9879320005 ^ 14 * (16 * 3.1415926535 ^ 3 / 105) ^ 2 < besselZero 7 ^ 14 * omega 7 ^ 2 ∧
      besselZero 7 ^ 14 * omega 7 ^ 2 <
        6.9879320006 ^ 14 * (16 * 3.1415926536 ^ 3 / 105) ^ 2 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have h3 : (3.1415926535 : ℝ) < Real.pi := by linarith
  have h4 : Real.pi < 3.1415926536 := by linarith
  have h5 := besselZero_seven.1
  have h6 := besselZero_seven.2
  have h7 := besselZero_pos (n := 7) (by norm_num)
  rw [omega_seven]
  constructor <;> gcongr

/-- Two-sided bounds of `m*₇ d^{1/7}` from bounds of `d²`. -/
private theorem bounds_of_sq {d a b c e : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b)
    (h1 : c ≤ d ^ 2) (h2 : d ^ 2 ≤ e)
    (h3 : a ^ 14 < c * (6.9879320005 ^ 14 * (16 * 3.1415926535 ^ 3 / 105) ^ 2))
    (h4 : e * (6.9879320006 ^ 14 * (16 * 3.1415926536 ^ 3 / 105) ^ 2) < b ^ 14) :
    a < massBound 7 * d ^ (1 / 7 : ℝ) ∧ massBound 7 * d ^ (1 / 7 : ℝ) < b := by
  obtain ⟨h5, h6⟩ := pow_bounds
  have h7 : 0 < besselZero 7 ^ 14 * omega 7 ^ 2 := lt_trans (by norm_num) h5
  have h8 : 0 ≤ e := (sq_nonneg d).trans h2
  refine ⟨lt_massBound_seven_mul_rpow hd (h3.trans_le ?_),
    massBound_seven_mul_rpow_lt hd hb (lt_of_le_of_lt ?_ h4)⟩
  · gcongr
  · gcongr

/-- **The bounds for the known nearly Kähler manifolds**: the densities `15/32`, `5/8`,
`10 π / (27 √3)`, `0.5929`, `0.5752` give `7.8286`, `8.1570`, `8.2416`, `8.0958`, `8.0608`, rounded
up in the last digit. -/
theorem known_link_numbers :
    (7.8285 < massBound 7 * (15 / 32 : ℝ) ^ (1 / 7 : ℝ) ∧
      massBound 7 * (15 / 32 : ℝ) ^ (1 / 7 : ℝ) < 7.8286) ∧
    (8.1569 < massBound 7 * (5 / 8 : ℝ) ^ (1 / 7 : ℝ) ∧
      massBound 7 * (5 / 8 : ℝ) ^ (1 / 7 : ℝ) < 8.1570) ∧
    (8.2415 < massBound 7 * (10 * Real.pi / (27 * √3)) ^ (1 / 7 : ℝ) ∧
      massBound 7 * (10 * Real.pi / (27 * √3)) ^ (1 / 7 : ℝ) < 8.2416) ∧
    (8.0957 < massBound 7 * (0.5929 : ℝ) ^ (1 / 7 : ℝ) ∧
      massBound 7 * (0.5929 : ℝ) ^ (1 / 7 : ℝ) < 8.0958) ∧
    (8.0607 < massBound 7 * (0.5752 : ℝ) ^ (1 / 7 : ℝ) ∧
      massBound 7 * (0.5752 : ℝ) ^ (1 / 7 : ℝ) < 8.0608) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact bounds_of_sq (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
  · exact bounds_of_sq (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
  · obtain ⟨h1, h2⟩ := SpherePair.ratio_bounds
    exact bounds_of_sq (c := 0.671777 ^ 2) (e := 0.671778 ^ 2) (by positivity)
      (by norm_num) (by gcongr) (by gcongr) (by norm_num) (by norm_num)
  · exact bounds_of_sq (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
  · exact bounds_of_sq (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)

/-- **`8.2415 < m*₇ Θ_NK^{1/7}`.** -/
theorem lt_massBound_mul_thetaNK_rpow : 8.2415 < massBound 7 * thetaNK ^ (1 / 7 : ℝ) := by
  refine known_link_numbers.2.2.1.1.trans_le ?_
  have h := le_thetaNK
  have h1 := massBound_pos (n := 7) (by norm_num)
  gcongr

/-! ### If there are no others -/

/-- If no nearly Kähler manifold of the class has a larger density than `S³ × S³`, then
`Θ_NK = 10 π / (27 √3)`. -/
theorem thetaNK_eq_of_known
    (known : ∀ (Z : Type) [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z],
      IsClosedNearlyKaehler Z → ¬ IsClosedConstantCurvature 6 Z →
        linkRatio 6 Z ≤ 10 * Real.pi / (27 * √3)) :
    thetaNK = 10 * Real.pi / (27 * √3) := by
  refine le_antisymm (Real.sSup_le ?_ (by positivity)) le_thetaNK
  rintro _ ⟨Z, _, _, _, h, h', rfl⟩
  exact known Z h h'

/-- **The last sentence of the paragraph**: if no nearly Kähler manifold of the class has a larger
density than `S³ × S³`, then every singular limit has `m < 8.2416`. -/
theorem IsSingularG2Limit.massNumber_lt_of_known (colding : ColdingVolumePointed.{0, 0} 7)
    (cheeger_colding : CheegerColdingEigenvalue.{0, 0} 7) (regular : AndersonRegular.{0, 0} 7)
    (cone : TangentConeIsCone.{0, 0} 7) (cheeger_naber : CheegerNaber.{0, 0} 7)
    (anderson : AndersonCone.{0, 0} 7) (calabi_yau : CalabiYauConeVolume)
    (known : ∀ (Z : Type) [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z],
      IsClosedNearlyKaehler Z → ¬ IsClosedConstantCurvature 6 Z →
        linkRatio 6 Z ≤ 10 * Real.pi / (27 * √3))
    {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (h : IsSingularG2Limit X) :
    massNumber 7 X < 8.2416 := by
  have h1 := h.massNumber_le colding cheeger_colding regular cone cheeger_naber anderson calabi_yau
  have h2 : (16 / 27 : ℝ) ≤ 10 * Real.pi / (27 * √3) :=
    le_trans (by norm_num) SpherePair.ratio_bounds.1.le
  rw [thetaNK_eq_of_known known, max_eq_right h2] at h1
  exact h1.trans_lt known_link_numbers.2.2.1.2

end
