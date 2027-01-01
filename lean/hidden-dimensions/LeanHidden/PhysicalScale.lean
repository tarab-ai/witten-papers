/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.ADE

/-!
# The size of the bound in units of the unification mass

Context (true and complete): pure mathematics and mathematical physics (spectral geometry, extra
dimensions in M-theory). Nothing here concerns cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 9. T. Friedmann and E. Witten,
*Unification scale, proton decay, and manifolds of `G₂` holonomy*, hep-th/0211269, have the two
equations `G_N = κ² / (8π V)` (4.4) and `κ² = α³ L³ / (4π M⁹)` (4.13). They are the hypotheses here,
and no other fact of physics is used. `G` is Newton's constant, `α` the unified coupling, `M` the
unification mass, `L` the number of the locus of the `SU(5)` singularity, `V` the volume of the
seven dimensions; units with `ħ = c = 1`.

## Main statements

* `volume_eq_of_friedmann_witten`: `V = α³ L³ / (32 π² G M⁹)`.
* `graviton_le`, `graviton_le_of_isNoncollapsedLimit`: with an `SU(5)` singularity
  `m₁ ≤ 6.932 (32 π² G M⁹ / (α³ L³))^{1/7}`, where `m₁ = √λ₁`.
* `graviton_scale`: for `α = 1/25`, `M = 2·10¹⁶ GeV`, `L = 8` the right side is `8.2·10¹⁶ GeV`.
-/

open MeasureTheory Set MetricMeasure
open scoped Quaternion

noncomputable section

universe w w'

/-- **The volume from Newton's constant and the unified coupling**: equations (4.4) and (4.13) of
Friedmann and Witten give `V = α³ L³ / (32 π² G M⁹)`. Here `κ₂` is `κ²`. -/
theorem volume_eq_of_friedmann_witten {G V κ₂ α L M : ℝ} (hG : 0 < G) (hV : 0 < V)
    (h1 : G = κ₂ / (8 * Real.pi * V)) (h2 : κ₂ = α ^ 3 * L ^ 3 / (4 * Real.pi * M ^ 9)) :
    V = α ^ 3 * L ^ 3 / (32 * Real.pi ^ 2 * G * M ^ 9) := by
  have hπ := Real.pi_pos
  have h3 : κ₂ = 8 * Real.pi * V * G := by
    rw [h1]
    field_simp
  have h4 : 8 * Real.pi * V * G = α ^ 3 * L ^ 3 / (4 * Real.pi * M ^ 9) := h3.symm.trans h2
  have h5 : 0 < 8 * Real.pi * V * G := by positivity
  have hM : M ≠ 0 := by
    rintro rfl
    rw [h4] at h5
    simp at h5
  field_simp at h4 ⊢
  linarith

/-- From a bound `m ≤ c` and the volume, a bound for the lowest mass `√λ₁`. -/
private theorem sqrt_le_of_massNumber_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {c α G M L : ℝ} (hα : 0 < α) (hG : 0 < G) (hM : 0 < M) (hL : 0 < L)
    (hV : (vol 7 X).real univ = α ^ 3 * L ^ 3 / (32 * Real.pi ^ 2 * G * M ^ 9))
    (h : massNumber 7 X ≤ c) : √(firstEigenvalue (vol 7 X)) ≤
      c * (32 * Real.pi ^ 2 * G * M ^ 9 / (α ^ 3 * L ^ 3)) ^ (1 / 7 : ℝ) := by
  have hπ := Real.pi_pos
  have h1 : 32 * Real.pi ^ 2 * G * M ^ 9 / (α ^ 3 * L ^ 3) = ((vol 7 X).real univ)⁻¹ := by
    rw [hV, inv_div]
  have h2 : 0 < (vol 7 X).real univ := by
    rw [hV]
    positivity
  rw [h1, Real.inv_rpow h2.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h2 _)]
  exact_mod_cast h

/-- The bound `6.932` at a singularity `ℝ³ × ℂ²/Γ` with `|Γ| = 5`. -/
private theorem massBound_five_le :
    massBound 7 * ((5 : ℕ) : ℝ) ^ (-(1 / 7) : ℝ) ≤ 6.932 := by
  have h := ade_table (5, 6.9317) (by simp)
  exact h.1.le.trans (by norm_num)

/-- **The lightest massive graviton with an `SU(5)` singularity**:
`m₁ ≤ 6.932 (32 π² G M⁹ / (α³ L³))^{1/7}`, `m₁ = √λ₁`. The facts about the space `X` are the
inequality of Bishop and Gromov at the singular point `p`, the form `ℝ³ × ℂ²/Γ`, `|Γ| = 5`, of the
singularity, and the two equations of Friedmann and Witten. -/
theorem graviton_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {p : X}
    (h : IsBishopGromovAt 7 (vol 7 X) p) {Γ : Subgroup (unitary ℍ[ℝ])} [Finite Γ]
    (hp : HasQuotientSingularity p (Γ.map leftAction)) (hΓ : Nat.card Γ = 5)
    {G κ₂ α L M : ℝ} (hG : 0 < G) (hα : 0 < α) (hM : 0 < M) (hL : 0 < L)
    (h1 : G = κ₂ / (8 * Real.pi * (vol 7 X).real univ))
    (h2 : κ₂ = α ^ 3 * L ^ 3 / (4 * Real.pi * M ^ 9)) :
    √(firstEigenvalue (vol 7 X)) ≤
      6.932 * (32 * Real.pi ^ 2 * G * M ^ 9 / (α ^ 3 * L ^ 3)) ^ (1 / 7 : ℝ) := by
  have hV : 0 < (vol 7 X).real univ := by
    refine measureReal_nonneg.lt_of_ne fun h0 => ?_
    rw [← h0, mul_zero, div_zero] at h1
    exact hG.ne' h1
  refine sqrt_le_of_massNumber_le hα hG hM hL (volume_eq_of_friedmann_witten hG hV h1 h2) ?_
  have h3 := formula_2_7_of_isBishopGromovAt h hp
  rw [hΓ] at h3
  exact h3.trans massBound_five_le

/-- The same for a non-collapsed limit `X` of closed manifolds with `Ric ≥ 0`, with Colding's
theorem as a named hypothesis. -/
theorem graviton_le_of_isNoncollapsedLimit {X : Type w'} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (colding : ColdingVolume.{w, w'} 7) (hX : IsNoncollapsedLimit.{w, w'} 7 X)
    {p : X} {Γ : Subgroup (unitary ℍ[ℝ])} [Finite Γ]
    (hp : HasQuotientSingularity p (Γ.map leftAction)) (hΓ : Nat.card Γ = 5)
    {G κ₂ α L M : ℝ} (hG : 0 < G) (hα : 0 < α) (hM : 0 < M) (hL : 0 < L)
    (h1 : G = κ₂ / (8 * Real.pi * (vol 7 X).real univ))
    (h2 : κ₂ = α ^ 3 * L ^ 3 / (4 * Real.pi * M ^ 9)) :
    √(firstEigenvalue (vol 7 X)) ≤
      6.932 * (32 * Real.pi ^ 2 * G * M ^ 9 / (α ^ 3 * L ^ 3)) ^ (1 / 7 : ℝ) := by
  have hV : 0 < (vol 7 X).real univ := by
    refine measureReal_nonneg.lt_of_ne fun h0 => ?_
    rw [← h0, mul_zero, div_zero] at h1
    exact hG.ne' h1
  refine sqrt_le_of_massNumber_le hα hG hM hL (volume_eq_of_friedmann_witten hG hV h1 h2) ?_
  have h3 := formula_2_7 colding hX hp
  rw [hΓ] at h3
  exact h3.trans massBound_five_le

/-- Newton's constant in `GeV⁻²`: the Planck mass is `1.22089·10¹⁹ GeV`. -/
def newtonConstant : ℝ := 1 / (1.22089 * 10 ^ 19) ^ 2

/-- **The size of the number**: for `α = 1/25`, `M = 2·10¹⁶ GeV` and `L = 8` the right side is
`8.2…·10¹⁶ GeV`, four times `M`. -/
theorem graviton_scale :
    6.932 * (32 * Real.pi ^ 2 * newtonConstant * (2 * 10 ^ 16) ^ 9 /
      ((1 / 25) ^ 3 * 8 ^ 3)) ^ (1 / 7 : ℝ) ∈ Ioo (8.22 * 10 ^ 16 : ℝ) (8.23 * 10 ^ 16) := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hG : 0 < newtonConstant := by
    rw [newtonConstant]
    positivity
  set y : ℝ := 32 * Real.pi ^ 2 * newtonConstant * (2 * 10 ^ 16) ^ 9 / ((1 / 25) ^ 3 * 8 ^ 3)
    with hy
  have hy0 : 0 < y := by positivity
  have h1 : (y ^ (1 / 7 : ℝ)) ^ 7 = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
    norm_num
  have h2 : 32 * (3.141592 : ℝ) ^ 2 * newtonConstant * (2 * 10 ^ 16) ^ 9 /
      ((1 / 25) ^ 3 * 8 ^ 3) ≤ y := by
    rw [hy]
    gcongr
  have h3 : y ≤ 32 * (3.141593 : ℝ) ^ 2 * newtonConstant * (2 * 10 ^ 16) ^ 9 /
      ((1 / 25) ^ 3 * 8 ^ 3) := by
    rw [hy]
    gcongr
  rw [newtonConstant] at h2 h3
  constructor
  · refine lt_of_pow_lt_pow_left₀ 7 (by positivity) ?_
    rw [mul_pow (6.932 : ℝ), h1]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h2 (by norm_num))
    norm_num
  · refine lt_of_pow_lt_pow_left₀ 7 (by norm_num) ?_
    rw [mul_pow (6.932 : ℝ), h1]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h3 (by norm_num)) ?_
    norm_num

end
