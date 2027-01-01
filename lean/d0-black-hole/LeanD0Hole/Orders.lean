import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Orders in the temperature

The terms of the expansion are labelled by a loop number `L ≥ 1` and two numbers `k`, `j`, and the order `n` is
determined by `9 (L - 1) + 6 k + 12 j = 3 (n - 3)`. All solutions with `n = 3, 4, 5, 6` are listed: one for `n = 3`,
none for `n = 4`, one for `n = 5`, one for `n = 6`. For a free energy `A * T ^ ((14 + 3 n) / 5)` the energy
`F - T F'` is computed.
-/

namespace D0Hole

/-- The equation between the loop number `L`, the numbers `k`, `j` and the order `n`. -/
def IsOrder (L k j : ℕ) (n : ℤ) : Prop :=
  9 * ((L : ℤ) - 1) + 6 * k + 12 * j = 3 * (n - 3)

/-- For `L ≥ 1` the order is at least `3`. -/
theorem three_le_of_isOrder {L k j : ℕ} {n : ℤ} (hL : 1 ≤ L) (h : IsOrder L k j n) : 3 ≤ n := by
  unfold IsOrder at h; omega

/-- Order `3`: only `(L, k, j) = (1, 0, 0)`. -/
theorem isOrder_three_iff {L k j : ℕ} (hL : 1 ≤ L) :
    IsOrder L k j 3 ↔ L = 1 ∧ k = 0 ∧ j = 0 := by
  unfold IsOrder; omega

/-- Order `4` does not occur. -/
theorem not_isOrder_four {L k j : ℕ} (hL : 1 ≤ L) : ¬ IsOrder L k j 4 := by
  unfold IsOrder; omega

/-- Order `5`: only `(L, k, j) = (1, 1, 0)`. -/
theorem isOrder_five_iff {L k j : ℕ} (hL : 1 ≤ L) :
    IsOrder L k j 5 ↔ L = 1 ∧ k = 1 ∧ j = 0 := by
  unfold IsOrder; omega

/-- Order `6`: only `(L, k, j) = (2, 0, 0)`. -/
theorem isOrder_six_iff {L k j : ℕ} (hL : 1 ≤ L) :
    IsOrder L k j 6 ↔ L = 2 ∧ k = 0 ∧ j = 0 := by
  unfold IsOrder; omega

/-- The energy `F - T F'` that belongs to a free energy `F`. -/
noncomputable def energy (F : ℝ → ℝ) (T : ℝ) : ℝ := F T - T * deriv F T

/-- If `F T = A * T ^ a` for all `T > 0`, then `F - T F' = (1 - a) * A * T ^ a` for `T > 0`. -/
theorem energy_of_rpow {F : ℝ → ℝ} {A a : ℝ} (hF : ∀ t, 0 < t → F t = A * t ^ a) {T : ℝ}
    (hT : 0 < T) : energy F T = (1 - a) * A * T ^ a := by
  have h1 : F =ᶠ[nhds T] fun t => A * t ^ a := by
    filter_upwards [lt_mem_nhds hT] with t ht using hF t ht
  have h2 : deriv F T = A * (a * T ^ (a - 1)) := by
    rw [h1.deriv_eq]
    exact ((Real.hasDerivAt_rpow_const (Or.inl hT.ne')).const_mul A).deriv
  have h3 : T * T ^ (a - 1) = T ^ a := by
    rw [Real.rpow_sub_one hT.ne']; field_simp
  rw [energy, h2, hF T hT]
  linear_combination (-(A * a)) * h3

/-- If `F_n T = A_n * T ^ ((14 + 3 n) / 5)` for `T > 0`, then
`F_n - T F_n' = -((9 + 3 n) / 5) * A_n * T ^ ((14 + 3 n) / 5)`. -/
theorem energy_order {F : ℝ → ℝ} {A n : ℝ} (hF : ∀ t, 0 < t → F t = A * t ^ ((14 + 3 * n) / 5))
    {T : ℝ} (hT : 0 < T) :
    energy F T = -((9 + 3 * n) / 5) * A * T ^ ((14 + 3 * n) / 5) := by
  rw [energy_of_rpow hF hT]; ring

/-- The exponents `(14 + 3 n) / 5` for `n = 0, 3, 5, 6`. -/
theorem order_exponents :
    ((14 + 3 * 0) / 5 : ℝ) = 14 / 5 ∧ ((14 + 3 * 3) / 5 : ℝ) = 23 / 5 ∧
      ((14 + 3 * 5) / 5 : ℝ) = 29 / 5 ∧ ((14 + 3 * 6) / 5 : ℝ) = 32 / 5 := by
  norm_num

end D0Hole
