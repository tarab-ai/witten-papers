/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.ADE
import LeanHidden.Icosahedral
import LeanHidden.Octahedral

/-!
# The groups of the table of gauge groups

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns cryptography
or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 2.3, the table. A gauge group `SU(N)`,
`SO(2k)` or `E_k` belongs to a singularity `ℝ³ × ℂ²/Γ`, where the finite group `Γ` of unit
quaternions is

* cyclic of order `N` for `SU(N)`,
* binary dihedral of order `4 (k - 2)` for `SO(2k)`, `k ≥ 3`,
* the binary tetrahedral, octahedral and icosahedral group for `E₆`, `E₇` and `E₈`, of order `24`,
  `48` and `120`.

`ade_table` has the numbers; here are the groups.

## Main statements

* `card_binaryDihedral_sub_two`: the order `4 (k - 2)`.
* `adeRows`, `card_adeRows`: the rows of the table with their groups, and the orders.
* `massNumber_lt_of_mem_adeRows`: the bound of each row for a limit with such a singularity.

Quoted: `ColdingVolume`, as in `formula_2_7`.
-/

open MetricMeasure UnitQuaternion
open scoped Quaternion

noncomputable section

universe w w'

/-- The binary dihedral group of `SO(2k)` has the order `4 (k - 2)`. -/
theorem card_binaryDihedral_sub_two {k : ℕ} (hk : 2 < k) :
    Nat.card (binaryDihedral (k - 2)) = 4 * (k - 2) := by
  have : NeZero (k - 2) := ⟨by omega⟩
  exact card_binaryDihedral _

/-- The rows `SU(2)`, `SU(3)`, `SU(5)`, `SO(10)`, `E₆`, `E₇`, `E₈` of the table: the group, its
order and the bound for `m`. -/
def adeRows : List (Subgroup (unitary ℍ[ℝ]) × ℕ × ℝ) :=
  [(cyclic 2, 2, 7.9011), (cyclic 3, 3, 7.4564), (cyclic 5, 5, 6.9317),
    (binaryDihedral (5 - 2), 12, 6.1168), (binaryTetrahedral, 24, 5.5401),
    (binaryOctahedral, 48, 5.0178), (binaryIcosahedral, 120, 4.4022)]

/-- **The orders of the groups in the table.** -/
theorem card_adeRows : ∀ q ∈ adeRows, Nat.card q.1 = q.2.1 := by
  intro q hq
  simp only [adeRows, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact card_cyclic 2
  · exact card_cyclic 3
  · exact card_cyclic 5
  · exact card_binaryDihedral_sub_two (k := 5) (by norm_num)
  · exact card_binaryTetrahedral
  · exact card_binaryOctahedral
  · exact card_binaryIcosahedral

/-- The numbers of `adeRows` are those of `ade_table`. -/
theorem adeRows_numbers : ∀ q ∈ adeRows, 0 < q.2.1 ∧
    massBound 7 * (q.2.1 : ℝ) ^ (-(1 / 7) : ℝ) < q.2.2 := by
  intro q hq
  simp only [adeRows, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, (ade_table (_, _) (by simp)).1⟩

/-- **The table of Section 2.3 with its groups**: if a non-collapsed limit `X` of closed
7-manifolds with `Ric ≥ 0` has a singularity `ℝ³ × ℂ²/Γ` with the group `Γ` of a row, then `m(X)` is
smaller than the number in this row. -/
theorem massNumber_lt_of_mem_adeRows {X : Type w'} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (colding : ColdingVolume.{w, w'} 7) (hX : IsNoncollapsedLimit.{w, w'} 7 X)
    {p : X} {q : Subgroup (unitary ℍ[ℝ]) × ℕ × ℝ} (hq : q ∈ adeRows)
    (hp : HasQuotientSingularity p (q.1.map leftAction)) : massNumber 7 X < q.2.2 := by
  obtain ⟨h0, h1⟩ := adeRows_numbers q hq
  have h2 := card_adeRows q hq
  have : Finite q.1 := Nat.finite_of_card_ne_zero (h2.trans_ne h0.ne')
  have h3 := formula_2_7 colding hX hp
  rw [h2] at h3
  exact h3.trans_lt h1

end
