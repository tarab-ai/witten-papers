/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.Round

/-!
# Functions that are Lipschitz on large distances

A real function `r` on a metric space with `|r x - r y| ≤ C (1 + dist x y)` need not be continuous,
but it changes by at most a fixed amount over a bounded distance. It lies within `C` of a function
with the Lipschitz constant `C`: the infimum `g x = inf_y (r y + C dist x y)`.

## Main statements

* `exists_lipschitzWith_of_abs_sub_le`: there is `g`, Lipschitz with the constant `C`, with
  `r x - C ≤ g x ≤ r x`.
-/

open scoped NNReal

/-- **A function that is Lipschitz on large distances is close to a Lipschitz function.** If
`|r x - r y| ≤ C (1 + dist x y)`, there is a function `g` with the Lipschitz constant `C` and
`r - C ≤ g ≤ r`. -/
theorem exists_lipschitzWith_of_abs_sub_le {X : Type*} [PseudoMetricSpace X] {r : X → ℝ} {C : ℝ≥0}
    (hr : ∀ x y, |r x - r y| ≤ C * (1 + dist x y)) :
    ∃ g : X → ℝ, LipschitzWith C g ∧ ∀ x, r x - C ≤ g x ∧ g x ≤ r x := by
  have h1 : ∀ x y, r x - C ≤ r y + C * dist x y := fun x y => by
    have h := (le_abs_self _).trans (hr x y)
    linarith
  have hb : ∀ x, BddBelow (Set.range fun y => r y + C * dist x y) := fun x =>
    ⟨r x - C, Set.forall_mem_range.2 (h1 x)⟩
  refine ⟨fun x => ⨅ y, (r y + C * dist x y), LipschitzWith.of_le_add_mul C fun x x' => ?_,
    fun x => ⟨?_, ?_⟩⟩
  · have : Nonempty X := ⟨x⟩
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun y => ?_
    rw [sub_le_iff_le_add]
    refine (ciInf_le (hb x) y).trans ?_
    have h2 := mul_le_mul_of_nonneg_left (dist_triangle x x' y) C.coe_nonneg
    linarith
  · have : Nonempty X := ⟨x⟩
    exact le_ciInf (h1 x)
  · exact (ciInf_le (hb x) x).trans_eq (by simp)

/-- The integer part satisfies the hypothesis with `C = 1`, and it is not continuous. -/
example : ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧ ∀ x, (⌊x⌋ : ℝ) - 1 ≤ g x ∧ g x ≤ ⌊x⌋ := by
  refine exists_lipschitzWith_of_abs_sub_le (C := 1) fun x y => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  constructor
  · linarith [neg_abs_le (x - y)]
  · linarith [le_abs_self (x - y)]
