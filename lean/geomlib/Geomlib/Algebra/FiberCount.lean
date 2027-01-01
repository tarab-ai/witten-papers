/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Counting rows and columns with a label

Let the rows and the columns of a matrix carry labels, and let every entry between a row and a
column with different labels be 0. If the columns are linearly independent, every label occurs at
least as often among the rows as among the columns.

For finite types `I`, `J` with labels: if every label occurs as often in `I` as in `J`, except one,
which occurs once more in `I`, then `J` is in bijection with `I` without one element, and the
bijection keeps the labels.

## Main statements

* `Matrix.card_fiber_le_of_injective_mulVec`.
* `Fintype.exists_equiv_ne_of_card_fiber`.
* `Fintype.exists_eq_ite_of_sum_eq_one`: a function with values in `ℤ`, nowhere negative and with
  the sum 1, is 1 at one point and 0 elsewhere.
-/

open Finset
open scoped Matrix

/-- A matrix with independent columns and with entries only between rows and columns of the same
label has, for each label, at least as many rows as columns. -/
theorem Matrix.card_fiber_le_of_injective_mulVec {I J α R : Type*} [Fintype I] [Fintype J]
    [DecidableEq α] [CommRing R] [Nontrivial R] {M : Matrix I J R} {p : I → α} {q : J → α}
    (hM : ∀ i j, M i j ≠ 0 → p i = q j) (hinj : Function.Injective M.mulVec) (x : α) :
    Fintype.card {j // q j = x} ≤ Fintype.card {i // p i = x} := by
  classical
  let N : Matrix {i // p i = x} {j // q j = x} R := M.submatrix (↑) (↑)
  refine card_le_of_injective R N.mulVecLin ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  let w' : J → R := fun j => if h : q j = x then w ⟨j, h⟩ else 0
  have hsum : ∀ i, (M *ᵥ w') i = ∑ j : {j // q j = x}, M i j * w j := by
    intro i
    rw [Matrix.mulVec, dotProduct, ← Fintype.sum_subtype_add_sum_subtype (fun j => q j = x),
      Finset.sum_eq_zero (s := univ (α := {j // ¬ q j = x})), add_zero]
    · exact Finset.sum_congr rfl fun j _ => by simp [w', j.2]
    · exact fun j _ => by simp [w', j.2]
  have h0 : M *ᵥ w' = M *ᵥ 0 := by
    funext i
    rw [hsum, Matrix.mulVec_zero, Pi.zero_apply]
    by_cases hi : p i = x
    · exact congrFun hw ⟨i, hi⟩
    · refine Finset.sum_eq_zero fun j _ => ?_
      have : M i j = 0 := by
        by_contra h
        exact hi ((hM i j h).trans j.2)
      rw [this, zero_mul]
  have h1 := hinj h0
  funext j
  have h2 := congrFun h1 j.1
  simpa [w', j.2] using h2

/-- If every label occurs as often in `I` as in `J`, except the label `x₀`, which occurs once more
in `I`, then one element `i₀` of `I` with this label can be left out, such that the rest is in
bijection with `J` with equal labels. -/
theorem Fintype.exists_equiv_ne_of_card_fiber {I J α : Type*} [Fintype I] [Fintype J]
    [DecidableEq α] {f : I → α} {g : J → α} {x₀ : α}
    (h : ∀ x, Fintype.card {i // f i = x} =
      Fintype.card {j // g j = x} + if x = x₀ then 1 else 0) :
    ∃ (i₀ : I) (σ : J ≃ {i // i ≠ i₀}), f i₀ = x₀ ∧ ∀ j, f (σ j) = g j := by
  classical
  obtain ⟨⟨i₀, hi₀⟩⟩ : Nonempty {i // f i = x₀} := by
    rw [← Fintype.card_pos_iff, h x₀, ite_eq_left rfl]
    exact Nat.succ_pos _
  have key : ∀ x, Fintype.card {j // g j = x} =
      Fintype.card {i : {i // i ≠ i₀} // f i = x} := by
    intro x
    have h1 : Fintype.card {i : {i // i ≠ i₀} // f i = x} =
        #(({i | f i = x} : Finset I).erase i₀) := by
      rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ≠ i₀) (f · = x)),
        Fintype.card_subtype]
      congr 1
      ext i
      simp
    have h2 := h x
    rw [Fintype.card_subtype] at h2
    rw [h1]
    by_cases hx : x = x₀
    · rw [Finset.card_erase_of_mem (by simp [hi₀, hx]), h2, ite_eq_left hx, Nat.add_sub_cancel]
    · rw [Finset.erase_eq_of_notMem (by simpa [hi₀] using Ne.symm hx), h2, ite_eq_right hx,
        add_zero]
  refine ⟨i₀, Equiv.ofFiberEquiv (f := g) (g := fun i : {i // i ≠ i₀} => f i)
    fun x => Fintype.equivOfCardEq (key x), hi₀, fun j => ?_⟩
  exact Equiv.ofFiberEquiv_map (f := g) (g := fun i : {i // i ≠ i₀} => f i) _ j

/-- A function on a finite type with values in `ℤ`, nowhere negative and with the sum 1, is 1 at
one point and 0 elsewhere. -/
theorem Fintype.exists_eq_ite_of_sum_eq_one {α : Type*} [Fintype α] [DecidableEq α] {f : α → ℤ}
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∑ x, f x = 1) : ∃ x₀, ∀ x, f x = if x = x₀ then 1 else 0 := by
  obtain ⟨x₀, -, hx₀⟩ : ∃ x ∈ univ, f x ≠ 0 := by
    by_contra! h
    rw [Finset.sum_eq_zero h] at h1
    exact zero_ne_one h1
  refine ⟨x₀, fun x => ?_⟩
  have h2 := Finset.add_sum_erase univ f (mem_univ x₀)
  have h3 : 0 < f x₀ := lt_of_le_of_ne (h0 x₀) (Ne.symm hx₀)
  have h4 : 0 ≤ ∑ x ∈ univ.erase x₀, f x := Finset.sum_nonneg fun x _ => h0 x
  have h5 : ∑ x ∈ univ.erase x₀, f x = 0 := by omega
  split_ifs with hx
  · subst hx
    omega
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => h0 x).1 h5 x
      (Finset.mem_erase.2 ⟨hx, mem_univ x⟩)

/-! Examples: two rows and one column. -/

example : Fintype.card {j : Fin 1 // (fun _ => 1 : Fin 1 → Fin 2) j = 1} ≤
    Fintype.card {i : Fin 2 // id i = 1} := by
  refine Matrix.card_fiber_le_of_injective_mulVec (M := !![0; (1 : ℤ)]) (fun i j h => ?_)
    (fun v w h => ?_) 1
  · fin_cases i <;> fin_cases j <;> simp at h ⊢
  · funext j
    fin_cases j
    simpa [Matrix.mulVec, dotProduct] using congrFun h 1

example : ∃ (i₀ : Fin 2) (σ : Fin 1 ≃ {i // i ≠ i₀}),
    id i₀ = 0 ∧ ∀ j, id (σ j : Fin 2) = (fun _ => 1 : Fin 1 → Fin 2) j :=
  Fintype.exists_equiv_ne_of_card_fiber (by decide)

example : ∃ x₀, ∀ x, (![0, 1] : Fin 2 → ℤ) x = if x = x₀ then 1 else 0 :=
  Fintype.exists_eq_ite_of_sum_eq_one (by decide) (by decide)
