/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Cochains on the finite subsets of an ordered set

Let `V` be an ordered set and `M` a commutative group. A function `φ : Finset V → M` is regarded as
a cochain, with the empty set as a simplex of dimension `-1`. A complex with vertices in `V` is
treated by functions that vanish outside of its simplices.

## Main definitions

* `FinsetCochain.sgn a J`: the sign `(-1) ^ #{c ∈ J | c < a}`.
* `FinsetCochain.coboundary`: the differential `(δ φ) J = ∑ b ∈ J, ± φ (J \ {b})`.
* `FinsetCochain.contract T`: the contraction `(c φ) J = ∑ a ∉ J, ± T a (φ (J ∪ {a}))`, for
  additive maps `T a` on `M`. For the products with the functions of a partition of unity this is
  the usual contraction of the cochains of a covering.

## Main results

* `FinsetCochain.coboundary_coboundary`: `δ δ = 0`.
* `FinsetCochain.coboundary_contract_add`: `δ c + c δ = ∑ a, T a`, applied to the values. In
  particular `δ c + c δ = 1` for a partition of unity.
-/

open Finset

namespace FinsetCochain

variable {V : Type*} [LinearOrder V]

/-- The sign `(-1) ^ #{c ∈ J | c < a}`. -/
def sgn (a : V) (J : Finset V) : ℤ := (-1) ^ #{c ∈ J | c < a}

theorem sgn_mul_self (a : V) (J : Finset V) : sgn a J * sgn a J = 1 := by
  rw [sgn, ← mul_pow]
  simp

theorem abs_sgn (a : V) (J : Finset V) : |sgn a J| = 1 := by simp [sgn, abs_pow]

theorem sgn_insert_self (a : V) (J : Finset V) : sgn a (insert a J) = sgn a J := by
  rw [sgn, sgn, filter_insert, ite_eq_right (lt_irrefl a)]

theorem sgn_erase_self (a : V) (J : Finset V) : sgn a (J.erase a) = sgn a J := by
  by_cases h : a ∈ J
  · rw [← sgn_insert_self, insert_erase h]
  · rw [erase_eq_of_notMem h]

theorem sgn_insert {a b : V} {J : Finset V} (ha : a ∉ J) :
    sgn b (insert a J) = (if a < b then -1 else 1) * sgn b J := by
  rw [sgn, sgn, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [ha]), pow_succ, mul_comm]
  · rw [one_mul]

theorem sgn_erase {a b : V} {J : Finset V} (hb : b ∈ J) :
    sgn a (J.erase b) = (if b < a then -1 else 1) * sgn a J := by
  have h := sgn_insert (b := a) (notMem_erase b J)
  rw [insert_erase hb] at h
  rw [h, ← mul_assoc]
  split_ifs <;> simp

/-- The rule of signs behind `δ c + c δ`. -/
theorem sgn_mul_sgn_erase {a b : V} {J : Finset V} (ha : a ∉ J) (hb : b ∈ J) :
    sgn a J * sgn b (insert a J) = -(sgn b J * sgn a (J.erase b)) := by
  have hab : a ≠ b := by
    rintro rfl
    exact ha hb
  rw [sgn_insert ha, sgn_erase hb]
  rcases hab.lt_or_gt with h | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt]
    ring
  · rw [ite_eq_right h.not_gt, ite_eq_left h]
    ring

/-- The rule of signs behind `δ δ = 0`. -/
theorem sgn_mul_sgn_erase_comm {a b : V} {J : Finset V} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≠ b) :
    sgn a J * sgn b (J.erase a) = -(sgn b J * sgn a (J.erase b)) := by
  rw [sgn_erase ha, sgn_erase hb]
  rcases hab.lt_or_gt with h | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt]
    ring
  · rw [ite_eq_right h.not_gt, ite_eq_left h]
    ring

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-! ### The differential and the contraction -/

/-- The differential of the cochains, `(δ φ) J = ∑ b ∈ J, ± φ (J \ {b})`. -/
def coboundary (φ : Finset V → M) (J : Finset V) : M := ∑ b ∈ J, sgn b J • φ (J.erase b)

@[simp]
theorem coboundary_empty (φ : Finset V → M) : coboundary φ ∅ = 0 := by simp [coboundary]

theorem coboundary_singleton (φ : Finset V → M) (b : V) : coboundary φ {b} = φ ∅ := by
  simp [coboundary, sgn, filter_singleton]

theorem coboundary_add (φ ψ : Finset V → M) (J : Finset V) :
    coboundary (φ + ψ) J = coboundary φ J + coboundary ψ J := by
  simp [coboundary, smul_add, sum_add_distrib]

/-- `δ` depends on the values at the faces only. -/
theorem coboundary_congr {φ ψ : Finset V → M} {J : Finset V} (h : ∀ b ∈ J, φ (J.erase b) =
    ψ (J.erase b)) : coboundary φ J = coboundary ψ J :=
  sum_congr rfl fun b hb => by rw [h b hb]

theorem map_coboundary (L : M →+ N) (φ : Finset V → M) (J : Finset V) :
    L (coboundary φ J) = coboundary (fun I => L (φ I)) J := by
  simp [coboundary, map_sum, map_zsmul]

theorem coboundary_coboundary (φ : Finset V → M) (J : Finset V) :
    coboundary (coboundary φ) J = 0 := by
  let F (x : V × V) : M := (sgn x.1 J * sgn x.2 (J.erase x.1)) • φ ((J.erase x.1).erase x.2)
  have h1 : coboundary (coboundary φ) J = ∑ x ∈ (J ×ˢ J).filter fun x => x.2 ≠ x.1, F x := by
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun b _ => ?_
    rw [coboundary, smul_sum, ← sum_filter, filter_ne']
    exact sum_congr rfl fun a _ => smul_smul _ _ _
  rw [h1]
  refine sum_involution (fun x _ => (x.2, x.1)) (fun x hx => ?_) (fun x hx _ h => ?_)
    (fun x hx => ?_) fun x _ => rfl
  · obtain ⟨h2, h3⟩ := mem_filter.1 hx
    obtain ⟨h4, h5⟩ := mem_product.1 h2
    change (sgn x.1 J * sgn x.2 (J.erase x.1)) • φ ((J.erase x.1).erase x.2) +
      (sgn x.2 J * sgn x.1 (J.erase x.2)) • φ ((J.erase x.2).erase x.1) = 0
    rw [sgn_mul_sgn_erase_comm h4 h5 h3.symm, neg_smul, erase_right_comm, neg_add_cancel]
  · exact (mem_filter.1 hx).2 (congrArg Prod.fst h)
  · obtain ⟨h2, h3⟩ := mem_filter.1 hx
    obtain ⟨h4, h5⟩ := mem_product.1 h2
    exact mem_filter.2 ⟨mem_product.2 ⟨h5, h4⟩, h3.symm⟩

variable [Fintype V]

/-- The contraction with operators `T a`: `(c φ) J = ∑ a ∉ J, ± T a (φ (J ∪ {a}))`. -/
def contract (T : V → M →+ M) (φ : Finset V → M) (J : Finset V) : M :=
  ∑ a ∈ Jᶜ, sgn a J • T a (φ (insert a J))

theorem contract_add (T : V → M →+ M) (φ ψ : Finset V → M) (J : Finset V) :
    contract T (φ + ψ) J = contract T φ J + contract T ψ J := by
  simp [contract, smul_add, sum_add_distrib]

theorem map_contract {T : V → M →+ M} {S : V → N →+ N} (L : M →+ N)
    (hL : ∀ a x, L (T a x) = S a (L x)) (φ : Finset V → M) (J : Finset V) :
    L (contract T φ J) = contract S (fun I => L (φ I)) J := by
  simp [contract, map_sum, map_zsmul, hL]

/-- **The homotopy formula** `δ c + c δ = ∑ a, T a`, if `T a` is applied to the values. -/
theorem coboundary_contract_add (T : V → M →+ M) (φ : Finset V → M) (J : Finset V) :
    coboundary (contract T φ) J + contract T (coboundary φ) J = ∑ a, T a (φ J) := by
  let G (b a : V) : M := (sgn b J * sgn a (J.erase b)) • T a (φ (insert a (J.erase b)))
  have h1 : coboundary (contract T φ) J = ∑ b ∈ J, (T b (φ J) + ∑ a ∈ Jᶜ, G b a) := by
    refine sum_congr rfl fun b hb => ?_
    rw [contract, compl_erase, sum_insert (by simpa using hb), smul_add, smul_smul,
      sgn_erase_self, sgn_mul_self, one_smul, insert_erase hb, smul_sum]
    exact congrArg _ (sum_congr rfl fun a _ => smul_smul _ _ _)
  have h2 : contract T (coboundary φ) J = ∑ a ∈ Jᶜ, (T a (φ J) - ∑ b ∈ J, G b a) := by
    refine sum_congr rfl fun a ha => ?_
    have ha' : a ∉ J := by simpa using ha
    rw [coboundary, sum_insert ha', sgn_insert_self, erase_insert ha', map_add, map_zsmul,
      smul_add, smul_smul, sgn_mul_self, one_smul, map_sum, smul_sum, sub_eq_add_neg,
      ← sum_neg_distrib]
    refine congrArg _ (sum_congr rfl fun b hb => ?_)
    have hab : a ≠ b := by
      rintro rfl
      exact ha' hb
    rw [map_zsmul, smul_smul, sgn_mul_sgn_erase ha' hb, neg_smul, erase_insert_of_ne hab]
  rw [h1, h2, sum_add_distrib, sum_sub_distrib, sum_comm (s := J), ← sum_add_sum_compl J]
  abel

end FinsetCochain
