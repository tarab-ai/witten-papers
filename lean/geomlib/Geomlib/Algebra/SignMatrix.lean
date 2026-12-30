/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# A matrix of signs of rank one

Let `J` be a finite set with `δ` elements. For two subsets `S`, `T` of `J` we consider the sign
`(-1) ^ a`, where `a` is the number of elements of `J` at which `S` and `T` agree. If the subsets
are labelled, the sums of these signs over the pairs `(S, T)` with given labels form a matrix. More
generally there is a finite family of labellings, with weights `c v`. If the signed number of the
sets with the label `i` is `± w i`, where the sign depends only on the labelling, the matrix is
`(-1) ^ δ * (∑ v, c v) * w i * w i'`, so its rank is at most one.

## Main definitions

* `SignMatrix.kernel S T`: the product over `J` of `-1` where `S` and `T` agree and `1` elsewhere.
* `SignMatrix.signMatrix c l`: the matrix of the sums.

## Main results

* `SignMatrix.kernel_eq`: `kernel S T = (-1) ^ δ * (-1) ^ #S * (-1) ^ #T`.
* `SignMatrix.signMatrix_apply_eq`: the formula for the entries.
* `SignMatrix.rank_signMatrix_le_one`, `SignMatrix.rank_signMatrix_eq_one_iff`: the rank.
* `SignMatrix.signMatrix_card_apply`: sets labelled by the number of elements,
  `(-1) ^ (δ + i + i') * (∑ v, c v) * δ.choose i * δ.choose i'`.
* `SignMatrix.signMatrix_parity_apply`: sets labelled by the parity of the number of elements, up to
  a shift that depends on `v`, `(-1) ^ (δ + i + i') * (∑ v, c v) * 2 ^ (2 * δ - 2)`.
-/

open Finset Matrix

namespace SignMatrix

variable {J V ι k : Type*} [Fintype J] [DecidableEq J]

/-! ### The kernel -/

/-- The product over all `j` of `-1` if `S` and `T` agree at `j`, and `1` if they do not. -/
def kernel (S T : Finset J) : ℤ :=
  ∏ j, if (j ∈ S ↔ j ∈ T) then -1 else 1

/-- The kernel is `(-1) ^ a`, `a` the number of the elements at which the sets agree. -/
theorem kernel_eq_neg_one_pow (S T : Finset J) :
    kernel S T = (-1) ^ #{j | j ∈ S ↔ j ∈ T} := by
  rw [kernel, prod_ite, prod_const, prod_const_one, mul_one]

theorem kernel_comm (S T : Finset J) : kernel S T = kernel T S := by
  simp only [kernel, iff_comm]

/-- The kernel is a product of a function of `S` and a function of `T`. -/
theorem kernel_eq (S T : Finset J) :
    kernel S T = (-1) ^ Fintype.card J * (-1) ^ #S * (-1) ^ #T := by
  have h (U : Finset J) : (-1 : ℤ) ^ #U = ∏ j, if j ∈ U then -1 else 1 := by
    rw [prod_ite_mem, univ_inter, prod_const]
  rw [h, h, Fintype.card, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases h1 : j ∈ S <;> by_cases h2 : j ∈ T <;> simp [h1, h2]

@[simp]
theorem kernel_self (S : Finset J) : kernel S S = (-1) ^ Fintype.card J := by
  simp [kernel_eq_neg_one_pow]

/-! ### The matrix -/

section Matrix

variable [Fintype V] [DecidableEq ι] [CommRing k]

/-- The entry at `(i, i')` is the sum over `v`, with the weights `c v`, of the kernel over the pairs
of sets with the labels `i` and `i'` in the labelling `l v`. -/
def signMatrix (c : V → k) (l : V → Finset J → ι) : Matrix ι ι k :=
  .of fun i i' => ∑ v, c v * ∑ S with l v S = i, ∑ T with l v T = i', (kernel S T : k)

theorem signMatrix_apply (c : V → k) (l : V → Finset J → ι) (i i' : ι) :
    signMatrix c l i i' =
      ∑ v, c v * ∑ S with l v S = i, ∑ T with l v T = i', (kernel S T : k) :=
  rfl

variable {l : V → Finset J → ι} {ε : V → ℤ} {w : ι → ℤ}

/-- If the signed number of the sets with the label `i` is `ε v * w i` with `ε v ^ 2 = 1`, the
matrix is a multiple of `w i * w i'`. -/
theorem signMatrix_apply_eq (c : V → k) (hε : ∀ v, ε v * ε v = 1)
    (hw : ∀ v i, ∑ S with l v S = i, (-1 : ℤ) ^ #S = ε v * w i) (i i' : ι) :
    signMatrix c l i i' = (-1) ^ Fintype.card J * (∑ v, c v) * ((w i : k) * w i') := by
  have key (v : V) : (∑ S with l v S = i, ∑ T with l v T = i', kernel S T) =
      (-1) ^ Fintype.card J * (w i * w i') := by
    simp_rw [kernel_eq, ← mul_sum, hw, ← sum_mul, ← mul_sum, hw]
    linear_combination ((-1) ^ Fintype.card J * (w i * w i')) * hε v
  have key' (v : V) : (∑ S with l v S = i, ∑ T with l v T = i', (kernel S T : k)) =
      (-1) ^ Fintype.card J * (w i * w i') := by
    simpa using congrArg (Int.cast (R := k)) (key v)
  simp_rw [signMatrix_apply, key', ← sum_mul]
  ring

/-- The matrix as a product of a column and a row. -/
theorem signMatrix_eq_vecMulVec (c : V → k) (hε : ∀ v, ε v * ε v = 1)
    (hw : ∀ v i, ∑ S with l v S = i, (-1 : ℤ) ^ #S = ε v * w i) :
    signMatrix c l =
      vecMulVec (fun i => (-1) ^ Fintype.card J * (∑ v, c v) * (w i : k)) fun i => (w i : k) := by
  ext i i'
  rw [signMatrix_apply_eq c hε hw, vecMulVec_apply]
  ring

end Matrix

section Rank

private theorem rank_eq_zero_iff {m n K : Type*} [Finite n] [Field K] (A : Matrix m n K) :
    A.rank = 0 ↔ A = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ rank_zero⟩
  have hf : FiniteDimensional K (Submodule.span K (Set.range A.col)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have h0 := Submodule.finrank_eq_zero.1 ((finrank_span_range_col A).trans h)
  ext i j
  exact congrFun ((Submodule.span_eq_bot.1 h0) (A.col j) ⟨j, rfl⟩) i

variable [Fintype V] [DecidableEq ι] [Finite ι] [Field k]
  {l : V → Finset J → ι} {ε : V → ℤ} {w : ι → ℤ}

/-- The matrix of signs has rank at most one. -/
theorem rank_signMatrix_le_one (c : V → k) (hε : ∀ v, ε v * ε v = 1)
    (hw : ∀ v i, ∑ S with l v S = i, (-1 : ℤ) ^ #S = ε v * w i) :
    (signMatrix c l).rank ≤ 1 := by
  rw [signMatrix_eq_vecMulVec c hε hw]
  exact rank_vecMulVec_le _ _

/-- The matrix of signs has rank one if and only if the sum of the weights is not zero and `w` is
not zero in the field. -/
theorem rank_signMatrix_eq_one_iff (c : V → k) (hε : ∀ v, ε v * ε v = 1)
    (hw : ∀ v i, ∑ S with l v S = i, (-1 : ℤ) ^ #S = ε v * w i) :
    (signMatrix c l).rank = 1 ↔ ∑ v, c v ≠ 0 ∧ ∃ i, (w i : k) ≠ 0 := by
  have hle := rank_signMatrix_le_one c hε hw
  have h0 : (signMatrix c l).rank = 0 ↔ signMatrix c l = 0 := rank_eq_zero_iff _
  have h1 : (signMatrix c l).rank = 1 ↔ signMatrix c l ≠ 0 := by rw [ne_eq, ← h0]; omega
  rw [h1, ← not_iff_not, not_not, not_and_or, not_not, not_exists]
  simp only [not_not]
  constructor
  · intro h
    by_contra! hc
    obtain ⟨hc, i, hi⟩ := hc
    have := Matrix.ext_iff.2 h i i
    rw [signMatrix_apply_eq c hε hw, Matrix.zero_apply] at this
    simp [hc, hi] at this
  · rintro (h | h) <;> ext i i' <;> rw [signMatrix_apply_eq c hε hw] <;> simp [h]

end Rank

/-! ### Sets labelled by their number of elements -/

/-- The number of elements, as an element of `Fin (δ + 1)`. -/
def cardLabel (S : Finset J) : Fin (Fintype.card J + 1) :=
  ⟨#S, Nat.lt_succ_of_le (card_le_univ S)⟩

omit [DecidableEq J] in
theorem sum_cardLabel (i : Fin (Fintype.card J + 1)) :
    ∑ S : Finset J with cardLabel S = i, (-1 : ℤ) ^ #S =
      (-1) ^ (i : ℕ) * (Fintype.card J).choose i := by
  have h : ({S : Finset J | cardLabel S = i} : Finset (Finset J)) = powersetCard i univ := by
    ext S
    simp [cardLabel, Fin.ext_iff]
  rw [h, sum_congr rfl fun S hS => by rw [(mem_powersetCard.1 hS).2], sum_const, card_powersetCard,
    card_univ, nsmul_eq_mul, mul_comm]

section Card

variable [Fintype V] [CommRing k]

/-- Sets labelled by the number of elements: the matrix is, up to signs and a factor, the product of
two binomial coefficients. -/
theorem signMatrix_card_apply (c : V → k) (i i' : Fin (Fintype.card J + 1)) :
    signMatrix c (fun _ => cardLabel (J := J)) i i' =
      (-1) ^ (Fintype.card J + i + i') * (∑ v, c v) *
        ((Fintype.card J).choose i * (Fintype.card J).choose i') := by
  rw [signMatrix_apply_eq (ε := fun _ => 1)
    (w := fun i : Fin (Fintype.card J + 1) => (-1) ^ (i : ℕ) * (Fintype.card J).choose i)
    c (fun _ => rfl) fun _ i => by rw [one_mul, sum_cardLabel]]
  push_cast
  ring

/-- For sets labelled by the number of elements the rank is one if and only if the sum of the
weights is not zero. -/
theorem rank_signMatrix_card_eq_one_iff {k : Type*} [Field k] (c : V → k) :
    (signMatrix c fun _ => cardLabel (J := J)).rank = 1 ↔ ∑ v, c v ≠ 0 := by
  rw [rank_signMatrix_eq_one_iff (ε := fun _ => 1)
    (w := fun i : Fin (Fintype.card J + 1) => (-1) ^ (i : ℕ) * (Fintype.card J).choose i)
    c (fun _ => rfl) fun _ i => by rw [one_mul, sum_cardLabel]]
  exact and_iff_left ⟨0, by simp⟩

end Card

/-! ### Sets labelled by their parity -/

/-- The parity of the number of elements, shifted by `s`. -/
def parityLabel (s : ZMod 2) (S : Finset J) : ZMod 2 := #S + s

private theorem neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  revert a b; decide

private theorem neg_one_pow_val_natCast (n : ℕ) : (-1 : ℤ) ^ (n : ZMod 2).val = (-1) ^ n := by
  rw [ZMod.val_natCast, neg_one_pow_eq_pow_mod_two (n := n)]

omit [DecidableEq J] in
theorem sum_parityLabel [Nonempty J] (s i : ZMod 2) :
    ∑ S : Finset J with parityLabel s S = i, (-1 : ℤ) ^ #S =
      (-1) ^ s.val * ((-1) ^ i.val * 2 ^ (Fintype.card J - 1)) := by
  have h1 : ∑ S : Finset J, (-1 : ℤ) ^ #S = 0 := by
    simpa using sum_powerset_neg_one_pow_card_of_nonempty (univ_nonempty (α := J))
  have h2 : ∑ _S : Finset J, (1 : ℤ) = 2 * 2 ^ (Fintype.card J - 1) := by
    rw [sum_const, card_univ, Fintype.card_finset, nsmul_one, ← pow_succ',
      Nat.sub_add_cancel Fintype.card_pos]
    push_cast; rfl
  have h3 (S : Finset J) : (if parityLabel s S = i then 2 * (-1 : ℤ) ^ #S else 0) =
      (-1) ^ #S + (-1) ^ s.val * (-1) ^ i.val := by
    rw [← neg_one_pow_val_natCast, parityLabel]
    generalize (#S : ZMod 2) = a
    revert a s i; decide
  have h4 : 2 * ∑ S : Finset J with parityLabel s S = i, (-1 : ℤ) ^ #S =
      2 * ((-1) ^ s.val * ((-1) ^ i.val * 2 ^ (Fintype.card J - 1))) := by
    rw [mul_sum, sum_filter, sum_congr rfl fun S _ => h3 S, sum_add_distrib, h1]
    have : ∑ _S : Finset J, (-1 : ℤ) ^ s.val * (-1) ^ i.val =
        (-1) ^ s.val * (-1) ^ i.val * ∑ _S : Finset J, (1 : ℤ) := by rw [mul_sum]; simp
    rw [this, h2]; ring
  exact mul_left_cancel₀ two_ne_zero h4

section Parity

variable [Fintype V] [CommRing k] [Nonempty J]

private theorem neg_one_pow_mul_self (n : ℕ) : (-1 : ℤ) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow]; simp

/-- Sets labelled by the parity of the number of elements, shifted by `s v`. Here `J` must not be
empty. -/
theorem signMatrix_parity_apply (c : V → k) (s : V → ZMod 2) (i i' : ZMod 2) :
    signMatrix c (fun v => parityLabel (J := J) (s v)) i i' =
      (-1) ^ (Fintype.card J + i.val + i'.val) * (∑ v, c v) * 2 ^ (2 * Fintype.card J - 2) := by
  rw [signMatrix_apply_eq (ε := fun v => (-1) ^ (s v).val)
    (w := fun i => (-1) ^ i.val * 2 ^ (Fintype.card J - 1)) c (fun _ => neg_one_pow_mul_self _)
    fun v i => sum_parityLabel (s v) i]
  have : 2 * Fintype.card J - 2 = (Fintype.card J - 1) + (Fintype.card J - 1) := by omega
  rw [this]
  push_cast
  ring

/-- For sets labelled by the parity the rank is one if and only if the sum of the weights is not
zero, if `2` is not zero in the field. -/
theorem rank_signMatrix_parity_eq_one_iff {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (c : V → k)
    (s : V → ZMod 2) :
    (signMatrix c fun v => parityLabel (J := J) (s v)).rank = 1 ↔ ∑ v, c v ≠ 0 := by
  rw [rank_signMatrix_eq_one_iff (ε := fun v => (-1) ^ (s v).val)
    (w := fun i => (-1) ^ i.val * 2 ^ (Fintype.card J - 1)) c (fun _ => neg_one_pow_mul_self _)
    fun v i => sum_parityLabel (s v) i]
  exact and_iff_left ⟨0, by simp [h2]⟩

end Parity

/-! ### Examples -/

/-- Two elements and one labelling: subsets by the number of elements. -/
example : signMatrix (fun _ : Unit => (1 : ℤ)) (fun _ => cardLabel (J := Fin 2)) =
    !![1, -2, 1; -2, 4, -2; 1, -2, 1] := by
  ext i i'
  rw [signMatrix_card_apply]
  fin_cases i <;> fin_cases i' <;> simp <;> rfl

/-- Two elements and one labelling: subsets by the parity of the number of elements. -/
example : signMatrix (fun _ : Unit => (1 : ℤ)) (fun _ => parityLabel (J := Fin 2) 0) =
    (!![4, -4; -4, 4] : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i i'
  rw [signMatrix_parity_apply]
  fin_cases i <;> fin_cases i' <;> simp <;> rfl

/-- The entry for the pairs of sets with one element, computed from the definition: two pairs of
equal sets and two pairs of disjoint sets, each with the sign `1`. -/
example : ∑ S : Finset (Fin 2) with #S = 1, ∑ T : Finset (Fin 2) with #T = 1, kernel S T = 4 := by
  decide

/-- `J` must not be empty for the labelling by parity: for `J = ∅` and two labellings with different
shifts the matrix is the identity. -/
example : signMatrix (fun _ : Fin 2 => (1 : ℤ)) (fun v => parityLabel (J := Fin 0) (v : ZMod 2)) =
    (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i i'
  fin_cases i <;> fin_cases i' <;> rfl

end SignMatrix
