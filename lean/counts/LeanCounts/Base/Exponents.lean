import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Multiset.Powerset
import Mathlib.Basic.Complex.Basic
/-! # Exponents in the interval `(0,1)`

Context: pure mathematics (weights, linear algebra). Nothing here concerns cryptography or security.

The question in claims 6.4, 7.1, 9.1 and 9.2 is how many weights of a complex lie in `(0,1)`. The
weights are real numbers, given as combinations of the eigenvalues of a Hermitian matrix.

* `inI x`: `1` if `x ∈ (0,1)`, else `0`.
* `ext2`, `sym2`: `Λ²` and `Sym²` of a character, given as the multiset of its exponents.
* `finsum_count`: from the dimensions of the eigenspaces to the number of weights in `(0,1)`.
* `suppSub P`, `finrank_suppSub`: the matrices whose entries vanish outside of a set of places. -/

namespace Counts

/-- `1` if `x ∈ (0,1)`, else `0` -/
noncomputable def inI (x : ℝ) : ℤ := open Classical in if 0 < x ∧ x < 1 then 1 else 0

theorem inI_eq_one {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : inI x = 1 := by
  rw [inI, ite_eq_left ⟨h0, h1⟩]

theorem inI_eq_zero {x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) : inI x = 0 := by
  rw [inI, ite_eq_right]; rintro ⟨h0, h1⟩; rcases h with h | h <;> linarith

theorem inI_nonneg (x : ℝ) : 0 ≤ inI x := by rw [inI]; split_ifs <;> simp

theorem inI_eq_zero_iff {x : ℝ} : inI x = 0 ↔ x ≤ 0 ∨ 1 ≤ x := by
  refine ⟨fun h => ?_, inI_eq_zero⟩
  by_contra! hc
  rw [inI_eq_one hc.1 hc.2] at h; exact one_ne_zero h

/-- Weights come in dual pairs `x`, `1 - x`. -/
theorem inI_one_sub (x : ℝ) : inI (1 - x) = inI x := by
  rw [inI, inI]; congr 1; exact propext ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- `Λ²` of a character, given as the multiset of its exponents -/
def ext2 (E : Multiset ℝ) : Multiset ℝ := (E.powersetCard 2).map Multiset.sum
/-- `Sym²` of a character, given as the multiset of its exponents -/
def sym2 (E : Multiset ℝ) : Multiset ℝ := ext2 E + E.map (fun x => 2 * x)

theorem ext2_cons (a : ℝ) (E : Multiset ℝ) : ext2 (a ::ₘ E) = ext2 E + E.map (a + ·) := by
  rw [ext2, ext2, Multiset.powersetCard_cons, Multiset.map_add, Multiset.powersetCard_one,
    Multiset.map_map, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun x _ => by simp

/-- The sum over the pairs `{x, y}` from the sum over all `(x, y)`. -/
theorem two_mul_sum_ext2 (F : ℝ → ℤ) (E : Multiset ℝ) :
    2 * ((ext2 E).map F).sum + (E.map fun x => F (2 * x)).sum =
      (E.map fun x => (E.map fun y => F (x + y)).sum).sum := by
  induction E using Multiset.induction_on with
  | empty => simp [show ext2 0 = 0 from rfl]
  | cons a E ih =>
    have h : (E.map fun x => F (x + a)).sum = (E.map fun y => F (a + y)).sum := by
      simp only [add_comm]
    simp only [ext2_cons, Multiset.map_add, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_add,
      Multiset.sum_map_add, Multiset.map_map, Function.comp_def, h, ← ih, two_mul a]
    ring

/-- Let `h s` be the number (with signs `c`) of the indices `i` with `y i = s`. Then the sum of the
`h s` over `-1 < s < 0` is the number of the `i` with `-y i ∈ (0,1)`. -/
theorem finsum_count {ι : Type*} [Fintype ι] (y : ι → ℝ) (c : ι → ℤ) (h : ℝ → ℕ)
    (hh : ∀ s ∈ Set.Ioo (-1 : ℝ) 0, (h s : ℤ) = ∑ i, if y i = s then c i else 0) :
    ((∑ᶠ s ∈ Set.Ioo (-1 : ℝ) 0, h s : ℕ) : ℤ) = ∑ i, c i * inI (-(y i)) := by
  classical
  let R : Finset ℝ := (Finset.univ.image y).filter (· ∈ Set.Ioo (-1 : ℝ) 0)
  have h1 : (∑ᶠ s ∈ Set.Ioo (-1 : ℝ) 0, h s) = ∑ s ∈ R, h s := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun s => ?_)
    simp only [Set.mem_inter_iff, Function.mem_support, Finset.coe_filter, Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq, R]
    refine ⟨fun ⟨hs, hn⟩ => ⟨⟨?_, hs⟩, hn⟩, fun ⟨⟨_, hs⟩, hn⟩ => ⟨hs, hn⟩⟩
    by_contra! hc
    apply hn
    have := hh s hs
    rw [Finset.sum_eq_zero fun i _ => ite_eq_right (hc i)] at this
    exact_mod_cast this
  rw [h1, Nat.cast_sum, Finset.sum_congr rfl fun s hs => hh s (Finset.mem_filter.1 hs).2,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  by_cases hi : y i ∈ Set.Ioo (-1 : ℝ) 0
  · rw [ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩),
      inI_eq_one (by linarith [hi.2]) (by linarith [hi.1]), mul_one]
  · rw [ite_eq_right fun h => hi (Finset.mem_filter.1 h).2, inI_eq_zero, mul_zero]
    by_contra! hc
    exact hi ⟨by linarith [hc.2], by linarith [hc.1]⟩

/-- With the assumption of `finsum_count` only finitely many `h s`, `-1 < s < 0`, are not zero. -/
theorem finite_support_of_count {ι : Type*} [Fintype ι] (y : ι → ℝ) (c : ι → ℤ) (h : ℝ → ℕ)
    (hh : ∀ s ∈ Set.Ioo (-1 : ℝ) 0, (h s : ℤ) = ∑ i, if y i = s then c i else 0) :
    (Set.Ioo (-1 : ℝ) 0 ∩ Function.support h).Finite := by
  classical
  refine (Finset.univ.image y).finite_toSet.subset fun s ⟨hs, hn⟩ => ?_
  by_contra hc
  apply hn
  have := hh s hs
  rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hc ?_] at this
  · exact_mod_cast this
  · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ i, h⟩)

/-- The matrices whose entries vanish outside of the places `(i,j)` with `P i j`. -/
def suppSub {m n : Type*} (P : m → n → Prop) : Submodule ℂ (Matrix m n ℂ) where
  carrier := {M | ∀ i j, M i j ≠ 0 → P i j}
  add_mem' := fun {M N} hM hN i j h => by
    by_cases h1 : M i j = 0
    · refine hN i j fun h2 => h ?_
      rw [Matrix.add_apply, h1, h2, add_zero]
    · exact hM i j h1
  zero_mem' := fun i j h => absurd rfl h
  smul_mem' := fun c M hM i j h => hM i j fun h1 => h (by rw [Matrix.smul_apply, h1, smul_zero])

/-- These matrices are the functions on the set of places. -/
noncomputable def suppSubEquiv {m n : Type*} (P : m → n → Prop) :
    suppSub P ≃ₗ[ℂ] ({p : m × n // P p.1 p.2} → ℂ) where
  toFun M p := M.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun i j => open Classical in if h : P i j then f ⟨(i, j), h⟩ else 0, fun i j h => by
    by_contra hc; exact h (dite_eq_right hc)⟩
  left_inv M := by
    ext i j
    by_cases h : P i j
    · exact dite_eq_left h
    · refine (dite_eq_right h).trans ?_
      by_contra hc; exact h (M.2 i j (Ne.symm hc))
  right_inv f := by ext p; exact dite_eq_left p.2

theorem finrank_suppSub {m n : Type*} [Fintype m] [Fintype n] (P : m → n → Prop) :
    (Module.finrank ℂ (suppSub P) : ℤ) =
      ∑ p : m × n, open Classical in if P p.1 p.2 then 1 else 0 := by
  classical
  rw [(suppSubEquiv P).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype,
    Finset.card_filter]
  push_cast; rfl

end Counts
