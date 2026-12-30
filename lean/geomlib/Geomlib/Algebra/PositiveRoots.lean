/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan.Realisation
import Mathlib.Tactic.LinearCombination

/-!
# Lists of the positive roots of a Cartan matrix

For an integral matrix `A` with diagonal entries 2 the simple reflections act on `ℤⁿ` by
`s_i b = b - (∑ j, b_j A_ji) α_i`, where `α_i` are the unit vectors. The vectors which they make of
the `α_i` are the real roots (all roots, if `A` is a Cartan matrix of finite type). Here is a test
that a list of vectors with coordinates `≥ 0` is the list of the positive roots. The kernel can
carry it out, and it is done for `G₂, F₄, E₆, E₇, E₈`.

We use Mathlib's convention `A i j = ⟨α_i, α_j^∨⟩`.

## Main definitions

* `CartanMatrix.IsRealRoot A b`: `b` is a real root.
* `CartanMatrix.IsPositiveRoots A R`: the test, a decidable proposition about the list `R`.
* `CartanMatrix.rootsG2`, …, `CartanMatrix.rootsE8`: the lists, with 6, 24, 36, 63 and 120 roots in
  the numbering of Bourbaki.

## Main statements

* `CartanMatrix.isRealRoot_iff_of_isPositiveRoots`: if `R` passes the test, the real roots are the
  elements of `R` and their negatives.
* `CartanMatrix.Realisation.isRealRoot_iff`: the real roots are the roots of Mathlib's root pairing
  of a realisation of `A`.
* `CartanMatrix.isPositiveRoots_G2`, …, `CartanMatrix.isPositiveRoots_E8`.
-/

open Matrix

namespace CartanMatrix

/-! ### Real roots -/

section RealRoot
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The simple reflection `s_i b = b - (∑ j, b_j A_ji) α_i`. -/
def simpleReflection (A : Matrix ι ι ℤ) (i : ι) (b : ι → ℤ) : ι → ℤ :=
  b - Pi.single i (∑ j, b j * A j i)

/-- The real roots: what the simple reflections make of the unit vectors. -/
inductive IsRealRoot (A : Matrix ι ι ℤ) : (ι → ℤ) → Prop
  | simple (i : ι) : IsRealRoot A (Pi.single i 1)
  | simpleReflection (i : ι) {b : ι → ℤ} : IsRealRoot A b → IsRealRoot A (simpleReflection A i b)

variable {A : Matrix ι ι ℤ}

theorem simpleReflection_neg (i : ι) (b : ι → ℤ) :
    simpleReflection A i (-b) = -simpleReflection A i b := by
  simp only [simpleReflection, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Pi.single_neg]
  abel

theorem simpleReflection_single (hA : ∀ i, A i i = 2) (i : ι) :
    simpleReflection A i (Pi.single i 1) = -Pi.single i 1 := by
  have h : ∑ j, (Pi.single i 1 : ι → ℤ) j * A j i = 2 := by
    simp [Pi.single_apply, hA]
  rw [simpleReflection, h, sub_eq_iff_eq_add, neg_add_eq_sub, ← Pi.single_sub]
  rfl

theorem simpleReflection_simpleReflection (hA : ∀ i, A i i = 2) (i : ι) (b : ι → ℤ) :
    simpleReflection A i (simpleReflection A i b) = b := by
  have h : ∑ j, simpleReflection A i b j * A j i = -∑ j, b j * A j i := by
    simp only [simpleReflection, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hA]
    ring
  rw [simpleReflection, h, Pi.single_neg, sub_neg_eq_add, simpleReflection, sub_add_cancel]

theorem IsRealRoot.neg (hA : ∀ i, A i i = 2) {b : ι → ℤ} (h : IsRealRoot A b) :
    IsRealRoot A (-b) := by
  induction h with
  | simple i => rw [← simpleReflection_single hA]; exact .simpleReflection i (.simple i)
  | simpleReflection i _ ih => rw [← simpleReflection_neg]; exact .simpleReflection i ih

/-- The real roots are the roots of Mathlib's root pairing of a realisation. -/
theorem Realisation.isRealRoot_iff {R M N : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (rl : Realisation ι R M N)
    (b : ι → ℤ) : IsRealRoot rl.matrix b ↔
      ∑ j, (b j : R) • rl.sRoot j ∈ Set.range rl.toRootPairing.root := by
  let v : (ι → ℤ) → M := fun b => ∑ j, (b j : R) • rl.sRoot j
  have hs : ∀ i, v (Pi.single i 1) = rl.sRoot i := fun i => by
    simp only [v, Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hr : ∀ i b, v (simpleReflection rl.matrix i b) = rl.reflection i (v b) := fun i b => by
    have h1 : rl.pairing (v b) (rl.sCoroot i) = ((∑ j, b j * rl.matrix j i : ℤ) : R) := by
      simp [v]
    rw [rl.reflection_apply, h1]
    simp only [v, simpleReflection, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib,
      Pi.single_apply, Int.cast_ite, Int.cast_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hinj : Function.Injective v := fun b c hbc => by
    have h1 := Fintype.linearIndependent_iff.mp rl.lin_ind_sRoot (fun j => (b j : R) - c j)
      (by simpa only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using hbc)
    exact funext fun j => by exact_mod_cast sub_eq_zero.mp (h1 j)
  constructor
  · intro h
    show v b ∈ _
    induction h with
    | simple i => exact ⟨⟨_, rl.sPair_mem_idx i⟩, (hs i).symm⟩
    | simpleReflection i _ ih =>
      obtain ⟨⟨p, hp⟩, hpb⟩ := ih
      refine ⟨⟨_, rl.apply_mem_idx (rl.mem_weyl i) hp⟩, ?_⟩
      rw [hr, ← hpb]; rfl
  · rintro ⟨⟨_, w, hw, i, rfl⟩, hpb⟩
    have key : ∀ w ∈ rl.weylGroup, ∀ b, IsRealRoot rl.matrix b →
        ∃ c, IsRealRoot rl.matrix c ∧ v c = w.1 (v b) := fun w hw => by
      induction hw using Realisation.weylGroup.induction with
      | mem i => exact fun b hb => ⟨_, .simpleReflection i hb, hr i b⟩
      | one => exact fun b hb => ⟨b, hb, rfl⟩
      | mul x y _ _ hx hy =>
        intro b hb
        obtain ⟨c, hc, h1⟩ := hy b hb
        obtain ⟨d, hd, h2⟩ := hx c hc
        exact ⟨d, hd, by rw [h2, h1]; rfl⟩
    obtain ⟨c, hc, h1⟩ := key w hw _ (.simple i)
    rw [hs] at h1
    rwa [hinj (hpb.symm.trans h1.symm : v b = v c)]
end RealRoot

/-! ### The test -/

section Test
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)

/-- `simpleReflection` for lists. -/
def listReflection (i : Fin n) (b : List ℤ) : List ℤ :=
  b.set i (b.getD i 0 - ((List.finRange n).map fun j : Fin n => b.getD j 0 * A j i).sum)

/-- `R` has no repetitions, its elements have `n` entries, and it contains the unit vectors; a
simple reflection `s_i` takes every element of `R` except `α_i` to an element of `R`; and every
element of `R` that is not a unit vector is taken by some `s_i` to an element of `R` with a smaller
sum of the entries. -/
def IsPositiveRoots (R : List (List ℕ)) : Prop :=
  let S : List (List ℤ) := R.map fun b => b.map Int.ofNat
  let α : Fin n → List ℤ := fun i => List.ofFn (Pi.single i 1)
  R.Nodup ∧ (∀ b ∈ R, b.length = n) ∧ (∀ i, α i ∈ S) ∧
    (∀ b ∈ S, ∀ i, b = α i ∨ listReflection A i b ∈ S) ∧
    ∀ b ∈ S, (∃ i, b = α i) ∨ ∃ i, listReflection A i b ∈ S ∧ (listReflection A i b).sum < b.sum

instance (R : List (List ℕ)) : Decidable (IsPositiveRoots A R) := by
  unfold IsPositiveRoots; infer_instance

variable {A}

theorem listReflection_ofFn (i : Fin n) (b : Fin n → ℤ) :
    listReflection A i (List.ofFn b) = List.ofFn (simpleReflection A i b) := by
  have h : ∀ j : Fin n, (List.ofFn b).getD j 0 = b j := fun j => by
    rw [List.getD_eq_getElem _ _ (by simp)]; simp
  refine List.ext_getElem (by simp [listReflection]) fun j h1 h2 => ?_
  simp only [listReflection, h, ← Fin.sum_univ_def, List.getElem_set, List.getElem_ofFn,
    simpleReflection, Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
  split_ifs with h3 h4 h4
  · simp [← h3]
  · exact absurd h3.symm h4
  · exact absurd h4.symm h3
  · simp

/-- If `R` passes the test, the real roots are the elements of `R` and their negatives. -/
theorem isRealRoot_iff_of_isPositiveRoots (hA : ∀ i, A i i = 2) {R : List (List ℕ)}
    (hR : IsPositiveRoots A R) (b : Fin n → ℤ) :
    IsRealRoot A b ↔ ∃ r ∈ R, (b = fun j : Fin n => (r.getD j 0 : ℤ)) ∨
      b = fun j : Fin n => -(r.getD j 0 : ℤ) := by
  obtain ⟨-, hlen, hs, hrefl, hdown⟩ := hR
  set S : List (List ℤ) := R.map fun b => b.map Int.ofNat with hS
  have hinj : Function.Injective (List.ofFn : (Fin n → ℤ) → List ℤ) := List.ofFn_injective
  -- the elements of `S` are the functions given by the elements of `R`
  have hfn : ∀ r ∈ R, r.map Int.ofNat = List.ofFn fun j : Fin n => (r.getD j 0 : ℤ) := by
    intro r hr
    refine List.ext_getElem (by simp [hlen r hr]) fun j h1 h2 => ?_
    have h3 : j < r.length := by simpa using h1
    simp [List.getElem?_eq_getElem h3]
  have hmem : ∀ c : Fin n → ℤ, List.ofFn c ∈ S ↔
      ∃ r ∈ R, c = fun j : Fin n => (r.getD j 0 : ℤ) := by
    refine fun c => List.mem_map.trans (exists_congr fun r => and_congr_right fun hr => ?_)
    rw [hfn r hr]
    exact ⟨fun h => (hinj h).symm, fun h => h ▸ rfl⟩
  have hgoal : (∃ r ∈ R, (b = fun j : Fin n => (r.getD j 0 : ℤ)) ∨
      b = fun j : Fin n => -(r.getD j 0 : ℤ)) ↔
      List.ofFn b ∈ S ∨ List.ofFn (-b) ∈ S := by
    rw [hmem, hmem, ← exists_or]
    refine exists_congr fun r => ?_
    rw [← and_or_left, show (-b = fun j : Fin n => (r.getD j 0 : ℤ)) ↔
      b = fun j : Fin n => -(r.getD j 0 : ℤ) from neg_eq_iff_eq_neg]
  rw [hgoal]
  clear hgoal
  constructor
  · intro h
    induction h with
    | simple i => exact Or.inl (hs i)
    | @simpleReflection i b hb ih =>
      rcases ih with h | h
      · rcases hrefl _ h i with h1 | h1
        · rw [hinj h1, simpleReflection_single hA, neg_neg]
          exact Or.inr (hs i)
        · exact Or.inl (by rwa [listReflection_ofFn] at h1)
      · rcases hrefl _ h i with h1 | h1
        · rw [← neg_neg b, hinj h1, simpleReflection_neg, simpleReflection_single hA, neg_neg]
          exact Or.inl (hs i)
        · exact Or.inr (by rwa [listReflection_ofFn, simpleReflection_neg] at h1)
  · have key : ∀ (m : ℕ) (c : Fin n → ℤ), List.ofFn c ∈ S → (List.ofFn c).sum = m →
        IsRealRoot A c := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro c hc hm
        rcases hdown _ hc with ⟨i, hi⟩ | ⟨i, h1, h2⟩
        · rw [hinj hi]; exact .simple i
        · rw [listReflection_ofFn] at h1 h2
          have h3 : 0 ≤ (List.ofFn (simpleReflection A i c)).sum := by
            obtain ⟨r, -, hr⟩ := List.mem_map.mp h1
            rw [← hr]
            exact List.sum_nonneg fun x hx => by
              obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact Int.natCast_nonneg y
          rw [← simpleReflection_simpleReflection hA i c]
          exact .simpleReflection i (ih _ (by omega) _ h1 (Int.toNat_of_nonneg h3).symm)
    have key' : ∀ c : Fin n → ℤ, List.ofFn c ∈ S → IsRealRoot A c := fun c hc => by
      refine key (List.ofFn c).sum.toNat c hc (Int.toNat_of_nonneg ?_).symm
      obtain ⟨r, -, hr⟩ := List.mem_map.mp hc
      rw [← hr]
      exact List.sum_nonneg fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact Int.natCast_nonneg y
    rintro (h | h)
    · exact key' b h
    · rw [← neg_neg b]; exact (key' _ h).neg hA
end Test

/-! ### The exceptional types -/

/-- The 6 positive roots of `G₂` in the numbering of Bourbaki: `α_0` is the short simple root.
Mathlib's matrix `G₂` is the transpose of Bourbaki's. -/
def rootsG2 : List (List ℕ) :=
  [[1, 0], [0, 1], [1, 1], [2, 1], [3, 1], [3, 2]]

theorem isPositiveRoots_G2 : IsPositiveRoots G₂ᵀ rootsG2 := by decide +kernel

/-- The 24 positive roots of `F₄`, in the numbering of Bourbaki. -/
def rootsF4 : List (List ℕ) :=
  [[0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1], [0, 1, 0, 0], [0, 1, 1, 0], [0, 1, 1, 1], [0, 1, 2, 0],
   [0, 1, 2, 1], [0, 1, 2, 2], [1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 2, 0],
   [1, 1, 2, 1], [1, 1, 2, 2], [1, 2, 2, 0], [1, 2, 2, 1], [1, 2, 2, 2], [1, 2, 3, 1], [1, 2, 3, 2],
   [1, 2, 4, 2], [1, 3, 4, 2], [2, 3, 4, 2]]

theorem isPositiveRoots_F4 : IsPositiveRoots F₄ rootsF4 := by decide +kernel

/-- The 36 positive roots of `E₆`, in the numbering of Bourbaki. -/
def rootsE6 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 1, 0, 0],
   [0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 1], [0, 0, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0],
   [0, 0, 1, 1, 1, 0], [0, 0, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0],
   [0, 1, 0, 1, 1, 0], [0, 1, 0, 1, 1, 1], [0, 1, 1, 1, 0, 0], [0, 1, 1, 1, 1, 0],
   [0, 1, 1, 1, 1, 1], [0, 1, 1, 2, 1, 0], [0, 1, 1, 2, 1, 1], [0, 1, 1, 2, 2, 1],
   [1, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0], [1, 0, 1, 1, 0, 0], [1, 0, 1, 1, 1, 0],
   [1, 0, 1, 1, 1, 1], [1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1],
   [1, 1, 1, 2, 1, 0], [1, 1, 1, 2, 1, 1], [1, 1, 1, 2, 2, 1], [1, 1, 2, 2, 1, 0],
   [1, 1, 2, 2, 1, 1], [1, 1, 2, 2, 2, 1], [1, 1, 2, 3, 2, 1], [1, 2, 2, 3, 2, 1]]

theorem isPositiveRoots_E6 : IsPositiveRoots (E 6) rootsE6 := by decide +kernel

/-- The 63 positive roots of `E₇`, in the numbering of Bourbaki. -/
def rootsE7 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0],
   [0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0],
   [0, 0, 1, 1, 1, 0, 0], [0, 0, 1, 1, 1, 1, 0], [0, 0, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0],
   [0, 1, 0, 1, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0], [0, 1, 0, 1, 1, 1, 0], [0, 1, 0, 1, 1, 1, 1],
   [0, 1, 1, 1, 0, 0, 0], [0, 1, 1, 1, 1, 0, 0], [0, 1, 1, 1, 1, 1, 0], [0, 1, 1, 1, 1, 1, 1],
   [0, 1, 1, 2, 1, 0, 0], [0, 1, 1, 2, 1, 1, 0], [0, 1, 1, 2, 1, 1, 1], [0, 1, 1, 2, 2, 1, 0],
   [0, 1, 1, 2, 2, 1, 1], [0, 1, 1, 2, 2, 2, 1], [1, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0],
   [1, 0, 1, 1, 0, 0, 0], [1, 0, 1, 1, 1, 0, 0], [1, 0, 1, 1, 1, 1, 0], [1, 0, 1, 1, 1, 1, 1],
   [1, 1, 1, 1, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1],
   [1, 1, 1, 2, 1, 0, 0], [1, 1, 1, 2, 1, 1, 0], [1, 1, 1, 2, 1, 1, 1], [1, 1, 1, 2, 2, 1, 0],
   [1, 1, 1, 2, 2, 1, 1], [1, 1, 1, 2, 2, 2, 1], [1, 1, 2, 2, 1, 0, 0], [1, 1, 2, 2, 1, 1, 0],
   [1, 1, 2, 2, 1, 1, 1], [1, 1, 2, 2, 2, 1, 0], [1, 1, 2, 2, 2, 1, 1], [1, 1, 2, 2, 2, 2, 1],
   [1, 1, 2, 3, 2, 1, 0], [1, 1, 2, 3, 2, 1, 1], [1, 1, 2, 3, 2, 2, 1], [1, 1, 2, 3, 3, 2, 1],
   [1, 2, 2, 3, 2, 1, 0], [1, 2, 2, 3, 2, 1, 1], [1, 2, 2, 3, 2, 2, 1], [1, 2, 2, 3, 3, 2, 1],
   [1, 2, 2, 4, 3, 2, 1], [1, 2, 3, 4, 3, 2, 1], [2, 2, 3, 4, 3, 2, 1]]

theorem isPositiveRoots_E7 : IsPositiveRoots (E 7) rootsE7 := by decide +kernel

/-- The 120 positive roots of `E₈`, in the numbering of Bourbaki. -/
def rootsE8 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 1, 1, 1],
   [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 1, 1, 0],
   [0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0],
   [0, 0, 0, 1, 1, 1, 0, 0], [0, 0, 0, 1, 1, 1, 1, 0], [0, 0, 0, 1, 1, 1, 1, 1],
   [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 1, 0, 0, 0],
   [0, 0, 1, 1, 1, 1, 0, 0], [0, 0, 1, 1, 1, 1, 1, 0], [0, 0, 1, 1, 1, 1, 1, 1],
   [0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0, 0],
   [0, 1, 0, 1, 1, 1, 0, 0], [0, 1, 0, 1, 1, 1, 1, 0], [0, 1, 0, 1, 1, 1, 1, 1],
   [0, 1, 1, 1, 0, 0, 0, 0], [0, 1, 1, 1, 1, 0, 0, 0], [0, 1, 1, 1, 1, 1, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 0], [0, 1, 1, 1, 1, 1, 1, 1], [0, 1, 1, 2, 1, 0, 0, 0],
   [0, 1, 1, 2, 1, 1, 0, 0], [0, 1, 1, 2, 1, 1, 1, 0], [0, 1, 1, 2, 1, 1, 1, 1],
   [0, 1, 1, 2, 2, 1, 0, 0], [0, 1, 1, 2, 2, 1, 1, 0], [0, 1, 1, 2, 2, 1, 1, 1],
   [0, 1, 1, 2, 2, 2, 1, 0], [0, 1, 1, 2, 2, 2, 1, 1], [0, 1, 1, 2, 2, 2, 2, 1],
   [1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0],
   [1, 0, 1, 1, 1, 0, 0, 0], [1, 0, 1, 1, 1, 1, 0, 0], [1, 0, 1, 1, 1, 1, 1, 0],
   [1, 0, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0, 0],
   [1, 1, 1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1, 1],
   [1, 1, 1, 2, 1, 0, 0, 0], [1, 1, 1, 2, 1, 1, 0, 0], [1, 1, 1, 2, 1, 1, 1, 0],
   [1, 1, 1, 2, 1, 1, 1, 1], [1, 1, 1, 2, 2, 1, 0, 0], [1, 1, 1, 2, 2, 1, 1, 0],
   [1, 1, 1, 2, 2, 1, 1, 1], [1, 1, 1, 2, 2, 2, 1, 0], [1, 1, 1, 2, 2, 2, 1, 1],
   [1, 1, 1, 2, 2, 2, 2, 1], [1, 1, 2, 2, 1, 0, 0, 0], [1, 1, 2, 2, 1, 1, 0, 0],
   [1, 1, 2, 2, 1, 1, 1, 0], [1, 1, 2, 2, 1, 1, 1, 1], [1, 1, 2, 2, 2, 1, 0, 0],
   [1, 1, 2, 2, 2, 1, 1, 0], [1, 1, 2, 2, 2, 1, 1, 1], [1, 1, 2, 2, 2, 2, 1, 0],
   [1, 1, 2, 2, 2, 2, 1, 1], [1, 1, 2, 2, 2, 2, 2, 1], [1, 1, 2, 3, 2, 1, 0, 0],
   [1, 1, 2, 3, 2, 1, 1, 0], [1, 1, 2, 3, 2, 1, 1, 1], [1, 1, 2, 3, 2, 2, 1, 0],
   [1, 1, 2, 3, 2, 2, 1, 1], [1, 1, 2, 3, 2, 2, 2, 1], [1, 1, 2, 3, 3, 2, 1, 0],
   [1, 1, 2, 3, 3, 2, 1, 1], [1, 1, 2, 3, 3, 2, 2, 1], [1, 1, 2, 3, 3, 3, 2, 1],
   [1, 2, 2, 3, 2, 1, 0, 0], [1, 2, 2, 3, 2, 1, 1, 0], [1, 2, 2, 3, 2, 1, 1, 1],
   [1, 2, 2, 3, 2, 2, 1, 0], [1, 2, 2, 3, 2, 2, 1, 1], [1, 2, 2, 3, 2, 2, 2, 1],
   [1, 2, 2, 3, 3, 2, 1, 0], [1, 2, 2, 3, 3, 2, 1, 1], [1, 2, 2, 3, 3, 2, 2, 1],
   [1, 2, 2, 3, 3, 3, 2, 1], [1, 2, 2, 4, 3, 2, 1, 0], [1, 2, 2, 4, 3, 2, 1, 1],
   [1, 2, 2, 4, 3, 2, 2, 1], [1, 2, 2, 4, 3, 3, 2, 1], [1, 2, 2, 4, 4, 3, 2, 1],
   [1, 2, 3, 4, 3, 2, 1, 0], [1, 2, 3, 4, 3, 2, 1, 1], [1, 2, 3, 4, 3, 2, 2, 1],
   [1, 2, 3, 4, 3, 3, 2, 1], [1, 2, 3, 4, 4, 3, 2, 1], [1, 2, 3, 5, 4, 3, 2, 1],
   [1, 3, 3, 5, 4, 3, 2, 1], [2, 2, 3, 4, 3, 2, 1, 0], [2, 2, 3, 4, 3, 2, 1, 1],
   [2, 2, 3, 4, 3, 2, 2, 1], [2, 2, 3, 4, 3, 3, 2, 1], [2, 2, 3, 4, 4, 3, 2, 1],
   [2, 2, 3, 5, 4, 3, 2, 1], [2, 2, 4, 5, 4, 3, 2, 1], [2, 3, 3, 5, 4, 3, 2, 1],
   [2, 3, 4, 5, 4, 3, 2, 1], [2, 3, 4, 6, 4, 3, 2, 1], [2, 3, 4, 6, 5, 3, 2, 1],
   [2, 3, 4, 6, 5, 4, 2, 1], [2, 3, 4, 6, 5, 4, 3, 1], [2, 3, 4, 6, 5, 4, 3, 2]]

theorem isPositiveRoots_E8 : IsPositiveRoots (E 8) rootsE8 := by decide +kernel

/-- The matrix of type `A₂`, by hand. -/
example : IsPositiveRoots !![2, -1; -1, 2] [[1, 0], [0, 1], [1, 1]] := by decide +kernel

/-- The test finds a missing root. -/
example : ¬IsPositiveRoots !![2, -1; -1, 2] [[1, 0], [0, 1]] := by decide +kernel

/-- So the list for `E₈` is complete. The other lists are used in the same way. -/
example (b : Fin 8 → ℤ) : IsRealRoot (E 8) b ↔
    ∃ r ∈ rootsE8, (b = fun j : Fin 8 => (r.getD j 0 : ℤ)) ∨
      b = fun j : Fin 8 => -(r.getD j 0 : ℤ) :=
  isRealRoot_iff_of_isPositiveRoots (by decide) isPositiveRoots_E8 b

end CartanMatrix
