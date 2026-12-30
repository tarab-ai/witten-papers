/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Signed permutation matrices `X^v Z^u` and computations with them

Let `N = 2 ^ n`. For two numbers `v`, `u` below `N` the *string* `X^v Z^u` is the real `N × N`
matrix that has in the row `i` one entry which is not zero, in the column `i xor v`; it is the sign
`(-1) ^ (i · u)`, where `i · u` is the number of common binary digits `1`. The product of two
strings is a string with a sign, and the `N²` strings are a basis of the matrices. Products of real
gamma matrices are strings, so an identity between such matrices is a computation with a few
numbers.

A linear combination with integer coefficients is given by a list of pairs `(N * v + u, c)`. The
operations with such lists are defined by simple recursions, so that the kernel can evaluate them
fast; the theorems `eval_add`, `eval_mul`, `eval_transp`, `trace_eval` say that they are correct.
An identity which is linear in a matrix `P` holds for all `P` if it holds for the strings
(`PauliString.linearMap_ext`), and this is a finite computation.

## Main definitions

* `PauliString.sign n a b`: the sign `(-1) ^ (a · b)`.
* `PauliString.string n N R v u`: the matrix `X^v Z^u`.
* `PauliString.eval n N R c`: the matrix of the linear combination `c`.
* `PauliString.add`, `smul`, `mul`, `transp`, `tr`, `sumUpTo`: operations with linear combinations.

## Main statements

* `PauliString.string_mul_string`, `transpose_string`, `trace_string`.
* `PauliString.smul_single`: the matrix units as sums of strings.
* `PauliString.linearMap_ext`: two linear maps on matrices agree if they agree on strings.
-/

open Finset Matrix

namespace PauliString

/-! ### The sign -/

/-- The parity of the number of the digits `1` among the last `n` binary digits. -/
def parity : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, a => xor (a.testBit n) (parity n a)

/-- The sign `(-1) ^ (a · b)`, `a · b` the number of common digits `1` among the last `n`. -/
def sign (n a b : ℕ) : ℤ := bif parity n (a &&& b) then -1 else 1

theorem parity_xor (n a b : ℕ) : parity n (a ^^^ b) = xor (parity n a) (parity n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity, ih, Nat.testBit_xor]
    cases a.testBit n <;> cases b.testBit n <;> cases parity n a <;> cases parity n b <;> rfl

theorem parity_mod (n a : ℕ) : parity n (a % 2 ^ n) = parity n a := by
  have h (m : ℕ) (hm : m ≤ n) : parity m (a % 2 ^ n) = parity m a := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [parity, parity, ih (by omega), Nat.testBit_mod_two_pow, decide_eq_true (by omega),
        Bool.true_and]
  exact h n le_rfl

theorem sign_comm (n a b : ℕ) : sign n a b = sign n b a := by
  rw [sign, sign, Nat.and_comm]

theorem sign_xor_right (n a b c : ℕ) : sign n a (b ^^^ c) = sign n a b * sign n a c := by
  rw [sign, sign, sign, Nat.and_xor_distrib_left, parity_xor]
  cases parity n (a &&& b) <;> cases parity n (a &&& c) <;> rfl

theorem sign_xor_left (n a b c : ℕ) : sign n (a ^^^ b) c = sign n a c * sign n b c := by
  rw [sign_comm, sign_xor_right, sign_comm n c a, sign_comm n c b]

theorem sign_mul_self (n a b : ℕ) : sign n a b * sign n a b = 1 := by
  rw [sign]
  cases parity n (a &&& b) <;> rfl

theorem sign_mod_right (n a b : ℕ) : sign n a (b % 2 ^ n) = sign n a b := by
  rw [sign, sign, ← parity_mod n (a &&& b), ← parity_mod n (a &&& b % 2 ^ n), Nat.and_mod_two_pow,
    Nat.and_mod_two_pow (a := a) (b := b), Nat.mod_mod]

theorem sign_zero_right (n a : ℕ) : sign n a 0 = 1 := by
  have h (n) : parity n 0 = false := by
    induction n with
    | zero => rfl
    | succ n ih => simp [parity, ih]
  rw [sign, Nat.and_zero, h]
  rfl

theorem parity_two_pow {n k : ℕ} (hk : k < n) : parity n (2 ^ k) = true := by
  have h0 (m : ℕ) (hm : m ≤ k) : parity m (2 ^ k) = false := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [parity, ih (by omega), Nat.testBit_two_pow_of_ne (by omega), Bool.xor_false]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [parity]
    rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with h | rfl
    · rw [ih h, Nat.testBit_two_pow_of_ne h.ne, Bool.false_xor]
    · rw [h0 k le_rfl, Nat.testBit_two_pow_self, Bool.xor_false]

/-- For `a ≠ 0` the signs `(-1) ^ (a · u)` add up to `0`. -/
theorem sum_sign {n a : ℕ} (ha : a < 2 ^ n) :
    ∑ u ∈ range (2 ^ n), sign n a u = if a = 0 then (2 ^ n : ℤ) else 0 := by
  split_ifs with h
  · subst h
    simp [sign_comm n 0, sign_zero_right]
  · obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero h
    have hkn : k < n := by
      by_contra h'
      rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 h')))] at hk
      exact Bool.false_ne_true hk
    have hs : sign n a (2 ^ k) = -1 := by
      have h' : a &&& 2 ^ k = 2 ^ k := by
        refine Nat.eq_of_testBit_eq fun j => ?_
        rw [Nat.testBit_and]
        rcases eq_or_ne k j with rfl | hj
        · rw [hk, Bool.true_and]
        · rw [Nat.testBit_two_pow_of_ne hj, Bool.and_false]
      rw [sign, h', parity_two_pow hkn]
      rfl
    have h2 : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right one_lt_two hkn
    have hinv (u : ℕ) : (u ^^^ 2 ^ k) ^^^ 2 ^ k = u := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hsum : ∑ u ∈ range (2 ^ n), sign n a u = ∑ u ∈ range (2 ^ n), -sign n a u := by
      refine sum_nbij' (· ^^^ 2 ^ k) (· ^^^ 2 ^ k) ?_ ?_ (fun u _ => hinv u) (fun u _ => hinv u) ?_
      · exact fun u hu => mem_range.2 (Nat.xor_lt_two_pow (mem_range.1 hu) h2)
      · exact fun u hu => mem_range.2 (Nat.xor_lt_two_pow (mem_range.1 hu) h2)
      · intro u _
        rw [sign_xor_right, hs]
        ring
    rw [sum_neg_distrib] at hsum
    linarith

/-! ### Strings -/

variable (n N : ℕ) (R : Type*) [CommRing R]

/-- The matrix `X^v Z^u`: in the row `i` the entry `(-1) ^ (i · u)` in the column `i xor v`. Only
the last `n` binary digits of `v` and `u` count, and `N` is meant to be `2 ^ n`. -/
def string (v u : ℕ) : Matrix (Fin N) (Fin N) R := Matrix.of fun i j =>
  if j.val = i.val ^^^ (v % 2 ^ n) then (sign n i u : R) else 0

theorem string_apply (v u : ℕ) (i j : Fin N) : string n N R v u i j =
    if j.val = i.val ^^^ (v % 2 ^ n) then (sign n i u : R) else 0 := rfl

variable {n N R}

theorem string_mod (v u : ℕ) : string n N R (v % 2 ^ n) (u % 2 ^ n) = string n N R v u := by
  ext i j
  rw [string_apply, string_apply, Nat.mod_mod, sign_mod_right]

/-- The product of two strings. -/
theorem string_mul_string (hN : N = 2 ^ n) (v u w x : ℕ) :
    string n N R v u * string n N R w x =
      (sign n v x : R) • string n N R (v ^^^ w) (u ^^^ x) := by
  subst hN
  ext i k
  have hj : i.val ^^^ (v % 2 ^ n) < 2 ^ n :=
    Nat.xor_lt_two_pow i.2 (Nat.mod_lt _ (Nat.two_pow_pos n))
  rw [Matrix.mul_apply, sum_eq_single ⟨_, hj⟩, string_apply, string_apply, ite_eq_left rfl,
    Matrix.smul_apply, string_apply, Nat.xor_mod_two_pow, Nat.xor_assoc]
  · split_ifs
    · rw [sign_xor_left, sign_xor_right, sign_comm n (v % 2 ^ n), sign_mod_right, sign_comm n x,
        smul_eq_mul]
      push_cast
      ring
    · simp
  · intro j _ hne
    rw [string_apply, ite_eq_right (fun h => hne (Fin.ext h)), zero_mul]
  · exact fun h => absurd (mem_univ _) h

theorem transpose_string (v u : ℕ) :
    (string n N R v u)ᵀ = (sign n v u : R) • string n N R v u := by
  ext i j
  rw [transpose_apply, string_apply, Matrix.smul_apply, string_apply]
  have h : i.val = j.val ^^^ (v % 2 ^ n) ↔ j.val = i.val ^^^ (v % 2 ^ n) := by
    constructor <;> intro h <;> rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  split_ifs with h1 h2 h2
  · rw [h2, sign_xor_left, sign_comm n (v % 2 ^ n), sign_mod_right, sign_comm n u, smul_eq_mul]
    push_cast
    ring
  · exact absurd (h.1 h1) h2
  · exact absurd (h.2 h2) h1
  · simp

theorem string_zero_zero : string n N R 0 0 = 1 := by
  ext i j
  simp [string_apply, Matrix.one_apply, sign_zero_right, Fin.ext_iff, eq_comm]

theorem trace_string (hN : N = 2 ^ n) (v u : ℕ) : (string n N R v u).trace =
    if v % 2 ^ n = 0 ∧ u % 2 ^ n = 0 then (N : R) else 0 := by
  subst hN
  simp only [trace, diag_apply, string_apply]
  by_cases hv : v % 2 ^ n = 0
  · have h : ∑ i : Fin (2 ^ n), (sign n i u : R) =
        ((∑ i ∈ range (2 ^ n), sign n (u % 2 ^ n) i : ℤ) : R) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => sign n (u % 2 ^ n) i)]
      push_cast
      exact sum_congr rfl fun i _ => by
        rw [sign_comm n _ i, sign_mod_right, sign_comm]
    simp only [hv, Nat.xor_zero, ite_true, true_and, h, sum_sign (Nat.mod_lt u (Nat.two_pow_pos n))]
    split_ifs <;> simp
  · have h (i : Fin (2 ^ n)) : ¬i.val = i.val ^^^ (v % 2 ^ n) := by
      intro h
      apply hv
      have h' := congrArg (i.val ^^^ ·) h
      simpa [← Nat.xor_assoc] using h'.symm
    simp [h, hv]

/-- The matrix units are sums of strings: `N E_ij = ∑ u, (-1) ^ (i · u) X^(i xor j) Z^u`. -/
theorem smul_single (hN : N = 2 ^ n) (i j : Fin N) : (N : R) • Matrix.single i j (1 : R) =
    ∑ u ∈ range N, (sign n i u : R) • string n N R (i.val ^^^ j.val) u := by
  subst hN
  ext a b
  have hij : i.val ^^^ j.val < 2 ^ n := Nat.xor_lt_two_pow i.2 j.2
  rw [Matrix.smul_apply, Matrix.sum_apply]
  have h : ∑ u ∈ range (2 ^ n), ((sign n i u : R) • string n (2 ^ n) R (i.val ^^^ j.val) u) a b =
      if b.val = a.val ^^^ (i.val ^^^ j.val) then
        ((∑ u ∈ range (2 ^ n), sign n (i.val ^^^ a.val) u : ℤ) : R) else 0 := by
    split_ifs with h
    · push_cast
      refine sum_congr rfl fun u _ => ?_
      rw [Matrix.smul_apply, string_apply, Nat.mod_eq_of_lt hij, ite_eq_left h, smul_eq_mul,
        sign_xor_left]
      push_cast
      rfl
    · refine sum_eq_zero fun u _ => ?_
      rw [Matrix.smul_apply, string_apply, Nat.mod_eq_of_lt hij, ite_eq_right h, smul_zero]
  rw [h, sum_sign (Nat.xor_lt_two_pow i.2 a.2), Matrix.single_apply]
  by_cases hia : i = a
  · subst hia
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    simp [Fin.ext_iff, eq_comm]
  · have h' : i.val ^^^ a.val ≠ 0 := by
      intro h0
      apply hia
      rw [Fin.ext_iff, ← Nat.xor_zero i.val, ← Nat.xor_self a.val, ← Nat.xor_assoc, h0,
        Nat.zero_xor]
    simp [hia, h']

/-- Two linear maps on the matrices agree if they agree on the strings. -/
theorem linearMap_ext (hN : N = 2 ^ n) {K M : Type*} [Field K] [CharZero K] [AddCommGroup M]
    [Module K M] {L L' : Matrix (Fin N) (Fin N) K →ₗ[K] M}
    (h : ∀ v < N, ∀ u < N, L (string n N K v u) = L' (string n N K v u)) : L = L' := by
  have hN0 : (N : K) ≠ 0 := by
    rw [hN]
    exact_mod_cast (Nat.two_pow_pos n).ne'
  refine Matrix.ext_linearMap K fun i j => LinearMap.ext_ring ?_
  refine smul_right_injective M hN0 ?_
  change (N : K) • L (Matrix.single i j 1) = (N : K) • L' (Matrix.single i j 1)
  have hij : i.val ^^^ j.val < N := by
    subst hN
    exact Nat.xor_lt_two_pow i.2 j.2
  rw [← map_smul, ← map_smul, smul_single hN, map_sum, map_sum]
  exact sum_congr rfl fun u hu => by
    rw [map_smul, map_smul, h _ hij u (mem_range.1 hu)]

/-! ### Linear combinations -/

variable (n N R) in
/-- The string with the number `k = N * v + u`. -/
def key (k : ℕ) : Matrix (Fin N) (Fin N) R := string n N R (k / N) (k % N)

/-- Every matrix is a linear combination of strings. -/
theorem span_range_key (hN : N = 2 ^ n) (K : Type*) [Field K] [CharZero K] :
    Submodule.span K (Set.range fun k : Fin (N * N) => key n N K k) = ⊤ := by
  rw [← Submodule.ker_mkQ (Submodule.span K _), LinearMap.ker_eq_top]
  refine linearMap_ext hN fun v hv u hu => ?_
  rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine Submodule.subset_span ⟨⟨N * v + u, ?_⟩, ?_⟩
  · calc N * v + u < N * v + N := by omega
      _ = N * (v + 1) := by ring
      _ ≤ N * N := Nat.mul_le_mul_left N hv
  · have hN0 : 0 < N := by omega
    change string n N K ((N * v + u) / N) ((N * v + u) % N) = _
    rw [Nat.mul_add_div hN0, Nat.div_eq_of_lt hu, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hu]

/-- A property of matrices which is preserved by sums and multiples holds for all matrices if it
holds for the strings. -/
@[elab_as_elim]
theorem induction_on (hN : N = 2 ^ n) {K : Type*} [Field K] [CharZero K]
    {p : Matrix (Fin N) (Fin N) K → Prop} (hadd : ∀ A B, p A → p B → p (A + B))
    (hsmul : ∀ (c : K) A, p A → p (c • A)) (hkey : ∀ k < N * N, p (key n N K k))
    (A : Matrix (Fin N) (Fin N) K) : p A := by
  have hA : A ∈ Submodule.span K (Set.range fun k : Fin (N * N) => key n N K k) := by
    rw [span_range_key hN]
    trivial
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact hkey k k.2
  | zero =>
    have h := hsmul 0 _ (hkey 0 (Nat.mul_pos (hN ▸ Nat.two_pow_pos n) (hN ▸ Nat.two_pow_pos n)))
    rwa [zero_smul] at h
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

variable (n N R) in
/-- The matrix of a linear combination: the sum of `c • X^v Z^u` over the pairs `(N * v + u, c)` of
the list. -/
def eval (l : List (ℕ × ℤ)) : Matrix (Fin N) (Fin N) R :=
  (l.map fun p => (p.2 : R) • key n N R p.1).sum

@[simp]
theorem eval_nil : eval n N R [] = 0 := rfl

@[simp]
theorem eval_cons (k : ℕ) (c : ℤ) (l : List (ℕ × ℤ)) :
    eval n N R ((k, c) :: l) = (c : R) • key n N R k + eval n N R l := rfl

theorem eval_singleton (k : ℕ) (c : ℤ) : eval n N R [(k, c)] = (c : R) • key n N R k := by
  rw [eval_cons, eval_nil, add_zero]

theorem key_eq_eval (k : ℕ) : key n N R k = eval n N R [(k, 1)] := by
  rw [eval_singleton, Int.cast_one, one_smul]

theorem one_eq_eval : (1 : Matrix (Fin N) (Fin N) R) = eval n N R [(0, 1)] := by
  rw [← key_eq_eval, key, Nat.zero_div, Nat.zero_mod, string_zero_zero]

/-- Add the pair `(k, c)` to a list which is sorted by the first number, and collect terms. -/
def insert (k : ℕ) (c : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => bif c == 0 then [] else [(k, c)]
  | (l, d) :: t =>
    bif k == l then (bif c + d == 0 then t else (k, c + d) :: t)
    else bif Nat.ble k l then (bif c == 0 then (l, d) :: t else (k, c) :: (l, d) :: t)
    else (l, d) :: insert k c t

theorem eval_insert (k : ℕ) (c : ℤ) (l : List (ℕ × ℤ)) :
    eval n N R (insert k c l) = (c : R) • key n N R k + eval n N R l := by
  induction l with
  | nil =>
    rw [insert]
    cases h : c == 0
    · rfl
    · simp [eq_of_beq h]
  | cons p t ih =>
    obtain ⟨l, d⟩ := p
    rw [insert, eval_cons]
    cases h1 : k == l
    · cases h2 : Nat.ble k l
      · simp only [Bool.cond_false, eval_cons, ih]
        abel
      · cases h3 : c == 0
        · rfl
        · simp [eq_of_beq h3]
    · obtain rfl := eq_of_beq h1
      cases h2 : c + d == 0
      · simp only [Bool.cond_true, Bool.cond_false, eval_cons, Int.cast_add]
        module
      · have h3 : (c : R) + d = 0 := by exact_mod_cast congrArg (Int.cast : ℤ → R) (eq_of_beq h2)
        simp only [Bool.cond_true, ← add_assoc, ← add_smul, h3, zero_smul, zero_add]

/-- The sum of two linear combinations. -/
def add : List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ)
  | [], l => l
  | (k, c) :: t, l => insert k c (add t l)

theorem eval_add (l l' : List (ℕ × ℤ)) :
    eval n N R (add l l') = eval n N R l + eval n N R l' := by
  induction l with
  | nil => simp [add]
  | cons p t ih => rw [add, eval_insert, ih, eval_cons, add_assoc]

/-- The multiple of a linear combination by an integer. -/
def smul (c : ℤ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  bif c == 0 then [] else l.map fun p => (p.1, c * p.2)

theorem eval_smul (c : ℤ) (l : List (ℕ × ℤ)) :
    eval n N R (smul c l) = (c : R) • eval n N R l := by
  rw [smul]
  cases h : c == 0
  · simp only [Bool.cond_false]
    clear h
    induction l with
    | nil => simp
    | cons p t ih =>
      obtain ⟨k, d⟩ := p
      simp [ih, mul_smul]
  · simp [eq_of_beq h]

/-- The number `(-1) ^ (v · u) c`. -/
def signed (n v u : ℕ) (c : ℤ) : ℤ := bif parity n (v &&& u) then -c else c

theorem signed_eq (n v u : ℕ) (c : ℤ) : signed n v u c = sign n v u * c := by
  rw [signed, sign]
  cases parity n (v &&& u) <;> simp

variable (n N) in
/-- Add the product of `c • X^v Z^u`, `k = N * v + u`, and a linear combination to another one. -/
def mulAdd (k : ℕ) (c : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ)
  | [], acc => acc
  | (l, d) :: t, acc => insert (k ^^^ l) (signed n (k / N) (l % N) (c * d)) (mulAdd k c t acc)

variable (n N) in
/-- The product of two linear combinations. -/
def mul : List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ)
  | [], _ => []
  | (k, c) :: t, l => mulAdd n N k c l (mul t l)

theorem key_mul_key (hN : N = 2 ^ n) (k l : ℕ) : key n N R k * key n N R l =
    (sign n (k / N) (l % N) : R) • key n N R (k ^^^ l) := by
  rw [key, key, string_mul_string hN, key]
  subst hN
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

theorem eval_mulAdd (hN : N = 2 ^ n) (k : ℕ) (c : ℤ) (l acc : List (ℕ × ℤ)) :
    eval n N R (mulAdd n N k c l acc) =
      (c : R) • (key n N R k * eval n N R l) + eval n N R acc := by
  induction l with
  | nil => simp [mulAdd]
  | cons p t ih =>
    rw [mulAdd, eval_insert, ih, eval_cons, mul_add, Matrix.mul_smul, key_mul_key hN, signed_eq]
    push_cast
    module

theorem eval_mul (hN : N = 2 ^ n) (l l' : List (ℕ × ℤ)) :
    eval n N R (mul n N l l') = eval n N R l * eval n N R l' := by
  induction l with
  | nil => simp [mul]
  | cons p t ih => rw [mul, eval_mulAdd hN, ih, eval_cons, add_mul, Matrix.smul_mul]

variable (n N) in
/-- The transposed matrix of a linear combination. -/
def transp (l : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  l.map fun p => (p.1, signed n (p.1 / N) (p.1 % N) p.2)

theorem eval_transp (l : List (ℕ × ℤ)) : eval n N R (transp n N l) = (eval n N R l)ᵀ := by
  induction l with
  | nil => simp [transp]
  | cons p t ih =>
    rw [transp] at ih
    rw [transp, List.map_cons, eval_cons, ih, eval_cons, transpose_add, transpose_smul, key,
      transpose_string, signed_eq, smul_smul]
    push_cast
    rw [mul_comm]

variable (N) in
/-- The trace of a linear combination. -/
def tr : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (k, c) :: t => (bif k % (N * N) == 0 then N * c else 0) + tr t

theorem trace_eval (hN : N = 2 ^ n) (l : List (ℕ × ℤ)) :
    (eval n N R l).trace = (tr N l : R) := by
  induction l with
  | nil => simp [tr]
  | cons p t ih =>
    have h : (p.1 / N % 2 ^ n = 0 ∧ p.1 % N % 2 ^ n = 0) ↔ p.1 % (N * N) = 0 := by
      have hN0 : N ≠ 0 := hN ▸ (Nat.two_pow_pos n).ne'
      rw [← hN, Nat.mod_mod, Nat.mod_mul]
      simp [hN0, and_comm]
    rw [tr, eval_cons, trace_add, trace_smul, ih, key, trace_string hN]
    simp only [h]
    cases h' : p.1 % (N * N) == 0
    · simp [ne_of_beq_false h']
    · simp [eq_of_beq h', mul_comm]

/-- The sum of `f 0, …, f (m - 1)`. -/
def sumUpTo (m : ℕ) (f : ℕ → List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  Nat.rec [] (fun k r => add (f k) r) m

theorem eval_sumUpTo (m : ℕ) (f : ℕ → List (ℕ × ℤ)) :
    eval n N R (sumUpTo m f) = ∑ k ∈ range m, eval n N R (f k) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum_range_succ, ← ih, add_comm (eval n N R (sumUpTo m f)), ← eval_add]
    rfl

/-- The empty list has the matrix `0`. This is how an identity is checked. -/
theorem eval_eq_zero_of_isEmpty {l : List (ℕ × ℤ)} (h : l.isEmpty = true) : eval n N R l = 0 := by
  rw [List.isEmpty_iff.1 h, eval_nil]

/-- The conjunction of `p 0, …, p (m - 1)`. -/
def allBelow (m : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun k r => and (p k) r) m

theorem allBelow_iff {m : ℕ} {p : ℕ → Bool} : allBelow m p = true ↔ ∀ k < m, p k = true := by
  induction m with
  | zero => simp [allBelow]
  | succ m ih =>
    change and (p m) (allBelow m p) = true ↔ _
    rw [Bool.and_eq_true, ih]
    exact ⟨fun h k hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (h.2 k) (fun hk => hk ▸ h.1),
      fun h => ⟨h m m.lt_succ_self, fun k hk => h k (hk.trans m.lt_succ_self)⟩⟩

/-! ### Examples -/

/-- Three real `4 × 4` matrices with the relations of the quaternion units. Both sides are written
as linear combinations, and the kernel compares them. -/
example : key 2 4 ℤ 5 * key 2 4 ℤ 5 = -1 ∧ key 2 4 ℤ 14 * key 2 4 ℤ 14 = -1 ∧
    key 2 4 ℤ 5 * key 2 4 ℤ 14 = key 2 4 ℤ 11 ∧
    key 2 4 ℤ 14 * key 2 4 ℤ 5 = -key 2 4 ℤ 11 := by
  have h : (-1 : Matrix (Fin 4) (Fin 4) ℤ) = eval 2 4 ℤ [(0, -1)] := by
    rw [eval_singleton, key, string_zero_zero]
    simp
  have h' : -key 2 4 ℤ 11 = eval 2 4 ℤ [(11, -1)] := by
    rw [eval_singleton]
    simp
  rw [h, h']
  simp only [key_eq_eval, ← eval_mul (show 4 = 2 ^ 2 by rfl)]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- An identity for all matrices, checked on the strings: `∑ S P Sᵗ = 4 tr(P)`, the sum over the 16
strings `S`. -/
example (P : Matrix (Fin 4) (Fin 4) ℚ) :
    ∑ k ∈ range 16, key 2 4 ℚ k * P * (key 2 4 ℚ k)ᵀ = (4 * P.trace) • 1 := by
  have hN : 4 = 2 ^ 2 := rfl
  have hc : (allBelow 16 fun p => (add (sumUpTo 16 fun k =>
      mul 2 4 (mul 2 4 [(k, 1)] [(p, 1)]) (transp 2 4 [(k, 1)]))
        (smul (-(4 * tr 4 [(p, 1)])) [(0, 1)])).isEmpty) = true := by decide +kernel
  refine induction_on hN (fun A B hA hB => ?_) (fun c A hA => ?_) (fun k hk => ?_) P
  · simp only [mul_add, add_mul, sum_add_distrib, hA, hB, trace_add, add_smul]
  · simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sum, hA, trace_smul, smul_smul,
      smul_eq_mul, mul_left_comm c]
  · have h := eval_eq_zero_of_isEmpty (n := 2) (N := 4) (R := ℚ) (allBelow_iff.1 hc k hk)
    rw [eval_add, eval_sumUpTo, eval_smul, ← one_eq_eval, Int.cast_neg, neg_smul, add_neg_eq_zero,
      Int.cast_mul, ← trace_eval hN] at h
    simpa only [eval_mul hN, eval_transp, ← key_eq_eval, Int.cast_ofNat] using h

end PauliString
