-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Mathlib

/-!
# Maurer-Cartan elements: one number for each edge

The vacua are the places `0, …, N-1` of the order (2) of the paper.  `C_ij`, `i < j`, is free with a basis
`e_S`, `S` a set of places between `i` and `j`, of degree `|S| + 1`.

`ChainDG N`: **any** differential graded structure on `C = ⊕_(i<j) C_ij` for which

* the differential of `C_ij` inserts one place, with a sign;
* the product `C_ij × C_jk → C_ik` glues two sets at `j`, with a sign;
* the three laws hold: `d ∘ d = 0`, the Leibniz rule, associativity.

`ChainDG.maurerCartan_bijective`: the solutions of `d B + B · B = 0` of degree `1` correspond to the families of
numbers `(n_e)`, one for each edge `e = (p, p+1)`.  No other property of the signs is used.
-/

namespace Thimbles.Rot

/-! ### Solutions of `n_ik = ± n_ij n_jk` -/

section chain
variable {R : Type*} [CommRing R] {N : ℕ}

/-- The numbers built from the edges `a`, with the signs of the first steps. -/
def chainVal (ε : ℕ → ℕ → ℕ → ℤˣ) (a : ℕ → R) : ℕ → ℕ → R
  | 0, _ => 0
  | 1, p => a p
  | d + 2, p => ε p (p + 1) (p + d + 2) • (a p * chainVal ε a (d + 1) (p + 1))

lemma chainVal_step (ε : ℕ → ℕ → ℕ → ℤˣ) (a : ℕ → R) {p q : ℕ} (h : p + 1 < q) :
    chainVal ε a (q - p) p = ε p (p + 1) q • (a p * chainVal ε a (q - (p + 1)) (p + 1)) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = p + d + 2 := ⟨q - p - 2, by omega⟩
  rw [show p + d + 2 - p = d + 2 by omega, show p + d + 2 - (p + 1) = d + 1 by omega, chainVal]

/-- If the signs satisfy the cocycle condition, the numbers satisfy all equations. -/
lemma chainVal_eq (ε : ℕ → ℕ → ℕ → ℤˣ)
    (hε : ∀ i l m k, i < l → l < m → m < k → k < N → ε i l m * ε i m k = ε i l k * ε l m k)
    (a : ℕ → R) {p r q : ℕ} (h1 : p < r) (h2 : r < q) (hq : q < N) :
    chainVal ε a (q - p) p = ε p r q • (chainVal ε a (r - p) p * chainVal ε a (q - r) r) := by
  induction hd : r - p using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    subst hd
    rcases eq_or_lt_of_le (show p + 1 ≤ r from h1) with h | h
    · subst h
      rw [chainVal_step ε a h2, show p + 1 - p = 1 by omega]; rfl
    · rw [chainVal_step ε a (show p + 1 < q by omega), chainVal_step ε a h,
        ih (r - (p + 1)) (by omega) (p := p + 1) h rfl]
      rw [mul_smul_comm, smul_smul, smul_mul_assoc, smul_smul, mul_assoc, ← hε p (p + 1) r q (by omega) h h2 hq,
        mul_comm (ε p (p + 1) r)]

/-- **One number for each edge.** -/
theorem chain_bijective (ε : ℕ → ℕ → ℕ → ℤˣ)
    (hε : ∀ i l m k, i < l → l < m → m < k → k < N → ε i l m * ε i m k = ε i l k * ε l m k) :
    Function.Bijective fun (n : {n : (p q : ℕ) → p < q → q < N → R //
        ∀ p r q (h1 : p < r) (h2 : r < q) (h3 : q < N),
          n p q (h1.trans h2) h3 = ε p r q • (n p r h1 (h2.trans h3) * n r q h2 h3)}) (e : Fin (N - 1)) =>
      n.1 e (e + 1) (Nat.lt_succ_self _) (by omega) := by
  constructor
  · rintro ⟨n, hn⟩ ⟨n', hn'⟩ h
    refine Subtype.ext ?_
    have key : ∀ d p q (h1 : p < q) (h2 : q < N), q - p = d → n p q h1 h2 = n' p q h1 h2 := by
      intro d
      induction d with
      | zero => intro p q h1 h2 h3; omega
      | succ d ih =>
        intro p q h1 h2 h3
        have h0 : n p (p + 1) (Nat.lt_succ_self _) (by omega) = n' p (p + 1) (Nat.lt_succ_self _) (by omega) :=
          congrFun h ⟨p, by omega⟩
        rcases eq_or_lt_of_le (show p + 1 ≤ q from h1) with h4 | h4
        · subst h4; exact h0
        · rw [hn p (p + 1) q (by omega) h4 h2, hn' p (p + 1) q (by omega) h4 h2, h0,
            ih (p + 1) q h4 h2 (by omega)]
    funext p q h1 h2
    exact key _ p q h1 h2 rfl
  · intro a
    let a' : ℕ → R := fun p => if h : p < N - 1 then a ⟨p, h⟩ else 0
    refine ⟨⟨fun p q _ _ => chainVal ε a' (q - p) p, fun p r q h1 h2 h3 => chainVal_eq ε hε a' h1 h2 h3⟩, ?_⟩
    funext e
    change chainVal ε a' (e + 1 - e) e = a e
    rw [show (e : ℕ) + 1 - e = 1 by omega]
    exact dite_eq_left e.2

end chain

/-! ### Differential graded structures on `C` -/

/-- The signs of a differential and of a product. -/
structure ChainSigns where
  /-- The coefficient of `e_S` in `d e_(S \ {m})`, in `C_ik`. -/
  δ : ℕ → ℕ → Finset ℕ → ℕ → ℤˣ
  /-- `e_S · e_S' = ± e_(S ∪ {j} ∪ S')` for `C_ij × C_jk → C_ik`. -/
  π : ℕ → ℕ → ℕ → Finset ℕ → Finset ℕ → ℤˣ

namespace ChainSigns

variable (A : ChainSigns) {R : Type*} [CommRing R]

/-- The differential of `C_ik`, on elements given by their coordinates. -/
def d (i k : ℕ) (y : Finset ℕ → R) (S : Finset ℕ) : R := ∑ m ∈ S, A.δ i k S m • y (S.erase m)

/-- The product `C_ij × C_jk → C_ik`: a set `S` that contains `j` comes from its parts before and after `j`. -/
def mul (i j k : ℕ) (y y' : Finset ℕ → R) (S : Finset ℕ) : R :=
  if j ∈ S then A.π i j k (S.filter (· < j)) (S.filter (j < ·)) • (y (S.filter (· < j)) * y' (S.filter (j < ·)))
  else 0

end ChainSigns

/-- **A differential graded structure on `C`** in which the differential inserts one place and the product
glues, both with signs.  `S` is a set of places between `i` and `k`; `y` of degree `r + 1` has its coordinates at
the sets with `r` elements. -/
structure ChainDG (N : ℕ) extends ChainSigns where
  /-- `d ∘ d = 0`. -/
  d_d : ∀ i k, k < N → ∀ (y : Finset ℕ → ℤ), ∀ S ⊆ Finset.Ioo i k, toChainSigns.d i k (toChainSigns.d i k y) S = 0
  /-- `d (y · y') = d y · y' + (-1)^(deg y) y · d y'`. -/
  leibniz : ∀ i j k, i < j → j < k → k < N → ∀ (r : ℕ) (y y' : Finset ℕ → ℤ), (∀ S, S.card ≠ r → y S = 0) →
    ∀ S ⊆ Finset.Ioo i k, toChainSigns.d i k (toChainSigns.mul i j k y y') S =
      toChainSigns.mul i j k (toChainSigns.d i j y) y' S +
        (-1) ^ (r + 1) * toChainSigns.mul i j k y (toChainSigns.d j k y') S
  /-- `(y · y') · y'' = y · (y' · y'')`. -/
  assoc : ∀ i j k l, i < j → j < k → k < l → l < N → ∀ (y y' y'' : Finset ℕ → ℤ), ∀ S ⊆ Finset.Ioo i l,
    toChainSigns.mul i k l (toChainSigns.mul i j k y y') y'' S =
      toChainSigns.mul i j l y (toChainSigns.mul j k l y' y'') S

namespace ChainDG

variable {N : ℕ} (A : ChainDG N) {R : Type*} [CommRing R]

/-- `n · e_∅`: the elements of degree `1` of `C_ij`. -/
def one (n : R) (S : Finset ℕ) : R := if S = ∅ then n else 0

lemma one_of_ne {n : R} {S : Finset ℕ} (h : S.Nonempty) : one n S = 0 := by
  rw [one, ite_eq_right h.ne_empty]

/-- The product of two elements of degree `1` at a set with one element. -/
lemma mul_one_single (i j k m : ℕ) (n n' : R) : A.mul i j k (one n) (one n') {m} =
    if j = m then A.π i j k ∅ ∅ • (n * n') else 0 := by
  unfold ChainSigns.mul
  by_cases h : j = m
  · subst h
    have h1 : ({j} : Finset ℕ).filter (· < j) = ∅ := by ext x; simp; omega
    have h2 : ({j} : Finset ℕ).filter (j < ·) = ∅ := by ext x; simp; omega
    rw [h1, h2]; simp [one]
  · simp [h]

lemma d_one_single (i k m : ℕ) (n : R) : A.d i k (one n) {m} = A.δ i k {m} m • n := by
  simp [ChainSigns.d, one]

section signs
variable {i l m k : ℕ}

lemma filter_pair₁ (h : l < m) : ({l, m} : Finset ℕ).filter (· < m) = {l} := by ext x; simp; omega
lemma filter_pair₂ (h : l < m) : ({l, m} : Finset ℕ).filter (m < ·) = ∅ := by ext x; simp; omega
lemma filter_pair₃ (h : l < m) : ({l, m} : Finset ℕ).filter (· < l) = ∅ := by ext x; simp; omega
lemma filter_pair₄ (h : l < m) : ({l, m} : Finset ℕ).filter (l < ·) = {m} := by ext x; simp; omega
lemma erase_pair₁ (h : l < m) : ({l, m} : Finset ℕ).erase l = {m} := by ext x; simp; omega
lemma erase_pair₂ (h : l < m) : ({l, m} : Finset ℕ).erase m = {l} := by ext x; simp; omega

lemma d_pair (h : l < m) (y : Finset ℕ → R) :
    A.d i k y {l, m} = A.δ i k {l, m} l • y {m} + A.δ i k {l, m} m • y {l} := by
  rw [ChainSigns.d, Finset.sum_pair h.ne, erase_pair₁ h, erase_pair₂ h]

lemma mul_pair_right (h : l < m) (y y' : Finset ℕ → R) :
    A.mul i m k y y' {l, m} = A.π i m k {l} ∅ • (y {l} * y' ∅) := by
  rw [ChainSigns.mul, ite_eq_left (by simp), filter_pair₁ h, filter_pair₂ h]

lemma mul_pair_left (h : l < m) (y y' : Finset ℕ → R) :
    A.mul i l k y y' {l, m} = A.π i l k ∅ {m} • (y ∅ * y' {m}) := by
  rw [ChainSigns.mul, ite_eq_left (by simp), filter_pair₃ h, filter_pair₄ h]

/-- The sign in `n_ik = ± n_im n_mk`. -/
def ε (i m k : ℕ) : ℤˣ := -(A.δ i k {m} m * A.π i m k ∅ ∅)

/-- **The laws imply the cocycle condition.** -/
lemma cocycle (h1 : i < l) (h2 : l < m) (h3 : m < k) (h4 : k < N) :
    A.ε i l m * A.ε i m k = A.ε i l k * A.ε l m k := by
  have hS : ({l, m} : Finset ℕ) ⊆ Finset.Ioo i k := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [Finset.mem_Ioo]; omega
  have hone : ∀ S : Finset ℕ, S.card ≠ 0 → one (1 : ℤ) S = 0 := fun S h => one_of_ne (Finset.card_ne_zero.mp h)
  have h0 : one (1 : ℤ) ∅ = 1 := by simp [one]
  -- `d d e = 0`
  have e1 := A.d_d i k h4 (one 1) {l, m} hS
  rw [d_pair A h2, d_one_single, d_one_single] at e1
  -- the Leibniz rule at `m` and at `l`
  have e2 := A.leibniz i m k (h1.trans h2) h3 h4 0 (one 1) (one 1) hone {l, m} hS
  rw [d_pair A h2, mul_one_single, mul_one_single, mul_pair_right A h2, mul_pair_right A h2, d_one_single,
    ite_eq_left rfl, ite_eq_right h2.ne', h0, one_of_ne (Finset.singleton_nonempty l)] at e2
  have e3 := A.leibniz i l k h1 (h2.trans h3) h4 0 (one 1) (one 1) hone {l, m} hS
  rw [d_pair A h2, mul_one_single, mul_one_single, mul_pair_left A h2, mul_pair_left A h2, d_one_single,
    ite_eq_left rfl, ite_eq_right h2.ne, h0, one_of_ne (Finset.singleton_nonempty m)] at e3
  -- associativity
  have e4 := A.assoc i l m k h1 h2 h3 h4 (one 1) (one 1) (one 1) {l, m} hS
  rw [mul_pair_right A h2, mul_pair_left A h2, mul_one_single, mul_one_single, ite_eq_left rfl, ite_eq_left rfl, h0] at e4
  simp only [Units.smul_def, smul_eq_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, pow_one,
    neg_mul] at e1 e2 e3 e4
  unfold ε
  refine Units.ext ?_
  push_cast
  generalize (A.δ i k {l, m} l) = d1 at *
  generalize (A.δ i k {l, m} m) = d2 at *
  generalize (A.δ i k {m} m) = dm at *
  generalize (A.δ i k {l} l) = dl at *
  generalize (A.δ i m {l} l) = d3 at *
  generalize (A.δ l k {m} m) = d4 at *
  generalize (A.π i m k ∅ ∅) = p1 at *
  generalize (A.π i l k ∅ ∅) = p2 at *
  generalize (A.π i m k {l} ∅) = p3 at *
  generalize (A.π i l k ∅ {m}) = p4 at *
  generalize (A.π i l m ∅ ∅) = p5 at *
  generalize (A.π l m k ∅ ∅) = p6 at *
  rcases Int.units_eq_one_or d1 with rfl | rfl <;> rcases Int.units_eq_one_or d2 with rfl | rfl <;>
  rcases Int.units_eq_one_or dm with rfl | rfl <;> rcases Int.units_eq_one_or dl with rfl | rfl <;>
  simp only [Units.val_one, Units.val_neg, one_mul, mul_one, neg_mul, mul_neg, neg_neg] at e1 e2 e3 e4 ⊢ <;>
  first
  | (exfalso; omega)
  | (rcases Int.units_eq_one_or d3 with rfl | rfl <;> rcases Int.units_eq_one_or d4 with rfl | rfl <;>
     rcases Int.units_eq_one_or p5 with rfl | rfl <;> rcases Int.units_eq_one_or p6 with rfl | rfl <;>
     simp only [Units.val_one, Units.val_neg, one_mul, mul_one, neg_mul, mul_neg, neg_neg] at * <;> omega)

end signs

/-- A family of numbers `n_ij`, `i < j`. -/
abbrev Family (N : ℕ) (R : Type*) : Type _ := (p q : ℕ) → p < q → q < N → R

/-- **The Maurer-Cartan equation** `d B + B · B = 0` in `C²_ik`, for `B = ∑ n_ij e_∅` of degree `1`. -/
def IsMC (n : Family N R) : Prop :=
  ∀ i k (hik : i < k) (hk : k < N), ∀ S ⊆ Finset.Ioo i k, S.card = 1 →
    A.d i k (one (n i k hik hk)) S + ∑ j : Finset.Ioo i k, A.mul i j k
      (one (n i j (Finset.mem_Ioo.mp j.2).1 ((Finset.mem_Ioo.mp j.2).2.trans hk)))
      (one (n j k (Finset.mem_Ioo.mp j.2).2 hk)) S = 0

lemma isMC_iff (n : Family N R) : A.IsMC n ↔ ∀ p r q (h1 : p < r) (h2 : r < q) (h3 : q < N),
    n p q (h1.trans h2) h3 = A.ε p r q • (n p r h1 (h2.trans h3) * n r q h2 h3) := by
  have key : ∀ (u v : ℤˣ) (x y : R), u • x + v • y = 0 ↔ x = -(u * v) • y := by
    intro u v x y
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [Units.neg_smul, add_eq_zero_iff_eq_neg, neg_eq_iff_eq_neg]
  have hsum : ∀ i k (hik : i < k) (hk : k < N) m (h : m ∈ Finset.Ioo i k),
      ∑ j : Finset.Ioo i k, A.mul i j k
        (one (n i j (Finset.mem_Ioo.mp j.2).1 ((Finset.mem_Ioo.mp j.2).2.trans hk)))
        (one (n j k (Finset.mem_Ioo.mp j.2).2 hk)) {m} =
      A.π i m k ∅ ∅ • (n i m (Finset.mem_Ioo.mp h).1 ((Finset.mem_Ioo.mp h).2.trans hk) *
        n m k (Finset.mem_Ioo.mp h).2 hk) := by
    intro i k hik hk m h
    rw [Finset.sum_eq_single (⟨m, h⟩ : Finset.Ioo i k)]
    · rw [mul_one_single, ite_eq_left rfl]
    · intro j _ hj
      rw [mul_one_single, ite_eq_right fun h' => hj (Subtype.ext h')]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  constructor
  · intro h p r q h1 h2 h3
    have hr : r ∈ Finset.Ioo p q := Finset.mem_Ioo.mpr ⟨h1, h2⟩
    have e := h p q (h1.trans h2) h3 {r} (Finset.singleton_subset_iff.mpr hr) (Finset.card_singleton r)
    rw [hsum p q (h1.trans h2) h3 r hr, d_one_single] at e
    exact (key _ _ _ _).mp e
  · intro h i k hik hk S hS hc
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hc
    have hm := Finset.singleton_subset_iff.mp hS
    rw [hsum i k hik hk m hm, d_one_single]
    exact (key _ _ _ _).mpr (h i m k (Finset.mem_Ioo.mp hm).1 (Finset.mem_Ioo.mp hm).2 hk)

/-- **Step 3 of the paper, for every differential graded structure of this kind**: the Maurer-Cartan elements
correspond to the families of numbers `(n_e)`, one for each edge `e = (p, p + 1)`. -/
theorem maurerCartan_bijective : Function.Bijective fun (n : {n : Family N R // A.IsMC n}) (e : Fin (N - 1)) =>
    n.1 e (e + 1) (Nat.lt_succ_self _) (by omega) := by
  have h := chain_bijective (R := R) (N := N) A.ε fun i l m k h1 h2 h3 h4 => A.cocycle h1 h2 h3 h4
  exact h.comp (Equiv.subtypeEquivRight fun n => A.isMC_iff n).bijective

end ChainDG

end Thimbles.Rot
