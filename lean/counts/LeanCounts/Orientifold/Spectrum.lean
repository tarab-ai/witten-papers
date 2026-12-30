import LeanCounts.M5.Connected
import LeanCounts.Orientifold.NoStrings
/-! # The eigenvalues of `X` for a zero with strings

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 4, the cases (2) and (3) up to the list
of the eigenvalues. In place of the two formulas of Lemma 4.3 and Lemma 4.4 the proof counts the
weights of one class modulo `ℤ + ℤ w` with the Tits form (`Vac.sum_place_le`).

* `Vac.exists_chain_of_string`: with a string of mass `ν a ≠ 0` the eigenvalues are
  `1/2 + ν a + i (1 - w)` and their negatives.
* `Vac.flavour_of_string`, `Vac.abs_mass_lt`, `Vac.mass_pos_o`: only this flavour and its partner
  occur, `ν a` is larger than the other masses, and for `O(k)` it is positive. Compare formula
  (4.7).
* `Vac.exists_chain_half`: with a string of mass 0 there is no other flavour, the group is `Sp(k)`,
  and the eigenvalues are `1/2 + (i - r) (1 - w)` and their negatives. -/

open Matrix Counts.Vac

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

variable {E Φ : Type} [Fintype E] [DecidableEq E] [Fintype Φ] [DecidableEq Φ]

/-- The pairs of eigenvalues of one class, counted by the Tits form. -/
theorem sum_pairWeight {w : ℝ} (hw : 0 < w) {ι : Type*} [Fintype ι] (f : ι → ℤ × ℤ) (y : ι → ℝ)
    (hy : ∀ i j, y i - y j = ((f i).1 - (f j).1) + ((f i).2 - (f j).2) * w)
    (hs : ∀ i j, (|((f i).2 - (f j).2 : ℝ)| + 1) * w < 1) :
    ∑ i, ∑ j, pairWeight w (y i - y j) = 2 * ∑ᶠ σ, titsFormA (line (mult f) σ) := by
  rw [← pair_count_symm hw (mult f) fun p hp q hq => ?_]
  · have h3 : ∀ p : ℤ × ℤ, ((mult f).sum fun q b => (b : ℤ) *
        (inI (w + (p.1 - q.1) + (p.2 - q.2) * w) + inI (1 - w + (p.1 - q.1) + (p.2 - q.2) * w)
        - inI ((p.1 - q.1) + (p.2 - q.2) * w) - inI (1 + (p.1 - q.1) + (p.2 - q.2) * w))) =
        ∑ j, (inI (w + (p.1 - (f j).1) + (p.2 - (f j).2) * w) +
          inI (1 - w + (p.1 - (f j).1) + (p.2 - (f j).2) * w)
        - inI ((p.1 - (f j).1) + (p.2 - (f j).2) * w) -
          inI (1 + (p.1 - (f j).1) + (p.2 - (f j).2) * w)) := fun p => mult_sum f _
    simp only [mul_assoc, ← Finsupp.mul_sum, h3]
    rw [mult_sum f]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pairWeight, hy, ← add_assoc, ← add_assoc, ← add_assoc, sub_sub]
  · obtain ⟨i, rfl⟩ := exists_of_mem_mult hp
    obtain ⟨j, rfl⟩ := exists_of_mem_mult hq
    have := hs i j
    push_cast; exact this

theorem one_le_finsum_tits {ι : Type*} [Fintype ι] (f : ι → ℤ × ℤ) (i : ι) :
    1 ≤ ∑ᶠ σ, titsFormA (line (mult f) σ) := by
  rw [finsum_eq_sum_of_support_subset _ (finite_line _)]
  exact le_trans (titsFormA_pos (line_mult_ne_zero f i)) (Finset.single_le_sum
    (fun σ _ => titsFormA_nonneg (line (mult f) σ)) (Finset.mem_image.2
      ⟨f i, Finsupp.mem_support_iff.2 (mult_ne_zero f i), rfl⟩))

/-- The strings and the exponents `2x` cancel. -/
theorem string_cancel {w : ℝ} (hw : 0 < w) (p q : ℤ) (hq : (2 * |(q : ℝ)| + 1) * w < 1) :
    let x : ℝ := 1 / 2 + p + q * w
    2 * inI (1 / 2 + x) = inI (w + (x + x)) + inI (1 - w + (x + x)) +
      (inI (x + x) + inI (1 + (x + x))) := by
  have key : ∀ p q : ℤ, 0 ≤ p → (2 * |(q : ℝ)| + 1) * w < 1 →
      2 * inI (1 / 2 + ev w (p, q)) = inI (w + (ev w (p, q) + ev w (p, q))) +
        inI (1 - w + (ev w (p, q) + ev w (p, q))) +
          (inI (ev w (p, q) + ev w (p, q)) + inI (1 + (ev w (p, q) + ev w (p, q)))) := by
    intro p q hp hq
    have h2 := pairWeight_add hw (p := (p, q)) (q := (p, q)) hp hp hq hq
    rw [ite_eq_right (by omega), neg_zero, pairWeight] at h2
    have h3 := single_cancel hw (p := (p, q)) hp hq
    rw [two_mul (ev w (p, q))] at h3
    omega
  intro x
  by_cases hp : 0 ≤ p
  · exact key p q hp hq
  · have h1 := key (-1 - p) (-q) (by omega) (by push_cast; rwa [abs_neg])
    have h2 : ev w (-1 - p, -q) = -x := by simp only [ev, x]; push_cast; ring
    rw [h2, ← inI_one_sub (1 / 2 + -x), ← inI_one_sub (w + _), ← inI_one_sub (1 - w + _),
      ← inI_one_sub (-x + -x), ← inI_one_sub (1 + (-x + -x)),
      show 1 - (1 / 2 + -x) = 1 / 2 + x by ring, show 1 - (w + (-x + -x)) = 1 - w + (x + x) by ring,
      show 1 - (1 - w + (-x + -x)) = w + (x + x) by ring,
      show 1 - (-x + -x) = 1 + (x + x) by ring, show 1 - (1 + (-x + -x)) = x + x by ring] at h1
    linarith

namespace Vac
variable {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {K : Kind}
  {z : Vac g η w ν} {x : E → ℝ}

theorem eig_of_string (hX : z.X = diagonal fun i => (x i : ℂ)) {i : E} {a : Φ} (h : z.I i a ≠ 0) :
    x i = 1 / 2 + ν a :=
  Counts.Vac.diagonal_mul_iff.1 (hX ▸ z.eqI) i a h

theorem _root_.Counts.Orientifold.Forms.exists_partner (hF : Forms K g η ν) (a : Φ) :
    ∃ b, η a b ≠ 0 ∧ ν b = -ν a := by
  have h1 : (η * ηᴴ) a a ≠ 0 := by rw [hF.η_unit', one_apply_eq]; exact one_ne_zero
  rw [Matrix.mul_apply] at h1
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h2 := left_ne_zero_of_mul hb
  exact ⟨b, h2, by have := hF.η_ν a b h2; linarith⟩

section
variable (hF : Forms K g η ν) (hX : z.X = diagonal fun i => (x i : ℂ)) (hκ : z.kappa2 K = 0)
  (hw : Param E w ν)
include hF hX hκ hw

/-- All eigenvalues are `± (1/2 + ν a + p + q w)` with small `q`. -/
theorem exists_coord {i₀ : E} {c : ℝ} (hc : x i₀ = c) (j : E) :
    ∃ p q : ℤ, |q| < Fintype.card E ∧ (x j = c + p + q * w ∨ x j = -(c + p + q * w)) := by
  classical
  let S : ℕ → Finset E := fun m => Finset.univ.filter fun j =>
    ∃ p q : ℤ, |q| ≤ m ∧ (x j = c + p + q * w ∨ x j = -(c + p + q * w))
  have hS : ∀ m j, j ∈ S m ↔ ∃ p q : ℤ, |q| ≤ m ∧
      (x j = c + p + q * w ∨ x j = -(c + p + q * w)) := fun m j => by simp [S]
  -- a step along `A`, `B` or `g`
  have hstep : ∀ m i j (δ δ' : ℤ), |δ'| ≤ 1 → x i = x j + δ + δ' * w → j ∈ S m → i ∈ S (m + 1) := by
    intro m i j δ δ' hδ h hj
    obtain ⟨p, q, hq, h1 | h1⟩ := (hS m j).1 hj
    · exact (hS _ i).2 ⟨p + δ, q + δ', by have := abs_add_le q δ'; push_cast; omega, Or.inl (by
        rw [h, h1]; push_cast; ring)⟩
    · exact (hS _ i).2 ⟨p - δ, q - δ', by have := abs_sub q δ'; push_cast; omega, Or.inr (by
        rw [h, h1]; push_cast; ring)⟩
  have hsub : ∀ m, S m ⊆ S (m + 1) := fun m j hj => by
    obtain ⟨p, q, hq, h1⟩ := (hS m j).1 hj
    exact (hS _ j).2 ⟨p, q, by push_cast; omega, h1⟩
  have hmem : ∀ m, i₀ ∈ S m := fun m => (hS m i₀).2 ⟨0, 0, by simp, Or.inl (by simp [hc])⟩
  have hclosed : ∀ m, S (m + 1) = S m → ∀ j, j ∈ S m := fun m h j => by
    refine connected hF hX hκ hw (S := {j | j ∈ S m}) (i := i₀) ?_ ?_ ?_ (hmem m)
    · intro i j hij
      have h1 := raisesA hX i j hij
      constructor <;> intro h2 <;> change _ ∈ S m <;> rw [← h]
      · exact hstep m j i 0 (-1) (by simp) (by push_cast; linarith) h2
      · exact hstep m i j 0 1 (by simp) (by push_cast; linarith) h2
    · intro i j hij
      have h1 := raisesB hX i j hij
      constructor <;> intro h2 <;> change _ ∈ S m <;> rw [← h]
      · exact hstep m j i (-1) 1 (by simp) (by push_cast; linarith) h2
      · exact hstep m i j 1 (-1) (by simp) (by push_cast; linarith) h2
    · intro i j hij
      have h1 := add_eq_zero hX hij
      constructor <;> intro h2 <;> obtain ⟨p, q, hq, h3⟩ := (hS m _).1 h2 <;>
        refine (hS m _).2 ⟨p, q, hq, ?_⟩ <;> rcases h3 with h3 | h3
      · right; linarith
      · left; linarith
      · right; linarith
      · left; linarith
  have hcard : ∀ m, (∀ j, j ∈ S m) ∨ m + 1 ≤ (S m).card := fun m => by
    induction m with
    | zero => exact Or.inr (Finset.card_pos.2 ⟨i₀, hmem 0⟩)
    | succ m ih =>
      by_cases h : S (m + 1) = S m
      · exact Or.inl fun j => h ▸ hclosed m h j
      · rcases ih with h1 | h1
        · exact Or.inl fun j => hsub m (h1 j)
        · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub m, Ne.symm h⟩)
          exact Or.inr (by omega)
  have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.2 ⟨i₀⟩
  have h : j ∈ S (Fintype.card E - 1) := by
    rcases hcard (Fintype.card E - 1) with h | h
    · exact h j
    · have h1 : S (Fintype.card E - 1) = Finset.univ :=
        (Finset.card_eq_iff_eq_univ _).1 (le_antisymm (Finset.card_le_univ _) (by omega))
      rw [h1]; exact Finset.mem_univ j
  obtain ⟨p, q, hq, h1⟩ := (hS _ j).1 h
  exact ⟨p, q, by omega, h1⟩

/-- **Case (2)**: if a string of a mass `ν a ≠ 0` occurs, then the eigenvalues are the numbers
`1/2 + ν a + i (1 - w)`, `i < n`, and their negatives. -/
theorem exists_chain_of_string {i₀ : E} {a : Φ} (h : z.I i₀ a ≠ 0) (ha : ν a ≠ 0) :
    ∃ (n : ℕ) (e : Fin n → E), 1 ≤ n ∧ Function.Injective e ∧
      (∀ i, x (e i) = chainX w (1 / 2 + ν a) i) ∧ ∀ j, j ∈ Set.range e ∧
        (∃ p q : ℤ, x j = 1 / 2 + ν a + p + q * w) ∨ j ∉ Set.range e ∧
        (∃ p q : ℤ, x j = -(1 / 2 + ν a + p + q * w)) := by
  classical
  have : Nonempty E := ⟨i₀⟩
  have hw0 := hw.pos
  have h8 := hw.eight
  set c := 1 / 2 + ν a with hc
  have hx₀ : x i₀ = c := eig_of_string hX h
  let Λ : Set ℝ := {t | ∃ p q : ℤ, t = p + q * w}
  have hΛa : ∀ {s t : ℝ}, s ∈ Λ → t ∈ Λ → s + t ∈ Λ := by
    rintro s t ⟨p, q, rfl⟩ ⟨p', q', rfl⟩; exact ⟨p + p', q + q', by push_cast; ring⟩
  have hΛn : ∀ {s : ℝ}, s ∈ Λ → -s ∈ Λ := by
    rintro s ⟨p, q, rfl⟩; exact ⟨-p, -q, by push_cast; ring⟩
  have hΛw : w ∈ Λ := ⟨0, 1, by simp⟩
  have hΛ1 : (1 : ℝ) ∈ Λ := ⟨1, 0, by simp⟩
  have hΛw' : 1 - w ∈ Λ := ⟨1, -1, by push_cast; ring⟩
  have hΛiff : ∀ {s t : ℝ}, s ∈ Λ → (s + t ∈ Λ ↔ t ∈ Λ) := fun {s t} hs =>
    ⟨fun h => by have := hΛa (hΛn hs) h; rwa [neg_add_cancel_left] at this, hΛa hs⟩
  -- the class of `c` is not the class of `-c`
  have h2c : c + c ∉ Λ := by
    rintro ⟨p, q, hpq⟩
    obtain ⟨b, -, hb⟩ := hF.exists_partner a
    have h1 : a = b := hw.inj a b (p - 1) q (by rw [hb]; push_cast; linarith)
    rw [← h1] at hb
    exact ha (by linarith)
  let C : ℝ → Prop := fun t => t - c ∈ Λ
  have hC : ∀ j, C (x j) ↔ ¬ C (-x j) := fun j => by
    constructor
    · intro h1 h2
      apply h2c
      have := hΛn (hΛa h1 h2)
      rwa [show -(x j - c + (-x j - c)) = c + c by ring] at this
    · intro h1
      obtain ⟨p, q, -, h2 | h2⟩ := exists_coord hF hX hκ hw hx₀ j
      · exact ⟨p, q, by rw [h2]; ring⟩
      · exact absurd ⟨p, q, by rw [h2]; ring⟩ h1
  -- the count of the weights in `Λ`
  let F : ℝ → ℤ := fun t => if t ∈ Λ then inI t else 0
  let P : ℝ → ℤ := fun t => if t ∈ Λ then pairWeight w t else 0
  let H : ℝ → ℝ → ℤ := fun s t => if C s ∧ C t then pairWeight w (s - t) else 0
  have h1 := z.sum_place_le hF hX Λ
  rw [← z.kappa2_eq hX, hκ, sum_place K w ν x F] at h1
  have h2 : ∀ i, F (w + (x i + x i)) + F (1 - w + (x i + x i)) +
      (F (x i + x i) + F (1 + (x i + x i))) = 0 := fun i => by
    have h3 : x i + x i ∉ Λ := by
      obtain ⟨p, q, -, h2 | h2⟩ := exists_coord hF hX hκ hw hx₀ i
      · rintro ⟨p', q', h3⟩
        exact h2c ⟨p' - 2 * p, q' - 2 * q, by push_cast; linarith⟩
      · rintro ⟨p', q', h3⟩
        exact h2c ⟨-p' - 2 * p, -q' - 2 * q, by push_cast; linarith⟩
    simp only [F, hΛiff hΛw, hΛiff hΛ1, hΛiff hΛw', h3, ite_false]; rfl
  have h3 : ∀ t, F (w + t) + F (1 - w + t) - (F t + F (1 + t)) = P t := fun t => by
    simp only [F, P, hΛiff hΛw, hΛiff hΛ1, hΛiff hΛw', pairWeight]
    split_ifs <;> ring
  simp only [h2, h3, Finset.sum_const_zero, mul_zero, add_zero] at h1
  have h4 : ∑ i, ∑ j, P (x i + x j) = ∑ i, ∑ j, P (x i - x j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← z.sum_neg hX hF fun t => P (x i + t)]
    simp only [sub_eq_add_neg]
  have h5 : ∀ i j, P (x i - x j) = H (x i) (x j) + H (-x i) (-x j) := fun i j => by
    have h6 : x i - x j ∈ Λ ↔ (C (x i) ↔ C (x j)) := by
      constructor
      · intro h6
        have : x i - c = (x i - x j) + (x j - c) := by ring
        change x i - c ∈ Λ ↔ x j - c ∈ Λ
        rw [this, hΛiff h6]
      · intro h6
        by_cases h7 : C (x i)
        · have := hΛa h7 (hΛn (h6.1 h7))
          rwa [show x i - c + -(x j - c) = x i - x j by ring] at this
        · have h8 : C (-x i) := by_contra fun h => h7 ((hC i).2 h)
          have h9 : C (-x j) := by_contra fun h => h7 (h6.2 ((hC j).2 h))
          have := hΛa h9 (hΛn h8)
          rwa [show -x j - c + -(-x i - c) = x i - x j by ring] at this
    have h7 : pairWeight w (-x i - -x j) = pairWeight w (x i - x j) := by
      rw [← pairWeight_neg]; congr 1; ring
    simp only [P, H, h6, h7]
    have h8 := hC i
    have h9 := hC j
    by_cases hi : C (x i) <;> by_cases hj : C (x j) <;> by_cases hi' : C (-x i) <;>
      by_cases hj' : C (-x j) <;> simp_all
  have h6 : ∑ i, ∑ j, H (-x i) (-x j) = ∑ i, ∑ j, H (x i) (x j) := by
    rw [z.sum_neg hX hF fun s => ∑ j, H s (-x j)]
    exact Finset.sum_congr rfl fun i _ => z.sum_neg hX hF fun t => H (x i) t
  rw [h4] at h1
  simp only [h5, Finset.sum_add_distrib] at h1
  rw [h6] at h1
  -- the eigenvalues of the class of `c`
  let n := Fintype.card {j // C (x j)}
  let e₀ : Fin n ≃ {j // C (x j)} := (Fintype.equivFin _).symm
  have hsum : ∀ G : E → ℤ, ∑ i, G (e₀ i) = ∑ j, if C (x j) then G j else 0 := fun G => by
    rw [e₀.sum_comp fun v => G v, ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun j => by simp) G).symm
  choose p q hq hpq using exists_coord hF hX hκ hw hx₀
  have hpq' : ∀ i, x (e₀ i) = c + p (e₀ i) + q (e₀ i) * w := fun i => by
    refine (hpq (e₀ i)).resolve_right fun h7 => (hC _).1 (e₀ i).2 ⟨p (e₀ i), q (e₀ i), ?_⟩
    rw [h7]; ring
  let f : Fin n → ℤ × ℤ := fun i => (p (e₀ i), q (e₀ i))
  have hE : (1 : ℝ) ≤ Fintype.card E := by exact_mod_cast Fintype.card_pos (α := E)
  have h7 : ∑ i, ∑ j, H (x i) (x j) = 2 * ∑ᶠ σ, titsFormA (line (mult f) σ) := by
    rw [← sum_pairWeight hw0 f (fun i => x (e₀ i)) (fun i j => by rw [hpq', hpq']; ring)
      fun i j => ?_]
    · rw [hsum fun a => ∑ j, pairWeight w (x a - x (e₀ j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsum fun b => pairWeight w (x i - x b)]
      by_cases h9 : C (x i)
      · simp only [H, h9, true_and, ite_true]
      · simp only [H, h9, false_and, ite_false, Finset.sum_const_zero]
    · have h9 : ∀ j, |(q j : ℝ)| < Fintype.card E := fun j => by exact_mod_cast hq j
      have h10 := abs_sub (q (e₀ i) : ℝ) (q (e₀ j))
      have h11 := h9 (e₀ i); have h12 := h9 (e₀ j)
      have := hw.small
      simp only [f]
      nlinarith
  rw [h7] at h1
  -- the strings
  have hi₀ : C (x i₀) := ⟨0, 0, by rw [hx₀]; simp⟩
  let i₁ : Fin n := e₀.symm ⟨i₀, hi₀⟩
  have hT := one_le_finsum_tits f i₁
  have hstr : ∀ i, inI (c - x (e₀ i)) ≤ ∑ i, ∑ b, F (1 / 2 + ν b - x i) := fun i => by
    have h9 : inI (c - x (e₀ i)) = F (1 / 2 + ν a - x (e₀ i)) := by
      have : c - x (e₀ i) ∈ Λ := by
        have := hΛn (e₀ i).2; rwa [neg_sub] at this
      simp only [F, ← hc, this, ite_true]
    rw [h9]
    have h10 : ∀ t, 0 ≤ F t := fun t => by
      simp only [F]; split_ifs
      · exact inI_nonneg _
      · exact le_rfl
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ b, F (1 / 2 + ν b - x i))
      (fun i _ => Finset.sum_nonneg fun b _ => h10 _) (Finset.mem_univ (e₀ i : E)))
    exact Finset.single_le_sum (f := fun b => F (1 / 2 + ν b - x (e₀ i)))
      (fun b _ => h10 _) (Finset.mem_univ a)
  have hstr' : ∀ i, inI (c - x (e₀ i)) = 0 := fun i => by
    have := hstr i; have := inI_nonneg (c - x (e₀ i)); omega
  have hn : 1 ≤ n := by have := i₁.2; omega
  obtain ⟨σ, r, e₁, he₁⟩ :=
    exists_interval hn f (by have := hstr i₁; have := inI_nonneg (c - x (e₀ i₁)); omega)
  have hx : ∀ i, x (e₀ (e₁ i)) = c + σ * w + (r + i) * (1 - w) := fun i => by
    rw [hpq', show p (e₀ (e₁ i)) = r + i from congrArg Prod.fst (he₁ i),
      show q (e₀ (e₁ i)) = σ - (r + i) from congrArg Prod.snd (he₁ i)]
    push_cast; ring
  -- the first eigenvalue is `c`
  have hfirst : (σ : ℝ) * w + r * (1 - w) = 0 := by
    let i₂ := e₁.symm i₁
    have h9 : c = c + σ * w + (r + i₂) * (1 - w) := by
      rw [← hx, ← hx₀]; simp [i₂, i₁]
    by_cases h10 : (i₂ : ℕ) = 0
    · rw [h10] at h9; push_cast at h9; linarith
    · have h11 := hstr' (e₁ ⟨i₂ - 1, by omega⟩)
      rw [hx, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h10),
        show c - (c + σ * w + (r + ((i₂ : ℕ) - (1 : ℕ) : ℝ)) * (1 - w)) = 1 - w by
          push_cast; linarith, inI_eq_one (by linarith) (by linarith)] at h11
      exact absurd h11 one_ne_zero
  refine ⟨n, fun i => e₀ (e₁ i), hn, fun i j hij => ?_, fun i => ?_, fun j => ?_⟩
  · exact e₁.injective (e₀.injective (Subtype.ext hij))
  · rw [hx, chainX]; linarith
  · by_cases hj : C (x j)
    · obtain ⟨p', q', h9⟩ := hj
      exact Or.inl ⟨⟨e₁.symm (e₀.symm ⟨j, ⟨p', q', h9⟩⟩), by simp⟩, p', q', by linarith⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩; exact hj (e₀ (e₁ i)).2
      · obtain ⟨p', q', h9⟩ := by_contra fun h => hj ((hC j).2 h)
        exact ⟨p', q', by linarith⟩

/-- Only one pair of flavours occurs. -/
theorem flavour_of_string {i₀ i : E} {a b : Φ} (h : z.I i₀ a ≠ 0) (h' : z.I i b ≠ 0) :
    b = a ∨ ν b = -ν a := by
  have h1 := eig_of_string hX h'
  obtain ⟨c, -, hc⟩ := hF.exists_partner a
  obtain ⟨p, q, -, h2 | h2⟩ := exists_coord hF hX hκ hw (eig_of_string hX h) i
  · exact Or.inl (hw.inj b a p q (by linarith))
  · have h3 : b = c := hw.inj b c (-1 - p) (-q) (by rw [hc]; push_cast; linarith)
    rw [h3]; exact Or.inr hc

/-- The masses of the other flavours are smaller than the mass that occurs. -/
theorem abs_mass_lt {i₀ : E} {a b : Φ} (h : z.I i₀ a ≠ 0) (hb : b ≠ a) (hb' : ν b ≠ -ν a) :
    |ν b| < ν a := by
  have hw0 := hw.pos
  have : Nonempty E := ⟨i₀⟩
  have h8 := hw.eight
  have key : ∀ b, b ≠ a → ν b ≠ -ν a → ν b ≤ ν a := fun b hb hb' => by
    have h1 := not_mem_of_unused hF hX hκ hw (b := b) (fun c hc i => by
      by_contra h2
      rcases flavour_of_string hF hX hκ hw h h2 with h3 | h3
      · rcases hc with hc | hc
        · have := hF.η_ν b c hc
          rw [h3] at this; exact hb' this
        · exact hb (hc ▸ h3)
      · rcases hc with hc | hc
        · have := hF.η_ν b c hc
          exact hb (hw.inj b a 0 0 (by push_cast; linarith))
        · exact hb' (hc ▸ h3)) i₀
    rw [eig_of_string hX h] at h1
    have h2 := abs_lt.1 (show |ν a| < w / 2 by linarith [hw.mass a])
    have h3 := abs_lt.1 (show |ν b| < w / 2 by linarith [hw.mass b])
    rcases h1 with h1 | h1 <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have hne : ν b ≠ ν a := fun h => hb (hw.inj b a 0 0 (by push_cast; linarith))
  obtain ⟨c, -, hc⟩ := hF.exists_partner b
  have h1 := key b hb hb'
  have h2 := key c (fun h => hb' (by rw [h] at hc; linarith)) fun h => hne (by linarith)
  refine abs_lt.2 ⟨lt_of_le_of_ne (by linarith) (Ne.symm hb'), lt_of_le_of_ne h1 hne⟩

/-- For `O(k)` the mass that occurs is positive. -/
theorem mass_pos_o (hK : K = .o) {i₀ : E} {a : Φ} (h : z.I i₀ a ≠ 0) : 0 < ν a := by
  have : Nonempty E := ⟨i₀⟩
  have hw0 := hw.pos
  have h8 := hw.eight
  by_contra hneg
  push Not at hneg
  subst hK
  have hη : ∀ b c, η c b = -η b c := fun b c => by
    have h1 := congrFun₂ hF.η_tr b c
    simpa [Kind.sign] using h1
  obtain ⟨b, hb, hb'⟩ := hF.exists_partner a
  have hab : b ≠ a := fun h1 => hb (by
    have h2 := hη a b
    rw [h1] at h2 ⊢; exact self_eq_neg.1 h2)
  -- the partner does not occur
  have hIb : ∀ i, z.I i b = 0 := fun i => by
    by_contra h1
    have h2 := eig_of_string hX h
    have h3 := eig_of_string hX h1
    have hν : ν a ≠ 0 := fun h0 => hab (hw.inj b a 0 0 (by rw [hb', h0]; simp))
    obtain ⟨n, e, -, -, he, hj⟩ := exists_chain_of_string hF hX hκ hw h hν
    obtain ⟨n', e', -, -, he', hj'⟩ := exists_chain_of_string hF hX hκ hw h1
      (by rw [hb']; exact neg_ne_zero.2 hν)
    obtain ⟨j, hj1⟩ := exists_neg hF hX i₀
    rcases hj' j with ⟨⟨l, hl⟩, -⟩ | ⟨-, p, q, h4⟩
    · have h5 := he' l
      rw [hl, hj1, h2, hb', chainX] at h5
      have h6 : (0 : ℝ) ≤ l * (1 - w) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
    · have h5 := hw.inj a b p q (by linarith)
      exact hab h5.symm
  let i : Matrix E Φ ℂ := of fun j c => if c = b then z.I j a else 0
  have hi : i * η * z.Iᵀ + z.I * η * iᵀ = 0 := by
    have h1 : ∀ j l, (i * η * z.Iᵀ) j l = z.I j a * η b a * z.I l a := fun j l => by
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · rw [Matrix.mul_apply, Finset.sum_eq_single b]
        · simp [i]
        · intro c _ hc; simp [i, hc]
        · simp
      · intro c _ hc
        by_cases h2 : z.I l c = 0
        · rw [transpose_apply, h2, mul_zero]
        · rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
          intro d _
          by_cases hd : d = b
          · by_cases h3 : η d c = 0
            · rw [h3, mul_zero]
            · have h4 := hF.η_ν d c h3
              rw [hd, hb'] at h4
              exact absurd (hw.inj c a 0 0 (by push_cast; linarith)) hc
          · simp [i, hd]
      · simp
    have h2 : z.I * η * iᵀ = -(i * η * z.Iᵀ)ᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hF.η_tr, Matrix.smul_mul,
        Matrix.mul_smul, ← Matrix.mul_assoc]
      simp [Kind.sign]
    rw [h2]
    ext j l
    rw [Matrix.add_apply, Matrix.neg_apply, transpose_apply, h1, h1, Matrix.zero_apply]
    ring
  have h1 := eig_of_string hX h
  have h2 := abs_lt.1 (show |ν a| < w / 2 by linarith [hw.mass a])
  have hν : ν a ≠ 0 := fun h0 => hab (hw.inj b a 0 0 (by rw [hb', h0]; simp))
  have hν' : ν a < 0 := lt_of_le_of_ne hneg hν
  obtain ⟨ξ, hξ⟩ := strings_exact hF hX hκ hw (s := 2 * ν a) ⟨by linarith [h2.1], by linarith⟩
    (i := i) (by
      rw [hX]
      ext j c
      rw [diagonal_mul, mul_diagonal]
      by_cases hc : c = b
      · by_cases h3 : z.I j a = 0
        · simp [i, hc, h3]
        · rw [eig_of_string hX h3, hc, hb', mul_comm]; congr 2; ring
      · simp [i, hc])
    (by rw [← Matrix.add_mul, hi, Matrix.zero_mul])
  have h3 := congrFun₂ hξ i₀ b
  rw [Matrix.mul_apply, Finset.sum_eq_zero fun j _ => by rw [hIb, mul_zero]] at h3
  exact h (by simpa [i] using h3)

/-- **Case (3)**: if a string of mass 0 occurs, then the eigenvalues are the numbers
`1/2 + (i - r) (1 - w)`, `i < n`, with one `r < n`, and their negatives. -/
theorem exists_chain_half {i₀ : E} {a : Φ} (h : z.I i₀ a ≠ 0) (ha : ν a = 0) :
    (∀ b, b = a) ∧ K = .sp ∧ ∃ (n r : ℕ) (e : Fin n → E), r < n ∧ Function.Injective e ∧
      (∀ i, x (e i) = 1 / 2 + ((i : ℝ) - r) * (1 - w)) ∧
        ∀ j, j ∈ Set.range e ∨ ∃ i, x j = -x (e i) := by
  classical
  have : Nonempty E := ⟨i₀⟩
  have hw0 := hw.pos
  have h8 := hw.eight
  have hΦ : ∀ b, b = a := fun b => by
    by_contra hb
    have h1 := abs_mass_lt hF hX hκ hw h hb fun h2 =>
      hb (hw.inj b a 0 0 (by rw [h2, ha]; simp))
    rw [ha] at h1
    exact absurd h1 (not_lt.2 (abs_nonneg _))
  have hK : K = .sp := by
    cases K with
    | sp => rfl
    | o => exact absurd ha (mass_pos_o hF hX hκ hw rfl h).ne'
  refine ⟨hΦ, hK, ?_⟩
  have hx₀ : x i₀ = 1 / 2 := by rw [eig_of_string hX h, ha, add_zero]
  have hco : ∀ j, ∃ p q : ℤ, |q| < Fintype.card E ∧ x j = 1 / 2 + p + q * w := fun j => by
    obtain ⟨p, q, hq, h1 | h1⟩ := exists_coord hF hX hκ hw hx₀ j
    · exact ⟨p, q, hq, h1⟩
    · exact ⟨-1 - p, -q, by rwa [abs_neg], by rw [h1]; push_cast; ring⟩
  choose p q hq hpq using hco
  let f : E → ℤ × ℤ := fun j => (p j, q j)
  have hf : ∀ j (p' q' : ℤ), x j = 1 / 2 + p' + q' * w → f j = (p', q') := fun j p' q' h1 => by
    rw [hpq] at h1
    have := eq_of_irrational hw.irr (a := p j) (b := q j) (a' := p') (b' := q') (by linarith)
    exact Prod.ext this.1 this.2
  have hq' : ∀ j, |(q j : ℝ)| < Fintype.card E := fun j => by exact_mod_cast hq j
  have hE : (1 : ℝ) ≤ Fintype.card E := by exact_mod_cast Fintype.card_pos (α := E)
  have hsm := hw.small
  -- the sum of the Tits forms is 2
  have h1 : ∑ᶠ σ, titsFormA (line (mult f) σ) = 2 := by
    have h2 := two_mul_kappa2_add K w ν x
    rw [← z.kappa2_eq hX, hκ] at h2
    have h3 : ∀ i, ∑ b, inI (1 / 2 + ν b + x i) = inI (1 / 2 + x i) := fun i => by
      rw [Finset.sum_eq_single a (fun b _ hb => absurd (hΦ b) hb) (by simp), ha, add_zero]
    have h4 : ∀ i, inI (w + (x i + x i)) + inI (1 - w + (x i + x i)) +
        (inI (x i + x i) + inI (1 + (x i + x i))) = 2 * inI (1 / 2 + x i) := fun i => by
      rw [hpq]
      exact (string_cancel hw0 (p i) (q i) (by nlinarith [hq' i])).symm
    simp only [h3, h4, ← Finset.mul_sum] at h2
    have h5 : ∑ i, ∑ j, pairWeight w (x i + x j) = ∑ i, ∑ j, pairWeight w (x i - x j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← z.sum_neg hX hF fun t => pairWeight w (x i + t)]
      simp only [sub_eq_add_neg]
    rw [h5, sum_pairWeight hw0 f x (fun i j => by rw [hpq, hpq]; ring) fun i j => ?_, hK] at h2
    · simp only [Kind.sign] at h2; linarith
    · have h10 := abs_sub (q i : ℝ) (q j)
      have h11 := hq' i; have h12 := hq' j
      simp only [f]
      nlinarith
  -- there are exactly two lines
  have hfin := finite_line (mult f)
  have h0 : f i₀ = (0, 0) := hf i₀ 0 0 (by rw [hx₀]; simp)
  obtain ⟨j₀, hj₀⟩ := exists_neg hF hX i₀
  have h0' : f j₀ = (-1, 0) := hf j₀ (-1) 0 (by rw [hj₀, hx₀]; push_cast; ring)
  have hpos : ∀ j, 1 ≤ titsFormA (line (mult f) ((f j).1 + (f j).2)) := fun j =>
    titsFormA_pos (line_mult_ne_zero f j)
  have hmem : ∀ j, (f j).1 + (f j).2 ∈ (mult f).support.image fun p => p.1 + p.2 := fun j =>
    Finset.mem_image.2 ⟨f j, Finsupp.mem_support_iff.2 (mult_ne_zero f j), rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hfin] at h1
  have hm0 := hmem i₀
  have hm1 := hmem j₀
  have hp0 := hpos i₀
  have hp1 := hpos j₀
  rw [h0] at hm0 hp0
  rw [h0'] at hm1 hp1
  simp only [add_zero] at hm0 hm1 hp0 hp1
  have hnn : ∀ σ, 0 ≤ titsFormA (line (mult f) σ) := fun σ => titsFormA_nonneg _
  have hsub2 : ∀ T : Finset ℤ, T ⊆ ((mult f).support.image fun p => p.1 + p.2) →
      ∑ σ ∈ T, titsFormA (line (mult f) σ) ≤ 2 := fun T hT => by
    rw [← h1]; exact Finset.sum_le_sum_of_subset_of_nonneg hT fun σ _ _ => hnn σ
  have h2 := hsub2 {0, -1} (Finset.insert_subset hm0 (Finset.singleton_subset_iff.2 hm1))
  rw [Finset.sum_pair (by decide)] at h2
  have h3 : ∀ j, (f j).1 + (f j).2 = 0 ∨ (f j).1 + (f j).2 = -1 := fun j => by
    by_contra hc
    push Not at hc
    have h4 := hsub2 {(f j).1 + (f j).2, 0, -1} (Finset.insert_subset (hmem j)
      (Finset.insert_subset hm0 (Finset.singleton_subset_iff.2 hm1)))
    rw [Finset.sum_insert (by simp [hc.1, hc.2]), Finset.sum_pair (by decide)] at h4
    have := hpos j
    omega
  -- the line 0
  let n := Fintype.card {j // (f j).1 + (f j).2 = 0}
  let e₀ : Fin n ≃ {j // (f j).1 + (f j).2 = 0} := (Fintype.equivFin _).symm
  let f' : Fin n → ℤ × ℤ := fun i => f (e₀ i)
  let i₁ : Fin n := e₀.symm ⟨i₀, by rw [h0]; rfl⟩
  have hn : 1 ≤ n := by have := i₁.2; omega
  have h4 : ∑ᶠ σ, titsFormA (line (mult f') σ) ≤ 1 := by
    rw [finsum_eq_single _ 0 fun σ hσ => ?_]
    · have h5 : line (mult f') 0 = line (mult f) 0 := by
        ext j
        rw [line_apply, line_apply, mult_apply, mult_apply]
        congr 1
        refine Finset.card_bij (fun i _ => (e₀ i : E)) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
        · intro i _ i' _ hii; exact e₀.injective (Subtype.ext hii)
        · intro l hl
          have hl' := (Finset.mem_filter.1 hl).2
          refine ⟨e₀.symm ⟨l, by rw [hl']; ring⟩, ?_, by simp⟩
          exact Finset.mem_filter.2
            ⟨Finset.mem_univ _, by simp only [f', Equiv.apply_symm_apply]; exact hl'⟩
      rw [h5]; omega
    · have h5 : line (mult f') σ = 0 := by
        ext j
        rw [line_apply, mult_apply, Finset.card_eq_zero.2]
        · rfl
        · refine Finset.filter_eq_empty_iff.2 fun i _ hi => hσ ?_
          have h6 := (e₀ i).2
          rw [show f (e₀ i) = (j, σ - j) from hi] at h6
          simp only at h6; omega
      rw [h5, titsFormA_zero]
  obtain ⟨σ, r, e₁, he₁⟩ := exists_interval hn f' h4
  have hσ : σ = 0 := by
    have h5 := (e₀ (e₁ ⟨0, hn⟩)).2
    rw [show f (e₀ (e₁ ⟨0, hn⟩)) = _ from he₁ ⟨0, hn⟩] at h5
    simp only at h5; omega
  let i₂ := e₁.symm i₁
  have hr : r + (i₂ : ℕ) = 0 := by
    have h5 : f' (e₁ i₂) = (0, 0) := by simp only [f', i₂, i₁, Equiv.apply_symm_apply]; exact h0
    rw [he₁] at h5
    exact congrArg Prod.fst h5
  have hx : ∀ i, x (e₀ (e₁ i)) = 1 / 2 + ((i : ℝ) - (i₂ : ℕ)) * (1 - w) := fun i => by
    have h5 := he₁ i
    rw [hpq, show p (e₀ (e₁ i)) = r + i from congrArg Prod.fst h5,
      show q (e₀ (e₁ i)) = σ - (r + i) from congrArg Prod.snd h5, hσ,
      show r = -((i₂ : ℕ) : ℤ) by omega]
    push_cast; ring
  refine ⟨n, i₂, fun i => e₀ (e₁ i), i₂.2, fun i j hij => ?_, hx, fun j => ?_⟩
  · exact e₁.injective (e₀.injective (Subtype.ext hij))
  · rcases h3 j with hj | hj
    · exact Or.inl ⟨e₁.symm (e₀.symm ⟨j, hj⟩), by simp⟩
    · obtain ⟨l, hl⟩ := exists_neg hF hX j
      have h5 : f l = (-1 - (f j).1, -(f j).2) := hf l _ _ (by
        rw [hl, hpq]; simp only [f]; push_cast; ring)
      refine Or.inr ⟨e₁.symm (e₀.symm ⟨l, by rw [h5]; simp only; omega⟩), ?_⟩
      simp [hl]

end
end Vac
end Orientifold
end Counts
