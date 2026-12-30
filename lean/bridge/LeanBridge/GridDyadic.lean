/-
Context (true and complete): pure mathematics (a grid of dyadic boxes for a Lipschitz function, in
Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Step 0 of the proof of Theorem 19.1 of the paper on Hausel's conjecture in odd degree
(`note-hausel-all/part2-forms.tex`, Section "Step 0: the cells", label `ss:cells`): the boxes, in
coordinates and without a manifold. A box `D = ∏ [-w j, w j]` is divided into boxes with sides
between `η s / 2` and `η s`, and these are divided into halves again and again, as long as the size
`s / 2 ^ i` is large against a given Lipschitz function `f` (in the paper `ŝ = max (A₂ σ_P) R_τ`).

* `Dyadic`: the numbers `w`, `N`, `s`, `i₀` and the function `f`; `Dyadic.IsValid`: what is assumed.
* `Dyadic.Refined`, `Dyadic.Good`: the box is divided; the box is good.
* `Dyadic.le_three`: the formula (e:mingood).
* `Dyadic.isGrid`: the cells are a grid, with (G1) and (G2).
* `exists_grid`: **the result**, for a function with values in `[R, s]`; an example is at the end.

Differences to the paper: the maximum norm of the coordinates in place of the norm `𝒩`; the sides of
the boxes of level 0 are always `≥ η s / 2`, since `η` is taken so small that the sides of `D` are
at least `η s` (the paper allows boxes with a shorter side, equal to that of `D`). So `c₁ = η / 2`.
-/
import LeanBridge.Grid

open Set

namespace LeanBridge.Grid

/-- The data of the dyadic boxes: the half sides `w` of `D`, the numbers `N` of the boxes of level
0, the size `s`, the function `f`, and the last level `i₀`. -/
structure Dyadic (m : ℕ) where
  w : Fin m → ℝ
  N : Fin m → ℕ
  s : ℝ
  f : (Fin m → ℝ) → ℝ
  i₀ : ℕ

namespace Dyadic

variable {m : ℕ} (d : Dyadic m)

/-- The size `s / 2 ^ i` of level `i`. -/
noncomputable def S (i : ℕ) : ℝ := d.s / 2 ^ i

/-- The sides of the boxes of level `i`. -/
noncomputable def h (i : ℕ) (j : Fin m) : ℝ := 2 * d.w j / d.N j / 2 ^ i

/-- The lower ends of the box of level `i` with the index `k`. -/
noncomputable def lo (i : ℕ) (k : Fin m → ℕ) (j : Fin m) : ℝ := -d.w j + k j * d.h i j
/-- The upper ends of the box of level `i` with the index `k`. -/
noncomputable def hi (i : ℕ) (k : Fin m → ℕ) (j : Fin m) : ℝ := -d.w j + (k j + 1) * d.h i j

/-- The box of level `i` with the index `k`. -/
noncomputable def box (i : ℕ) (k : Fin m → ℕ) : Set (Fin m → ℝ) := Icc (d.lo i k) (d.hi i k)

/-- The indices of the boxes in `D`. -/
def Idx (i : ℕ) (k : Fin m → ℕ) : Prop := ∀ j, k j < d.N j * 2 ^ i

/-- The box is divided: there is one more level, and `f ≤ s / 2 ^ (i + 1)` on the box. -/
def Refined (i : ℕ) (k : Fin m → ℕ) : Prop := i + 1 ≤ d.i₀ ∧ ∀ x ∈ d.box i k, d.f x ≤ d.S (i + 1)

/-- **The good boxes**: those of level 0, and the parts of the boxes which are divided. -/
def Good : ℕ → (Fin m → ℕ) → Prop
  | 0, _ => True
  | i + 1, k => d.Refined i fun j => k j / 2

/-- The cells: `(i, k, false)` is the shell cell over a good box of level `i ≥ 1`, `(i, k, true)` is
the bottom cell over a minimal good box, that is a good box which is not divided. -/
def IsCell (v : ℕ × (Fin m → ℕ) × Bool) : Prop :=
  d.Idx v.1 v.2.1 ∧ d.Good v.1 v.2.1 ∧ if v.2.2 then ¬d.Refined v.1 v.2.1 else 1 ≤ v.1

/-- The cell with the index `v`. -/
noncomputable def cell (v : ℕ × (Fin m → ℕ) × Bool) : Cell m :=
  ⟨d.lo v.1 v.2.1, d.hi v.1 v.2.1, d.S v.1, v.2.2⟩

/-- **What is assumed** on the data: the sides of level 0 lie between `η s / 2` and `η s`; `f` has
values in `[R, s]` and is Lipschitz on `D` for the maximum norm, with a constant `Λ` which is small
against `1 / η`; `R ≤ s / 2 ^ i₀ < 2 R`. -/
structure IsValid (R η Λ : ℝ) : Prop where
  R_pos : 0 < R
  η_pos : 0 < η
  η_le : η ≤ 1
  Λη_le : Λ * η ≤ 1 / 16
  Λ_nonneg : 0 ≤ Λ
  N_pos : ∀ j, 0 < d.N j
  side_le : ∀ j, d.h 0 j ≤ η * d.s
  le_side : ∀ j, η / 2 * d.s ≤ d.h 0 j
  lip : ∀ x ∈ Icc (-d.w) d.w, ∀ y ∈ Icc (-d.w) d.w, |d.f x - d.f y| ≤ Λ * dist x y
  le_f : ∀ x ∈ Icc (-d.w) d.w, R ≤ d.f x
  f_le : ∀ x ∈ Icc (-d.w) d.w, d.f x ≤ d.s
  R_le : R ≤ d.S d.i₀
  lt_R : d.S d.i₀ < 2 * R

/-! ### Boxes with a small distance -/

/-- If the sides of two boxes have distances `≤ δ`, there are points with a distance `≤ δ`. -/
theorem exists_dist_le {l u l' u' : Fin m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h1 : ∀ j, l j ≤ u j)
    (h2 : ∀ j, l' j ≤ u' j) (h3 : ∀ j, l' j ≤ u j + δ ∧ l j ≤ u' j + δ) :
    ∃ x ∈ Icc l u, ∃ x' ∈ Icc l' u', dist x x' ≤ δ := by
  refine ⟨fun j => min (max (l j) (l' j)) (u j), ⟨fun j => le_min (le_max_left _ _) (h1 j),
    fun j => min_le_right _ _⟩, fun j => min (max (l j) (l' j)) (u' j),
    ⟨fun j => le_min (le_max_right _ _) (h2 j), fun j => min_le_right _ _⟩,
    (dist_pi_le_iff hδ).2 fun j => ?_⟩
  have h4 := h1 j
  have h5 := h2 j
  obtain ⟨h6, h7⟩ := h3 j
  have h8 : max (l j) (l' j) ≤ u j + δ := max_le (by linarith) h6
  have h9 : max (l j) (l' j) ≤ u' j + δ := max_le h7 (by linarith)
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · rcases min_cases (max (l j) (l' j)) (u' j) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      linarith [min_le_left (max (l j) (l' j)) (u j)]
  · rcases min_cases (max (l j) (l' j)) (u j) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      linarith [min_le_left (max (l j) (l' j)) (u' j)]

/-! ### The sizes and the indices -/

theorem cell_bot_true (i : ℕ) (k : Fin m → ℕ) : (d.cell (i, k, true)).bot = 0 := rfl
theorem cell_bot_false (i : ℕ) (k : Fin m → ℕ) : (d.cell (i, k, false)).bot = d.S i := rfl
theorem cell_top_true (i : ℕ) (k : Fin m → ℕ) : (d.cell (i, k, true)).top = d.S i := rfl
theorem cell_top_false (i : ℕ) (k : Fin m → ℕ) : (d.cell (i, k, false)).top = 2 * d.S i := rfl

theorem S_succ (i : ℕ) : d.S i = 2 * d.S (i + 1) := by
  rw [S, S, pow_succ]; field_simp

theorem h_succ (i : ℕ) (j : Fin m) : d.h i j = 2 * d.h (i + 1) j := by
  rw [h, h, pow_succ]; field_simp

variable {d} {i i' n : ℕ} {k k' : Fin m → ℕ}

theorem Idx.half (h : d.Idx (i + 1) k) : d.Idx i fun j => k j / 2 := by
  intro j
  have h1 := h j
  rw [pow_succ, ← mul_assoc] at h1
  change k j / 2 < _
  omega

theorem Good.le_i₀ (h : d.Good i k) : i ≤ d.i₀ := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => exact h.1

namespace IsValid

variable {R η Λ : ℝ} (H : d.IsValid R η Λ)
include H

theorem S_pos (i : ℕ) : 0 < d.S i := by
  have h1 := H.R_pos.trans_le H.R_le
  have h2 : 0 < d.s := by
    rw [S, lt_div_iff₀ (by positivity), zero_mul] at h1
    exact h1
  exact div_pos h2 (by positivity)

theorem S_le_of_le (h : i ≤ i') : d.S i' ≤ d.S i := by
  have h1 := H.S_pos 0
  rw [S, pow_zero, div_one] at h1
  exact div_le_div_of_nonneg_left h1.le (by positivity) (pow_le_pow_right₀ one_le_two h)

theorem S_le_two (h : i + 1 ≤ i') : d.S i' ≤ d.S i / 2 := by
  linarith [H.S_le_of_le h, d.S_succ i]

theorem S_le_four (h : i + 2 ≤ i') : d.S i' ≤ d.S i / 4 := by
  linarith [H.S_le_of_le h, d.S_succ i, d.S_succ (i + 1)]

/-- The sides of level `i`. -/
theorem side (i : ℕ) (j : Fin m) : η / 2 * d.S i ≤ d.h i j ∧ d.h i j ≤ η * d.S i := by
  have h1 := H.side_le j
  have h2 := H.le_side j
  have h3 : d.h i j = d.h 0 j / 2 ^ i := by rw [h, h, pow_zero, div_one]
  rw [h3, S, mul_div_assoc', mul_div_assoc']
  exact ⟨div_le_div_of_nonneg_right h2 (by positivity),
    div_le_div_of_nonneg_right h1 (by positivity)⟩

theorem h_pos (i : ℕ) (j : Fin m) : 0 < d.h i j := by
  exact (mul_pos (half_pos H.η_pos) (H.S_pos i)).trans_le (H.side i j).1

theorem N_mul (i : ℕ) (j : Fin m) : d.N j * 2 ^ i * d.h i j = 2 * d.w j := by
  have h1 : (d.N j : ℝ) ≠ 0 := (Nat.cast_pos.2 (H.N_pos j)).ne'
  rw [h]; field_simp

theorem box_subset_half : d.box (i + 1) k ⊆ d.box i fun j => k j / 2 := by
  intro x hx
  have h1 (j : Fin m) :
      ((k j / 2 : ℕ) : ℝ) * 2 ≤ k j ∧ (k j : ℝ) + 1 ≤ ((k j / 2 : ℕ) + 1) * 2 := by
    have h2 : k j / 2 * 2 ≤ k j ∧ k j + 1 ≤ (k j / 2 + 1) * 2 := by omega
    exact_mod_cast h2
  refine ⟨fun j => (hx.1 j).trans' ?_, fun j => (hx.2 j).trans ?_⟩
  · rw [lo, lo, d.h_succ i j]
    nlinarith [mul_le_mul_of_nonneg_right (h1 j).1 (H.h_pos (i + 1) j).le]
  · rw [hi, hi, d.h_succ i j]
    nlinarith [mul_le_mul_of_nonneg_right (h1 j).2 (H.h_pos (i + 1) j).le]

theorem box_subset (hk : d.Idx i k) : d.box i k ⊆ Icc (-d.w) d.w := by
  intro x hx
  refine ⟨fun j => (hx.1 j).trans' ?_, fun j => (hx.2 j).trans ?_⟩
  · have h1 : 0 ≤ (k j : ℝ) * d.h i j := mul_nonneg (Nat.cast_nonneg _) (H.h_pos i j).le
    rw [lo, Pi.neg_apply]
    linarith
  · have h1 : (k j : ℝ) + 1 ≤ d.N j * 2 ^ i := by exact_mod_cast hk j
    have h2 := mul_le_mul_of_nonneg_right h1 (H.h_pos i j).le
    rw [H.N_mul] at h2
    rw [hi]
    linarith

theorem exists_zero {x : Fin m → ℝ} (hx : x ∈ Icc (-d.w) d.w) : ∃ k, d.Idx 0 k ∧ x ∈ d.box 0 k := by
  have h1 (j : Fin m) : ∃ k : ℕ, k < d.N j * 2 ^ 0 ∧ (k : ℝ) * d.h 0 j ≤ x j + d.w j ∧
      x j + d.w j ≤ (k + 1) * d.h 0 j := by
    have h2 := H.h_pos 0 j
    have h3 := H.N_mul 0 j
    have h4 := hx.1 j
    have h5 := hx.2 j
    have h6 := H.N_pos j
    rw [Pi.neg_apply] at h4
    rw [pow_zero, mul_one] at h3 ⊢
    rcases lt_or_ge ⌊(x j + d.w j) / d.h 0 j⌋₊ (d.N j) with h7 | h7
    · refine ⟨_, h7, (le_div_iff₀ h2).1 (Nat.floor_le (div_nonneg (by linarith) h2.le)),
        ((div_lt_iff₀ h2).1 (Nat.lt_floor_add_one _)).le⟩
    · have h8 : ((d.N j - 1 : ℕ) : ℝ) = d.N j - 1 := by rw [Nat.cast_sub h6, Nat.cast_one]
      have h9 : (d.N j : ℝ) ≤ (x j + d.w j) / d.h 0 j :=
        (Nat.cast_le.2 h7).trans (Nat.floor_le (div_nonneg (by linarith) h2.le))
      rw [le_div_iff₀ h2] at h9
      refine ⟨d.N j - 1, by omega, ?_, ?_⟩ <;> rw [h8] <;> nlinarith
  choose k h2 h3 h4 using h1
  exact ⟨k, h2, fun j => by rw [lo]; linarith [h3 j], fun j => by rw [hi]; linarith [h4 j]⟩

omit H in
theorem exists_child {x : Fin m → ℝ} (hk : d.Idx i k) (hx : x ∈ d.box i k) :
    ∃ k', d.Idx (i + 1) k' ∧ x ∈ d.box (i + 1) k' ∧ (fun j => k' j / 2) = k := by
  have h1 (j : Fin m) : ∃ k' : ℕ, k' / 2 = k j ∧ (k' : ℝ) * d.h (i + 1) j ≤ x j + d.w j ∧
      x j + d.w j ≤ (k' + 1) * d.h (i + 1) j := by
    have h2 := hx.1 j
    have h3 := hx.2 j
    rw [lo, d.h_succ i j] at h2
    rw [hi, d.h_succ i j] at h3
    rcases le_total (x j + d.w j) ((2 * k j + 1) * d.h (i + 1) j) with h4 | h4
    · refine ⟨2 * k j, by omega, ?_, ?_⟩ <;> push_cast <;> linarith
    · refine ⟨2 * k j + 1, by omega, ?_, ?_⟩ <;> push_cast <;> linarith
  choose k' h2 h3 h4 using h1
  refine ⟨k', fun j => ?_, ⟨fun j => by rw [lo]; linarith [h3 j], fun j => by
    rw [hi]; linarith [h4 j]⟩, funext h2⟩
  have h5 := hk j
  have h6 := h2 j
  rw [pow_succ, ← mul_assoc]
  omega

/-- On a box of level `i` the function `f` changes by at most `s / 2 ^ (i + 4)`. -/
theorem f_le_add (hk : d.Idx i k) {x y : Fin m → ℝ} (hx : x ∈ d.box i k) (hy : y ∈ d.box i k) :
    d.f x ≤ d.f y + d.S i / 16 := by
  have h1 := H.lip x (H.box_subset hk hx) y (H.box_subset hk hy)
  have h2 : dist x y ≤ η * d.S i := by
    refine (dist_pi_le_iff (mul_pos H.η_pos (H.S_pos i)).le).2 fun j => ?_
    have h3 := (H.side i j).2
    have h4 := hx.1 j
    have h5 := hx.2 j
    have h6 := hy.1 j
    have h7 := hy.2 j
    rw [lo] at h4 h6
    rw [hi] at h5 h7
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith
  have h3 := mul_le_mul_of_nonneg_left h2 H.Λ_nonneg
  have h4 := mul_le_mul_of_nonneg_right H.Λη_le (H.S_pos i).le
  have h5 := le_of_abs_le h1
  linarith

/-- A box which is divided is good. -/
theorem good_of_refined (hk : d.Idx i k) (h : d.Refined i k) : d.Good i k := by
  cases i with
  | zero => trivial
  | succ i =>
    refine ⟨(Nat.le_succ _).trans h.1, fun x hx => ?_⟩
    -- a point of the smaller box
    have h1 : d.lo (i + 1) k ∈ d.box (i + 1) k := ⟨le_rfl, fun j => by
      rw [lo, hi]; linarith [H.h_pos (i + 1) j]⟩
    have h2 := H.f_le_add hk.half hx (H.box_subset_half h1)
    have h3 := h.2 _ h1
    have h4 := d.S_succ i
    have h5 := d.S_succ (i + 1)
    have h6 := H.S_pos (i + 1 + 1)
    linarith

/-- The boxes which contain a good box of a higher level are divided. -/
theorem refined_of_good (hk : d.Idx (i + n + 1) k) (h : d.Good (i + n + 1) k) :
    d.Refined i fun j => k j / 2 ^ (n + 1) := by
  induction n generalizing k with
  | zero =>
    have h1 : (fun j => k j / 2 ^ (0 + 1)) = fun j => k j / 2 := by rw [zero_add, pow_one]
    rw [h1]; exact h
  | succ n ih =>
    have h1 : d.Idx (i + n + 1) fun j => k j / 2 := hk.half
    have h2 := ih h1 (H.good_of_refined h1 h)
    have h3 : (fun j => k j / 2 / 2 ^ (n + 1)) = fun j => k j / 2 ^ (n + 1 + 1) := by
      funext j
      rw [Nat.div_div_eq_div_mul, pow_succ' 2 (n + 1)]
    rwa [h3] at h2

/-- On good boxes `f` is at most the size. -/
theorem f_le_S (hk : d.Idx i k) (h : d.Good i k) {x : Fin m → ℝ} (hx : x ∈ d.box i k) :
    d.f x ≤ d.S i := by
  cases i with
  | zero => rw [S, pow_zero, div_one]; exact H.f_le x (H.box_subset hk hx)
  | succ i => exact h.2 x (H.box_subset_half hx)

/-- **(e:mingood)**: on a minimal good box the size is at most `3 f`. -/
theorem S_le (hk : d.Idx i k) (h : d.Good i k) (h' : ¬d.Refined i k) {x : Fin m → ℝ}
    (hx : x ∈ d.box i k) : d.S i ≤ 3 * d.f x := by
  have h1 := H.S_pos i
  by_cases h2 : i + 1 ≤ d.i₀
  · have h3 : ∃ y ∈ d.box i k, d.S (i + 1) < d.f y := by
      by_contra h4
      push Not at h4
      exact h' ⟨h2, h4⟩
    obtain ⟨y, hy, h4⟩ := h3
    have h5 := H.f_le_add hk hy hx
    have h6 := d.S_succ i
    linarith
  · have h3 : i = d.i₀ := le_antisymm h.le_i₀ (by omega)
    have h4 := H.le_f x (H.box_subset hk hx)
    have h5 := H.lt_R
    have h6 := H.R_pos
    rw [h3]
    linarith

/-- If the interiors of two boxes meet, the smaller one is a part of the larger one. -/
theorem eq_div {x : Fin m → ℝ} (h1 : ∀ j, x j ∈ Ioo (d.lo i k j) (d.hi i k j))
    (h2 : ∀ j, x j ∈ Ioo (d.lo (i + n) k' j) (d.hi (i + n) k' j)) : k = fun j => k' j / 2 ^ n := by
  funext j
  have h3 : d.h i j = 2 ^ n * d.h (i + n) j := by
    rw [h, h, pow_add]; field_simp
  have h4 := H.h_pos (i + n) j
  obtain ⟨h5, h6⟩ := h1 j
  obtain ⟨h7, h8⟩ := h2 j
  rw [lo] at h5 h7
  rw [hi] at h6 h8
  rw [h3] at h5 h6
  have h9 : (k j * 2 ^ n : ℝ) < k' j + 1 := by
    by_contra h10
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 h10) h4.le]
  have h10 : (k' j : ℝ) < (k j + 1) * 2 ^ n := by
    by_contra h11
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 h11) h4.le]
  have h11 : k j * 2 ^ n ≤ k' j := Nat.lt_succ_iff.1 (by exact_mod_cast h9)
  have h12 : k' j < (k j + 1) * 2 ^ n := by exact_mod_cast h10
  exact (Nat.div_eq_of_lt_le h11 h12).symm

/-- Two boxes which do not meet have in one coordinate a distance which is at least the side of the
smaller one. -/
theorem exists_gap (h : ¬(d.box i k ∩ d.box (i + n) k').Nonempty) : ∃ j,
    d.hi i k j + d.h (i + n) j ≤ d.lo (i + n) k' j ∨
      d.hi (i + n) k' j + d.h (i + n) j ≤ d.lo i k j := by
  by_contra h0
  push Not at h0
  refine h ?_
  have h3 (j : Fin m) : d.h i j = 2 ^ n * d.h (i + n) j := by
    rw [Dyadic.h, Dyadic.h, pow_add]; field_simp
  have h5 (j : Fin m) :
      d.lo (i + n) k' j ≤ d.hi i k j + 0 ∧ d.lo i k j ≤ d.hi (i + n) k' j + 0 := by
    obtain ⟨h1, h2⟩ := h0 j
    have h4 := H.h_pos (i + n) j
    simp only [lo, hi, h3 j, add_zero] at h1 h2 ⊢
    constructor
    · have h5 : (k' j : ℝ) < (k j + 1) * 2 ^ n + 1 := by
        by_contra h6
        nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 h6) h4.le]
      have h6 : (k' j : ℝ) ≤ (k j + 1) * 2 ^ n := by
        exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h5)
      nlinarith [mul_le_mul_of_nonneg_right h6 h4.le]
    · have h5 : (k j * 2 ^ n : ℝ) < k' j + 1 + 1 := by
        by_contra h6
        nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 h6) h4.le]
      have h6 : (k j * 2 ^ n : ℝ) ≤ k' j + 1 := by
        exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h5)
      nlinarith [mul_le_mul_of_nonneg_right h6 h4.le]
  obtain ⟨x, hx, x', hx', hd⟩ := exists_dist_le le_rfl
    (fun j => by rw [lo, hi]; linarith [H.h_pos i j])
    (fun j => by rw [lo, hi]; linarith [H.h_pos (i + n) j]) h5
  rw [dist_le_zero] at hd
  exact ⟨x, hx, hd ▸ hx'⟩

/-! ### The cells -/

omit H in
theorem finite : {v | d.IsCell v}.Finite := by
  have h1 : (Set.Iic d.i₀ ×ˢ (Set.pi univ fun j => Set.Iio (d.N j * 2 ^ d.i₀)) ×ˢ
      (univ : Set Bool)).Finite :=
    (finite_Iic _).prod ((Finite.pi fun j => finite_Iio _).prod finite_univ)
  refine h1.subset fun v hv => ?_
  have h2 := hv.2.1.le_i₀
  exact ⟨h2, fun j _ => (hv.1 j).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h2)),
    mem_univ _⟩

theorem comparable {v v' : ℕ × (Fin m → ℕ) × Bool} (hv : d.IsCell v) (hv' : d.IsCell v')
    (h : ((d.cell v).box ∩ (d.cell v').box).Nonempty) : v'.1 ≤ v.1 + 1 := by
  obtain ⟨x, hx, hx'⟩ := h
  rw [Cell.mem_box] at hx hx'
  by_contra h1
  have h2 : d.S v'.1 ≤ d.S v.1 / 4 := H.S_le_four (by omega)
  have h3 := H.S_pos v'.1
  have h4 := H.f_le_S hv'.1 hv'.2.1 (x := x.1) ⟨fun j => (hx'.1 j).1, fun j => (hx'.1 j).2⟩
  have h5 := H.S_pos v.1
  obtain ⟨-, h6⟩ := hx'.2
  obtain ⟨h7, -⟩ := hx.2
  cases hb : v.2.2 with
  | true =>
    have h8 := hv.2.2
    rw [hb] at h8
    have h9 := H.S_le hv.1 hv.2.1 (by simpa using h8) (x := x.1)
      ⟨fun j => (hx.1 j).1, fun j => (hx.1 j).2⟩
    linarith
  | false =>
    have h8 : (d.cell v).bot = d.S v.1 := by simp [Cell.bot, cell, hb]
    have h9 : (d.cell v').top ≤ 2 * d.S v'.1 := by
      cases hb' : v'.2.2 <;> simp [Cell.top, cell, hb']; linarith
    linarith

theorem gap {v v' : ℕ × (Fin m → ℕ) × Bool} (hv : d.IsCell v) (hv' : d.IsCell v')
    (hle : v.1 ≤ v'.1) (h : ¬((d.cell v).box ∩ (d.cell v').box).Nonempty) : ∃ o,
      (d.cell v).up o + η / 2 * d.S v.1 / 4 ≤ (d.cell v').low o ∨
      (d.cell v').up o + η / 2 * d.S v.1 / 4 ≤ (d.cell v).low o := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨i, k, b⟩ := v
  obtain ⟨i', k', b'⟩ := v'
  obtain rfl : i' = i + n := hn
  have h1 := H.S_pos i
  have h2 := H.S_pos (i + n)
  have h3 := H.S_le_of_le (Nat.le_add_right i n)
  have h4 : η / 2 * d.S i / 4 ≤ d.S i / 8 := by nlinarith [H.η_le]
  -- either the intervals of the last coordinate have a distance, or they have a common point
  have key : (d.cell (i + n, k', b')).top + d.S i / 2 ≤ (d.cell (i, k, b)).bot ∨
      ∃ t, ((d.cell (i, k, b)).bot ≤ t ∧ t ≤ (d.cell (i, k, b)).top) ∧
        (d.cell (i + n, k', b')).bot ≤ t ∧ t ≤ (d.cell (i + n, k', b')).top := by
    cases b with
    | true =>
      refine .inr ⟨d.S (i + n), ?_⟩
      cases b' <;> simp only [cell_bot_true, cell_top_true, cell_bot_false, cell_top_false] <;>
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    | false =>
      rcases n with _ | _ | n
      · refine .inr ⟨d.S i, ?_⟩
        rw [add_zero]
        cases b' <;> simp only [cell_bot_true, cell_top_true, cell_bot_false, cell_top_false] <;>
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · have h5 : d.S i = 2 * d.S (i + (0 + 1)) := d.S_succ i
        cases b' <;> simp only [cell_bot_true, cell_top_true, cell_bot_false, cell_top_false]
        · exact .inr ⟨d.S i, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · exact .inl (by linarith)
      · have h5 : d.S (i + (n + 1 + 1)) ≤ d.S i / 4 := H.S_le_four (by omega)
        cases b' <;> simp only [cell_bot_true, cell_top_true, cell_bot_false, cell_top_false] <;>
          exact .inl (by linarith)
  rcases key with h5 | ⟨t, h5, h6⟩
  · exact ⟨none, .inr (by change (d.cell _).top + _ ≤ (d.cell _).bot; linarith)⟩
  have h7 : ¬(d.box i k ∩ d.box (i + n) k').Nonempty := by
    rintro ⟨x, hx, hx'⟩
    exact h ⟨(x, t), Cell.mem_box.2 ⟨fun j => ⟨hx.1 j, hx.2 j⟩, h5⟩,
      Cell.mem_box.2 ⟨fun j => ⟨hx'.1 j, hx'.2 j⟩, h6⟩⟩
  rcases le_or_gt n 2 with hn | hn
  · -- boxes of one dyadic system
    obtain ⟨j, hj⟩ := H.exists_gap h7
    have h8 := (H.side (i + n) j).1
    have h9 : d.S i ≤ 4 * d.S (i + n) := by
      have := d.S_succ i
      have := d.S_succ (i + 1)
      interval_cases n
      · rw [add_zero] at h2 ⊢; linarith
      · linarith [H.S_pos (i + 1)]
      · linarith
    have h10 : η / 2 * d.S i / 4 ≤ d.h (i + n) j := by nlinarith [H.η_pos]
    refine ⟨some j, hj.imp (fun h => ?_) fun h => ?_⟩
    · change d.hi i k j + _ ≤ d.lo (i + n) k' j
      linarith
    · change d.hi (i + n) k' j + _ ≤ d.lo i k j
      linarith
  · -- the function `f` is large on one box and small on the other one
    have h8 : d.S (i + n) ≤ d.S i / 8 := by
      linarith [H.S_le_four (show i + 1 + 2 ≤ i + n by omega), d.S_succ i]
    cases b with
    | false =>
      have h9 : d.S i ≤ t := by simpa [Cell.bot, cell] using h5.1
      have h10 : t ≤ 2 * d.S (i + n) := h6.2.trans (by
        cases b' <;> simp [Cell.top, cell]; linarith)
      linarith
    | true =>
      by_contra h0
      push Not at h0
      obtain ⟨x, hx, x', hx', hd⟩ := exists_dist_le (l := d.lo i k) (u := d.hi i k)
        (l' := d.lo (i + n) k') (u' := d.hi (i + n) k') (δ := η / 2 * d.S i / 4)
        (by have := H.η_pos; positivity) (fun j => by rw [lo, hi]; linarith [H.h_pos i j])
        (fun j => by rw [lo, hi]; linarith [H.h_pos (i + n) j])
        fun j => ⟨(h0 (some j)).1.le, (h0 (some j)).2.le⟩
      have h9 := H.S_le hv.1 hv.2.1 (by simpa using hv.2.2) hx
      have h10 := H.f_le_S hv'.1 hv'.2.1 hx'
      have h11 := le_of_abs_le (H.lip x (H.box_subset hv.1 hx) x' (H.box_subset hv'.1 hx'))
      have h12 := mul_le_mul_of_nonneg_left hd H.Λ_nonneg
      have h13 := mul_le_mul_of_nonneg_right H.Λη_le h1.le
      change d.S i ≤ 3 * d.f x at h9
      change d.f x' ≤ d.S (i + n) at h10
      nlinarith

theorem disjoint {v v' : ℕ × (Fin m → ℕ) × Bool} (hv : d.IsCell v) (hv' : d.IsCell v')
    (hle : v.1 ≤ v'.1) {x : (Fin m → ℝ) × ℝ} (hx : x ∈ interior (d.cell v).box)
    (hx' : x ∈ interior (d.cell v').box) : v = v' := by
  rw [Cell.mem_interior] at hx hx'
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨i, k, b⟩ := v
  obtain ⟨i', k', b'⟩ := v'
  obtain rfl : i' = i + n := hn
  have h1 := H.eq_div hx.1 hx'.1
  obtain ⟨h2, h3⟩ := hx.2
  obtain ⟨h4, h5⟩ := hx'.2
  have h6 := H.S_pos i
  cases n with
  | zero =>
    have h7 : k = k' := h1.trans (funext fun j => by rw [pow_zero, Nat.div_one])
    subst h7
    cases b <;> cases b' <;> simp [Cell.bot, Cell.top, cell] at h2 h3 h4 h5 ⊢ <;> linarith
  | succ n =>
    have h7 : d.Refined i k := by
      have h8 := H.refined_of_good hv'.1 hv'.2.1
      rwa [← h1] at h8
    cases b with
    | true => exact absurd h7 (by simpa using hv.2.2)
    | false =>
      have h8 : d.S (i + (n + 1)) ≤ d.S i / 2 := H.S_le_two (by omega)
      have h9 := H.S_pos (i + (n + 1))
      cases b' <;> simp [Cell.bot, Cell.top, cell] at h2 h3 h4 h5 <;> linarith

theorem cover {x : Fin m → ℝ} {t : ℝ} (hx : x ∈ Icc (-d.w) d.w) (ht : t ∈ Icc 0 d.s) :
    ∃ v, d.IsCell v ∧ (x, t) ∈ (d.cell v).box := by
  -- a good box which contains `x`, as small as possible for `t`
  have key : ∀ n, (∃ v, d.IsCell v ∧ (x, t) ∈ (d.cell v).box) ∨
      ∃ k, d.Idx n k ∧ x ∈ d.box n k ∧ d.Good n k ∧ t ≤ d.S n := by
    intro n
    induction n with
    | zero =>
      obtain ⟨k, h1, h2⟩ := H.exists_zero hx
      exact .inr ⟨k, h1, h2, trivial, by rw [S, pow_zero, div_one]; exact ht.2⟩
    | succ n ih =>
      rcases ih with h1 | ⟨k, h1, h2, h3, h4⟩
      · exact .inl h1
      by_cases h5 : d.Refined n k
      swap
      · refine .inl ⟨(n, k, true), ⟨h1, h3, by simpa using h5⟩, Cell.mem_box.2
          ⟨fun j => ⟨h2.1 j, h2.2 j⟩, ?_⟩⟩
        simpa [Cell.bot, Cell.top, cell] using ⟨ht.1, h4⟩
      obtain ⟨k', h6, h7, h8⟩ := exists_child h1 h2
      have h9 : d.Good (n + 1) k' := by
        change d.Refined n fun j => k' j / 2
        rw [h8]; exact h5
      rcases le_total t (d.S (n + 1)) with h10 | h10
      · exact .inr ⟨k', h6, h7, h9, h10⟩
      · refine .inl ⟨(n + 1, k', false), ⟨h6, h9, by simp⟩, Cell.mem_box.2
          ⟨fun j => ⟨h7.1 j, h7.2 j⟩, ?_⟩⟩
        simpa [Cell.bot, Cell.top, cell] using ⟨h10, h4.trans_eq (d.S_succ n)⟩
  rcases key (d.i₀ + 1) with h1 | ⟨k, -, -, h1, -⟩
  · exact h1
  · exact absurd h1.le_i₀ (by omega)

theorem cell_subset {v : ℕ × (Fin m → ℕ) × Bool} (hv : d.IsCell v) :
    (d.cell v).box ⊆ Icc (-d.w) d.w ×ˢ Icc 0 d.s := by
  rintro ⟨x, t⟩ hx
  obtain ⟨h1, h2, h3⟩ := Cell.mem_box.1 hx
  obtain ⟨i, k, b⟩ := v
  have h4 := H.S_pos i
  refine ⟨H.box_subset hv.1 ⟨fun j => (h1 j).1, fun j => (h1 j).2⟩, ?_, h3.trans ?_⟩
  · cases b <;> simp [Cell.bot, cell] at h2 <;> linarith
  · have h5 : d.S 0 = d.s := by rw [S, pow_zero, div_one]
    cases b with
    | true => simpa [Cell.top, cell, h5] using (H.S_le_of_le (Nat.zero_le i)).trans_eq h5
    | false =>
      have h6 : 1 ≤ i := by simpa using hv.2.2
      have h7 : d.S i ≤ d.S 0 / 2 := H.S_le_two h6
      simp only [Cell.top, cell]
      simp
      linarith

/-- **The cells are a grid** of `D × [0, s]`, with (G1) and (G2). -/
theorem isGrid : IsGrid (fun v : {v // d.IsCell v} => d.cell v) (fun j => -d.w j) d.w d.s
    (η / 2) := by
  refine ⟨fun v => H.S_pos _, ?_, ?_, fun v j => ?_, fun v v' h => ?_, fun v v' h => ?_⟩
  · refine Subset.antisymm (iUnion_subset fun v => H.cell_subset v.2) fun x hx => ?_
    obtain ⟨v, hv, hxv⟩ := H.cover hx.1 hx.2
    exact mem_iUnion.2 ⟨⟨v, hv⟩, hxv⟩
  · intro v v' hne
    refine Set.disjoint_left.2 fun x hx hx' => hne (Subtype.ext ?_)
    rcases le_total v.1.1 v'.1.1 with h | h
    · exact H.disjoint v.2 v'.2 h hx hx'
    · exact (H.disjoint v'.2 v.2 h hx' hx).symm
  · have h1 := H.side v.1.1 j
    have h2 : (d.cell v).hi j - (d.cell v).lo j = d.h v.1.1 j := by
      change d.hi _ _ j - d.lo _ _ j = _
      rw [hi, lo]; ring
    rw [h2]
    exact ⟨h1.1, h1.2.trans (mul_le_of_le_one_left (H.S_pos _).le H.η_le)⟩
  · rcases le_total v'.1.1 v.1.1 with h1 | h1
    · have h2 := H.S_le_of_le h1
      have h3 := H.S_pos v'.1.1
      change d.S v.1.1 ≤ 2 * d.S v'.1.1
      linarith
    · have h2 := H.S_le_of_le (H.comparable v.2 v'.2 h)
      have h3 := d.S_succ v.1.1
      change d.S v.1.1 ≤ 2 * d.S v'.1.1
      linarith
  · rcases le_total v.1.1 v'.1.1 with h1 | h1
    · have h2 : max (d.cell v).s (d.cell v').s = d.S v.1.1 := max_eq_left (H.S_le_of_le h1)
      rw [h2]
      exact H.gap v.2 v'.2 h1 h
    · have h2 : max (d.cell v).s (d.cell v').s = d.S v'.1.1 := max_eq_right (H.S_le_of_le h1)
      rw [h2]
      obtain ⟨o, ho⟩ := H.gap v'.2 v.2 h1 (by rwa [inter_comm])
      exact ⟨o, ho.symm⟩

end IsValid

end Dyadic

/-- **The grid of Step 0.** Let `f` be a function on `D = ∏ [-w j, w j]` with values in `[R, s]` and
the Lipschitz constant `Λ` for the maximum norm, `16 Λ η ≤ 1`, and let the sides of `D` be at least
`η s`. There is a grid of `D × [0, s]` with the constant `η / 2`, the sides of the cells are at most
`η` times the size, the sizes are the numbers `s / 2 ^ i ≥ R`, and `f ≤ s_v` on the basis of every
cell, `s_v ≤ 3 f` on the bases of the bottom cells. -/
theorem exists_grid {m : ℕ} {w : Fin m → ℝ} {s R η Λ : ℝ} {f : (Fin m → ℝ) → ℝ} (hR : 0 < R)
    (hη : 0 < η) (hη' : η ≤ 1) (hΛ : 0 ≤ Λ) (hΛη : Λ * η ≤ 1 / 16) (hw : ∀ j, η * s ≤ 2 * w j)
    (hf : ∀ x ∈ Icc (-w) w, ∀ y ∈ Icc (-w) w, |f x - f y| ≤ Λ * dist x y)
    (hRs : R ≤ s) (hRf : ∀ x ∈ Icc (-w) w, R ≤ f x) (hfs : ∀ x ∈ Icc (-w) w, f x ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (A : V → Cell m),
      IsGrid A (fun j => -w j) w s (η / 2) ∧ (∀ v j, (A v).hi j - (A v).lo j ≤ η * (A v).s) ∧
      (∀ v, R ≤ (A v).s ∧ ∃ i : ℕ, (A v).s = s / 2 ^ i) ∧
      (∀ v, ∀ x ∈ Icc (A v).lo (A v).hi, f x ≤ (A v).s) ∧
      ∀ v, (A v).bottom = true → ∀ x ∈ Icc (A v).lo (A v).hi, (A v).s ≤ 3 * f x := by
  have hs : 0 < s := hR.trans_le hRs
  -- the last level
  obtain ⟨i₀, h1, h2⟩ := exists_nat_pow_near ((one_le_div hR).2 hRs) one_lt_two
  rw [le_div_iff₀ hR] at h1
  rw [div_lt_iff₀ hR] at h2
  -- the numbers of the boxes of level 0
  have hq (j : Fin m) : 1 ≤ 2 * w j / (η * s) := (one_le_div (mul_pos hη hs)).2 (hw j)
  let d : Dyadic m := ⟨w, fun j => ⌈2 * w j / (η * s)⌉₊, s, f, i₀⟩
  have hN (j : Fin m) : 0 < d.N j := Nat.ceil_pos.2 (by linarith [hq j])
  have hN' (j : Fin m) : (0 : ℝ) < d.N j := Nat.cast_pos.2 (hN j)
  have h3 (j : Fin m) : d.h 0 j = 2 * w j / d.N j := by rw [Dyadic.h, pow_zero, div_one]
  have H : d.IsValid R η Λ := {
    R_pos := hR
    η_pos := hη
    η_le := hη'
    Λη_le := hΛη
    Λ_nonneg := hΛ
    N_pos := hN
    side_le := fun j => by
      rw [h3, div_le_iff₀ (hN' j), mul_comm (η * d.s)]
      exact (div_le_iff₀ (mul_pos hη hs)).1 (Nat.le_ceil _)
    le_side := fun j => by
      rw [h3, le_div_iff₀ (hN' j)]
      have h4 : (d.N j : ℝ) < 2 * w j / (η * s) + 1 := Nat.ceil_lt_add_one (by linarith [hq j])
      have h5 : (d.N j : ℝ) ≤ 2 * (2 * w j / (η * s)) := by linarith [hq j]
      calc η / 2 * s * d.N j ≤ η / 2 * s * (2 * (2 * w j / (η * s))) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 2 * w j := by field_simp
    lip := hf
    le_f := hRf
    f_le := hfs
    R_le := by
      change R ≤ s / 2 ^ i₀
      rw [le_div_iff₀ (by positivity)]; linarith
    lt_R := by
      change s / 2 ^ i₀ < 2 * R
      rw [div_lt_iff₀ (by positivity)]; rw [pow_succ] at h2; linarith }
  have : Finite {v // d.IsCell v} := Dyadic.IsValid.finite.to_subtype
  let _ : Fintype {v // d.IsCell v} := Fintype.ofFinite _
  refine ⟨{v // d.IsCell v}, inferInstance,
    LinearOrder.lift' (Fintype.equivFin {v // d.IsCell v}) (Equiv.injective _),
    fun v => d.cell v, H.isGrid, fun v j => ?_, fun v => ⟨?_, v.1.1, rfl⟩,
    fun v x hx => H.f_le_S v.2.1 v.2.2.1 hx, fun v hv x hx => ?_⟩
  · have h4 : (d.cell v).hi j - (d.cell v).lo j = d.h v.1.1 j := by
      change d.hi _ _ j - d.lo _ _ j = _
      rw [Dyadic.hi, Dyadic.lo]; ring
    rw [h4]
    exact (H.side v.1.1 j).2
  · exact H.R_le.trans (H.S_le_of_le v.2.2.1.le_i₀)
  · have h4 := v.2.2.2
    have h5 : v.1.2.2 = true := hv
    rw [h5] at h4
    exact H.S_le v.2.1 v.2.2.1 (by simpa using h4) hx

/-- **An example** with sizes which depend on the point: `f x = (1 + 2 |x|) / 4` on `[-1, 1]`, with
`s = 1`, `R = 1 / 4`, `Λ = 1 / 2`, `η = 1 / 8`. -/
example : ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (A : V → Cell 1),
    IsGrid A (fun _ => -1) (fun _ => 1) 1 (1 / 8 / 2) ∧
      ∀ v, (A v).bottom = true → ∀ x ∈ Icc (A v).lo (A v).hi,
        (A v).s ≤ 3 * ((1 + 2 * |x 0|) / 4) := by
  have h1 (x : Fin 1 → ℝ) (hx : x ∈ Icc (-fun _ : Fin 1 => (1 : ℝ)) fun _ => 1) : |x 0| ≤ 1 :=
    abs_le.2 ⟨hx.1 0, hx.2 0⟩
  have h2 (x y : Fin 1 → ℝ) :
      |(1 + 2 * |x 0|) / 4 - (1 + 2 * |y 0|) / 4| ≤ 1 / 2 * dist x y := by
    have h3 := (abs_abs_sub_abs_le_abs_sub (x 0) (y 0)).trans (dist_le_pi_dist x y 0)
    rw [show (1 + 2 * |x 0|) / 4 - (1 + 2 * |y 0|) / 4 = 1 / 2 * (|x 0| - |y 0|) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left h3 (by norm_num)
  obtain ⟨V, i1, i2, A, hA, -, -, -, h⟩ := exists_grid (w := fun _ : Fin 1 => (1 : ℝ)) (s := 1)
    (R := 1 / 4) (η := 1 / 8) (Λ := 1 / 2) (f := fun x => (1 + 2 * |x 0|) / 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
    (fun x _ y _ => h2 x y) (by norm_num) (fun x _ => by linarith [abs_nonneg (x 0)])
    fun x hx => by linarith [h1 x hx]
  exact ⟨V, i1, i2, A, hA, h⟩

end LeanBridge.Grid
