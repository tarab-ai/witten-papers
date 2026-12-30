import Geomlib.Analysis.TorusKempfNess
import LeanCounts.Orientifold.Standard
/-! # The solution with a string of mass 0

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 4, case (3). The paper writes `p'` and
`q'` for the numbers `r` and `n - r` of this file.

* `Moment`, `existsUnique_moment`: the real equations on the orbit of the complex torus have exactly
  one solution. This is the theorem of Kempf and Ness (`kempfNess_torus` in `geomlib`); the
  positivity is the sum at the end of Section 4 in the paper.
* `isHalf_half`: the solution for `Sp(2p)`.
* `HalfEqs.card_eq`: `n = 2 r`, that is, `p' = q'`. As in the paper `p' > q'` is excluded by the
  trace of `X` on `V`. `q' > p'` is excluded because all entries of `A` in the part `i ≥ r` are
  different from 0 (`HalfEqs.upper_ne`).
* `HalfEqs.exists_torus`, `Vac.exists_iso_half`: a zero with `ϰ = 0` and a string of mass 0 is this
  solution; so `k` is even. -/

open Matrix Counts.Vac

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

variable {E F Φ : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Fintype Φ]
  [DecidableEq Φ]

/-! ### The real equations -/

/-- the squared norms of the entries of `A` (two of them), `B` and `I`: the equations
`[A,A†] + [B,B†] + I I† = 4 X` for `|α i| = exp ((t i + t (2p-1-i)) / 2)`,
`|β i| = exp ((t (i+1) - t i) / 2)`, `|ι|² = 2 exp (t p)` -/
def Moment (p : ℕ) (w : ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ i < 2 * p, Real.exp (t i + t (2 * p - 1 - i)) +
    (if i = 0 then 0 else Real.exp (t i - t (i - 1)))
    - (if i + 1 < 2 * p then Real.exp (t (i + 1) - t i) else 0)
    + (if i = p then 2 * Real.exp (t p) else 0) = 4 * (1 / 2 + ((i : ℝ) - p) * (1 - w))

/-- the characters of the torus: two for `A`, one for `B`, one for `I` -/
noncomputable def chars (p : ℕ) :
    Fin (2 * p) ⊕ (Fin (2 * p) ⊕ {i : Fin (2 * p) // (i : ℕ) = p}) →
    EuclideanSpace ℝ (Fin (2 * p)) :=
  Sum.elim (fun i => EuclideanSpace.single i 1 + EuclideanSpace.single i.rev 1)
    (Sum.elim (fun i => if h : (i : ℕ) + 1 < 2 * p then
      EuclideanSpace.single ⟨i + 1, h⟩ 1 - EuclideanSpace.single i 1 else 0)
      fun i => EuclideanSpace.single i.1 1)

theorem inner_single (n : ℕ) (i : Fin n) (t : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) t = t i := by
  rw [EuclideanSpace.inner_single_left]; simp

section
variable {p : ℕ} (t : EuclideanSpace ℝ (Fin (2 * p))) {j : ℕ} (hj : j < 2 * p)

theorem sum_charA : ∑ i : Fin (2 * p), 1 / 2 * Real.exp (t i + t i.rev) *
      ((if (⟨j, hj⟩ : Fin (2 * p)) = i then 1 else 0) +
        if (⟨j, hj⟩ : Fin (2 * p)) = i.rev then 1 else 0) =
      Real.exp (t ⟨j, hj⟩ + t ⟨2 * p - 1 - j, by omega⟩) := by
    have h2 : ∀ i : Fin (2 * p), ((⟨j, hj⟩ : Fin (2 * p)) = i.rev) ↔ (Fin.rev ⟨j, hj⟩ = i) :=
      fun i => ⟨fun h => by rw [h, Fin.rev_rev], fun h => by rw [← h, Fin.rev_rev]⟩
    have h3 : (Fin.rev ⟨j, hj⟩ : Fin (2 * p)) = ⟨2 * p - 1 - j, by omega⟩ := Fin.ext (by
      rw [Fin.val_rev]; simp only; omega)
    simp only [mul_add, Finset.sum_add_distrib, h2, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, h3]
    rw [← h3, Fin.rev_rev, h3, add_comm (t ⟨2 * p - 1 - j, _⟩)]; ring

theorem sum_charB : ∑ i : Fin (2 * p), Real.exp (inner ℝ (chars p (Sum.inr (Sum.inl i))) t) *
      (chars p (Sum.inr (Sum.inl i))) ⟨j, hj⟩ =
      (if hj' : j = 0 then 0 else Real.exp (t ⟨j, hj⟩ - t ⟨j - 1, by omega⟩)) -
        if hj' : j + 1 < 2 * p then Real.exp (t ⟨j + 1, hj'⟩ - t ⟨j, hj⟩) else 0 := by
    have h3 : ∀ i : Fin (2 * p), Real.exp (inner ℝ (chars p (Sum.inr (Sum.inl i))) t) *
        (chars p (Sum.inr (Sum.inl i))) ⟨j, hj⟩ =
        (if (i : ℕ) + 1 = j then (if hj' : j = 0 then 0 else
          Real.exp (t ⟨j, hj⟩ - t ⟨j - 1, by omega⟩)) else 0) -
        if i = ⟨j, hj⟩ then (if hj' : j + 1 < 2 * p then
          Real.exp (t ⟨j + 1, hj'⟩ - t ⟨j, hj⟩) else 0) else 0 := by
      intro i
      rw [chars, Sum.elim_inr, Sum.elim_inl]
      by_cases hi : (i : ℕ) + 1 < 2 * p
      · rw [dite_eq_left_of_eq_true (eq_true hi), inner_sub_left, inner_single, inner_single]
        have h4 : (EuclideanSpace.single ⟨i + 1, hi⟩ (1 : ℝ) - EuclideanSpace.single i 1 :
            EuclideanSpace ℝ (Fin (2 * p))) ⟨j, hj⟩ =
            (if (i : ℕ) + 1 = j then 1 else 0) - if i = ⟨j, hj⟩ then 1 else 0 := by
          simp only [PiLp.sub_apply, PiLp.single_apply, Fin.ext_iff, eq_comm]
        rw [h4, mul_sub]
        congr 1
        · by_cases h5 : (i : ℕ) + 1 = j
          · subst h5
            rw [ite_eq_left rfl, ite_eq_left rfl, mul_one,
              dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero _))]
            rfl
          · rw [ite_eq_right h5, ite_eq_right h5, mul_zero]
        · by_cases h5 : i = ⟨j, hj⟩
          · subst h5
            rw [ite_eq_left rfl, ite_eq_left rfl, mul_one,
              dite_eq_left_of_eq_true (eq_true hi)]
          · rw [ite_eq_right h5, ite_eq_right h5, mul_zero]
      · rw [dite_eq_right_of_eq_false (eq_false hi), ite_eq_right (by omega)]
        by_cases h5 : i = ⟨j, hj⟩
        · subst h5
          rw [ite_eq_left rfl, dite_eq_right_of_eq_false (eq_false hi)]; simp
        · rw [ite_eq_right h5]; simp
    simp only [h3, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    by_cases h5 : j = 0
    · simp [h5]
    · rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
      · rw [ite_eq_left (by simp only; omega)]
      · intro i _ hi
        rw [ite_eq_right]
        intro h6; exact hi (Fin.ext (by simp only; omega))
      · simp

theorem sum_charI : ∑ i : {i : Fin (2 * p) // (i : ℕ) = p}, 2 * Real.exp (t i.1) *
      (if (⟨j, hj⟩ : Fin (2 * p)) = i.1 then 1 else 0) =
      if hj' : j = p then 2 * Real.exp (t ⟨p, by omega⟩) else 0 := by
    by_cases h4 : j = p
    · subst h4
      rw [Finset.sum_eq_single ⟨⟨j, hj⟩, rfl⟩]
      · simp
      · rintro ⟨i, hi⟩ _ hne
        exact absurd (Subtype.ext (Fin.ext hi)) hne
      · simp
    · rw [dite_eq_right_of_eq_false (eq_false h4)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right fun h5 => h4 ?_, mul_zero]
      rw [← i.2, ← h5]

theorem sum_chars : (∑ i, ((Sum.elim (fun _ => 1 / 2) (Sum.elim (fun _ => 1) fun _ => 2) i : ℝ) *
      Real.exp (inner ℝ (chars p i) t)) • chars p i) ⟨j, hj⟩ =
      Real.exp (t ⟨j, hj⟩ + t ⟨2 * p - 1 - j, by omega⟩) +
      ((if hj' : j = 0 then 0 else Real.exp (t ⟨j, hj⟩ - t ⟨j - 1, by omega⟩)) -
        if hj' : j + 1 < 2 * p then Real.exp (t ⟨j + 1, hj'⟩ - t ⟨j, hj⟩) else 0) +
      if hj' : j = p then 2 * Real.exp (t ⟨p, by omega⟩) else 0 := by
    rw [← sum_charA t hj, ← sum_charB t hj, ← sum_charI t hj, WithLp.ofLp_sum, Finset.sum_apply,
      Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [chars, Sum.elim_inl, Sum.elim_inl, inner_add_left, inner_single, inner_single]
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply, smul_eq_mul]
    · congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Sum.elim_inr, Sum.elim_inl, one_mul, PiLp.smul_apply, smul_eq_mul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [chars, Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, inner_single,
          PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]

end

/-- The real equations have exactly one solution (theorem of Kempf and Ness for the torus). -/
theorem existsUnique_moment (p : ℕ) {w : ℝ} (hw0 : 0 < w) (hw : w < 1) :
    ∃! t : EuclideanSpace ℝ (Fin (2 * p)),
      Moment p w fun i => if h : i < 2 * p then t ⟨i, h⟩ else 0 := by
  let y : Fin (2 * p) → ℝ := fun i => 1 / 2 + ((i : ℝ) - p) * (1 - w)
  have hrev : ∀ i : Fin (2 * p), ((i.rev : ℕ) : ℝ) = 2 * p - 1 - i := fun i => by
    rw [Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; ring
  have hy : ∀ i, y i + y i.rev = w := fun i => by simp only [y, hrev]; ring
  have h := kempfNess_torus (chars p) (Sum.elim (fun _ => 1 / 2) (Sum.elim (fun _ => 1) fun _ => 2))
    (by rintro (i | i | i) <;> norm_num) (WithLp.toLp 2 fun i => 4 * y i) ?_
  · refine (existsUnique_congr fun t => ?_).1 h
    rw [← (WithLp.ofLp_injective 2).eq_iff, funext_iff, Moment, Fin.forall_iff]
    refine forall₂_congr fun j hj => ?_
    rw [sum_chars t hj]
    have hT : ∀ i (hi : i < 2 * p), (if h : i < 2 * p then t ⟨i, h⟩ else 0) = t ⟨i, hi⟩ :=
      fun i hi => dite_eq_left_of_eq_true (eq_true hi)
    have e1 : (if hj' : j = 0 then 0 else Real.exp (t ⟨j, hj⟩ - t ⟨j - 1, by omega⟩)) =
        if j = 0 then 0 else Real.exp ((if h : j < 2 * p then t ⟨j, h⟩ else 0) -
          if h : j - 1 < 2 * p then t ⟨j - 1, h⟩ else 0) := by
      rw [hT j hj, hT (j - 1) (by omega)]; rfl
    have e2 : (if hj' : j + 1 < 2 * p then Real.exp (t ⟨j + 1, hj'⟩ - t ⟨j, hj⟩) else 0) =
        if j + 1 < 2 * p then Real.exp ((if h : j + 1 < 2 * p then t ⟨j + 1, h⟩ else 0) -
          if h : j < 2 * p then t ⟨j, h⟩ else 0) else 0 := by
      rw [hT j hj]
      split_ifs <;> rfl
    have e3 : (if hj' : j = p then 2 * Real.exp (t ⟨p, by omega⟩) else 0) =
        if j = p then 2 * Real.exp (if h : p < 2 * p then t ⟨p, h⟩ else 0) else 0 := by
      split_ifs <;> first | rfl | omega
    rw [e1, e2, e3, ← hT j hj, ← hT (2 * p - 1 - j) (by omega), add_sub_assoc]
  · intro t ht h
    have h1 : ∀ i : Fin (2 * p), 0 ≤ t i + t i.rev := fun i => by
      have := h (Sum.inl i)
      rwa [chars, Sum.elim_inl, inner_add_left, inner_single, inner_single] at this
    have h2 : ∀ (i : Fin (2 * p)) (hi : (i : ℕ) + 1 < 2 * p), t i ≤ t ⟨i + 1, hi⟩ := fun i hi => by
      have := h (Sum.inr (Sum.inl i))
      rw [chars, Sum.elim_inr, Sum.elim_inl, dite_eq_left_of_eq_true (eq_true hi), inner_sub_left,
        inner_single, inner_single] at this
      linarith
    have h3 : ∀ (d : ℕ) (i j : Fin (2 * p)), (j : ℕ) = i + d → t i ≤ t j := fun d => by
      induction d with
      | zero => intro i j hij; rw [Fin.ext hij]
      | succ d ih =>
        intro i j hij
        have hj := j.2
        have h4 := ih i ⟨i + d, by omega⟩ rfl
        have h5 := h2 ⟨i + d, by omega⟩ (by simp only; omega)
        rw [show j = ⟨i + d + 1, by omega⟩ from Fin.ext hij]
        exact h4.trans h5
    have h4 : ∀ i : Fin (2 * p), 0 ≤ (y i - y i.rev) * (t i - t i.rev) := fun i => by
      have h5 : y i - y i.rev = (2 * i + 1 - 2 * p) * (1 - w) := by simp only [y, hrev]; ring
      have h6 := i.2
      have h7 := Fin.val_rev i
      rw [h5]
      rcases lt_or_ge (i : ℕ) p with hi | hi
      · have h8 := h3 (i.rev - i) i i.rev (by omega)
        have h9 : (i : ℝ) + 1 ≤ p := by exact_mod_cast hi
        exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by linarith)
      · have h8 := h3 (i - i.rev) i.rev i (by omega)
        have h9 : (p : ℝ) ≤ i := by exact_mod_cast hi
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h5 : ∀ i : Fin (2 * p), y i * t i + y i.rev * t i.rev =
        w / 2 * (t i + t i.rev) + 1 / 2 * ((y i - y i.rev) * (t i - t i.rev)) := fun i => by
      rw [← hy i]; ring
    have h6 : ∑ i : Fin (2 * p), y i.rev * t i.rev = ∑ i, y i * t i :=
      Equiv.sum_comp Fin.revPerm fun i : Fin (2 * p) => y i * t i
    have h7 : inner ℝ (WithLp.toLp 2 fun i => 4 * y i : EuclideanSpace ℝ (Fin (2 * p))) t =
        2 * ∑ i, (w / 2 * (t i + t i.rev) + 1 / 2 * ((y i - y i.rev) * (t i - t i.rev))) := by
      rw [← Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_add_distrib, h6, PiLp.inner_apply,
        ← two_mul, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp; ring
    have h8 : ∀ i : Fin (2 * p), 0 ≤ w / 2 * (t i + t i.rev) +
      1 / 2 * ((y i - y i.rev) * (t i - t i.rev)) :=
      fun i => add_nonneg (mul_nonneg (by linarith) (h1 i)) (mul_nonneg (by norm_num) (h4 i))
    rw [h7]
    refine lt_of_le_of_ne (mul_nonneg two_pos.le (Finset.sum_nonneg fun i _ => h8 i))
      fun h9 => ht ?_
    have h10 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h8 i).1
      ((mul_eq_zero.1 h9.symm).resolve_left two_ne_zero)
    ext i
    have h11 := h10 i (Finset.mem_univ i)
    have h12 : w / 2 * (t i + t i.rev) = 0 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ w / 2) (h1 i), h4 i]
    have h13 : (y i - y i.rev) * (t i - t i.rev) = 0 := by linarith
    have h14 := (mul_eq_zero.1 h12).resolve_left (by linarith)
    have h15 := (mul_eq_zero.1 h13).resolve_left (by
      simp only [y, hrev]
      intro h16
      have h17 : (2 * (i : ℝ) + 1 - 2 * p) * (1 - w) = 0 := by linarith
      have h18 := (mul_eq_zero.1 h17).resolve_right (by linarith)
      have h19 : 2 * ((i : ℕ) : ℤ) + 1 - 2 * p = 0 := by exact_mod_cast h18
      omega)
    change t i = 0
    linarith

/-! ### Matrices given by functions on `ℕ × ℕ` -/

/-- the matrix with the entries `m i j` -/
def grid (n : ℕ) (m : ℕ → ℕ → ℂ) : Matrix (Fin n) (Fin n) ℂ := of fun i j => m i j

/-- the matrix with the entry `c` in the row `r` and the column `a` -/
def rowAt (n r : ℕ) (a : Φ) (c : ℂ) : Matrix (Fin n) Φ ℂ :=
  of fun i b => if (i : ℕ) = r ∧ b = a then c else 0

section
variable {n r : ℕ} {m : ℕ → ℕ → ℂ} {β : ℕ → ℂ} {a : Φ} {c : ℂ} {η : Matrix Φ Φ ℂ}

theorem grid_mul_shift (i j : Fin n) : (grid n m * (shift n β)ᵀ) i j =
    if (j : ℕ) = 0 then 0 else m i (j - 1) * β (j - 1) := by
  rw [Matrix.mul_apply]
  simp only [transpose_apply, shift, of_apply, grid]
  split_ifs with hj
  · exact Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (by omega), mul_zero]
  · have := j.2
    rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
    · rw [ite_eq_left (by simp only; omega)]
    · intro l _ hl
      rw [ite_eq_right (fun h => hl (Fin.ext (by simp only; omega))), mul_zero]
    · simp

theorem shift_mul_grid (i j : Fin n) : (shift n β * grid n m) i j =
    if (i : ℕ) = 0 then 0 else β (i - 1) * m (i - 1) j := by
  rw [Matrix.mul_apply]
  simp only [shift, of_apply, grid]
  split_ifs with hj
  · exact Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (by omega), zero_mul]
  · have := i.2
    rw [Finset.sum_eq_single ⟨i - 1, by omega⟩]
    · rw [ite_eq_left (by simp only; omega)]
    · intro l _ hl
      rw [ite_eq_right (fun h => hl (Fin.ext (by simp only; omega))), zero_mul]
    · simp

theorem rowAt_form (i j : Fin n) : (rowAt n r a c * η * (rowAt n r a c)ᵀ) i j =
    if (i : ℕ) = r ∧ (j : ℕ) = r then c ^ 2 * η a a else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a (fun b _ hb => by simp [rowAt, hb]) (by simp),
    Matrix.mul_apply, Finset.sum_eq_single a (fun b _ hb => by simp [rowAt, hb]) (by simp)]
  by_cases hi : (i : ℕ) = r <;> by_cases hj : (j : ℕ) = r <;> simp [rowAt, hi, hj]
  ring

theorem rowAt_mul_conjTranspose (i j : Fin n) : (rowAt n r a c * (rowAt n r a c)ᴴ) i j =
    if i = j then (if (i : ℕ) = r then ((‖c‖ ^ 2 : ℝ) : ℂ) else 0) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a (fun b _ hb => by simp [rowAt, hb]) (by simp)]
  simp only [rowAt, conjTranspose_apply, of_apply, and_true]
  by_cases hi : (i : ℕ) = r
  · by_cases hj : i = j
    · subst hj
      rw [ite_eq_left hi, ite_eq_left rfl, ite_eq_left hi, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    · rw [ite_eq_right (c := (j : ℕ) = r) (fun h => hj (Fin.ext (by omega))), star_zero, mul_zero,
        ite_eq_right hj]
  · rw [ite_eq_right hi, zero_mul, ite_eq_right hi, ite_self]

theorem grid_mul_conjTranspose (hm : ∀ i j, m i j ≠ 0 → i + j + 1 = 2 * r)
    (hm' : ∀ i j, m i j ≠ 0 → j < n) (i j : Fin n) : (grid n m * (grid n m)ᴴ) i j =
      if i = j then ((‖m i (2 * r - 1 - i)‖ ^ 2 : ℝ) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, grid, of_apply]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl]
    by_cases h1 : m i (2 * r - 1 - i) = 0
    · rw [h1, Finset.sum_eq_zero fun l _ => ?_]
      · simp
      · rw [show m i l = 0 from ?_, zero_mul]
        by_contra h2
        have h3 := hm _ _ h2
        exact h2 (by rw [← h1]; congr 1; omega)
    · rw [Finset.sum_eq_single ⟨2 * r - 1 - i, hm' _ _ h1⟩]
      · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro l _ hl
        rw [show m i l = 0 from ?_, zero_mul]
        by_contra h2
        have h3 := hm _ _ h2
        exact hl (Fin.ext (by simp only; omega))
      · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h1 : m i l = 0
    · rw [h1, zero_mul]
    · rw [show m j l = 0 from ?_, star_zero, mul_zero]
      by_contra h2
      have h3 := hm _ _ h1
      have h4 := hm _ _ h2
      exact h (Fin.ext (by omega))

/-- the numbers on the left side of the real equation -/
noncomputable def realLeft (n r : ℕ) (m : ℕ → ℕ → ℂ) (β : ℕ → ℂ) (c : ℂ) (i : ℕ) : ℝ :=
  ‖m i (2 * r - 1 - i)‖ ^ 2 + ((if i = 0 then 0 else ‖β (i - 1)‖ ^ 2) -
    (if i + 1 < n then ‖β i‖ ^ 2 else 0)) + if i = r then ‖c‖ ^ 2 else 0

theorem real_grid (hm : ∀ i j, m i j ≠ 0 → i + j + 1 = 2 * r)
    (hm' : ∀ i j, m i j ≠ 0 → j < n) : grid n m * (grid n m)ᴴ + ⁅shift n β, (shift n β)ᴴ⁆ +
      rowAt n r a c * (rowAt n r a c)ᴴ = diagonal fun i : Fin n => (realLeft n r m β c i : ℂ) := by
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply, grid_mul_conjTranspose hm hm', rowAt_mul_conjTranspose,
    Ring.lie_def, Matrix.sub_apply, shift_mul_conjTranspose, conjTranspose_mul_shift,
    diagonal_apply]
  by_cases h : i = j
  · simp only [h, ite_true, realLeft]
    push_cast
    split_ifs <;> simp
  · simp [h]

end

/-! ### The solution -/

/-- the entries of `A : V* → V` -/
noncomputable def halfA (p : ℕ) (s : ℂ) (t : ℕ → ℝ) (i j : ℕ) : ℂ :=
  if i + j + 1 = 2 * p then (if p ≤ i then s else -s) * (Real.exp ((t i + t j) / 2) : ℂ) else 0

/-- the entries of `B` -/
noncomputable def halfB (t : ℕ → ℝ) (i : ℕ) : ℂ := (Real.exp ((t (i + 1) - t i) / 2) : ℂ)

/-- the entry of `I` -/
noncomputable def halfI (p : ℕ) (t : ℕ → ℝ) : ℂ := ((√2 * Real.exp (t p / 2) : ℝ) : ℂ)

/-- the eigenvalues of `X` on `V` -/
noncomputable def halfX (w : ℝ) (r i : ℕ) : ℝ := 1 / 2 + ((i : ℝ) - r) * (1 - w)

theorem exp_half_sq (s : ℝ) : Real.exp (s / 2) ^ 2 = Real.exp s := by
  rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring

theorem halfI_sq (p : ℕ) (t : ℕ → ℝ) : halfI p t ^ 2 = 2 * (Real.exp (t p) : ℂ) := by
  rw [halfI, ← Complex.ofReal_pow, mul_pow, exp_half_sq, Real.sq_sqrt two_pos.le]; push_cast; rfl

/-- the left side of the real equation for the solution -/
theorem realLeft_half {p : ℕ} {s : ℂ} (hs : ‖s‖ = 1) (t : ℕ → ℝ) {i : ℕ} (hi : i < 2 * p) :
    realLeft (2 * p) p (halfA p s t) (halfB t) (halfI p t) i =
      Real.exp (t i + t (2 * p - 1 - i)) + (if i = 0 then 0 else Real.exp (t i - t (i - 1)))
    - (if i + 1 < 2 * p then Real.exp (t (i + 1) - t i) else 0)
    + (if i = p then 2 * Real.exp (t p) else 0) := by
  have h1 : ∀ x : ℝ, ‖(Real.exp x : ℂ)‖ = Real.exp x := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
  have h2 : ‖halfA p s t i (2 * p - 1 - i)‖ ^ 2 = Real.exp (t i + t (2 * p - 1 - i)) := by
    rw [halfA, ite_eq_left (by omega), norm_mul, h1, show ‖if p ≤ i then s else -s‖ = 1 by
      split_ifs <;> simp [hs], one_mul, exp_half_sq]
  have h3 : ‖halfI p t‖ ^ 2 = 2 * Real.exp (t p) := by
    rw [← norm_pow, halfI_sq, norm_mul, h1]; simp
  have h4 : ∀ j, ‖halfB t j‖ ^ 2 = Real.exp (t (j + 1) - t j) := fun j => by
    rw [halfB, h1, exp_half_sq]
  rw [realLeft, h2, h3, h4 i]
  by_cases h5 : i = 0
  · rw [ite_eq_left h5, ite_eq_left h5]; ring
  · rw [ite_eq_right h5, ite_eq_right h5, h4, Nat.sub_add_cancel (by omega)]; ring

section
variable {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {a : Φ}

/-- **The solution with a string of mass 0** for `Sp(2p)` -/
theorem isHalf_half {p : ℕ} (hν : ν a = 0) (hη : ‖η a a‖ = 1) {t : ℕ → ℝ} (ht : Moment p w t) :
    IsHalf .sp η w ν (fun i : Fin (2 * p) => halfX w p i) (shift (2 * p) (halfB t))
      (grid (2 * p) (halfA p (η a a) t)) (rowAt (2 * p) p a (halfI p t)) where
  b_wt := lie_diag_iff.2 fun i j h => by
    simp only [shift, of_apply, ne_eq, ite_eq_right_iff, not_forall] at h
    simp only [halfX, h.1]; push_cast; ring
  α_wt := anti_diag_iff.2 fun i j h => by
    simp only [grid, halfA, of_apply, ne_eq, ite_eq_right_iff, not_forall] at h
    have h1 : (i : ℝ) + j + 1 = 2 * p := by exact_mod_cast h.1
    simp only [halfX]
    linear_combination (1 - w) * h1
  α_tr := by
    ext i j
    simp only [transpose_apply, Matrix.smul_apply, grid, halfA, of_apply, Kind.sign, smul_eq_mul]
    by_cases h : (i : ℕ) + j + 1 = 2 * p
    · rw [ite_eq_left (by omega), ite_eq_left h, add_comm (t j)]
      rcases lt_or_ge (i : ℕ) p with hi | hi
      · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; push_cast; ring
      · rw [ite_eq_right (by omega), ite_eq_left hi]; push_cast; ring
    · rw [ite_eq_right (by omega), ite_eq_right h, mul_zero]
  ι_wt := string_diag_iff.2 fun i b h => by
    simp only [rowAt, of_apply, ne_eq, ite_eq_right_iff, not_forall] at h
    rw [halfX, h.1.1, h.1.2, hν]; ring
  complexEq := by
    ext i j
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, grid_mul_shift, shift_mul_grid,
      rowAt_form, Matrix.zero_apply]
    have hi := i.2
    have hj := j.2
    by_cases h : (i : ℕ) + j = 2 * p
    · have e1 : ∀ a b c : ℝ, (Real.exp ((a + b) / 2) : ℂ) * (Real.exp ((c - b) / 2) : ℂ) =
          (Real.exp ((a + c) / 2) : ℂ) := fun a b c => by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      have h1 : halfA p (η a a) t i (j - 1) * halfB t (j - 1) =
          (if p ≤ i then η a a else -η a a) * (Real.exp ((t i + t j) / 2) : ℂ) := by
        rw [halfA, ite_eq_left (by omega), halfB, Nat.sub_add_cancel (by omega), mul_assoc, e1]
      have h2 : halfB t (i - 1) * halfA p (η a a) t (i - 1) j =
          (if p ≤ (i : ℕ) - 1 then η a a else -η a a) * (Real.exp ((t i + t j) / 2) : ℂ) := by
        rw [halfA, ite_eq_left (c := (i : ℕ) - 1 + j + 1 = 2 * p) (by omega), halfB,
          Nat.sub_add_cancel (by omega), mul_comm, mul_assoc, add_comm (t (i - 1)), e1, add_comm]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), h1, h2]
      by_cases hp : (i : ℕ) = p
      · have hp' : (j : ℕ) = p := by omega
        rw [ite_eq_left hp.ge, ite_eq_right (by omega), ite_eq_left ⟨hp, hp'⟩, halfI_sq, hp, hp',
          add_self_div_two, smul_eq_mul, Kind.sign]
        push_cast; ring
      · rw [ite_eq_right (c := (i : ℕ) = p ∧ (j : ℕ) = p) fun h' => hp h'.1, smul_zero, add_zero,
          sub_eq_zero]
        congr 1
        rcases lt_or_ge (i : ℕ) p with h3 | h3
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [ite_eq_left h3, ite_eq_left (by omega)]
    · rw [ite_eq_right (c := (i : ℕ) = p ∧ (j : ℕ) = p) (by omega), smul_zero, add_zero]
      have h1 : (if (j : ℕ) = 0 then 0 else halfA p (η a a) t i (j - 1) * halfB t (j - 1)) = 0 := by
        split_ifs with h2
        · rfl
        · rw [halfA, ite_eq_right (by omega), zero_mul]
      have h2 : (if (i : ℕ) = 0 then 0 else halfB t (i - 1) * halfA p (η a a) t (i - 1) j) = 0 := by
        split_ifs with h2
        · rfl
        · rw [halfA, ite_eq_right (by omega), mul_zero]
      rw [h1, h2, sub_zero]
  realEq := by
    rw [real_grid (fun i j h => ?_) fun i j h => ?_, ← diagonal_smul]
    · congr 1; ext i
      rw [realLeft_half hη t i.2, ht i i.2, Pi.smul_apply, smul_eq_mul, halfX]
      push_cast; ring
    · by_contra h'; exact h (by rw [halfA, ite_eq_right h'])
    · by_contra h'; exact h (by rw [halfA, ite_eq_right (by omega)])

/-! ### Uniqueness -/

/-- the equations for the entries -/
structure HalfEqs (n r : ℕ) (w : ℝ) (s : ℂ) (m : ℕ → ℕ → ℂ) (β : ℕ → ℝ) (c : ℝ) : Prop where
  supp : ∀ i j, m i j ≠ 0 → i + j + 1 = 2 * r
  lt : ∀ i j, m i j ≠ 0 → j < n
  anti : ∀ i j, m j i = -m i j
  cplx : ∀ i < n, ∀ j < n, (if j = 0 then 0 else m i (j - 1) * β (j - 1)) -
    (if i = 0 then 0 else β (i - 1) * m (i - 1) j) - (if i = r ∧ j = r then c ^ 2 * s else 0) = 0
  real : ∀ i < n, realLeft n r m (fun j => (β j : ℂ)) c i = 4 * halfX w r i

theorem IsHalf.halfEqs {n r : ℕ} (hw : w < 1) {β : ℕ → ℝ} {c : ℝ} {α : Matrix (Fin n) (Fin n) ℂ}
    (h : IsHalf .sp η w ν (fun i : Fin n => halfX w r i) (shift n fun j => (β j : ℂ)) α
      (rowAt n r a (c : ℂ))) : ∃ m, α = grid n m ∧ HalfEqs n r w (η a a) m β c := by
  let m : ℕ → ℕ → ℂ := fun i j => if h : i < n ∧ j < n then α ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  have hm : ∀ i j (hi : i < n) (hj : j < n), m i j = α ⟨i, hi⟩ ⟨j, hj⟩ := fun i j hi hj =>
    dite_eq_left_of_eq_true (eq_true ⟨hi, hj⟩)
  have hm0 : ∀ i j, m i j ≠ 0 → i < n ∧ j < n := fun i j h0 => by
    by_contra h1; exact h0 (dite_eq_right_of_eq_false (eq_false h1))
  have hα : α = grid n m := by ext i j; exact (hm i j i.2 j.2).symm
  have hs : ∀ i j, m i j ≠ 0 → i + j + 1 = 2 * r := fun i j h0 => by
    obtain ⟨hi, hj⟩ := hm0 i j h0
    rw [hm i j hi hj] at h0
    have h1 := anti_diag_iff.1 h.α_wt _ _ h0
    simp only [halfX] at h1
    have h2 : (1 - w) * ((i : ℝ) + j + 1 - 2 * r) = 0 := by linear_combination h1
    have h3 := (mul_eq_zero.1 h2).resolve_left (by linarith)
    have h4 : ((i : ℝ) + j + 1) = 2 * r := by linarith
    exact_mod_cast h4
  refine ⟨m, hα, hs, fun i j h0 => (hm0 i j h0).2, fun i j => ?_, fun i hi j hj => ?_,
    fun i hi => ?_⟩
  · by_cases h0 : i < n ∧ j < n
    · rw [hm j i h0.2 h0.1, hm i j h0.1 h0.2]
      have h1 := congrFun₂ h.α_tr ⟨i, h0.1⟩ ⟨j, h0.2⟩
      simpa [Kind.sign] using h1
    · have h1 : m i j = 0 := by_contra fun h1 => h0 (hm0 i j h1)
      have h2 : m j i = 0 := by_contra fun h2 => h0 (hm0 j i h2).symm
      rw [h1, h2, neg_zero]
  · have h1 := congrFun₂ h.complexEq ⟨i, hi⟩ ⟨j, hj⟩
    rw [hα, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, grid_mul_shift, shift_mul_grid,
      rowAt_form, Matrix.zero_apply, Kind.sign, smul_eq_mul, Int.cast_neg,
      Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h1
    exact h1
  · have h1 := h.realEq
    rw [hα, real_grid hs fun i j h0 => (hm0 i j h0).2] at h1
    have h2 := congrFun₂ h1 ⟨i, hi⟩ ⟨i, hi⟩
    rw [diagonal_apply_eq, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul] at h2
    exact_mod_cast h2

namespace HalfEqs
variable {n r : ℕ} {s : ℂ} {m : ℕ → ℕ → ℂ} {β : ℕ → ℝ} {c : ℝ} (h : HalfEqs n r w s m β c)
  (hr : r < n) (hc : 0 < c) (hs : ‖s‖ = 1) (hw0 : 0 < w) (hw : 2 * w < 1)
include h hr hc hs

theorem center : 0 < r ∧ m r (2 * r - 1 - r) * β (r - 1) * 2 = c ^ 2 * s := by
  have h1 := h.cplx r hr r hr
  rw [ite_eq_left (c := r = r ∧ r = r) ⟨rfl, rfl⟩] at h1
  have hs0 : s ≠ 0 := norm_ne_zero_iff.1 (by rw [hs]; exact one_ne_zero)
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h2 : 0 < r := by
    rw [Nat.pos_iff_ne_zero]
    intro h2
    rw [ite_eq_left h2, ite_eq_left h2, sub_zero, zero_sub, neg_eq_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ hc0) hs0 h1
  refine ⟨h2, ?_⟩
  rw [ite_eq_right h2.ne', ite_eq_right h2.ne', h.anti r (r - 1)] at h1
  rw [show 2 * r - 1 - r = r - 1 by omega]
  linear_combination h1

theorem center_ne : m r (2 * r - 1 - r) ≠ 0 ∧ β (r - 1) ≠ 0 := by
  have hs0 : s ≠ 0 := norm_ne_zero_iff.1 (by rw [hs]; exact one_ne_zero)
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h1 := (h.center hr hc hs).2
  have h2 : m r (2 * r - 1 - r) * β (r - 1) * 2 ≠ 0 := h1 ▸ mul_ne_zero (pow_ne_zero _ hc0) hs0
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h2), fun h3 => h2 (by rw [h3]; simp)⟩

omit hr hc hs in
theorem step {i j : ℕ} (hi : i + 1 < n) (hj : j < n) (hij : i + j + 1 = 2 * r) (hir : i + 1 ≠ r) :
    m (i + 1) (2 * r - 1 - (i + 1)) * (if j = 0 then 0 else β (j - 1)) = β i * m i j := by
  have h1 := h.cplx (i + 1) hi j hj
  rw [ite_eq_right (c := i + 1 = r ∧ j = r) (fun h => hir h.1), sub_zero,
    ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel] at h1
  rw [show 2 * r - 1 - (i + 1) = j - 1 by omega, ← sub_eq_zero, ← h1]
  split_ifs <;> simp

include hw0 hw

theorem upper_ne : ∀ i, r ≤ i → i < n → m i (2 * r - 1 - i) ≠ 0 := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => (h.center_ne hr hc hs).1
  | succ i hi ih =>
    intro hi'
    have h0 := ih (by omega)
    have h1 := h.supp _ _ h0
    intro h2
    have h3 := h.step hi' (h.lt _ _ h0) h1 (by omega)
    rw [h2, zero_mul] at h3
    have h4 : (β i : ℂ) = 0 := (mul_eq_zero.1 h3.symm).resolve_right h0
    have h5 := h.real (i + 1) hi'
    rw [realLeft, h2, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, h4,
      ite_eq_right (by omega : ¬(i + 1 = r)), norm_zero, halfX] at h5
    have h6 : (0 : ℝ) ≤ if i + 1 + 1 < n then ‖(β (i + 1) : ℂ)‖ ^ 2 else 0 := by
      split_ifs <;> positivity
    have h7 : (r : ℝ) ≤ i := by exact_mod_cast hi
    push_cast at h5
    nlinarith

theorem card_eq : n = 2 * r := by
  have h1 := h.upper_ne hr hc hs hw0 hw (n - 1) (by omega) (by omega)
  have h2 := h.supp _ _ h1
  refine le_antisymm (by omega) ?_
  by_contra hn
  have h3 : ∑ i ∈ Finset.range n, realLeft n r m (fun j => (β j : ℂ)) c i =
      ∑ i ∈ Finset.range n, 4 * halfX w r i :=
    Finset.sum_congr rfl fun i hi => h.real i (Finset.mem_range.1 hi)
  have h4 : 0 ≤ ∑ i ∈ Finset.range n, realLeft n r m (fun j => (β j : ℂ)) c i := by
    let G : ℕ → ℝ := fun i => if i = 0 then 0 else if i < n then ‖(β (i - 1) : ℂ)‖ ^ 2 else 0
    have h5 : ∀ i ∈ Finset.range n, realLeft n r m (fun j => (β j : ℂ)) c i =
        (‖m i (2 * r - 1 - i)‖ ^ 2 + if i = r then ‖(c : ℂ)‖ ^ 2 else 0) + (G i - G (i + 1)) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have h6 : G i = if i = 0 then 0 else ‖(β (i - 1) : ℂ)‖ ^ 2 := by
        simp only [G, hi', ite_true]
      have h7 : G (i + 1) = if i + 1 < n then ‖(β i : ℂ)‖ ^ 2 else 0 := by
        simp only [G, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [realLeft, h6, h7]; ring
    rw [Finset.sum_congr rfl h5, Finset.sum_add_distrib, Finset.sum_range_sub',
      show G 0 - G n = 0 by simp [G], add_zero]
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs <;> positivity
  have h5 : ∀ N : ℕ, ∑ i ∈ Finset.range N, 4 * halfX w r i =
      2 * N * (1 + (1 - w) * (N - 1 - 2 * r)) := fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, halfX]; push_cast; ring
  rw [h3, h5] at h4
  have h6 : (n : ℝ) + 1 ≤ 2 * r := by exact_mod_cast (by omega : n + 1 ≤ 2 * r)
  have h7 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h8 : 1 + (1 - w) * ((n : ℝ) - 1 - 2 * r) < 0 := by nlinarith
  nlinarith

end HalfEqs

/-- the point of the torus at which the real equations hold -/
noncomputable def halfT (p : ℕ) (w : ℝ) : ℕ → ℝ := open Classical in
  if h : 0 < w ∧ w < 1 then
    fun i => if hi : i < 2 * p then (existsUnique_moment p h.1 h.2).choose ⟨i, hi⟩ else 0
  else 0

theorem moment_halfT (p : ℕ) (hw0 : 0 < w) (hw : w < 1) : Moment p w (halfT p w) := by
  rw [halfT, dite_eq_left_of_eq_true (eq_true ⟨hw0, hw⟩)]
  exact (existsUnique_moment p hw0 hw).choose_spec.1

theorem Moment.congr {p : ℕ} {t t' : ℕ → ℝ} (h : Moment p w t) (h' : ∀ i < 2 * p, t i = t' i) :
    Moment p w t' := by
  intro j hj
  rw [← h j hj, h' j hj, h' (2 * p - 1 - j) (by omega), h' (j - 1) (by omega)]
  congr 1
  · congr 1
    split_ifs with h3
    · rw [h' _ h3]
    · rfl
  · split_ifs with h3
    · rw [h' _ (by omega)]
    · rfl

theorem Moment.eq_halfT {p : ℕ} (hw0 : 0 < w) (hw : w < 1) {t : ℕ → ℝ} (h : Moment p w t) {i : ℕ}
    (hi : i < 2 * p) : t i = halfT p w i := by
  have h1 := h.congr (t' := fun i => if hi : i < 2 * p then
      (WithLp.toLp 2 fun j : Fin (2 * p) => t j : EuclideanSpace ℝ (Fin (2 * p))) ⟨i, hi⟩ else 0)
    fun j hj => by rw [dite_eq_left_of_eq_true (eq_true hj)]
  have h3 := (existsUnique_moment p hw0 hw).choose_spec.2 _ h1
  rw [halfT, dite_eq_left_of_eq_true (eq_true ⟨hw0, hw⟩)]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hi), ← h3]

theorem halfA_anti {p : ℕ} {s : ℂ} {t : ℕ → ℝ} (i j : ℕ) : halfA p s t j i = -halfA p s t i j := by
  rw [halfA, halfA]
  by_cases h : i + j + 1 = 2 * p
  · rw [ite_eq_left (by omega), ite_eq_left h, add_comm (t j)]
    rcases lt_or_ge i p with hi | hi
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; ring
    · rw [ite_eq_right (by omega), ite_eq_left hi]; ring
  · rw [ite_eq_right (by omega), ite_eq_right h, neg_zero]

theorem halfA_step {p : ℕ} {s : ℂ} {t : ℕ → ℝ} {i j : ℕ} (hj : 0 < j) (hij : i + j + 1 = 2 * p)
    (hi : i + 1 ≠ p) : halfA p s t (i + 1) (j - 1) * halfB t (j - 1) =
    halfB t i * halfA p s t i j := by
  have e1 : ∀ a b c : ℝ, (Real.exp ((a + b) / 2) : ℂ) * (Real.exp ((c - b) / 2) : ℂ) =
      (Real.exp ((a + c) / 2) : ℂ) := fun a b c => by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  rw [halfA, halfA, ite_eq_left (by omega), ite_eq_left hij, halfB, halfB, Nat.sub_add_cancel hj,
    mul_assoc, e1, mul_comm (Real.exp ((t (i + 1) - t i) / 2) : ℂ), mul_assoc, add_comm (t i), e1,
    add_comm (t j)]
  congr 1
  rcases lt_or_ge i p with h3 | h3
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega), ite_eq_left h3]

namespace HalfEqs
variable {p : ℕ} {s : ℂ} {m : ℕ → ℕ → ℂ} {β : ℕ → ℝ} {c : ℝ} (h : HalfEqs (2 * p) p w s m β c)
  (hc : 0 < c) (hs : ‖s‖ = 1) (hw0 : 0 < w) (hw : 2 * w < 1) (hp : 0 < p)
include h hc hs hw0 hw hp

theorem ne_zero : (∀ i < 2 * p, m i (2 * p - 1 - i) ≠ 0) ∧ ∀ i, i + 1 < 2 * p → β i ≠ 0 := by
  have hr : p < 2 * p := by omega
  have h1 := h.upper_ne hr hc hs hw0 hw
  have h2 : ∀ i < 2 * p, m i (2 * p - 1 - i) ≠ 0 := fun i hi => by
    rcases lt_or_ge i p with hip | hip
    · have h3 := h1 (2 * p - 1 - i) (by omega) (by omega)
      rw [show 2 * p - 1 - (2 * p - 1 - i) = i by omega, h.anti i] at h3
      exact neg_ne_zero.1 h3
    · exact h1 i hip hi
  have h3 : ∀ i, p ≤ i → i + 1 < 2 * p → β i ≠ 0 := by
    intro i hip hi h0
    have h4 := h.step hi (j := 2 * p - 1 - i) (by omega) (by omega) (by omega)
    rw [ite_eq_right (by omega), h0, Complex.ofReal_zero, zero_mul] at h4
    have h5 := (mul_eq_zero.1 h4).resolve_left (h2 (i + 1) hi)
    have h6 := h.real (i + 1) hi
    have h7 := h.real (2 * p - 2 - i) (by omega)
    rw [realLeft, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, h0,
      ite_eq_right (by omega : ¬(i + 1 = p))] at h6
    rw [realLeft, ite_eq_right (c := 2 * p - 2 - i = p) (by omega),
      ite_eq_left (c := 2 * p - 2 - i + 1 < 2 * p) (by omega),
      show 2 * p - 2 - i = 2 * p - 1 - i - 1 by omega, h5,
      show 2 * p - 1 - (2 * p - 1 - i - 1) = i + 1 by omega, h.anti (i + 1), norm_neg,
      show 2 * p - 1 - i - 1 = 2 * p - 1 - (i + 1) by omega] at h7
    have h8 : (0 : ℝ) ≤ if i + 1 + 1 < 2 * p then ‖(β (i + 1) : ℂ)‖ ^ 2 else 0 := by
      split_ifs <;> positivity
    have h9 : (0 : ℝ) ≤ if 2 * p - 1 - (i + 1) = 0 then 0 else
        ‖(β (2 * p - 1 - (i + 1) - 1) : ℂ)‖ ^ 2 := by
      split_ifs <;> positivity
    have h10 : ((2 * p - 1 - (i + 1) : ℕ) : ℝ) = 2 * p - 2 - i := by
      rw [show 2 * p - 1 - (i + 1) = 2 * p - (2 + i) by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    have h11 : (p : ℝ) ≤ i := by exact_mod_cast hip
    rw [halfX, h10] at h7
    rw [halfX] at h6
    push_cast at h6
    simp only [norm_zero] at h6 h7
    nlinarith
  refine ⟨h2, fun i hi => ?_⟩
  rcases lt_or_ge i p with hip | hip
  · by_cases hip' : i + 1 = p
    · have := (h.center_ne hr hc hs).2
      rwa [← hip', Nat.add_sub_cancel] at this
    · intro h0
      have h4 := h.step hi (j := 2 * p - 1 - i) (by omega) (by omega) (by omega)
      rw [ite_eq_right (by omega), h0, Complex.ofReal_zero, zero_mul] at h4
      have h5 := (mul_eq_zero.1 h4).resolve_left (h2 (i + 1) hi)
      exact h3 (2 * p - 1 - i - 1) (by omega) (by omega) (by exact_mod_cast h5)
  · exact h3 i hip hi

/-- The entries are given by a point of the torus. -/
theorem exists_torus (hβ : ∀ j, 0 ≤ β j) : ∃ t, Moment p w t ∧
    (∀ i, i + 1 < 2 * p → (β i : ℂ) = halfB t i) ∧ (c : ℂ) = halfI p t ∧
      ∀ i < 2 * p, ∀ j < 2 * p, m i j = halfA p s t i j := by
  obtain ⟨hA, hB⟩ := h.ne_zero hc hs hw0 hw hp
  let t : ℕ → ℝ := fun i => Real.log (c ^ 2 / 2) + ∑ j ∈ Finset.range i, 2 * Real.log (β j) -
    ∑ j ∈ Finset.range p, 2 * Real.log (β j)
  have htp : t p = Real.log (c ^ 2 / 2) := by simp only [t]; ring
  have ht : ∀ i, i + 1 < 2 * p → (β i : ℂ) = halfB t i := fun i hi => by
    have h1 : 0 < β i := lt_of_le_of_ne (hβ i) (hB i hi).symm
    have h2 : (t (i + 1) - t i) / 2 = Real.log (β i) := by
      simp only [t, Finset.sum_range_succ]; ring
    rw [halfB, h2, Real.exp_log h1]
  have hcI : (c : ℂ) = halfI p t := by
    rw [halfI]
    congr 1
    rw [← sq_eq_sq₀ hc.le (by positivity), mul_pow, exp_half_sq, Real.sq_sqrt two_pos.le, htp,
      Real.exp_log (by positivity)]
    ring
  have hsupp : ∀ i j, i + j + 1 ≠ 2 * p → m i j = halfA p s t i j := fun i j hij => by
    rw [halfA, ite_eq_right hij]
    by_contra h0; exact hij (h.supp i j h0)
  have hup : ∀ i, p ≤ i → i < 2 * p → m i (2 * p - 1 - i) = halfA p s t i (2 * p - 1 - i) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      have h1 := (h.center (by omega) hc hs).2
      have h2 : (β (p - 1) : ℂ) ≠ 0 := by exact_mod_cast hB _ (by omega)
      refine mul_right_cancel₀ (mul_ne_zero h2 two_ne_zero) ?_
      rw [← mul_assoc, h1, ht _ (by omega), hcI, halfI_sq, show 2 * p - 1 - p = p - 1 by omega,
        halfA, ite_eq_left (by omega), ite_eq_left le_rfl, halfB, Nat.sub_add_cancel hp]
      have e1 : (Real.exp ((t p + t (p - 1)) / 2) : ℂ) * (Real.exp ((t p - t (p - 1)) / 2) : ℂ) =
          (Real.exp (t p) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      rw [← e1]; ring
    | succ i hi ih =>
      intro hi'
      have h1 := h.step hi' (j := 2 * p - 1 - i) (by omega) (by omega) (by omega)
      have h2 : (β (2 * p - 1 - i - 1) : ℂ) ≠ 0 := by exact_mod_cast hB _ (by omega)
      rw [ite_eq_right (by omega), ih (by omega), ht i hi'] at h1
      refine mul_right_cancel₀ h2 ?_
      rw [h1, ht _ (by omega), ← halfA_step (by omega) (by omega) (by omega),
        show 2 * p - 1 - (i + 1) = 2 * p - 1 - i - 1 by omega]
  have hm : ∀ i < 2 * p, ∀ j < 2 * p, m i j = halfA p s t i j := by
    intro i hi j hj
    by_cases hij : i + j + 1 = 2 * p
    · rcases lt_or_ge i p with hip | hip
      · have h1 := hup j (by omega) hj
        rw [show 2 * p - 1 - j = i by omega] at h1
        rw [h.anti j i, h1, halfA_anti i j, neg_neg]
      · have h1 := hup i hip hi
        rwa [show 2 * p - 1 - i = j by omega] at h1
    · exact hsupp i j hij
  refine ⟨t, fun i hi => ?_, ht, hcI, hm⟩
  rw [← realLeft_half hs t hi]
  have h1 := h.real i hi
  rw [halfX] at h1
  rw [← h1, realLeft, realLeft, hm i hi _ (by omega), hcI]
  congr 2
  congr 1
  · split_ifs with h2
    · rfl
    · rw [ht _ (by omega)]
  · split_ifs with h2
    · rw [ht _ h2]
    · rfl

end HalfEqs

end

namespace Vac
variable {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {z : Vac g η w ν} {x : E → ℝ}

/-- **Case (3) of Theorem 4.1**: a zero with a string of mass 0. -/
theorem exists_iso_half (hF : Forms .sp g η ν) (hX : z.X = diagonal fun i => (x i : ℂ))
    (hκ : z.kappa2 .sp = 0) (hw : Param E w ν) {i₀ : E} {a : Φ} (h : z.I i₀ a ≠ 0) (ha : ν a = 0)
    (hη : ‖η a a‖ = 1) : ∃ (p : ℕ) (_ : 0 < p) (h1 : 0 < w) (h2 : w < 1)
      (T : Matrix E (Fin (2 * p) ⊕ Fin (2 * p)) ℂ),
      z.Iso T (dbl (isHalf_half (a := a) ha hη (moment_halfT p h1 h2))) := by
  classical
  have : Nonempty E := ⟨i₀⟩
  have hw0 := hw.pos
  have h8 := hw.eight
  obtain ⟨hΦ, -, n, r, e, hr, he, hx, hcl⟩ := exists_chain_half hF hX hκ hw h ha
  have hx' : ∀ i, x (e i) = halfX w r i := hx
  have hirr := hw.irr
  have key : ∀ m n : ℤ, (m : ℝ) + n * w = 0 → m = 0 ∧ n = 0 := fun m n h =>
    eq_of_irrational hirr (a' := 0) (b' := 0) (by push_cast; linarith)
  -- the chain and its negative are disjoint
  have hneg : ∀ i j, x (e i) ≠ -x (e j) := fun i j hij => by
    rw [hx, hx] at hij
    have := key (1 + i + j - 2 * r) (2 * r - i - j) (by push_cast; linarith)
    omega
  have hR' : ∀ i, i ∉ Set.range e → ∃ l, x i = -x (e l) := fun i hi =>
    (hcl i).resolve_left hi
  have hg : ∀ i j, g i j ≠ 0 → (i ∈ Set.range e ↔ j ∉ Set.range e) := by
    intro i j hij
    have h1 := add_eq_zero hX hij
    by_cases hi : i ∈ Set.range e <;> by_cases hj : j ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hi
      obtain ⟨l', rfl⟩ := hj
      exact absurd (by linarith) (hneg l l')
    · exact iff_of_true hi hj
    · exact iff_of_false hi (not_not_intro hj)
    · obtain ⟨l, h2⟩ := hR' i hi
      obtain ⟨l', h3⟩ := hR' j hj
      exact absurd (by linarith) (hneg l l')
  have hB : ∀ i j, z.B i j ≠ 0 → (i ∈ Set.range e ↔ j ∈ Set.range e) := by
    intro i j hij
    have h1 := raisesB hX i j hij
    by_cases hi : i ∈ Set.range e <;> by_cases hj : j ∈ Set.range e
    · exact iff_of_true hi hj
    · obtain ⟨l, rfl⟩ := hi
      obtain ⟨l', h3⟩ := hR' j hj
      rw [h3, hx, hx] at h1
      have := key (l + l' - 2 * r) (1 + 2 * r - l - l') (by push_cast; linarith)
      omega
    · obtain ⟨l, h2⟩ := hR' i hi
      obtain ⟨l', rfl⟩ := hj
      rw [h2, hx, hx] at h1
      have := key (2 + l + l' - 2 * r) (2 * r - l - l' - 1) (by push_cast; linarith)
      omega
    · exact iff_of_false hi hj
  have hA' : ∀ i j, z.A i j ≠ 0 → j ∉ Set.range e := by
    rintro i j hij ⟨l, rfl⟩
    have h1 := raisesA hX _ _ hij
    rcases hcl i with ⟨l', rfl⟩ | ⟨l', h2⟩
    · rw [hx, hx] at h1
      have := key ((l' : ℤ) - l) ((l : ℤ) - l' - 1) (by push_cast; linarith)
      omega
    · rw [h2, hx, hx] at h1
      have := key (1 + l + l' - 2 * r) (2 * r - l - l' + 1) (by push_cast; linarith)
      omega
  have hI : ∀ i b, z.I i b ≠ 0 → i ∈ Set.range e := by
    intro i b hib
    have h1 := eig_of_string hX hib
    rw [hΦ b, ha] at h1
    rcases hcl i with h2 | ⟨l, h2⟩
    · exact h2
    · rw [h2, hx] at h1
      have := key (1 + l - r) (r - l) (by push_cast; linarith)
      omega
  let e' : ℕ → E := fun j => if hj : j < n then e ⟨j, hj⟩ else i₀
  have he' : ∀ i : Fin n, e' i = e i := fun i => by simp only [e', i.2, dite_true]
  obtain ⟨d, hd, hd0, hdj⟩ := exists_phases (fun j => z.B (e' (j + 1)) (e' j)) (z.I (e' r) a) r
  obtain ⟨α, hh, T, hT⟩ := exists_dbl_pick hF hX (d := fun i : Fin n => d i) he (fun i => hd i)
    hx' hg hB hA' hI
  let β : ℕ → ℝ := fun j => ‖z.B (e' (j + 1)) (e' j)‖
  have hb : (of fun i j : Fin n => star (d i) * z.B (e i) (e j) * d j) =
      shift n fun j => (β j : ℂ) := by
    ext i j
    simp only [of_apply, shift]
    split_ifs with hij
    · rw [← hdj j, ← hij, he', he']
    · rw [show z.B (e i) (e j) = 0 from ?_, mul_zero, zero_mul]
      by_contra h0
      have h1 := raisesB hX _ _ h0
      rw [hx, hx] at h1
      have h3 := key ((i : ℤ) - j - 1) ((j : ℤ) - i + 1) (by push_cast; linarith)
      omega
  have hι : (of fun (i : Fin n) b => star (d i) * z.I (e i) b) =
      rowAt n r a ((‖z.I (e' r) a‖ : ℝ) : ℂ) := by
    ext i b
    simp only [of_apply, rowAt]
    rw [hΦ b]
    split_ifs with hi
    · rw [← hd0, ← hi.1, he']
    · rw [show z.I (e i) a = 0 from ?_, mul_zero]
      by_contra h0
      have h1 := eig_of_string hX h0
      rw [ha, hx] at h1
      have h3 := key ((i : ℤ) - r) ((r : ℤ) - i) (by push_cast; linarith)
      exact hi ⟨by omega, rfl⟩
  have hc : 0 < ‖z.I (e' r) a‖ := by
    rw [norm_pos_iff]
    intro h0
    obtain ⟨l, hl⟩ := hI i₀ a h
    have h1 := congrFun₂ hι l a
    rw [h0, norm_zero, of_apply, hl] at h1
    have h2 : star (d l) * z.I i₀ a = 0 := by rw [h1]; simp [rowAt]
    refine h ((mul_eq_zero.1 h2).resolve_left fun h3 => ?_)
    have h4 := hd l
    rw [star_eq_zero.1 h3, norm_zero] at h4
    exact zero_ne_one h4
  revert hh hT
  rw [hb, hι]
  generalize ‖z.I (e' r) a‖ = c at hc
  intro hh hT
  obtain ⟨m, hαm, hm⟩ := hh.halfEqs (by linarith)
  obtain rfl := hm.card_eq hr hc hη hw0 (by linarith)
  have hr0 : 0 < r := by omega
  obtain ⟨t, ht, hβ, hct, hmt⟩ := hm.exists_torus hc hη hw0 (by linarith) hr0 fun j => norm_nonneg _
  have ht' : ∀ i < 2 * r, t i = halfT r w i := fun i hi => ht.eq_halfT hw0 (by linarith) hi
  refine ⟨r, hr0, hw0, by linarith, T, ?_⟩
  have e1 : (shift (2 * r) fun j => (β j : ℂ)) = shift (2 * r) (halfB (halfT r w)) := by
    ext i j
    simp only [shift, of_apply]
    split_ifs with hij
    · have := i.2
      rw [hβ j (by omega), halfB, halfB, ht' _ (by omega), ht' _ (by omega)]
    · rfl
  have e2 : α = grid (2 * r) (halfA r (η a a) (halfT r w)) := by
    rw [hαm]
    ext i j
    rw [grid, grid, of_apply, of_apply, hmt i i.2 j j.2, halfA, halfA, ht' _ i.2, ht' _ j.2]
  have e3 : (c : ℂ) = halfI r (halfT r w) := by rw [hct, halfI, halfI, ht' _ (by omega)]
  clear hαm hβ hct hm
  revert hh hT
  rw [e1, e2, e3]
  intro hh hT
  exact hT

end Vac
end Orientifold
end Counts
