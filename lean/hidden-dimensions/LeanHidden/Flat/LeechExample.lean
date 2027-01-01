/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Flat.Eight

/-!
# The Leech lattice

Context (true and complete): pure mathematics, geometry of numbers. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 3.3 and Theorem 3.4 in dimension `24`: an
even lattice of covolume `1` without vectors of square length `2` exists, so the hypotheses of these
theorems can be satisfied.

The lattice is given by one matrix, the generator matrix of J. H. Conway, N. J. A. Sloane, *Sphere
packings, lattices and groups*, Chapter 4, Section 11, without the factor `1 / √8`. Its Gram matrix,
divided by `8`, is integral with an even diagonal, and its determinant is `8¹²`. There is no vector
`x` of square length `16 = 8 · 2` in the span of the rows:

* if the coefficient of the last row is odd, then all `24` coordinates are odd, and `|x|² ≥ 24`;
* else `x = 2 y` with `|y|² = 4`, and `y mod 2` is a word of the binary Golay code. The words `≠ 0`
  have weight at least `8`. So `y = 2 z` with `|z|² = 1`, and the sum of the coordinates of `z` is
  odd. But the sum of the coordinates of `x` is divisible by `8`.

## Main statements

* `exists_isLeech`. Nothing is assumed.
-/

open Module MeasureTheory Matrix
open scoped RealInnerProductSpace

namespace FlatOrbifold

/-- The generator matrix of the Leech lattice, without the factor `1 / √8`. -/
def leechRow : Fin 24 → Fin 24 → ℤ :=
  ![![8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0],
    ![2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0],
    ![2, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0],
    ![0, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0],
    ![-3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- The inner products of the rows, divided by `8`. -/
def leechInner (i j : Fin 24) : ℤ := (∑ k, leechRow i k * leechRow j k) / 8

/-- The rows of the matrix, the first `23` divided by `2`. -/
def leechHalf (i j : Fin 24) : ℤ := if i = 23 then leechRow i j else leechRow i j / 2

/-- The rows of `leechHalf` modulo `2`, as binary numbers. The numbers `≠ 0` generate the binary
Golay code. -/
def golayMask : Fin 24 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0, 255, 0, 0, 0, 3855, 0, 13107, 21845, 39321, 0, 197525, 329017,
    592211, 1118494, 3355392, 5592320, 16777215]

/-- The number of the digits `1` among the first `24` binary digits. -/
def binaryWeight (w : ℕ) : ℕ := ((List.finRange 24).filter fun j : Fin 24 => w.testBit j).length

/-- All sums modulo `2` of `w` and words of the list `l` are zero or have weight at least `5`. -/
def checkWeight : List ℕ → ℕ → Bool
  | [], w => w == 0 || 5 ≤ binaryWeight w
  | m :: l, w => if m = 0 then checkWeight l w else checkWeight l w && checkWeight l (w ^^^ m)

/-! ### Facts checked by the kernel -/

theorem sum_leechRow_mul (i j : Fin 24) :
    ∑ k, leechRow i k * leechRow j k = 8 * leechInner i j := by
  revert i j
  decide +kernel

theorem even_leechInner (i : Fin 24) : Even (leechInner i i) := by
  revert i
  decide +kernel

theorem leechRow_lower : ∀ i j : Fin 24, j ≤ i ∨ leechRow i j = 0 := by decide +kernel

theorem prod_leechRow : ∏ i, leechRow i i = 8 ^ 12 := by decide +kernel

theorem dvd_leechRow_sub :
    ∀ i j : Fin 24, (2 : ℤ) ∣ leechRow i j - if i = 23 then 1 else 0 := by decide +kernel

theorem leechRow_eq_two_mul :
    ∀ i j : Fin 24, i = 23 ∨ leechRow i j = 2 * leechHalf i j := by decide +kernel

theorem dvd_sum_leechRow : ∀ i : Fin 24, i ≠ 23 → (8 : ℤ) ∣ ∑ j, leechRow i j := by
  decide +kernel

theorem sum_leechRow_last : ∑ j, leechRow 23 j = 20 := by decide +kernel

theorem leechHalf_mod_two : ∀ i j : Fin 24,
    leechHalf i j % 2 = if (golayMask i).testBit j then 1 else 0 := by decide +kernel

/-- A word of the Golay code of weight at most `4` is zero. -/
theorem checkWeight_golay : checkWeight ((List.finRange 24).map golayMask) 0 = true := by
  decide +kernel

/-! ### There is no vector of square length `16` -/

/-- The vector `y` modulo `2` is the word `w`. -/
def IsWord (y : Fin 24 → ℤ) (w : ℕ) : Prop := ∀ j : Fin 24, y j % 2 = if w.testBit j then 1 else 0

theorem isWord_add {y r : Fin 24 → ℤ} {w m : ℕ} (hy : IsWord y w) (hr : IsWord r m) (n : ℤ) :
    IsWord (fun j => y j + n * r j) w ∨ IsWord (fun j => y j + n * r j) (w ^^^ m) := by
  rcases Int.emod_two_eq_zero_or_one n with hn | hn
  · refine Or.inl fun j => ?_
    rw [← hy j, Int.add_emod, Int.mul_emod, hn, zero_mul, Int.zero_emod, add_zero, Int.emod_emod]
  · refine Or.inr fun j => ?_
    rw [Int.add_emod, Int.mul_emod, hn, hy j, hr j, Nat.testBit_xor]
    cases w.testBit j <;> cases m.testBit j <;> rfl

theorem exists_isWord (n : Fin 24 → ℤ) (l : List (Fin 24)) (y : Fin 24 → ℤ) (w : ℕ)
    (hy : IsWord y w) (h : checkWeight (l.map golayMask) w = true) :
    ∃ v, IsWord (fun j => y j + (l.map fun i => n i * leechHalf i j).sum) v ∧
      (v = 0 ∨ 5 ≤ binaryWeight v) := by
  induction l generalizing y w with
  | nil =>
    refine ⟨w, by simpa using hy, ?_⟩
    simpa [checkWeight] using h
  | cons i l ih =>
    have hi : IsWord (leechHalf i) (golayMask i) := leechHalf_mod_two i
    have h1 (v : ℕ) (hv : IsWord (fun j => y j + n i * leechHalf i j) v)
        (hc : checkWeight (l.map golayMask) v = true) :
        ∃ v, IsWord (fun j => y j + ((i :: l).map fun i => n i * leechHalf i j).sum) v ∧
          (v = 0 ∨ 5 ≤ binaryWeight v) := by
      obtain ⟨u, hu, hu'⟩ := ih _ v hv hc
      refine ⟨u, ?_, hu'⟩
      simpa only [List.map_cons, List.sum_cons, add_assoc] using hu
    rw [List.map_cons, checkWeight] at h
    by_cases h0 : golayMask i = 0
    · rw [ite_eq_left h0] at h
      rcases isWord_add hy hi (n i) with h2 | h2
      · exact h1 w h2 h
      · rw [h0, Nat.xor_zero] at h2
        exact h1 w h2 h
    · rw [ite_eq_right h0, Bool.and_eq_true] at h
      rcases isWord_add hy hi (n i) with h2 | h2
      · exact h1 w h2 h.1
      · exact h1 _ h2 h.2

/-- The weight of a vector modulo `2` is at most its square length. -/
theorem binaryWeight_le {y : Fin 24 → ℤ} {w : ℕ} (h : IsWord y w) :
    (binaryWeight w : ℤ) ≤ ∑ j, y j ^ 2 := by
  have h1 : (binaryWeight w : ℤ) = ∑ j : Fin 24, if w.testBit j then 1 else 0 := by
    rw [binaryWeight, ← List.countP_eq_length_filter, Fin.sum_univ_def]
    induction List.finRange 24 with
    | nil => simp
    | cons i l ih =>
      rw [List.countP_cons, List.map_cons, List.sum_cons, ← ih]
      cases w.testBit i <;> simp [add_comm]
  rw [h1]
  refine Finset.sum_le_sum fun j _ => ?_
  have h2 := h j
  split_ifs at h2 ⊢
  · have h3 : y j ≠ 0 := by rintro h4; rw [h4] at h2; simp at h2
    have := Int.one_le_abs h3
    nlinarith [sq_abs (y j)]
  · positivity

/-- **There is no vector of square length `16`** in the span of the rows. -/
theorem sum_sq_ne_sixteen (n : Fin 24 → ℤ) : ∑ j, (∑ i, n i * leechRow i j) ^ 2 ≠ 16 := by
  intro h
  rcases Int.even_or_odd (n 23) with ⟨k, hk⟩ | hodd
  · -- the vector is `2 y`
    let n' : Fin 24 → ℤ := fun i => if i = 23 then k else n i
    let y : Fin 24 → ℤ := fun j => ∑ i, n' i * leechHalf i j
    have hy (j : Fin 24) : ∑ i, n i * leechRow i j = 2 * y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases eq_or_ne i 23 with rfl | hi
      · simp only [n', leechHalf, ite_true, hk]
        ring
      · rw [(leechRow_eq_two_mul i j).resolve_left hi]
        simp only [n', ite_eq_right hi]
        ring
    have h1 : ∑ j, y j ^ 2 = 4 := by
      simp only [hy, mul_pow, ← Finset.mul_sum] at h
      linarith
    obtain ⟨v, hv, hv'⟩ := exists_isWord n' (List.finRange 24) 0 0 (fun j => by simp)
      checkWeight_golay
    have hv1 : IsWord y v := by
      simpa only [Pi.zero_apply, zero_add, ← Fin.sum_univ_def] using hv
    have h2 := binaryWeight_le hv1
    rw [h1] at h2
    have h3 : v = 0 := hv'.resolve_right (by omega)
    subst h3
    -- and `y = 2 z`
    have h4 (j : Fin 24) : ∃ z, y j = 2 * z := by
      have := hv1 j
      simp only [Nat.zero_testBit, Bool.false_eq_true, ite_false] at this
      exact Int.dvd_of_emod_eq_zero this
    choose z hz using h4
    have h5 : ∑ j, z j ^ 2 = 1 := by
      simp only [hz, mul_pow, ← Finset.mul_sum] at h1
      linarith
    have h6 : (8 : ℤ) ∣ ∑ j, ∑ i, n i * leechRow i j := by
      rw [Finset.sum_comm]
      refine Finset.dvd_sum fun i _ => ?_
      rw [← Finset.mul_sum]
      rcases eq_or_ne i 23 with rfl | hi
      · rw [sum_leechRow_last, hk]
        exact ⟨5 * k, by ring⟩
      · exact (dvd_sum_leechRow i hi).mul_left _
    have h7 : ∑ j, ∑ i, n i * leechRow i j = 4 * ∑ j, z j := by
      simp only [hy, hz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h7] at h6
    have h8 : (2 : ℤ) ∣ ∑ j, (z j ^ 2 - z j) := by
      refine Finset.dvd_sum fun j _ => ?_
      have := Int.even_mul_pred_self (z j)
      rw [show z j ^ 2 - z j = z j * (z j - 1) by ring]
      exact this.two_dvd
    rw [Finset.sum_sub_distrib, h5] at h8
    omega
  · -- all coordinates are odd
    have h1 (j : Fin 24) : 1 ≤ (∑ i, n i * leechRow i j) ^ 2 := by
      have h2 : (2 : ℤ) ∣ ∑ i, n i * (leechRow i j - if i = 23 then 1 else 0) :=
        Finset.dvd_sum fun i _ => (dvd_leechRow_sub i j).mul_left _
      have h3 : ∑ i, n i * (leechRow i j - if i = 23 then 1 else 0) =
          ∑ i, n i * leechRow i j - n 23 := by
        simp [mul_sub, Finset.sum_sub_distrib]
      rw [h3] at h2
      have h4 : ∑ i, n i * leechRow i j ≠ 0 := by
        intro h5
        rw [h5] at h2
        obtain ⟨m, hm⟩ := hodd
        omega
      have := Int.one_le_abs h4
      nlinarith [sq_abs (∑ i, n i * leechRow i j)]
    have h2 : ∑ _j : Fin 24, (1 : ℤ) ≤ ∑ j, (∑ i, n i * leechRow i j) ^ 2 :=
      Finset.sum_le_sum fun j _ => h1 j
    rw [h] at h2
    simp at h2

/-! ### The lattice -/

/-- The generator matrix. -/
def leechMatrix : Matrix (Fin 24) (Fin 24) ℤ := Matrix.of leechRow

/-- The Gram matrix of the Leech lattice. -/
def leechGram : Matrix (Fin 24) (Fin 24) ℤ := Matrix.of leechInner

theorem det_leechMatrix : leechMatrix.det = 8 ^ 12 := by
  have h : leechMatrix.IsLowerTriangular := fun i j h =>
    (leechRow_lower i j).resolve_left (not_le.2 h)
  rw [Matrix.det_of_isLowerTriangular leechMatrix h]
  exact prod_leechRow

theorem leechMatrix_mul : leechMatrix * leechMatrixᵀ = (8 : ℤ) • leechGram := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  exact sum_leechRow_mul i j

theorem det_leechGram : leechGram.det = 1 := by
  have h := congrArg Matrix.det leechMatrix_mul
  rw [Matrix.det_mul, Matrix.det_transpose, det_leechMatrix, Matrix.det_smul, Fintype.card_fin]
    at h
  linarith

/-- The square length of the vector with the coordinates `n`. -/
theorem eight_mul_sum_leechGram (n : Fin 24 → ℤ) :
    8 * ∑ i, ∑ j, n i * (n j * leechInner i j) = ∑ k, (∑ i, n i * leechRow i k) ^ 2 := by
  have h1 (k : Fin 24) : (∑ i, n i * leechRow i k) ^ 2 =
      ∑ i, ∑ j, n i * (n j * (leechRow i k * leechRow j k)) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h1]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_leechRow_mul]
  ring

theorem posDef_leechGram : leechGram.PosDef := by
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x hx => ?_⟩
  · change leechInner j i = leechInner i j
    simp only [leechInner, mul_comm]
  · have h1 : (x.sum fun i xi => x.sum fun j xj => star xi * leechGram i j * xj) =
        ∑ i, ∑ j, x i * (x j * leechInner i j) := by
      rw [Finsupp.sum_fintype _ _ fun i => by simp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_fintype _ _ fun i => by simp]
      refine Finset.sum_congr rfl fun j _ => ?_
      change x i * leechInner i j * x j = _
      ring
    rw [h1]
    have h2 := eight_mul_sum_leechGram x
    have h3 : 0 ≤ ∑ k, (∑ i, x i * leechRow i k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h4 : ∑ k, (∑ i, x i * leechRow i k) ^ 2 ≠ 0 := by
      intro h
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h
      have h6 : (x : Fin 24 → ℤ) ᵥ* leechMatrix = 0 := by
        ext k
        exact pow_eq_zero_iff two_ne_zero |>.1 (h5 k (Finset.mem_univ k))
      exact hx (DFunLike.coe_injective
        (Matrix.eq_zero_of_vecMul_eq_zero (by rw [det_leechMatrix]; norm_num) h6))
    omega

/-- **The Leech lattice exists.** -/
theorem exists_isLeech : ∃ L, IsLeech L := by
  obtain ⟨L, h1, h2, h3⟩ := exists_hasGramMatrix posDef_leechGram
  refine ⟨L, ⟨h1, h2⟩, h3.isEvenLattice even_leechInner, ?_, fun v hv h => ?_⟩
  · have h4 := h3.covolume_sq
    rw [det_leechGram, Int.cast_one] at h4
    exact (pow_eq_one_iff_of_nonneg (ZLattice.covolume_pos L volume).le two_ne_zero).1 h4
  · obtain ⟨b, hb⟩ := h3
    let n : Fin 24 → ℤ := b.repr ⟨v, hv⟩
    have h4 : v = ∑ i, (n i : ℝ) • (b i : EuclideanSpace ℝ (Fin 24)) := by
      calc v = ((∑ i, b.repr ⟨v, hv⟩ i • b i : L) : EuclideanSpace ℝ (Fin 24)) := by
            rw [b.sum_repr]
        _ = _ := by simp only [Submodule.coe_sum, Submodule.coe_smul, Int.cast_smul_eq_zsmul, n]
    have h5 : ‖v‖ ^ 2 = ((∑ i, ∑ j, n i * (n j * leechInner i j) : ℤ) : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, h4, sum_inner]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right, hb]
      rfl
    rw [h] at h5
    have h6 : ∑ i, ∑ j, n i * (n j * leechInner i j) = 2 := by exact_mod_cast h5.symm
    refine sum_sq_ne_sixteen n ?_
    rw [← eight_mul_sum_leechGram, h6]
    norm_num

end FlatOrbifold
