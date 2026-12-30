import LeanCounts.Orientifold.Rigid
/-! # The solutions with strings are rigid

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 4, the cases (2) and (3): "The
stabilisers are trivial", "`H¹(C₀) = 0`".

* `string_stab`, `half_stab`: the stabilizers are trivial.
* `nondegenerate_string`, `nondegenerate_half`: `H¹(C₀) = 0`. -/

open Matrix Counts.Vac

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]

section
variable {K : Kind} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ}

theorem eq_zero_of_irrational (hw : Irrational w) {a b : ℤ} (h : (a : ℝ) + b * w = 0) :
    a = 0 ∧ b = 0 :=
  eq_of_irrational hw (a' := 0) (b' := 0) (by push_cast; linarith)

/-- The automorphism group of a solution with a chain and a string is trivial. -/
theorem dbl_stab {n : ℕ} {y : Fin n → ℝ} {b α : Matrix (Fin n) (Fin n) ℂ} {ι : Matrix (Fin n) Φ ℂ}
    (h : IsHalf K η w ν y b α ι) (hy : Function.Injective y) (hy' : ∀ i j, y i ≠ -y j)
    (hb : ∀ i j : Fin n, (i : ℕ) = j + 1 → b i j ≠ 0) {i₀ : Fin n} {a : Φ} (hι : ι i₀ a ≠ 0)
    {U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} (hU : (dbl h).Iso U (dbl h)) : U = 1 := by
  obtain ⟨u, rfl, -, hB, hI, hg⟩ := hU.exists_diagonal (dbl_X h) (by
    rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
    · rw [hy hij]
    · exact absurd hij (hy' i j)
    · exact absurd hij.symm (hy' j i)
    · rw [hy (neg_injective hij)])
  have h0 : ∀ (m : ℕ) (hm : m < n), u (Sum.inl ⟨m, hm⟩) = u (Sum.inl ⟨0, by omega⟩) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [← ih (by omega)]
      exact hB (Sum.inl ⟨m + 1, hm⟩) (Sum.inl ⟨m, by omega⟩) (hb _ _ rfl)
  have h1 : ∀ i, u (Sum.inl i) = 1 := fun i => by
    rw [h0 i i.2, ← h0 i₀ i₀.2]; exact hI (Sum.inl i₀) a hι
  have h2 : ∀ i, u (Sum.inr i) = 1 := fun i => by
    have := hg (Sum.inr i) (Sum.inl i) (by simp [hypForm])
    rwa [h1, mul_one] at this
  rw [← diagonal_one]
  congr 1; ext (i | i)
  · exact h1 i
  · exact h2 i

/-! ### A string of mass `ν ≠ 0` -/

section
variable {n : ℕ} (hn : 1 ≤ n) {a : Φ} (h1 : -(1 / 2) < ν a) (h2 : w < 1) (hη : η a a = 0)
  (hw0 : 0 < w)
include hn h1 h2 hη

theorem string_ne_zero :
    firstRow n (fun b => (oneString n w ν a b : ℂ)) ⟨0, hn⟩ a ≠ 0 := by
  rw [firstRow, of_apply, ite_eq_left rfl, oneString, Pi.single_eq_same]
  exact Complex.ofReal_ne_zero.2
    (Real.sqrt_pos.2 (tail_nonneg_of_pos (by linarith) h2 (by omega))).ne'

theorem shift_ne_zero (i j : Fin n) (hij : (i : ℕ) = j + 1) :
    shift n (fun j => ((√(tail n (1 / 2 + ν a) (1 - w) (j + 1)) : ℝ) : ℂ)) i j ≠ 0 := by
  rw [shift, of_apply, ite_eq_left hij]
  exact Complex.ofReal_ne_zero.2
    (Real.sqrt_pos.2 (tail_nonneg_of_pos (by linarith) h2 (hij ▸ i.2))).ne'

theorem string_stab {U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hU : (dbl (isHalf_string (K := K) hn a h1 h2 hη)).Iso U
      (dbl (isHalf_string (K := K) hn a h1 h2 hη))) :
    U = 1 := by
  have hpos : ∀ i : Fin n, 0 < chainX w (1 / 2 + ν a) i := fun i => by
    have h3 : (0 : ℝ) ≤ (i : ℕ) * (1 - w) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [chainX]; linarith
  refine dbl_stab _ (fun i j hij => ?_) (fun i j hij => ?_) (shift_ne_zero hn h1 h2 hη)
    (string_ne_zero hn h1 h2 hη) hU
  · simp only [chainX] at hij
    have h3 : ((i : ℕ) : ℝ) = (j : ℕ) := mul_right_cancel₀ (by linarith : (1 - w) ≠ 0) (by linarith)
    exact Fin.ext (by exact_mod_cast h3)
  · have := hpos i; have := hpos j; linarith

include hw0 in
theorem nondegenerate_string (hirr : Irrational w) (hw3 : 2 * w < 1) (hm : ∀ b, 2 * |ν b| < w)
    (hinj : Function.Injective ν) (hc : ∀ p q : ℤ, 2 * ν a ≠ p + q * w) :
    (dbl (isHalf_string (K := K) hn a h1 h2 hη)).Nondegenerate := by
  have hb : ∀ b, -(w / 2) < ν b ∧ ν b < w / 2 := fun b => abs_lt.1 (by linarith [hm b])
  have hi0 : ∀ i : ℕ, 0 ≤ (i : ℝ) * (1 - w) := fun i =>
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hsum : ∀ i j : Fin n, chainX w (1 / 2 + ν a) i + chainX w (1 / 2 + ν a) j ≠ w :=
    fun i j hij => hc (-1 - i - j) (1 + i + j) (by
      rw [chainX, chainX] at hij; push_cast; linarith)
  refine nondegenerate_dbl _ (fun i j hij => ?_) (fun i j hij => ?_) (fun i j hij => ?_)
    (fun i j hij => ?_) (fun i f hij => ?_) fun a' b' i' ha' _ hb' hi' _ => ?_
  · exact hc (-i - j) (i + j - 1) (by rw [chainX, chainX] at hij; push_cast; linarith)
  · exact hc (-2 - i - j) (1 + i + j) (by rw [chainX, chainX] at hij; push_cast; linarith)
  · exact hc (-1 - i - j) (i + j - 1) (by rw [chainX, chainX] at hij; push_cast; linarith)
  · rw [chainX, chainX] at hij
    have := eq_zero_of_irrational hirr (a := (i : ℤ) - j) (b := (j : ℤ) - i - 1)
      (by push_cast; linarith)
    omega
  · rw [chainX] at hij
    have := hi0 i; have := hb a; have := hb f
    linarith
  · let β : ℕ → ℂ := fun j => ((√(tail n (1 / 2 + ν a) (1 - w) (j + 1)) : ℝ) : ℂ)
    let v : ℂ := (√(tail n (1 / 2 + ν a) (1 - w) 0) : ℝ)
    let c : ℕ → ℂ := fun j => if h : j + 1 < n then b' ⟨j + 1, h⟩ ⟨j, by omega⟩ else 0
    let ζ : ℕ → ℂ := fun m => i' ⟨0, hn⟩ a / v + ∑ j ∈ Finset.range m, c j / β j
    have hv : v ≠ 0 := by
      have := string_ne_zero hn h1 h2 hη
      rwa [firstRow, of_apply, ite_eq_left rfl, oneString, Pi.single_eq_same] at this
    refine ⟨fun i => ζ i, fun i j => ?_, fun i j => ?_, fun i f => ?_⟩
    · rw [Matrix.zero_apply, mul_zero]
      by_contra h0; exact hsum i j (ha' i j h0)
    · by_cases hij : (i : ℕ) = j + 1
      · have h3 := shift_ne_zero hn h1 h2 hη i j hij
        have h4 : (j : ℕ) + 1 < n := hij ▸ i.2
        have h5 : c j = b' i j := by
          simp only [c, h4, dite_true]; congr 1; exact Fin.ext hij.symm
        rw [shift, of_apply, ite_eq_left hij] at h3 ⊢
        simp only [hij, ζ, Finset.sum_range_succ, h5]
        change b' i j = (_ + (_ + b' i j / β j) - _) * β j
        have h6 : β j ≠ 0 := h3
        field_simp; ring
      · rw [shift, of_apply, ite_eq_right hij, mul_zero]
        by_contra h0
        have h3 := hb' i j h0
        rw [chainX, chainX] at h3
        have := eq_zero_of_irrational hirr (a := (i : ℤ) - j - 1) (b := (j : ℤ) - i + 1)
          (by push_cast; linarith)
        omega
    · by_cases hif : (i : ℕ) = 0 ∧ f = a
      · obtain ⟨hi, rfl⟩ := hif
        obtain rfl : i = ⟨0, hn⟩ := Fin.ext hi
        rw [firstRow, of_apply, ite_eq_left rfl, oneString, Pi.single_eq_same]
        change _ = _ * v
        simp only [ζ, Finset.sum_range_zero, add_zero]
        rw [div_mul_cancel₀ _ hv]
      · have h3 : firstRow n (fun b => (oneString n w ν a b : ℂ)) i f = 0 := by
          rw [firstRow, of_apply]
          split_ifs with hi
          · rw [oneString, Pi.single_eq_of_ne fun h => hif ⟨hi, h⟩]; simp
          · rfl
        rw [h3, mul_zero]
        by_contra h0
        have h4 := hi' i f h0
        rw [chainX] at h4
        have h5 := hb a; have h6 := hb f
        have hi : (i : ℕ) = 0 := by
          by_contra hi
          have h7 : (1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
          nlinarith
        rw [hi] at h4
        exact hif ⟨hi, hinj (by push_cast at h4; linarith)⟩

end

/-! ### A string of mass 0 -/

section
variable {p : ℕ} (hp : 0 < p) {a : Φ} (hν : ν a = 0) (hη : ‖η a a‖ = 1) {t : ℕ → ℝ}
  (ht : Moment p w t) (hirr : Irrational w)
include hp hirr

theorem halfB_ne_zero (t : ℕ → ℝ) (i : ℕ) : halfB t i ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'

omit hp in
theorem halfX_add_ne (i j : Fin (2 * p)) (m n : ℤ) (h : m + n ≠ 1) :
    halfX w p i + halfX w p j ≠ m + n * w := fun hij => by
  rw [halfX, halfX] at hij
  have := eq_zero_of_irrational hirr (a := 1 + i + j - 2 * p - m) (b := 2 * p - i - j - n)
    (by push_cast; linarith)
  omega

theorem half_stab {U : Matrix (Fin (2 * p) ⊕ Fin (2 * p)) (Fin (2 * p) ⊕ Fin (2 * p)) ℂ}
    (hU : (dbl (isHalf_half (a := a) hν hη ht)).Iso U (dbl (isHalf_half (a := a) hν hη ht))) :
    U = 1 := by
  refine dbl_stab _ (fun i j hij => ?_) (fun i j hij => ?_) (fun i j hij => ?_)
    (i₀ := ⟨p, by omega⟩) (a := a) ?_ hU
  · simp only [halfX] at hij
    have := eq_zero_of_irrational hirr (a := (i : ℤ) - j) (b := (j : ℤ) - i)
      (by push_cast; linarith)
    exact Fin.ext (by omega)
  · exact halfX_add_ne hirr i j 0 0 (by omega) (by push_cast; linarith)
  · rw [shift, of_apply, ite_eq_left hij]; exact halfB_ne_zero hp hirr t _
  · rw [rowAt, of_apply, ite_eq_left ⟨rfl, rfl⟩, halfI]
    exact Complex.ofReal_ne_zero.2 (mul_pos (Real.sqrt_pos.2 two_pos) (Real.exp_pos _)).ne'

theorem nondegenerate_half (hΦ : ∀ b, b = a) :
    (dbl (isHalf_half (a := a) hν hη ht)).Nondegenerate := by
  refine nondegenerate_dbl _ (fun i j hij => ?_) (fun i j hij => ?_) (fun i j hij => ?_)
    (fun i j hij => ?_) (fun i f hij => ?_) fun a' b' i' ha' hat hb' hi' hc => ?_
  · exact halfX_add_ne hirr i j 1 (-1) (by omega) (by push_cast; linarith)
  · exact halfX_add_ne hirr i j (-1) 1 (by omega) (by push_cast; linarith)
  · exact halfX_add_ne hirr i j 0 (-1) (by omega) (by push_cast; linarith)
  · rw [halfX, halfX] at hij
    have := eq_zero_of_irrational hirr (a := (i : ℤ) - j) (b := (j : ℤ) - i - 1)
      (by push_cast; linarith)
    omega
  · rw [halfX, hΦ f, hν] at hij
    have := eq_zero_of_irrational hirr (a := 1 + (i : ℤ) - p) (b := (p : ℤ) - i)
      (by push_cast; linarith)
    omega
  · have hp' : p < 2 * p := by omega
    let v : ℂ := halfI p t
    let c : ℕ → ℂ := fun j => if h : j + 1 < 2 * p then b' ⟨j + 1, h⟩ ⟨j, by omega⟩ else 0
    let S : ℕ → ℂ := fun m => ∑ j ∈ Finset.range m, c j / halfB t j
    let ζ : ℕ → ℂ := fun m => i' ⟨p, hp'⟩ a / v + S m - S p
    have hv : v ≠ 0 := Complex.ofReal_ne_zero.2
      (mul_pos (Real.sqrt_pos.2 two_pos) (Real.exp_pos _)).ne'
    have hB : ∀ i j : Fin (2 * p), b' i j = (ζ i - ζ j) * shift (2 * p) (halfB t) i j := by
      intro i j
      by_cases hij : (i : ℕ) = j + 1
      · have h4 : (j : ℕ) + 1 < 2 * p := hij ▸ i.2
        have h5 : c j = b' i j := by
          simp only [c, h4, dite_true]; congr 1; exact Fin.ext hij.symm
        have h6 := halfB_ne_zero hp hirr t j
        rw [shift, of_apply, ite_eq_left hij]
        simp only [hij, ζ, S, Finset.sum_range_succ, h5]
        field_simp; ring
      · rw [shift, of_apply, ite_eq_right hij, mul_zero]
        by_contra h0
        have h3 := hb' i j h0
        rw [halfX, halfX] at h3
        have := eq_zero_of_irrational hirr (a := (i : ℤ) - j - 1) (b := (j : ℤ) - i + 1)
          (by push_cast; linarith)
        omega
    have hI : ∀ i f, i' i f = ζ i * rowAt (2 * p) p a (halfI p t) i f := by
      intro i f
      obtain rfl := hΦ f
      by_cases hi : (i : ℕ) = p
      · obtain rfl : i = ⟨p, hp'⟩ := Fin.ext hi
        rw [rowAt, of_apply, ite_eq_left ⟨rfl, rfl⟩]
        change _ = _ * v
        simp only [ζ]
        rw [add_sub_cancel_right, div_mul_cancel₀ _ hv]
      · rw [rowAt, of_apply, ite_eq_right fun h => hi h.1, mul_zero]
        by_contra h0
        have h4 := hi' i f h0
        rw [halfX, hν] at h4
        have := eq_zero_of_irrational hirr (a := (i : ℤ) - p) (b := (p : ℤ) - i)
          (by push_cast; linarith)
        omega
    refine ⟨fun i => ζ i, ?_, hB, hI⟩
    -- the rest of `a'` satisfies the homogeneous equation
    set β := shift (2 * p) (halfB t) with hβ
    set α := grid (2 * p) (halfA p (η a a) t) with hα
    set ι := rowAt (Φ := Φ) (2 * p) p a (halfI p t) with hι
    let D : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ := diagonal fun i => ζ i
    have hDt : Dᵀ = D := diagonal_transpose _
    have eB : b' = D * β - β * D := by
      ext i j; rw [hB, Matrix.sub_apply, diagonal_mul, mul_diagonal]; ring
    have eI : i' = D * ι := by ext i f; rw [hI, diagonal_mul]
    have hsol := (isHalf_half (a := a) hν hη ht).complexEq
    rw [← hβ, ← hα, ← hι] at hsol
    let r : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ := a' - (D * α + α * D)
    have hr : r * βᵀ = β * r := by
      rw [eB, eI, transpose_sub, transpose_mul, transpose_mul, transpose_mul, hDt] at hc
      have h1 := congrArg (fun M => D * M + M * D) hsol
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Kind.sign, Int.cast_neg, Int.cast_one,
        neg_smul, one_smul] at h1 hc
      rw [← sub_eq_zero, ← sub_zero (0 : Matrix _ _ ℂ)]
      nth_rewrite 1 [← hc]
      rw [← h1]
      have e1 : D * ι * η * ιᵀ = D * (ι * η * ιᵀ) := by simp only [Matrix.mul_assoc]
      have e2 : ι * η * (ιᵀ * D) = ι * η * ιᵀ * D := (Matrix.mul_assoc _ _ _).symm
      rw [e1, e2]
      generalize ι * η * ιᵀ = Q
      simp only [r]
      noncomm_ring
    have hrt : rᵀ = -r := by
      have h1 := (isHalf_half (a := a) hν hη ht).α_tr
      rw [← hα] at h1
      simp only [Kind.sign, Int.cast_neg, Int.cast_one, neg_smul, one_smul] at h1 hat
      simp only [r]
      rw [transpose_sub, transpose_add, transpose_mul, transpose_mul, hDt, h1, hat]
      noncomm_ring
    have hrs : ∀ i j : Fin (2 * p), r i j ≠ 0 → (i : ℕ) + j + 1 = 2 * p := by
      intro i j h0
      by_contra hij
      apply h0
      have h1 : a' i j = 0 := by
        by_contra h2
        have h3 := ha' i j h2
        rw [halfX, halfX] at h3
        have := eq_zero_of_irrational hirr (a := 1 + i + j - 2 * p) (b := 2 * p - i - j - 1)
          (by push_cast; linarith)
        omega
      have h2 : α i j = 0 := by rw [hα, grid, of_apply, halfA, ite_eq_right hij]
      change a' i j - (D * α + α * D) i j = 0
      rw [Matrix.add_apply, diagonal_mul, mul_diagonal, h1, h2]; ring
    let m : ℕ → ℕ → ℂ := fun i j => if h : i < 2 * p ∧ j < 2 * p then r ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
    have hm : ∀ i j (hi : i < 2 * p) (hj : j < 2 * p), m i j = r ⟨i, hi⟩ ⟨j, hj⟩ :=
      fun i j hi hj => dite_eq_left_of_eq_true (eq_true ⟨hi, hj⟩)
    have hrm : r = grid (2 * p) m := by ext i j; exact (hm i j i.2 j.2).symm
    have hanti : ∀ i j, i < 2 * p → j < 2 * p → m j i = -m i j := fun i j hi hj => by
      rw [hm _ _ hj hi, hm _ _ hi hj]; exact congrFun₂ hrt ⟨i, hi⟩ ⟨j, hj⟩
    have hstep : ∀ i j, 0 < i → 0 < j → i < 2 * p → j < 2 * p →
        m i (j - 1) * halfB t (j - 1) = halfB t (i - 1) * m (i - 1) j := fun i j hi hj hi' hj' => by
      have h1 := congrFun₂ hr ⟨i, hi'⟩ ⟨j, hj'⟩
      rwa [hrm, hβ, grid_mul_shift, shift_mul_grid, ite_eq_right hj.ne', ite_eq_right hi.ne'] at h1
    have hup : ∀ i, p ≤ i → i < 2 * p → m i (2 * p - 1 - i) = 0 := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        intro _
        have h1 := hstep p p hp hp hp' hp'
        rw [hanti p (p - 1) hp' (by omega)] at h1
        rw [show 2 * p - 1 - p = p - 1 by omega]
        have h2 : m p (p - 1) * (2 * halfB t (p - 1)) = 0 := by linear_combination h1
        exact (mul_eq_zero.1 h2).resolve_right (mul_ne_zero two_ne_zero (halfB_ne_zero hp hirr t _))
      | succ i hi ih =>
        intro hi'
        have h1 := hstep (i + 1) (2 * p - 1 - i) (by omega) (by omega) hi' (by omega)
        rw [Nat.add_sub_cancel, ih (by omega), mul_zero] at h1
        rw [show 2 * p - 1 - (i + 1) = 2 * p - 1 - i - 1 by omega]
        exact (mul_eq_zero.1 h1).resolve_right (halfB_ne_zero hp hirr t _)
    have hr0 : ∀ i j : Fin (2 * p), r i j = 0 := by
      intro i j
      by_contra h0
      have h1 := hrs i j h0
      have h2 := hm i j i.2 j.2
      rcases lt_or_ge (i : ℕ) p with hi | hi
      · have h3 := hup j (by omega) j.2
        rw [show 2 * p - 1 - (j : ℕ) = i by omega, hanti i j i.2 j.2, neg_eq_zero, h2] at h3
        exact h0 h3
      · have h3 := hup i hi i.2
        rw [show 2 * p - 1 - (i : ℕ) = j by omega, h2] at h3
        exact h0 h3
    intro i j
    have h1 : a' i j - (D * α + α * D) i j = 0 := hr0 i j
    rw [Matrix.add_apply, diagonal_mul, mul_diagonal] at h1
    linear_combination h1

end

end

end Orientifold
end Counts
