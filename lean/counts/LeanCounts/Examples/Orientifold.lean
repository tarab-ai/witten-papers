import LeanCounts.Examples.Index
import LeanCounts.Orientifold.Index
/-! # Examples for the index of the orientifold models

Context: pure mathematics (matrices, counting). Nothing here concerns cryptography or security.

The parameters are `w = √2/100` and the masses `1/1000`, `√3/1000`.

* `generic₀`, `generic₁`, `generic₂`: they satisfy `Generic` for no mass, one mass and two masses,
  for all matrices of size at most 16.
* `ex_sp₀`, …, `ex_sp₅`: Theorem 4.1 for `Sp(k)` with `M = 0, 1, 2, 3, 4, 5`.
* `ex_o₀`, `ex_o₁`, `ex_o₂`: Theorem 4.1 for `O(k)` with `N = 0, 1, 2`.
* `ex_nondegenerate`: for `Sp(2)` and `M = 1` there is a zero with `ϰ = 0`, and it is
  nondegenerate. -/

namespace Counts.Orientifold.Examples

open Matrix
open Counts.Examples (sqrt_two_bounds irrational_w)

/-- `1`, `√2` and `√3` are linearly independent over the rational numbers. -/
theorem sqrt_three_coeff {p q r : ℤ} (h : (p : ℝ) + q * √2 + r * √3 = 0) : r = 0 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h6 : Irrational (√2 * √3) := by
    rw [← Real.sqrt_mul (by norm_num), show (2 * 3 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
      irrational_sqrt_natCast_iff]
    rintro ⟨n, hn⟩
    have h4 : n < 3 := by nlinarith
    interval_cases n <;> omega
  have hi3 : Irrational √3 := by
    have := Nat.prime_three.irrational_sqrt
    exact_mod_cast this
  have h5 : (p : ℝ) * p + 2 * q * q - 3 * r * r + (2 * p * q) * √2 = 0 := by
    have h7 : (p + q * √2) * (p + q * √2) = r * √3 * (r * √3) := by
      rw [show (p : ℝ) + q * √2 = -(r * √3) by linarith]; ring
    linear_combination h7 - (q : ℝ) * q * h2 + (r : ℝ) * r * h3
  have h8 := Counts.Vac.eq_of_irrational irrational_sqrt_two
    (a := p * p + 2 * q * q - 3 * r * r) (b := 2 * p * q) (a' := 0) (b' := 0)
    (by push_cast; linarith)
  rcases mul_eq_zero.1 (show p * q = 0 by have := h8.2; linarith) with rfl | rfl
  · refine (Counts.Vac.eq_of_irrational h6 (a := 2 * q) (b := r) (a' := 0) (b' := 0) ?_).2
    push_cast at h ⊢
    linear_combination √2 * h - (q : ℝ) * h2
  · refine (Counts.Vac.eq_of_irrational hi3 (a := p) (b := r) (a' := 0) (b' := 0) ?_).2
    push_cast at h ⊢
    linear_combination h

theorem small {d : ℕ} (hd : d ≤ 16) : (4 * (d : ℝ) + 4) * (√2 / 100) < 1 := by
  have h1 := sqrt_two_bounds
  have h2 : (d : ℝ) ≤ 16 := by exact_mod_cast hd
  have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h4 : (4 * (d : ℝ) + 4) * √2 ≤ 68 * √2 :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg 2)
  linarith [show √2 < 1.45 from (Real.sqrt_lt' (by norm_num)).2 (by norm_num)]

theorem generic₀ {d : ℕ} (hd : d ≤ 16) : Generic d 0 (√2 / 100) Fin.elim0 where
  pos := by positivity
  small := small hd
  irr := by exact_mod_cast irrational_w 100 (by norm_num)
  mpos f := f.elim0
  msmall f := f.elim0
  gen f := f.elim0
  gen' f := f.elim0

theorem double_ne (a b : ℤ) : (1 / 1000 + 1 / 1000 : ℝ) ≠ a + b * (√2 / 100) := fun h => by
  have :=
    (Counts.Vac.eq_of_irrational irrational_sqrt_two (a := 1000 * a - 2) (b := 10 * b) (a' := 0)
    (b' := 0) (by push_cast; linarith)).1
  omega

theorem generic₁ {d : ℕ} (hd : d ≤ 16) : Generic d 1 (√2 / 100) (fun _ => 1 / 1000) where
  pos := by positivity
  small := small hd
  irr := by exact_mod_cast irrational_w 100 (by norm_num)
  mpos _ := by norm_num
  msmall _ := by have := sqrt_two_bounds; linarith
  gen f g h := absurd (Subsingleton.elim f g) h
  gen' _ _ := double_ne

theorem generic₂ {d : ℕ} (hd : d ≤ 16) :
    Generic d 2 (√2 / 100) ![1 / 1000, √3 / 1000] where
  pos := by positivity
  small := small hd
  irr := by exact_mod_cast irrational_w 100 (by norm_num)
  mpos f := by fin_cases f <;> simp
  msmall f := by
    have h1 := sqrt_two_bounds
    have h2 : √3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    fin_cases f <;> simp <;> linarith
  gen f g h a b h1 := by
    fin_cases f <;> fin_cases g <;> simp at h h1
    · have := sqrt_three_coeff (p := 1000 * a - 1) (q := 10 * b) (r := 1) (by push_cast; linarith)
      omega
    · have := sqrt_three_coeff (p := 1000 * a + 1) (q := 10 * b) (r := -1) (by push_cast; linarith)
      omega
  gen' f g a b h1 := by
    fin_cases f <;> fin_cases g <;> simp at h1
    · exact double_ne a b (by linarith)
    · have := sqrt_three_coeff (p := 1000 * a - 1) (q := 10 * b) (r := -1) (by push_cast; linarith)
      omega
    · have := sqrt_three_coeff (p := 1000 * a - 1) (q := 10 * b) (r := -1) (by push_cast; linarith)
      omega
    · have := sqrt_three_coeff (p := 1000 * a) (q := 10 * b) (r := -2) (by push_cast; linarith)
      omega

/-- `Sp(2)` without flavours -/
theorem ex_sp₀ : index .sp (J (Fin 2) ℂ) (etaSp 0 0) (√2 / 100) (nuSp 0 Fin.elim0)
    (fun _ => 1) = 1 := index_Sp (by norm_num) (by norm_num) (generic₀ (by norm_num))

/-- one half-hypermultiplet: one state for `Sp(2)`, none for `Sp(3)` -/
theorem ex_sp₁ : index .sp (J (Fin 2) ℂ) (etaSp 0 1) (√2 / 100) (nuSp 1 Fin.elim0)
      (fun _ => 1) = 1 ∧
    index .sp (J (Fin 3) ℂ) (etaSp 0 1) (√2 / 100) (nuSp 1 Fin.elim0) (fun _ => 1) = 0 :=
  ⟨(index_Sp (by norm_num) le_rfl (generic₀ (by norm_num))).trans (by decide),
    (index_Sp (by norm_num) le_rfl (generic₀ (by norm_num))).trans (by decide)⟩

/-- `M = 2`: two states -/
theorem ex_sp₂ : index .sp (J (Fin 3) ℂ) (etaSp 1 0) (√2 / 100) (nuSp 0 fun _ => 1 / 1000)
    (fun _ => 1) = 2 := index_Sp (by norm_num) (by norm_num) (generic₁ (by norm_num))

theorem ex_sp₃ : index .sp (J (Fin 3) ℂ) (etaSp 1 1) (√2 / 100) (nuSp 1 fun _ => 1 / 1000)
    (fun _ => 1) = 1 := index_Sp (by norm_num) le_rfl (generic₁ (by norm_num))

theorem ex_sp₄ : index .sp (J (Fin 1) ℂ) (etaSp 2 0) (√2 / 100)
    (nuSp 0 ![1 / 1000, √3 / 1000]) (fun _ => 1) = 1 :=
  index_Sp le_rfl (by norm_num) (generic₂ (by norm_num))

theorem ex_sp₅ : index .sp (J (Fin 8) ℂ) (etaSp 2 1) (√2 / 100)
    (nuSp 1 ![1 / 1000, √3 / 1000]) (fun _ => 1) = 1 :=
  index_Sp (by norm_num) le_rfl (generic₂ (by norm_num))

/-- `O(3)₊`, `O(3)₋` and `O(4)₋` without strings -/
theorem ex_o₀ :
    index .o (1 : Matrix (Fin 3) (Fin 3) ℂ) (J (Fin 0) ℂ) (√2 / 100)
      (Sum.elim Fin.elim0 fun f => -Fin.elim0 f) (fun _ => 1) = 1 ∧
    index .o (1 : Matrix (Fin 3) (Fin 3) ℂ) (J (Fin 0) ℂ) (√2 / 100)
      (Sum.elim Fin.elim0 fun f => -Fin.elim0 f) det = 0 ∧
    index .o (1 : Matrix (Fin 4) (Fin 4) ℂ) (J (Fin 0) ℂ) (√2 / 100)
      (Sum.elim Fin.elim0 fun f => -Fin.elim0 f) det = 1 :=
  ⟨(index_O (by norm_num) false (generic₀ (by norm_num))).trans (by decide),
    (index_O (by norm_num) true (generic₀ (by norm_num))).trans (by decide),
    (index_O (by norm_num) true (generic₀ (by norm_num))).trans (by decide)⟩

/-- `N = 1`: no state for `O(3)₊` -/
theorem ex_o₁ : index .o (1 : Matrix (Fin 3) (Fin 3) ℂ) (J (Fin 1) ℂ) (√2 / 100)
    (Sum.elim (fun _ => 1 / 1000) fun _ => -(1 / 1000)) (fun _ => 1) = 0 :=
  (index_O (by norm_num) false (generic₁ (by norm_num))).trans (by decide)

/-- `N = 2`: one state for `O(4)₋` -/
theorem ex_o₂ : index .o (1 : Matrix (Fin 4) (Fin 4) ℂ) (J (Fin 2) ℂ) (√2 / 100)
    (Sum.elim ![1 / 1000, √3 / 1000] fun f => -![1 / 1000, √3 / 1000] f) det = 1 :=
  (index_O (by norm_num) true (generic₂ (by norm_num))).trans (by decide)

/-- `Sp(2)` with one half-hypermultiplet: a zero with `ϰ = 0` exists and is nondegenerate. -/
theorem ex_nondegenerate : ∃ z : Orientifold.Vac (J (Fin 2) ℂ) (etaSp 0 1) (√2 / 100)
    (nuSp 1 Fin.elim0), z.kappa2 .sp = 0 ∧ z.Nondegenerate := by
  by_contra h
  push Not at h
  have h1 := index_eq_zero (K := .sp) (χ := fun _ => 1) (g := J (Fin 2) ℂ) (η := etaSp 0 1)
    (w := √2 / 100) (ν := nuSp 1 Fin.elim0) fun z hz =>
      h z hz.1 (nondegenerate_Sp le_rfl (generic₀ (by norm_num)) z hz.1)
  rw [ex_sp₁.1] at h1
  exact one_ne_zero h1

end Counts.Orientifold.Examples
