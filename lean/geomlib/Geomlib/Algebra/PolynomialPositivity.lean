/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Positivity of integer polynomials on `[0, ∞)`

A polynomial with integer coefficients is given by the list of its coefficients, constant term
first. `PolyPos.test n p` is a computable test, by continued fractions (Vincent's method), with at
most `n` levels: `p > 0` on `[0, ∞)` if `p 0 > 0` and either all coefficients are `≥ 0`, or the two
polynomials `p (1 + x)` and `(1 + x) ^ n * p (1 / (1 + x))` have the property. The kernel can
evaluate the test (`by decide +kernel`).

## Main definitions

* `PolyPos.ev p x`: the value of the polynomial at `x`.
* `PolyPos.toPoly p`: the polynomial of Mathlib with these coefficients.
* `PolyPos.test`: the test.
* `PolyPos.affine a b c p`: the coefficients of `b ^ (length - 1) * p ((a + c x) / b)`.
* `PolyPos.scale c p`: the coefficients of `p (c x)`.

## Main statements

* `PolyPos.ev_pos_of_test`: if the test succeeds, the polynomial is positive on `[0, ∞)`.
* `PolyPos.ev_eq_eval`, `PolyPos.coeff_toPoly`: comparison with Mathlib's polynomials.
-/

namespace PolyPos

/-- Value at `x` of the polynomial with the list `p` of coefficients, constant term first. -/
def ev (p : List ℤ) (x : ℝ) : ℝ := p.foldr (fun c s => c + x * s) 0

/-- `add p q` : sum of lists of coefficients. -/
def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

/-- `p (x + 1)`. -/
def shift : List ℤ → List ℤ
  | [] => []
  | c :: p => let s := shift p; add [c] (add (0 :: s) s)

/-- The test, with `n` levels at most. -/
def test : ℕ → List ℤ → Bool
  | 0, _ => false
  | n + 1, p =>
    match p with
    | [] => false
    | c :: q => decide (0 < c) && (q.all (fun v => decide (0 ≤ v)) ||
        (test n (shift (c :: q)) && test n (shift (c :: q).reverse)))

theorem ev_nil (x : ℝ) : ev [] x = 0 := rfl

theorem ev_cons (c : ℤ) (p : List ℤ) (x : ℝ) : ev (c :: p) x = c + x * ev p x := rfl

theorem ev_add (p q : List ℤ) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [add, ev_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [add, ev_nil]
    | cons b q => simp only [add, ev_cons, ih]; push_cast; ring

theorem ev_shift (p : List ℤ) (x : ℝ) : ev (shift p) x = ev p (x + 1) := by
  induction p with
  | nil => rfl
  | cons c p ih => simp only [shift, ev_add, ev_cons, ih, ev_nil]; push_cast; ring

theorem ev_append (p q : List ℤ) (x : ℝ) : ev (p ++ q) x = ev p x + x ^ p.length * ev q x := by
  induction p with
  | nil => simp [ev_nil]
  | cons c p ih => simp only [List.cons_append, ev_cons, ih, List.length_cons]; ring

theorem ev_reverse (p : List ℤ) {x : ℝ} (hx : x ≠ 0) :
    ev p.reverse x * x = x ^ p.length * ev p x⁻¹ := by
  induction p with
  | nil => simp [ev_nil]
  | cons c p ih =>
    simp only [List.reverse_cons, ev_append, ev_cons, ev_nil, List.length_reverse,
      List.length_cons]
    rw [add_mul, ih]; field_simp; ring

theorem ev_nonneg {p : List ℤ} (h : ∀ v ∈ p, 0 ≤ v) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ev p x := by
  induction p with
  | nil => simp [ev_nil]
  | cons c p ih =>
    have h1 : (0 : ℝ) ≤ c := by exact_mod_cast h c (by simp)
    have h2 := ih fun v hv => h v (by simp [hv])
    rw [ev_cons]; positivity

/-- **Soundness of the test**: if it succeeds, the polynomial is positive on `[0, ∞)`. -/
theorem ev_pos_of_test {n : ℕ} {p : List ℤ} (h : test n p = true) {x : ℝ} (hx : 0 ≤ x) :
    0 < ev p x := by
  induction n generalizing p x with
  | zero => simp [test] at h
  | succ n ih =>
    match p, h with
    | c :: q, h =>
      simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨hc, h | ⟨h1, h2⟩⟩ := h
      · have := ev_nonneg h hx
        have hc' : (0 : ℝ) < c := by exact_mod_cast hc
        rw [ev_cons]; positivity
      · rcases le_or_gt 1 x with h3 | h3
        · have := ih h1 (sub_nonneg.2 h3)
          rwa [ev_shift, sub_add_cancel] at this
        · rcases hx.eq_or_lt with rfl | hx
          · rw [ev_cons]; simpa using hc
          · have h4 : 0 ≤ x⁻¹ - 1 := sub_nonneg.2 (one_le_inv₀ hx |>.2 h3.le)
            have h5 := ih h2 h4
            rw [ev_shift, sub_add_cancel] at h5
            have h6 := ev_reverse (c :: q) (inv_ne_zero hx.ne')
            rw [inv_inv] at h6
            have h7 : 0 < x⁻¹ ^ (c :: q).length * ev (c :: q) x := by rw [← h6]; positivity
            exact (pos_iff_pos_of_mul_pos h7).1 (by positivity)

/-! ### Change of the variable -/

theorem ev_map_mul (c : ℤ) (q : List ℤ) (y : ℝ) : ev (q.map (c * ·)) y = c * ev q y := by
  induction q with
  | nil => simp [ev_nil]
  | cons a q ih => simp only [List.map_cons, ev_cons, ih]; push_cast; ring

theorem ev_map_neg (q : List ℤ) (y : ℝ) : ev (q.map (- ·)) y = -ev q y := by
  induction q with
  | nil => simp [ev_nil]
  | cons a q ih => simp only [List.map_cons, ev_cons, ih]; push_cast; ring

/-- The polynomial `b ^ (length - 1) * p ((a + c x) / b)`. -/
def affine (a b c : ℤ) : List ℤ → List ℤ
  | [] => []
  | v :: p => let s := affine a b c p
    add [v * b ^ p.length] (add (s.map (a * ·)) (0 :: s.map (c * ·)))

theorem ev_affine (a : ℤ) {b : ℤ} (hb : b ≠ 0) (c : ℤ) (p : List ℤ) (x : ℝ) :
    ev (affine a b c p) x * b = b ^ p.length * ev p ((a + c * x) / b) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  induction p with
  | nil => simp [affine, ev_nil]
  | cons v p ih =>
    simp only [affine, ev_add, ev_cons, ev_nil, ev_map_mul, List.length_cons]
    push_cast
    have h : (b : ℝ) * ((a + c * x) / b) = a + c * x := by field_simp
    linear_combination (a + c * x) * ih - (b : ℝ) ^ p.length * ev p ((a + c * x) / b) * h

/-- The polynomial `p (c x)`. -/
def scale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | v :: p => v :: (scale c p).map (c * ·)

theorem ev_scale (c : ℤ) (p : List ℤ) (x : ℝ) : ev (scale c p) x = ev p (c * x) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [scale, ev_cons, ev_map_mul, ih]; ring

/-! ### Comparison with Mathlib's polynomials -/

open Polynomial in
/-- The polynomial with the list `p` of coefficients, constant term first. -/
noncomputable def toPoly (p : List ℤ) : ℝ[X] := p.foldr (fun c s => C (c : ℝ) + X * s) 0

theorem toPoly_nil : toPoly [] = 0 := rfl

open Polynomial in
theorem toPoly_cons (c : ℤ) (p : List ℤ) : toPoly (c :: p) = C (c : ℝ) + X * toPoly p := rfl

theorem ev_eq_eval (p : List ℤ) (x : ℝ) : ev p x = (toPoly p).eval x := by
  induction p with
  | nil => simp [toPoly_nil, ev_nil]
  | cons c p ih => simp [toPoly_cons, ev_cons, ih]

theorem coeff_toPoly (p : List ℤ) (k : ℕ) : (toPoly p).coeff k = p.getD k 0 := by
  induction p generalizing k with
  | nil => simp [toPoly_nil]
  | cons c p ih =>
    cases k with
    | zero => simp [toPoly_cons]
    | succ k =>
      rw [toPoly_cons, Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, ih,
        zero_add, List.getD_cons_succ]

/-- An example: `1 - x + x² > 0` on `[0, ∞)`, although one coefficient is negative. -/
example {x : ℝ} (hx : 0 ≤ x) : 0 < 1 - x + x ^ 2 := by
  have h := ev_pos_of_test (n := 3) (p := [1, -1, 1]) (by decide +kernel) hx
  simp only [ev_cons, ev_nil] at h
  push_cast at h
  linarith

end PolyPos
