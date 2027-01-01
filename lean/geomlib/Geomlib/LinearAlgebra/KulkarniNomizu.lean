/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The trace part of a curvature tensor

Tensors are arrays `ι → ι → ι → ι → ℝ`, the components in an orthonormal frame with the index set
`ι`, `n = card ι`. `kn A` is the product of Kulkarni and Nomizu of the metric and the symmetric
tensor `A`.

* `ricci_part`: an array with the antisymmetries of a curvature tensor and with the trace `-A`,
  `tr A = 0`, has a norm of at least `4 |A|² / (n - 2)`.
* `div_part`: the same for an array `F_{m;bcd}`, antisymmetric in `c, d`, whose traces are `0` and
  `-A`.
-/

open Finset

noncomputable section

namespace CurvatureAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Kronecker's symbol as a real number. -/
def delta (i j : ι) : ℝ := if i = j then 1 else 0

@[inherit_doc] scoped notation "δ" => delta

omit [Fintype ι] in
@[simp]
theorem delta_self (i : ι) : δ i i = 1 := by simp [delta]

omit [Fintype ι] in
theorem delta_comm (i j : ι) : δ i j = δ j i := by simp [delta, eq_comm]

theorem sum_delta_mul (f : ι → ℝ) (j : ι) : ∑ i, δ i j * f i = f j := by simp [delta]

theorem sum_delta_mul' (f : ι → ℝ) (j : ι) : ∑ i, δ j i * f i = f j := by simp [delta]

theorem sum_delta_self : ∑ i : ι, δ i i = Fintype.card ι := by simp

/-- Contraction with `δ_{ac} A_{bd}`. -/
theorem sum_mul_delta_mul (E : ι → ι → ι → ι → ℝ) (A : ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, E a b c d * (δ a c * A b d) = ∑ b, ∑ d, (∑ a, E a b a d) * A b d := by
  have : ∀ a b, ∑ c, ∑ d, E a b c d * (δ a c * A b d) = ∑ d, E a b a d * A b d := by
    intro a b
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    simp [delta]
  simp only [this, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

/-- `δ ∧ A`, the product of Kulkarni and Nomizu of the metric and `A`. -/
def kn (A : ι → ι → ℝ) (a b c d : ι) : ℝ :=
  δ a c * A b d + δ b d * A a c - δ a d * A b c - δ b c * A a d

omit [Fintype ι] in
/-- `kn δ / 2` is the curvature tensor of the unit sphere. -/
theorem kn_delta (a b c d : ι) : kn delta a b c d = 2 * (δ a c * δ b d - δ a d * δ b c) := by
  rw [kn]
  ring

theorem sum_mul_kn (E : ι → ι → ι → ι → ℝ) (A : ι → ι → ℝ)
    (h1 : ∀ a b c d, E b a c d = -E a b c d) (h2 : ∀ a b c d, E a b d c = -E a b c d) :
    ∑ a, ∑ b, ∑ c, ∑ d, E a b c d * kn A a b c d = 4 * ∑ b, ∑ d, (∑ a, E a b a d) * A b d := by
  have c1 := sum_mul_delta_mul E A
  have c2 : ∑ a, ∑ b, ∑ c, ∑ d, E a b c d * (δ b d * A a c) =
      ∑ a, ∑ b, ∑ c, ∑ d, E a b c d * (δ a c * A b d) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by rw [h1, h2, neg_neg]
  have c3 : ∑ a, ∑ b, ∑ c, ∑ d, E a b c d * (δ a d * A b c) =
      -∑ a, ∑ b, ∑ c, ∑ d, E a b c d * (δ a c * A b d) := by
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by rw [h2]; ring
  have c4 : ∑ a, ∑ b, ∑ c, ∑ d, E a b c d * (δ b c * A a d) =
      -∑ a, ∑ b, ∑ c, ∑ d, E a b c d * (δ a c * A b d) := by
    simp only [← sum_neg_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => by rw [h1]; ring
  simp only [kn, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [c2, c3, c4, c1]
  ring

/-- The trace of `kn A` is `(n - 2) A + (tr A) δ`. -/
theorem sum_kn_self (A : ι → ι → ℝ) (b d : ι) :
    ∑ a, kn A a b a d = ((Fintype.card ι : ℝ) - 2) * A b d + (∑ a, A a a) * δ b d := by
  simp only [kn, sum_add_distrib, sum_sub_distrib]
  have e1 : ∑ a : ι, δ a a * A b d = Fintype.card ι * A b d := by simp
  have e2 : ∑ a, δ b d * A a a = (∑ a, A a a) * δ b d := by rw [← mul_sum, mul_comm]
  have e3 : ∑ a, δ a d * A b a = A b d := sum_delta_mul _ _
  have e4 : ∑ a, δ b a * A a d = A b d := sum_delta_mul' (fun a => A a d) b
  rw [e1, e2, e3, e4]
  ring

/-- `|kn A|² = 4 (n - 2) |A|² + 4 (tr A)²`. -/
theorem sum_kn_sq (A : ι → ι → ℝ) : ∑ a, ∑ b, ∑ c, ∑ d, kn A a b c d ^ 2 =
    4 * ((Fintype.card ι : ℝ) - 2) * (∑ a, ∑ b, A a b ^ 2) + 4 * (∑ a, A a a) ^ 2 := by
  have e := sum_mul_kn (kn A) A (fun a b c d => by simp only [kn]; ring)
    (fun a b c d => by simp only [kn]; ring)
  simp only [← pow_two] at e
  rw [e]
  have h : ∀ b, ∑ d, δ b d * A b d = A b b := fun b => sum_delta_mul' (fun d => A b d) b
  simp only [sum_kn_self, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, h, ← pow_two]
  ring

/-- **The Ricci part of a curvature tensor**: if the trace of `E` is `-A` with `A` trace-free, then
`4 |A|² ≤ (n - 2) |E|²`. -/
theorem ricci_part (E : ι → ι → ι → ι → ℝ) (A : ι → ι → ℝ)
    (h1 : ∀ a b c d, E b a c d = -E a b c d) (h2 : ∀ a b c d, E a b d c = -E a b c d)
    (htA : ∑ a, A a a = 0) (htr : ∀ b d, ∑ a, E a b a d = -A b d) (hn : 2 < Fintype.card ι) :
    4 * ∑ a, ∑ b, A a b ^ 2 ≤
      ((Fintype.card ι : ℝ) - 2) * ∑ a, ∑ b, ∑ c, ∑ d, E a b c d ^ 2 := by
  have e1 := sum_mul_kn E A h1 h2
  have e2 := sum_kn_sq A
  obtain ⟨m, hm0⟩ : ∃ m : ℝ, m = Fintype.card ι := ⟨_, rfl⟩
  rw [← hm0] at e2 ⊢
  have hm' : 0 < m - 2 := by
    have : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hn
    linarith
  simp only [htr] at e1
  rw [htA] at e2
  have e3 : 0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, ((m - 2) * E a b c d + kn A a b c d) ^ 2 := by positivity
  have e4 : ∀ a b c d, ((m - 2) * E a b c d + kn A a b c d) ^ 2 = (m - 2) ^ 2 * E a b c d ^ 2 +
      2 * (m - 2) * (E a b c d * kn A a b c d) + kn A a b c d ^ 2 := by
    intros
    ring
  simp only [e4, sum_add_distrib, ← mul_sum] at e3
  rw [e1, e2] at e3
  have e5 : ∑ b, ∑ d, -A b d * A b d = -∑ a, ∑ b, A a b ^ 2 := by
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e5] at e3
  have e6 : 0 ≤ (m - 2) * ((m - 2) * (∑ a, ∑ b, ∑ c, ∑ d, E a b c d ^ 2) -
      4 * ∑ a, ∑ b, A a b ^ 2) := by linarith
  linarith [(mul_nonneg_iff_of_pos_left hm').1 e6]

/-- `k (δ_{mc} A_{bd} - δ_{md} A_{bc}) - (δ_{bc} A_{md} - δ_{bd} A_{mc})`. -/
private def dn (k : ℝ) (A : ι → ι → ℝ) (m b c d : ι) : ℝ :=
  k * (δ m c * A b d - δ m d * A b c) - (δ b c * A m d - δ b d * A m c)

private theorem sum_mul_delta_mul_mid (F : ι → ι → ι → ι → ℝ) (A : ι → ι → ℝ) :
    ∑ m, ∑ b, ∑ c, ∑ d, F m b c d * (δ b c * A m d) = ∑ m, ∑ d, (∑ b, F m b b d) * A m d := by
  refine sum_congr rfl fun m _ => ?_
  have : ∀ b, ∑ c, ∑ d, F m b c d * (δ b c * A m d) = ∑ d, F m b b d * A m d := by
    intro b
    rw [sum_comm]
    exact sum_congr rfl fun d _ => by simp [delta]
  simp only [this, sum_mul]
  exact sum_comm

private theorem sum_mul_dn (k : ℝ) (F : ι → ι → ι → ι → ℝ) (A : ι → ι → ℝ)
    (h2 : ∀ m b c d, F m b d c = -F m b c d) :
    ∑ m, ∑ b, ∑ c, ∑ d, F m b c d * dn k A m b c d =
      2 * k * (∑ b, ∑ d, (∑ m, F m b m d) * A b d) - 2 * ∑ m, ∑ d, (∑ b, F m b b d) * A m d := by
  have swap : ∀ G : ι → ι → ι → ι → ℝ, ∑ m, ∑ b, ∑ c, ∑ d, F m b c d * G m b d c =
      -∑ m, ∑ b, ∑ c, ∑ d, F m b c d * G m b c d := by
    intro G
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun m _ => sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by rw [h2]; ring
  have c1 := swap fun m b c d => δ m c * A b d
  have c2 := swap fun m b c d => δ b c * A m d
  have e : ∀ m b c d, F m b c d * dn k A m b c d = k * (F m b c d * (δ m c * A b d))
      - k * (F m b c d * (δ m d * A b c)) - F m b c d * (δ b c * A m d)
      + F m b c d * (δ b d * A m c) := by
    intros
    simp only [dn]
    ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [c1, c2, sum_mul_delta_mul, sum_mul_delta_mul_mid]
  ring

/-- The part of the derivative of a curvature tensor that has one index of a fixed direction in the
curvature slots: `2 (n - 1) |A|² ≤ n (n - 2) |F|²` for `F_{m;bcd}`, antisymmetric in `c, d`, with
`∑ F_{m;bbd} = 0` and `∑ F_{m;bmd} = -A_{bd}`, `tr A = 0`. -/
theorem div_part (F : ι → ι → ι → ι → ℝ) (A : ι → ι → ℝ)
    (h2 : ∀ m b c d, F m b d c = -F m b c d) (htA : ∑ a, A a a = 0)
    (htr : ∀ m d, ∑ b, F m b b d = 0) (hdiv : ∀ b d, ∑ m, F m b m d = -A b d)
    (hn : 2 < Fintype.card ι) :
    2 * ((Fintype.card ι : ℝ) - 1) * ∑ a, ∑ b, A a b ^ 2 ≤
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 2) *
        ∑ m, ∑ b, ∑ c, ∑ d, F m b c d ^ 2 := by
  obtain ⟨M, hm0⟩ : ∃ m : ℝ, m = Fintype.card ι := ⟨_, rfl⟩
  rw [← hm0]
  have hm' : 0 < M - 2 := by
    have : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hn
    linarith
  have e1 := sum_mul_dn (M - 1) F A h2
  have e2 := sum_mul_dn (M - 1) (dn (M - 1) A) A
    (fun a b c d => by simp only [dn]; ring)
  have t1 : ∀ b d, ∑ m, dn (M - 1) A m b m d = ((M - 1) * (M - 1) - 1) * A b d := by
    intro b d
    have a1 : ∑ m : ι, δ m m * A b d = M * A b d := by simp [hm0]
    have a2 : ∑ m, δ m d * A b m = A b d := sum_delta_mul _ _
    have a3 : ∑ m, δ b m * A m d = A b d := sum_delta_mul' (fun a => A a d) b
    have a4 : ∑ m, δ b d * A m m = 0 := by rw [← mul_sum, htA, mul_zero]
    simp only [dn, sum_sub_distrib, ← mul_sum]
    rw [a1, a2, a3, mul_sum, a4]
    ring
  have t2 : ∀ m d, ∑ b, dn (M - 1) A m b b d = 0 := by
    intro m d
    have a1 : ∑ b, δ m b * A b d = A m d := sum_delta_mul' (fun a => A a d) m
    have a2 : ∑ b, δ m d * A b b = 0 := by rw [← mul_sum, htA, mul_zero]
    have a3 : ∑ b : ι, δ b b * A m d = M * A m d := by simp [hm0]
    have a4 : ∑ b, δ b d * A m b = A m d := sum_delta_mul _ _
    simp only [dn, sum_sub_distrib, ← mul_sum]
    rw [a1, mul_sum, a2, a3, a4]
    ring
  simp only [hdiv, htr] at e1
  simp only [t1, t2] at e2
  have e3 : 0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, (M * (M - 2) * F a b c d + dn (M - 1) A a b c d) ^ 2 := by
    positivity
  have e4 : ∀ a b c d, (M * (M - 2) * F a b c d + dn (M - 1) A a b c d) ^ 2 =
      (M * (M - 2)) ^ 2 * F a b c d ^ 2 + 2 * (M * (M - 2)) * (F a b c d * dn (M - 1) A a b c d)
        + dn (M - 1) A a b c d * dn (M - 1) A a b c d := by
    intros
    ring
  simp only [e4, sum_add_distrib, ← mul_sum] at e3
  rw [e1, e2] at e3
  have e5 : ∑ b, ∑ d, -A b d * A b d = -∑ a, ∑ b, A a b ^ 2 := by
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have e6 : ∑ b, ∑ d, ((M - 1) * (M - 1) - 1) * A b d * A b d =
      ((M - 1) * (M - 1) - 1) * ∑ a, ∑ b, A a b ^ 2 := by
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [e5, e6, zero_mul, sum_const_zero, mul_zero, sub_zero] at e3
  have hp : 0 < M * (M - 2) := by nlinarith
  set N := ∑ a, ∑ b, A a b ^ 2
  set Q := ∑ m, ∑ b, ∑ c, ∑ d, F m b c d ^ 2
  have e7 : 0 ≤ M * (M - 2) * (M * (M - 2) * Q - 2 * (M - 1) * N) := by nlinarith
  nlinarith [(mul_nonneg_iff_of_pos_left hp).1 e7]

end CurvatureAlgebra
