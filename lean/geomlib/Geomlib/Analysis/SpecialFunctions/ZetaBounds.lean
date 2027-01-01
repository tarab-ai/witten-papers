/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

/-!
# The numbers `ζ(3)` and `ζ(5)`

Context: pure mathematics. Nothing here concerns cryptography, code-breaking or security.

`zetaReal s` is the real number `∑ 1 / (n + 1) ^ s`.

* `zetaReal_eq_riemannZeta`: for `s ≥ 2` it is the value of the Riemann zeta function;
* `tsum_le_of_telescope`, `le_tsum_of_telescope`: bounds for a sum by telescoping sums;
* `zetaReal_three_bounds`: `1.20205688 < ζ(3) < 1.20205705`;
* `zetaReal_five_bounds`: `1.036927755 < ζ(5) < 1.0369277555`.

For the last two, thirty terms are added and the rest is bounded from both sides.
-/

namespace ZetaSeries

open Filter Finset Topology

/-- The real number `∑ 1 / (n + 1) ^ s`, the sum over all `n ≥ 0`. -/
noncomputable def zetaReal (s : ℕ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s

theorem summable_zetaReal {s : ℕ} (hs : 1 < s) : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 hs)
  simpa using h

/-- `zetaReal s` is the value of the Riemann zeta function at `s ≥ 2`. -/
theorem zetaReal_eq_riemannZeta {s : ℕ} (hs : 1 < s) : (zetaReal s : ℂ) = riemannZeta s := by
  have h : riemannZeta s = ((∑' n : ℕ, 1 / (n : ℝ) ^ s : ℝ) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one hs]; push_cast; rfl
  rw [h, zetaReal, (Real.summable_one_div_nat_pow.2 hs).tsum_eq_zero_add]
  simp [(by lia : s ≠ 0)]

/-- `ζ(2) = π ^ 2 / 6`. -/
theorem zetaReal_two : zetaReal 2 = Real.pi ^ 2 / 6 := by
  have h := zetaReal_eq_riemannZeta (s := 2) (by norm_num)
  rw [Nat.cast_ofNat, riemannZeta_two] at h
  exact_mod_cast h

theorem zetaReal_pos {s : ℕ} (hs : 1 < s) : 0 < zetaReal s :=
  (summable_zetaReal hs).tsum_pos (fun n => by positivity) 0 (by positivity)

/-- A sum whose terms are at most `G n - G (n + 1)`, with `G ≥ 0`, is at most `G 0`. -/
theorem tsum_le_of_telescope {f G : ℕ → ℝ} (hf : Summable f) (hG : ∀ n, 0 ≤ G n)
    (h : ∀ n, f n ≤ G n - G (n + 1)) : ∑' n, f n ≤ G 0 := by
  refine le_of_tendsto' hf.hasSum.tendsto_sum_nat fun n => ?_
  calc ∑ i ∈ range n, f i ≤ ∑ i ∈ range n, (G i - G (i + 1)) := sum_le_sum fun i _ => h i
    _ = G 0 - G n := sum_range_sub' G n
    _ ≤ G 0 := by linarith [hG n]

/-- A sum whose terms are at least `H n - H (n + 1)`, with `H → 0`, is at least `H 0`. -/
theorem le_tsum_of_telescope {f H : ℕ → ℝ} (hf : Summable f) (hH : Tendsto H atTop (𝓝 0))
    (h : ∀ n, H n - H (n + 1) ≤ f n) : H 0 ≤ ∑' n, f n := by
  have h1 : Tendsto (fun n => H 0 - H n) atTop (𝓝 (H 0)) := by simpa using hH.const_sub (H 0)
  refine le_of_tendsto_of_tendsto' h1 hf.hasSum.tendsto_sum_nat fun n => ?_
  rw [← sum_range_sub' H n]
  exact sum_le_sum fun i _ => h i

private theorem cube_upper {x : ℝ} (hx : 0 ≤ x) :
    1 / (x + 1) ^ 3 ≤ 1 / (2 * (x + 1 / 2) ^ 2) - 1 / (2 * (x + 3 / 2) ^ 2) := by
  have h : 1 / (2 * (x + 1 / 2) ^ 2) - 1 / (2 * (x + 3 / 2) ^ 2) - 1 / (x + 1) ^ 3 =
      (8 * x ^ 2 + 16 * x + 7) / ((x + 1) ^ 3 * (2 * x + 1) ^ 2 * (2 * x + 3) ^ 2) := by
    have h1 : x + 1 / 2 ≠ 0 := by positivity
    have h2 : x + 3 / 2 ≠ 0 := by positivity
    have h3 : 2 * x + 1 ≠ 0 := by positivity
    have h4 : 2 * x + 3 ≠ 0 := by positivity
    field_simp; ring
  rw [← sub_nonneg, h]; positivity

private theorem cube_lower {x : ℝ} (hx : 0 ≤ x) :
    (1 / (2 * (x + 1 / 2) ^ 2) - 1 / (7 * (x + 1 / 2) ^ 4))
      - (1 / (2 * (x + 3 / 2) ^ 2) - 1 / (7 * (x + 3 / 2) ^ 4)) ≤ 1 / (x + 1) ^ 3 := by
  have h : 1 / (x + 1) ^ 3 - ((1 / (2 * (x + 1 / 2) ^ 2) - 1 / (7 * (x + 1 / 2) ^ 4))
      - (1 / (2 * (x + 3 / 2) ^ 2) - 1 / (7 * (x + 3 / 2) ^ 4))) =
      (128 * x ^ 6 + 768 * x ^ 5 + 2736 * x ^ 4 + 5824 * x ^ 3 + 6704 * x ^ 2 + 3808 * x + 839) /
        (7 * (x + 1) ^ 3 * (2 * x + 1) ^ 4 * (2 * x + 3) ^ 4) := by
    have h1 : x + 1 / 2 ≠ 0 := by positivity
    have h2 : x + 3 / 2 ≠ 0 := by positivity
    have h3 : 2 * x + 1 ≠ 0 := by positivity
    have h4 : 2 * x + 3 ≠ 0 := by positivity
    field_simp; ring
  rw [← sub_nonneg, h]; positivity

private theorem fifth_upper {x : ℝ} (hx : 0 ≤ x) :
    1 / (x + 1) ^ 5 ≤ 1 / (4 * (x + 1 / 2) ^ 4) - 1 / (4 * (x + 3 / 2) ^ 4) := by
  have h : 1 / (4 * (x + 1 / 2) ^ 4) - 1 / (4 * (x + 3 / 2) ^ 4) - 1 / (x + 1) ^ 5 =
      (320 * x ^ 6 + 1920 * x ^ 5 + 4704 * x ^ 4 + 6016 * x ^ 3 + 4240 * x ^ 2 + 1568 * x + 239) /
        ((x + 1) ^ 5 * (2 * x + 1) ^ 4 * (2 * x + 3) ^ 4) := by
    have h1 : x + 1 / 2 ≠ 0 := by positivity
    have h2 : x + 3 / 2 ≠ 0 := by positivity
    have h3 : 2 * x + 1 ≠ 0 := by positivity
    have h4 : 2 * x + 3 ≠ 0 := by positivity
    field_simp; ring
  rw [← sub_nonneg, h]; positivity

private theorem fifth_lower {x : ℝ} (hx : 0 ≤ x) :
    (1 / (4 * (x + 1 / 2) ^ 4) - 1 / (4 * (x + 1 / 2) ^ 6))
      - (1 / (4 * (x + 3 / 2) ^ 4) - 1 / (4 * (x + 3 / 2) ^ 6)) ≤ 1 / (x + 1) ^ 5 := by
  have h : 1 / (x + 1) ^ 5 - ((1 / (4 * (x + 1 / 2) ^ 4) - 1 / (4 * (x + 1 / 2) ^ 6))
      - (1 / (4 * (x + 3 / 2) ^ 4) - 1 / (4 * (x + 3 / 2) ^ 6))) =
      (1024 * x ^ 10 + 10240 * x ^ 9 + 55296 * x ^ 8 + 196608 * x ^ 7 + 472128 * x ^ 6
        + 768384 * x ^ 5 + 846000 * x ^ 4 + 620736 * x ^ 3 + 291144 * x ^ 2 + 79120 * x + 9497) /
        ((x + 1) ^ 5 * (2 * x + 1) ^ 6 * (2 * x + 3) ^ 6) := by
    have h1 : x + 1 / 2 ≠ 0 := by positivity
    have h2 : x + 3 / 2 ≠ 0 := by positivity
    have h3 : 2 * x + 1 ≠ 0 := by positivity
    have h4 : 2 * x + 3 ≠ 0 := by positivity
    field_simp; ring
  rw [← sub_nonneg, h]; positivity

private theorem tendsto_inv_shift (a c : ℝ) (hc : 0 < c) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ => 1 / (c * ((n : ℝ) + a) ^ k)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + a) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := ((tendsto_pow_atTop hk).comp h1).const_mul_atTop hc
  exact h2.inv_tendsto_atTop.congr fun n => by simp

/-- `1.20205688 < ζ(3) < 1.20205705`. -/
theorem zetaReal_three_bounds : 1.20205688 < zetaReal 3 ∧ zetaReal 3 < 1.20205705 := by
  have hs := summable_zetaReal (s := 3) (by norm_num)
  have hs' := (summable_nat_add_iff 30).2 hs
  have e : zetaReal 3 = ∑ i ∈ range 30, 1 / ((i : ℝ) + 1) ^ 3
      + ∑' n : ℕ, 1 / (((n + 30 : ℕ) : ℝ) + 1) ^ 3 := (hs.sum_add_tsum_nat_add 30).symm
  have up := tsum_le_of_telescope (G := fun n : ℕ => 1 / (2 * ((n : ℝ) + 61 / 2) ^ 2)) hs'
    (fun n => by positivity) (fun n => by
      have h := cube_upper (x := (n : ℝ) + 30) (by positivity)
      push_cast
      convert h using 4 <;> ring)
  have lo := le_tsum_of_telescope
    (H := fun n : ℕ => 1 / (2 * ((n : ℝ) + 61 / 2) ^ 2) - 1 / (7 * ((n : ℝ) + 61 / 2) ^ 4)) hs'
    (by simpa using (tendsto_inv_shift (61 / 2) 2 (by norm_num) two_ne_zero).sub
          (tendsto_inv_shift (61 / 2) 7 (by norm_num) four_ne_zero)) (fun n => by
      have h := cube_lower (x := (n : ℝ) + 30) (by positivity)
      push_cast
      convert h using 5 <;> ring)
  rw [e]
  constructor
  · refine lt_of_lt_of_le ?_ (add_le_add_right lo _)
    norm_num [sum_range_succ]
  · refine lt_of_le_of_lt (add_le_add_right up _) ?_
    norm_num [sum_range_succ]

/-- `1.036927755 < ζ(5) < 1.0369277555`. -/
theorem zetaReal_five_bounds : 1.036927755 < zetaReal 5 ∧ zetaReal 5 < 1.0369277555 := by
  have hs := summable_zetaReal (s := 5) (by norm_num)
  have hs' := (summable_nat_add_iff 30).2 hs
  have e : zetaReal 5 = ∑ i ∈ range 30, 1 / ((i : ℝ) + 1) ^ 5
      + ∑' n : ℕ, 1 / (((n + 30 : ℕ) : ℝ) + 1) ^ 5 := (hs.sum_add_tsum_nat_add 30).symm
  have up := tsum_le_of_telescope (G := fun n : ℕ => 1 / (4 * ((n : ℝ) + 61 / 2) ^ 4)) hs'
    (fun n => by positivity) (fun n => by
      have h := fifth_upper (x := (n : ℝ) + 30) (by positivity)
      push_cast
      convert h using 4 <;> ring)
  have lo := le_tsum_of_telescope
    (H := fun n : ℕ => 1 / (4 * ((n : ℝ) + 61 / 2) ^ 4) - 1 / (4 * ((n : ℝ) + 61 / 2) ^ 6)) hs'
    (by simpa using (tendsto_inv_shift (61 / 2) 4 (by norm_num) four_ne_zero).sub
          (tendsto_inv_shift (61 / 2) 4 (by norm_num) (by norm_num : 6 ≠ 0))) (fun n => by
      have h := fifth_lower (x := (n : ℝ) + 30) (by positivity)
      push_cast
      convert h using 5 <;> ring)
  rw [e]
  constructor
  · refine lt_of_lt_of_le ?_ (add_le_add_right lo _)
    norm_num [sum_range_succ]
  · refine lt_of_le_of_lt (add_le_add_right up _) ?_
    norm_num [sum_range_succ]

end ZetaSeries
