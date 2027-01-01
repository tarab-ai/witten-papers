import Geomlib.Analysis.SpecialFunctions.RadialBessel
import LeanHidden.OnePoint

/-!
# The numbers of Section 6

Context: pure mathematics (spectral geometry). `j` is the first zero of `J_{7/2}`, with
`j² = 48.8311936…`. All values come from the partial sums `horner` of the series
`₀F₁(; c; -u/4)` with 30 terms, over the rational numbers.
-/

open Set MetricMeasure

noncomputable section

namespace RicciFlat

/-- A lower bound of `j²`. -/
def sqLo : ℚ := 6.9879320005 ^ 2

/-- An upper bound of `j²`. -/
def sqHi : ℚ := 6.9879320006 ^ 2

theorem sqLo_lt : (sqLo : ℝ) < besselZero 7 ^ 2 := by
  rw [sqLo]
  push_cast
  have := besselZero_seven.1
  gcongr

theorem lt_sqHi : besselZero 7 ^ 2 < (sqHi : ℝ) := by
  rw [sqHi]
  push_cast
  have := besselZero_seven.2
  have := besselZero_pos (n := 7) (by norm_num)
  gcongr

theorem sq_lt_49 : besselZero 7 ^ 2 < 49 :=
  lt_sqHi.trans (by rw [sqHi]; norm_num)

/-- The value of `₀F₁` at a rational point, from above. -/
theorem hyp_le {c u : ℚ} (hc : 1 / 2 ≤ c) (hu : |u| ≤ 50) :
    hyp c u ≤ ((horner c u 30 0 + 1 / 10 ^ 20 : ℚ) : ℝ) := by
  have := abs_le.1 (abs_hyp_sub_horner_le hc hu)
  push_cast
  linarith [this.2]

/-- The value of `₀F₁` at a rational point, from below. -/
theorem le_hyp {c u : ℚ} (hc : 1 / 2 ≤ c) (hu : |u| ≤ 50) :
    ((horner c u 30 0 - 1 / 10 ^ 20 : ℚ) : ℝ) ≤ hyp c u := by
  have := abs_le.1 (abs_hyp_sub_horner_le hc hu)
  push_cast
  linarith [this.1]

/-! ### The signs -/

private theorem horner_pos : ∀ k ∈ Finset.range 20,
    1 / 10 ^ 20 < horner (11 / 2 + k) 49 30 0 := by decide +kernel

/-- If `₀F₁(; c + 1; ·) > 0` on `[0, b]`, then `₀F₁(; c; ·)` falls strictly there. -/
theorem strictAntiOn_hyp {c b : ℝ} (hc : 0 < c) (h : ∀ u ∈ Ioo 0 b, 0 < hyp (c + 1) u) :
    StrictAntiOn (hyp c) (Icc 0 b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 b) (contDiff_hyp hc).continuous.continuousOn ?_
  intro u hu
  rw [interior_Icc] at hu
  rw [(hasDerivAt_hyp hc u).deriv, neg_lt_zero]
  exact div_pos (h u hu) (by positivity)

/-- `₀F₁(; c; -u/4) > 0` for `0 ≤ u ≤ 49` and `c = 11/2, 13/2, …, 51/2`. -/
theorem hyp_pos {k : ℕ} (hk : k ≤ 20) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 49) :
    0 < hyp (11 / 2 + k) u := by
  induction hk using Nat.decreasingInduction generalizing u with
  | self =>
    have h := abs_hyp_sub_sum_le (c := 11 / 2 + (20 : ℕ)) (by norm_num) (u := u) (N := 1) (by
      rw [abs_of_nonneg hu.1]
      norm_num
      linarith [hu.2])
    rw [abs_of_nonneg hu.1] at h
    norm_num [ascPochhammer_one] at h
    have := (abs_le.1 h).1
    norm_num
    linarith [hu.2]
  | of_succ k hk ih =>
    have h1 : StrictAntiOn (hyp (11 / 2 + k)) (Icc 0 49) :=
      strictAntiOn_hyp (by positivity) fun u hu => by
        have := ih (Ioo_subset_Icc_self hu)
        push_cast at this
        rwa [← add_assoc] at this
    refine lt_of_lt_of_le ?_ (h1.antitoneOn hu (right_mem_Icc.2 (by norm_num)) hu.2)
    have h2 := le_hyp (c := 11 / 2 + k) (u := 49) (by
      have : (0 : ℚ) ≤ k := by positivity
      linarith) (by norm_num [abs_of_pos])
    push_cast at h2
    refine lt_of_lt_of_le ?_ h2
    have h3 := horner_pos k (Finset.mem_range.2 hk)
    have h4 : ((1 / 10 ^ 20 : ℚ) : ℝ) < (horner (11 / 2 + k) 49 30 0 : ℚ) := by exact_mod_cast h3
    push_cast at h4
    linarith

/-- `₀F₁(; 11/2; -u/4)` falls on `[0, 49]`. -/
theorem strictAntiOn_hyp_eleven : StrictAntiOn (hyp (11 / 2)) (Icc 0 49) :=
  strictAntiOn_hyp (by norm_num) fun u hu => by
    have := hyp_pos (k := 1) (by norm_num) (Ioo_subset_Icc_self hu)
    norm_num at this ⊢
    exact this

/-- `₀F₁(; 9/2; -u/4)` falls on `[0, 49]`. -/
theorem strictAntiOn_hyp_nine : StrictAntiOn (hyp (9 / 2)) (Icc 0 49) :=
  strictAntiOn_hyp (by norm_num) fun u hu => by
    have := hyp_pos (k := 0) (by norm_num) (Ioo_subset_Icc_self hu)
    norm_num at this ⊢
    exact this

theorem hyp_nine_besselZero : hyp (9 / 2) (besselZero 7 ^ 2) = 0 := by
  have h := radialBessel_add_two_besselZero (n := 7) (by norm_num)
  rw [radialBessel_eq_hyp (by norm_num)] at h
  norm_num at h
  exact h

/-- `₀F₁(; 9/2; -u/4) > 0` for `0 ≤ u < j²`. -/
theorem hyp_nine_pos {u : ℝ} (h0 : 0 ≤ u) (hu : u < besselZero 7 ^ 2) : 0 < hyp (9 / 2) u := by
  rw [← hyp_nine_besselZero]
  exact strictAntiOn_hyp_nine ⟨h0, hu.le.trans sq_lt_49.le⟩ ⟨by positivity, sq_lt_49.le⟩ hu

/-- `₀F₁(; 7/2; -u/4)` falls on `[0, j²]`. -/
theorem strictAntiOn_hyp_seven : StrictAntiOn (hyp (7 / 2)) (Icc 0 (besselZero 7 ^ 2)) :=
  strictAntiOn_hyp (by norm_num) fun u hu => by
    have := hyp_nine_pos hu.1.le hu.2
    norm_num at this ⊢
    exact this

/-! ### Fourteenth powers -/

private theorem omega_seven_sq_lt : omega 7 ^ 2 < (16 * 3.14159265358979323847 ^ 3 / 105) ^ 2 := by
  have h1 := Real.pi_lt_d20
  have h2 := Real.pi_pos
  rw [omega_seven]
  gcongr

private theorem mul_pow_lt {c m : ℝ} (hc : 0 < c)
    (h : c * (6.9879320006 ^ 14 * (16 * 3.14159265358979323847 ^ 3 / 105) ^ 2) < m) :
    c * (besselZero 7 ^ 14 * omega 7 ^ 2) < m := by
  refine lt_trans ?_ h
  have h1 := besselZero_seven.2
  have h2 := besselZero_pos (n := 7) (by norm_num)
  have h3 := omega_seven_sq_lt
  have h4 := omega_pos 7
  gcongr

/-- The number of Theorem 6.1: `(1 - 6·10⁻⁸)⁷ j¹⁴ ω² < 8.72345852¹⁴`. -/
theorem number_6_1 : (1 - 6e-8) ^ 7 * (besselZero 7 ^ 14 * omega 7 ^ 2) < (8.72345852 : ℝ) ^ 14 :=
  mul_pow_lt (by norm_num) (by norm_num)

/-- The number of the example after Proposition 6.5. -/
theorem number_6_5 : (1 - (1 / 1000) / (7 + 2 / 10)) ^ 7 * (besselZero 7 ^ 14 * omega 7 ^ 2) <
    (8.72286 : ℝ) ^ 14 := mul_pow_lt (by norm_num) (by norm_num)

/-- The first number of the table of Theorem 7.1: `d = 1/2`. -/
theorem number_7_1_half : (1 / 2) ^ 2 * (besselZero 7 ^ 14 * omega 7 ^ 2) < (7.9011 : ℝ) ^ 14 :=
  mul_pow_lt (by norm_num) (by norm_num)

/-- The second number of the table of Theorem 7.1: `d = 16/27`. -/
theorem number_7_1_conifold :
    (16 / 27) ^ 2 * (besselZero 7 ^ 14 * omega 7 ^ 2) < (8.0952 : ℝ) ^ 14 :=
  mul_pow_lt (by norm_num) (by norm_num)

/-! ### The constant of the inequality of Cheng -/

private theorem horner_cheng :
    horner (7 / 2) (0.99 * sqLo * 1.657857 ^ 2 / 4) 30 0 + 1 / 10 ^ 20 < 0 := by decide +kernel

/-- `2 j_{5/2} < √0.99 · j · D₀` with `D₀ = 1.657857`. -/
theorem besselZero_five_lt : (2 * besselZero 5) ^ 2 < 0.99 * besselZero 7 ^ 2 * 1.657857 ^ 2 := by
  by_contra! h
  have h1 := sqLo_lt
  have h2 := besselZero_pos (n := 5) (by norm_num)
  have h3 := besselZero_pos (n := 7) (by norm_num)
  set r := √0.99 * besselZero 7 * 1.657857 / 2 with hr
  have h4 : r ^ 2 = 0.99 * besselZero 7 ^ 2 * 1.657857 ^ 2 / 4 := by
    rw [hr, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h5 : r ≤ besselZero 5 := by
    refine le_of_sq_le_sq ?_ h2.le
    rw [h4]
    linarith
  have h6 : 0 ≤ radialBessel 7 r := by
    rcases h5.lt_or_eq with h6 | h6
    · exact (radialBessel_add_two_pos (n := 5) (by norm_num) (by positivity) h6).le
    · rw [h6]
      exact (radialBessel_add_two_besselZero (n := 5) (by norm_num)).ge
  rw [radialBessel_eq_hyp (by norm_num), h4] at h6
  have h7 : hyp (7 / 2) (0.99 * besselZero 7 ^ 2 * 1.657857 ^ 2 / 4) ≤
      hyp (7 / 2) ((0.99 * sqLo * 1.657857 ^ 2 / 4 : ℚ) : ℝ) := by
    have h0 : (0 : ℝ) ≤ sqLo := by
      rw [sqLo]
      norm_num
    refine strictAntiOn_hyp_seven.antitoneOn ⟨?_, ?_⟩ ⟨by positivity, by nlinarith⟩ ?_
    · push_cast
      positivity
    · push_cast
      nlinarith
    · push_cast
      gcongr
  have h8 := hyp_le (c := 7 / 2) (u := 0.99 * sqLo * 1.657857 ^ 2 / 4) (by norm_num) (by
    rw [sqLo]
    norm_num [abs_of_pos])
  have h9 : ((horner (7 / 2) (0.99 * sqLo * 1.657857 ^ 2 / 4) 30 0 + 1 / 10 ^ 20 : ℚ) : ℝ) < 0 := by
    exact_mod_cast horner_cheng
  push_cast at h6 h7 h8 h9
  linarith

end RicciFlat
