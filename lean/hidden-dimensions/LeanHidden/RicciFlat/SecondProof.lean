import LeanHidden.RicciFlat.Weight

/-!
# Remark 6.4: the second proof of Lemma 6.3

Context: pure mathematics (analysis of one variable). With `u = s⁷` the claim (6.3) is equivalent to
`Q(s) = G (F + a/2) + (a²/14) u (1 - u) (2 - u) ≥ 0`. This is clear where `F ≥ -a/2`. Near `s = 1`,
with `t = 1 - s`, `Q = a² t³ (7/12 (j² - 42) + O(t))`, and `Q` is enclosed by polynomials in `t`.

The paper takes one Taylor polynomial of degree `40` and interval arithmetic. Here the enclosures
have low degree and come from the differential equations `g' = -φ (1 - t)⁶`, `φ' = j² g / (1 - t)⁶`
for `φ(t) = F(1 - t)/a` and `g(t) = G(1 - t)/a`: from `φ ≥ -1` one gets in turn upper and lower
bounds for `g`, `φ`, `g`, `φ`, `g` on `[0, 2/15]`. The first proof (`lemma_6_3`) is not used, and
this file does not import it.

## Main statements

* `claim_iff`: (6.3) is equivalent to `Q ≥ 0`.
* `remQ_nonneg_of_le`: `Q ≥ 0` where `F ≥ -a/2`.
* `isBigO_remQ`: the expansion at `s = 1`.
* `remQ_nonneg`: `Q ≥ 0` on `[0, 1]`.
* `remark_6_4`: all of this together; `lemma_6_3_second`: Lemma 6.3 from it.
-/

open MeasureTheory Set MetricMeasure Filter Asymptotics
open scoped Topology

noncomputable section

namespace RicciFlat

/-- `Q = G (F + a/2) + (a²/14) u (1 - u) (2 - u)` with `u = s⁷`. -/
def remQ (s : ℝ) : ℝ :=
  radG s * (radF s + cutA / 2) + cutA ^ 2 / 14 * (s ^ 7 * (1 - s ^ 7) * (2 - s ^ 7))

/-- **(6.3) is equivalent to `Q ≥ 0`.** Here `x = 1 - s⁷`, `y = (F + a)/a` and `Y = 7 |E| / a`, and
(6.3) is `2 y (x - Y) + Y ≥ x³`. -/
theorem claim_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s ^ 7) ^ 3 ≤ 2 * ((radF s + cutA) / cutA) * ((1 - s ^ 7) - 7 * |radE s| / cutA) +
      7 * |radE s| / cutA ↔ 0 ≤ remQ s := by
  have ha := cutA_pos
  have h1 : 2 * ((radF s + cutA) / cutA) * ((1 - s ^ 7) - 7 * |radE s| / cutA) +
      7 * |radE s| / cutA - (1 - s ^ 7) ^ 3 = 14 / cutA ^ 2 * remQ s := by
    rw [abs_radE_eq hs, remQ]
    field_simp
    ring
  rw [← sub_nonneg, h1]
  exact mul_nonneg_iff_of_pos_left (by positivity)

/-- `Q ≥ 0` where `F ≥ -a/2`. -/
theorem remQ_nonneg_of_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : -(cutA / 2) ≤ radF s) :
    0 ≤ remQ s := by
  have h1 := radG_nonneg hs
  have h2 : s ^ 7 ≤ 1 := pow_le_one₀ hs.1 hs.2
  have h3 : 0 ≤ s ^ 7 := pow_nonneg hs.1 7
  have h4 : 0 ≤ radF s + cutA / 2 := by linarith
  have h5 : 0 ≤ 1 - s ^ 7 := by linarith
  have h6 : 0 ≤ 2 - s ^ 7 := by linarith
  rw [remQ]
  positivity

/-! ### The functions near `s = 1` -/

/-- `φ(t) = F(1 - t) / a`. -/
private def phi (t : ℝ) : ℝ := radF (1 - t) / cutA

/-- `g(t) = G(1 - t) / a`. -/
private def gee (t : ℝ) : ℝ := radG (1 - t) / cutA

private theorem phi_zero : phi 0 = -1 := by
  have ha := cutA_pos.ne'
  rw [phi, sub_zero, show radF 1 = -cutA by rw [cutA, neg_neg], neg_div, div_self ha]

private theorem gee_zero : gee 0 = 0 := by rw [gee, sub_zero, radG_one, zero_div]

private theorem hasDerivAt_phi {t : ℝ} (ht : t < 1) :
    HasDerivAt phi (besselZero 7 ^ 2 * gee t / (1 - t) ^ 6) t := by
  have h1 : (1 - t) ≠ 0 := (sub_pos.2 ht).ne'
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  refine (((hasDerivAt_radF h1).comp t h2).div_const cutA).congr_deriv ?_
  rw [gee]
  ring

private theorem hasDerivAt_gee (t : ℝ) : HasDerivAt gee (-(phi t * (1 - t) ^ 6)) t := by
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  refine (((hasDerivAt_radG (1 - t)).comp t h2).div_const cutA).congr_deriv ?_
  rw [phi]
  ring

private theorem neg_one_le_phi {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : -1 ≤ phi t := by
  have h1 := radF_add_cutA_nonneg (s := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [phi, le_div_iff₀ cutA_pos]
  linarith

private theorem gee_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ gee t :=
  div_nonneg (radG_nonneg ⟨by linarith [ht.2], by linarith [ht.1]⟩) cutA_pos.le

private theorem remQ_eq (t : ℝ) : remQ (1 - t) = cutA ^ 2 *
    (gee t * (phi t + 1 / 2) + (1 - t) ^ 7 * (1 - (1 - t) ^ 7) * (2 - (1 - t) ^ 7) / 14) := by
  have ha := cutA_pos.ne'
  rw [remQ, gee, phi]
  field_simp

/-! ### The expansion at `s = 1` -/

/-- If `f' = O(t^k)` at `0` and `f(0) = 0`, then `f = O(t^{k+1})`. -/
private theorem isBigO_of_deriv {f f' : ℝ → ℝ} {k : ℕ} (hf : ∀ᶠ t in 𝓝 0, HasDerivAt f (f' t) t)
    (h0 : f 0 = 0) (h : f' =O[𝓝 0] fun t => t ^ k) : f =O[𝓝 0] fun t => t ^ (k + 1) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and hC.bound)
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds 0 hε] with t ht
  have ht' : |t| < ε := by simpa using ht
  have h2 : ∀ x ∈ Icc (-|t|) |t|, HasDerivWithinAt f (f' x) (Icc (-|t|) |t|) x := fun x hx =>
    (h1 x (by simpa using (abs_le.2 hx).trans_lt ht')).1.hasDerivWithinAt
  have h3 : ∀ x ∈ Icc (-|t|) |t|, ‖f' x‖ ≤ C * |t| ^ k := fun x hx => by
    have hx' : |x| ≤ |t| := abs_le.2 hx
    refine (h1 x (by simpa using hx'.trans_lt ht')).2.trans ?_
    rw [Real.norm_eq_abs, abs_pow]
    gcongr
  have h4 := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le h2 h3
    (x := 0) (y := t) ⟨by simp, abs_nonneg _⟩ ⟨neg_abs_le t, le_abs_self t⟩
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs t] at h4
  rw [Real.norm_eq_abs (t ^ (k + 1)), abs_pow, pow_succ, ← mul_assoc]
  exact h4

/-- `t^k p(t) = O(t^k)` for a continuous `p`. -/
private theorem isBigO_pow_mul {p : ℝ → ℝ} (hp : ContinuousAt p 0) (k : ℕ) :
    (fun t => t ^ k * p t) =O[𝓝 0] fun t => t ^ k := by
  simpa using (isBigO_refl (fun t : ℝ => t ^ k) (𝓝 0)).mul (hp.tendsto.isBigO_one ℝ)

/-- A factor that is continuous does not change `O(t^k)`. -/
private theorem isBigO_mul_right {f p : ℝ → ℝ} {k : ℕ} (hf : f =O[𝓝 0] fun t => t ^ k)
    (hp : ContinuousAt p 0) : (fun t => f t * p t) =O[𝓝 0] fun t => t ^ k := by
  simpa using hf.mul (hp.tendsto.isBigO_one ℝ)

private theorem lt_one_nhds : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := eventually_lt_nhds zero_lt_one

/-- `φ = -1 + O(t)`. -/
private theorem isBigO_phi_one : (fun t => phi t + 1) =O[𝓝 0] fun t => t ^ 1 := by
  have h := (hasDerivAt_phi zero_lt_one).isBigO_sub
  simpa [phi_zero] using h

/-- `g = t + O(t²)`. -/
private theorem isBigO_gee_two : (fun t => gee t - t) =O[𝓝 0] fun t => t ^ 2 := by
  refine isBigO_of_deriv (f' := fun t => -(phi t * (1 - t) ^ 6) - 1) (.of_forall fun t =>
    (hasDerivAt_gee t).fun_sub (hasDerivAt_id' t)) (by simp [gee_zero]) ?_
  have h1 := isBigO_mul_right (p := fun t => -(1 - t) ^ 6) isBigO_phi_one (by fun_prop)
  have h2 := isBigO_pow_mul (p := fun t : ℝ => t ^ 5 - 6 * t ^ 4 + 15 * t ^ 3 - 20 * t ^ 2 +
    15 * t - 6) (by fun_prop) 1
  refine (h1.add h2).congr_left fun t => ?_
  ring

/-- `φ = -1 + j² t²/2 + O(t³)`. -/
private theorem isBigO_phi_three :
    (fun t => phi t + 1 - besselZero 7 ^ 2 * t ^ 2 / 2) =O[𝓝 0] fun t => t ^ 3 := by
  refine isBigO_of_deriv (f' := fun t => besselZero 7 ^ 2 * gee t / (1 - t) ^ 6 -
    besselZero 7 ^ 2 * t) ?_ (by simp [phi_zero]) ?_
  · filter_upwards [lt_one_nhds] with t ht
    refine (((hasDerivAt_phi ht).add_const 1).fun_sub
      (((hasDerivAt_pow 2 t).const_mul (besselZero 7 ^ 2)).div_const 2)).congr_deriv ?_
    norm_num
    ring
  have h0 : ((1 : ℝ) - 0) ^ 6 ≠ 0 := by norm_num
  have h1 := isBigO_mul_right (p := fun t => besselZero 7 ^ 2 / (1 - t) ^ 6) isBigO_gee_two
    (by fun_prop (disch := exact h0))
  have h2 := isBigO_pow_mul (p := fun t : ℝ => besselZero 7 ^ 2 * (6 - 15 * t + 20 * t ^ 2 -
    15 * t ^ 3 + 6 * t ^ 4 - t ^ 5) / (1 - t) ^ 6) (by fun_prop (disch := exact h0)) 2
  refine (h1.add h2).congr' ?_ .rfl
  filter_upwards [lt_one_nhds] with t ht
  have h3 : (1 - t) ≠ 0 := (sub_pos.2 ht).ne'
  field_simp
  ring

/-- `g = t - 3 t² + (5 - j²/6) t³ + O(t⁴)`. -/
private theorem isBigO_gee_four :
    (fun t => gee t - (t - 3 * t ^ 2 + (5 - besselZero 7 ^ 2 / 6) * t ^ 3)) =O[𝓝 0]
      fun t => t ^ 4 := by
  refine isBigO_of_deriv (f' := fun t => -(phi t * (1 - t) ^ 6) -
    (1 - 6 * t + (15 - besselZero 7 ^ 2 / 2) * t ^ 2)) (.of_forall fun t => ?_)
      (by simp [gee_zero]) ?_
  · refine ((hasDerivAt_gee t).fun_sub (((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).const_mul
      3)).fun_add ((hasDerivAt_pow 3 t).const_mul (5 - besselZero 7 ^ 2 / 6)))).congr_deriv ?_
    norm_num
    ring
  have h1 := isBigO_mul_right (p := fun t => -(1 - t) ^ 6) isBigO_phi_three (by fun_prop)
  have h2 := isBigO_pow_mul (p := fun t : ℝ => 3 * besselZero 7 ^ 2 - 20 +
    (15 - 15 * besselZero 7 ^ 2 / 2) * t + (10 * besselZero 7 ^ 2 - 6) * t ^ 2 +
    (1 - 15 * besselZero 7 ^ 2 / 2) * t ^ 3 + 3 * besselZero 7 ^ 2 * t ^ 4 -
    besselZero 7 ^ 2 / 2 * t ^ 5) (by fun_prop) 3
  refine (h1.add h2).congr_left fun t => ?_
  ring

/-- The polynomial part of the expansion. -/
private theorem isBigO_polynomial (J : ℝ) :
    (fun t : ℝ => (t - 3 * t ^ 2 + (5 - J / 6) * t ^ 3) * (-(1 / 2) + J * t ^ 2 / 2) +
      (1 - t) ^ 7 * (1 - (1 - t) ^ 7) * (2 - (1 - t) ^ 7) / 14 - t ^ 3 * (7 / 12 * (J - 42)))
        =O[𝓝 0] fun t => t ^ 4 := by
  have h1 := isBigO_pow_mul (p := fun t : ℝ => -(3 * J - 436) / 2 -
    (J ^ 2 - 30 * J + 12330) / 12 * t + 6467 / 2 * t ^ 2 - 52993 / 7 * t ^ 3 + 27783 / 2 * t ^ 4 -
    20566 * t ^ 5) (Continuous.continuousAt (by fun_prop)) 4
  have h2 := isBigO_pow_mul (p := fun t : ℝ => t ^ 6 * (49959 / 2 - 25116 * t +
    41951 / 2 * t ^ 2 - 14532 * t ^ 3 + 16611 / 2 * t ^ 4 - 3876 * t ^ 5))
    (Continuous.continuousAt (by fun_prop)) 4
  have h3 := isBigO_pow_mul (p := fun t : ℝ => t ^ 12 * (2907 / 2 - 855 / 2 * t + 95 * t ^ 2 -
    15 * t ^ 3 + 3 / 2 * t ^ 4 - 1 / 14 * t ^ 5)) (Continuous.continuousAt (by fun_prop)) 4
  refine ((h1.add h2).add h3).congr_left fun t => ?_
  ring

/-- **The expansion at `s = 1`**: `Q(1 - t) = a² t³ (7/12 (j² - 42) + O(t))`. -/
theorem isBigO_remQ : (fun t => remQ (1 - t) -
    cutA ^ 2 * t ^ 3 * (7 / 12 * (besselZero 7 ^ 2 - 42))) =O[𝓝 0] fun t => t ^ 4 := by
  have h1 : gee =O[𝓝 0] fun t => t ^ 1 := by
    simpa [gee_zero] using (hasDerivAt_gee 0).isBigO_sub
  have h2 := h1.mul isBigO_phi_three
  have h3 := isBigO_mul_right (p := fun t => -(1 / 2) + besselZero 7 ^ 2 * t ^ 2 / 2)
    isBigO_gee_four (by fun_prop)
  have h5 : (fun t => gee t * (phi t + 1 - besselZero 7 ^ 2 * t ^ 2 / 2)) =O[𝓝 0]
      fun t => t ^ 4 := h2.congr_right fun t => by ring
  refine (((h5.add h3).add (isBigO_polynomial (besselZero 7 ^ 2))).const_mul_left
    (cutA ^ 2)).congr_left fun t => ?_
  rw [remQ_eq]
  ring

/-! ### The enclosures near `s = 1` -/

/-- A function with the larger derivative and the larger value at `0` is larger. -/
private theorem le_of_deriv_le {f h f' h' : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (hh : ∀ t ∈ Icc 0 T, HasDerivAt h (h' t) t)
    (h0 : f 0 ≤ h 0) (hle : ∀ t ∈ Icc 0 T, f' t ≤ h' t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    f t ≤ h t := by
  have h1 : MonotoneOn (fun t => h t - f t) (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun x hx => ((hh x hx).fun_sub (hf x hx)).continuousAt.continuousWithinAt)
      (fun x hx => ?_) fun x hx => ?_
    · exact ((hh x (interior_subset hx)).fun_sub
        (hf x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · rw [((hh x (interior_subset hx)).fun_sub (hf x (interior_subset hx))).deriv]
      exact sub_nonneg.2 (hle x (interior_subset hx))
  have h2 := h1 (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  simp only at h2
  linarith

private theorem sq_mem : 48.83 ≤ besselZero 7 ^ 2 ∧ besselZero 7 ^ 2 ≤ 48.84 := by
  have h1 := sqLo_lt
  have h2 := lt_sqHi
  rw [sqLo] at h1
  rw [sqHi] at h2
  norm_num at h1 h2 ⊢
  constructor <;> linarith

variable {t : ℝ}

/-- Step 1: `g ≤ (1 - (1 - t)⁷) / 7`. -/
private theorem gee_le_one (ht : t ∈ Icc (0 : ℝ) (2 / 15)) : gee t ≤ (1 - (1 - t) ^ 7) / 7 := by
  refine le_of_deriv_le (h' := fun t => (1 - t) ^ 6) (h := fun t => (1 - (1 - t) ^ 7) / 7)
    (fun t _ => hasDerivAt_gee t) (fun t _ => ?_) (by simp [gee_zero]) (fun t ht => ?_) ht
  · refine (((((hasDerivAt_id' t).const_sub 1).fun_pow 7).const_sub 1).div_const 7).congr_deriv ?_
    norm_num
  · have h1 := neg_one_le_phi ⟨ht.1, ht.2.trans (by norm_num)⟩
    have h2 : 0 ≤ (1 - t) ^ 6 := by positivity
    nlinarith

/-- Step 2: `φ ≤ -1 + 24.42 t² + 81.4 t³`. -/
private theorem phi_le (ht : t ∈ Icc (0 : ℝ) (2 / 15)) :
    phi t ≤ -1 + 1221 / 50 * t ^ 2 + 407 / 5 * t ^ 3 := by
  refine le_of_deriv_le (h' := fun t => 1221 / 25 * t + 1221 / 5 * t ^ 2)
    (h := fun t => -1 + 1221 / 50 * t ^ 2 + 407 / 5 * t ^ 3)
    (fun t ht => hasDerivAt_phi (ht.2.trans_lt (by norm_num))) (fun t _ => ?_)
    (by simp [phi_zero]) (fun t ht => ?_) ht
  · refine ((((hasDerivAt_pow 2 t).const_mul _).const_add _).fun_add
      ((hasDerivAt_pow 3 t).const_mul _)).congr_deriv ?_
    norm_num
    ring
  · have h1 : t < 1 := ht.2.trans_lt (by norm_num)
    have h2 : 0 < (1 - t) ^ 6 := pow_pos (sub_pos.2 h1) 6
    have h3 := gee_le_one ht
    have h4 := gee_nonneg ⟨ht.1, h1.le⟩
    rw [div_le_iff₀ h2]
    have h5 : besselZero 7 ^ 2 * gee t ≤ 48.84 * ((1 - (1 - t) ^ 7) / 7) :=
      mul_le_mul sq_mem.2 h3 h4 (by norm_num)
    refine h5.trans ?_
    obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ y = 2 / 15 - t := ⟨_, sub_nonneg.2 ht.2, rfl⟩
    have h6 : (1221 / 25 * t + 1221 / 5 * t ^ 2) * (1 - t) ^ 6 -
        48.84 * ((1 - (1 - t) ^ 7) / 7) = t ^ 2 * (556318125 / 32 * (2 / 15 - t) ^ 6 +
        1298075625 / 16 * t * (2 / 15 - t) ^ 5 + 4932687375 / 32 * t ^ 2 * (2 / 15 - t) ^ 4 +
        1209394395 / 8 * t ^ 3 * (2 / 15 - t) ^ 3 + 2539502955 / 32 * t ^ 4 * (2 / 15 - t) ^ 2 +
        11442087459 / 560 * t ^ 5 * (2 / 15 - t) + 2067161547 / 1120 * t ^ 6) := by ring
    have h7 := ht.1
    rw [← sub_nonneg, h6]
    positivity

/-- Step 3: `g ≥ t - 3 t² - 4 t³`. -/
private theorem le_gee (ht : t ∈ Icc (0 : ℝ) (2 / 15)) : t - 3 * t ^ 2 - 4 * t ^ 3 ≤ gee t := by
  refine le_of_deriv_le (f' := fun t => 1 - 6 * t - 12 * t ^ 2)
    (f := fun t => t - 3 * t ^ 2 - 4 * t ^ 3) (fun t _ => ?_) (fun t _ => hasDerivAt_gee t)
    (by simp [gee_zero]) (fun t ht => ?_) ht
  · refine (((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).const_mul 3)).fun_sub
      ((hasDerivAt_pow 3 t).const_mul 4)).congr_deriv ?_
    norm_num
    ring
  · have h1 := phi_le ht
    have h2 : 0 ≤ (1 - t) ^ 6 := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    refine le_trans ?_ (neg_le_neg h3)
    obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ y = 2 / 15 - t := ⟨_, sub_nonneg.2 ht.2, rfl⟩
    have h6 : -((-1 + 1221 / 50 * t ^ 2 + 407 / 5 * t ^ 3) * (1 - t) ^ 6) -
        (1 - 6 * t - 12 * t ^ 2) = t ^ 2 * (881634375 / 256 * (2 / 15 - t) ^ 7 +
        8227220625 / 256 * t * (2 / 15 - t) ^ 6 + 31681884375 / 256 * t ^ 2 * (2 / 15 - t) ^ 5 +
        65260049625 / 256 * t ^ 3 * (2 / 15 - t) ^ 4 +
        78044935725 / 256 * t ^ 4 * (2 / 15 - t) ^ 3 +
        54483893163 / 256 * t ^ 5 * (2 / 15 - t) ^ 2 + 103282648713 / 1280 * t ^ 6 * (2 / 15 - t) +
        16468999831 / 1280 * t ^ 7) := by ring
    have h7 := ht.1
    rw [← sub_nonneg, h6]
    positivity

/-- Step 4: `φ ≥ -1 + 24.415 t² + 28 t³`. -/
private theorem le_phi (ht : t ∈ Icc (0 : ℝ) (2 / 15)) :
    -1 + 4883 / 200 * t ^ 2 + 28 * t ^ 3 ≤ phi t := by
  refine le_of_deriv_le (f' := fun t => 4883 / 100 * t + 84 * t ^ 2)
    (f := fun t => -1 + 4883 / 200 * t ^ 2 + 28 * t ^ 3) (fun t _ => ?_)
    (fun t ht => hasDerivAt_phi (ht.2.trans_lt (by norm_num))) (by simp [phi_zero])
    (fun t ht => ?_) ht
  · refine ((((hasDerivAt_pow 2 t).const_mul _).const_add _).fun_add
      ((hasDerivAt_pow 3 t).const_mul _)).congr_deriv ?_
    norm_num
    ring
  · have h1 : t < 1 := ht.2.trans_lt (by norm_num)
    have h2 : 0 < (1 - t) ^ 6 := pow_pos (sub_pos.2 h1) 6
    have h4 := gee_nonneg ⟨ht.1, h1.le⟩
    rw [le_div_iff₀ h2]
    have h5 : 48.83 * (t - 3 * t ^ 2 - 4 * t ^ 3) ≤ besselZero 7 ^ 2 * gee t :=
      (mul_le_mul_of_nonneg_left (le_gee ht) (by norm_num)).trans
        (mul_le_mul_of_nonneg_right sq_mem.1 h4)
    refine le_trans ?_ h5
    obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ y = 2 / 15 - t := ⟨_, sub_nonneg.2 ht.2, rfl⟩
    have h6 : 48.83 * (t - 3 * t ^ 2 - 4 * t ^ 3) - (4883 / 100 * t + 84 * t ^ 2) * (1 - t) ^ 6 =
        t ^ 2 * (2847200625 / 256 * (2 / 15 - t) ^ 6 + 1813600125 / 32 * t * (2 / 15 - t) ^ 5 +
        29606441625 / 256 * t ^ 2 * (2 / 15 - t) ^ 4 + 1899006525 / 16 * t ^ 3 * (2 / 15 - t) ^ 3 +
        15879738987 / 256 * t ^ 4 * (2 / 15 - t) ^ 2 + 2233127469 / 160 * t ^ 5 * (2 / 15 - t) +
        662533047 / 1280 * t ^ 6) := by ring
    have h7 := ht.1
    rw [← sub_nonneg, h6]
    positivity

/-- Step 5: `g ≤ t - 3 t² + t³`. -/
private theorem gee_le (ht : t ∈ Icc (0 : ℝ) (2 / 15)) : gee t ≤ t - 3 * t ^ 2 + t ^ 3 := by
  refine le_of_deriv_le (h' := fun t => 1 - 6 * t + 3 * t ^ 2)
    (h := fun t => t - 3 * t ^ 2 + t ^ 3) (fun t _ => hasDerivAt_gee t) (fun t _ => ?_)
    (by simp [gee_zero]) (fun t ht => ?_) ht
  · refine (((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).const_mul 3)).fun_add
      (hasDerivAt_pow 3 t)).congr_deriv ?_
    norm_num
    ring
  · have h1 := le_phi ht
    have h2 : 0 ≤ (1 - t) ^ 6 := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    refine (neg_le_neg h3).trans ?_
    obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ y = 2 / 15 - t := ⟨_, sub_nonneg.2 ht.2, rfl⟩
    have h6 : 1 - 6 * t + 3 * t ^ 2 - -((-1 + 4883 / 200 * t ^ 2 + 28 * t ^ 3) * (1 - t) ^ 6) =
        t ^ 2 * (16969753125 / 1024 * (2 / 15 - t) ^ 7 +
        100838469375 / 1024 * t * (2 / 15 - t) ^ 6 +
        253118368125 / 1024 * t ^ 2 * (2 / 15 - t) ^ 5 +
        346754307375 / 1024 * t ^ 3 * (2 / 15 - t) ^ 4 +
        278577433575 / 1024 * t ^ 4 * (2 / 15 - t) ^ 3 +
        130193666901 / 1024 * t ^ 5 * (2 / 15 - t) ^ 2 +
        161609317971 / 5120 * t ^ 6 * (2 / 15 - t) + 16005017201 / 5120 * t ^ 7) := by ring
    have h7 := ht.1
    rw [← sub_nonneg, h6]
    positivity

/-- Step 6: the polynomial in `t`, divided by `t³`, is positive on `[0, 2/15]`. -/
private theorem polynomial_nonneg (ht : t ∈ Icc (0 : ℝ) (2 / 15)) :
    0 ≤ (t - 3 * t ^ 2 + t ^ 3) * (-1 + 4883 / 200 * t ^ 2 + 28 * t ^ 3 + 1 / 2) +
      (1 - t) ^ 7 * (1 - (1 - t) ^ 7) * (2 - (1 - t) ^ 7) / 14 := by
  obtain ⟨h0, h1⟩ := ht
  have h2 : (t - 3 * t ^ 2 + t ^ 3) * (-1 + 4883 / 200 * t ^ 2 + 28 * t ^ 3 + 1 / 2) +
      (1 - t) ^ 7 * (1 - (1 - t) ^ 7) * (2 - (1 - t) ^ 7) / 14 =
      t ^ 3 * (383 / 200 + t * (34551 / 200 - 217417 / 200 * t) +
        t ^ 3 * (6523 / 2 - 52993 / 7 * t) + t ^ 5 * (27783 / 2 - 20566 * t) +
        t ^ 7 * (49959 / 2 - 25116 * t) + t ^ 9 * (41951 / 2 - 14532 * t) +
        t ^ 11 * (16611 / 2 - 3876 * t) + t ^ 13 * (2907 / 2 - 855 / 2 * t) +
        t ^ 15 * (95 - 15 * t) + t ^ 17 * (3 / 2 - 1 / 14 * t)) := by ring
  have a1 : 0 ≤ 34551 / 200 - 217417 / 200 * t := by linarith
  have a2 : 0 ≤ 6523 / 2 - 52993 / 7 * t := by linarith
  have a3 : 0 ≤ 27783 / 2 - 20566 * t := by linarith
  have a4 : 0 ≤ 49959 / 2 - 25116 * t := by linarith
  have a5 : 0 ≤ 41951 / 2 - 14532 * t := by linarith
  have a6 : 0 ≤ 16611 / 2 - 3876 * t := by linarith
  have a7 : 0 ≤ 2907 / 2 - 855 / 2 * t := by linarith
  have a8 : 0 ≤ 95 - 15 * t := by linarith
  have a9 : 0 ≤ 3 / 2 - 1 / 14 * t := by linarith
  rw [h2]
  positivity

private theorem check_middle : 0 ≤ lowF (13 / 15) + lowA / 2 := by decide +kernel

/-- `F(13/15) ≥ -a/2`. -/
private theorem le_radF_middle : -(cutA / 2) ≤ radF (13 / 15) := by
  have h1 := (radF_mem (s := 13 / 15) (by norm_num) (by norm_num) (by
    rw [sqHi, sqLo]
    norm_num)).1
  have h2 := cutA_mem.1
  have h3 := cutA_pos
  push_cast at h1
  have h4 : (0 : ℝ) ≤ ((lowF (13 / 15) + lowA / 2 : ℚ) : ℝ) := by exact_mod_cast check_middle
  push_cast at h4
  linarith

/-- **`Q ≥ 0` on `[0, 1]`**: the second proof. -/
theorem remQ_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ remQ s := by
  rcases le_or_gt (-(cutA / 2)) (radF s) with h | h
  · exact remQ_nonneg_of_le hs h
  have h1 : 13 / 15 < s := by
    by_contra! h2
    have h3 := strictAntiOn_radF.antitoneOn hs ⟨by norm_num, by norm_num⟩ h2
    linarith [le_radF_middle]
  obtain ⟨t, rfl⟩ : ∃ t, s = 1 - t := ⟨1 - s, by ring⟩
  have ht : t ∈ Icc (0 : ℝ) (2 / 15) := ⟨by linarith [hs.2], by linarith⟩
  have h2 : phi t + 1 / 2 ≤ 0 := by
    have h3 : phi t ≤ -(1 / 2) := by
      rw [phi, div_le_iff₀ cutA_pos]
      linarith
    linarith
  have h3 := le_phi ht
  have h4 := gee_le ht
  have h5 := gee_nonneg ⟨ht.1, ht.2.trans (by norm_num)⟩
  rw [remQ_eq]
  refine mul_nonneg (sq_nonneg _) ((polynomial_nonneg ht).trans (add_le_add ?_ le_rfl))
  calc (t - 3 * t ^ 2 + t ^ 3) * (-1 + 4883 / 200 * t ^ 2 + 28 * t ^ 3 + 1 / 2) ≤
        (t - 3 * t ^ 2 + t ^ 3) * (phi t + 1 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (h5.trans h4)
    _ ≤ gee t * (phi t + 1 / 2) := mul_le_mul_of_nonpos_right h4 h2

/-- **Remark 6.4.** Claim (6.3) is equivalent to `Q ≥ 0`; this is clear where `F ≥ -a/2`; near
`s = 1` one has `Q = a² t³ (7/12 (j² - 42) + O(t))` with `t = 1 - s`, and `j² > 42`; and `Q ≥ 0` on
`[0, 1]`. -/
theorem remark_6_4 :
    (∀ s ∈ Icc (0 : ℝ) 1, ((1 - s ^ 7) ^ 3 ≤ 2 * ((radF s + cutA) / cutA) *
      ((1 - s ^ 7) - 7 * |radE s| / cutA) + 7 * |radE s| / cutA ↔ 0 ≤ remQ s)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, -(cutA / 2) ≤ radF s → 0 ≤ remQ s) ∧
    ((fun t => remQ (1 - t) - cutA ^ 2 * t ^ 3 * (7 / 12 * (besselZero 7 ^ 2 - 42))) =O[𝓝 0]
      fun t => t ^ 4) ∧ 42 < besselZero 7 ^ 2 ∧
    ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ remQ s :=
  ⟨fun _ hs => claim_iff hs, fun _ hs h => remQ_nonneg_of_le hs h, isBigO_remQ,
    lt_of_lt_of_le (by norm_num) sq_mem.1, fun _ hs => remQ_nonneg hs⟩

/-- **Lemma 6.3, from the second proof.** -/
theorem lemma_6_3_second {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    κ * cutA ^ 2 / 7 * (1 - s ^ 7) ^ 3 ≤ (radF s + cutA) * radG s + κ * cutA * |radE s| := by
  have h2 : 0 ≤ (radF s + cutA) * radG s :=
    mul_nonneg (radF_add_cutA_nonneg hs) (radG_nonneg hs)
  have h3 : (radF s + cutA) * radG s + κ * cutA * |radE s| - κ * cutA ^ 2 / 7 * (1 - s ^ 7) ^ 3 =
      (1 - 2 * κ) * ((radF s + cutA) * radG s) + 2 * κ * remQ s := by
    rw [abs_radE_eq hs, remQ]
    ring
  have h4 : 0 ≤ (1 - 2 * κ) * ((radF s + cutA) * radG s) := mul_nonneg (by linarith) h2
  have h5 : 0 ≤ 2 * κ * remQ s := mul_nonneg (by linarith) (remQ_nonneg hs)
  linarith

end RicciFlat
