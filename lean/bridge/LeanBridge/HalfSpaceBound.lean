/-
Context (true and complete): pure mathematics (differential forms on a half-space and Hardy's
inequality, in Lean 4). Nothing here concerns cryptography or security.

Claim 4.10. Paper: `papers/hausel-all/hausel-all.tex`, Lemma 16.2 (`l:half`). On
`Ω = D × (0, r)` with the norms `|·|_β` of (e:beta):

* `lemma_16_2_minus`: `f = d k⁻ f + k⁻ d f` for forms of positive degree which vanish for small `s`,
  and `|s⁻¹ k⁻ f|_β' ≤ (1 - e - β')⁻¹ |f|_β` for `e ≤ 0`; `lemma_16_2_minus_zero` (in the file
  `HalfSpace.lean`) is the case of degree 0, `f = k⁻ d f`.
* `lemma_16_2_plus`: for `e ≥ 1`, `f = d k⁺ f + k⁺ d f` in positive degree, `f - π f = k⁺ d f` in
  degree 0, `|s⁻¹ k⁺ f|_β' ≤ (C₀ / β') (r₂ / r₁)^d (1 + r₂ / r) |f|_β` and
  `|π f| r₁^{d/2} r^e ≤ C₀ |f|_β`.

The estimates are Hardy's inequalities on the lines (`Geomlib/Sobolev/HardyInterval.lean`) and the
bound of the averaged cone operator in `L²(D)` (`Geomlib/Forms/ConeBound.lean`), which replaces
Lemma 16.1 of the paper. The constant is
`C₀² = 3 (1 + 4^e + 8 · 4^e 2^d (1 + C₁ ω_d)) + 4 · 4^e C₁`, with the volume `ω_d` of the unit ball
(`c₀Sq`, with `max C₁ 0` in place of `C₁`).

Differences to the paper:
* The forms are of class `C¹`, for `k⁺` up to `s = r` and up to the boundary of `D`; in the paper
  the lemma is used for smooth forms only (in the proof of Lemma 16.3).
* `D` is a convex open set in a euclidean space of any finite dimension `d`; in the paper `d = 2n`.
* The dependence on `β'` is explicit: `1 / (1 - e - β')` and `C₀ / β'`.
* The norm of a form at a point is the operator norm; it is equivalent to the euclidean one, with
  constants which depend on `d` only.
* The norms take values in `[0, ∞]`, so that the estimates need no hypothesis of finiteness.

Examples with all hypotheses are in the file `HalfSpaceExample.lean`.
-/
import LeanBridge.HalfSpace
import Geomlib.Analysis.L2Integral

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace LeanBridge.HalfSpace

/-! ### Inequalities on the interval `(0, r)` -/

section Line

/-- The weight `s^{2e-1-2t} (s/r)^{2β}`. -/
noncomputable def wt (e : ℤ) (r : ℝ) (t : ℤ) (β s : ℝ) : ℝ :=
  s ^ (2 * e - 1 - 2 * t) * (s / r) ^ (2 * β)

theorem measurable_wt (e : ℤ) (r : ℝ) (t : ℤ) (β : ℝ) : Measurable (wt e r t β) := by
  unfold wt
  fun_prop

variable {e : ℤ} {r β β' : ℝ} {N : ℝ → ℝ≥0∞}

theorem wt_eq (hr : 0 < r) (t : ℤ) {s : ℝ} (hs : 0 < s) :
    wt e r t β s = r ^ (-(2 * β)) * s ^ (2 * e - 1 - 2 * t + 2 * β : ℝ) := by
  rw [wt, Real.div_rpow hs.le hr.le, Real.rpow_neg hr.le, Real.rpow_add hs, ← Real.rpow_intCast]
  push_cast
  ring

theorem wt_nonneg (hr : 0 < r) (t : ℤ) {s : ℝ} (hs : 0 < s) : 0 ≤ wt e r t β s := by
  rw [wt]
  positivity

/-- The weight decreases if `β` increases. -/
theorem wt_anti (hr : 0 < r) (t : ℤ) {s : ℝ} (hs : s ∈ Ioo 0 r) (h : β ≤ β') :
    wt e r t β' s ≤ wt e r t β s := by
  have h1 := hs.1
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hr).2 hs.2.le) (by linarith)

theorem lintegral_wt_mono (hr : 0 < r) (h : β ≤ β') :
    ∫⁻ s in Ioo 0 r, N s ^ 2 * ENNReal.ofReal (wt e r 0 β' s) ≤
      ∫⁻ s in Ioo 0 r, N s ^ 2 * ENNReal.ofReal (wt e r 0 β s) :=
  setLIntegral_mono' measurableSet_Ioo fun s hs => by
    gcongr
    exact wt_anti hr 0 hs h

/-- Hardy's inequality with the weights of the lemma; `J s` is the interval `(0, s)` or `(s, r)`. -/
theorem hardy_wt (hr : 0 < r) {J : ℝ → Set ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ s in Ioo 0 r, (∫⁻ t in J s, N t) ^ 2 * ENNReal.ofReal (s ^ (2 * e - 3 + 2 * β' : ℝ)) ≤
      ENNReal.ofReal (c ^ 2) * ∫⁻ s in Ioo 0 r, N s ^ 2 *
        ENNReal.ofReal (s ^ (2 * e - 3 + 2 * β' + 2 : ℝ))) (hβ : β ≤ β') :
    ∫⁻ s in Ioo 0 r, (∫⁻ t in J s, N t) ^ 2 * ENNReal.ofReal (wt e r 1 β' s) ≤
      ENNReal.ofReal c ^ 2 * ∫⁻ s in Ioo 0 r, N s ^ 2 * ENNReal.ofReal (wt e r 0 β s) := by
  have h1 (s : ℝ) (hs : s ∈ Ioo 0 r) (x : ℝ≥0∞) : x * ENNReal.ofReal (wt e r 1 β' s) =
      ENNReal.ofReal (r ^ (-(2 * β'))) * (x * ENNReal.ofReal (s ^ (2 * e - 3 + 2 * β' : ℝ))) := by
    rw [wt_eq hr _ hs.1, ENNReal.ofReal_mul (by positivity), mul_left_comm]
    congr 4
    push_cast
    ring
  have h2 (s : ℝ) (hs : s ∈ Ioo 0 r) (x : ℝ≥0∞) : x * ENNReal.ofReal (wt e r 0 β' s) =
      ENNReal.ofReal (r ^ (-(2 * β'))) *
        (x * ENNReal.ofReal (s ^ (2 * e - 3 + 2 * β' + 2 : ℝ))) := by
    rw [wt_eq hr _ hs.1, ENNReal.ofReal_mul (by positivity), mul_left_comm]
    congr 4
    push_cast
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo fun s hs => h1 s hs _,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_pow hc]
  calc _ ≤ ENNReal.ofReal (r ^ (-(2 * β'))) * (ENNReal.ofReal (c ^ 2) * ∫⁻ s in Ioo 0 r, N s ^ 2 *
        ENNReal.ofReal (s ^ (2 * e - 3 + 2 * β' + 2 : ℝ))) := by gcongr
    _ = ENNReal.ofReal (c ^ 2) * ∫⁻ s in Ioo 0 r, N s ^ 2 * ENNReal.ofReal (wt e r 0 β' s) := by
        rw [setLIntegral_congr_fun measurableSet_Ioo fun s hs => h2 s hs _,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
    _ ≤ _ := mul_le_mul_right (lintegral_wt_mono hr hβ) _

theorem hardy_minus (hr : 0 < r) (he : e ≤ 0) (hβ : β ≤ β') (hβ1 : β' < 1) (hN : Measurable N) :
    ∫⁻ s in Ioo 0 r, (∫⁻ t in Ioo 0 s, N t) ^ 2 * ENNReal.ofReal (wt e r 1 β' s) ≤
      ENNReal.ofReal (1 / (1 - e - β')) ^ 2 *
        ∫⁻ s in Ioo 0 r, N s ^ 2 * ENNReal.ofReal (wt e r 0 β s) := by
  have he' : (e : ℝ) ≤ 0 := by exact_mod_cast he
  have h1 : 0 < 1 - (e : ℝ) - β' := by linarith
  refine hardy_wt hr (by positivity) ?_ hβ
  have h2 := lintegral_hardy_left (a := 2 * e - 3 + 2 * β') (by linarith) hN r
  rwa [show 4 / (2 * (e : ℝ) - 3 + 2 * β' + 1) ^ 2 = (1 / (1 - e - β')) ^ 2 by
    rw [show 2 * (e : ℝ) - 3 + 2 * β' + 1 = -(2 * (1 - e - β')) by ring]
    field_simp
    norm_num] at h2

theorem hardy_plus (hr : 0 < r) (he : 1 ≤ e) (hβ : β ≤ β') (hβ0 : 0 < β') (hN : Measurable N) :
    ∫⁻ s in Ioo 0 r, (∫⁻ t in Ioo s r, N t) ^ 2 * ENNReal.ofReal (wt e r 1 β' s) ≤
      ENNReal.ofReal (1 / β') ^ 2 *
        ∫⁻ s in Ioo 0 r, N s ^ 2 * ENNReal.ofReal (wt e r 0 β s) := by
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  refine hardy_wt hr (by positivity) ?_ hβ
  refine (lintegral_hardy_right (a := 2 * e - 3 + 2 * β') (by linarith) hN r).trans ?_
  gcongr
  rw [show 2 * (e : ℝ) - 3 + 2 * β' + 1 = 2 * (e - 1 + β') by ring, mul_pow, div_pow, one_pow]
  rw [div_le_div_iff₀ (by have : 0 < e - 1 + β' := by linarith
                          positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 he') hβ0.le, sq_nonneg ((e : ℝ) - 1)]

/-- On `(r/2, r)` the weight is at least `(r/2)^{2e-1} / 4`. -/
theorem one_le_wt (hr : 0 < r) (he : 1 ≤ e) (hβ0 : 0 ≤ β) (hβ1 : β < 1) {s : ℝ}
    (hs : s ∈ Ioo (r / 2) r) : 1 ≤ 4 * (2 / r) ^ (2 * e - 1) * wt e r 0 β s := by
  have h0 : 0 < s := (half_pos hr).trans hs.1
  have h1 : (1 : ℝ) / 4 ≤ (s / r) ^ (2 * β) := by
    calc (1 : ℝ) / 4 = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (1 / 2 : ℝ) ^ (2 * β) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ ≤ _ := by
          refine Real.rpow_le_rpow (by norm_num) ?_ (by linarith)
          rw [div_le_div_iff₀ two_pos hr]
          linarith [hs.1]
  have h2 : 1 ≤ (2 / r) ^ (2 * e - 1) * s ^ (2 * e - 1) := by
    rw [← mul_zpow]
    refine one_le_zpow₀ ?_ (by omega)
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith [hs.1]
  rw [wt, mul_zero, sub_zero]
  nlinarith

theorem lintegral_half_sq_le (hr : 0 < r) (he : 1 ≤ e) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hN : Measurable N) : (∫⁻ s in Ioo (r / 2) r, N s) ^ 2 ≤
    ENNReal.ofReal (4 * (2 / r) ^ (2 * e - 2)) *
      ∫⁻ s in Ioo 0 r, N s ^ 2 * ENNReal.ofReal (wt e r 0 β s) := by
  have h1 := sq_lintegral_mul_le (volume.restrict (Ioo (r / 2) r)) (f := fun _ => 1)
    aemeasurable_const hN.aemeasurable
  simp only [one_mul, one_pow, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo] at h1
  have h2 : ∫⁻ s in Ioo (r / 2) r, N s ^ 2 ≤ ENNReal.ofReal (4 * (2 / r) ^ (2 * e - 1)) *
      ∫⁻ s in Ioo 0 r, N s ^ 2 * ENNReal.ofReal (wt e r 0 β s) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Ioo fun s hs => ?_).trans
      (lintegral_mono_set (Ioo_subset_Ioo_left (half_pos hr).le))
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 (one_le_wt hr he hβ0 hβ1 hs))
  refine (h1.trans (mul_le_mul_right h2 _)).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
  congr 2
  rw [show 2 * e - 1 = 2 * e - 2 + 1 by ring, zpow_add_one₀ (by positivity)]
  field_simp
  ring

theorem lintegral_half_wt_le (hr : 0 < r) (he : 1 ≤ e) (hβ0 : 0 < β') :
    ∫⁻ s in Ioo (r / 2) r, ENNReal.ofReal (wt e r 1 β' s) ≤ ENNReal.ofReal (r ^ (2 * e - 2)) := by
  have h1 (s : ℝ) (hs : s ∈ Ioo (r / 2) r) : wt e r 1 β' s ≤ r ^ (2 * e - 2) * (2 / r) := by
    have h0 : 0 < s := (half_pos hr).trans hs.1
    have h2 : (s / r) ^ (2 * β') ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hr).2 hs.2.le) (by linarith)
    have h3 : s ^ (2 * e - 2) ≤ r ^ (2 * e - 2) := zpow_le_zpow_left₀ (by omega) h0.le hs.2.le
    have h4 : s⁻¹ ≤ 2 / r := by
      rw [inv_eq_one_div, div_le_div_iff₀ h0 hr]
      linarith [hs.1]
    rw [wt, show 2 * e - 1 - 2 * 1 = 2 * e - 2 - 1 by ring, zpow_sub_one₀ h0.ne']
    calc _ ≤ s ^ (2 * e - 2) * s⁻¹ * 1 := by gcongr
      _ ≤ _ := by
          rw [mul_one]
          gcongr
  refine (setLIntegral_mono' measurableSet_Ioo fun s hs => ENNReal.ofReal_le_ofReal
    (h1 s hs)).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

theorem lintegral_wt_le (hr : 0 < r) (he : 1 ≤ e) (hβ0 : 0 < β') :
    ∫⁻ s in Ioo 0 r, ENNReal.ofReal (wt e r 1 β' s) ≤
      ENNReal.ofReal (r ^ (2 * e - 2) / (2 * β')) := by
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have h1 : ∫⁻ s in Ioo 0 r, ENNReal.ofReal (wt e r 1 β' s) = ENNReal.ofReal (r ^ (-(2 * β'))) *
      ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ (2 * e - 3 + 2 * β' : ℝ)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [wt_eq hr _ hs.1, ENNReal.ofReal_mul (by positivity)]
    congr 3
    push_cast
    ring
  rw [h1, lintegral_Ioo_zero_rpow (by linarith) hr.le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, ← Real.rpow_add hr, ← Real.rpow_intCast]
  have h2 : (-(2 * β') + (2 * (e : ℝ) - 3 + 2 * β' + 1)) = ((2 * e - 2 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h2]
  gcongr
  linarith

theorem add_add_sq_le (a b c : ℝ≥0∞) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + (b ^ 2 + c ^ 2)) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  rcases eq_or_ne c ⊤ with rfl | hc
  · simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift c to NNReal using hc
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b), sq_nonneg ((b : ℝ) - c), sq_nonneg ((a : ℝ) - c)]

/-- The three parts of `k⁺ f` on one line. -/
theorem line_plus (hr : 0 < r) (he : 1 ≤ e) (hβ0 : 0 ≤ β) (hβ : β ≤ β') (hβ' : 0 < β')
    (hβ1 : β' < 1) (hN : Measurable N) (C : ℝ≥0∞) :
    ∫⁻ s in Ioo 0 r, ((∫⁻ t in Ioo s r, N t) + (Ioo (r / 2) r).indicator
        (fun _ => ∫⁻ t in Ioo (r / 2) r, N t) s + C) ^ 2 * ENNReal.ofReal (wt e r 1 β' s) ≤
      3 * ((ENNReal.ofReal (1 / β') ^ 2 + ENNReal.ofReal (4 ^ e)) *
        (∫⁻ s in Ioo 0 r, N s ^ 2 * ENNReal.ofReal (wt e r 0 β s)) +
          C ^ 2 * ENNReal.ofReal (r ^ (2 * e - 2) / (2 * β'))) := by
  set I := ∫⁻ s in Ioo 0 r, N s ^ 2 * ENNReal.ofReal (wt e r 0 β s)
  set M := ∫⁻ t in Ioo (r / 2) r, N t
  have hw : Measurable fun s => ENNReal.ofReal (wt e r 1 β' s) :=
    (measurable_wt e r 1 β').ennreal_ofReal
  have hB : Measurable fun s => (Ioo (r / 2) r).indicator (fun _ => M) s ^ 2 *
      ENNReal.ofReal (wt e r 1 β' s) :=
    ((measurable_const.indicator measurableSet_Ioo).pow_const 2).mul hw
  have h1 : ∫⁻ s in Ioo 0 r, (Ioo (r / 2) r).indicator (fun _ => M) s ^ 2 *
      ENNReal.ofReal (wt e r 1 β' s) ≤ ENNReal.ofReal (4 ^ e) * I := by
    have h2 (s : ℝ) : (Ioo (r / 2) r).indicator (fun _ => M) s ^ 2 *
        ENNReal.ofReal (wt e r 1 β' s) = (Ioo (r / 2) r).indicator
          (fun s => M ^ 2 * ENNReal.ofReal (wt e r 1 β' s)) s := by
      by_cases hs : s ∈ Ioo (r / 2) r <;> simp [hs]
    simp only [h2]
    rw [setLIntegral_indicator measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioo_left (half_pos hr).le), lintegral_const_mul _ hw]
    calc _ ≤ ENNReal.ofReal (4 * (2 / r) ^ (2 * e - 2)) * I * ENNReal.ofReal (r ^ (2 * e - 2)) :=
          mul_le_mul' (lintegral_half_sq_le hr he hβ0 (hβ.trans_lt hβ1) hN)
            (lintegral_half_wt_le hr he hβ')
      _ = _ := by
          rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [mul_assoc, ← mul_zpow, div_mul_cancel₀ _ hr.ne',
            show 2 * e - 2 = 2 * (e - 1) by ring, zpow_mul, zpow_sub_one₀ (by norm_num)]
          norm_num
          ring
  have hBC : Measurable fun s => (Ioo (r / 2) r).indicator (fun _ => M) s ^ 2 *
      ENNReal.ofReal (wt e r 1 β' s) + C ^ 2 * ENNReal.ofReal (wt e r 1 β' s) :=
    hB.add (hw.const_mul _)
  calc _ ≤ ∫⁻ s in Ioo 0 r, 3 * ((∫⁻ t in Ioo s r, N t) ^ 2 * ENNReal.ofReal (wt e r 1 β' s) +
        ((Ioo (r / 2) r).indicator (fun _ => M) s ^ 2 * ENNReal.ofReal (wt e r 1 β' s) +
          C ^ 2 * ENNReal.ofReal (wt e r 1 β' s))) := by
        refine lintegral_mono fun s => ?_
        rw [← add_mul, ← add_mul, ← mul_assoc]
        exact mul_le_mul_left (add_add_sq_le _ _ _) _
    _ = 3 * ((∫⁻ s in Ioo 0 r, (∫⁻ t in Ioo s r, N t) ^ 2 * ENNReal.ofReal (wt e r 1 β' s)) +
        ((∫⁻ s in Ioo 0 r, (Ioo (r / 2) r).indicator (fun _ => M) s ^ 2 *
          ENNReal.ofReal (wt e r 1 β' s)) +
            C ^ 2 * ∫⁻ s in Ioo 0 r, ENNReal.ofReal (wt e r 1 β' s))) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ hBC,
          lintegral_add_right _ (hw.const_mul _), lintegral_const_mul _ hw]
    _ ≤ _ := by
        rw [add_mul, add_assoc]
        gcongr
        · exact hardy_plus hr he hβ hβ' hN
        · exact lintegral_wt_le hr he hβ'

end Line

/-! ### Forms -/

section Forms

variable {W E : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

/-- `|s^{-t} f|_β`, (e:beta): the square is `∫_Ω |f|² s^{2e-1-2t} (s/r)^{2β} ds dy`. -/
noncomputable def wn (e : ℤ) (D : Set W) (r : ℝ) (t : ℤ) (β : ℝ)
    (f : HS W → HS W [⋀^Fin q]→L[ℝ] E) : ℝ≥0∞ :=
  (∫⁻ x in Om D r, ‖f x‖ₑ ^ 2 *
    ENNReal.ofReal (x.snd ^ (2 * e - 1 - 2 * t) * (x.snd / r) ^ (2 * β))) ^ (1 / 2 : ℝ)

variable {D : Set W} {r : ℝ}

/-- Integrals over `Ω` are integrals over `D × (0, r)`. -/
theorem lintegral_Om (h : HS W → ℝ≥0∞) : ∫⁻ x in Om D r, h x =
    ∫⁻ p, h (WithLp.toLp 2 p) ∂((volume.restrict D).prod (volume.restrict (Ioo 0 r))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact ((WithLp.volume_preserving_toLp W ℝ).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (W × ℝ)).measurableEmbedding h (Om D r)).symm

/-- `‖f(y, s)‖`, continued by zero. -/
noncomputable def nf (D : Set W) (r : ℝ) (f : HS W → HS W [⋀^Fin q]→L[ℝ] E) (p : W × ℝ) : ℝ≥0∞ :=
  (D ×ˢ Ioo 0 r).indicator (fun p => ‖f (WithLp.toLp 2 p)‖ₑ) p

theorem nf_eq (f : HS W → HS W [⋀^Fin q]→L[ℝ] E) {y : W} (hy : y ∈ D) {s : ℝ} (hs : s ∈ Ioo 0 r) :
    nf D r f (y, s) = ‖f (WithLp.toLp 2 (y, s))‖ₑ :=
  indicator_of_mem (s := D ×ˢ Ioo 0 r) ⟨hy, hs⟩ _

variable {f : HS W → HS W [⋀^Fin q]→L[ℝ] E}

theorem measurable_nf (hD : IsOpen D) (hf : ContinuousOn f (Om D r)) : Measurable (nf D r f) := by
  classical
  have h1 : ContinuousOn (fun p : W × ℝ => ‖f (WithLp.toLp 2 p)‖ₑ) (D ×ˢ Ioo 0 r) :=
    (hf.comp (WithLp.prod_continuous_toLp 2 W ℝ).continuousOn fun p hp => hp).eNorm
  have h2 := h1.measurable_piecewise (g := fun _ => 0) continuousOn_const
    (hD.measurableSet.prod measurableSet_Ioo)
  have h3 := piecewise_eq_indicator (s := D ×ˢ Ioo 0 r) (f := fun p : W × ℝ =>
    ‖f (WithLp.toLp 2 p)‖ₑ)
  have h4 : nf D r f = _ := h3.symm
  rw [h4]
  exact h2

/-- The square of the norm of `f` as an iterated integral. -/
theorem wn_zero_eq (hD : IsOpen D) (hf : ContinuousOn f (Om D r)) (e : ℤ) (β : ℝ) :
    wn e D r 0 β f = (∫⁻ y in D, ∫⁻ s in Ioo 0 r,
      nf D r f (y, s) ^ 2 * ENNReal.ofReal (wt e r 0 β s)) ^ (1 / 2 : ℝ) := by
  have h1 : Measurable fun p : W × ℝ => nf D r f p ^ 2 * ENNReal.ofReal (wt e r 0 β p.2) :=
    ((measurable_nf hD hf).pow_const 2).mul
      ((measurable_wt e r 0 β).comp measurable_snd).ennreal_ofReal
  rw [wn, lintegral_Om, ← lintegral_prod _ h1.aemeasurable]
  congr 1
  rw [Measure.prod_restrict]
  refine setLIntegral_congr_fun (hD.measurableSet.prod measurableSet_Ioo) fun p hp => ?_
  rw [nf_eq f hp.1 hp.2]
  rfl

/-- An upper bound for the norm of `s⁻¹ g`, line by line. -/
theorem wn_one_le {m : ℕ} {g : HS W → HS W [⋀^Fin m]→L[ℝ] E} {e : ℤ} {β : ℝ} {G : W → ℝ → ℝ≥0∞}
    {K : ℝ} {I : ℝ≥0∞} (hD : IsOpen D)
    (hg : ∀ y ∈ D, ∀ s ∈ Ioo 0 r, ‖g (WithLp.toLp 2 (y, s))‖ₑ ≤ G y s)
    (hG : ∫⁻ y in D, ∫⁻ s in Ioo 0 r, G y s ^ 2 * ENNReal.ofReal (wt e r 1 β s) ≤
      ENNReal.ofReal K ^ 2 * I) : wn e D r 1 β g ≤ ENNReal.ofReal K * I ^ (1 / 2 : ℝ) := by
  have h1 : (ENNReal.ofReal K ^ 2 * I) ^ (1 / 2 : ℝ) = ENNReal.ofReal K * I ^ (1 / 2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [wn, lintegral_Om, ← h1]
  refine ENNReal.rpow_le_rpow ((lintegral_prod_le _).trans (le_trans ?_ hG)) (by norm_num)
  refine setLIntegral_mono' hD.measurableSet fun y hy =>
    setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  exact mul_le_mul_left (pow_le_pow_left (hg y hy s hs) 2) _

/-- `‖∂_s⌋f‖ ≤ ‖f‖`. -/
theorem enorm_curryLeft_le (α : HS W [⋀^Fin (q + 1)]→L[ℝ] E) :
    ‖α.curryLeft (WithLp.toLp 2 (0, 1))‖ₑ ≤ ‖α‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans_eq ?_)
  rw [WithLp.norm_toLp_snd, norm_one, mul_one, ContinuousAlternatingMap.norm_curryLeft]

/-- `‖∫_l^s f₁‖ ≤ ∫ ‖f‖` over the interval between `l` and `s`. -/
theorem enorm_lineInt_le {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E} {l : ℝ} {y : W} (hy : y ∈ D)
    {s : ℝ} {J : Set ℝ} (hJ : MeasurableSet J) (h : uIoc l s ⊆ J ∪ {r})
    (hJr : J ⊆ Ioo 0 r) :
    ‖lineInt l f (WithLp.toLp 2 (y, s))‖ₑ ≤ ∫⁻ t in J, nf D r f (y, t) := by
  have h1 : ‖lineInt l f (WithLp.toLp 2 (y, s))‖ₑ ≤
      ∫⁻ t in uIoc l s, ‖f (WithLp.toLp 2 (y, t))‖ₑ := by
    rw [lineInt, ← ofReal_norm, intervalIntegral.norm_intervalIntegral_eq, ofReal_norm]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono fun t => enorm_curryLeft_le _)
  refine h1.trans ((lintegral_mono_set h).trans ((lintegral_union_le _ _ _).trans ?_))
  rw [Measure.restrict_eq_zero.2 Real.volume_singleton, lintegral_zero_measure, add_zero]
  exact (setLIntegral_congr_fun hJ fun t ht => (nf_eq f hy (hJr ht)).symm).le

/-- Lemma 16.2 (-), the estimate. -/
theorem minus_estimate (hD : IsOpen D) (hr : 0 < r) {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E}
    (hf : ContinuousOn f (Om D r)) {e : ℤ} (he : e ≤ 0) {β β' : ℝ} (hβ : β ≤ β') (hβ1 : β' < 1) :
    wn e D r 1 β' (lineInt 0 f) ≤ ENNReal.ofReal (1 / (1 - e - β')) * wn e D r 0 β f := by
  rw [wn_zero_eq hD hf]
  refine wn_one_le hD (G := fun y s => ∫⁻ t in Ioo 0 s, nf D r f (y, t)) (fun y hy s hs => ?_) ?_
  · have h2 := enorm_lineInt_le (l := 0) (f := f) (r := r) (s := s) hy (J := Ioc 0 s)
      measurableSet_Ioc (by rw [uIoc_of_le hs.1.le]; exact subset_union_left)
      fun t ht => ⟨ht.1, ht.2.trans_lt hs.2⟩
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h2
  · rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun y => ?_
    exact hardy_minus hr he hβ hβ1 ((measurable_nf hD hf).comp measurable_prodMk_left)

/-- The first summand of `k⁺ f` on one line. -/
theorem enorm_average_le (hr : 0 < r) (f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E) {y : W} (hy : y ∈ D)
    {s : ℝ} (hs : s ∈ Ioo 0 r) :
    ‖(2 / r) • ∫ l in (r / 2)..r, lineInt l f (WithLp.toLp 2 (y, s))‖ₑ ≤
      (∫⁻ t in Ioo s r, nf D r f (y, t)) +
        (Ioo (r / 2) r).indicator (fun _ => ∫⁻ t in Ioo (r / 2) r, nf D r f (y, t)) s := by
  set K := (∫⁻ t in Ioo s r, nf D r f (y, t)) +
    (Ioo (r / 2) r).indicator (fun _ => ∫⁻ t in Ioo (r / 2) r, nf D r f (y, t)) s
  have h1 (l : ℝ) (hl : l ∈ Ioc (r / 2) r) : ‖lineInt l f (WithLp.toLp 2 (y, s))‖ₑ ≤ K := by
    rcases le_or_gt l s with h | h
    · refine (enorm_lineInt_le (r := r) hy (J := Ioo (r / 2) r) measurableSet_Ioo ?_
        (Ioo_subset_Ioo_left (half_pos hr).le)).trans ?_
      · rw [uIoc_of_le h]
        exact fun t ht => .inl ⟨hl.1.trans ht.1, ht.2.trans_lt hs.2⟩
      · refine le_trans (le_of_eq ?_) le_add_self
        rw [indicator_of_mem (show s ∈ Ioo (r / 2) r from ⟨hl.1.trans_le h, hs.2⟩)]
    · refine (enorm_lineInt_le (r := r) hy (J := Ioo s r) measurableSet_Ioo ?_
        (Ioo_subset_Ioo_left hs.1.le)).trans le_self_add
      rw [uIoc_of_ge h.le]
      intro t ht
      rcases (ht.2.trans hl.2).eq_or_lt with h2 | h2
      · exact .inr h2
      · exact .inl ⟨ht.1, h2⟩
  rw [eNorm_smul, Real.eNorm_of_nonneg (by positivity),
    intervalIntegral.integral_of_le (by linarith)]
  calc _ ≤ ENNReal.ofReal (2 / r) * ∫⁻ _ in Ioc (r / 2) r, K := by
        gcongr
        exact (eNorm_integral_le_lintegral_eNorm _).trans
          (setLIntegral_mono' measurableSet_Ioc h1)
    _ = K := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, mul_left_comm,
          ← ENNReal.ofReal_mul (by positivity), show 2 / r * (r - r / 2) = 1 by field_simp; ring,
          ENNReal.ofReal_one, mul_one]

/-- The mean value on one line. -/
theorem enorm_mean_sq_le (hD : IsOpen D) (hr : 0 < r) (hf : ContinuousOn f (Om D r)) {e : ℤ}
    (he : 1 ≤ e) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {y : W} (hy : y ∈ D) :
    ‖mean r f y‖ₑ ^ 2 ≤ ENNReal.ofReal (4 * (2 / r) ^ (2 * e)) *
      ∫⁻ s in Ioo 0 r, nf D r f (y, s) ^ 2 * ENNReal.ofReal (wt e r 0 β s) := by
  have h0 : ‖inY W‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [inY_apply, WithLp.norm_toLp_fst, one_mul]
  have h1 (α : HS W [⋀^Fin q]→L[ℝ] E) : ‖α.compContinuousLinearMap (inY W)‖ₑ ≤ ‖α‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((ContinuousAlternatingMap.norm_compContinuousLinearMap_le _
      _).trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h0)))
  have h2 : ‖mean r f y‖ₑ ≤ ENNReal.ofReal (2 / r) * ∫⁻ s in Ioo (r / 2) r, nf D r f (y, s) := by
    rw [mean, eNorm_smul, Real.eNorm_of_nonneg (by positivity),
      intervalIntegral.integral_of_le (by linarith), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    gcongr
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      (setLIntegral_mono' measurableSet_Ioo fun s hs => ?_)
    rw [nf_eq f hy ⟨(half_pos hr).trans hs.1, hs.2⟩]
    exact h1 _
  refine (pow_le_pow_left h2 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_right (lintegral_half_sq_le hr he hβ0 hβ1
    ((measurable_nf hD hf).comp measurable_prodMk_left)) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [zpow_sub₀ (by positivity : 2 / r ≠ 0)]
  field_simp

/-- The cone operator in `L²(D)`. -/
theorem lintegral_coneForm_sq_le [CompleteSpace E] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {S : NNReal} (hρ : ρ ≤ S • volume) (hD : IsOpen D) (hc : Convex ℝ D) {B : Set W}
    (hBD : B ⊆ D) (hB : ∀ᵐ y ∂ρ, y ∈ B) {R : NNReal} (hR : ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ R)
    {m : W → W [⋀^Fin (q + 1)]→L[ℝ] E} (hm : ContinuousOn m D) :
    ∫⁻ y in D, ‖coneForm ρ m y‖ₑ ^ 2 ≤ (R : ℝ≥0∞) ^ 2 *
      (2 ^ Module.finrank ℝ W * (1 + S * volume D)) * ∫⁻ y in D, ‖m y‖ₑ ^ 2 := by
  have h1 := hm.aestronglyMeasurable (μ := volume) hD.measurableSet
  have h2 := eLpNorm_coneForm_le_of_convex hρ one_le_two hD.measurableSet hc
    (hB.mono fun y hy => hBD hy) hR h1
  have h3 : AEStronglyMeasurable (coneForm ρ m) (volume.restrict D) := by
    refine aestronglyMeasurable_coneFormOn (isConeBound_Icc hρ D) measurableSet_Icc subset_rfl
      hD.measurableSet hD.measurableSet (hB.mono fun y hy => hBD hy)
      (fun _ hx _ hy => hc.segment_subset hy hx) h1
  rw [← eLpNorm_two_sq h1, ← eLpNorm_two_sq h3]
  refine (pow_le_pow_left h2 2).trans_eq ?_
  rw [mul_pow, mul_pow, ← ENNReal.rpow_natCast (_ ^ _), ← ENNReal.rpow_mul]
  norm_num

/-- `‖k⁺ f‖²` on `Ω`, with the constant as it comes out of the proof. -/
theorem plus_estimate_aux [CompleteSpace E] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {S : NNReal} (hρ : ρ ≤ S • volume) (hD : IsOpen D) (hc : Convex ℝ D) {B : Set W}
    (hBD : B ⊆ D) (hB : ∀ᵐ y ∂ρ, y ∈ B) {R : NNReal} (hR : ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ R)
    (hr : 0 < r) {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E} (hf : ContinuousOn f (Om D r))
    (hm : ContinuousOn (mean r f) D) {e : ℤ} (he : 1 ≤ e) {β β' : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ β')
    (hβ' : 0 < β') (hβ1 : β' < 1) {K : ℝ}
    (hK : 3 * ((ENNReal.ofReal (1 / β') ^ 2 + ENNReal.ofReal (4 ^ e)) +
      (R : ℝ≥0∞) ^ 2 * (2 ^ Module.finrank ℝ W * (1 + S * volume D)) *
        ENNReal.ofReal (4 * (2 / r) ^ (2 * e)) * ENNReal.ofReal (r ^ (2 * e - 2) / (2 * β'))) ≤
      ENNReal.ofReal K ^ 2) :
    wn e D r 1 β' (kPlus ρ r f) ≤ ENNReal.ofReal K * wn e D r 0 β f := by
  rw [wn_zero_eq hD hf]
  have hN := measurable_nf hD hf
  refine wn_one_le hD (G := fun y s => (∫⁻ t in Ioo s r, nf D r f (y, t)) +
    (Ioo (r / 2) r).indicator (fun _ => ∫⁻ t in Ioo (r / 2) r, nf D r f (y, t)) s +
      ‖coneForm ρ (mean r f) y‖ₑ) (fun y hy s hs => ?_) ?_
  · have h0 : ‖prY W‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [prY_apply, one_mul]
      exact WithLp.norm_fst_le _ v
    refine (eNorm_add_le _ _).trans (add_le_add (enorm_average_le hr f hy hs) ?_)
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((ContinuousAlternatingMap.norm_compContinuousLinearMap_le _
      _).trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h0)))
  set c₁ := ENNReal.ofReal (1 / β') ^ 2 + ENNReal.ofReal (4 ^ e)
  set c₂ := ENNReal.ofReal (r ^ (2 * e - 2) / (2 * β'))
  set I : W → ℝ≥0∞ := fun y => ∫⁻ s in Ioo 0 r, nf D r f (y, s) ^ 2 * ENNReal.ofReal (wt e r 0 β s)
  have hI : Measurable I := Measurable.lintegral_prod_right' (f := fun p : W × ℝ =>
    nf D r f p ^ 2 * ENNReal.ofReal (wt e r 0 β p.2)) ((hN.pow_const 2).mul
      ((measurable_wt e r 0 β).comp measurable_snd).ennreal_ofReal)
  calc _ ≤ ∫⁻ y in D, 3 * (c₁ * I y + ‖coneForm ρ (mean r f) y‖ₑ ^ 2 * c₂) :=
        lintegral_mono fun y => line_plus hr he hβ0 hβ hβ' hβ1 (hN.comp measurable_prodMk_left) _
    _ = 3 * (c₁ * (∫⁻ y in D, I y) + (∫⁻ y in D, ‖coneForm ρ (mean r f) y‖ₑ ^ 2) * c₂) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left (hI.const_mul _),
          lintegral_const_mul _ hI, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ ≤ 3 * (c₁ * (∫⁻ y in D, I y) + ((R : ℝ≥0∞) ^ 2 *
          (2 ^ Module.finrank ℝ W * (1 + S * volume D)) *
            (ENNReal.ofReal (4 * (2 / r) ^ (2 * e)) * ∫⁻ y in D, I y)) * c₂) := by
        have h1 : ∫⁻ y in D, ‖mean r f y‖ₑ ^ 2 ≤
            ENNReal.ofReal (4 * (2 / r) ^ (2 * e)) * ∫⁻ y in D, I y := by
          rw [← lintegral_const_mul _ hI]
          exact setLIntegral_mono' hD.measurableSet fun y hy =>
            enorm_mean_sq_le hD hr hf he hβ0 (hβ.trans_lt hβ1) hy
        gcongr
        exact (lintegral_coneForm_sq_le hρ hD hc hBD hB hR hm).trans (mul_le_mul_right h1 _)
    _ = 3 * (c₁ + (R : ℝ≥0∞) ^ 2 * (2 ^ Module.finrank ℝ W * (1 + S * volume D)) *
          ENNReal.ofReal (4 * (2 / r) ^ (2 * e)) * c₂) * ∫⁻ y in D, I y := by ring
    _ ≤ _ := mul_le_mul_left hK _

/-- `|π f|²` for a function `f`. -/
theorem pi_estimate_aux [CompleteSpace E] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {S : NNReal} (hρ : ρ ≤ S • volume) (hD : IsOpen D) {B : Set W} (hBD : B ⊆ D)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) (hr : 0 < r) {f : HS W → HS W [⋀^Fin 0]→L[ℝ] E}
    (hf : ContinuousOn f (Om D r)) (hm : ContinuousOn (mean r f) D) {e : ℤ} (he : 1 ≤ e) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ‖piPlus ρ r f‖ₑ ^ 2 ≤ S * ENNReal.ofReal (4 * (2 / r) ^ (2 * e)) * wn e D r 0 β f ^ 2 := by
  have hρD : ρ.restrict D = ρ := Measure.restrict_eq_self_of_ae_mem (hB.mono fun y hy => hBD hy)
  have h1 : AEMeasurable (fun y => ‖mean r f y‖ₑ) ρ := by
    have h2 := hm.aestronglyMeasurable (μ := ρ) hD.measurableSet
    rw [hρD] at h2
    exact h2.eNorm
  have h2 : ‖piPlus ρ r f‖ₑ ≤ ∫⁻ y, ‖mean r f y‖ₑ ∂ρ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (((mean r f y).le_opNorm ![]).trans_eq ?_)
    simp
  have h3 := sq_lintegral_mul_le ρ (f := fun _ => 1) aemeasurable_const h1
  simp only [one_mul, one_pow, lintegral_const, measure_univ, mul_one] at h3
  have hN := measurable_nf hD hf
  set I : W → ℝ≥0∞ := fun y => ∫⁻ s in Ioo 0 r, nf D r f (y, s) ^ 2 * ENNReal.ofReal (wt e r 0 β s)
    with hIdef
  have hI : Measurable I := Measurable.lintegral_prod_right' (f := fun p : W × ℝ =>
    nf D r f p ^ 2 * ENNReal.ofReal (wt e r 0 β p.2)) ((hN.pow_const 2).mul
      ((measurable_wt e r 0 β).comp measurable_snd).ennreal_ofReal)
  have h4 : wn e D r 0 β f ^ 2 = ∫⁻ y in D, I y := by
    rw [wn_zero_eq hD hf, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [hIdef]
  calc _ ≤ ∫⁻ y, ‖mean r f y‖ₑ ^ 2 ∂ρ := (pow_le_pow_left h2 2).trans h3
    _ = ∫⁻ y in D, ‖mean r f y‖ₑ ^ 2 ∂ρ := by rw [hρD]
    _ ≤ ∫⁻ y in D, ‖mean r f y‖ₑ ^ 2 ∂(S • volume) :=
        lintegral_mono' (Measure.restrict_mono subset_rfl hρ) le_rfl
    _ = S * ∫⁻ y in D, ‖mean r f y‖ₑ ^ 2 := by
        rw [Measure.restrict_smul, lintegral_smul_measure]
        rfl
    _ ≤ S * (ENNReal.ofReal (4 * (2 / r) ^ (2 * e)) * ∫⁻ y in D, I y) := by
        rw [← lintegral_const_mul _ hI]
        exact mul_le_mul_right (setLIntegral_mono' hD.measurableSet fun y hy =>
          enorm_mean_sq_le hD hr hf he hβ0 hβ1 hy) _
    _ = _ := by rw [h4, mul_assoc]

/-- Lemma 16.2 (-): the identity in positive degrees, for forms of class `C¹`. -/
theorem lemma_16_2_minus [FiniteDimensional ℝ E] (hD : IsOpen D) {σ₀ : ℝ} (hr : 0 < r)
    (hσ : 0 < σ₀) {f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E} (hf : ContDiffOn ℝ 1 f (Om D r))
    (h0 : ∀ x ∈ Om D r, x.snd < σ₀ → f x = 0) :
    (∀ x ∈ Om D r, f x = extDeriv (lineInt 0 f) x + lineInt 0 (extDeriv f) x) ∧
    (∀ x ∈ Om D r, x.snd < σ₀ → lineInt 0 f x = 0) ∧
    ∀ e : ℤ, e ≤ 0 → ∀ β β' : ℝ, 0 ≤ β → β ≤ β' → 0 < β' → β' < 1 →
      wn e D r 1 β' (lineInt 0 f) ≤ ENNReal.ofReal (1 / (1 - e - β')) * wn e D r 0 β f := by
  have := FiniteDimensional.completeSpace ℝ E
  exact ⟨fun x hx => minus_identity hD hσ hf h0 hx, fun x hx => lineInt_eq_zero h0 hx,
    fun e he β β' _ hβ _ hβ1 => minus_estimate hD hr hf.continuousOn he hβ hβ1⟩

end Forms

/-! ### The constants -/

section Constants

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- The volume of the unit ball in dimension `d`. -/
noncomputable def ballVol (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

theorem ballVol_pos (d : ℕ) : 0 < ballVol d :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem volume_ball_eq (y : W) {r : ℝ} (hr : 0 < r) : volume (Metric.ball y r) =
    ENNReal.ofReal (ballVol (Module.finrank ℝ W) * r ^ Module.finrank ℝ W) := by
  have h1 := Measure.addHaar_ball_mul_of_pos (volume : Measure W) y hr 1
  have h2 : volume (Metric.ball (0 : W) 1) = ENNReal.ofReal (ballVol (Module.finrank ℝ W)) := by
    rw [ballVol, ENNReal.ofReal_toReal measure_ball_lt_top.ne,
      ← (stdOrthonormalBasis ℝ W).measurePreserving_repr.measure_preimage
        Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    congr 1
    ext x
    simp
  rw [mul_one] at h1
  rw [h1, h2, ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- `(r₂ / r₁)^d ≥ 1`, if a ball of radius `r₁` is contained in a ball of radius `r₂`. -/
theorem one_le_ratio {y₀ : W} {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂)
    (h : Metric.ball y₀ r₁ ⊆ Metric.ball y₀ r₂) : 1 ≤ (r₂ / r₁) ^ Module.finrank ℝ W := by
  have h3 := measure_mono (μ := volume) h
  rw [volume_ball_eq _ h1, volume_ball_eq _ h2, ENNReal.ofReal_le_ofReal_iff
    (by have := ballVol_pos (Module.finrank ℝ W); positivity)] at h3
  rw [div_pow, one_le_div (by positivity)]
  exact le_of_mul_le_mul_left h3 (ballVol_pos _)

/-- The square of the constant `C₀` of the lemma. -/
noncomputable def c₀Sq (d : ℕ) (e : ℤ) (c : ℝ) : ℝ :=
  3 * (1 + 4 ^ e + 8 * 4 ^ e * 2 ^ d * (1 + c * ballVol d)) + 4 * 4 ^ e * c

theorem c₀Sq_pos (d : ℕ) (e : ℤ) {c : ℝ} (hc : 0 ≤ c) : 0 < c₀Sq d e c := by
  have := ballVol_pos d
  rw [c₀Sq]
  positivity

/-- The comparison of the constants. -/
theorem const_le {d : ℕ} {e : ℤ} {c r r₂ β' q : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hr₂ : 0 < r₂)
    (hβ' : 0 < β') (hβ1 : β' < 1) (hq : 1 ≤ q) :
    3 * (((1 / β') ^ 2 + 4 ^ e) + (2 * r₂) ^ 2 * (2 ^ d * (1 + c * ballVol d * q)) *
      (4 * (2 / r) ^ (2 * e)) * (r ^ (2 * e - 2) / (2 * β'))) ≤
        (Real.sqrt (c₀Sq d e c) / β' * q * (1 + r₂ / r)) ^ 2 := by
  have hω := ballVol_pos d
  set u := r₂ / r with hu
  have hu0 : 0 < u := by positivity
  set b := 1 / β' with hb
  have hb1 : 1 ≤ b := by rw [hb, one_le_div hβ']; exact hβ1.le
  have h1 : (2 * r₂) ^ 2 * (2 ^ d * (1 + c * ballVol d * q)) * (4 * (2 / r) ^ (2 * e)) *
      (r ^ (2 * e - 2) / (2 * β')) = 8 * 4 ^ e * 2 ^ d * ((1 + c * ballVol d * q) * u ^ 2 * b) := by
    have h2 : (2 / r) ^ (2 * e) * r ^ (2 * e - 2) = 4 ^ e / r ^ 2 := by
      rw [zpow_sub₀ hr.ne', ← mul_div_assoc, ← mul_zpow, div_mul_cancel₀ _ hr.ne', zpow_mul]
      norm_num
    calc _ = 8 * r₂ ^ 2 * 2 ^ d * (1 + c * ballVol d * q) / β' *
          ((2 / r) ^ (2 * e) * r ^ (2 * e - 2)) := by field_simp; ring
      _ = _ := by rw [h2, hu, hb]; field_simp
  have h3 : (Real.sqrt (c₀Sq d e c) / β' * q * (1 + u)) ^ 2 =
      c₀Sq d e c * (b ^ 2 * q ^ 2 * (1 + u) ^ 2) := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (c₀Sq_pos d e hc).le, hb]
    ring
  rw [h1, h3]
  set X := b ^ 2 * q ^ 2 * (1 + u) ^ 2
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have hu2 : 1 ≤ (1 + u) ^ 2 := one_le_pow₀ (by linarith)
  have hX1 : b ^ 2 ≤ X := by
    calc b ^ 2 = b ^ 2 * 1 * 1 := by ring
      _ ≤ b ^ 2 * q ^ 2 * (1 + u) ^ 2 := by gcongr
  have hX2 : 1 ≤ X := (one_le_pow₀ hb1).trans hX1
  have hX3 : (1 + c * ballVol d * q) * u ^ 2 * b ≤ (1 + c * ballVol d) * X := by
    have h4 : 1 + c * ballVol d * q ≤ (1 + c * ballVol d) * q ^ 2 := by
      have h5 : q ≤ q ^ 2 := by nlinarith
      nlinarith [mul_nonneg hc hω.le, mul_le_mul_of_nonneg_left h5 (mul_nonneg hc hω.le)]
    have h6 : u ^ 2 ≤ (1 + u) ^ 2 := by gcongr; linarith
    have h7 : b ≤ b ^ 2 := by nlinarith
    calc _ ≤ (1 + c * ballVol d) * q ^ 2 * (1 + u) ^ 2 * b ^ 2 := by gcongr
      _ = _ := by ring
  have h4e : (0 : ℝ) < 4 ^ e := by positivity
  have h8 : 0 ≤ 4 * 4 ^ e * c * X := by positivity
  have h9 := mul_le_mul_of_nonneg_left hX2 h4e.le
  have h10 := mul_le_mul_of_nonneg_left hX3 (by positivity : (0 : ℝ) ≤ 8 * 4 ^ e * 2 ^ d)
  rw [c₀Sq]
  nlinarith

end Constants

/-! ### The lemma for `k⁺` -/

theorem le_of_sq_le_sq {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have h1 (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [← h1 a, ← h1 b]
  exact ENNReal.rpow_le_rpow h (by norm_num)

private theorem ofReal_split {a b R x y z : ℝ} {d : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ENNReal.ofReal (3 * ((a ^ 2 + b) + R ^ 2 * (2 ^ d * x) * y * z)) =
      3 * ((ENNReal.ofReal a ^ 2 + ENNReal.ofReal b) + ENNReal.ofReal R ^ 2 *
        (2 ^ d * ENNReal.ofReal x) * ENNReal.ofReal y * ENNReal.ofReal z) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) hb, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hR, ENNReal.ofReal_pow ha,
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

/-- Lemma 16.2 (+), for forms of class `C¹` up to `s = r` and up to the boundary of `D`. `C₀`
depends on `d = dim W` and `e` only, and on the number `C₁` in the bound `sup χ ≤ C₁ r₁^{-2n}`. For
`β'` in a compact subset of `(0, 1)` the constant `C₀ / β'` is bounded. The last part is the case of
degree 0. -/
theorem lemma_16_2_plus (d : ℕ) {e : ℤ} (he : 1 ≤ e) (C₁ : ℝ) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {W E : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W]
    [BorelSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    Module.finrank ℝ W = d → ∀ {D : Set W} {y₀ : W} {r r₁ r₂ : ℝ}, IsOpen D → Convex ℝ D → 0 < r →
    0 < r₁ → Metric.ball y₀ r₁ ⊆ D → D ⊆ Metric.ball y₀ r₂ → ∀ (ρ : Measure W)
    [IsProbabilityMeasure ρ], (∀ᵐ y ∂ρ, y ∈ Metric.ball y₀ r₁) →
    ρ ≤ ENNReal.ofReal (C₁ / r₁ ^ d) • volume →
    (∀ (q : ℕ) (f : HS W → HS W [⋀^Fin (q + 1)]→L[ℝ] E), SmoothUpTo D r f →
      (∀ x ∈ Om D r, f x = extDeriv (kPlus ρ r f) x + kPlus ρ r (extDeriv f) x) ∧
      ∀ β β' : ℝ, 0 ≤ β → β ≤ β' → 0 < β' → β' < 1 → wn e D r 1 β' (kPlus ρ r f) ≤
        ENNReal.ofReal (C₀ / β' * (r₂ / r₁) ^ d * (1 + r₂ / r)) * wn e D r 0 β f) ∧
    ∀ f : HS W → HS W [⋀^Fin 0]→L[ℝ] E, SmoothUpTo D r f →
      (∀ x ∈ Om D r, f x ![] - piPlus ρ r f = kPlus ρ r (extDeriv f) x ![]) ∧
      ∀ β : ℝ, 0 ≤ β → β < 1 → ENNReal.ofReal (‖piPlus ρ r f‖ * r₁ ^ ((d : ℝ) / 2) * r ^ e) ≤
        ENNReal.ofReal C₀ * wn e D r 0 β f := by
  set c := max C₁ 0
  have hc : 0 ≤ c := le_max_right _ _
  have hω := ballVol_pos d
  refine ⟨√(c₀Sq d e c), Real.sqrt_pos.2 (c₀Sq_pos d e hc), ?_⟩
  intro W E _ _ _ _ _ _ _ _ hd D y₀ r r₁ r₂ hD hcD hr hr₁ h1 h2 ρ _ hB hρ
  have := FiniteDimensional.completeSpace ℝ E
  have hr₂ : 0 < r₂ := by
    have h3 := h2 (h1 (Metric.mem_ball_self hr₁))
    rwa [Metric.mem_ball, dist_self] at h3
  have hb : Bornology.IsBounded D := Metric.isBounded_ball.subset h2
  have hq : 1 ≤ (r₂ / r₁) ^ d := hd ▸ one_le_ratio hr₁ hr₂ (h1.trans h2)
  let S : NNReal := (c / r₁ ^ d).toNNReal
  have hS : (S : ℝ≥0∞) = ENNReal.ofReal (c / r₁ ^ d) := rfl
  have hρS : ρ ≤ S • volume := by
    refine hρ.trans (Measure.le_iff.2 fun s _ => ?_)
    change ENNReal.ofReal _ * volume s ≤ (S : ℝ≥0∞) * volume s
    rw [hS]
    gcongr
    exact le_max_left _ _
  -- the compact carrier of `ρ`
  have hBc : IsCompact (Metric.closedBall y₀ r₁) := isCompact_closedBall _ _
  have hBD : Metric.closedBall y₀ r₁ ⊆ closure D := by
    rw [← closure_ball y₀ hr₁.ne']
    exact closure_mono h1
  have hB' : ∀ᵐ y ∂ρ, y ∈ Metric.closedBall y₀ r₁ :=
    hB.mono fun y hy => Metric.ball_subset_closedBall hy
  have hfc {m : ℕ} {f : HS W → HS W [⋀^Fin m]→L[ℝ] E} (hf : SmoothUpTo D r f) :
      ContinuousOn f (Om D r) ∧ ContinuousOn (mean r f) D := by
    obtain ⟨U, hU, hUD, hf⟩ := hf
    obtain ⟨D', hD', -, hDD', hDU⟩ := exists_convex_nhds hcD hb hr hU hUD
    exact ⟨hf.continuousOn.mono fun x hx => hUD ⟨subset_closure hx.1, hx.2.1, hx.2.2.le⟩,
      (contDiffOn_mean hD' hDU hf hr).continuousOn.mono (subset_closure.trans hDD')⟩
  refine ⟨fun q f hf => ⟨fun x hx => plus_identity hD hcD hb hr hBc hBD hB' hf hx, ?_⟩,
    fun f hf => ⟨fun x hx => plus_identity_zero hD hcD hb hr hBc hBD hB' hf hx, ?_⟩⟩
  · intro β β' hβ0 hβ hβ' hβ1
    refine plus_estimate_aux hρS hD hcD h1 hB (R := (2 * r₂).toNNReal) (fun x hx y hy => ?_) hr
      (hfc hf).1 (hfc hf).2 he hβ0 hβ hβ' hβ1 ?_
    · have h3 := Metric.mem_ball.1 (h2 hx)
      have h4 := Metric.mem_ball'.1 (h2 hy)
      rw [← dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      linarith [dist_triangle x y₀ y]
    · have h3 : (1 : ℝ≥0∞) + S * volume D ≤
          ENNReal.ofReal (1 + c * ballVol d * (r₂ / r₁) ^ d) := by
        have h4 := (measure_mono (μ := volume) h2).trans_eq (volume_ball_eq y₀ hr₂)
        rw [hd] at h4
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, hS]
        gcongr
        refine (mul_le_mul_right h4 _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_pow]
        ring
      have h5 := const_le (d := d) (e := e) hc hr hr₂ hβ' hβ1 hq
      refine le_trans ?_ ((ENNReal.ofReal_le_ofReal h5).trans_eq
        (ENNReal.ofReal_pow (by positivity) 2))
      rw [hd, ofReal_split (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity)]
      gcongr
      exact le_rfl
  · intro β hβ0 hβ1
    refine le_of_sq_le_sq ?_
    have h3 := pi_estimate_aux hρS hD h1 hB hr (hfc hf).1 (hfc hf).2 he hβ0 hβ1
    have h4 : (r₁ ^ ((d : ℝ) / 2) * r ^ e) ^ 2 = r₁ ^ d * r ^ (2 * e) := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr₁.le, mul_comm 2 e, zpow_mul]
      norm_num
    rw [mul_assoc, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_pow, mul_pow,
      ← ENNReal.ofReal_pow (by positivity), h4]
    calc _ ≤ S * ENNReal.ofReal (4 * (2 / r) ^ (2 * e)) * wn e D r 0 β f ^ 2 *
          ENNReal.ofReal (r₁ ^ d * r ^ (2 * e)) := mul_le_mul_left h3 _
      _ = ENNReal.ofReal (4 * 4 ^ e * c) * wn e D r 0 β f ^ 2 := by
          rw [mul_right_comm, hS, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have h5 : (2 / r) ^ (2 * e) * r ^ (2 * e) = 4 ^ e := by
            rw [← mul_zpow, div_mul_cancel₀ _ hr.ne', zpow_mul]
            norm_num
          calc _ = 4 * ((2 / r) ^ (2 * e) * r ^ (2 * e)) * c := by field_simp
            _ = _ := by rw [h5]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (c₀Sq_pos d e hc).le]
          gcongr
          rw [c₀Sq]
          have : 0 ≤ 3 * (1 + 4 ^ e + 8 * 4 ^ e * 2 ^ d * (1 + c * ballVol d)) := by positivity
          linarith

end LeanBridge.HalfSpace
