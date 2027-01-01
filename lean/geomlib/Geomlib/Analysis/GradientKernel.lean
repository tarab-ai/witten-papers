/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# From the kernel of the truncated Green function to the kernel `t³ - u³`

Let `k(u, s) = (u - u^{n-1} s^{2-n}) / (n - 2)`; `s ↦ k(u, s) u^{1-n}` is the truncated Green
function of `ℝⁿ`. If `∫₀ˢ k(u, s) g(u) du ≤ G s² / (2n)` for all `s ≤ t`, then
`∫₀ᵗ (t³ - u³) √g(u) du ≤ 3/4 · t⁴ √G`. For a function `g = |∇T|²` on `ℝⁿ` the hypothesis is what
Green's formula gives for `Δ |T|² ≥ 2 |∇T|² - 2G`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GradientKernel

/-- `k(u, s) = (u - u^{n-1} s^{2-n}) / (n - 2)`. -/
private noncomputable def kernel (n : ℕ) (u s : ℝ) : ℝ := (u - u ^ (n - 1) / s ^ (n - 2)) / (n - 2)

/-- The weight in the formula for `t³ - u³`. -/
private noncomputable def weight (n : ℕ) (t s : ℝ) : ℝ := (n - 1) * t ^ 3 / s ^ 2 + 2 * (n - 4) * s

variable {n : ℕ} {u s t : ℝ}

private theorem two_lt (hn : 3 ≤ n) : (0 : ℝ) < n - 2 := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private theorem kernel_nonneg (hn : 3 ≤ n) (hu : 0 ≤ u) (hs : 0 < s) (h : u ≤ s) :
    0 ≤ kernel n u s := by
  refine div_nonneg (sub_nonneg.2 ?_) (two_lt hn).le
  rw [div_le_iff₀ (pow_pos hs _), show n - 1 = n - 2 + 1 by lia, pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h _) hu

private theorem weight_nonneg (hn : 3 ≤ n) (hs : 0 < s) (h : s ≤ t) : 0 ≤ weight n t s := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : s ≤ t ^ 3 / s ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc s * s ^ 2 = s ^ 3 := by ring
      _ ≤ t ^ 3 := pow_le_pow_left₀ hs.le h 3
  have h2 : weight n t s = (n - 1) * (t ^ 3 / s ^ 2 - s) + 3 * (n - 3) * s := by
    rw [weight]
    ring
  rw [h2]
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ n - 1) (sub_nonneg.2 h1)
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (n - 3)) hs.le
  linarith

/-- The formula for `t³ - u³`. -/
private theorem integral_kernel_mul_weight (hn : 3 ≤ n) (hu : 0 < u) (h : u ≤ t) :
    (∫ s in u..t, kernel n u s * weight n t s) + 3 * t ^ 2 * kernel n u t = t ^ 3 - u ^ 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by lia⟩
  have ht : 0 < t := hu.trans_le h
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  let P : ℝ → ℝ := fun s => (-(m + 2) * t ^ 3 * u / s + (m - 1) * u * s ^ 2 +
    t ^ 3 * u ^ (m + 2) / s ^ (m + 2) + 2 * u ^ (m + 2) * s / s ^ m) / (m + 1)
  have hd : ∀ s ∈ uIcc u t, HasDerivAt P (kernel (m + 3) u s * weight (m + 3) t s) s := by
    intro s hs
    rw [uIcc_of_le h] at hs
    have hs0 : 0 < s := hu.trans_le hs.1
    have h1 := (hasDerivAt_id s).fun_inv hs0.ne'
    have h2 := hasDerivAt_pow 2 s
    have h3 := (hasDerivAt_pow (m + 2) s).fun_inv (pow_ne_zero _ hs0.ne')
    have h4 := (hasDerivAt_id s).fun_div (hasDerivAt_pow m s) (pow_ne_zero _ hs0.ne')
    have h5 := ((((h1.const_mul (-(m + 2) * t ^ 3 * u)).fun_add
      (h2.const_mul ((m - 1) * u))).fun_add (h3.const_mul (t ^ 3 * u ^ (m + 2)))).fun_add
      (h4.const_mul (2 * u ^ (m + 2)))).div_const ((m : ℝ) + 1)
    refine (h5.congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_deriv ?_
    · simp only [P, id]
      ring
    · simp only [kernel, weight, id, show m + 3 - 1 = m + 2 by lia, show m + 3 - 2 = m + 1 by lia]
      push_cast
      have e3 : (m : ℝ) + 3 - 2 = m + 1 := by ring
      rcases m.eq_zero_or_pos with rfl | hm0
      · norm_num
        field_simp
        ring
      · have e : s ^ m = s ^ (m - 1) * s := (pow_sub_one_mul hm0.ne' s).symm
        have e1 : s ^ (m + 1) = s ^ (m - 1) * s ^ 2 := by rw [pow_succ, e, pow_two, mul_assoc]
        have e2 : s ^ (m + 2) = s ^ (m - 1) * s ^ 3 := by rw [pow_succ, e1]; ring
        have e4 : s ^ (m - 1) ≠ 0 := pow_ne_zero _ hs0.ne'
        rw [e, e1, e2, e3]
        generalize s ^ (m - 1) = a at *
        generalize u ^ (m + 2) = U
        generalize (m : ℝ) = c at *
        field_simp
        ring
  have hc : ContinuousOn (fun s => kernel (m + 3) u s * weight (m + 3) t s) (uIcc u t) := by
    rw [uIcc_of_le h]
    have h0 : ∀ s ∈ Icc u t, s ≠ 0 := fun s hs => (hu.trans_le hs.1).ne'
    have h1 : ContinuousOn (kernel (m + 3) u) (Icc u t) :=
      (continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun s hs =>
        pow_ne_zero _ (h0 s hs))).div_const _
    have h2 : ContinuousOn (weight (m + 3) t) (Icc u t) :=
      (continuousOn_const.div (by fun_prop) fun s hs => pow_ne_zero _ (h0 s hs)).add (by fun_prop)
    exact h1.mul h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have ht1 : t ^ m ≠ 0 := pow_ne_zero _ ht.ne'
  have h1 : P u = (-(m + 1) * t ^ 3 + (m + 1) * u ^ 3) / (m + 1) := by
    have hu1 : u ^ m ≠ 0 := pow_ne_zero _ hu.ne'
    simp only [P]
    rw [mul_div_assoc _ u u, div_self hu.ne', mul_div_assoc (t ^ 3),
      div_self (pow_ne_zero _ hu.ne'), pow_add u m 2,
      show 2 * (u ^ m * u ^ 2) * u / u ^ m = 2 * u ^ 3 * (u ^ m / u ^ m) by ring,
      div_self hu1]
    ring
  have h2 : P t = (-3 * t ^ 2 * u + 3 * (t * u ^ (m + 2) / t ^ m)) / (m + 1) := by
    simp only [P]
    rw [show t ^ 3 * u ^ (m + 2) / t ^ (m + 2) = t * u ^ (m + 2) / t ^ m by
      rw [pow_add t m 2]; field_simp, show -(m + 2) * t ^ 3 * u / t = -(m + 2) * t ^ 2 * u by
      field_simp]
    ring
  have h3 : kernel (m + 3) u t = (u - u ^ (m + 2) / t ^ (m + 1)) / (m + 1) := by
    simp only [kernel, show m + 3 - 1 = m + 2 by lia, show m + 3 - 2 = m + 1 by lia]
    push_cast
    ring
  have h4 : t ^ 2 * (u ^ (m + 2) / t ^ (m + 1)) = t * u ^ (m + 2) / t ^ m := by
    rw [pow_succ t m]
    field_simp
  rw [h1, h2, h3, ← h4]
  generalize u ^ (m + 2) / t ^ (m + 1) = X
  field_simp
  ring

private theorem measurable_kernel (n : ℕ) : Measurable fun p : ℝ × ℝ => kernel n p.1 p.2 := by
  unfold kernel
  fun_prop

private theorem measurable_weight (n : ℕ) (t : ℝ) : Measurable (weight n t) := by
  unfold weight
  fun_prop

private theorem intervalIntegrable_kernel_mul {g : ℝ → ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hgc : IntervalIntegrable g volume 0 t) :
    IntervalIntegrable (fun u => kernel n u s * g u) volume 0 s := by
  refine IntervalIntegrable.continuousOn_mul (hgc.mono_set ?_) ?_
  · rw [uIcc_of_le hs.le, uIcc_of_le (hs.le.trans hst)]
    exact Icc_subset_Icc_right hst
  · unfold kernel
    fun_prop

/-- Fubini: the inequality without the square root. -/
private theorem lintegral_cube_sub_mul_le (hn : 3 ≤ n) {g : ℝ → ℝ} {G : ℝ} (ht : 0 < t)
    (hg : ∀ u, 0 ≤ g u) (hgc : IntervalIntegrable g volume 0 t)
    (h : ∀ s ∈ Ioc 0 t, ∫ u in (0 : ℝ)..s, kernel n u s * g u ≤ G * s ^ 2 / (2 * n)) :
    ∫⁻ u in Ioc 0 t, ENNReal.ofReal ((t ^ 3 - u ^ 3) * g u) ≤
      ENNReal.ofReal (3 / 4 * G * t ^ 4) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  -- the hypothesis with the integral of Lebesgue
  have h1 : ∀ s ∈ Ioc 0 t, ∫⁻ u in Ioo 0 s, ENNReal.ofReal (kernel n u s * g u) ≤
      ENNReal.ofReal (G * s ^ 2 / (2 * n)) := by
    intro s hs
    have h2 := intervalIntegrable_kernel_mul (n := n) hs.1 hs.2 hgc
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le] at h2
    rw [← ofReal_integral_eq_lintegral_ofReal h2]
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le]
      exact h s hs
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun u hu => ?_)
      exact mul_nonneg (kernel_nonneg hn hu.1.le hs.1 hu.2.le) (hg u)
  have hG : 0 ≤ G := by
    have h2 : 0 ≤ ∫ u in (0 : ℝ)..t, kernel n u t * g u :=
      intervalIntegral.integral_nonneg ht.le fun u hu =>
        mul_nonneg (kernel_nonneg hn hu.1 ht hu.2) (hg u)
    have h3 := h2.trans (h t ⟨ht, le_rfl⟩)
    by_contra! h4
    have : G * t ^ 2 / (2 * n) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h4 (by positivity)) (by linarith)
    linarith
  -- the formula for `t³ - u³`
  let F : ℝ → ℝ → ℝ≥0∞ := fun u s =>
    (Ioi u).indicator (fun s => ENNReal.ofReal (weight n t s * (kernel n u s * g u))) s
  have h2 : ∀ u ∈ Ioo 0 t, ENNReal.ofReal ((t ^ 3 - u ^ 3) * g u) =
      (∫⁻ s in Ioc 0 t, F u s) + ENNReal.ofReal (3 * t ^ 2) *
        ENNReal.ofReal (kernel n u t * g u) := by
    intro u hu
    have h3 : ∫⁻ s in Ioc 0 t, F u s =
        ∫⁻ s in Ioc u t, ENNReal.ofReal (weight n t s * (kernel n u s * g u)) := by
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      congr 2
      ext s
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hu.1.trans h.1, h.2⟩⟩
    have h4 : IntegrableOn (fun s => weight n t s * (kernel n u s * g u)) (Ioc u t) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      have h0 : ∀ s ∈ Icc u t, s ≠ 0 := fun s hs => (hu.1.trans_le hs.1).ne'
      have e1 : ContinuousOn (kernel n u) (Icc u t) :=
        (continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun s hs =>
          pow_ne_zero _ (h0 s hs))).div_const _
      have e2 : ContinuousOn (weight n t) (Icc u t) :=
        (continuousOn_const.div (by fun_prop) fun s hs => pow_ne_zero _ (h0 s hs)).add
          (by fun_prop)
      exact e2.mul (e1.mul continuousOn_const)
    have h5 : ∀ s ∈ Ioc u t, 0 ≤ weight n t s * (kernel n u s * g u) := fun s hs =>
      mul_nonneg (weight_nonneg hn (hu.1.trans hs.1) hs.2)
        (mul_nonneg (kernel_nonneg hn hu.1.le (hu.1.trans hs.1) hs.1.le) (hg u))
    have h6 : 0 ≤ kernel n u t * g u := mul_nonneg (kernel_nonneg hn hu.1.le ht hu.2.le) (hg u)
    rw [h3, ← ofReal_integral_eq_lintegral_ofReal h4
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall h5)),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (setIntegral_nonneg measurableSet_Ioc h5) (by positivity),
      ← integral_kernel_mul_weight hn hu.1 hu.2.le, intervalIntegral.integral_of_le hu.2.le]
    congr 1
    have h7 : ∀ s, weight n t s * (kernel n u s * g u) =
        kernel n u s * weight n t s * g u := fun s => by ring
    simp only [h7, integral_mul_const]
    ring
  have hgm : AEMeasurable g (volume.restrict (Ioc 0 t)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1 hgc).aemeasurable
  have h3 : ∫⁻ u in Ioc 0 t, ∫⁻ s in Ioc 0 t, F u s = ∫⁻ s in Ioc 0 t, ∫⁻ u in Ioc 0 t, F u s := by
    refine lintegral_lintegral_swap ?_
    have e1 : Function.uncurry F = {p : ℝ × ℝ | p.1 < p.2}.indicator
        fun p => ENNReal.ofReal (weight n t p.2 * (kernel n p.1 p.2 * g p.1)) := by
      ext p
      simp only [F, Function.uncurry, indicator, mem_Ioi, mem_ofPred_eq]
    rw [e1]
    refine AEMeasurable.indicator ?_ (measurableSet_lt measurable_fst measurable_snd)
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (((measurable_weight n t).comp measurable_snd).aemeasurable.mul
        ((measurable_kernel n).aemeasurable.mul hgm.comp_fst))
  have h4 : ∀ s ∈ Ioc 0 t, ∫⁻ u in Ioc 0 t, F u s ≤
      ENNReal.ofReal (G / (2 * n) * ((n - 1) * t ^ 3 + 2 * (n - 4) * s ^ 3)) := by
    intro s hs
    have e1 : ∀ u, F u s = (Iio s).indicator (fun u => ENNReal.ofReal (weight n t s) *
        ENNReal.ofReal (kernel n u s * g u)) u := by
      intro u
      simp only [F, indicator, mem_Ioi, mem_Iio]
      split_ifs
      · rw [ENNReal.ofReal_mul (weight_nonneg hn hs.1 hs.2)]
      · rfl
    have e2 : Iio s ∩ Ioc 0 t = Ioo 0 s := by
      ext u
      simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hs.2⟩⟩
    simp only [e1]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, e2,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (h1 s hs) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (weight_nonneg hn hs.1 hs.2)]
    congr 1
    have := hs.1.ne'
    rw [weight]
    field_simp
  have h5 : ∫⁻ s in Ioc 0 t, ENNReal.ofReal (G / (2 * n) * ((n - 1) * t ^ 3 +
      2 * (n - 4) * s ^ 3)) = ENNReal.ofReal (G / (2 * n) * ((n - 1) * t ^ 4 +
        (n - 4) * t ^ 4 / 2)) := by
    have hc : Continuous fun s : ℝ =>
      G / (2 * n) * ((n - 1) * t ^ 3 + 2 * (n - 4) * s ^ 3) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc]
    · rw [← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (by simp) (by
          apply Continuous.intervalIntegrable
          fun_prop), intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_pow]
      congr 1
      simp only [smul_eq_mul, sub_zero]
      push_cast
      ring
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => ?_)
      have e1 := mul_nonneg (weight_nonneg hn hs.1 hs.2) (sq_nonneg s)
      have e2 : weight n t s * s ^ 2 = (n - 1) * t ^ 3 + 2 * (n - 4) * s ^ 3 := by
        have := hs.1.ne'
        rw [weight]
        field_simp
      rw [e2] at e1
      exact mul_nonneg (by positivity) e1
  calc ∫⁻ u in Ioc 0 t, ENNReal.ofReal ((t ^ 3 - u ^ 3) * g u)
      = ∫⁻ u in Ioc 0 t, ((∫⁻ s in Ioc 0 t, F u s) + ENNReal.ofReal (3 * t ^ 2) *
          ENNReal.ofReal (kernel n u t * g u)) := by
        rw [← setLIntegral_congr Ioo_ae_eq_Ioc, setLIntegral_congr_fun measurableSet_Ioo h2]
        exact setLIntegral_congr Ioo_ae_eq_Ioc
    _ = (∫⁻ u in Ioc 0 t, ∫⁻ s in Ioc 0 t, F u s) + ENNReal.ofReal (3 * t ^ 2) *
          ∫⁻ u in Ioc 0 t, ENNReal.ofReal (kernel n u t * g u) := by
        rw [lintegral_add_right', lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine AEMeasurable.const_mul (ENNReal.measurable_ofReal.comp_aemeasurable
          (AEMeasurable.mul ?_ hgm)) _
        exact ((measurable_kernel n).comp (measurable_id.prodMk measurable_const)).aemeasurable
    _ ≤ ENNReal.ofReal (G / (2 * n) * ((n - 1) * t ^ 4 + (n - 4) * t ^ 4 / 2)) +
          ENNReal.ofReal (3 * t ^ 2) * ENNReal.ofReal (G * t ^ 2 / (2 * n)) := by
        rw [h3, ← h5]
        refine add_le_add (setLIntegral_mono' measurableSet_Ioc h4) (mul_le_mul_right ?_ _)
        rw [← restrict_Ioo_eq_restrict_Ioc]
        exact h1 t ⟨ht, le_rfl⟩
    _ = ENNReal.ofReal (3 / 4 * G * t ^ 4) := by
        have e1 : (0 : ℝ) ≤ (n - 1) * t ^ 4 + (n - 4) * t ^ 4 / 2 := by
          have : (0 : ℝ) ≤ (3 * n - 6) / 2 * t ^ 4 := mul_nonneg (by linarith) (by positivity)
          linarith
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
          (mul_nonneg (by positivity) e1) (by positivity)]
        congr 1
        have : (n : ℝ) ≠ 0 := by linarith
        field_simp
        ring

end GradientKernel

open GradientKernel in
/-- **The kernel lemma.** If `∫₀ˢ (u - u^{n-1} s^{2-n}) / (n - 2) · g(u) du ≤ G s² / (2 n)` for
`0 < s ≤ t` and `g ≥ 0`, then `∫₀ᵗ (t³ - u³) √g(u) du ≤ 3/4 · t⁴ √G`. -/
theorem integral_cube_sub_mul_sqrt_le {n : ℕ} (hn : 3 ≤ n) {g : ℝ → ℝ} {t G : ℝ} (ht : 0 < t)
    (hg : ∀ u, 0 ≤ g u) (hgc : IntervalIntegrable g volume 0 t)
    (h : ∀ s ∈ Ioc 0 t, ∫ u in (0 : ℝ)..s, (u - u ^ (n - 1) / s ^ (n - 2)) / (n - 2) * g u ≤
      G * s ^ 2 / (2 * n)) :
    ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) * √(g u) ≤ 3 / 4 * t ^ 4 * √G := by
  have h1 := lintegral_cube_sub_mul_le hn ht hg hgc h
  have hG : 0 ≤ G := by
    have h2 : 0 ≤ ∫ u in (0 : ℝ)..t, kernel n u t * g u :=
      intervalIntegral.integral_nonneg ht.le fun u hu =>
        mul_nonneg (kernel_nonneg hn hu.1 ht hu.2) (hg u)
    have h3 := h2.trans (h t ⟨ht, le_rfl⟩)
    by_contra! h4
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have : G * t ^ 2 / (2 * n) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h4 (by positivity)) (by linarith)
    linarith
  have hc : Continuous fun u : ℝ => t ^ 3 - u ^ 3 := by fun_prop
  have h0 : ∀ u ∈ Icc 0 t, 0 ≤ t ^ 3 - u ^ 3 := fun u hu =>
    sub_nonneg.2 (pow_le_pow_left₀ hu.1 hu.2 3)
  have hi : IntervalIntegrable (fun u => (t ^ 3 - u ^ 3) * g u) volume 0 t :=
    hgc.continuousOn_mul hc.continuousOn
  have h2 : ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) * g u ≤ 3 / 4 * G * t ^ 4 := by
    rw [intervalIntegral.integral_of_le ht.le,
      ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1 hi)]
    · exact h1
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun u hu =>
        mul_nonneg (h0 u (Ioc_subset_Icc_self hu)) (hg u))
  have h3 : ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) = 3 / 4 * t ^ 4 := by
    rw [intervalIntegral.integral_sub (by simp) (by
      apply Continuous.intervalIntegrable
      fun_prop), intervalIntegral.integral_const, integral_pow]
    norm_num
    ring
  -- `√g ≤ (c + g / c) / 2` for every `c > 0`
  have h4 : ∀ c : ℝ, 0 < c → ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) * √(g u) ≤
      3 / 4 * t ^ 4 * ((c + G / c) / 2) := by
    intro c hc0
    have e1 : ∀ u ∈ Icc 0 t, (t ^ 3 - u ^ 3) * √(g u) ≤
        c / 2 * (t ^ 3 - u ^ 3) + 1 / (2 * c) * ((t ^ 3 - u ^ 3) * g u) := by
      intro u hu
      have e2 : √(g u) ≤ (c + g u / c) / 2 := by
        have e3 := Real.sq_sqrt (hg u)
        have e4 : (c + g u / c) / 2 - √(g u) = (c - √(g u)) ^ 2 / (2 * c) := by
          field_simp
          linear_combination -e3
        have : 0 ≤ (c - √(g u)) ^ 2 / (2 * c) := by positivity
        linarith
      refine (mul_le_mul_of_nonneg_left e2 (h0 u hu)).trans_eq ?_
      field_simp
    have e5 : IntervalIntegrable (fun u => c / 2 * (t ^ 3 - u ^ 3) +
        1 / (2 * c) * ((t ^ 3 - u ^ 3) * g u)) volume 0 t :=
      ((hc.intervalIntegrable _ _).const_mul _).add (hi.const_mul _)
    have e6 : IntervalIntegrable (fun u => (t ^ 3 - u ^ 3) * √(g u)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le] at e5 hi hgc ⊢
      refine e5.mono' ((hc.aestronglyMeasurable).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hgc.aestronglyMeasurable)) ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun u hu => ?_)
      have hu' := Ioc_subset_Icc_self hu
      rw [Real.norm_of_nonneg (mul_nonneg (h0 u hu') (Real.sqrt_nonneg _))]
      exact e1 u hu'
    refine (intervalIntegral.integral_mono_on ht.le e6 e5 e1).trans ?_
    rw [intervalIntegral.integral_add ((hc.intervalIntegrable _ _).const_mul _) (hi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h3]
    have e7 : 1 / (2 * c) * ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) * g u ≤
        1 / (2 * c) * (3 / 4 * G * t ^ 4) := by gcongr
    refine (add_le_add_right e7 _).trans_eq ?_
    field_simp
  rcases hG.eq_or_lt with rfl | hG
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    refine (h4 (ε / t ^ 4) (by positivity)).trans ?_
    rw [Real.sqrt_zero, zero_div]
    field_simp
    linarith
  · refine (h4 √G (Real.sqrt_pos.2 hG)).trans_eq ?_
    have e1 : G / √G = √G := Real.div_sqrt
    rw [e1]
    ring

/-- For a constant `g = G` there is equality in the hypothesis of the kernel lemma, here for
`n = 7`. -/
example {G s : ℝ} (hs : 0 < s) :
    ∫ u in (0 : ℝ)..s, (u - u ^ (7 - 1) / s ^ (7 - 2)) / ((7 : ℕ) - 2) * G =
      G * s ^ 2 / (2 * (7 : ℕ)) := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (by simp) (by
      apply Continuous.intervalIntegrable
      fun_prop), intervalIntegral.integral_div, integral_id, integral_pow]
  norm_num
  field_simp
  ring
