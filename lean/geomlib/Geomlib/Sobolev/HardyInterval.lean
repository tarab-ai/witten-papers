/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Hardy's inequality on an interval

The two inequalities of Hardy in `L²` with a power as weight, for the primitive from the left end of
an interval `(0, r)` and for the primitive from the right end. The integrals are in `[0, ∞]`, so
there is no hypothesis on their convergence.

## Main results

* `sq_lintegral_mul_le`: `(∫ f h)² ≤ ∫ f² ∫ h²` in `[0, ∞]`.
* `lintegral_hardy_left`: for `a < -1`,
  `∫₀ʳ (∫₀ˢ g)² sᵃ ds ≤ (2 / (a + 1))² ∫₀ʳ g(s)² sᵃ⁺² ds`.
* `lintegral_hardy_right`: for `a > -1`, the same with `∫ₛʳ g` instead of `∫₀ˢ g`.

## References

* G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, Theorem 330.
-/

open Set MeasureTheory
open scoped ENNReal

/-- The integral of a power over an interval from 0. -/
theorem lintegral_Ioo_zero_rpow {p s : ℝ} (hp : -1 < p) (hs : 0 ≤ s) :
    ∫⁻ t in Ioo 0 s, ENNReal.ofReal (t ^ p) = ENNReal.ofReal (s ^ (p + 1) / (p + 1)) := by
  have h1 : IntegrableOn (fun t : ℝ => t ^ p) (Ioo 0 s) :=
    ((intervalIntegral.intervalIntegrable_rpow' hp).1).mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal h1 ((ae_restrict_mem measurableSet_Ioo).mono
    fun t ht => Real.rpow_nonneg ht.1.le p), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hs, integral_rpow (.inl hp),
    Real.zero_rpow (by linarith), sub_zero]

/-- The integral of a power over a half-line. -/
theorem lintegral_Ioi_rpow {p s : ℝ} (hp : p < -1) (hs : 0 < s) :
    ∫⁻ t in Ioi s, ENNReal.ofReal (t ^ p) = ENNReal.ofReal (s ^ (p + 1) / -(p + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hp hs)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => Real.rpow_nonneg (hs.trans ht).le p),
    integral_Ioi_rpow_of_lt hp hs, neg_div, div_neg]

/-- **The inequality of Cauchy and Schwarz** for integrals in `[0, ∞]`, without square roots. -/
theorem sq_lintegral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f h : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hh : AEMeasurable h μ) :
    (∫⁻ x, f x * h x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, h x ^ 2 ∂μ := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hh
  have h2 (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  refine (pow_le_pow_left h1 2).trans_eq ?_
  rw [mul_pow, h2, h2]
  norm_cast

/-- The common part of the two inequalities: `T` is the relation `t < s` or the relation `s < t`,
and the test function of Schur is a power. -/
private theorem hardy_aux {a r : ℝ} {g : ℝ → ℝ≥0∞} (hg : Measurable g) {T : Set (ℝ × ℝ)}
    (hT : MeasurableSet T) {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ s ∈ Ioo 0 r, ∫⁻ t in Ioo 0 r ∩ {t | (s, t) ∈ T}, ENNReal.ofReal (t ^ (-((a + 3) / 2))) ≤
      ENNReal.ofReal (c * s ^ (-(a + 1) / 2)))
    (h2 : ∀ t ∈ Ioo 0 r, ∫⁻ s in Ioo 0 r ∩ {s | (s, t) ∈ T}, ENNReal.ofReal (s ^ ((a - 1) / 2)) ≤
      ENNReal.ofReal (c * t ^ ((a + 1) / 2))) :
    ∫⁻ s in Ioo 0 r, (∫⁻ t in Ioo 0 r ∩ {t | (s, t) ∈ T}, g t) ^ 2 * ENNReal.ofReal (s ^ a) ≤
      ENNReal.ofReal (c ^ 2) * ∫⁻ s in Ioo 0 r, g s ^ 2 * ENNReal.ofReal (s ^ (a + 2)) := by
  set γ := (a + 3) / 2 with hγ
  have hI := measurableSet_Ioo (a := (0 : ℝ)) (b := r)
  have hTs (s : ℝ) : MeasurableSet {t | (s, t) ∈ T} := measurable_prodMk_left hT
  have hTt (t : ℝ) : MeasurableSet {s | (s, t) ∈ T} := measurable_prodMk_right hT
  have hpow (q : ℝ) : Measurable fun t : ℝ => ENNReal.ofReal (t ^ q) := by fun_prop
  let G (t : ℝ) : ℝ≥0∞ := g t ^ 2 * ENNReal.ofReal (t ^ γ)
  have hG : Measurable G := (hg.pow_const 2).mul (hpow γ)
  -- the inequality of Cauchy and Schwarz for one `s`
  have h3 (s : ℝ) (hs : s ∈ Ioo 0 r) :
      (∫⁻ t in Ioo 0 r ∩ {t | (s, t) ∈ T}, g t) ^ 2 * ENNReal.ofReal (s ^ a) ≤
        ENNReal.ofReal (c * s ^ ((a - 1) / 2)) * ∫⁻ t in Ioo 0 r ∩ {t | (s, t) ∈ T}, G t := by
    have h4 : ∫⁻ t in Ioo 0 r ∩ {t | (s, t) ∈ T}, g t = ∫⁻ t in Ioo 0 r ∩ {t | (s, t) ∈ T},
        ENNReal.ofReal (t ^ (-γ / 2)) * (g t * ENNReal.ofReal (t ^ (γ / 2))) := by
      refine setLIntegral_congr_fun (hI.inter (hTs s)) fun t ht => ?_
      have h5 : t ^ (-γ / 2) * t ^ (γ / 2) = 1 := by
        rw [← Real.rpow_add ht.1.1, show -γ / 2 + γ / 2 = 0 by ring, Real.rpow_zero]
      rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.1.le _), h5,
        ENNReal.ofReal_one, mul_one]
    have h5 (q : ℝ) {t : ℝ} (ht : 0 < t) :
        ENNReal.ofReal (t ^ (q / 2)) ^ 2 = ENNReal.ofReal (t ^ q) := by
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg ht.le _), ← Real.rpow_natCast,
        ← Real.rpow_mul ht.le]
      norm_num
    have h6 := sq_lintegral_mul_le (volume.restrict (Ioo 0 r ∩ {t | (s, t) ∈ T}))
      (hpow (-γ / 2)).aemeasurable (h := fun t => g t * ENNReal.ofReal (t ^ (γ / 2)))
      (hg.mul (hpow (γ / 2))).aemeasurable
    have h7 : ∫⁻ t in Ioo 0 r ∩ {t | (s, t) ∈ T}, (g t * ENNReal.ofReal (t ^ (γ / 2))) ^ 2 =
        ∫⁻ t in Ioo 0 r ∩ {t | (s, t) ∈ T}, G t :=
      setLIntegral_congr_fun (hI.inter (hTs s)) fun t ht => by
        rw [mul_pow, h5 γ ht.1.1]
    rw [← h4, setLIntegral_congr_fun (hI.inter (hTs s)) fun t ht => h5 (-γ) ht.1.1, h7] at h6
    calc _ ≤ ENNReal.ofReal (c * s ^ (-(a + 1) / 2)) *
          (∫⁻ t in Ioo 0 r ∩ {t | (s, t) ∈ T}, G t) * ENNReal.ofReal (s ^ a) := by
          gcongr
          exact h6.trans (mul_le_mul_left (h1 s hs) _)
      _ = _ := by
          rw [mul_right_comm, ← ENNReal.ofReal_mul (by have := hs.1; positivity), mul_assoc,
            ← Real.rpow_add hs.1]
          ring_nf
  let q := (a - 1) / 2
  let F : ℝ × ℝ → ℝ≥0∞ := T.indicator fun x => ENNReal.ofReal (c * x.1 ^ q) * G x.2
  have hF : Measurable F := Measurable.indicator (by fun_prop) hT
  calc _ ≤ ∫⁻ s in Ioo 0 r, ENNReal.ofReal (c * s ^ q) *
        ∫⁻ t in Ioo 0 r ∩ {t | (s, t) ∈ T}, G t := setLIntegral_mono' hI h3
    _ = ∫⁻ s in Ioo 0 r, ∫⁻ t in Ioo 0 r, F (s, t) := by
        refine lintegral_congr fun s => ?_
        rw [← lintegral_const_mul _ hG, inter_comm, ← setLIntegral_indicator (hTs s)]
        rfl
    _ = ∫⁻ t in Ioo 0 r, ∫⁻ s in Ioo 0 r, F (s, t) := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ t in Ioo 0 r, (∫⁻ s in Ioo 0 r ∩ {s | (s, t) ∈ T}, ENNReal.ofReal (c * s ^ q)) *
          G t := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_mul_const _ (by fun_prop), inter_comm, ← setLIntegral_indicator (hTt t)]
        rfl
    _ ≤ ∫⁻ t in Ioo 0 r, ENNReal.ofReal (c ^ 2) * (g t ^ 2 * ENNReal.ofReal (t ^ (a + 2))) := by
        refine setLIntegral_mono' hI fun t ht => ?_
        simp only [ENNReal.ofReal_mul hc]
        rw [lintegral_const_mul _ (hpow q)]
        calc _ ≤ ENNReal.ofReal c * ENNReal.ofReal (c * t ^ ((a + 1) / 2)) * G t := by
              gcongr
              exact h2 t ht
          _ = ENNReal.ofReal c * ENNReal.ofReal c * (g t ^ 2 *
                (ENNReal.ofReal (t ^ γ) * ENNReal.ofReal (t ^ ((a + 1) / 2)))) := by
              rw [ENNReal.ofReal_mul hc]
              ring
          _ = _ := by
              rw [← ENNReal.ofReal_mul hc, ← sq, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
                ← Real.rpow_add ht.1, show γ + (a + 1) / 2 = a + 2 by rw [hγ]; ring]
    _ = _ := lintegral_const_mul _ ((hg.pow_const 2).mul (hpow _))

/-- **Hardy's inequality on an interval, from the left end**: for `a < -1`, the primitive
`∫₀ˢ g` has the norm with the weight `s ^ a` at most `2 / |a + 1|` times the norm of `g` with the
weight `s ^ (a + 2)`. -/
theorem lintegral_hardy_left {a : ℝ} (ha : a < -1) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (r : ℝ) :
    ∫⁻ s in Ioo 0 r, (∫⁻ t in Ioo 0 s, g t) ^ 2 * ENNReal.ofReal (s ^ a) ≤
      ENNReal.ofReal (4 / (a + 1) ^ 2) *
        ∫⁻ s in Ioo 0 r, g s ^ 2 * ENNReal.ofReal (s ^ (a + 2)) := by
  have hc : 0 < -(a + 1) := by linarith
  have h1 (s) (hs : s ∈ Ioo 0 r) : Ioo 0 r ∩ {t | (s, t) ∈ {x : ℝ × ℝ | x.2 < x.1}} = Ioo 0 s := by
    ext t
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
  have h2 := hardy_aux (a := a) (r := r) hg (T := {x | x.2 < x.1})
    (measurableSet_lt measurable_snd measurable_fst) (c := 2 / -(a + 1)) (by positivity)
    (fun s hs => ?_) fun t ht => ?_
  · rw [show 4 / (a + 1) ^ 2 = (2 / -(a + 1)) ^ 2 by rw [div_pow, neg_sq]; norm_num]
    refine le_trans (setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_).le h2
    rw [h1 s hs]
  · rw [h1 s hs, lintegral_Ioo_zero_rpow (by linarith) hs.1.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show -((a + 3) / 2) + 1 = -(a + 1) / 2 by ring]
    field_simp
  · refine (lintegral_mono_set fun s hs => ?_).trans
      ((lintegral_Ioi_rpow (p := (a - 1) / 2) (s := t) (by linarith) ht.1).trans_le ?_)
    · exact hs.2
    · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [show (a - 1) / 2 + 1 = (a + 1) / 2 by ring, show -((a + 1) / 2) = -(a + 1) / 2 by ring]
      field_simp

/-- **Hardy's inequality on an interval, from the right end**: for `a > -1`, the primitive
`∫ₛˡ g` has the norm with the weight `s ^ a` at most `2 / (a + 1)` times the norm of `g` with the
weight `s ^ (a + 2)`. -/
theorem lintegral_hardy_right {a : ℝ} (ha : -1 < a) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (l : ℝ) :
    ∫⁻ s in Ioo 0 l, (∫⁻ t in Ioo s l, g t) ^ 2 * ENNReal.ofReal (s ^ a) ≤
      ENNReal.ofReal (4 / (a + 1) ^ 2) *
        ∫⁻ s in Ioo 0 l, g s ^ 2 * ENNReal.ofReal (s ^ (a + 2)) := by
  have hc : 0 < a + 1 := by linarith
  have h1 (s) (hs : s ∈ Ioo 0 l) : Ioo 0 l ∩ {t | (s, t) ∈ {x : ℝ × ℝ | x.1 < x.2}} = Ioo s l := by
    ext t
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs.1.trans h.1, h.2⟩, h.1⟩⟩
  have h2 := hardy_aux (a := a) (r := l) hg (T := {x | x.1 < x.2})
    (measurableSet_lt measurable_fst measurable_snd) (c := 2 / (a + 1)) (by positivity)
    (fun s hs => ?_) fun t ht => ?_
  · rw [show 4 / (a + 1) ^ 2 = (2 / (a + 1)) ^ 2 by rw [div_pow]; norm_num]
    refine le_trans (setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_).le h2
    rw [h1 s hs]
  · rw [h1 s hs]
    refine (lintegral_mono_set Ioo_subset_Ioi_self).trans
      ((lintegral_Ioi_rpow (by linarith) hs.1).trans_le ?_)
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show -((a + 3) / 2) + 1 = -(a + 1) / 2 by ring]
    field_simp
  · refine (lintegral_mono_set (show Ioo 0 l ∩ {s | s < t} ⊆ Ioo 0 t from
      fun s hs => ⟨hs.1.1, hs.2⟩)).trans
      ((lintegral_Ioo_zero_rpow (p := (a - 1) / 2) (by linarith) ht.1.le).trans_le ?_)
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show (a - 1) / 2 + 1 = (a + 1) / 2 by ring]
    field_simp

/-- **The case `a = -2`**: the classical inequality `∫₀ʳ (G(s) / s)² ds ≤ 4 ∫₀ʳ g²` for the
primitive `G(s) = ∫₀ˢ g`. -/
theorem lintegral_sq_div_sq_le {g : ℝ → ℝ≥0∞} (hg : Measurable g) (r : ℝ) :
    ∫⁻ s in Ioo 0 r, (∫⁻ t in Ioo 0 s, g t) ^ 2 * ENNReal.ofReal ((s ^ 2)⁻¹) ≤
      4 * ∫⁻ s in Ioo 0 r, g s ^ 2 := by
  have h := lintegral_hardy_left (a := -2) (by norm_num) hg r
  norm_num [Real.rpow_neg_ofNat] at h
  exact h

/-- **The case `a = 0`** from the right end: `∫₀ˡ (∫ₛˡ g)² ds ≤ 4 ∫₀ˡ (s g(s))² ds`. -/
theorem lintegral_sq_lintegral_Ioo_le {g : ℝ → ℝ≥0∞} (hg : Measurable g) (l : ℝ) :
    ∫⁻ s in Ioo 0 l, (∫⁻ t in Ioo s l, g t) ^ 2 ≤
      4 * ∫⁻ s in Ioo 0 l, g s ^ 2 * ENNReal.ofReal (s ^ 2) := by
  have h := lintegral_hardy_right (a := 0) (by norm_num) hg l
  norm_num at h
  exact h
