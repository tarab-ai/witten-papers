/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bounds for integrals: Fatou for the Bochner integral, and a supporting line

* `integrable_and_integral_le_of_tendsto`: if `g i ≥ 0` tends to `f` almost everywhere and
  `∫ g i ≤ b i` with `b i → c`, then `f` is integrable and `∫ f ≤ c`.
* `mul_measureReal_univ_le_integral_of_line`: Jensen's inequality for a finite measure whose mean is
  only bounded from above, for a function with a supporting line that does not increase.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Fatou's lemma for the Bochner integral.** If the functions `g i ≥ 0` tend to `f` almost
everywhere, and `∫ g i ≤ b i` with `b i → c`, then `f` is integrable and `∫ f ≤ c`. -/
theorem integrable_and_integral_le_of_tendsto {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] {g : ι → α → ℝ} {f : α → ℝ} {b : ι → ℝ} {c : ℝ}
    (hm : ∀ i, AEStronglyMeasurable (g i) μ) (hg : ∀ᶠ i in l, Integrable (g i) μ)
    (h0 : ∀ᶠ i in l, 0 ≤ᵐ[μ] g i) (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => g i x) l (𝓝 (f x)))
    (hb : Tendsto b l (𝓝 c)) (hgb : ∀ᶠ i in l, ∫ x, g i x ∂μ ≤ b i) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ c := by
  have hc : 0 ≤ c := by
    refine ge_of_tendsto hb ?_
    filter_upwards [h0, hgb] with i h1 h2 using (integral_nonneg_of_ae h1).trans h2
  have hfm : AEStronglyMeasurable f μ := aestronglyMeasurable_of_tendsto_ae l hm hlim
  have hf0 : 0 ≤ᵐ[μ] f := by
    obtain ⟨u, hu⟩ := l.exists_seq_tendsto
    have h1 : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, 0 ≤ g (u n) x := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually h0)
      have h2 : ∀ᵐ x ∂μ, ∀ n, N ≤ n → 0 ≤ g (u n) x :=
        ae_all_iff.2 fun n => by
          by_cases h : N ≤ n
          · filter_upwards [hN n h] with x hx _ using hx
          · exact ae_of_all _ fun x h' => absurd h' h
      filter_upwards [h2] with x hx using eventually_atTop.2 ⟨N, hx⟩
    filter_upwards [h1, hlim] with x h2 h3 using ge_of_tendsto (h3.comp hu) h2
  have key : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal c := by
    calc ∫⁻ x, ENNReal.ofReal (f x) ∂μ
        = ∫⁻ x, liminf (fun i => ENNReal.ofReal (g i x)) l ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with x hx
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
      _ ≤ liminf (fun i => ∫⁻ x, ENNReal.ofReal (g i x) ∂μ) l :=
          lintegral_liminf_le' fun i => (hm i).aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun i => ENNReal.ofReal (b i)) l := by
          refine liminf_le_liminf ?_
          filter_upwards [hg, h0, hgb] with i h1 h2 h3
          rw [← ofReal_integral_eq_lintegral_ofReal h1 h2]
          exact ENNReal.ofReal_le_ofReal h3
      _ = ENNReal.ofReal c := ((ENNReal.continuous_ofReal.tendsto _).comp hb).liminf_eq
  have hfi : Integrable f μ :=
    ⟨hfm, (hasFiniteIntegral_iff_ofReal hf0).2 (key.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hf0] at key
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 key

/-- **Jensen's inequality with a bound for the mean.** If `φ x ≥ y - k (f x - a)` almost everywhere
with `k ≥ 0`, and `∫ f ≤ a μ(α)`, then `y μ(α) ≤ ∫ φ`. -/
theorem mul_measureReal_univ_le_integral_of_line [IsFiniteMeasure μ] {f φ : α → ℝ} {a k y : ℝ}
    (hf : Integrable f μ) (hφ : Integrable φ μ) (hk : 0 ≤ k)
    (h : ∀ᵐ x ∂μ, y - k * (f x - a) ≤ φ x) (ha : ∫ x, f x ∂μ ≤ a * μ.real Set.univ) :
    y * μ.real Set.univ ≤ ∫ x, φ x ∂μ := by
  have hi : Integrable (fun x => k * (f x - a)) μ := (hf.sub (integrable_const a)).const_mul k
  have h1 : ∫ x, (y - k * (f x - a)) ∂μ ≤ ∫ x, φ x ∂μ :=
    integral_mono_ae ((integrable_const y).sub hi) hφ h
  rw [integral_sub (integrable_const y) hi, integral_const_mul,
    integral_sub hf (integrable_const a), integral_const, integral_const, smul_eq_mul,
    smul_eq_mul] at h1
  nlinarith

/-- An example for Fatou's lemma: the functions `min |x| n` and the point measure at `1`. -/
example : Integrable (fun x : ℝ => |x|) (Measure.dirac (1 : ℝ)) ∧
    ∫ x, |x| ∂(Measure.dirac (1 : ℝ)) ≤ 1 := by
  refine integrable_and_integral_le_of_tendsto (l := atTop) (g := fun (n : ℕ) x => min |x| n)
    (b := fun _ => 1) (fun n => ?_) ?_ ?_ ?_ tendsto_const_nhds ?_
  · exact (continuous_abs.min continuous_const).aestronglyMeasurable
  · exact Eventually.of_forall fun n => integrable_dirac (by simp)
  · exact Eventually.of_forall fun n => ae_of_all _ fun x => le_min (abs_nonneg x) n.cast_nonneg
  · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with n hn
    exact (min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))).symm
  · exact Eventually.of_forall fun n => by simp

/-- An example for Jensen's inequality with a bound for the mean: the exponential function and the
point measure at `1`, with the mean bounded by `2`. -/
example : Real.exp (-2) * (Measure.dirac (1 : ℝ)).real Set.univ ≤
    ∫ x, Real.exp (-x) ∂(Measure.dirac (1 : ℝ)) :=
  mul_measureReal_univ_le_integral_of_line (f := fun x => x) (a := 2) (k := Real.exp (-2))
    (integrable_dirac (by simp)) (integrable_dirac (by simp)) (Real.exp_pos _).le
    (ae_of_all _ fun x => by
      have h1 := Real.add_one_le_exp (2 - x)
      have h2 : Real.exp (-x) = Real.exp (-2) * Real.exp (2 - x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h2]
      nlinarith [Real.exp_pos (-2)])
    (by simp)
