import Geomlib.MeasureTheory.MinkowskiIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lemma 6.10: the mean over the directions

Context: pure mathematics (spectral geometry). Section 6 of the paper "One limit for the hidden
dimensions": closed Ricci-flat 7-manifolds. The last part of the proof of Lemma 6.10 is a statement
on a probability space `Ω` (the unit sphere): `x ω` is the quotient of the volume densities at the
distance `r`, `ρ ω` the norm of the Jacobi operator at the point, and `h ω` the norm of `∇Rm` along
the geodesic. All constants are free.

* `integral_sq_le_of_riccati_mean`: the lower bound for the mean of `1 - x`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace RicciFlat

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The `L²` norm for functions with values in `[0, ∞]`. -/
private def lnorm (P : Measure Ω) (f : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)

private theorem lnorm_mono {f g : Ω → ℝ≥0∞} (h : ∀ ω, f ω ≤ g ω) : lnorm P f ≤ lnorm P g :=
  ENNReal.rpow_le_rpow (lintegral_mono fun ω => ENNReal.rpow_le_rpow (h ω) (by norm_num))
    (by norm_num)

private theorem lnorm_add_le {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    lnorm P (fun ω => f ω + g ω) ≤ lnorm P f + lnorm P g :=
  ENNReal.lintegral_Lp_add_le hf.aemeasurable hg.aemeasurable one_le_two

private theorem lnorm_const_mul (c : ℝ≥0∞) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    lnorm P (fun ω => c * f ω) = c * lnorm P f := by
  simp only [lnorm, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
  rw [lintegral_const_mul _ (hf.pow_const _), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul]
  norm_num

/-- `‖f‖ ≤ √a`, if `∫ f² ≤ a`. -/
private theorem lnorm_ofReal_le {f : Ω → ℝ} {a : ℝ}
    (h : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P ≤ ENNReal.ofReal a) (hf : ∀ ω, 0 ≤ f ω) :
    lnorm P (fun ω => ENNReal.ofReal (f ω)) ≤ ENNReal.ofReal √a := by
  have h1 : ∀ ω, ENNReal.ofReal (f ω) ^ (2 : ℝ) = ENNReal.ofReal (f ω ^ 2) := fun ω => by
    rw [ENNReal.ofReal_rpow_of_nonneg (hf ω) zero_le_two, Real.rpow_two]
  simp only [lnorm, h1]
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rcases le_total 0 a with ha | ha
  · rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), Real.sqrt_eq_rpow]
  · rw [ENNReal.ofReal_of_nonpos ha, Real.sqrt_eq_zero_of_nonpos ha]
    simp

/-- `√a ≤ ‖f‖`, if `a ≤ ∫ f²`. -/
private theorem le_lnorm_ofReal {f : Ω → ℝ} {a : ℝ}
    (h : ENNReal.ofReal a ≤ ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P) (hf : ∀ ω, 0 ≤ f ω) :
    ENNReal.ofReal √a ≤ lnorm P (fun ω => ENNReal.ofReal (f ω)) := by
  have h1 : ∀ ω, ENNReal.ofReal (f ω) ^ (2 : ℝ) = ENNReal.ofReal (f ω ^ 2) := fun ω => by
    rw [ENNReal.ofReal_rpow_of_nonneg (hf ω) zero_le_two, Real.rpow_two]
  simp only [lnorm, h1]
  refine Eq.trans_le ?_ (ENNReal.rpow_le_rpow h (by norm_num))
  rcases le_total 0 a with ha | ha
  · rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), Real.sqrt_eq_rpow]
  · rw [ENNReal.ofReal_of_nonpos ha, Real.sqrt_eq_zero_of_nonpos ha]
    simp

private theorem neg_log_le {ζ x : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1) (hx : 1 - ζ ≤ x) (hx1 : x ≤ 1) :
    -Real.log x ≤ (1 - x) / (1 - ζ) := by
  have h1 : 0 < 1 - ζ := sub_pos.2 hζ.2
  have hx0 := h1.trans_le hx
  have h2 := Real.one_sub_inv_le_log_of_pos hx0
  calc -Real.log x ≤ (1 - x) / x := by
        rw [sub_div, div_self hx0.ne', one_div]
        linarith
    _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.2 hx1) h1 hx

variable {x ρ : Ω → ℝ} {h : Ω → ℝ → ℝ} {g : ℝ → ℝ} {r ζ b m c G D : ℝ}

/-- The term with the norm of `∇Rm`. -/
private def gradTerm (b : ℝ) (h : Ω → ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (b / (3 * t ^ 2)) * ∫⁻ u in Ioc 0 t, ENNReal.ofReal ((t ^ 3 - u ^ 3) * h ω u)

private theorem measurable_gradTerm (hh : Measurable (Function.uncurry h)) :
    Measurable fun z : ℝ × Ω => gradTerm b h z.1 z.2 := by
  let s : Set ((ℝ × Ω) × ℝ) := {y | 0 < y.2 ∧ y.2 ≤ y.1.1}
  let f : (ℝ × Ω) × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal ((y.1.1 ^ 3 - y.2 ^ 3) * h y.1.2 y.2)
  have hs : MeasurableSet s := by
    have h1 : MeasurableSet {y : (ℝ × Ω) × ℝ | 0 < y.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h2 : MeasurableSet {y : (ℝ × Ω) × ℝ | y.2 ≤ y.1.1} :=
      measurableSet_le measurable_snd measurable_fst.fst
    exact h1.inter h2
  have h2 : Measurable fun y : (ℝ × Ω) × ℝ => h y.1.2 y.2 :=
    hh.comp (measurable_fst.snd.prodMk measurable_snd)
  have h0 : Measurable fun y : (ℝ × Ω) × ℝ => y.1.1 ^ 3 - y.2 ^ 3 := by fun_prop
  have hf : Measurable f := (h0.mul h2).ennreal_ofReal
  have h1 : ∀ z : ℝ × Ω, ∫⁻ u in Ioc 0 z.1, ENNReal.ofReal ((z.1 ^ 3 - u ^ 3) * h z.2 u) =
      ∫⁻ u, s.indicator f (z, u) := fun z => by
    rw [← lintegral_indicator measurableSet_Ioc]
    rfl
  have h3 : Measurable fun z : ℝ × Ω => ∫⁻ u, s.indicator f (z, u) :=
    (hf.indicator hs).lintegral_prod_right'
  have h4 : Measurable fun z : ℝ × Ω => ENNReal.ofReal (b / (3 * z.1 ^ 2)) := by fun_prop
  simp only [gradTerm, h1]
  exact h4.mul h3

/-- The norm of the term with the norm of `∇Rm`. -/
private theorem lnorm_gradTerm_le [IsFiniteMeasure P] (hb : 0 ≤ b) (hζ1 : 0 < 1 - ζ)
    (hh : Measurable (Function.uncurry h)) (hh0 : ∀ ω u, 0 ≤ h ω u) (hg0 : ∀ u, 0 ≤ g u)
    (hg : ∀ u ∈ Ioo 0 r, ∫⁻ ω, ENNReal.ofReal (h ω u ^ 2) ∂P ≤ ENNReal.ofReal (g u / (1 - ζ)))
    (hgi : IntervalIntegrable (fun u => √(g u)) volume 0 r) {t : ℝ} (ht : t ∈ Ioo 0 r)
    (hG : ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) * √(g u) ≤ 3 / 4 * t ^ 4 * √G) :
    lnorm P (gradTerm b h t) ≤ ENNReal.ofReal (b / 4 * √(G / (1 - ζ)) * t ^ 2) := by
  have ht0 := ht.1
  let k : Ω → ℝ → ℝ≥0∞ := fun ω u => ENNReal.ofReal ((t ^ 3 - u ^ 3) * h ω u)
  have h0 : Measurable fun z : Ω × ℝ => t ^ 3 - z.2 ^ 3 := by fun_prop
  have hk : Measurable (Function.uncurry k) := (h0.mul hh).ennreal_ofReal
  have h1 := ENNReal.lintegral_lintegral_sq_le (μ := P) (ν := volume.restrict (Ioc 0 t)) hk
  have h2 : ∀ u ∈ Ioc 0 t, lnorm P (fun ω => k ω u) ≤
      ENNReal.ofReal ((√(1 - ζ))⁻¹ * ((t ^ 3 - u ^ 3) * √(g u))) := fun u hu => by
    have h3 : 0 ≤ t ^ 3 - u ^ 3 := sub_nonneg.2 (pow_le_pow_left₀ hu.1.le hu.2 3)
    have h4 : Measurable fun ω => ENNReal.ofReal (h ω u) :=
      (hh.comp measurable_prodMk_right).ennreal_ofReal
    simp only [k, ENNReal.ofReal_mul h3]
    rw [lnorm_const_mul _ h4]
    refine (mul_le_mul' le_rfl (lnorm_ofReal_le (hg u ⟨hu.1, hu.2.trans_lt ht.2⟩)
      fun ω => hh0 ω u)).trans_eq ?_
    rw [← ENNReal.ofReal_mul h3, Real.sqrt_div (hg0 u)]
    congr 1
    ring
  have hsub : IntervalIntegrable (fun u => √(g u)) volume 0 t :=
    hgi.mono_set (by rw [uIcc_of_le ht0.le, uIcc_of_le (ht0.trans ht.2).le]
                     exact Icc_subset_Icc_right ht.2.le)
  have hi : IntervalIntegrable (fun u => (√(1 - ζ))⁻¹ * ((t ^ 3 - u ^ 3) * √(g u))) volume 0 t :=
    (hsub.continuousOn_mul (Continuous.continuousOn (by fun_prop))).const_mul _
  have h5 : ∫⁻ u in Ioc 0 t, ENNReal.ofReal ((√(1 - ζ))⁻¹ * ((t ^ 3 - u ^ 3) * √(g u))) =
      ENNReal.ofReal ((√(1 - ζ))⁻¹ * ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) * √(g u)) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht0.le]
    refine (ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      ht0.le).1 hi) ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun u hu => ?_))).symm
    have h3 : 0 ≤ t ^ 3 - u ^ 3 := sub_nonneg.2 (pow_le_pow_left₀ hu.1.le hu.2 3)
    positivity
  have h6 : 0 ≤ b / (3 * t ^ 2) := by positivity
  have hF : Measurable fun ω => ∫⁻ u in Ioc 0 t, k ω u := hk.lintegral_prod_right'
  calc lnorm P (gradTerm b h t)
      = ENNReal.ofReal (b / (3 * t ^ 2)) * lnorm P (fun ω => ∫⁻ u in Ioc 0 t, k ω u) :=
        lnorm_const_mul _ hF
    _ ≤ ENNReal.ofReal (b / (3 * t ^ 2)) * ∫⁻ u in Ioc 0 t, lnorm P (fun ω => k ω u) :=
        mul_le_mul' le_rfl h1
    _ ≤ ENNReal.ofReal (b / (3 * t ^ 2)) *
          ENNReal.ofReal ((√(1 - ζ))⁻¹ * ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) * √(g u)) :=
        mul_le_mul' le_rfl ((setLIntegral_mono' measurableSet_Ioc h2).trans_eq h5)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul h6]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ b / (3 * t ^ 2) * ((√(1 - ζ))⁻¹ * (3 / 4 * t ^ 4 * √G)) := by gcongr
          _ = _ := by
            rw [Real.sqrt_div' _ hζ1.le]
            field_simp

/-- The assembly of the three terms: Minkowski's inequality and Tonelli's theorem. -/
private theorem lintegral_sq_le_of_lnorm [SFinite P] {F₁ F₂ F₃ : ℝ → Ω → ℝ≥0∞}
    (hm1 : Measurable fun z : ℝ × Ω => F₁ z.1 z.2) (hm2 : Measurable fun z : ℝ × Ω => F₂ z.1 z.2)
    (hm3 : Measurable fun z : ℝ × Ω => F₃ z.1 z.2) {a₁ a₂ a₃ w : ℝ → ℝ} (hw : Measurable w)
    (hw0 : ∀ t ∈ Ioo 0 r, 0 ≤ w t) (h2 : ∀ t ∈ Ioo 0 r, 0 ≤ a₂ t) (h3 : ∀ t ∈ Ioo 0 r, 0 ≤ a₃ t)
    (b1 : ∀ t ∈ Ioo 0 r, ENNReal.ofReal (a₁ t) ≤ lnorm P (F₁ t))
    (b2 : ∀ t ∈ Ioo 0 r, lnorm P (F₂ t) ≤ ENNReal.ofReal (a₂ t))
    (b3 : ∀ t ∈ Ioo 0 r, lnorm P (F₃ t) ≤ ENNReal.ofReal (a₃ t)) :
    ∫⁻ t in Ioo 0 r, ENNReal.ofReal (w t * max (a₁ t - a₂ t - a₃ t) 0 ^ 2) ≤
      ∫⁻ ω, (∫⁻ t in Ioo 0 r, ENNReal.ofReal (w t) *
        (F₁ t ω - (F₂ t ω + F₃ t ω)) ^ (2 : ℝ)) ∂P := by
  let W : ℝ → Ω → ℝ≥0∞ := fun t ω => F₁ t ω - (F₂ t ω + F₃ t ω)
  have hmW : Measurable fun z : ℝ × Ω => W z.1 z.2 := hm1.sub (hm2.add hm3)
  have b4 : ∀ t ∈ Ioo 0 r, ENNReal.ofReal (max (a₁ t - a₂ t - a₃ t) 0 ^ 2) ≤
      ∫⁻ ω, W t ω ^ (2 : ℝ) ∂P := by
    intro t ht
    have hs2 : Measurable (F₂ t) := hm2.comp measurable_prodMk_left
    have hs3 : Measurable (F₃ t) := hm3.comp measurable_prodMk_left
    have hsW : Measurable (W t) := hmW.comp measurable_prodMk_left
    have h1 : ENNReal.ofReal (a₁ t) ≤ lnorm P (W t) +
        (ENNReal.ofReal (a₂ t) + ENNReal.ofReal (a₃ t)) :=
      calc _ ≤ lnorm P (F₁ t) := b1 t ht
        _ ≤ lnorm P (fun ω => W t ω + (F₂ t ω + F₃ t ω)) := lnorm_mono fun ω => le_tsub_add
        _ ≤ lnorm P (W t) + lnorm P (fun ω => F₂ t ω + F₃ t ω) := lnorm_add_le hsW (hs2.add hs3)
        _ ≤ _ := add_le_add le_rfl ((lnorm_add_le hs2 hs3).trans (add_le_add (b2 t ht) (b3 t ht)))
    have h4 : ENNReal.ofReal (max (a₁ t - a₂ t - a₃ t) 0) ≤ lnorm P (W t) := by
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le, sub_sub,
        ENNReal.ofReal_sub _ (add_nonneg (h2 t ht) (h3 t ht)), tsub_le_iff_right,
        ENNReal.ofReal_add (h2 t ht) (h3 t ht)]
      exact h1
    calc _ = ENNReal.ofReal (max (a₁ t - a₂ t - a₃ t) 0) ^ (2 : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) zero_le_two, Real.rpow_two]
      _ ≤ lnorm P (W t) ^ (2 : ℝ) := ENNReal.rpow_le_rpow h4 zero_le_two
      _ = _ := by
          rw [lnorm, ← ENNReal.rpow_mul]
          norm_num
  have h4 : Measurable fun z : ℝ × Ω => ENNReal.ofReal (w z.1) * W z.1 z.2 ^ (2 : ℝ) :=
    (hw.ennreal_ofReal.comp measurable_fst).mul (hmW.pow_const _)
  calc _ ≤ ∫⁻ t in Ioo 0 r, ∫⁻ ω, ENNReal.ofReal (w t) * W t ω ^ (2 : ℝ) ∂P := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        have h1 : Measurable fun ω => W t ω ^ (2 : ℝ) :=
          (hmW.comp measurable_prodMk_left).pow_const _
        rw [lintegral_const_mul _ h1, ENNReal.ofReal_mul (hw0 t ht)]
        exact mul_le_mul' le_rfl (b4 t ht)
    _ = _ := lintegral_lintegral_swap h4.aemeasurable

/-- The norm of the first term: `‖ρ‖² ≥ m - c D / ζ` on the set `x ≥ 1 - ζ`. -/
private theorem le_lnorm_restrict [IsProbabilityMeasure P] (hζ0 : 0 < ζ) (hx : Measurable x)
    (hx1 : ∀ ω, x ω ≤ 1) (hxi : Integrable (fun ω => 1 - x ω) P) (hD : D = ∫ ω, (1 - x ω) ∂P)
    (hρ : Measurable ρ) (hρ0 : ∀ ω, 0 ≤ ρ ω) (hρm : ∫ ω, ρ ω ^ 2 ∂P = m)
    (hρc : ∀ ω, ρ ω ^ 2 ≤ c) : ENNReal.ofReal √(m - c * D / ζ) ≤
      lnorm (P.restrict {ω | 1 - ζ ≤ x ω}) fun ω => ENNReal.ofReal (ρ ω) := by
  set A : Set Ω := {ω | 1 - ζ ≤ x ω}
  have hAm : MeasurableSet A := measurableSet_le measurable_const hx
  have hρi : Integrable (fun ω => ρ ω ^ 2) P :=
    Integrable.of_bound (C := c) (hρ.pow_const 2).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hρc ω)
  have hc0 : 0 ≤ c := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact (sq_nonneg _).trans (hρc ω)
  have h3 : ∫ ω in Aᶜ, ρ ω ^ 2 ∂P ≤ ∫ ω in Aᶜ, c * ((1 - x ω) / ζ) ∂P := by
    refine setIntegral_mono_on hρi.integrableOn ((hxi.div_const ζ).const_mul c).integrableOn
      hAm.compl fun ω hω => (hρc ω).trans (le_mul_of_one_le_right hc0 ?_)
    have h4 : ¬1 - ζ ≤ x ω := hω
    rw [le_div_iff₀ hζ0]
    linarith
  have h4 : ∫ ω in Aᶜ, c * ((1 - x ω) / ζ) ∂P ≤ c * D / ζ := by
    calc _ ≤ ∫ ω, c * ((1 - x ω) / ζ) ∂P := by
          refine setIntegral_le_integral ((hxi.div_const ζ).const_mul c) (.of_forall fun ω => ?_)
          exact mul_nonneg hc0 (div_nonneg (sub_nonneg.2 (hx1 ω)) hζ0.le)
      _ = _ := by rw [integral_const_mul, integral_div, ← hD, mul_div_assoc]
  have h5 := integral_add_compl hAm hρi
  refine le_lnorm_ofReal ?_ hρ0
  rw [← ofReal_integral_eq_lintegral_ofReal hρi.integrableOn (.of_forall fun ω => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The norm of the third term: `‖log x‖² ≤ -log (1 - ζ) D / (1 - ζ)` on the set `x ≥ 1 - ζ`. -/
private theorem lnorm_neg_log_le (hζ : ζ ∈ Ioo (0 : ℝ) 1) (hx : Measurable x)
    (hx0 : ∀ ω, 0 ≤ x ω) (hx1 : ∀ ω, x ω ≤ 1)
    (hDA : ∀ s : ℝ, 0 ≤ s → ∫⁻ ω in {ω | 1 - ζ ≤ x ω}, ENNReal.ofReal (s * (1 - x ω)) ∂P ≤
      ENNReal.ofReal (s * D)) :
    lnorm (P.restrict {ω | 1 - ζ ≤ x ω}) (fun ω => ENNReal.ofReal (-Real.log (x ω))) ≤
      ENNReal.ofReal √(-Real.log (1 - ζ) * D / (1 - ζ)) := by
  have hζ1 : 0 < 1 - ζ := sub_pos.2 hζ.2
  have hζ0 := hζ.1
  have hl0 : 0 ≤ -Real.log (1 - ζ) := neg_nonneg.2 (Real.log_nonpos hζ1.le (by linarith))
  have hln : ∀ ω, 0 ≤ -Real.log (x ω) := fun ω => neg_nonneg.2 (Real.log_nonpos (hx0 ω) (hx1 ω))
  refine lnorm_ofReal_le ?_ hln
  have h3 := hDA (-Real.log (1 - ζ) / (1 - ζ)) (by positivity)
  rw [show -Real.log (1 - ζ) * D / (1 - ζ) = -Real.log (1 - ζ) / (1 - ζ) * D by ring]
  refine (setLIntegral_mono' (measurableSet_le measurable_const hx) fun ω hω =>
    ENNReal.ofReal_le_ofReal ?_).trans h3
  have h4 := neg_log_le hζ hω (hx1 ω)
  have h5 : -Real.log (x ω) ≤ -Real.log (1 - ζ) := neg_le_neg (Real.log_le_log hζ1 hω)
  calc _ = -Real.log (x ω) * -Real.log (x ω) := by ring
    _ ≤ -Real.log (1 - ζ) * ((1 - x ω) / (1 - ζ)) := mul_le_mul h5 h4 (hln ω) hl0
    _ = _ := by ring

/-- **The mean over the directions.** The hypothesis `key` is the equation of Riccati along one
geodesic, with the estimates for its terms. -/
theorem integral_sq_le_of_riccati_mean [IsProbabilityMeasure P] (hr : 0 < r)
    (hζ : ζ ∈ Ioo (0 : ℝ) 1) (hb : 0 ≤ b) (hx : Measurable x) (hx0 : ∀ ω, 0 ≤ x ω)
    (hx1 : ∀ ω, x ω ≤ 1) (hD : D = ∫ ω, (1 - x ω) ∂P) (hρ : Measurable ρ) (hρ0 : ∀ ω, 0 ≤ ρ ω)
    (hρm : ∫ ω, ρ ω ^ 2 ∂P = m) (hρc : ∀ ω, ρ ω ^ 2 ≤ c)
    (hh : Measurable (Function.uncurry h)) (hh0 : ∀ ω u, 0 ≤ h ω u) (hg0 : ∀ u, 0 ≤ g u)
    (hg : ∀ u ∈ Ioo 0 r, ∫⁻ ω in {ω | 1 - ζ ≤ x ω}, ENNReal.ofReal (h ω u ^ 2) ∂P ≤
      ENNReal.ofReal (g u / (1 - ζ)))
    (hgi : IntervalIntegrable (fun u => √(g u)) volume 0 r)
    (hG : ∀ t ∈ Ioo 0 r, ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) * √(g u) ≤ 3 / 4 * t ^ 4 * √G)
    (key : ∀ ω, 1 - ζ ≤ x ω → ∫⁻ t in Ioo 0 r, ENNReal.ofReal (t * (1 - t / r)) *
      (ENNReal.ofReal (t / 3 * ρ ω) - (ENNReal.ofReal (b / (3 * t ^ 2)) *
          (∫⁻ u in Ioc 0 t, ENNReal.ofReal ((t ^ 3 - u ^ 3) * h ω u)) +
        ENNReal.ofReal (-Real.log (x ω) / (t * (1 - t / r))))) ^ (2 : ℝ) ≤
          ENNReal.ofReal (-Real.log (x ω))) :
    ∫ t in (0 : ℝ)..r, t * (1 - t / r) * (max (t * (1 / 3 * √(m - c * D / ζ)) -
        b / 4 * √(G / (1 - ζ)) * t ^ 2 -
          √(-Real.log (1 - ζ) * D / (1 - ζ)) / (t * (1 - t / r))) 0) ^ 2 ≤ D / (1 - ζ) := by
  have hζ1 : 0 < 1 - ζ := sub_pos.2 hζ.2
  have hAm : MeasurableSet {ω | 1 - ζ ≤ x ω} := measurableSet_le measurable_const hx
  have hxm : Measurable fun ω => 1 - x ω := measurable_const.sub hx
  have hxi : Integrable (fun ω => 1 - x ω) P := by
    refine Integrable.of_bound (C := 1) hxm.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (hx1 ω))]
    linarith [hx0 ω]
  have hD0 : 0 ≤ D := hD ▸ integral_nonneg fun ω => sub_nonneg.2 (hx1 ω)
  -- a multiple of `1 - x`, integrated over the set `x ≥ 1 - ζ`
  have hDA : ∀ s : ℝ, 0 ≤ s → ∫⁻ ω in {ω | 1 - ζ ≤ x ω}, ENNReal.ofReal (s * (1 - x ω)) ∂P ≤
      ENNReal.ofReal (s * D) := fun s hs => by
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    simp only [ENNReal.ofReal_mul hs]
    rw [lintegral_const_mul _ hxm.ennreal_ofReal, hD,
      ofReal_integral_eq_lintegral_ofReal hxi (.of_forall fun ω => sub_nonneg.2 (hx1 ω))]
  have hw0 : ∀ t ∈ Ioo 0 r, 0 < t * (1 - t / r) := fun t ht =>
    mul_pos ht.1 (sub_pos.2 ((div_lt_one hr).2 ht.2))
  have hw : Measurable fun t : ℝ => t * (1 - t / r) := by fun_prop
  have hm1 : Measurable fun z : ℝ × Ω => ENNReal.ofReal (z.1 / 3 * ρ z.2) := by
    have h1 : Measurable fun z : ℝ × Ω => z.1 / 3 * ρ z.2 := by fun_prop
    exact h1.ennreal_ofReal
  have hm3 : Measurable fun z : ℝ × Ω =>
      ENNReal.ofReal (-Real.log (x z.2) / (z.1 * (1 - z.1 / r))) := by
    have h1 : Measurable fun z : ℝ × Ω => -Real.log (x z.2) / (z.1 * (1 - z.1 / r)) := by fun_prop
    exact h1.ennreal_ofReal
  have main := lintegral_sq_le_of_lnorm (P := P.restrict {ω | 1 - ζ ≤ x ω}) (r := r)
    (F₁ := fun t ω => ENNReal.ofReal (t / 3 * ρ ω)) (F₂ := gradTerm b h)
    (F₃ := fun t ω => ENNReal.ofReal (-Real.log (x ω) / (t * (1 - t / r))))
    (a₁ := fun t => t * (1 / 3 * √(m - c * D / ζ)))
    (a₂ := fun t => b / 4 * √(G / (1 - ζ)) * t ^ 2)
    (a₃ := fun t => √(-Real.log (1 - ζ) * D / (1 - ζ)) / (t * (1 - t / r)))
    (w := fun t => t * (1 - t / r)) hm1 (measurable_gradTerm hh) hm3 hw
    (fun t ht => (hw0 t ht).le) (fun t _ => by positivity)
    (fun t ht => div_nonneg (Real.sqrt_nonneg _) (hw0 t ht).le) (fun t ht => ?_)
    (fun t ht => lnorm_gradTerm_le hb hζ1 hh hh0 hg0 hg hgi ht (hG t ht)) (fun t ht => ?_)
  · have hq : Measurable fun t => t * (1 - t / r) * (max (t * (1 / 3 * √(m - c * D / ζ)) -
        b / 4 * √(G / (1 - ζ)) * t ^ 2 -
          √(-Real.log (1 - ζ) * D / (1 - ζ)) / (t * (1 - t / r))) 0) ^ 2 := by fun_prop
    have b5 : ∫⁻ ω in {ω | 1 - ζ ≤ x ω}, ENNReal.ofReal (-Real.log (x ω)) ∂P ≤
        ENNReal.ofReal (D / (1 - ζ)) := by
      rw [div_eq_inv_mul]
      refine le_trans (setLIntegral_mono' hAm fun ω hω => ENNReal.ofReal_le_ofReal ?_)
        (hDA _ (inv_nonneg.2 hζ1.le))
      rw [← div_eq_inv_mul]
      exact neg_log_le hζ hω (hx1 ω)
    rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo,
      integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioo).2
        (.of_forall fun t ht => mul_nonneg (hw0 t ht).le (sq_nonneg _))) hq.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hD0 hζ1.le)
      (main.trans ((setLIntegral_mono' hAm key).trans b5))
  · have ht3 : 0 ≤ t / 3 := by linarith [ht.1]
    simp only [ENNReal.ofReal_mul ht3]
    rw [lnorm_const_mul _ hρ.ennreal_ofReal,
      show t * (1 / 3 * √(m - c * D / ζ)) = t / 3 * √(m - c * D / ζ) by ring,
      ENNReal.ofReal_mul ht3]
    exact mul_le_mul' le_rfl (le_lnorm_restrict hζ.1 hx hx1 hxi hD hρ hρ0 hρm hρc)
  · have h0 : 0 ≤ (t * (1 - t / r))⁻¹ := inv_nonneg.2 (hw0 t ht).le
    have e1 : ∀ y, y / (t * (1 - t / r)) = (t * (1 - t / r))⁻¹ * y := fun y => div_eq_inv_mul _ _
    have h2 : Measurable fun ω => ENNReal.ofReal (-Real.log (x ω)) :=
      (Real.measurable_log.comp hx).neg.ennreal_ofReal
    simp only [e1, ENNReal.ofReal_mul h0]
    rw [lnorm_const_mul _ h2]
    exact mul_le_mul' le_rfl (lnorm_neg_log_le hζ hx hx0 hx1 hDA)

end RicciFlat
