/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Integrals with a weight that does not increase

If all integrals `∫₀^t g` are non-positive, and `θ ≥ 0` does not increase, then `∫₀^R g θ ≤ 0`.
The proof uses the layer cake formula; no Stieltjes measure is needed.
-/

open MeasureTheory Set

/-- **A weight that does not increase keeps the sign of the primitive**: if `∫₀^t g ≤ 0` for all
`t ∈ [0, R]`, and `θ ≥ 0` does not increase on `(0, R)`, then `∫₀^R g θ ≤ 0`. -/
theorem intervalIntegral_mul_antitoneOn_nonpos {g θ : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hg : IntervalIntegrable g volume 0 R) (hG : ∀ t ∈ Icc 0 R, ∫ r in (0 : ℝ)..t, g r ≤ 0)
    (hθ : AntitoneOn θ (Ioo 0 R)) (h0 : ∀ r ∈ Ioo 0 R, 0 ≤ θ r)
    (hi : IntervalIntegrable (fun r => g r * θ r) volume 0 R) :
    ∫ r in (0 : ℝ)..R, g r * θ r ≤ 0 := by
  have hθm : AEMeasurable θ (volume.restrict (Ioo 0 R)) :=
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hθ
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR] at hg hi
  have hgm : AEMeasurable g (volume.restrict (Ioo 0 R)) := hg.aestronglyMeasurable.aemeasurable
  -- the superlevel sets of `θ` are intervals that start at `0`
  have hS : ∀ s : ℝ, ∃ t ∈ Icc 0 R, ({r | s < θ r} ∩ Ioo 0 R : Set ℝ) =ᵐ[volume] Ioc 0 t := by
    intro s
    set S : Set ℝ := {r | s < θ r} ∩ Ioo 0 R with hSdef
    rcases S.eq_empty_or_nonempty with h | ⟨r₀, hr₀⟩
    · exact ⟨0, ⟨le_rfl, hR⟩, by rw [h, Ioc_self]⟩
    have hb : BddAbove S := ⟨R, fun r hr => hr.2.2.le⟩
    refine ⟨sSup S, ⟨hr₀.2.1.le.trans (le_csSup hb hr₀), csSup_le ⟨r₀, hr₀⟩
      fun r hr => hr.2.2.le⟩, ?_⟩
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (sSup S))] with r hr1
    refine ⟨fun hr => ⟨hr.2.1, le_csSup hb hr⟩, fun hr => ?_⟩
    obtain ⟨r₁, h1, h2⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀⟩ (lt_of_le_of_ne hr.2 hr1)
    have h3 : r ∈ Ioo 0 R := ⟨hr.1, h2.trans h1.2.2⟩
    exact ⟨h1.1.trans_le (hθ h3 h1.2 h2.le), h3⟩
  -- the positive part and the negative part of `g` as measures
  have key : ∫⁻ r in Ioo 0 R, ENNReal.ofReal (g r) * ENNReal.ofReal (θ r) ≤
      ∫⁻ r in Ioo 0 R, ENNReal.ofReal (-g r) * ENNReal.ofReal (θ r) := by
    have hac : ∀ f : ℝ → ENNReal, (volume.restrict (Ioo 0 R)).withDensity f ≪
        volume.restrict (Ioo 0 R) := fun f => withDensity_absolutelyContinuous _ _
    have h1 : ∀ f : ℝ → ENNReal, AEMeasurable f (volume.restrict (Ioo 0 R)) →
        ∫⁻ r in Ioo 0 R, f r * ENNReal.ofReal (θ r) = ∫⁻ s in Ioi (0 : ℝ),
          ((volume.restrict (Ioo 0 R)).withDensity f) {r | s < θ r} := by
      intro f hf
      rw [← lintegral_eq_lintegral_meas_lt _ ((hac f).ae_le
          ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall h0))) (hθm.mono_ac (hac f)),
        lintegral_withDensity_eq_lintegral_mul₀ hf hθm.ennreal_ofReal]
      rfl
    have hgn : AEMeasurable (fun r => ENNReal.ofReal (-g r)) (volume.restrict (Ioo 0 R)) :=
      hgm.neg.ennreal_ofReal
    rw [h1 _ hgm.ennreal_ofReal, h1 _ hgn]
    refine lintegral_mono fun s => ?_
    obtain ⟨t, ht, hSt⟩ := hS s
    have hms : NullMeasurableSet {r | s < θ r} (volume.restrict (Ioo 0 R)) :=
      nullMeasurableSet_lt aemeasurable_const hθm
    have h2 : ∀ f : ℝ → ENNReal, AEMeasurable f (volume.restrict (Ioo 0 R)) →
        ((volume.restrict (Ioo 0 R)).withDensity f) {r | s < θ r} = ∫⁻ r in Ioc 0 t, f r := by
      intro f hf
      rw [withDensity_apply₀ _ hms, Measure.restrict_restrict₀ hms, Measure.restrict_congr_set hSt]
    beta_reduce
    rw [h2 _ hgm.ennreal_ofReal, h2 _ hgn]
    have h3 : IntegrableOn g (Ioc 0 t) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).2 (hg.mono_set (Ioo_subset_Ioo le_rfl ht.2))
    have h4 := hG t ht
    rw [intervalIntegral.integral_of_le ht.1,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part h3, sub_nonpos] at h4
    exact (ENNReal.toReal_le_toReal h3.lintegral_lt_top.ne h3.neg.lintegral_lt_top.ne).1 h4
  rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, sub_nonpos]
  refine ENNReal.toReal_mono hi.neg.lintegral_lt_top.ne ?_
  have h5 : ∀ f : ℝ → ℝ, ∫⁻ r in Ioo 0 R, ENNReal.ofReal (f r * θ r) =
      ∫⁻ r in Ioo 0 R, ENNReal.ofReal (f r) * ENNReal.ofReal (θ r) := fun f =>
    setLIntegral_congr_fun measurableSet_Ioo fun r hr => by
      simp only [ENNReal.ofReal_mul' (h0 r hr)]
  have h6 := h5 fun r => -g r
  simp only [neg_mul] at h6
  rw [h5 g, h6]
  exact key
