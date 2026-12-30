/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Extension by zero in `Lᵖ`

`MeasureTheory.Lp.extendZero`: the isometry from `Lᵖ` of a measurable set `s` to `Lᵖ` of the whole
space, which extends a function by zero.
-/

open Set Filter
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F] {p : ℝ≥0∞}
  {s : Set α}

private theorem memLp_indicator (hs : MeasurableSet s) (u : Lp F p (μ.restrict s)) :
    MemLp (s.indicator u) p μ :=
  (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp u)

variable [Fact (1 ≤ p)] (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]

/-- **The extension by zero**, as a linear isometry from `Lᵖ` of the set `s` to `Lᵖ`. -/
noncomputable def extendZero (hs : MeasurableSet s) :
    Lp F p (μ.restrict s) →ₗᵢ[𝕜] Lp F p μ where
  toFun u := (memLp_indicator hs u).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    rw [← indicator_add']
    exact (ae_eq_restrict_iff_indicator_ae_eq hs).1 (Lp.coeFn_add u v)
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    refine ((ae_eq_restrict_iff_indicator_ae_eq hs).1 (Lp.coeFn_smul c u)).trans ?_
    exact EventuallyEq.of_eq (indicator_const_smul s c u)
  norm_map' u := by
    refine (Lp.norm_toLp _ (memLp_indicator hs u)).trans ?_
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, Lp.norm_def]

variable {𝕜}

theorem coeFn_extendZero (hs : MeasurableSet s) (u : Lp F p (μ.restrict s)) :
    extendZero 𝕜 hs u =ᵐ[μ] s.indicator u :=
  (memLp_indicator hs u).coeFn_toLp

/-- The extension of the class of a function which vanishes outside `s`. -/
theorem extendZero_ae_eq (hs : MeasurableSet s) {u : Lp F p (μ.restrict s)} {f : α → F}
    (h : u =ᵐ[μ.restrict s] f) (hf : ∀ x ∉ s, f x = 0) : extendZero 𝕜 hs u =ᵐ[μ] f := by
  refine (coeFn_extendZero hs u).trans (((ae_eq_restrict_iff_indicator_ae_eq hs).1 h).trans ?_)
  rw [indicator_eq_self.2 fun x hx => by_contra fun h => hx (hf x h)]

end MeasureTheory.Lp
