/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.CompactnessExamples
import Geomlib.Hodge.DeRhamRestrict

/-!
# Example for the restriction of de Rham classes

The de Rham class of the angular form on the punctured plane, formed with the isomorphism
`DeRhamCohomologyOn.equivLoc`, restricts to a class that is not zero on every punctured disc about
the origin. The theorem on restrictions reduces this to the fact that the angular form is not exact
there.
-/

open Set MeasureTheory FormExamples MetricExamples HodgeExamples
open scoped Manifold

/-- **The class of the angular form on the punctured plane restricts to a class that is not zero**
on the punctured disc of radius `r`. -/
example {r : ℝ} (hr : 0 < r) (h : openAnnulus 0 r ⊆ ({0}ᶜ : Set ℂ)) :
    DeRhamCohomologyOn.restrict (hU := isOpen_openAnnulus 0 r) h
      ((DeRhamCohomologyOn.equivLoc ℝ 1 ℝ (isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℂ))
        (subset_univ _) isOpen_compl_singleton).symm
          (Submodule.Quotient.mk ⟨angularForm, angularForm_mem_locClosed⟩)) ≠ 0 := by
  rw [DeRhamCohomologyOn.restrict_equivLoc_symm, Ne,
    DeRhamCohomologyOn.equivLoc_symm_mk_eq_zero_iff]
  exact fun h' => not_exact_angularForm_openAnnulus le_rfl hr h'.2
