/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.SpecialFunctions.Bessel

/-!
# The first zero of a Bessel function
-/

open Set

noncomputable section

namespace MetricMeasure

/-- The first positive zero of the Bessel function `J_{n/2}`. -/
def besselZero (n : ℕ) : ℝ := sInf {x : ℝ | 0 < x ∧ Complex.besselJ (n / 2) x = 0}

end MetricMeasure
