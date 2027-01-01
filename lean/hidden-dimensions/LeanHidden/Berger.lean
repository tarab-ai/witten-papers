/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lie.BergerSpectrum
import LeanHidden.ExamplesSphere

/-!
# The mass number of the Berger space `SO(5) / SO(3)`

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, the table of Section 8, row "`SO(5)/SO(3)`,
irreducible `SO(3)` (Berger)": `m = 6.9219`, `λ₁` in [LRT].

The space is `Matrix.IsBergerSpace c P`: the quotient of `SO(5)` by the image of `SO(3)` under its
representation on the trace-free symmetric `3 × 3` matrices, with `c` times the distance between
the cosets. The scale `c = √3` is the metric of minus the Killing form of `so(5)`, which is
`3 tr (XᵀX)`.

## Main statements

* `Matrix.IsBergerSpace.vol_real_univ`, in the library: `V = c⁷ 2^{7/2} 16 π⁴ / (3 · 5^{3/2})`.
* `LRTBerger`: `λ₁ = 8/3` for `c = √3`.
* `LRTBergerEinstein`: the space is a closed Einstein manifold with the constant `9/20`.
* `massNumber_berger`: `m = 4 (16 π⁴ / (3 · 5^{3/2}))^{1/7} = 6.9219`.
* `exists_massNumber_berger`: the space exists.
-/

open MeasureTheory Set MetricMeasure Matrix
open scoped NNReal

noncomputable section

/-- **The first eigenvalue of the Berger space** with the metric of minus the Killing form is `8/3`.
This is the value of Lauret, Rossi Bertone and Tolcachier, *First Laplace eigenvalue of strongly
isotropy irreducible spaces* (arXiv:2511.14463), Table 3, no. 5, for `Sp(2)/ℤ₂ / SO(3)`, where
`Sp(2)/ℤ₂ = SO(5)`. -/
theorem LRTBerger (P : Type) [MetricSpace P] [MeasurableSpace P] [BorelSpace P]
    (hP : IsBergerSpace (NNReal.sqrt 3) P) : firstEigenvalue (vol 7 P) = 8 / 3 := by
  rw [hP.firstEigenvalue_eq (by positivity), Real.coe_sqrt, Real.sq_sqrt (by positivity)]
  norm_num

/-- **The Berger space is a closed Einstein manifold** with the constant `9/20`, for the metric of
minus the Killing form. This is the value in the same paper, introduction and Table 3, no. 5. -/
theorem LRTBergerEinstein (P : Type) [MetricSpace P] (hP : IsBergerSpace (NNReal.sqrt 3) P) :
    IsClosedEinstein 7 (9 / 20) P := by
  have h := hP.isClosedEinstein (by positivity)
  rw [Real.coe_sqrt, Real.sq_sqrt (by positivity)] at h
  norm_num at h
  exact h

/-- The Berger space has `Ric ≥ 0`. -/
theorem isClosedRicciNonneg_berger {P : Type} [MetricSpace P]
    (hP : IsBergerSpace (NNReal.sqrt 3) P) : IsClosedRicciNonneg 7 P :=
  (LRTBergerEinstein P hP).isClosedRicciNonneg (by norm_num)

/-- The volume of the Berger space with the metric of minus the Killing form. -/
theorem vol_berger {P : Type*} [MetricSpace P] [MeasurableSpace P] [BorelSpace P]
    (hP : IsBergerSpace (NNReal.sqrt 3) P) :
    (vol 7 P).real univ = 27 * √3 * (2 ^ 3 * √2 * (16 * Real.pi ^ 4 / (3 * (5 * √5)))) := by
  rw [hP.vol_real_univ (by positivity), Real.coe_sqrt, NNReal.coe_ofNat]
  congr 1
  rw [show √3 ^ 7 = (√3 ^ 2) ^ 3 * √3 by ring, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **The Berger space**: `m = √(8/3) V^{1/7} = 4 (16 π⁴ / (3 · 5^{3/2}))^{1/7} = 6.9219`. -/
theorem massNumber_berger {P : Type} [MetricSpace P] [MeasurableSpace P]
    [BorelSpace P] (hP : IsBergerSpace (NNReal.sqrt 3) P) :
    massNumber 7 P ∈ Ioo (6.9218 : ℝ) 6.9219 := by
  have h1 : (3.141592 : ℝ) ^ 8 < Real.pi ^ 8 := by gcongr; exact Real.pi_gt_d6
  have h2 : Real.pi ^ 8 < (3.141593 : ℝ) ^ 8 := by gcongr; exact Real.pi_lt_d6
  rw [massNumber, LRTBerger P hP, vol_berger hP]
  have h4 : (27 * √3 * (2 ^ 3 * √2 * (16 * Real.pi ^ 4 / (3 * (5 * √5))))) ^ 2 =
      27 ^ 2 * 3 * (2 ^ 6 * 2 * (16 ^ 2 * Real.pi ^ 8 / (9 * (25 * 5)))) := by
    have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h7 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    simp only [mul_pow, div_pow, h5, h6, h7]
    ring
  have h3 := sqrt_mul_rpow_mem_Ioo (n := 7) (l := 8 / 3)
    (V := 27 * √3 * (2 ^ 3 * √2 * (16 * Real.pi ^ 4 / (3 * (5 * √5))))) (a := 6.9218)
    (b := 6.9219) (by norm_num) (by norm_num) (by positivity) (by norm_num)
    (by rw [h4]; norm_num at h1 ⊢; linarith) (by rw [h4]; norm_num at h2 ⊢; linarith)
  exact_mod_cast h3

/-- The Berger space exists, it is compact, and its number `m` is `6.9219`. -/
theorem exists_massNumber_berger :
    ∃ (P : Type) (_ : MetricSpace P) (_ : MeasurableSpace P) (_ : BorelSpace P),
      IsBergerSpace (NNReal.sqrt 3) P ∧ CompactSpace P ∧
        massNumber 7 P ∈ Ioo (6.9218 : ℝ) 6.9219 := by
  obtain ⟨P, _, hP⟩ := exists_isBergerSpace (NNReal.sqrt 3)
  let : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  exact ⟨P, inferInstance, borel P, inferInstance, hP, hP.compactSpace (by positivity),
    massNumber_berger hP⟩

end
