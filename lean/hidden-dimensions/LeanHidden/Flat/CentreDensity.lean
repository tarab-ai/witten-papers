/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lattice.PeriodicPacking
import LeanHidden.Flat.SevenCertificate

/-!
# The centre density of the function of Theorem 3.6

Context (true and complete): pure mathematics, sphere packings and spectral geometry of flat
orbifolds. Nothing here concerns cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 3.4: "The bound of Cohn and Elkies is
practically the same: they give the centre density `0.06933`, and our function gives `0.069313`."
Nothing is assumed.

## Main statements

* `centerDensity_le_seven`: a periodic packing of balls in `ℝ⁷` has centre density `≤ 0.069313`.
* `centerDensity_function_seven`: the number `(r/2)⁷ f(0) / 𝓕 f(0)` of the function `f` of the paper
  with its number `r`, `2π r² = 1164827043/98044913`, lies between `0.069312` and `0.069313`.
* `latticeDensity_le_seven`: the case of a lattice.
-/

open Real Module PolyPos MeasureTheory
open scoped SchwartzMap FourierTransform ComplexOrder

namespace FlatOrbifold

open Seven

/-- `f 0 / 𝓕 f 0` for the function of Theorem 3.6. -/
theorem ratio_seven : (polyGaussian 7 pInt 0).re / (𝓕 (polyGaussian 7 pInt) 0).re ∈
    Set.Icc (0.954383049468048 : ℝ) 0.954383049468049 := by
  have h0 (p : List ℤ) : (polyGaussian 7 p 0).re = p.getD 0 0 := by
    simp [polyGaussian_apply, ev_eq_eval, ← Polynomial.coeff_zero_eq_eval_zero, coeff_toPoly]
  have hF : 𝓕 (polyGaussian 7 pInt) = polyGaussian 7 (fourierList 7 pInt) :=
    fourier_polyGaussian 7 pInt
  have hq : (0 : ℝ) < (fourierList 7 pInt).getD 0 0 := by
    exact_mod_cast (by decide +kernel : 0 < (fourierList 7 pInt).getD 0 0)
  have h1 : 954383049468048 * (fourierList 7 pInt).getD 0 0 ≤ pInt.getD 0 0 * 10 ^ 15 := by
    decide +kernel
  have h2 : pInt.getD 0 0 * 10 ^ 15 ≤ 954383049468049 * (fourierList 7 pInt).getD 0 0 := by
    decide +kernel
  have h3 : (954383049468048 : ℝ) * ((fourierList 7 pInt).getD 0 0 : ℤ) ≤
      (pInt.getD 0 0 : ℤ) * 10 ^ 15 := by exact_mod_cast h1
  have h4 : ((pInt.getD 0 0 : ℤ) : ℝ) * 10 ^ 15 ≤
      954383049468049 * ((fourierList 7 pInt).getD 0 0 : ℤ) := by exact_mod_cast h2
  rw [hF, h0, h0]
  constructor
  · rw [le_div_iff₀ hq]
    linarith
  · rw [div_le_iff₀ hq]
    linarith

private theorem sq_density {t : ℝ} (ht : 0 ≤ t) (ρ : ℝ) :
    ((√(t / (2 * π)) / 2) ^ 7 * ρ) ^ 2 = (t / (8 * π)) ^ 7 * ρ ^ 2 := by
  have h : (√(t / (2 * π)) / 2) ^ 2 = t / (8 * π) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  calc _ = ((√(t / (2 * π)) / 2) ^ 2) ^ 7 * ρ ^ 2 := by ring
    _ = _ := by rw [h]

/-- **The centre density of the function of the paper**: the number `(r/2)⁷ f 0 / 𝓕 f 0` with
`2π r² = 1164827043 / 98044913` lies between `0.069312` and `0.069313`. -/
theorem centerDensity_function_seven :
    (√(1164827043 / 98044913 / (2 * π)) / 2) ^ 7 *
      ((polyGaussian 7 pInt 0).re / (𝓕 (polyGaussian 7 pInt) 0).re) ∈
        Set.Ioo (0.069312 : ℝ) 0.069313 := by
  obtain ⟨h1, h2⟩ := ratio_seven
  set ρ := (polyGaussian 7 pInt 0).re / (𝓕 (polyGaussian 7 pInt) 0).re
  have hρ : 0 < ρ := by linarith
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs := sq_density (t := 1164827043 / 98044913) (by norm_num) ρ
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [hs]
    calc (0.069312 : ℝ) ^ 2
        < (1164827043 / 98044913 / (8 * 3.141593)) ^ 7 * 0.954383049468048 ^ 2 := by norm_num
      _ ≤ _ := by gcongr
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [hs]
    calc (1164827043 / 98044913 / (8 * π)) ^ 7 * ρ ^ 2
        ≤ (1164827043 / 98044913 / (8 * 3.141592)) ^ 7 * 0.954383049468049 ^ 2 := by gcongr
      _ < _ := by norm_num

/-- **Every periodic packing of balls in `ℝ⁷` has centre density at most `0.069313`.** The centres
are the points `vᵢ + w`, `w ∈ L`, `i ∈ ι`, their mutual distances are at least `d`, and the balls
have the radius `d / 2`. -/
theorem centerDensity_le_seven {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 7))) [DiscreteTopology L] [IsZLattice ℝ L]
    {v : ι → EuclideanSpace ℝ (Fin 7)} {d : ℝ} (hd : 0 < d)
    (h : PeriodicPacking.IsSeparated L v d) :
    Fintype.card ι * (d / 2) ^ 7 / ZLattice.covolume L volume ≤ 0.069313 := by
  have hF : 𝓕 (polyGaussian 7 pInt) = polyGaussian 7 (fourierList 7 pInt) :=
    fourier_polyGaussian 7 pInt
  have hr : 0 < √(1164827043 / 98044913 / (2 * π)) := by positivity
  have hr2 : 2 * π * √(1164827043 / 98044913 / (2 * π)) ^ 2 = 1164827043 / 98044913 := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hpos (x : EuclideanSpace ℝ (Fin 7)) : 0 < 𝓕 (polyGaussian 7 pInt) x := by
    rw [hF, polyGaussian_apply]
    have := ev_fourierList_pInt_pos (t := 2 * π * ‖x‖ ^ 2) (by positivity)
    exact_mod_cast mul_pos this (Real.exp_pos _)
  have h7 := centerDensity_function_seven.2.le
  have hneg (x : EuclideanSpace ℝ (Fin 7)) (hx : √(1164827043 / 98044913 / (2 * π)) ≤ ‖x‖) :
      polyGaussian 7 pInt x ≤ 0 := by
    rw [polyGaussian_apply]
    have h2 : 2 * π * √(1164827043 / 98044913 / (2 * π)) ^ 2 ≤ 2 * π * ‖x‖ ^ 2 := by gcongr
    rw [hr2] at h2
    have h3 := ev_pInt_neg (t := 2 * π * ‖x‖ ^ 2) (le_trans (by norm_num) h2)
    exact_mod_cast (mul_neg_of_neg_of_pos h3 (Real.exp_pos _)).le
  clear hF
  generalize polyGaussian 7 pInt = f at hpos h7 hneg
  have h1 := h.centerDensity_le hd hr hneg (fun x => (hpos x).le) (hpos 0)
  rw [finrank_euclideanSpace_fin] at h1
  exact h1.trans h7

/-- The case of a lattice: the density of the packing of balls is at most `0.069313 ω₇`. -/
theorem latticeDensity_le_seven (L : Submodule ℤ (EuclideanSpace ℝ (Fin 7))) [DiscreteTopology L]
    [IsZLattice ℝ L] : latticeDensity L ≤ MetricMeasure.omega 7 * 0.069313 := by
  have h := centerDensity_le_seven L (minNorm_pos L) (PeriodicPacking.isSeparated_lattice L)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h
  rw [latticeDensity, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (MetricMeasure.omega_pos 7).le

end FlatOrbifold
