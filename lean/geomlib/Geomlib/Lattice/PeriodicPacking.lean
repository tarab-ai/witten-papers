/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Trace
import Geomlib.Fourier.LatticePoisson
import Geomlib.Lattice.MinNorm
import Mathlib.Analysis.Complex.Order

/-!
# The linear programming bound of Cohn and Elkies for periodic packings

A periodic configuration in a Euclidean space `E` is the union of the translates `vᵢ + L` of a
lattice `L`, `i = 1, …, N`. If its points have mutual distances `≥ d`, the balls of radius `d / 2`
round them form a packing, and `N (d/2)ⁿ / covol L` is its centre density. Let `f` be a Schwartz
function with `f x ≤ 0` for `|x| ≥ r` and `𝓕 f ≥ 0`, `𝓕 f 0 > 0`. Then the centre density is at most
`(r/2)ⁿ f 0 / 𝓕 f 0`.

## Main statements

* `IsSeparated L v d`: the points `vᵢ + w`, `w ∈ L`, are different and have distances `≥ d`.
* `IsSeparated.card_div_covolume_le`: `N / covol L ≤ f 0 / 𝓕 f 0`.
* `IsSeparated.centerDensity_le`: the bound for the centre density.
* `isSeparated_lattice`: a lattice is the case `N = 1`.

## References

* H. Cohn, N. Elkies, *New upper bounds on sphere packings I*, Ann. of Math. 157 (2003),
  Theorem 3.2.
-/

open Module MeasureTheory Set LatticeFourier FlatOrbifold
open scoped RealInnerProductSpace SchwartzMap FourierTransform ComplexOrder

namespace PeriodicPacking

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- The points `vᵢ + w`, `w ∈ L`, are pairwise different and have mutual distances `≥ d`. -/
def IsSeparated (L : Submodule ℤ E) (v : ι → E) (d : ℝ) : Prop :=
  ∀ i j, ∀ w ∈ L, ¬ (i = j ∧ w = 0) → d ≤ ‖v i - v j + w‖

/-- A lattice, with the distance `minNorm L`. -/
theorem isSeparated_lattice [FiniteDimensional ℝ E] [Nontrivial E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    IsSeparated L (fun _ : Unit => (0 : E)) (minNorm L) := fun _ _ w hw h => by
  simpa using minNorm_le L hw fun h0 => h ⟨rfl, h0⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E}
  [DiscreteTopology L] [IsZLattice ℝ L] [Fintype ι] {v : ι → E} {d : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The sum of the exponentials of all differences is a square. -/
private theorem sum_wave (v : ι → E) (ξ : E) :
    ∑ i, ∑ j, wave ξ (v i - v j) = (Complex.normSq (∑ i, wave ξ (v i)) : ℂ) := by
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg, wave_add_right]
  congr 1
  rw [wave, wave, ← Complex.exp_conj]
  congr 1
  simp only [inner_neg_right, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat,
    Complex.ofReal_neg]
  ring

/-- **Cohn and Elkies**: `N / covol L ≤ f 0 / 𝓕 f 0`, if `f ≤ 0` outside the ball of radius `d`. -/
theorem IsSeparated.card_div_covolume_le [Nonempty ι] (h : IsSeparated L v d) {f : 𝓢(E, ℂ)}
    (hneg : ∀ x, d ≤ ‖x‖ → f x ≤ 0) (hpos : ∀ x, 0 ≤ 𝓕 f x) (h0 : 0 < 𝓕 f 0) :
    Fintype.card ι / ZLattice.covolume L volume ≤ (f 0).re / (𝓕 f 0).re := by
  classical
  have hV := ZLattice.covolume_pos L (volume : Measure E)
  set V := ZLattice.covolume L (volume : Measure E)
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 < N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have h1 : 0 < (𝓕 f 0).re := (Complex.lt_def.1 h0).1
  -- the side of `f`
  have h2 (i j : ι) : (∑' w : L, f (v i - v j + w)).re ≤ if i = j then (f 0).re else 0 := by
    have h3 : Summable fun w : L => f (v i - v j + w) :=
      (summable_norm_comp_add L f (v i - v j)).of_norm
    have h4 : Summable fun w : L => (f (v i - v j + w)).re :=
      (Complex.hasSum_re h3.hasSum).summable
    rw [Complex.re_tsum h3]
    have h5 (w : L) : (f (v i - v j + w)).re ≤ if w = 0 then if i = j then (f 0).re else 0
        else 0 := by
      by_cases hw : i = j ∧ w = 0
      · obtain ⟨rfl, rfl⟩ := hw
        simp
      · have h6 := (Complex.le_def.1 (hneg _ (h i j w w.2 fun h7 => hw
          ⟨h7.1, Subtype.ext h7.2⟩))).1
        refine h6.trans_eq ?_
        split_ifs with h7 h8
        · exact absurd ⟨h8, h7⟩ hw
        · rfl
        · rfl
    refine (h4.tsum_le_tsum h5 (hasSum_ite_eq (0 : L) _).summable).trans_eq ?_
    exact tsum_ite_eq (0 : L) _
  have h3 : (∑ i, ∑ j, ∑' w : L, f (v i - v j + w)).re ≤ N * (f 0).re := by
    rw [Complex.re_sum]
    calc ∑ i, (∑ j, ∑' w : L, f (v i - v j + w)).re
        ≤ ∑ i, ∑ j, if i = j then (f 0).re else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Complex.re_sum]
          exact Finset.sum_le_sum fun j _ => h2 i j
      _ = N * (f 0).re := by simp [hN]
  -- the side of the Fourier transform
  have h4 : HasSum (fun ξ : dual L => (V⁻¹ : ℝ) • (𝓕 f ξ *
      (Complex.normSq (∑ i, wave (ξ : E) (v i)) : ℂ)))
      (∑ i, ∑ j, ∑' w : L, f (v i - v j + w)) := by
    have h5 := hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ)
      fun j _ => hasSum_fourier_mul_wave (L := L) f (v i - v j)
    refine h5.congr_fun fun ξ => ?_
    simp only [← Finset.smul_sum, ← Finset.mul_sum, sum_wave]
    rfl
  have h5 : V⁻¹ * ((𝓕 f 0).re * N ^ 2) ≤ (∑ i, ∑ j, ∑' w : L, f (v i - v j + w)).re := by
    have h6 := Complex.hasSum_re h4
    have h7 (ξ : dual L) : 0 ≤ ((V⁻¹ : ℝ) • (𝓕 f ξ *
        (Complex.normSq (∑ i, wave (ξ : E) (v i)) : ℂ))).re := by
      rw [Complex.real_smul, Complex.re_ofReal_mul, Complex.re_mul_ofReal]
      have := (Complex.le_def.1 (hpos ξ)).1
      exact mul_nonneg (inv_nonneg.2 hV.le) (mul_nonneg this (Complex.normSq_nonneg _))
    have h8 := le_hasSum h6 (0 : dual L) fun ξ _ => h7 ξ
    refine le_trans (le_of_eq ?_) h8
    rw [Complex.real_smul, Complex.re_ofReal_mul, Complex.re_mul_ofReal, ZeroMemClass.coe_zero]
    simp only [wave_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Complex.normSq_natCast]
    rw [sq]
  have h6 := h5.trans h3
  rw [div_le_div_iff₀ hV h1]
  rw [inv_mul_le_iff₀ hV] at h6
  refine le_of_mul_le_mul_left ?_ hN0
  linarith

/-- **The bound of Cohn and Elkies for the centre density** `N (d/2)ⁿ / covol L` of a periodic
packing of balls of radius `d / 2`. The function `f` has `f ≤ 0` outside the ball of radius `r`. -/
theorem IsSeparated.centerDensity_le [Nonempty ι] (hd : 0 < d) (h : IsSeparated L v d) {r : ℝ}
    (hr : 0 < r) {f : 𝓢(E, ℂ)} (hneg : ∀ x, r ≤ ‖x‖ → f x ≤ 0) (hpos : ∀ x, 0 ≤ 𝓕 f x)
    (h0 : 0 < 𝓕 f 0) : Fintype.card ι * (d / 2) ^ finrank ℝ E / ZLattice.covolume L volume ≤
      (r / 2) ^ finrank ℝ E * ((f 0).re / (𝓕 f 0).re) := by
  have hc : 0 < r / d := by positivity
  have hcn : 0 < ((r / d) ^ finrank ℝ E)⁻¹ := by positivity
  have h1 := h.card_div_covolume_le (f := SchwartzMap.dilate (r / d) hc.ne' f)
    (fun x hx => by
      rw [SchwartzMap.dilate_apply]
      refine hneg _ ?_
      rw [norm_smul, Real.norm_of_nonneg hc.le, div_mul_eq_mul_div, le_div_iff₀ hd]
      gcongr)
    (fun x => by
      rw [SchwartzMap.fourier_dilate hc]
      exact smul_nonneg hcn.le (hpos _))
    (by
      rw [SchwartzMap.fourier_dilate hc, smul_zero]
      exact smul_pos hcn h0)
  rw [SchwartzMap.fourier_dilate hc, SchwartzMap.dilate_apply, smul_zero, smul_zero,
    Complex.smul_re, smul_eq_mul] at h1
  have h2 : 0 < (𝓕 f 0).re := (Complex.lt_def.1 h0).1
  calc Fintype.card ι * (d / 2) ^ finrank ℝ E / ZLattice.covolume L volume
      = (d / 2) ^ finrank ℝ E * (Fintype.card ι / ZLattice.covolume L volume) := by ring
    _ ≤ (d / 2) ^ finrank ℝ E * ((f 0).re / (((r / d) ^ finrank ℝ E)⁻¹ * (𝓕 f 0).re)) := by gcongr
    _ = _ := by
      have h3 : (r / 2) ^ finrank ℝ E = (d / 2) ^ finrank ℝ E * (r / d) ^ finrank ℝ E := by
        rw [← mul_pow]
        congr 1
        field_simp
      rw [h3]
      field_simp

/-- The case of a lattice: the density of the packing is at most `ω (r/2)ⁿ f 0 / 𝓕 f 0`. -/
theorem latticeDensity_le {n : ℕ} [NeZero n] (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] {r : ℝ} (hr : 0 < r)
    {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hneg : ∀ x, r ≤ ‖x‖ → f x ≤ 0)
    (hpos : ∀ x, 0 ≤ 𝓕 f x) (h0 : 0 < 𝓕 f 0) :
    latticeDensity L ≤ MetricMeasure.omega n * ((r / 2) ^ n * ((f 0).re / (𝓕 f 0).re)) := by
  have h1 := (isSeparated_lattice L).centerDensity_le (minNorm_pos L) hr hneg hpos h0
  rw [finrank_euclideanSpace_fin, Fintype.card_unit, Nat.cast_one, one_mul] at h1
  rw [latticeDensity, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h1 (MetricMeasure.omega_pos n).le

end PeriodicPacking
