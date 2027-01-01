/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Torus
import Geomlib.Lattice.Gram
import LeanHidden.Flat.Mass
import LeanHidden.Flat.SevenCertificate

/-!
# Flat orbifolds of dimension 7

Context (true and complete): pure mathematics, spectral geometry of flat orbifolds. Nothing here
concerns cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 3.6. Every compact flat orbifold of
dimension 7 has `m ≤ 8.5825`. For flat tori `m ≤ 2π · 2^{3/7} = 8.4565…`, with equality for the
torus with dual lattice `E₇`.

## What is assumed

* `BlichfeldtSeven` (Hermite's constant in dimension 7), only in `mass_torus_le_seven`.

## Main statements

* `mass_le_seven_sharp`, `mass_le_seven`: flat orbifolds, with `8.58246` and with `8.5825`. Nothing
  is assumed.
* `mass_torus_le_seven`: flat tori.
* `mass_torus_E₇`, `exists_mass_torus_E₇`: the torus with dual lattice `E₇`. Nothing is assumed.
* `two_pi_mul_two_rpow_bounds`: the number `8.4565…`.
-/

open Module Real MeasureTheory
open scoped SchwartzMap FourierTransform ComplexOrder RealInnerProductSpace

namespace FlatOrbifold

/-- The value `8.58246` of the proof of Theorem 3.6. Nothing is assumed. -/
theorem mass_le_seven_sharp
    (Γ : Subgroup (EuclideanSpace ℝ (Fin 7) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 7)))
    [IsCrystallographic Γ] : massNumber 7 (Orbifold Γ) ≤ 8.58246 := by
  obtain ⟨f, r, hr, hf, hpos, hneg, h⟩ := exists_auxiliary_seven
  refine (massNumber_le Γ (by norm_num) hf (fun x => (hpos x).le) (hpos 0) hr
    fun x hx => (hneg x hx).le).trans ?_
  exact_mod_cast h

/-- **Theorem 3.6, flat orbifolds.** Nothing is assumed. -/
theorem mass_le_seven (Γ : Subgroup (EuclideanSpace ℝ (Fin 7) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 7)))
    [IsCrystallographic Γ] : massNumber 7 (Orbifold Γ) ≤ 8.5825 :=
  (mass_le_seven_sharp Γ).trans (by norm_num)

/-- Quoted: H. F. Blichfeldt, *The minimum values of positive quadratic forms in six, seven and
eight variables*, Math. Z. 39 (1935): Hermite's constant in dimension 7 is `2^(6/7)`. -/
def BlichfeldtSeven : Prop :=
  ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 7))) [DiscreteTopology L] [IsZLattice ℝ L],
    ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ ^ 2 ≤ 2 ^ (6 / 7 : ℝ) * (ZLattice.covolume L volume ^ 2) ^ (1 / 7 : ℝ)

/-- **Theorem 3.6, flat tori.** -/
theorem mass_torus_le_seven (blichfeldt : BlichfeldtSeven)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 7))) [DiscreteTopology L] [IsZLattice ℝ L] :
    massNumber 7 (Orbifold (translations L)) ≤ 2 * π * 2 ^ (3 / 7 : ℝ) := by
  obtain ⟨v, hv, h0, h1⟩ := blichfeldt (dual L)
  have hV := ZLattice.covolume_pos L volume
  set V := ZLattice.covolume L volume
  rw [covolume_dual] at h1
  rw [massNumber_orbifold _ (by norm_num), mass, volume_translations, finrank_euclideanSpace_fin]
  have h2 : √(eigenvalue (translations L) 1) ≤ 2 * π * ‖v‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    refine (eigenvalue_one_translations_le L hv h0).trans_eq ?_
    ring
  have h3 : ‖v‖ * V ^ (1 / 7 : ℝ) ≤ 2 ^ (3 / 7 : ℝ) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    have h4 : ((V⁻¹ ^ 2) ^ (1 / 7 : ℝ)) * (V ^ (1 / 7 : ℝ)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast (V ^ (1 / 7 : ℝ)), ← Real.rpow_mul hV.le,
        mul_comm (1 / 7 : ℝ), Real.rpow_mul hV.le, Real.rpow_natCast,
        ← Real.mul_rpow (by positivity) (by positivity), ← mul_pow, inv_mul_cancel₀ hV.ne',
        one_pow, Real.one_rpow]
    have h5 : ((2 : ℝ) ^ (3 / 7 : ℝ)) ^ 2 = 2 ^ (6 / 7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (‖v‖ * V ^ (1 / 7 : ℝ)) ^ 2 = ‖v‖ ^ 2 * (V ^ (1 / 7 : ℝ)) ^ 2 := mul_pow _ _ _
      _ ≤ (2 ^ (6 / 7 : ℝ) * (V⁻¹ ^ 2) ^ (1 / 7 : ℝ)) * (V ^ (1 / 7 : ℝ)) ^ 2 := by gcongr
      _ = _ := by rw [mul_assoc, h4, mul_one, h5]
  calc √(eigenvalue (translations L) 1) * V ^ (1 / (7 : ℕ) : ℝ)
      ≤ (2 * π * ‖v‖) * V ^ (1 / 7 : ℝ) := by push_cast; gcongr
    _ = 2 * π * (‖v‖ * V ^ (1 / 7 : ℝ)) := by ring
    _ ≤ _ := by gcongr

/-- **Theorem 3.6, the torus with dual lattice `E₇`.** Nothing is assumed. -/
theorem mass_torus_E₇ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 7))) [DiscreteTopology L]
    [IsZLattice ℝ L] (hL : HasGramMatrix (CartanMatrix.E 7) (dual L)) :
    massNumber 7 (Orbifold (translations L)) = 2 * π * 2 ^ (3 / 7 : ℝ) := by
  have h1 : ZLattice.covolume L volume = (√2)⁻¹ := by
    rw [← hL.covolume_E₇, covolume_dual, inv_inv]
  rw [massNumber_orbifold _ (by norm_num), mass_translations L hL.isLeast_norm_sq_E, h1,
    finrank_euclideanSpace_fin, mul_assoc]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num)]
  norm_num

/-- There is a flat torus of dimension 7 with `m = 2π · 2^{3/7}`. -/
theorem exists_mass_torus_E₇ : ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 7)))
    (_ : DiscreteTopology L) (_ : IsZLattice ℝ L), HasGramMatrix (CartanMatrix.E 7) (dual L) ∧
      massNumber 7 (Orbifold (translations L)) = 2 * π * 2 ^ (3 / 7 : ℝ) := by
  obtain ⟨L, _, _, hL⟩ := exists_hasGramMatrix_E₇
  rw [← dual_dual L] at hL
  exact ⟨dual L, inferInstance, inferInstance, hL, mass_torus_E₇ (dual L) hL⟩

/-- The value `2π · 2^{3/7} = 8.4565…`. It is smaller than the bound for orbifolds. -/
theorem two_pi_mul_two_rpow_bounds :
    8.4565 < 2 * π * (2 : ℝ) ^ (3 / 7 : ℝ) ∧ 2 * π * (2 : ℝ) ^ (3 / 7 : ℝ) < 8.4566 := by
  have h1 : ((2 : ℝ) ^ (3 / 7 : ℝ)) ^ 7 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (1.34590 : ℝ) < 2 ^ (3 / 7 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 7 (by positivity) (by rw [h1]; norm_num)
  have h3 : (2 : ℝ) ^ (3 / 7 : ℝ) < 1.345905 :=
    lt_of_pow_lt_pow_left₀ 7 (by norm_num) (by rw [h1]; norm_num)
  have h4 := Real.pi_gt_d6
  have h5 := Real.pi_lt_d6
  constructor <;> nlinarith

end FlatOrbifold
