/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SpecialFunctions.BesselZeroBounds
import Geomlib.Crystallographic.Kummer
import Geomlib.Lattice.SmallRoot
import Geomlib.Spectral.RoundSphereVolume
import LeanHidden.Density
import LeanHidden.Flat.Mass

/-!
# The test of Section 2.3: `T⁴ / ±1`

Context (true and complete): pure mathematics, spectral geometry of flat orbifolds. Nothing here
concerns cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 2.3: "As a test take `n = 4` and
`X = T⁴/±1`, where `T` is the torus with dual lattice `D₄`: all functions `cos (2π ξ · x)` survive,
`m(X) = 2π = 6.2832`, and the bound with `|Γ| = 2` is `6.4366`." Nothing is assumed. The group of
the maps `x ↦ ±x + v` is `kummerGroup L` in `geomlib`; there it is proved that the functions
`cos (2π ξ · x)` are eigenfunctions of the quotient (`cos_mem_eigenspace_kummerGroup`).

## Main statements

* `mass_kummer_D₄`: `λ₁(X) = 8π²`, `V(X) = 1/4` and `m(X) = 2π`.
* `hasDensityAt_kummer`, `massNumber_kummer_le`: the density `1/2` at the points of `L / 2`, and the
  bound `m ≤ m*₄ 2^{-1/4}` of Corollary 2.2 for this group.
* `massBound_four_half`: `m*₄ 2^{-1/4} = 6.4365…`.
* `exists_kummer_D₄`: there is such a torus.
-/

open MeasureTheory Set MetricMeasure

noncomputable section

namespace FlatOrbifold

/-- The torus and the lattice: a lattice `L` in `ℝ⁴` whose dual lattice has the Gram matrix `D₄`. -/
theorem exists_dual_D₄ : ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 4))) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), HasGramMatrix (CartanMatrix.D 4) (dual L) := by
  obtain ⟨L, _, _, hL⟩ := exists_hasGramMatrix CartanMatrix.posDef_D_four
  rw [← dual_dual L] at hL
  exact ⟨dual L, inferInstance, inferInstance, hL⟩

/-- **`T⁴ / ±1` for the dual lattice `D₄`**: `λ₁ = 8π²`, `V = 1/4` and `m = 2π`. -/
theorem mass_kummer_D₄ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 4))) [DiscreteTopology L]
    [IsZLattice ℝ L] (hL : HasGramMatrix (CartanMatrix.D 4) (dual L)) :
    firstEigenvalue (vol 4 (Orbifold (kummerGroup L))) = 8 * Real.pi ^ 2 ∧
      (vol 4 (Orbifold (kummerGroup L))).real univ = 1 / 4 ∧
      massNumber 4 (Orbifold (kummerGroup L)) = 2 * Real.pi := by
  have h1 : firstEigenvalue (vol 4 (Orbifold (kummerGroup L))) = 8 * Real.pi ^ 2 := by
    have h2 := isLeast_minNorm_sq (dual L)
    rw [hL.minNorm_sq_eq_two (CartanMatrix.D_diag 4)] at h2
    rw [firstEigenvalue_orbifold _ (by norm_num), eigenvalue_one_kummerGroup,
      eigenvalue_one_translations L h2]
    ring
  have h3 : (vol 4 (Orbifold (kummerGroup L))).real univ = 1 / 4 := by
    have h4 := hL.covolume_sq
    rw [CartanMatrix.det_D_four] at h4
    have h5 : ZLattice.covolume (dual L) volume = 2 :=
      (sq_eq_sq₀ (ZLattice.covolume_pos (dual L) volume).le two_pos.le).1 (h4.trans (by norm_num))
    rw [vol_real_univ_orbifold, volume_kummerGroup, ← inv_inv (ZLattice.covolume L volume),
      ← covolume_dual, h5]
    norm_num
  refine ⟨h1, h3, ?_⟩
  have hπ := Real.pi_pos
  have h6 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / (4 : ℕ) : ℝ) := by positivity
  have h7 : ((1 / 4 : ℝ) ^ (1 / (4 : ℕ) : ℝ)) ^ 4 = 1 / 4 := by
    rw [one_div ((4 : ℕ) : ℝ)]
    exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)
  rw [massNumber, h1, h3]
  refine (pow_left_inj₀ (by positivity) (by positivity) four_ne_zero).1 ?_
  rw [mul_pow, h7, show √(8 * Real.pi ^ 2) ^ 4 = (√(8 * Real.pi ^ 2) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (by positivity)]
  ring

/-- The singular points: the density is `1/2` at the image of every point `x` with `2 x ∈ L`. -/
theorem hasDensityAt_kummer {n : ℕ} [NeZero n] (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] {x : EuclideanSpace ℝ (Fin n)} (hx : (2 : ℝ) • x ∈ L) :
    HasDensityAt n (vol n (Orbifold (kummerGroup L))) (Orbifold.mk _ x) (1 / 2) := by
  have h := hasDensityAt_mk (kummerGroup L) x
  rw [card_stabilizer_kummerGroup L hx] at h
  exact_mod_cast h

/-- **The bound with `|Γ| = 2`** for `Tⁿ / ±1`, every torus. -/
theorem massNumber_kummer_le {n : ℕ} [NeZero n] (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    massNumber n (Orbifold (kummerGroup L)) ≤ massBound n * (1 / 2) ^ (1 / n : ℝ) :=
  massNumber_le_of_isBishopGromovAt (NeZero.pos n)
    (isBishopGromovAt_mk (kummerGroup L) (NeZero.pos n) 0)
    (hasDensityAt_kummer L (x := 0) (by simp))

/-- The first zero `5.13562…` of `J₂`. -/
theorem besselZero_four_mem_Ioo : besselZero 4 ∈ Ioo (5.13562 : ℝ) 5.13563 := by
  have h0 (k : ℕ) (a : ℚ) (ha : |a ^ 2| ≤ 50) :
      |radialBessel (4 + 2 + 2 * k) a - horner (3 + k) (a ^ 2) 30 0| ≤ 1 / 10 ^ 20 := by
    have h1 := abs_hyp_sub_horner_le (c := 3 + k) (u := a ^ 2)
      (by linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]) ha
    have h2 : (((4 + 2 + 2 * k : ℕ) : ℝ) / 2) = ((3 + k : ℚ) : ℝ) := by
      push_cast
      ring
    rw [radialBessel_eq_hyp (by lia), h2]
    exact_mod_cast h1
  refine ⟨lt_besselZero_of_forall_pos (by norm_num) 11 (by norm_num) fun k hk => ?_, ?_⟩
  · have h1 : ∀ k < 11, 1 / 10 ^ 20 < horner (3 + (k : ℕ)) (5.13562 ^ 2) 30 0 := by
      decide +kernel
    have h2 : ((1 / 10 ^ 20 : ℚ) : ℝ) < horner (3 + (k : ℕ)) (5.13562 ^ 2) 30 0 := by
      exact_mod_cast h1 k hk
    have h3 := (abs_le.1 (h0 k 5.13562 (by norm_num [abs_of_nonneg]))).1
    push_cast at h2 h3 ⊢
    norm_num at h2 h3 ⊢
    linarith
  · have h1 : horner 3 (5.13563 ^ 2) 30 0 < -(1 / 10 ^ 20) := by decide +kernel
    have h2 : (horner 3 (5.13563 ^ 2) 30 0 : ℝ) < ((-(1 / 10 ^ 20) : ℚ) : ℝ) := by
      exact_mod_cast h1
    have h3 := (abs_le.1 (h0 0 5.13563 (by norm_num [abs_of_nonneg]))).2
    refine (besselZero_mem_Ioo (a := 0) (by norm_num) (by simp) (by norm_num) ?_).2
    push_cast at h2 h3 ⊢
    norm_num at h2 h3 ⊢
    linarith

/-- `ω₄ = π² / 2`. -/
private theorem omega_four : omega 4 = Real.pi ^ 2 / 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, omega_two_mul]
  norm_num [Nat.factorial]

/-- **The value of the bound with `|Γ| = 2`** in dimension 4: `m*₄ 2^{-1/4} = 6.43654…`. -/
theorem massBound_four_half :
    massBound 4 * (1 / 2) ^ (1 / (4 : ℕ) : ℝ) ∈ Ioo (6.4365 : ℝ) 6.4366 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  obtain ⟨hj1, hj2⟩ := besselZero_four_mem_Ioo
  have hj0 : 0 < besselZero 4 := besselZero_pos (by norm_num)
  have h0 := (massBound_pos (n := 4) (by norm_num)).le
  have h1 : (massBound 4 * (1 / 2) ^ (1 / (4 : ℕ) : ℝ)) ^ 4 =
      besselZero 4 ^ 4 * (Real.pi ^ 2 / 4) := by
    rw [massBound, mul_pow, mul_pow, one_div ((4 : ℕ) : ℝ),
      Real.rpow_inv_natCast_pow (omega_pos 4).le (by norm_num),
      Real.rpow_inv_natCast_pow (by norm_num) (by norm_num), omega_four]
    ring
  constructor
  · refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
    rw [h1]
    calc (6.4365 : ℝ) ^ 4 < 5.13562 ^ 4 * (3.141592 ^ 2 / 4) := by norm_num
      _ ≤ _ := by gcongr
  · refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [h1]
    calc besselZero 4 ^ 4 * (Real.pi ^ 2 / 4) ≤ 5.13563 ^ 4 * (3.141593 ^ 2 / 4) := by gcongr
      _ < _ := by norm_num

/-- **The test of Section 2.3**: there is a torus `T⁴` with the dual lattice `D₄`; the orbifold
`X = T⁴ / ±1` has `m(X) = 2π = 6.2831…`, and this is below the bound `m*₄ 2^{-1/4} = 6.4365…` of
Corollary 2.2 for `|Γ| = 2`. -/
theorem exists_kummer_D₄ : ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 4)))
    (_ : DiscreteTopology L) (_ : IsZLattice ℝ L), HasGramMatrix (CartanMatrix.D 4) (dual L) ∧
      massNumber 4 (Orbifold (kummerGroup L)) = 2 * Real.pi ∧
      massNumber 4 (Orbifold (kummerGroup L)) ≤ massBound 4 * (1 / 2) ^ (1 / (4 : ℕ) : ℝ) ∧
      2 * Real.pi ∈ Ioo (6.2831 : ℝ) 6.2832 := by
  obtain ⟨L, i1, i2, hL⟩ := exists_dual_D₄
  refine ⟨L, i1, i2, hL, (mass_kummer_D₄ L hL).2.2, massNumber_kummer_le L, ?_⟩
  constructor <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]

end FlatOrbifold

end
