import Geomlib.Crystallographic.Manifold
import Geomlib.Crystallographic.OnePoint
import Geomlib.Crystallographic.Torus
import Geomlib.Lattice.MinNorm
import LeanHidden.Flat.Mass
import LeanHidden.OnePoint

/-!
# Formulas (1.2) and (2.8): flat tori and the bound of Levenshtein

Context: pure mathematics (spectral geometry). Sections 1 and 2.4 of the paper "One limit for the
hidden dimensions": for a flat torus `T = ℝⁿ/Λ` the number `m(T) = √λ₁ V^{1/n}` is a function of the
density of the packing of balls of the dual lattice, `m(T) = 4π (Δ(Λ*)/ω)^{1/n}`, and the bound with
one point `m ≤ m*_n` becomes the bound of Levenshtein for the density of a lattice.

Nothing is quoted: for flat tori the inequality of Bishop and Gromov is proved. The torus is the
space `Orbifold (translations L)` with the distance of the quotient.

## Main statements

* `isClosedRicciNonneg_flatTorus`, `vol_flatTorus`, `firstEigenvalue_flatTorus`.
* `massNumber_flatTorus`: formula (1.2).
* `massNumber_flatTorus_le`: the bound with one point for flat tori, without a quoted theorem.
* `formula_2_8`, `formula_2_8_seven`: formula (2.8).
-/

open MeasureTheory Set Module MetricMeasure FlatOrbifold
open scoped Real

variable {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]

/-- A flat torus is a closed manifold with `Ric ≥ 0`. -/
theorem isClosedRicciNonneg_flatTorus : IsClosedRicciNonneg n (Orbifold (translations L)) :=
  isClosedRicciNonneg_translations L (by simp)

/-- The volume of a flat torus is the covolume of the lattice. -/
theorem vol_flatTorus :
    (vol n (Orbifold (translations L))).real univ = ZLattice.covolume L volume := by
  rw [vol_real_univ_orbifold, volume_translations]

/-- The lowest eigenvalue of a flat torus is `4π² |ξ|²`, `ξ` a shortest vector of the dual
lattice. -/
theorem firstEigenvalue_flatTorus (hn : 0 < n) :
    firstEigenvalue (vol n (Orbifold (translations L))) = 4 * π ^ 2 * minNorm (dual L) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [firstEigenvalue_orbifold _ hn.ne',
    eigenvalue_one_translations L (isLeast_minNorm_sq (dual L))]

/-- **Formula (1.2)**: `m(ℝⁿ/Λ) = 4π (Δ(Λ*)/ω)^{1/n}`. -/
theorem massNumber_flatTorus (hn : 0 < n) : massNumber n (Orbifold (translations L)) =
    4 * π * (latticeDensity (dual L) / omega n) ^ (1 / n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hω := omega_pos n
  have h1 := minNorm_pos (dual L)
  have h2 := ZLattice.covolume_pos L volume
  have h3 : latticeDensity (dual L) / omega n =
      (minNorm (dual L) / 2) ^ n * ZLattice.covolume L volume := by
    rw [latticeDensity, covolume_dual]
    field_simp
  rw [massNumber_orbifold _ hn.ne', mass_translations L (isLeast_minNorm_sq (dual L)),
    Real.sqrt_sq h1.le, finrank_euclideanSpace_fin, h3, Real.mul_rpow (by positivity) h2.le,
    one_div, Real.pow_rpow_inv_natCast (by positivity) hn.ne']
  ring

/-- **The bound with one point for flat tori**; nothing is quoted. -/
theorem massNumber_flatTorus_le (hn : 0 < n) :
    massNumber n (Orbifold (translations L)) ≤ massBound n := by
  obtain ⟨θ, hθ, h1⟩ := exists_hasRadialProfile_mk (Γ := translations L) (x := 0) hn
    fun γ hγ h => apply_ne_of_mem_translations γ hγ h 0
  exact massNumber_le_of_hasRadialProfile hn hθ fun r _ => h1 r

theorem latticeDensity_nonneg : 0 ≤ latticeDensity L := by
  have := omega_pos n
  have h2 := ZLattice.covolume_pos L volume
  have h3 : 0 ≤ minNorm L := Real.sInf_nonneg (by rintro _ ⟨v, -, rfl⟩; exact norm_nonneg v)
  rw [latticeDensity]
  positivity

/-- The second equality of formula (2.8). -/
theorem omega_sq_mul_eq (n : ℕ) (x : ℝ) : omega n ^ 2 * x / (4 * π) ^ n =
    x / (4 ^ n * Real.Gamma (n / 2 + 1) ^ 2) := by
  have h1 : 0 < Real.Gamma (n / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : (π ^ (n / 2 : ℝ)) ^ 2 = π ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  rw [omega_eq, div_pow, h2, mul_pow]
  field_simp

/-- **Formula (2.8), the bound of Levenshtein** for the density of every lattice; nothing is
quoted. -/
theorem formula_2_8 (hn : 0 < n) :
    latticeDensity L ≤ omega n ^ 2 * besselZero n ^ n / (4 * π) ^ n ∧
      omega n ^ 2 * besselZero n ^ n / (4 * π) ^ n =
        besselZero n ^ n / (4 ^ n * Real.Gamma (n / 2 + 1) ^ 2) := by
  refine ⟨?_, omega_sq_mul_eq n _⟩
  have hω := omega_pos n
  have hj := besselZero_pos hn
  have h1 := (massNumber_flatTorus (dual L) hn).symm.le.trans (massNumber_flatTorus_le (dual L) hn)
  have h0 : 0 ≤ latticeDensity L / omega n := div_nonneg (latticeDensity_nonneg L) hω.le
  rw [dual_dual, massBound] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 n
  rw [mul_pow, mul_pow, mul_pow, one_div, Real.rpow_inv_natCast_pow h0 hn.ne',
    Real.rpow_inv_natCast_pow hω.le hn.ne', mul_div_assoc', div_le_iff₀ hω] at h2
  rw [le_div_iff₀ (by positivity), mul_pow]
  linarith

/-- For `n = 7` the right side of (2.8) is less than `0.3671`. -/
theorem formula_2_8_seven : besselZero 7 ^ 7 / (4 ^ 7 * Real.Gamma (7 / 2 + 1) ^ 2) < 0.3671 := by
  have h1 := omega_sq_mul_eq 7 (besselZero 7 ^ 7)
  push_cast at h1
  rw [← h1, omega_seven, div_lt_iff₀ (by positivity)]
  have h2 : besselZero 7 ^ 7 < 6.9879320006 ^ 7 :=
    pow_lt_pow_left₀ besselZero_seven.2 (besselZero_pos (by norm_num)).le (by norm_num)
  have h3 := Real.pi_gt_d6
  have h4 : 0 < π ^ 6 := by positivity
  have h5 : 256 * besselZero 7 ^ 7 < 0.3671 * 4 ^ 7 * 105 ^ 2 * π := by
    refine (mul_lt_mul_of_pos_left h2 (by norm_num)).trans ?_
    refine lt_trans ?_ (mul_lt_mul_of_pos_left h3 (by norm_num))
    norm_num
  have h6 := mul_lt_mul_of_pos_right h5 h4
  have h7 : (16 * π ^ 3 / 105) ^ 2 * besselZero 7 ^ 7 =
      256 * besselZero 7 ^ 7 * π ^ 6 / 105 ^ 2 := by ring
  rw [h7, div_lt_iff₀ (by norm_num)]
  linarith
