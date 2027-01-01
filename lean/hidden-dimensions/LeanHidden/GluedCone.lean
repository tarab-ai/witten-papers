/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.GluedCone
import Geomlib.Spectral.GluedConeLimit
import LeanHidden.Density

/-!
# A curved space for which the bound of Corollary 2.2 is attained

Context (true and complete): pure mathematics, spectral geometry of singular surfaces. Nothing here
concerns cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 2.2: "In this form the bound can be
attained by curved spaces, for example for `n = 2`: a flat cone of angle `2π/3`, cut off at radius
`R`, whose edge is glued to itself by the half turn, is a closed surface of curvature `≥ 0` with
density `1/3` at the vertex and `λ₁ = j²/R²`." The space is `GluedCone 3 R` of `geomlib`, with the
quotient distance. Nothing is assumed. The proof is for all angles `2π / m`, `m ≥ 3`.

What the general form of Corollary 2.2 needs is proved for this space: the inequality of Bishop and
Gromov for annuli round the vertex, and the density of the vertex. The space is of type (a), a
non-collapsed limit of closed surfaces with `Ric ≥ 0`; the surfaces have sectional curvature `≥ 0`.

## Main statements

* `massNumber_gluedCone`: `m(X) = m*₂ (1/m)^{1/2}` for the angle `2π / m`, `m ≥ 3`.
* `gluedCone_three`: all statements of the sentence for the angle `2π / 3`.
* `isNoncollapsedLimit_gluedCone_three`: the space is of type (a).
-/

open MeasureTheory Set MetricMeasure

variable {m : ℕ} {R : ℝ} [NeZero m] [Fact (0 < R)]

/-- **The bound with the density is attained** by the flat cone of angle `2π / m`, `m ≥ 3`, with the
edge glued to itself by the half turn. -/
theorem massNumber_gluedCone (hm3 : 3 ≤ m) :
    massNumber 2 (GluedCone m R) = massBound 2 * (1 / m : ℝ) ^ (1 / (2 : ℕ) : ℝ) := by
  have hR : 0 < R := Fact.out
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  have hj := besselZero_pos two_pos
  rw [massNumber, GluedCone.firstEigenvalue_eq hm3, GluedCone.vol_real_univ, massBound,
    GluedCone.omega_two, Real.sqrt_sq (by positivity), mul_assoc,
    ← Real.mul_rpow Real.pi_pos.le (by positivity), Nat.cast_ofNat, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, show Real.pi * R ^ 2 / m = R ^ 2 * (Real.pi * (1 / m)) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]
  field_simp

/-- **The flat cone of angle `2π/3`, cut off at the radius `R`, with the edge glued to itself by the
half turn**: the inequality of Bishop and Gromov holds at the vertex, the density of the vertex is
`1/3`, the volume is `π R² / 3`, the lowest eigenvalue is `j² / R²` with the first zero
`j = 3.8317…` of `J₁`, and the bound of Corollary 2.2 is attained. -/
theorem gluedCone_three (R : ℝ) [Fact (0 < R)] :
    IsBishopGromovAt 2 (vol 2 (GluedCone 3 R)) (GluedCone.vertex 3 R) ∧
      HasDensityAt 2 (vol 2 (GluedCone 3 R)) (GluedCone.vertex 3 R) (1 / 3) ∧
      (vol 2 (GluedCone 3 R)).real univ = Real.pi * R ^ 2 / 3 ∧
      firstEigenvalue (vol 2 (GluedCone 3 R)) = besselZero 2 ^ 2 / R ^ 2 ∧
      massNumber 2 (GluedCone 3 R) = massBound 2 * (1 / 3 : ℝ) ^ (1 / (2 : ℕ) : ℝ) ∧
      besselZero 2 ∈ Ioo (3.8317 : ℝ) 3.8318 :=
  ⟨GluedCone.isBishopGromovAt_vertex,
    by simpa using GluedCone.hasDensityAt_vertex (m := 3) (R := R),
    by simpa using GluedCone.vol_real_univ (m := 3) (R := R),
    by rw [GluedCone.firstEigenvalue_eq le_rfl, div_pow],
    by simpa using massNumber_gluedCone (m := 3) (R := R) le_rfl,
    PolarPoincare.besselZero_two_mem_Ioo⟩

/-- **The space `GluedCone 3 R` is of type (a)**: it is a non-collapsed limit of closed surfaces
with `Ric ≥ 0`. By `GluedCone.exists_closed_surfaces` they can be taken with sectional curvature
`≥ 0`. -/
theorem isNoncollapsedLimit_gluedCone_three (R : ℝ) [Fact (0 < R)] :
    IsNoncollapsedLimit.{0, 0} 2 (GluedCone 3 R) :=
  GluedCone.isNoncollapsedLimit (by norm_num)
