import Geomlib.Lattice.DimensionThree
import LeanHidden.Levenshtein

/-!
# Flat tori in dimension 3

Context: pure mathematics (spectral geometry). Section 8 of the paper "One limit for the hidden
dimensions": among the flat tori of dimension `3` the largest value of `m` is
`2π 2^{1/6} = 7.0526…`; the dual lattice of the torus is then of type `A₃`. Nothing is quoted: the
theorem of Gauss on the lattices in dimension `3` is proved in
`Geomlib/Lattice/DimensionThree.lean`.

* `massNumber_flatTorus_three_lt`: the bound for all flat tori.
* `exists_massNumber_flatTorus_three_eq`: there is equality for a torus.
-/

open MeasureTheory MetricMeasure FlatOrbifold Module
open scoped Real

/-- `m = 2π |ξ| V^{1/3}`, where `ξ` is a shortest vector of the dual lattice, and `V` is the inverse
of the covolume of the dual lattice. -/
private theorem massNumber_pow_three (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] : massNumber 3 (Orbifold (translations L)) =
      2 * π * (minNorm (dual L) ^ 3 / ZLattice.covolume (dual L) volume) ^ (1 / 3 : ℝ) := by
  have h1 := minNorm_pos (dual L)
  have h2 := ZLattice.covolume_pos (dual L) volume
  have h3 : ZLattice.covolume L volume = (ZLattice.covolume (dual L) volume)⁻¹ := by
    rw [covolume_dual, inv_inv]
  have h4 : (minNorm (dual L) ^ 3 / ZLattice.covolume (dual L) volume) ^ (1 / 3 : ℝ) =
      minNorm (dual L) * (ZLattice.covolume (dual L) volume)⁻¹ ^ (1 / 3 : ℝ) := by
    rw [div_eq_mul_inv (minNorm (dual L) ^ 3), Real.mul_rpow (by positivity) (by positivity),
      show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast h1.le three_ne_zero]
  rw [massNumber, firstEigenvalue_flatTorus L three_pos, vol_flatTorus, h3, h4,
    show 4 * π ^ 2 * minNorm (dual L) ^ 2 = (2 * π * minNorm (dual L)) ^ 2 by ring,
    Real.sqrt_sq (by positivity), Nat.cast_ofNat, mul_assoc (2 * π)]

private theorem sqrt_two_rpow : (√2 : ℝ) ^ (1 / 3 : ℝ) = 2 ^ (1 / 6 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]
  norm_num

/-- The number `2π 2^{1/6}`. -/
theorem two_pi_mul_two_rpow_sixth_bounds :
    2 * π * (2 : ℝ) ^ (1 / 6 : ℝ) ∈ Set.Ioo (7.0526 : ℝ) 7.0527 := by
  have h1 : ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    norm_num
  have h0 : (0 : ℝ) < 2 ^ (1 / 6 : ℝ) := by positivity
  have h2 : (1.122462 : ℝ) < 2 ^ (1 / 6 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 6 h0.le (by rw [h1]; norm_num)
  have h3 : (2 : ℝ) ^ (1 / 6 : ℝ) < 1.122463 :=
    lt_of_pow_lt_pow_left₀ 6 (by norm_num) (by rw [h1]; norm_num)
  have h4 := Real.pi_gt_d6
  have h5 := Real.pi_lt_d6
  constructor <;> nlinarith

/-- **Every flat torus of dimension 3 has `m ≤ 2π 2^{1/6} = 7.0526… < 7.1018`.** -/
theorem massNumber_flatTorus_three_lt (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    massNumber 3 (Orbifold (translations L)) ≤ 2 * π * 2 ^ (1 / 6 : ℝ) ∧
      2 * π * (2 : ℝ) ^ (1 / 6 : ℝ) < 7.0527 := by
  refine ⟨?_, two_pi_mul_two_rpow_sixth_bounds.2⟩
  have h1 := minNorm_pos (dual L)
  have h2 := ZLattice.covolume_pos (dual L) volume
  rw [massNumber_pow_three, ← sqrt_two_rpow]
  have h3 := minNorm_pow_three_le (by simp) (dual L)
  gcongr
  rwa [div_le_iff₀ h2]

/-- There is equality for a torus whose dual lattice is of type `A₃`. -/
theorem exists_massNumber_flatTorus_three_eq :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      massNumber 3 (Orbifold (translations L)) = 2 * π * 2 ^ (1 / 6 : ℝ) := by
  obtain ⟨L, _, _, -, h1⟩ := exists_lattice_A_three one_pos
  have h2 := ZLattice.covolume_pos L volume
  refine ⟨dual L, inferInstance, inferInstance, ?_⟩
  have h3 : ZLattice.covolume (dual (dual L)) volume = ZLattice.covolume L volume := by
    rw [covolume_dual, covolume_dual, inv_inv]
  rw [massNumber_pow_three, h3, dual_dual, h1, mul_div_cancel_right₀ _ h2.ne', sqrt_two_rpow]
