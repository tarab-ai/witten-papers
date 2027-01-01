/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The dual lattice

Let `L` be a lattice in a Euclidean space `E`. The dual lattice `FlatOrbifold.dual L` consists of
the vectors `ξ` with `⟪ξ, v⟫ ∈ ℤ` for all `v ∈ L`.

## Main statements

* `ZLattice.covolume_mul_covolume`: for bases `b`, `b'` of two lattices the product of the covolumes
  is the absolute value of the determinant of the matrix `⟪b i, b' j⟫`.
* `FlatOrbifold.dualBasis`: the dual basis is a basis of the dual lattice.
* `FlatOrbifold.instIsZLatticeDual`: the dual of a lattice is a lattice.
* `FlatOrbifold.dual_dual`, `FlatOrbifold.covolume_dual`.
-/

open Module MeasureTheory Submodule
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*}

/-! ### Covolumes and inner products -/

section covolume

variable [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι]

namespace ZLattice

/-- The covolume is the determinant of a basis of the lattice in an orthonormal basis. -/
theorem covolume_eq_abs_det_orthonormalBasis {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] (b : Basis ι ℤ L) (e : OrthonormalBasis ι ℝ E) :
    covolume L volume = |(Matrix.of fun i j => ⟪e i, (b j : E)⟫).det| := by
  rw [covolume_eq_det_mul_measureReal L volume b e.toBasis,
    measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
    measureReal_def, e.coe_toBasis, e.volume_parallelepiped, ENNReal.toReal_one, mul_one,
    Basis.det_apply]
  congr 2
  ext i j
  simp [Basis.toMatrix_apply, e.repr_apply_apply]

/-- For bases `b`, `b'` of two lattices the product of the covolumes is the absolute value of the
determinant of the matrix `⟪b i, b' j⟫`. -/
theorem covolume_mul_covolume {L L' : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology L'] [IsZLattice ℝ L'] (b : Basis ι ℤ L) (b' : Basis ι ℤ L') :
    covolume L volume * covolume L' volume =
      |(Matrix.of fun i j => ⟪(b i : E), (b' j : E)⟫).det| := by
  have hι : Fintype.card (Fin (finrank ℝ E)) = Fintype.card ι := by
    rw [Fintype.card_fin, finrank_eq_card_basis (b.ofZLatticeBasis ℝ L)]
  let e := (stdOrthonormalBasis ℝ E).reindex (Fintype.equivOfCardEq hι)
  rw [covolume_eq_abs_det_orthonormalBasis b e, covolume_eq_abs_det_orthonormalBasis b' e,
    ← abs_mul, ← Matrix.det_transpose, ← Matrix.det_mul]
  congr 2
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [← e.sum_inner_mul_inner]
  simp_rw [real_inner_comm]

end ZLattice

end covolume

/-! ### The dual lattice -/

namespace FlatOrbifold

omit [FiniteDimensional ℝ E] in
theorem nondegenerate_innerₗ : (innerₗ E : LinearMap.BilinForm ℝ E).Nondegenerate :=
  ⟨fun x h => inner_self_eq_zero.1 (h x), fun x h => inner_self_eq_zero.1 (h x)⟩

section basis

variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] [Finite ι] [DecidableEq ι]

/-- The dual lattice is spanned by the dual basis. -/
theorem dual_eq_span (b : Basis ι ℤ L) : dual L = span ℤ (Set.range
    (LinearMap.BilinForm.dualBasis (innerₗ E) nondegenerate_innerₗ (b.ofZLatticeBasis ℝ L))) := by
  rw [dual_eq_dualSubmodule, ← LinearMap.BilinForm.dualSubmodule_span_of_basis,
    b.ofZLatticeBasis_span ℝ]

/-- The dual basis, as a basis of the dual lattice. -/
noncomputable def dualBasis (b : Basis ι ℤ L) : Basis ι ℤ (dual L) :=
  ((LinearMap.BilinForm.dualBasis (innerₗ E) nondegenerate_innerₗ
    (b.ofZLatticeBasis ℝ L)).restrictScalars ℤ).map (LinearEquiv.ofEq _ _ (dual_eq_span b).symm)

theorem inner_dualBasis (b : Basis ι ℤ L) (i j : ι) :
    ⟪(dualBasis b i : E), (b j : E)⟫ = if j = i then 1 else 0 := by
  have h := LinearMap.BilinForm.apply_dualBasis_left (nondegenerate_innerₗ (E := E))
    (b.ofZLatticeBasis ℝ L) i j
  simpa [dualBasis] using h

end basis

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The dual lattice is discrete. -/
instance instDiscreteTopologyDual : DiscreteTopology (dual L) := by
  classical
  rw [dual_eq_span (Free.chooseBasis ℤ L)]
  infer_instance

/-- The dual of a lattice is a lattice. -/
instance instIsZLatticeDual : IsZLattice ℝ (dual L) := by
  classical
  refine ⟨?_⟩
  rw [dual_eq_span (Free.chooseBasis ℤ L)]
  exact ZSpan.span_top _

/-- The dual of the dual lattice is the lattice. -/
theorem dual_dual : dual (dual L) = L := by
  classical
  have h := LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis (R := ℤ) (innerₗ E)
    nondegenerate_innerₗ ⟨fun x y => real_inner_comm y x⟩
    ((Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L)
  rwa [(Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ, ← dual_eq_dualSubmodule,
    ← dual_eq_dualSubmodule] at h

/-- The covolume of the dual lattice is the inverse of the covolume. -/
theorem covolume_dual [MeasurableSpace E] [BorelSpace E] :
    ZLattice.covolume (dual L) volume = (ZLattice.covolume L volume)⁻¹ := by
  classical
  let b := Free.chooseBasis ℤ L
  have h := ZLattice.covolume_mul_covolume (dualBasis b) b
  have h1 : (Matrix.of fun i j => ⟪(dualBasis b i : E), (b j : E)⟫) = 1 := by
    ext i j
    rw [Matrix.of_apply, inner_dualBasis, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  rw [h1, Matrix.det_one, abs_one] at h
  exact eq_inv_of_mul_eq_one_left h

/-- There are finitely many vectors of a lattice in a ball. -/
theorem finite_norm_le (r : ℝ) : {v ∈ (L : Set E) | ‖v‖ ≤ r}.Finite := by
  classical
  have h := ZSpan.setFinite_inter ((Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L)
    (Metric.isBounded_closedBall (x := (0 : E)) (r := r))
  rw [(Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ] at h
  refine h.subset fun v hv => ⟨?_, hv.1⟩
  simpa using hv.2

end FlatOrbifold
