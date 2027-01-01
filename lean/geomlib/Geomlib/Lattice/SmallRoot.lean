/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Torus
import Geomlib.Lattice.Gram
import Geomlib.Lattice.MinNorm

/-!
# The lattices `A₃` and `D₄`

## Main statements

* `FlatOrbifold.HasGramMatrix.minNorm_sq_eq_two`: if the diagonal of the Gram matrix is `2`, the
  shortest vectors have the square length `2`.
* `FlatOrbifold.minNorm_scaled`: the shortest vectors of `c L`.
* `FlatOrbifold.exists_lattice_A_three`: there is a lattice in `ℝ³` with `|v|³ = √2 · covolume` for
  its shortest vectors `v`; every length of these vectors is possible.
* `FlatOrbifold.exists_lattice_D_four`: there is a lattice in `ℝ⁴` with `|v|⁴ = 2 · covolume` for
  its shortest vectors `v`; every length of these vectors is possible.
-/

open Module MeasureTheory Matrix
open scoped RealInnerProductSpace

namespace CartanMatrix

theorem posDef_A_three : (A 3).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by decide, fun x hx => ?_⟩
  have h : star x ⬝ᵥ (A 3 *ᵥ x) = x 0 ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + x 2 ^ 2 := by
    simp [A, dotProduct, mulVec, Fin.sum_univ_succ]
    ring
  rw [h]
  by_contra! h1
  refine hx (funext fun i => ?_)
  have h2 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]
  have h3 : x 2 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 0)]
  have h4 : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
  fin_cases i <;> simp [h2, h3, h4]

theorem posDef_D_four : (D 4).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by decide, fun x hx => ?_⟩
  have h : 2 * star x ⬝ᵥ (D 4 *ᵥ x) = (2 * x 0 - x 2) ^ 2 + (2 * x 1 - x 2) ^ 2 +
      (2 * x 3 - x 2) ^ 2 + x 2 ^ 2 := by
    simp [D, dotProduct, mulVec, Fin.sum_univ_succ]
    ring
  by_contra! h1
  refine hx (funext fun i => ?_)
  have q0 := sq_nonneg (2 * x 0 - x 2)
  have q1 := sq_nonneg (2 * x 1 - x 2)
  have q3 := sq_nonneg (2 * x 3 - x 2)
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 2)]
  rw [h2] at h q0 q1 q3
  have h3 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
  have h4 : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
  have h5 : x 3 = 0 := by nlinarith [sq_nonneg (x 3)]
  fin_cases i <;> simp [h2, h3, h4, h5]

theorem det_A_three : (A 3).det = 4 := by decide +kernel

theorem det_D_four : (D 4).det = 4 := by decide +kernel

end CartanMatrix

namespace FlatOrbifold

section

variable {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  {C : Matrix ι ι ℤ}

/-- If the diagonal of the Gram matrix is `2`, the shortest vectors have the square length `2`. -/
theorem HasGramMatrix.minNorm_sq_eq_two [Nonempty ι] (h : HasGramMatrix C L) (hC : ∀ i, C i i = 2) :
    minNorm L ^ 2 = 2 := by
  have h1 := h.isEvenLattice fun i => by rw [hC]; exact even_two
  obtain ⟨b, hb⟩ := h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h2 : ‖(b i : E)‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, hb, hC]
    norm_num
  have h0 : (b i : E) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at h2
    norm_num at h2
  refine le_antisymm ((isLeast_minNorm_sq L).2 ⟨_, (b i).2, h0, h2⟩) ?_
  obtain ⟨⟨v, hv, hv0, h3⟩, -⟩ := isLeast_minNorm_sq L
  rw [← h3]
  exact h1.two_le_norm_sq hv hv0

/-- The shortest vectors of `c L`. -/
theorem minNorm_scaled (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {c : ℝ}
    (hc : 0 < c) : minNorm (scaled c hc.ne' L) = c * minNorm L := by
  obtain ⟨⟨v, ⟨hv, hv0⟩, h1⟩, -⟩ := isLeast_minNorm L
  obtain ⟨⟨w, ⟨hw, hw0⟩, h2⟩, -⟩ := isLeast_minNorm (scaled c hc.ne' L)
  refine le_antisymm ?_ ?_
  · have h3 := minNorm_le (scaled c hc.ne' L) (smul_mem_scaled.2 hv)
      (smul_ne_zero hc.ne' hv0)
    rwa [norm_smul, Real.norm_of_nonneg hc.le, h1] at h3
  · have h3 := minNorm_le L (mem_scaled.1 hw) (smul_ne_zero (inv_ne_zero hc.ne') hw0)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, h2, le_inv_mul_iff₀ hc] at h3
    exact h3

end

/-- A lattice with a given Gram matrix with diagonal `2` and determinant `4`, up to scale. -/
private theorem exists_lattice {n : ℕ} (hn : 0 < n) {C : Matrix (Fin n) (Fin n) ℤ} (hC : C.PosDef)
    (hd : ∀ i, C i i = 2) (h4 : C.det = 4) {r : ℝ} (hr : 0 < r) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      minNorm L = r ∧ ZLattice.covolume L volume * √2 ^ n = 2 * r ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨L, _, _, hL⟩ := exists_hasGramMatrix hC
  have h1 : minNorm L = √2 := by
    rw [← hL.minNorm_sq_eq_two hd, Real.sqrt_sq (minNorm_pos L).le]
  have h2 : ZLattice.covolume L volume = 2 := by
    have h3 := hL.covolume_sq
    rw [h4] at h3
    refine (sq_eq_sq₀ (ZLattice.covolume_pos L volume).le two_pos.le).1 (h3.trans ?_)
    norm_num
  have h0 : 0 < √(2 : ℝ) := by positivity
  have hc : 0 < r / √2 := by positivity
  refine ⟨scaled (r / √2) hc.ne' L, inferInstance, inferInstance, ?_, ?_⟩
  · rw [minNorm_scaled L hc, h1, div_mul_cancel₀ _ h0.ne']
  · rw [covolume_scaled, h2, finrank_euclideanSpace_fin, abs_of_pos hc, div_pow]
    field_simp

/-- **The lattice `A₃`**, up to scale: `|v|³ = √2 · covolume` for the shortest vectors. -/
theorem exists_lattice_A_three {r : ℝ} (hr : 0 < r) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      minNorm L = r ∧ minNorm L ^ 3 = √2 * ZLattice.covolume L volume := by
  obtain ⟨L, h1, h2, h3, h4⟩ := exists_lattice three_pos CartanMatrix.posDef_A_three
    (fun i => congrFun (CartanMatrix.A_diag 3) i) CartanMatrix.det_A_three hr
  refine ⟨L, h1, h2, h3, ?_⟩
  have h5 : √(2 : ℝ) ^ 3 = 2 * √2 := by
    rw [pow_succ, Real.sq_sqrt two_pos.le]
  rw [h5] at h4
  rw [h3]
  linarith

/-- **The lattice `D₄`**, up to scale: `|v|⁴ = 2 · covolume` for the shortest vectors. -/
theorem exists_lattice_D_four {r : ℝ} (hr : 0 < r) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 4))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      minNorm L = r ∧ minNorm L ^ 4 = 2 * ZLattice.covolume L volume := by
  obtain ⟨L, h1, h2, h3, h4⟩ := exists_lattice four_pos CartanMatrix.posDef_D_four
    (CartanMatrix.D_diag 4) CartanMatrix.det_D_four hr
  refine ⟨L, h1, h2, h3, ?_⟩
  have h5 : √(2 : ℝ) ^ 4 = 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt two_pos.le]
    norm_num
  rw [h5] at h4
  rw [h3]
  linarith

end FlatOrbifold
