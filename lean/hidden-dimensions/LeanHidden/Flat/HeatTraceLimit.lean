/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Flat.HeatTrace

/-!
# The heat trace for `t → ∞`

Context (true and complete): pure mathematics (spectral geometry of flat orbifolds, lattices as
objects of geometry). Nothing here concerns cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 3.3, the sentence after Corollary 3.5:
"The comparison for `t → ∞` gives `λ₁(O) ≤ λ₁(T_d)` again." Here `O` is a flat orbifold of dimension
`d = 8` or `24` and volume `1`, and `T_d` is the torus of the lattice `E₈` or of the Leech lattice.

## Main statements

* `heatTrace_le_one_add`: `Z(t) ≤ 1 + exp (-(t - 1) λ₁) Z(1)` for `t ≥ 1`.
* `eigenvalue_one_le_of_heatTrace_le`: if `Z_{O'}(t) ≤ Z_O(t)` for all large `t`, then
  `λ₁(O) ≤ λ₁(O')`.
* `firstEigenvalue_le_eight`, `firstEigenvalue_le_twentyFour`: the comparison in dimension 8 and 24,
  from Theorem 3.4; `λ₁(T₈) = 8π²`.
-/

open Module Real MeasureTheory Set Filter MetricMeasure
open scoped Topology

namespace FlatOrbifold

section general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [IsCrystallographic Γ]

/-- `Z(t) ≤ 1 + exp (-(t - 1) λ₁) Z(1)` for `t ≥ 1`. -/
theorem heatTrace_le_one_add {t : ℝ} (ht : 1 ≤ t) :
    heatTrace Γ t ≤ 1 + rexp (-((t - 1) * eigenvalue Γ 1)) * heatTrace Γ 1 := by
  have h1 := summable_heatTrace Γ (zero_lt_one.trans_le ht)
  have h2 := summable_heatTrace Γ zero_lt_one
  have h3 : ∀ i, rexp (-(t * eigenvalue Γ (i + 1))) ≤
      rexp (-((t - 1) * eigenvalue Γ 1)) * rexp (-(1 * eigenvalue Γ (i + 1))) := fun i => by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h4 : eigenvalue Γ 1 ≤ eigenvalue Γ (i + 1) := monotone_eigenvalue Γ (by lia)
    nlinarith
  rw [heatTrace, h1.tsum_eq_zero_add, eigenvalue_zero, mul_zero, neg_zero, Real.exp_zero]
  gcongr
  calc ∑' i, rexp (-(t * eigenvalue Γ (i + 1)))
      ≤ ∑' i, rexp (-((t - 1) * eigenvalue Γ 1)) * rexp (-(1 * eigenvalue Γ (i + 1))) :=
        ((summable_nat_add_iff 1).2 h1).tsum_le_tsum h3
          (((summable_nat_add_iff 1).2 h2).mul_left _)
    _ = rexp (-((t - 1) * eigenvalue Γ 1)) * ∑' i, rexp (-(1 * eigenvalue Γ (i + 1))) :=
        tsum_mul_left
    _ ≤ rexp (-((t - 1) * eigenvalue Γ 1)) * heatTrace Γ 1 := by
        gcongr
        rw [heatTrace, h2.tsum_eq_zero_add]
        exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- `1 + exp (-t λ₁) ≤ Z(t)` for `t > 0`. -/
theorem one_add_exp_le_heatTrace {t : ℝ} (ht : 0 < t) :
    1 + rexp (-(t * eigenvalue Γ 1)) ≤ heatTrace Γ t := by
  have h1 := (summable_heatTrace Γ ht).sum_le_tsum (Finset.range 2) fun i _ => (Real.exp_pos _).le
  rw [Finset.sum_range_succ, Finset.sum_range_one, eigenvalue_zero, mul_zero, neg_zero,
    Real.exp_zero] at h1
  exact h1

/-- **The comparison for `t → ∞`**: if the heat trace of `O'` is at most that of `O` for all large
`t`, then `λ₁(O) ≤ λ₁(O')`. The two orbifolds can have different dimensions. -/
theorem eigenvalue_one_le_of_heatTrace_le {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [Nontrivial E']
    (Γ' : Subgroup (E' ≃ᵃⁱ[ℝ] E')) [IsCrystallographic Γ']
    (h : ∀ᶠ t in atTop, heatTrace Γ' t ≤ heatTrace Γ t) : eigenvalue Γ 1 ≤ eigenvalue Γ' 1 := by
  by_contra! h1
  set a := eigenvalue Γ' 1
  set b := eigenvalue Γ 1
  have h2 : Tendsto (fun t : ℝ => rexp (t * (b - a))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.2 h1))
  obtain ⟨t, h3, h4, h5⟩ := (h.and ((eventually_ge_atTop 1).and
    (h2.eventually_gt_atTop (rexp b * heatTrace Γ 1)))).exists
  have h6 := (one_add_exp_le_heatTrace Γ' (zero_lt_one.trans_le h4)).trans
    (h3.trans (heatTrace_le_one_add Γ h4))
  have h7 : rexp (-(t * a)) ≤ rexp (-((t - 1) * b)) * heatTrace Γ 1 := by linarith
  have h8 := mul_le_mul_of_nonneg_left h7 (Real.exp_pos (t * b)).le
  rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, show t * b + -(t * a) = t * (b - a) by ring,
    show t * b + -((t - 1) * b) = b by ring] at h8
  exact absurd h5 (not_lt.2 h8)

end general

/-- **Section 3.3 in dimension 8**: for a flat orbifold `O` of volume `1` the comparison of the heat
traces for `t → ∞` gives `λ₁(O) ≤ λ₁(T₈) = 8π²`, where `T₈` is the torus of `E₈`. The hypothesis is
the theorem of Cohn, Kumar, Miller, Radchenko and Viazovska on universal optimality. -/
theorem firstEigenvalue_le_eight (hopt : UniversalOptimality)
    {M : Submodule ℤ (EuclideanSpace ℝ (Fin 8))} [DiscreteTopology M] [IsZLattice ℝ M]
    (hM : HasGramMatrix (CartanMatrix.E 8) M)
    (Γ : Subgroup (EuclideanSpace ℝ (Fin 8) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 8)))
    [IsCrystallographic Γ] (hV : (vol 8 (Orbifold Γ)).real univ = 1) :
    firstEigenvalue (vol 8 (Orbifold Γ)) ≤ firstEigenvalue (vol 8 (Orbifold (translations M))) ∧
      firstEigenvalue (vol 8 (Orbifold (translations M))) = 8 * π ^ 2 := by
  rw [firstEigenvalue_orbifold _ (by norm_num), firstEigenvalue_orbifold _ (by norm_num)]
  refine ⟨eigenvalue_one_le_of_heatTrace_le Γ _ ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (heat_trace_eight hM hopt Γ hV).1 t ht
  · have h1 := hM.isLeast_norm_sq_E
    rw [← hM.dual_E₈] at h1
    rw [eigenvalue_one_translations M h1]
    ring

/-- **Section 3.3 in dimension 24**: `λ₁(O) ≤ λ₁(T₂₄)`, where `T₂₄` is the torus of the Leech
lattice. -/
theorem firstEigenvalue_le_twentyFour (hopt : UniversalOptimality)
    {M : Submodule ℤ (EuclideanSpace ℝ (Fin 24))} [DiscreteTopology M] [IsZLattice ℝ M]
    (hM : IsLeech M)
    (Γ : Subgroup (EuclideanSpace ℝ (Fin 24) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 24)))
    [IsCrystallographic Γ] (hV : (vol 24 (Orbifold Γ)).real univ = 1) :
    firstEigenvalue (vol 24 (Orbifold Γ)) ≤
      firstEigenvalue (vol 24 (Orbifold (translations M))) := by
  rw [firstEigenvalue_orbifold _ (by norm_num), firstEigenvalue_orbifold _ (by norm_num)]
  refine eigenvalue_one_le_of_heatTrace_le Γ _ ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (heat_trace_twentyFour hM hopt Γ hV).1 t ht

end FlatOrbifold
