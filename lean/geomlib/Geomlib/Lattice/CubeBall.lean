/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Minkowski's theorem for the product of a cube and a ball

Let `e₁, …, e_j` be orthonormal vectors in a Euclidean space `E` of dimension `j + k`, and let `P`
be the projection to their orthogonal complement. The set of all `x` with `|⟪eᵢ, x⟫| < a` and
`|P x| < R` is the product of a cube and a ball, so its volume is `(2 a)ʲ` times the volume of the
ball of radius `R` in `ℝᵏ`.

## Main statements

* `OrthonormalBasis.volume_cube_ball`: the volume.
* `ZLattice.exists_ne_zero_cube_ball`: Minkowski's theorem for this set. For `a` so small that
  `|⟪eᵢ, x⟫| < a` implies `⟪eᵢ, x⟫ = 0` for the vectors of the lattice, it gives a vector of the
  lattice orthogonal to `e₁, …, e_j`.
-/

open Module MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The volume of the product of a cube and a ball. -/
theorem OrthonormalBasis.volume_cube_ball {j k : ℕ} (b : OrthonormalBasis (Fin j ⊕ Fin k) ℝ E)
    (a : ℝ) {R : ℝ} (hR : 0 < R) :
    volume {x : E | (∀ i, |⟪b (.inl i), x⟫| < a) ∧ ∑ i, ⟪b (.inr i), x⟫ ^ 2 < R ^ 2} =
      ENNReal.ofReal (2 * a) ^ j * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R) := by
  have h1 : MeasurePreserving (fun x : E => (MeasurableEquiv.sumPiEquivProdPi
      fun _ : Fin j ⊕ Fin k => ℝ) (WithLp.ofLp (b.repr x))) :=
    (volume_measurePreserving_sumPiEquivProdPi _).comp
      ((PiLp.volume_preserving_ofLp _).comp b.measurePreserving_repr)
  have h2 : MeasurePreserving (Prod.map id (WithLp.toLp 2) :
      (Fin j → ℝ) × (Fin k → ℝ) → (Fin j → ℝ) × EuclideanSpace ℝ (Fin k)) :=
    (MeasurePreserving.id _).prod (PiLp.volume_preserving_toLp _)
  have h3 := h2.comp h1
  have h4 : {x : E | (∀ i, |⟪b (.inl i), x⟫| < a) ∧ ∑ i, ⟪b (.inr i), x⟫ ^ 2 < R ^ 2} =
      (Prod.map id (WithLp.toLp 2) ∘ fun x : E => (MeasurableEquiv.sumPiEquivProdPi
        fun _ : Fin j ⊕ Fin k => ℝ) (WithLp.ofLp (b.repr x))) ⁻¹'
        ((Set.univ.pi fun _ => Set.Ioo (-a) a) ×ˢ Metric.ball 0 R) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ,
      true_implies, Function.comp_apply, Prod.map_fst, Prod.map_snd, id, Set.mem_Ioo, ← abs_lt,
      mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' hR, Real.norm_eq_abs, sq_abs]
    simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi, b.repr_apply_apply]
  rw [h4, h3.measure_preimage ((MeasurableSet.univ_pi fun _ => measurableSet_Ioo).prod
    Metric.isOpen_ball.measurableSet).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
    volume_pi_pi]
  simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 3
  ring

/-- **Minkowski's theorem for the product of a cube and a ball**: if the volume is large enough, a
lattice has a vector `x ≠ 0` with `|⟪eᵢ, x⟫| < a` for the orthonormal vectors `e₁, …, e_j`, whose
projection to the orthogonal complement is shorter than `R`. -/
theorem ZLattice.exists_ne_zero_cube_ball (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    {j k : ℕ} (hE : finrank ℝ E = j + k) {e : Fin j → E} (he : Orthonormal ℝ e) {a R : ℝ}
    (ha : 0 < a) (hR : 0 < R) (h : 2 ^ (j + k) * covolume M volume <
      (2 * a) ^ j * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R)) :
    ∃ x ∈ M, x ≠ 0 ∧ (∀ i, |⟪e i, x⟫| < a) ∧ ‖x‖ ^ 2 < ∑ i, ⟪e i, x⟫ ^ 2 + R ^ 2 := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin j ⊕ Fin k) ℝ E, ∀ i, b (.inl i) = e i := by
    have h1 : Orthonormal ℝ ((Set.range Sum.inl).domRestrict
        (Sum.elim e 0 : Fin j ⊕ Fin k → E)) := by
      let f : Set.range (Sum.inl : Fin j → Fin j ⊕ Fin k) ≃ Fin j :=
        (Equiv.ofInjective _ Sum.inl_injective).symm
      have h2 : (Set.range Sum.inl).domRestrict (Sum.elim e 0 : Fin j ⊕ Fin k → E) = e ∘ f := by
        ext ⟨_, i, rfl⟩
        have h3 : f ⟨.inl i, i, rfl⟩ = i :=
          (Equiv.ofInjective _ Sum.inl_injective).symm_apply_apply i
        rw [Function.comp_apply, h3]
        rfl
      rw [h2]
      exact he.comp f f.injective
    obtain ⟨b, hb⟩ := h1.exists_orthonormalBasis_extension_of_card_eq (by simp [hE])
    exact ⟨b, fun i => hb _ ⟨i, rfl⟩⟩
  set s : Set E := {x : E | (∀ i, |⟪b (.inl i), x⟫| < a) ∧ ∑ i, ⟪b (.inr i), x⟫ ^ 2 < R ^ 2} with hs
  have hsum (x : E) : ‖x‖ ^ 2 = ∑ i, ⟪b (.inl i), x⟫ ^ 2 + ∑ i, ⟪b (.inr i), x⟫ ^ 2 := by
    rw [← b.sum_sq_inner_right x, Fintype.sum_sum_type]
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    rintro x ⟨h1, h2⟩
    refine ⟨fun i => ?_, ?_⟩
    · rw [inner_neg_right, abs_neg]
      exact h1 i
    · simpa only [inner_neg_right, neg_sq] using h2
  have hconv : Convex ℝ s := by
    have h1 : s = (⋂ i, (innerₗ E (b (.inl i))) ⁻¹' Metric.ball 0 a) ∩
        ((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap ∘ₗ
          LinearMap.pi fun i => innerₗ E (b (.inr i))) ⁻¹'
          Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R := by
      ext x
      simp [hs, EuclideanSpace.norm_eq, Real.sqrt_lt' hR]
    rw [h1]
    exact (convex_iInter fun i => (convex_ball _ _).linear_preimage _).inter
      ((convex_ball _ _).linear_preimage _)
  let B := Free.chooseBasis ℤ M
  have hfund := ZLattice.isAddFundamentalDomain B (volume : Measure E)
  have hvol : volume (ZSpan.fundamentalDomain (B.ofZLatticeBasis ℝ)) * 2 ^ finrank ℝ E <
      volume s := by
    rw [hs, b.volume_cube_ball a hR]
    have h1 : volume (ZSpan.fundamentalDomain (B.ofZLatticeBasis ℝ)) =
        ENNReal.ofReal (covolume M volume) := by
      rw [covolume_eq_measure_fundamentalDomain M volume hfund,
        ofReal_measureReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne]
    rw [h1, ← ofReal_measureReal (s := Metric.ball (0 : EuclideanSpace ℝ (Fin k)) R)
      Metric.isBounded_ball.measure_lt_top.ne, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), hE,
      show (2 : ℝ≥0∞) ^ (j + k) = ENNReal.ofReal (2 ^ (j + k)) by
        rw [ENNReal.ofReal_pow two_pos.le]; norm_num,
      ← ENNReal.ofReal_mul (covolume_pos M volume).le, mul_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (by have := covolume_pos M (volume : Measure E); positivity)).2 h
  have : Countable M.toAddSubgroup := inferInstanceAs (Countable M)
  obtain ⟨x, hx0, h1, h2⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (L := M.toAddSubgroup) hfund hsymm hconv hvol
  refine ⟨x, x.2, fun h3 => hx0 (Subtype.ext h3), fun i => hb i ▸ h1 i, ?_⟩
  rw [hsum]
  simp only [hb]
  linarith
