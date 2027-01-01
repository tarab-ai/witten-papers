/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.MeasureTheory.BallSlab
import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# The volume of a set by the areas of its plane sections

* `EuclideanSpace.lintegral_section`: for `ξ ≠ 0` in `ℝᵐ⁺¹` the areas of the sections of a set `A`
  by the planes `ξ · x = s` have the integral `|ξ| vol A` over `s ∈ ℝ`.
-/

open MeasureTheory Set Module
open scoped ENNReal RealInnerProductSpace

namespace EuclideanSpace

variable {m : ℕ}

/-- The point with the first coordinate `s` and the other coordinates `z`. -/
private def cons (s : ℝ) (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons s z.ofLp)

private theorem isometry_cons (s : ℝ) : Isometry (cons (m := m) s) :=
  Isometry.of_dist_eq fun z w => by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succ]
    simp [cons]

/-- The section of `A` by the plane `y₀ = s`. -/
private theorem measure_section (A : Set (EuclideanSpace ℝ (Fin (m + 1)))) (s : ℝ) :
    μHE[m] (A ∩ {y | y 0 = s}) = volume (cons s ⁻¹' A) := by
  have h1 : A ∩ {y | y 0 = s} = cons s '' (cons s ⁻¹' A) := by
    ext y
    constructor
    · rintro ⟨hy, rfl⟩
      have h2 : cons (y 0) (WithLp.toLp 2 fun i => y i.succ) = y := by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [cons]
      exact ⟨WithLp.toLp 2 fun i => y i.succ, by rwa [mem_preimage, h2], h2⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, by simp [cons]⟩
  rw [h1, (isometry_cons s).euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

private theorem measurable_cons :
    Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) => cons p.1 p.2 := by
  refine Continuous.measurable ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact continuous_fst
  · simp only [Fin.cons_succ]
    fun_prop

private theorem lintegral_section_zero {A : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hA : MeasurableSet A) : Measurable (fun s : ℝ => μHE[m] (A ∩ {y | y 0 = s})) ∧
      ∫⁻ s : ℝ, μHE[m] (A ∩ {y | y 0 = s}) = volume A := by
  have h1 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin m) | cons p.1 p.2 ∈ A} :=
    measurable_cons hA
  simp only [measure_section]
  refine ⟨measurable_measure_prodMk_left h1, ?_⟩
  have h2 := Measure.prod_apply (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin m)))) h1
  rw [← Measure.volume_eq_prod, ← measurePreserving_fst_tail.measure_preimage
    h1.nullMeasurableSet] at h2
  refine h2.symm.trans (congrArg volume ?_)
  ext y
  have h3 : cons (y 0) (WithLp.toLp 2 fun i => y i.succ) = y := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [cons]
  simp [h3]

/-- A unit vector is the first vector of an orthonormal basis. -/
private theorem exists_repr {e : EuclideanSpace ℝ (Fin (m + 1))} (he : ‖e‖ = 1) :
    ∃ φ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      ∀ x, φ x 0 = ⟪e, x⟫ := by
  have h1 : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict fun _ => e) :=
    ⟨fun _ => he, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := h1.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b.repr, fun x => by rw [b.repr_apply_apply, hb 0 rfl]⟩

/-- **The volume of a set by the areas of its sections** by the planes `ξ · x = s`. -/
theorem lintegral_section {A : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hA : MeasurableSet A)
    {ξ : EuclideanSpace ℝ (Fin (m + 1))} (hξ : ξ ≠ 0) :
    Measurable (fun s : ℝ => μHE[m] (A ∩ {x | ⟪ξ, x⟫ = s})) ∧
      ∫⁻ s : ℝ, μHE[m] (A ∩ {x | ⟪ξ, x⟫ = s}) = ENNReal.ofReal ‖ξ‖ * volume A := by
  have h0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  obtain ⟨φ, hφ⟩ := exists_repr (e := ‖ξ‖⁻¹ • ξ) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'])
  have h1 : ∀ s : ℝ, μHE[m] (A ∩ {x | ⟪ξ, x⟫ = s}) =
      μHE[m] (φ '' A ∩ {y | y 0 = ‖ξ‖⁻¹ * s}) := fun s => by
    rw [← φ.isometry.euclideanHausdorffMeasure_image (A ∩ {x | ⟪ξ, x⟫ = s})]
    congr 1
    ext y
    constructor
    · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by rw [mem_ofPred_eq, hφ, real_inner_smul_left]⟩
    · rintro ⟨⟨x, hx, rfl⟩, h2⟩
      rw [mem_ofPred_eq, hφ, real_inner_smul_left] at h2
      exact ⟨x, ⟨hx, mul_left_cancel₀ (inv_ne_zero h0.ne') h2⟩, rfl⟩
  have hφA : MeasurableSet (φ '' A) :=
    φ.toHomeomorph.measurableEmbedding.measurableSet_image' hA
  obtain ⟨h2, h3⟩ := lintegral_section_zero hφA
  simp only [h1]
  refine ⟨h2.comp (measurable_const_mul _), ?_⟩
  have h4 := lintegral_map (μ := volume) h2 (measurable_const_mul ‖ξ‖⁻¹)
  rw [Real.map_volume_mul_left (inv_ne_zero h0.ne'), lintegral_smul_measure, h3, inv_inv,
    abs_of_pos h0, smul_eq_mul,
    ← φ.measurePreserving.measure_preimage hφA.nullMeasurableSet,
    preimage_image_eq A φ.injective] at h4
  exact h4.symm

end EuclideanSpace
