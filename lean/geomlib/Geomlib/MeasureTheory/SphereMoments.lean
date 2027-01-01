/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Moments of the unit sphere

`V` is a Euclidean space of dimension `n`, and `volume.toSphere` the area of its unit sphere.

* `measurePreserving_toSphere`: linear isometries preserve the area.
* `average_sphere_inner_mul_inner`: the mean of `⟪v, a⟫ ⟪v, b⟫` is `⟪a, b⟫ / n`.
* `average_sphere_inner_mul_four`: the mean of `⟪v, a⟫ ⟪v, b⟫ ⟪v, c⟫ ⟪v, d⟫` is
  `(⟪a, b⟫ ⟪c, d⟫ + ⟪a, c⟫ ⟪b, d⟫ + ⟪a, d⟫ ⟪b, c⟫) / (n (n + 2))`.
-/

open MeasureTheory Set Metric Module
open scoped RealInnerProductSpace Pointwise

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The action of a linear isometry on the unit sphere. -/
def LinearIsometryEquiv.sphereMap (g : V ≃ₗᵢ[ℝ] V) (v : sphere (0 : V) 1) : sphere (0 : V) 1 :=
  ⟨g v, by simp⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp]
theorem LinearIsometryEquiv.coe_sphereMap (g : V ≃ₗᵢ[ℝ] V) (v : sphere (0 : V) 1) :
    (g.sphereMap v : V) = g v := rfl

/-- **Linear isometries preserve the area of the unit sphere.** -/
theorem measurePreserving_toSphere (g : V ≃ₗᵢ[ℝ] V) : MeasurePreserving g.sphereMap
    (volume : Measure V).toSphere (volume : Measure V).toSphere := by
  have hm : Measurable g.sphereMap := by
    refine Measurable.subtype_mk ?_
    exact g.continuous.measurable.comp measurable_subtypeVal
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  congr 1
  have h1 : Ioo (0 : ℝ) 1 • ((↑) '' (g.sphereMap ⁻¹' s) : Set V) =
      g ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set V)) := by
    ext x
    simp only [mem_smul, mem_image, mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨_, hv, rfl⟩, by simp⟩
    · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, h⟩
      refine ⟨r, hr, _, ⟨g.symm.sphereMap v, ?_, rfl⟩, ?_⟩
      · have : g.sphereMap (g.symm.sphereMap v) = v := Subtype.ext (by simp)
        change g.sphereMap (g.symm.sphereMap v) ∈ s
        rwa [this]
      · apply g.injective
        rw [← h]
        simp
  rw [h1, g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding]

/-- Integrals over the unit sphere are invariant under linear isometries. -/
theorem integral_toSphere_comp (g : V ≃ₗᵢ[ℝ] V) {f : V → ℝ} (hf : Continuous f) :
    ∫ v : sphere (0 : V) 1, f (g v) ∂(volume : Measure V).toSphere =
      ∫ v : sphere (0 : V) 1, f v ∂(volume : Measure V).toSphere := by
  have h := measurePreserving_toSphere g
  have h1 := integral_map (μ := (volume : Measure V).toSphere) h.measurable.aemeasurable
    (f := fun v : sphere (0 : V) 1 => f v)
    (hf.comp continuous_subtypeVal).aestronglyMeasurable
  rw [h.map_eq] at h1
  exact h1.symm

/-- The distribution of `⟪v, a⟫` is the same for all unit vectors `a`. -/
theorem integral_toSphere_inner_eq {a b : V} (h : ‖a‖ = ‖b‖) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ v : sphere (0 : V) 1, f ⟪(v : V), a⟫ ∂(volume : Measure V).toSphere =
      ∫ v : sphere (0 : V) 1, f ⟪(v : V), b⟫ ∂(volume : Measure V).toSphere := by
  let g : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (a - b))ᗮ.reflection
  have hg : g a = b := Submodule.reflection_sub h
  rw [← integral_toSphere_comp g (f := fun v => f ⟪v, b⟫) (by fun_prop)]
  refine integral_congr_ae (.of_forall fun v => ?_)
  beta_reduce
  rw [← hg, g.inner_map_map]

private theorem integrable_sphere {f : V → ℝ} (hf : Continuous f) :
    Integrable (fun v : sphere (0 : V) 1 => f v) (volume : Measure V).toSphere :=
  (hf.comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- `∫ ⟪v, a⟫^k = c |a|^k`, where `c` is the integral for a unit vector. -/
private theorem exists_integral_inner_pow [Nontrivial V] (k : ℕ) : ∃ c : ℝ, ∀ a : V,
    ∫ v : sphere (0 : V) 1, ⟪(v : V), a⟫ ^ k ∂(volume : Measure V).toSphere = c * ‖a‖ ^ k := by
  obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
  refine ⟨∫ v : sphere (0 : V) 1, ⟪(v : V), e⟫ ^ k ∂(volume : Measure V).toSphere, fun a => ?_⟩
  have h1 : ‖a‖ = ‖‖a‖ • e‖ := by rw [norm_smul, he, mul_one, norm_norm]
  rw [integral_toSphere_inner_eq h1 (f := fun x => x ^ k) (by fun_prop), ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [inner_smul_right]
  ring

variable (V) in
private theorem real_univ_pos [Nontrivial V] :
    0 < (volume : Measure V).toSphere.real (univ : Set (sphere (0 : V) 1)) :=
  have : Nonempty (sphere (0 : V) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ univ_nonempty) (measure_ne_top _ _)

/-- **The second moments of the unit sphere.** -/
theorem average_sphere_inner_mul_inner [Nontrivial V] (a b : V) :
    ⨍ v : sphere (0 : V) 1, ⟪(v : V), a⟫ * ⟪(v : V), b⟫ ∂(volume : Measure V).toSphere =
      ⟪a, b⟫ / finrank ℝ V := by
  obtain ⟨c, hc⟩ := exists_integral_inner_pow (V := V) 2
  have h1 : ∀ a b : V, ∫ v : sphere (0 : V) 1, ⟪(v : V), a⟫ * ⟪(v : V), b⟫
      ∂(volume : Measure V).toSphere = c * ⟪a, b⟫ := by
    intro a b
    have h2 : ∀ v : sphere (0 : V) 1, ⟪(v : V), a⟫ * ⟪(v : V), b⟫ =
        (⟪(v : V), a + b⟫ ^ 2 - ⟪(v : V), a - b⟫ ^ 2) / 4 := fun v => by
      rw [inner_add_right, inner_sub_right]
      ring
    simp only [h2]
    rw [integral_div, integral_sub (integrable_sphere (f := fun v => ⟪v, a + b⟫ ^ 2) (by fun_prop))
      (integrable_sphere (f := fun v => ⟪v, a - b⟫ ^ 2) (by fun_prop)), hc, hc, norm_add_sq_real,
      norm_sub_sq_real]
    ring
  let e := stdOrthonormalBasis ℝ V
  have h3 : ∑ i, ∫ v : sphere (0 : V) 1, ⟪(v : V), e i⟫ * ⟪(v : V), e i⟫
      ∂(volume : Measure V).toSphere =
      (volume : Measure V).toSphere.real (univ : Set (sphere (0 : V) 1)) := by
    rw [← integral_finsetSum _ fun i _ =>
      integrable_sphere (f := fun v => ⟪v, e i⟫ * ⟪v, e i⟫) (by fun_prop)]
    have h4 : ∀ v : sphere (0 : V) 1, ∑ i, ⟪(v : V), e i⟫ * ⟪(v : V), e i⟫ = 1 := fun v => by
      have := e.sum_inner_mul_inner (v : V) v
      simp only [real_inner_comm (v : V)] at this ⊢
      rw [this, real_inner_self_eq_norm_sq]
      simp
    simp [h4]
  simp only [h1, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h5 := real_univ_pos V
  have h6 : (0 : ℝ) < finrank ℝ V := by exact_mod_cast finrank_pos
  rw [average_eq, h1, smul_eq_mul, ← h3]
  rw [← h3] at h5
  have h7 : c ≠ 0 := by
    rintro rfl
    simp at h5
  field_simp

/-- **The fourth moments of the unit sphere.** -/
theorem average_sphere_inner_mul_four [Nontrivial V] (a b c d : V) :
    ⨍ v : sphere (0 : V) 1, ⟪(v : V), a⟫ * ⟪(v : V), b⟫ * ⟪(v : V), c⟫ * ⟪(v : V), d⟫
      ∂(volume : Measure V).toSphere =
      (⟪a, b⟫ * ⟪c, d⟫ + ⟪a, c⟫ * ⟪b, d⟫ + ⟪a, d⟫ * ⟪b, c⟫) /
        (finrank ℝ V * (finrank ℝ V + 2)) := by
  obtain ⟨C, hC⟩ := exists_integral_inner_pow (V := V) 4
  have hint : ∀ w : V, Integrable (fun v : sphere (0 : V) 1 => ⟪(v : V), w⟫ ^ 4)
      (volume : Measure V).toSphere := fun w =>
    integrable_sphere (f := fun v => ⟪v, w⟫ ^ 4) (by fun_prop)
  -- polarisation
  have h1 : ∀ a b c d : V, ∫ v : sphere (0 : V) 1,
      ⟪(v : V), a⟫ * ⟪(v : V), b⟫ * ⟪(v : V), c⟫ * ⟪(v : V), d⟫ ∂(volume : Measure V).toSphere =
        C / 3 * (⟪a, b⟫ * ⟪c, d⟫ + ⟪a, c⟫ * ⟪b, d⟫ + ⟪a, d⟫ * ⟪b, c⟫) := by
    intro a b c d
    let w : Fin 8 → V := ![a + b + c + d, a + b + c - d, a + b - c + d, a + b - c - d,
      a - b + c + d, a - b + c - d, a - b - c + d, a - b - c - d]
    let ε : Fin 8 → ℝ := ![1, -1, -1, 1, -1, 1, 1, -1]
    have h2 : ∀ v : sphere (0 : V) 1,
        ⟪(v : V), a⟫ * ⟪(v : V), b⟫ * ⟪(v : V), c⟫ * ⟪(v : V), d⟫ =
        ∑ i, ε i / 192 * ⟪(v : V), w i⟫ ^ 4 := fun v => by
      simp only [Fin.sum_univ_eight, ε, w, Matrix.cons_val, inner_add_right, inner_sub_right]
      ring
    have h3 : ∀ w : V, ‖w‖ ^ 4 = ⟪w, w⟫ ^ 2 := fun w => by
      rw [real_inner_self_eq_norm_sq]
      ring
    simp only [h2]
    rw [integral_finsetSum _ fun i _ => (hint (w i)).const_mul _]
    simp only [integral_const_mul, hC, h3]
    simp only [Fin.sum_univ_eight, ε, w, Matrix.cons_val, inner_add_right, inner_sub_right,
      inner_add_left, inner_sub_left, real_inner_comm a b, real_inner_comm a c,
      real_inner_comm a d, real_inner_comm b c, real_inner_comm b d, real_inner_comm c d]
    ring
  let e := stdOrthonormalBasis ℝ V
  have h3 : ∑ i, ∑ j, ∫ v : sphere (0 : V) 1,
      ⟪(v : V), e i⟫ * ⟪(v : V), e i⟫ * ⟪(v : V), e j⟫ * ⟪(v : V), e j⟫
        ∂(volume : Measure V).toSphere =
      (volume : Measure V).toSphere.real (univ : Set (sphere (0 : V) 1)) := by
    have hi : ∀ i j, Integrable (fun v : sphere (0 : V) 1 =>
        ⟪(v : V), e i⟫ * ⟪(v : V), e i⟫ * ⟪(v : V), e j⟫ * ⟪(v : V), e j⟫)
          (volume : Measure V).toSphere := fun i j =>
      integrable_sphere (f := fun v => ⟪v, e i⟫ * ⟪v, e i⟫ * ⟪v, e j⟫ * ⟪v, e j⟫) (by fun_prop)
    simp only [← integral_finsetSum _ fun j _ => hi _ j]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    have h4 : ∀ v : sphere (0 : V) 1, ∑ i, ⟪(v : V), e i⟫ * ⟪(v : V), e i⟫ = 1 := fun v => by
      have := e.sum_inner_mul_inner (v : V) v
      simp only [real_inner_comm (v : V)] at this ⊢
      rw [this, real_inner_self_eq_norm_sq]
      simp
    have h5 : ∀ v : sphere (0 : V) 1,
        ∑ i, ∑ j, ⟪(v : V), e i⟫ * ⟪(v : V), e i⟫ * ⟪(v : V), e j⟫ * ⟪(v : V), e j⟫ = 1 := by
      intro v
      simp only [mul_assoc, ← Finset.mul_sum, h4 v, mul_one]
    simp [h5]
  have h6 : (0 : ℝ) < finrank ℝ V := by exact_mod_cast finrank_pos
  have h7 : ∑ i, ∑ j, C / 3 * (⟪e i, e i⟫ * ⟪e j, e j⟫ + ⟪e i, e j⟫ * ⟪e i, e j⟫ +
      ⟪e i, e j⟫ * ⟪e i, e j⟫) = C / 3 * (finrank ℝ V * (finrank ℝ V + 2)) := by
    simp only [orthonormal_iff_ite.1 e.orthonormal]
    simp only [ite_true, mul_ite, mul_one, mul_zero, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
      Finset.mem_univ]
    ring
  simp only [h1] at h3
  rw [h7] at h3
  have h5 := real_univ_pos V
  rw [average_eq, h1, smul_eq_mul, ← h3]
  rw [← h3] at h5
  have h8 : C ≠ 0 := by
    rintro rfl
    simp at h5
  field_simp

/-- In dimension `7` the mean of `v₀⁴` is `3 / 63`. -/
example : ⨍ v : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, (v : EuclideanSpace ℝ (Fin 7)) 0 ^ 4
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 7))).toSphere = 3 / 63 := by
  have h := average_sphere_inner_mul_four (V := EuclideanSpace ℝ (Fin 7))
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1)
  simp only [EuclideanSpace.inner_single_right, one_mul, finrank_euclideanSpace_fin,
    conj_trivial] at h
  convert h using 2
  · funext v
    ring
  · norm_num
  · push_cast
    norm_num
