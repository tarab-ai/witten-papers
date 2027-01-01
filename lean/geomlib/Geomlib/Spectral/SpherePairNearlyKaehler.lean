/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.KillingHopf
import Geomlib.Manifold.Riemannian.Product
import Geomlib.Spectral.SphereFreeQuotient
import Geomlib.Spectral.SpherePair
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The curvature and the volume of the nearly Kähler metric on `S³ × S³`

Context (true and complete): pure mathematics, Riemannian geometry.

## Main statements

* `SpherePair.hasRiemannianStructure`: **the metric of `SpherePair` is nearly Kähler with
  `Ric = 5 g`**.
* `SpherePair.vol_real_univ`: **the volume** is `32 π⁴ / (81 √3)`. It is compared with the product
  of two round metrics, which is diagonal in the same frame.
* `SpherePair.linkRatio_eq`: the quotient by the volume `16 π³ / 15` of the unit sphere `S⁶` is
  `10 π / (27 √3) = 0.6717…`.
* `SpherePair.not_isClosedConstantCurvature`: the metric does not have constant curvature.
-/

open Set Module Bundle Manifold Metric WithLp MeasureTheory MetricMeasure PairFrame
open scoped Manifold Topology ContDiff Quaternion RealInnerProductSpace

noncomputable section

local instance : Fact (finrank ℝ ℍ = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩

/-- The model of `S³ × S³`. -/
local notation "𝓘₃₃" => ModelWithCorners.prod (𝓡 3) (𝓡 3)

namespace SpherePair

/-- **The metric of `S³ × S³` is nearly Kähler with `Ric = 5 g`.** -/
theorem hasRiemannianStructure : HasRiemannianStructure 6 SpherePair
    (HasLinkRicci 6 SpherePair ∧ HasNearlyKaehler 6 SpherePair) := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) =
      finrank ℝ (EuclideanSpace ℝ (Fin 6)) := by simp
  let L := ContinuousLinearEquiv.ofFinrankEq hd
  obtain ⟨i1, i2, i3, i4, i5, hq, -⟩ := IsRiemannianManifold.exists_changeModel 𝓘₃₃ SpherePair L
  obtain ⟨Θ, hΘ, -⟩ := exists_isInvariantFrame
  have h := hΘ.pull hq
  refine ⟨i1, i2, i3, i4, i5, fun x u v => ?_, ?_⟩
  · obtain ⟨U, rfl⟩ := ((Θ (id x)).trans (hq.tangentEquiv x).symm).surjective u
    obtain ⟨V, rfl⟩ := ((Θ (id x)).trans (hq.tangentEquiv x).symm).surjective v
    rw [h.ricciAt_eq (EuclideanSpace.basisFun (Fin 6) ℝ), sum_ricci,
      LinearIsometryEquiv.inner_map_map]
    norm_num
  · exact h.hasNearlyKaehler complex complex_complex norm_complex conn_complex
      exists_conn_complex_ne

/-- The squares of the lengths of the vectors of the frame for the product of the round metrics. -/
private def roundLength : Fin 6 → ℝ := ![9 / 2, 9 / 2, 9 / 2, 3 / 2, 3 / 2, 3 / 2]

/-- **The volume of `S³ × S³`.** -/
theorem vol_real_univ : (vol 6 SpherePair).real univ = 32 * Real.pi ^ 4 / (81 * √3) := by
  have : IsRiemannianManifold (𝓡 3) (UnitSphere ℍ) :=
    UnitSphere.isRiemannianManifold (by norm_num)
  obtain ⟨g₂, hg₂, hc₂⟩ := exists_isProdMetric (𝓡 3) (UnitSphere ℍ) (𝓡 3) (UnitSphere ℍ)
  obtain ⟨Θ, -, hΘ⟩ := exists_isInvariantFrame
  let g₁ : RiemannianBundle (fun x : SpherePair => TangentSpace 𝓘₃₃ x) := inferInstance
  have h1 := riemannianVolume_eq_smul_of_diagonal (I := 𝓘₃₃) (M := SpherePair) g₁ g₂ roundLength
    fun x => by
      refine ⟨(EuclideanSpace.basisFun (Fin 6) ℝ).toBasis.map (Θ x).toLinearEquiv,
        fun i j => ?_, fun i j => ?_⟩
      · refine ((Θ x).inner_map_map (EuclideanSpace.basisFun (Fin 6) ℝ i)
          (EuclideanSpace.basisFun (Fin 6) ℝ j)).trans ?_
        exact orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 6) ℝ).orthonormal i j
      · have e1 : ∀ i, mvfderiv (𝓡 3) (UnitSphere.coe : UnitSphere ℍ → ℍ) x.1
            (Θ x (EuclideanSpace.basisFun (Fin 6) ℝ i)).1 =
              x.fst * left (EuclideanSpace.basisFun (Fin 6) ℝ i) := fun i =>
          (mvfderiv_fst x _).symm.trans (mvfderiv_fst_of_frameImage (hΘ x _))
        have e2 : ∀ i, mvfderiv (𝓡 3) (UnitSphere.coe : UnitSphere ℍ → ℍ) x.2
            (Θ x (EuclideanSpace.basisFun (Fin 6) ℝ i)).2 =
              x.snd * right (EuclideanSpace.basisFun (Fin 6) ℝ i) := fun i =>
          (mvfderiv_snd x _).symm.trans (mvfderiv_snd_of_frameImage (hΘ x _))
        refine (hg₂ x.1 x.2 (Θ x (EuclideanSpace.basisFun (Fin 6) ℝ i)).1
          (Θ x (EuclideanSpace.basisFun (Fin 6) ℝ j)).1
          (Θ x (EuclideanSpace.basisFun (Fin 6) ℝ i)).2
          (Θ x (EuclideanSpace.basisFun (Fin 6) ℝ j)).2).trans ?_
        refine (congrArg₂ (· + ·)
          ((UnitSphere.isIsometricImmersion_coe (n := 3) (V := ℍ)).inner_eq x.1 _ _).symm
          ((UnitSphere.isIsometricImmersion_coe (n := 3) (V := ℍ)).inner_eq x.2 _ _).symm).trans ?_
        rw [e1, e1, e2, e2, Quaternion.inner_mul_left_of_norm_eq_one (norm_fst x),
          Quaternion.inner_mul_left_of_norm_eq_one (norm_snd x), inner_add_inner]
        fin_cases i <;> fin_cases j <;> simp [roundLength]
  have h3 := h1.symm.trans hg₂.riemannianVolume_prod
  rw [← vol_eq_riemannianVolume_of_finrank 𝓘₃₃ SpherePair (n := 6) (by simp),
    ← vol_eq_riemannianVolume (n := 3) (M := UnitSphere ℍ)] at h3
  have h4 : (ENNReal.ofReal √(∏ i, roundLength i) • vol 6 SpherePair).real univ =
      ((vol 3 (UnitSphere ℍ)).prod (vol 3 (UnitSphere ℍ))).real (univ ×ˢ univ) := by
    rw [univ_prod_univ]
    exact congrArg (fun μ : Measure SpherePair => μ.real univ) h3
  have h5 : (vol 3 (UnitSphere ℍ)).real univ = 2 * Real.pi ^ 2 := by
    let _ : MeasurableSpace ℍ := borel ℍ
    have : BorelSpace ℍ := ⟨rfl⟩
    rw [UnitSphere.vol_real_univ ℍ (by norm_num), show 3 + 1 = 2 * 2 from rfl, omega_two_mul]
    norm_num [Nat.factorial]
    ring
  have h6 : √(∏ i, roundLength i) = 81 * √3 / 8 := by
    have h7 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    have h8 : ∏ i, roundLength i = (81 * √3 / 8) ^ 2 := by
      rw [Fin.prod_univ_six, div_pow, mul_pow, h7]
      norm_num [roundLength]
    rw [h8, Real.sqrt_sq (by positivity)]
  have : SFinite (vol 3 (UnitSphere ℍ)) := by
    rw [vol_eq_riemannianVolume]
    infer_instance
  rw [measureReal_ennreal_smul_apply, measureReal_prod_prod, h5, h6,
    ENNReal.toReal_ofReal (by positivity)] at h4
  rw [eq_div_iff (by positivity)]
  linear_combination 8 * h4

/-- **The quotient of the volume of `S³ × S³` by the volume of the unit sphere `S⁶`.** -/
theorem linkRatio_eq : linkRatio 6 SpherePair = 10 * Real.pi / (27 * √3) := by
  have h2 := UnitSphere.vol_real_univ_sphere (m := 6) (by norm_num)
  have h3 : √3 ≠ 0 := by positivity
  rw [linkRatio, vol_real_univ, h2, show 6 + 1 = 7 from rfl, omega_seven]
  push_cast
  field_simp
  norm_num

/-- Bounds for the quotient of the volumes: `10 π / (27 √3) = 0.671777…`. -/
theorem ratio_bounds :
    0.671777 < 10 * Real.pi / (27 * √3) ∧ 10 * Real.pi / (27 * √3) < 0.671778 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have h3 : (1.7320508 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h4 : √3 < (1.7320509 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

/-- **The metric of `S³ × S³` does not have constant curvature `1`**: the volume of a closed
manifold of constant curvature `1` is `vol(S⁶) / k` for a natural number `k`. -/
theorem not_isClosedConstantCurvature : ¬IsClosedConstantCurvature 6 SpherePair := by
  intro h
  obtain ⟨-, -, i1, i2, i3, i4, i5, h⟩ := isClosedConstantCurvature_iff.1 h
  obtain ⟨k, hk, h1⟩ := h.exists_linkRatio_eq (by norm_num)
  obtain ⟨h2, h3⟩ := ratio_bounds
  rw [← linkRatio_eq, h1] at h2 h3
  obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
  · norm_num at h3
  · have h4 : ((k : ℝ))⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hk2)
    norm_num at h2 h4
    linarith

end SpherePair

end
