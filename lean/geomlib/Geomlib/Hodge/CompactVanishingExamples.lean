/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.CompactVanishing
import Geomlib.Hodge.PoincareDuality
import Geomlib.Manifold.ComplexTorus
import Geomlib.Manifold.HermitianCurve
import Geomlib.Manifold.L2.Comparison
import Geomlib.Manifold.L2.FlatCodiff
import Geomlib.Manifold.Riemannian.Exists
import Geomlib.Manifold.Riemannian.Product
import Mathlib.Analysis.Quaternion

/-!
# Examples: the product of the plane with a torus, and the quaternions

The product `ℂ × T` of the plane with a complex torus `T` is a manifold of dimension 4 that is not
compact. Its cohomology in degree 2 has dimension 1, and its cohomology with compact supports maps
to zero in the cohomology. So the vanishing theorem for harmonic forms in the middle degree applies
to every continuous Riemannian metric on `ℂ × T`.

The quaternions with the Euclidean metric are the simplest hyperkähler manifold: the three
endomorphisms are the multiplications by `i`, `j`, `k`.

## Main results

* `finrank_deRham_prod_complexTorus`: `H²(ℂ × T)` has dimension 1.
* `compactCohomologyMapsToZero_prod_complexTorus`: `H_c(ℂ × T) ⟶ H(ℂ × T)` is zero.
* `prodOrientation`: the orientation of a product of two complex curves.
* `eq_zero_of_mem_harmonic_prod_complexTorus`: the vanishing theorem on `ℂ × T`.
* `isHyperkahler_quaternionForm`: the flat hyperkähler structure on the quaternions.
* `formNorm_quaternionForm`: its three forms have the norm `√2`.
-/

open Set Filter MeasureTheory Module Bundle RiemannSurface
open scoped Manifold Topology ManifoldOrientation Quaternion

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

local notation "𝓘₂" => ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)

namespace CompactVanishingExamples

/-! ### The product of the plane with a torus -/

section Torus

variable (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- **The cohomology of `ℂ × T` in degree 2 has dimension 1.** -/
theorem finrank_deRham_prod_complexTorus :
    finrank ℝ (DeRhamCohomology 𝓘₂ (ℂ × ComplexTorus Λ) ℝ 2 ℝ) = 1 := by
  rw [← (DeRhamCohomology.vectorSpaceProdEquiv 𝓘(ℝ, ℂ) (ComplexTorus Λ) ℝ 2 ℂ ℝ).finrank_eq,
    ← DeRhamCohomology.finrank_eq_finrank ℝ ℝ (complexOrientation (ComplexTorus Λ))
      (show 0 + 2 = _ from Complex.finrank_real_complex.symm), DeRhamCohomology.finrank_zero,
    finrank_self]

omit [IsZLattice ℝ Λ] in
/-- **The cohomology with compact supports of `ℂ × T` maps to zero in the cohomology.** -/
theorem compactCohomologyMapsToZero_prod_complexTorus :
    CompactCohomologyMapsToZero 𝓘₂ (ℂ × ComplexTorus Λ) :=
  compactCohomologyMapsToZero_vectorSpace_prod ℂ

/-- On the torus itself the map is not zero, since the torus is compact. -/
theorem not_compactCohomologyMapsToZero_complexTorus :
    ¬CompactCohomologyMapsToZero 𝓘(ℝ, ℂ) (ComplexTorus Λ) :=
  not_compactCohomologyMapsToZero

end Torus

/-- The derivative of a chart of a complex manifold of dimension 1 has positive determinant. -/
private theorem exists_mfderivEquiv_chartAt_eq {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] (x : M) {y : M} (hy : y ∈ (chartAt ℂ x).source) : ∃ A : ℂ ≃ₗ[ℝ] ℂ,
      (∀ v : ℂ, A v = (isSmoothChart_chartAt x).mfderivEquiv hy v) ∧
        0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) := by
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ x) y :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hy).mdifferentiableAt
      one_ne_zero
  let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ x) y
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x) y (L.restrictScalars ℝ : ℂ →L[ℝ] ℂ) :=
    HasMFDerivAt.restrictScalars_real h1.hasMFDerivAt
  let A : ℂ ≃ₗ[ℝ] ℂ := ((isSmoothChart_chartAt x).mfderivEquiv hy).toLinearEquiv
  have h3 (v : ℂ) : A v = L 1 * v := by
    have h4 : A v = L v := congrArg (fun A : ℂ →L[ℝ] ℂ => A v) h2.mfderiv
    rw [h4]
    conv_lhs => rw [← mul_one v, ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
  exact ⟨A, fun _ => rfl,
    (Orientation.map_eq_iff_det_pos _ A (Fintype.card_fin _)).1 (map_orientationC h3)⟩

/-- The orientation of `ℂ × ℂ` in which the basis `(1, 0), (i, 0), (0, 1), (0, i)` is positive. -/
noncomputable def orientationCProd : Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ))) :=
  ((Complex.basisOneI.prod Complex.basisOneI).reindex
    (finSumFinEquiv.trans (finCongr (by simp)))).orientation

/-- **The orientation of a product of two complex manifolds of dimension 1.** All tangent spaces are
`ℂ × ℂ`, with the orientation `orientationCProd`. -/
noncomputable def prodOrientation (M N : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) 1 N] :
    ManifoldOrientation 𝓘₂ (M × N) where
  toFun _ := orientationCProd
  isOrientationOn := by
    refine .of_charts isOpen_univ fun x _ => ⟨(chartAt ℂ x.1).prod (chartAt ℂ x.2),
      (isSmoothChart_chartAt x.1).prod (isSmoothChart_chartAt x.2), orientationCProd,
      eventually_of_mem (((chartAt ℂ x.1).prod (chartAt ℂ x.2)).open_source.mem_nhds
        ⟨mem_chart_source ℂ x.1, mem_chart_source ℂ x.2⟩) fun y hy => ⟨hy, ?_⟩⟩
    let A : (ℂ × ℂ) ≃ₗ[ℝ] ℂ × ℂ := (((isSmoothChart_chartAt x.1).prod
      (isSmoothChart_chartAt x.2)).mfderivEquiv hy).toLinearEquiv
    refine (Orientation.map_eq_iff_det_pos _ A (Fintype.card_fin _)).2 ?_
    obtain ⟨A₁, h1, h2⟩ := exists_mfderivEquiv_chartAt_eq x.1 hy.1
    obtain ⟨A₂, h3, h4⟩ := exists_mfderivEquiv_chartAt_eq x.2 hy.2
    have h5 : (A : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = LinearMap.prodMap (A₁ : ℂ →ₗ[ℝ] ℂ) (A₂ : ℂ →ₗ[ℝ] ℂ) :=
      LinearMap.ext fun v => (IsSmoothChart.mfderivEquiv_prod _ _ hy v).trans
        (Prod.ext (h1 v.1).symm (h3 v.2).symm)
    rw [h5, LinearMap.det_prodMap]
    exact mul_pos h2 h4

section Vanishing

variable (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  [MeasurableSpace (ComplexTorus Λ)] [BorelSpace (ComplexTorus Λ)]
  [RiemannianBundle fun z : ℂ × ComplexTorus Λ => TangentSpace 𝓘₂ z]
  [IsContinuousRiemannianBundle (ℂ × ℂ) fun z : ℂ × ComplexTorus Λ => TangentSpace 𝓘₂ z]

instance : SecondCountableTopology (ComplexTorus Λ) :=
  ChartedSpace.secondCountable_of_sigmaCompact ℂ (ComplexTorus Λ)

/-- **Vanishing on `ℂ × T`**, for every continuous metric; such metrics exist by
`exists_riemannianMetric_isContDiffMetric`. Let `u` be a harmonic form of degree 2 in `L²` that is a
limit of closed forms with compact support. If `*u` is exact outside a compact set, then `u = 0`. -/
theorem eq_zero_of_mem_harmonic_prod_complexTorus
    {u : LpForm 𝓘₂ ℂ 2 2 (riemannianVolume 𝓘₂ (ℂ × ComplexTorus Λ))}
    (hu : u ∈ LpForm.harmonic 𝓘₂ ℂ (riemannianVolume 𝓘₂ (ℂ × ComplexTorus Λ)) univ ℂ 2)
    (hu' : u ∈ (LpForm.compactlySupportedIn 𝓘₂ ℂ 2 2
        (riemannianVolume 𝓘₂ (ℂ × ComplexTorus Λ)) univ ℂ ⊓
      (LpForm.extDeriv 𝓘₂ ℂ 2 2
        (riemannianVolume 𝓘₂ (ℂ × ComplexTorus Λ)) univ ℂ).ker).topologicalClosure)
    {K : Set (ℂ × ComplexTorus Λ)} (hK : IsCompact K)
    (h : (LpForm.hodgeStar ℂ (prodOrientation ℂ (ComplexTorus Λ)).isOrientationOn (by simp)
      (show 2 + 2 = finrank ℝ (ℂ × ℂ) by simp) u :
        ∀ z : ℂ × ComplexTorus Λ, TangentSpace 𝓘₂ z [⋀^Fin 2]→L[ℝ] ℂ) ∈
      LpForm.locExact 𝓘₂ ℂ (riemannianVolume 𝓘₂ (ℂ × ComplexTorus Λ)) ℂ
        hK.isClosed.isOpen_compl 2) : u = 0 :=
  LpForm.eq_zero_of_toDeRhamCohomologyOn_eq_zero _
    (compactCohomologyMapsToZero_prod_complexTorus Λ 2) _ hu hu' hK h

end Vanishing

/-! ### The quaternions -/

section Quaternion

/-- The 2-form `⟪a u, v⟫` on the quaternions, for a quaternion `a` with real part zero. -/
noncomputable def quaternionForm (a : ℍ) (ha : a.re = 0) : ℍ [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := inner ℝ (a * v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i <;> simp [mul_add, inner_add_left, inner_add_right]
  map_update_smul' v i c x := by
    fin_cases i <;> simp [inner_smul_left, inner_smul_right]
  cont := by fun_prop
  map_eq_zero_of_eq' v i j h hij := by
    have h1 : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
    rw [← h1, Quaternion.inner_def]
    simp [ha]
    ring

variable (a : ℍ) (ha : a.re = 0)

theorem quaternionForm_apply (u v : ℍ) : quaternionForm a ha ![u, v] = inner ℝ (a * u) v := rfl

/-- The relations between `i`, `j` and `k`. -/
private theorem quaternion_relations :
    (⟨0, 1, 0, 0⟩ * ⟨0, 1, 0, 0⟩ : ℍ) = -1 ∧ (⟨0, 0, 1, 0⟩ * ⟨0, 0, 1, 0⟩ : ℍ) = -1 ∧
      (⟨0, 0, 0, 1⟩ * ⟨0, 0, 0, 1⟩ : ℍ) = -1 ∧
        (⟨0, 1, 0, 0⟩ * ⟨0, 0, 1, 0⟩ : ℍ) = ⟨0, 0, 0, 1⟩ ∧
          (⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ : ℍ) = -⟨0, 0, 0, 1⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- **The flat hyperkähler structure on the quaternions**: the three endomorphisms are the
multiplications by `i`, `j`, `k` from the left. -/
theorem isHyperkahler_quaternionForm : IsHyperkahler (I := 𝓘(ℝ, ℍ)) (M := ℍ)
    (fun _ => quaternionForm ⟨0, 1, 0, 0⟩ rfl) (fun _ => quaternionForm ⟨0, 0, 1, 0⟩ rfl)
      fun _ => quaternionForm ⟨0, 0, 0, 1⟩ rfl where
  contMDiff := by
    have h (α : ℍ [⋀^Fin 2]→L[ℝ] ℝ) : ContMDiffFormOn 𝓘(ℝ, ℍ) ∞ (fun _ : ℍ => α) univ :=
      (contMDiffFormOn_iff_contDiffOn isOpen_univ le_rfl).2 contDiffOn_const
    exact ⟨h _, h _, h _⟩
  closed := by
    have h (α : ℍ [⋀^Fin 2]→L[ℝ] ℝ) : mextDeriv 𝓘(ℝ, ℍ) (fun _ : ℍ => α) = 0 := by
      rw [mextDeriv_eq_extDeriv]
      funext x
      ext v
      simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      rfl
    exact ⟨h _, h _, h _⟩
  quaternions x := by
    refine ⟨LinearMap.mulLeft ℝ (⟨0, 1, 0, 0⟩ : ℍ), LinearMap.mulLeft ℝ (⟨0, 0, 1, 0⟩ : ℍ),
      LinearMap.mulLeft ℝ (⟨0, 0, 0, 1⟩ : ℍ), fun u v => ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact LinearMap.ext fun u : ℍ => (mul_assoc _ _ u).symm.trans
        ((congrArg (· * u) quaternion_relations.1).trans (neg_one_mul u))
    · exact LinearMap.ext fun u : ℍ => (mul_assoc _ _ u).symm.trans
        ((congrArg (· * u) quaternion_relations.2.1).trans (neg_one_mul u))
    · exact LinearMap.ext fun u : ℍ => (mul_assoc _ _ u).symm.trans
        ((congrArg (· * u) quaternion_relations.2.2.1).trans (neg_one_mul u))
    · exact LinearMap.ext fun u : ℍ => (mul_assoc _ _ u).symm.trans
        (congrArg (· * u) quaternion_relations.2.2.2.1)
    · exact LinearMap.ext fun u : ℍ => (mul_assoc _ _ u).symm.trans
        ((congrArg (· * u) quaternion_relations.2.2.2.2).trans (neg_mul _ u))

/-- The three forms have the norm `√2` at every point. -/
theorem formNorm_quaternionForm (x : ℍ) :
    formNorm (V := TangentSpace 𝓘(ℝ, ℍ) x) (quaternionForm ⟨0, 1, 0, 0⟩ rfl) = √2 ∧
      formNorm (V := TangentSpace 𝓘(ℝ, ℍ) x) (quaternionForm ⟨0, 0, 1, 0⟩ rfl) = √2 ∧
        formNorm (V := TangentSpace 𝓘(ℝ, ℍ) x) (quaternionForm ⟨0, 0, 0, 1⟩ rfl) = √2 := by
  have h0 {r : ℝ} (hr : 0 ≤ r) (h : r ^ 2 = finrank ℝ ℍ / 2) : r = √2 := by
    rw [Quaternion.finrank_eq_four] at h
    refine ((Real.sqrt_eq_iff_eq_sq two_pos.le hr).2 (h.trans ?_).symm).symm
    norm_num
  have h := isHyperkahler_quaternionForm.formNorm_sq x
  exact ⟨h0 (formNorm_nonneg _) h.1, h0 (formNorm_nonneg _) h.2.1, h0 (formNorm_nonneg _) h.2.2⟩

end Quaternion

end CompactVanishingExamples
