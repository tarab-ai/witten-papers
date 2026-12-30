/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Construct
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Examples of Riemannian metrics

Each metric is induced by an immersion in a Euclidean space, by
`ContMDiffRiemannianMetric.ofImmersion`. The instances are active after
`open scoped MetricExamples`. This one line switches on all metrics of this file: on spheres, on the
circle, on the torus and on the open subsets of every Euclidean space. (The metric of the paraboloid
is always active, since the type `Paraboloid V` is made for it.)

* The unit sphere of a Euclidean space, of every dimension (`sphereMetric`), and the circle
  (`circleMetric`).
* The flat torus `Circle × Circle` in `ℂ × ℂ` (`torusMetric`).
* The paraboloid `{(x, |x|²)}` over a Euclidean space `V`. The type `Paraboloid V` has the points
  and charts of `V`, but not its distance; so there is no conflict between the distance of `V` and
  the distance of the metric. `inner_paraboloid`: `⟪v, w⟫_x = ⟪v, w⟫ + 4 ⟪x, v⟫ ⟪x, w⟫`.
* An open subset of a Euclidean space, as a manifold of its own (`opensMetric`).
* `riemannianVolume_parabola`: the length element of the parabola is `√(1 + 4 x²) dx`.
-/

open Set Filter Module Bundle MeasureTheory
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace MetricExamples

/-! ### Spheres -/

section sphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1)]

theorem injective_mfderiv_coe_sphere (x : Metric.sphere (0 : V) 1) :
    Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, V) (fun y : Metric.sphere (0 : V) 1 => (y : V)) x) :=
  fun _ _ h => injective_mvfderiv_subtypeVal_sphere x h

variable (V n) in
/-- The metric of the unit sphere, induced by the inclusion. -/
noncomputable def sphereMetric : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n) : Metric.sphere (0 : V) 1 → Type _) :=
  .ofImmersion (fun x : Metric.sphere (0 : V) 1 => (x : V)) contMDiff_coe_sphere
    injective_mfderiv_coe_sphere

/-- The metric `sphereMetric` on the tangent spaces. -/
noncomputable scoped instance sphereRiemannianBundle :
    RiemannianBundle (fun x : Metric.sphere (0 : V) 1 => TangentSpace (𝓡 n) x) :=
  ⟨(sphereMetric V n).toRiemannianMetric⟩

scoped instance isContinuousRiemannianBundle_sphere :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : Metric.sphere (0 : V) 1 => TangentSpace (𝓡 n) x) :=
  (sphereMetric V n).isContinuousRiemannianBundle

end sphere

/-! ### The circle -/

theorem contMDiff_coe_circle : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  contMDiff_coe_sphere

theorem injective_mfderiv_coe_circle (x : Circle) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) x) :=
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  injective_mfderiv_coe_sphere (n := 1) x

/-- The metric of the unit circle in the plane. -/
noncomputable def circleMetric : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
    (TangentSpace (𝓡 1) : Circle → Type _) :=
  .ofImmersion _ contMDiff_coe_circle injective_mfderiv_coe_circle

/-- The metric `circleMetric` on the tangent spaces. -/
noncomputable scoped instance circleRiemannianBundle :
    RiemannianBundle (fun x : Circle => TangentSpace (𝓡 1) x) :=
  ⟨circleMetric.toRiemannianMetric⟩

scoped instance isContinuousRiemannianBundle_circle :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle => TangentSpace (𝓡 1) x) :=
  circleMetric.isContinuousRiemannianBundle

/-! ### The flat torus -/

/-- The torus in `ℂ × ℂ`. -/
noncomputable def torusMap (z : Circle × Circle) : WithLp 2 (ℂ × ℂ) :=
  WithLp.toLp 2 ((z.1 : ℂ), (z.2 : ℂ))

theorem contMDiff_torusMap :
    ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, WithLp 2 (ℂ × ℂ)) ∞ torusMap :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.contDiff.contMDiff).comp
    ((contMDiff_coe_circle.comp contMDiff_fst).prodMk_space
      (contMDiff_coe_circle.comp contMDiff_snd))

theorem injective_mfderiv_torusMap (z : Circle × Circle) :
    Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, WithLp 2 (ℂ × ℂ)) torusMap z) := by
  have hT := (contMDiff_torusMap z).mdifferentiableAt (by simp)
  have hc : ∀ x : Circle, MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) x := fun x =>
    (contMDiff_coe_circle x).mdifferentiableAt (by simp)
  let L : WithLp 2 (ℂ × ℂ) →L[ℝ] ℂ × ℂ := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ
  let p₁ : WithLp 2 (ℂ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ ℂ ∘L L
  let p₂ : WithLp 2 (ℂ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℂ ℂ ∘L L
  -- the two components of the map are the inclusions of the two circles
  have h1 : HasMFDerivAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (p₁ ∘ torusMap) z _ :=
    p₁.hasMFDerivAt.comp z hT.hasMFDerivAt
  have h2 : HasMFDerivAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (p₂ ∘ torusMap) z _ :=
    p₂.hasMFDerivAt.comp z hT.hasMFDerivAt
  have e1 := hasMFDerivAt_unique h1 ((hc z.1).hasMFDerivAt.comp z (hasMFDerivAt_fst z))
  have e2 := hasMFDerivAt_unique h2 ((hc z.2).hasMFDerivAt.comp z (hasMFDerivAt_snd z))
  intro v w h
  exact Prod.ext
    (injective_mfderiv_coe_circle z.1
      ((DFunLike.congr_fun e1 v).symm.trans ((congrArg p₁ h).trans (DFunLike.congr_fun e1 w))))
    (injective_mfderiv_coe_circle z.2
      ((DFunLike.congr_fun e2 v).symm.trans ((congrArg p₂ h).trans (DFunLike.congr_fun e2 w))))

/-- The metric of the flat torus. -/
noncomputable def torusMetric : ContMDiffRiemannianMetric ((𝓡 1).prod (𝓡 1)) ∞
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (TangentSpace ((𝓡 1).prod (𝓡 1)) : Circle × Circle → Type _) :=
  .ofImmersion _ contMDiff_torusMap injective_mfderiv_torusMap

/-- The metric `torusMetric` on the tangent spaces. -/
noncomputable scoped instance torusRiemannianBundle :
    RiemannianBundle (fun x : Circle × Circle => TangentSpace ((𝓡 1).prod (𝓡 1)) x) :=
  ⟨torusMetric.toRiemannianMetric⟩

scoped instance isContinuousRiemannianBundle_torus :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (fun x : Circle × Circle => TangentSpace ((𝓡 1).prod (𝓡 1)) x) :=
  torusMetric.isContinuousRiemannianBundle

/-! ### Open subsets -/

section opens

variable {V : Type*} [NormedAddCommGroup V]

/-- The inclusion of an open subset of a vector space is a smooth chart. -/
theorem isSmoothChart_subtypeVal [NormedSpace ℝ V] (U : TopologicalSpace.Opens V)
    (hU : Nonempty U) : IsSmoothChart 𝓘(ℝ, V) (U.openPartialHomeomorphSubtypeCoe hU) := by
  refine ⟨contMDiff_subtypeVal.contMDiffOn, fun y hy => ?_⟩
  have hy' : y ∈ U := by simpa using hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [← contMDiffAt_subtype_iff (U := U) (x := ⟨y, hy'⟩)]
  exact contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun z =>
    (U.openPartialHomeomorphSubtypeCoe hU).left_inv (by simp))

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The metric of an open subset `U` of a Euclidean space. The type `U` also has the distance of
`V`, which is not the distance of this metric in general. -/
noncomputable def opensMetric (U : TopologicalSpace.Opens V) :
    ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V (TangentSpace 𝓘(ℝ, V) : U → Type _) :=
  .ofImmersion _ contMDiff_subtypeVal fun x =>
    ((isSmoothChart_subtypeVal U ⟨x⟩).mfderivEquiv (x := x) (by simp)).injective

/-- The metric `opensMetric U` on the tangent spaces. -/
noncomputable scoped instance opensRiemannianBundle (U : TopologicalSpace.Opens V) :
    RiemannianBundle (fun x : U => TangentSpace 𝓘(ℝ, V) x) :=
  ⟨(opensMetric U).toRiemannianMetric⟩

scoped instance isContinuousRiemannianBundle_opens (U : TopologicalSpace.Opens V) :
    IsContinuousRiemannianBundle V (fun x : U => TangentSpace 𝓘(ℝ, V) x) :=
  (opensMetric U).isContinuousRiemannianBundle

end opens

/-! ### The paraboloid -/

section paraboloid

variable (V : Type*) [NormedAddCommGroup V]

/-- The manifold of the points `(x, |x|²)`, `x ∈ V`. The type is `V`, with the topology and the
charts of `V`, but without its norm and distance. -/
def Paraboloid := V

variable {V} in
/-- The point `x` of `V` below the point of the paraboloid. -/
def Paraboloid.base (x : Paraboloid V) : V := x

namespace Paraboloid

instance : TopologicalSpace (Paraboloid V) := inferInstanceAs (TopologicalSpace V)
instance : T2Space (Paraboloid V) := inferInstanceAs (T2Space V)
instance : T3Space (Paraboloid V) := inferInstanceAs (T3Space V)
instance : ChartedSpace V (Paraboloid V) := inferInstanceAs (ChartedSpace V V)
instance [MeasurableSpace V] : MeasurableSpace (Paraboloid V) :=
  inferInstanceAs (MeasurableSpace V)
instance [MeasurableSpace V] [BorelSpace V] : BorelSpace (Paraboloid V) :=
  inferInstanceAs (BorelSpace V)
instance [SecondCountableTopology V] : SecondCountableTopology (Paraboloid V) :=
  inferInstanceAs (SecondCountableTopology V)

variable [InnerProductSpace ℝ V]

instance : IsManifold 𝓘(ℝ, V) ∞ (Paraboloid V) := inferInstanceAs (IsManifold 𝓘(ℝ, V) ∞ V)

end Paraboloid

variable [InnerProductSpace ℝ V]

/-- The point `(x, |x|²)`. -/
noncomputable def paraboloidMap (x : Paraboloid V) : WithLp 2 (V × ℝ) :=
  WithLp.toLp 2 (x.base, ‖x.base‖ ^ 2)

theorem contMDiff_paraboloidMap :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, WithLp 2 (V × ℝ)) ∞ (paraboloidMap V) := by
  have h : ContDiff ℝ ∞ fun x : V => WithLp.toLp 2 (x, ‖x‖ ^ 2) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.contDiff.comp
      (contDiff_id.prodMk (contDiff_norm_sq ℝ))
  exact h.contMDiff

/-- The derivative of `x ↦ (x, |x|²)` is `v ↦ (v, 2 ⟪x, v⟫)`. -/
theorem mfderiv_paraboloidMap (x : Paraboloid V) (v : V) :
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, WithLp 2 (V × ℝ)) (paraboloidMap V) x v : WithLp 2 (V × ℝ)) =
      WithLp.toLp 2 (v, 2 * inner ℝ x.base v) := by
  have h1 : HasFDerivAt (fun x : V => WithLp.toLp 2 (x, ‖x‖ ^ 2))
      (((WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm : V × ℝ →L[ℝ] WithLp 2 (V × ℝ)) ∘L
        ((ContinuousLinearMap.id ℝ V).prod (2 • innerSL ℝ x.base))) x.base :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.hasFDerivAt.comp x.base
      ((hasFDerivAt_id x.base).prodMk (hasStrictFDerivAt_norm_sq x.base).hasFDerivAt)
  have h2 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, WithLp 2 (V × ℝ)) (paraboloidMap V) x = _ :=
    h1.hasMFDerivAt.mfderiv
  refine (DFunLike.congr_fun h2 v).trans ?_
  change WithLp.toLp 2 (v, (2 • innerSL ℝ x.base) v) = _
  rw [_root_.smul_apply, innerSL_apply_apply, two_smul, two_mul]

theorem injective_mfderiv_paraboloidMap (x : Paraboloid V) :
    Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, WithLp 2 (V × ℝ)) (paraboloidMap V) x) :=
  fun v w h => congrArg (fun z : WithLp 2 (V × ℝ) => z.fst)
    ((mfderiv_paraboloidMap V x v).symm.trans (h.trans (mfderiv_paraboloidMap V x w)))

variable [FiniteDimensional ℝ V]

/-- The metric of the paraboloid. -/
noncomputable def paraboloidMetric : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
    (TangentSpace 𝓘(ℝ, V) : Paraboloid V → Type _) :=
  .ofImmersion _ (contMDiff_paraboloidMap V) (injective_mfderiv_paraboloidMap V)

/-- The metric `paraboloidMetric V` on the tangent spaces. -/
noncomputable instance paraboloidRiemannianBundle :
    RiemannianBundle (fun x : Paraboloid V => TangentSpace 𝓘(ℝ, V) x) :=
  ⟨(paraboloidMetric V).toRiemannianMetric⟩

instance isContinuousRiemannianBundle_paraboloid :
    IsContinuousRiemannianBundle V (fun x : Paraboloid V => TangentSpace 𝓘(ℝ, V) x) :=
  (paraboloidMetric V).isContinuousRiemannianBundle

variable {V}

/-- **The metric of the paraboloid**: `⟪v, w⟫_x = ⟪v, w⟫ + 4 ⟪x, v⟫ ⟪x, w⟫`. -/
theorem inner_paraboloid (x : Paraboloid V) (v w : V) :
    inner ℝ (E := TangentSpace 𝓘(ℝ, V) x) v w =
      inner ℝ v w + 4 * inner ℝ x.base v * inner ℝ x.base w := by
  have h : inner ℝ (E := TangentSpace 𝓘(ℝ, V) x) v w = inner ℝ
      (WithLp.toLp 2 (v, 2 * inner ℝ x.base v) : WithLp 2 (V × ℝ))
      (WithLp.toLp 2 (w, 2 * inner ℝ x.base w)) :=
    congrArg₂ (fun a b : WithLp 2 (V × ℝ) => (inner ℝ a b : ℝ))
      (mfderiv_paraboloidMap V x v) (mfderiv_paraboloidMap V x w)
  refine h.trans ?_
  change inner ℝ v w + inner ℝ (2 * inner ℝ x.base v) (2 * inner ℝ x.base w) = _
  rw [RCLike.inner_apply, conj_trivial]
  ring

/-- The chart of the paraboloid that forgets the last coordinate. -/
def paraboloidChart : OpenPartialHomeomorph (Paraboloid V) V := OpenPartialHomeomorph.refl V

omit [FiniteDimensional ℝ V] in
theorem isSmoothChart_paraboloidChart : IsSmoothChart 𝓘(ℝ, V) (paraboloidChart (V := V)) :=
  IsSmoothChart.refl

/-- The coefficients of the metric in this chart. -/
theorem metricInChart_paraboloid (y u w : V) :
    metricInChart 𝓘(ℝ, V) paraboloidChart y u w =
      inner ℝ u w + 4 * inner ℝ y u * inner ℝ y w := by
  have h1 : (chartDerivSymm 𝓘(ℝ, V) paraboloidChart y : V →L[ℝ] V) =
      ContinuousLinearMap.id ℝ V := by
    have h : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) ((paraboloidChart (V := V)).symm : V → Paraboloid V) y
        (ContinuousLinearMap.id ℝ V) := (hasFDerivAt_id (𝕜 := ℝ) y).hasMFDerivAt
    exact h.mfderiv
  refine Eq.trans ?_ (inner_paraboloid (paraboloidChart.symm y) u w)
  exact congrArg₂ (fun a b : V => inner ℝ (E := TangentSpace 𝓘(ℝ, V) (paraboloidChart.symm y)) a b)
    (DFunLike.congr_fun h1 u) (DFunLike.congr_fun h1 w)

end paraboloid

/-- **The length element of the parabola** `{(x, x²)}` is `√(1 + 4 x²) dx`. -/
theorem riemannianVolume_parabola : riemannianVolume 𝓘(ℝ, ℝ) (Paraboloid ℝ) =
    (volume.withDensity fun x : ℝ => ENNReal.ofReal (√(1 + 4 * x ^ 2)) : Measure ℝ) := by
  let b := (OrthonormalBasis.singleton (Fin 1) ℝ).toBasis
  have h1 : ∀ y : ℝ, (metricInChart 𝓘(ℝ, ℝ) paraboloidChart y).gramDensity b =
      √(1 + 4 * y ^ 2) := fun y => by
    simp only [ContinuousLinearMap.gramDensity, metricInChart_paraboloid, Matrix.det_unique,
      Matrix.of_apply, b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.singleton_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 1
    ring
  have h2 := riemannianVolume_restrict_source (M := Paraboloid ℝ) isSmoothChart_paraboloidChart
  have h3 : (paraboloidChart (V := ℝ)).source = univ := rfl
  have h4 : b.addHaar = volume := (OrthonormalBasis.singleton (Fin 1) ℝ).addHaar_eq_volume
  rw [h3, Measure.restrict_univ, chartVolume_eq _ b, h4] at h2
  simp only [h1] at h2
  refine h2.trans ?_
  change Measure.map id (Measure.restrict _ univ) = _
  rw [Measure.restrict_univ]
  exact Measure.map_id

end MetricExamples
