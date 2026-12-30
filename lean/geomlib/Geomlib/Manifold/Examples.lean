/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.Examples
import Geomlib.Manifold.Complete.MetricExamples
import Geomlib.Manifold.L2.HodgeDecomposition
import Geomlib.Manifold.L2.Pullback
import Geomlib.Manifold.Riemannian.Exists
import Geomlib.Manifold.Star.CodiffChart
import Geomlib.Manifold.Star.Euclidean
import Geomlib.Manifold.Star.Sphere

/-!
# Uses of the theorems on manifolds

Theorems of `Geomlib.Manifold` that the library itself does not use are applied here to a sphere,
the circle, the torus, the line or a Euclidean space, the cases for which they were written. In each
example all hypotheses on the manifold, its metric and its measure are proved, so they do not
contradict each other. The theorems with signs are tested with forms computed by hand in
`Geomlib.Manifold.Star.SignExamples` and `Geomlib.Manifold.Star.HyperbolicPlane`, the Hodge
decomposition for closed ranges in `Geomlib.Manifold.L2.Ball`.
-/

open Set Filter Module Bundle MeasureTheory
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ManifoldOrientation MetricExamples

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Spheres -/

section sphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}
  [Fact (finrank ℝ V = d + 1)] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The metric of the sphere is smooth. -/
theorem MetricExamples.isContDiffMetric_sphere :
    IsContDiffMetric (𝓡 d) (Metric.sphere (0 : V) 1) ∞ :=
  isContDiffMetric_of_isContMDiffRiemannianBundle le_rfl

/-- `mextDeriv_mpullbackForm`: restriction of a form to the sphere commutes with `d`. -/
example {n : ℕ} {ω : V → V [⋀^Fin n]→L[ℝ] F} (hω : ContDiff ℝ 1 ω) (x : Metric.sphere (0 : V) 1) :
    mextDeriv (𝓡 d) (mpullbackForm (𝓡 d) 𝓘(ℝ, V) (fun y : Metric.sphere (0 : V) 1 => (y : V)) ω) x =
      mpullbackForm (𝓡 d) 𝓘(ℝ, V) (fun y : Metric.sphere (0 : V) 1 => (y : V)) (extDeriv ω) x := by
  refine (mextDeriv_mpullbackForm ?_ (contMDiff_coe_sphere (m := 2) x)).trans
    (congrArg (fun η => mpullbackForm (𝓡 d) 𝓘(ℝ, V) _ η x) (mextDeriv_eq_extDeriv ω))
  have h : ContMDiffFormOn 𝓘(ℝ, V) 1 ω univ :=
    (contMDiffFormOn_iff_contDiffOn (z := ω) (k := 1) isOpen_univ (by simp)).2 hω.contDiffOn
  exact h.mdifferentiableFormAt isOpen_univ one_ne_zero (mem_univ _)

/-- `metricInChart_of_immersion`: the metric of the sphere in a chart is `⟨∂_u f, ∂_w f⟩`, where `f`
is the inverse of the chart, a map to `V`. -/
example (x : Metric.sphere (0 : V) 1) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ (interiorChartAt (𝓡 d) x).target) (u w : EuclideanSpace ℝ (Fin d)) :
    let f := (fun z : Metric.sphere (0 : V) 1 => (z : V)) ∘ (interiorChartAt (𝓡 d) x).symm
    metricInChart (𝓡 d) (interiorChartAt (𝓡 d) x) y u w =
      inner ℝ (fderiv ℝ f y u) (fderiv ℝ f y w) :=
  metricInChart_of_immersion (isSmoothChart_interiorChartAt x) hy
    ((contMDiff_coe_sphere (n := d) (m := 1)).mdifferentiable one_ne_zero _) (fun _ _ => rfl) u w

/-- `IsOrientationOn.of_locally`. -/
example [FiniteDimensional ℝ V] (o : Orientation ℝ V (Fin (d + 1))) :
    IsOrientationOn (𝓡 d) (MetricExamples.sphereOrientation (n := d) o).toFun univ :=
  .of_locally isOpen_univ fun _ _ =>
    ⟨univ, mem_univ _, (MetricExamples.sphereOrientation o).isOrientationOn⟩

/-- `formOrientation_riemannianVolumeForm`. -/
example [FiniteDimensional ℝ V] (o : Orientation ℝ V (Fin (d + 1))) :
    formOrientation (riemannianVolumeForm (MetricExamples.sphereOrientation (n := d) o).toFun) =
      (MetricExamples.sphereOrientation (n := d) o).toFun :=
  funext (formOrientation_riemannianVolumeForm _)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ V] [MeasurableSpace (Metric.sphere (0 : V) 1)]
  [BorelSpace (Metric.sphere (0 : V) 1)] {n : ℕ}
  {ω : ∀ x : Metric.sphere (0 : V) 1, TangentSpace (𝓡 d) x [⋀^Fin (n + 1)]→L[ℝ] F}

/-- `ContMDiffFormOn.exists_mhasWeakCodiff`: a smooth form on the sphere has a smooth
codifferential. -/
example (hω : ContMDiffFormOn (𝓡 d) ∞ ω univ) :
    ∃ ζ, ContMDiffFormOn (𝓡 d) ∞ ζ univ ∧
      MHasWeakCodiff (𝓡 d) univ (riemannianVolume (𝓡 d) (Metric.sphere (0 : V) 1)) ω ζ :=
  hω.exists_mhasWeakCodiff isOpen_univ MetricExamples.isContDiffMetric_sphere (by simp) le_rfl

/-- `ContMDiffFormOn.formInLinearChart_mcodiff`: the codifferential in a chart of the sphere. -/
example (hω : ContMDiffFormOn (𝓡 d) 1 ω univ) (x : Metric.sphere (0 : V) 1) :
    let e := interiorChartAt (𝓡 d) x
    let A := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))
    formInLinearChart (𝓡 d) e A (mcodiff (𝓡 d) ω) (e x) =
      (chartDensity (𝓡 d) e (e x))⁻¹ • formGramInv (𝓡 d) F n e A (e x)
        (flatCodiff (weightedFormInChart (𝓡 d) e A ω) (e x)) :=
  hω.formInLinearChart_mcodiff isOpen_univ (MetricExamples.isContDiffMetric_sphere.of_le (by simp))
    (isSmoothChart_interiorChartAt x)
    (mem_chartSet_of_mem (mem_interiorChartAt_source x) (mem_univ x))

/-- `IsTestForm.integral_formStar_mextDeriv`. -/
example (o : Orientation ℝ V (Fin (d + 1)))
    {α : ∀ x : Metric.sphere (0 : V) 1, TangentSpace (𝓡 d) x [⋀^Fin n]→L[ℝ] F}
    (hα : ContMDiffFormOn (𝓡 d) ∞ α univ) (h : 0 + (n + 1) = finrank ℝ (EuclideanSpace ℝ (Fin d))) :
    ∫ x, formStar (MetricExamples.sphereOrientation (n := d) o).toFun h (mextDeriv (𝓡 d) α) x 0
      ∂riemannianVolume (𝓡 d) (Metric.sphere (0 : V) 1) = 0 :=
  IsTestForm.integral_formStar_mextDeriv (MetricExamples.sphereOrientation o).isOrientationOn h
    ⟨hα, isCompact_univ.of_isClosed_subset (isClosed_formSupport _) (subset_univ _), subset_univ _⟩

/-- `ContMDiff.integral_mul_mcodiff_mextDeriv`: for an eigenfunction `u` of the Laplacian on a
sphere, `δdu = l u`, Green's formula is `l ∫ u² = ∫ |du|²`. -/
example {u : Metric.sphere (0 : V) 1 → ℝ} (hu : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) 2 u) {l : ℝ}
    (h : ∀ x, mcodiff (𝓡 d) (mextDeriv (𝓡 d) (mzeroForm (𝓡 d) u)) x 0 = l * u x) :
    l * ∫ x, u x ^ 2 ∂riemannianVolume (𝓡 d) (Metric.sphere (0 : V) 1) =
      ∫ x, ‖mvfderiv (𝓡 d) u x‖ ^ 2 ∂riemannianVolume (𝓡 d) (Metric.sphere (0 : V) 1) := by
  rw [← hu.integral_mul_mcodiff_mextDeriv (MetricExamples.isContDiffMetric_sphere.of_le (by simp)),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [h x]
  ring

/-- `LpForm.hodgeStar_mem_graph_adjointCompSelf_extDeriv_iff_of_hasSmallCutoffs`: on a sphere of
dimension `n + 1` the star operator maps the Laplacian `dδ` on the forms of the highest degree to
the Laplacian `δd` on functions. -/
example [Fact (finrank ℝ V = n + 1 + 1)] (o : Orientation ℝ V (Fin (n + 1 + 1)))
    {u z : LpForm (𝓡 (n + 1)) ℝ (n + 1) 2
      (riemannianVolume (𝓡 (n + 1)) (Metric.sphere (0 : V) 1))} :
    let S := LpForm.hodgeStar (F := ℝ) (p := 2) (k := n + 1) (l := 0) ℝ
      (MetricExamples.sphereOrientation (n := n + 1) o).isOrientationOn
      (show riemannianVolume (𝓡 (n + 1)) (Metric.sphere (0 : V) 1) univᶜ = 0 by simp) (by simp)
    (S u, S z) ∈ (LpForm.extDeriv (𝓡 (n + 1)) ℝ 0 2 (riemannianVolume (𝓡 (n + 1))
        (Metric.sphere (0 : V) 1)) univ ℝ).adjointCompSelf.graph ↔
      (u, z) ∈ (LpForm.codiff (𝓡 (n + 1)) ℝ n (riemannianVolume (𝓡 (n + 1))
        (Metric.sphere (0 : V) 1)) univ ℝ).adjointCompSelf.graph :=
  LpForm.hodgeStar_mem_graph_adjointCompSelf_extDeriv_iff_of_hasSmallCutoffs
    hasSmallCutoffs_of_compactSpace _ _

end sphere

/-! ### The torus and the circle -/

/-- `IsSmoothChart.prod`: the product of two charts of the circle is a chart of the torus. -/
example (z w : Circle) : IsSmoothChart ((𝓡 1).prod (𝓡 1))
    ((interiorChartAt (𝓡 1) z).prod (interiorChartAt (𝓡 1) w)) :=
  (isSmoothChart_interiorChartAt z).prod (isSmoothChart_interiorChartAt w)

section circle

/-- `LpForm.ker_hodgeLaplacian`: harmonic forms of degree `1` in `L²` on the circle. -/
example : let μ := riemannianVolume (𝓡 1) Circle
    (LinearPMap.hodgeLaplacian (LpForm.extDeriv (𝓡 1) ℂ 0 2 μ univ ℂ)
      (LpForm.extDeriv (𝓡 1) ℂ 1 2 μ univ ℂ)).ker =
    (LpForm.extDeriv (𝓡 1) ℂ 1 2 μ univ ℂ).ker ⊓ (LpForm.codiff (𝓡 1) ℂ 0 μ univ ℂ).ker :=
  LpForm.ker_hodgeLaplacian isLocallyHaarOn_riemannianVolume

/-- `LpForm.exists_harmonic_add_add`: the weak Hodge decomposition on the circle. -/
example (u : LpForm (𝓡 1) ℂ 1 2 (riemannianVolume (𝓡 1) Circle)) :=
  LpForm.exists_harmonic_add_add (𝕜 := ℂ) isLocallyHaarOn_riemannianVolume u

/-- `LpForm.ofMeasureLE_mem_graph_extDeriv`: restriction to an open subset of the circle. -/
example {U : Set Circle} (hU : IsOpen U)
    {u : LpForm (𝓡 1) ℂ 0 2 (riemannianVolume (𝓡 1) Circle)}
    {v : LpForm (𝓡 1) ℂ 1 2 (riemannianVolume (𝓡 1) Circle)}
    (h : (u, v) ∈ (LpForm.extDeriv (𝓡 1) ℂ 0 2 (riemannianVolume (𝓡 1) Circle) univ ℂ).graph) :
    (LpForm.ofMeasureLE ℂ Measure.restrict_le_self u,
        LpForm.ofMeasureLE ℂ Measure.restrict_le_self v) ∈
      (LpForm.extDeriv (𝓡 1) ℂ 0 2 ((riemannianVolume (𝓡 1) Circle).restrict U) U ℂ).graph :=
  LpForm.ofMeasureLE_mem_graph_extDeriv isLocallyHaarOn_riemannianVolume hU (subset_univ _) h

end circle

/-- The cylinder has a smooth Riemannian metric, by the theorem for all manifolds that are countable
unions of compact sets. It is not compact, so it is no example for metrics by embeddings of compact
manifolds. -/
example : ∃ g : RiemannianMetric (fun x : Circle × ℝ => TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℝ)) x),
    letI : RiemannianBundle (fun x : Circle × ℝ => TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℝ)) x) := ⟨g⟩
    IsContDiffMetric ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) ∞ ∧ IsContinuousRiemannianBundle
      (EuclideanSpace ℝ (Fin 1) × ℝ) fun x : Circle × ℝ => TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℝ)) x :=
  exists_riemannianMetric_isContDiffMetric _ _

/-! ### Euclidean spaces -/

section euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `isContDiffMetric_of_charts`: one chart is enough. -/
example [FiniteDimensional ℝ V] : IsContDiffMetric 𝓘(ℝ, V) V ∞ :=
  isContDiffMetric_of_charts le_rfl fun x => ⟨_, IsSmoothChart.refl, mem_univ x, by
    have h : metricInChart 𝓘(ℝ, V) (OpenPartialHomeomorph.refl V) = fun _ => innerSL ℝ := by
      funext y
      ext u w
      exact metricInChart_refl y u w
    rw [h]
    exact contDiffAt_const⟩

/-- `IsContDiffMetric.isContinuousRiemannianBundle`. -/
example [FiniteDimensional ℝ V] :
    IsContinuousRiemannianBundle V fun x : V => TangentSpace 𝓘(ℝ, V) x :=
  (isContDiffMetric_euclidean le_rfl).isContinuousRiemannianBundle

/-- `IsSmoothChart.compDiffeomorph`: a linear isomorphism is a chart. -/
example (A : V ≃L[ℝ] V) : IsSmoothChart 𝓘(ℝ, V)
    (A.toDiffeomorph.toHomeomorph.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.refl V)) :=
  IsSmoothChart.refl.compDiffeomorph A.toDiffeomorph

/-- `norm_mvfderiv_dist_le`. -/
example (x₀ x : V) : ‖mvfderiv 𝓘(ℝ, V) (fun y => dist y x₀) x‖ ≤ 1 := norm_mvfderiv_dist_le x₀ x

/-- A linear isometry of `V` preserves the metric of the manifold `V`. -/
private theorem norm_mfderiv_linearIsometryEquiv (A : V ≃ₗᵢ[ℝ] V) (x : V)
    (v : TangentSpace 𝓘(ℝ, V) x) :
    ‖mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) A.toContinuousLinearEquiv.toDiffeomorph x v‖ = ‖v‖ := by
  have h : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) A.toContinuousLinearEquiv.toDiffeomorph x =
      A.toContinuousLinearEquiv.toContinuousLinearMap :=
    A.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt.mfderiv
  have h1 : inner ℝ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) A.toContinuousLinearEquiv.toDiffeomorph x v)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) A.toContinuousLinearEquiv.toDiffeomorph x v) = inner ℝ v v := by
    rw [h]
    exact A.inner_map_map v v
  exact (norm_eq_sqrt_real_inner _).trans
    ((congrArg Real.sqrt h1).trans (norm_eq_sqrt_real_inner v).symm)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- `IsLocallyHaarOn.ae_mdifferentiableAt`: the norm is differentiable almost everywhere. -/
example : ∀ᵐ x : V, x ∈ univ → MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (fun x : V => ‖x‖) x :=
  (isLocallyHaarOn_univ_of_isAddHaar volume).ae_mdifferentiableAt isOpen_univ
    ((mlocallyLipschitzOn_iff isOpen_univ).2
      lipschitzWith_one_norm.locallyLipschitz.locallyLipschitzOn)

/-- `LpForm.hasCore_testForms`: the test forms are a core of `d` on a Euclidean space. -/
example (n : ℕ) : (LpForm.extDeriv 𝓘(ℝ, V) ℂ n 2 (volume : Measure V) univ ℂ).HasCore
    (LpForm.testForms 𝓘(ℝ, V) ℂ n 2 volume univ ℂ) :=
  LpForm.hasCore_testForms (isLocallyHaarOn_univ_of_isAddHaar volume)

/-- `LpForm.mem_graph_codiff_iff`: on a Euclidean space `δ` as an adjoint is the weak `δ`. -/
example {n : ℕ} {v : LpForm 𝓘(ℝ, V) ℂ (n + 1) 2 volume} {w : LpForm 𝓘(ℝ, V) ℂ n 2 volume} :
    (v, w) ∈ (LpForm.codiff 𝓘(ℝ, V) ℂ n (volume : Measure V) univ ℂ).graph ↔
      MHasWeakCodiff 𝓘(ℝ, V) univ volume v.rep w.rep :=
  LpForm.mem_graph_codiff_iff (isLocallyHaarOn_univ_of_isAddHaar volume)

/-- `formInner_mpullbackForm`, `LpForm.mem_graph_extDeriv_pullback_iff`: the pullback under a linear
isometry of `V` is an isometry and commutes with `d`. -/
example (A : V ≃ₗᵢ[ℝ] V) {n : ℕ} {u : LpForm 𝓘(ℝ, V) ℂ n 2 (volume : Measure V)}
    {v : LpForm 𝓘(ℝ, V) ℂ (n + 1) 2 volume} :
    let f := A.toContinuousLinearEquiv.toDiffeomorph
    let hf := norm_mfderiv_linearIsometryEquiv A
    (LpForm.pullback ℂ f hf A.measurePreserving.map_eq u,
        LpForm.pullback ℂ f hf A.measurePreserving.map_eq v) ∈
        (LpForm.extDeriv 𝓘(ℝ, V) ℂ n 2 volume (f ⁻¹' univ) ℂ).graph ↔
      (u, v) ∈ (LpForm.extDeriv 𝓘(ℝ, V) ℂ n 2 volume univ ℂ).graph :=
  LpForm.mem_graph_extDeriv_pullback_iff (isLocallyHaarOn_univ_of_isAddHaar volume)
    (isLocallyHaarOn_univ_of_isAddHaar volume) _ _

example (A : V ≃ₗᵢ[ℝ] V) {n : ℕ} (ω η : ∀ x : V, TangentSpace 𝓘(ℝ, V) x [⋀^Fin n]→L[ℝ] F)
    (x : V) :
    let f := A.toContinuousLinearEquiv.toDiffeomorph
    formInner ℝ (mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) f ω x) (mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) f η x) =
      formInner ℝ (ω (f x)) (η (f x)) :=
  formInner_mpullbackForm (norm_mfderiv_linearIsometryEquiv A) x

/-- `MHasWeakFDeriv.of_mlocallyLipschitzOn`, `MHasWeakFDeriv.lipschitz_smul`: weak derivatives of
the norm and of its square. -/
example : MHasWeakFDeriv 𝓘(ℝ, V) univ (fun x : V => ‖x‖ • ‖x‖) fun x =>
    (mvfderiv 𝓘(ℝ, V) (fun x : V => ‖x‖) x).smulRight ‖x‖ +
      ‖x‖ • mvfderiv 𝓘(ℝ, V) (fun x : V => ‖x‖) x := by
  have h := (mlocallyLipschitzOn_iff isOpen_univ).2
    (lipschitzWith_one_norm (E := V)).locallyLipschitz.locallyLipschitzOn
  exact (MHasWeakFDeriv.of_mlocallyLipschitzOn isOpen_univ h).lipschitz_smul h

/-- `MHasWeakFDeriv.unique_ae`, `MHasWeakFDeriv.of_contMDiffOn`: a weak derivative of a function of
class `C^1` is its derivative almost everywhere. -/
example {u : V → F} (hu : ContDiff ℝ 1 u) {u' : V → V →L[ℝ] F}
    (h : MHasWeakFDeriv 𝓘(ℝ, V) univ u u') :
    ∀ᵐ x : V, x ∈ univ → u' x = mvfderiv 𝓘(ℝ, V) u x :=
  h.unique_ae (.of_contMDiffOn isOpen_univ hu.contMDiff.contMDiffOn)
    (isLocallyHaarOn_univ_of_isAddHaar volume)

end euclidean

/-! ### The line -/

namespace FormExamples

/-- `MHasWeakCodiff.eqOn_mcodiff`: on the line `δ(u dx) = -u'`. -/
example {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℝ) :
    mcodiff 𝓘(ℝ, ℝ) (fun x => u x • dt) x = const ℝ (-deriv u x) := by
  refine (MHasWeakCodiff.eqOn_mcodiff (I := 𝓘(ℝ, ℝ)) (M := ℝ) (F := ℝ) (U := univ)
    (ω := fun x => u x • dt) (ζ := fun x => const ℝ (-deriv u x)) ?_ ?_ ?_
    (isContDiffMetric_euclidean (by simp)) x (mem_univ x)).symm
  · rw [riemannianVolume_eq_volume]
    exact weakCodiff_smul_dt hu
  · exact (contMDiffFormOn_iff_contDiffOn isOpen_univ (by simp)).2
      (hu.smul contDiff_const).contDiffOn
  · have h : (fun x => const ℝ (-deriv u x)) = fun x => (-deriv u x) • const ℝ 1 := by
      simp only [smul_const, mul_one]
    rw [contMDiffFormOn_iff_contDiffOn isOpen_univ (by simp), h]
    exact ((contDiff_zero.2 (hu.continuous_deriv le_rfl)).neg.smul contDiff_const).contDiffOn

/-- `LpForm.oneWedge_mvfderiv_mem_graph_extDeriv`: `d(dχ ∧ ω) = -dχ ∧ dω` on the line, where `χ` is
the sine. The function `χ` has a bounded derivative, and it need not have compact support. -/
example {n : ℕ} {ω : ℝ → ℝ [⋀^Fin n]→L[ℝ] ℝ} {η : ℝ → ℝ [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (h : MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ ω η) (hω : MemLpForm 𝓘(ℝ, ℝ) ω 2 volume)
    (hη : MemLpForm 𝓘(ℝ, ℝ) η 2 volume) :
    let α := fun x : ℝ => oneWedge (mvfderiv 𝓘(ℝ, ℝ) Real.sin x) (ω x)
    let β := fun x : ℝ => -oneWedge (mvfderiv 𝓘(ℝ, ℝ) Real.sin x) (η x)
    ∃ (hα : MemLpForm 𝓘(ℝ, ℝ) α 2 volume) (hβ : MemLpForm 𝓘(ℝ, ℝ) β 2 volume),
      (hα.toLp, hβ.toLp) ∈ (LpForm.extDeriv 𝓘(ℝ, ℝ) ℝ (n + 1) 2 volume univ ℝ).graph :=
  have hB : ∀ᵐ x : ℝ, ‖mvfderiv 𝓘(ℝ, ℝ) Real.sin x‖ ≤ 1 :=
    Eventually.of_forall Real.lipschitzWith_sin.norm_mvfderiv_le
  ⟨_, _, LpForm.oneWedge_mvfderiv_mem_graph_extDeriv (𝕜 := ℝ)
    (isLocallyHaarOn_univ_of_isAddHaar volume)
    (.of_contMDiffOn isOpen_univ Real.contDiff_sin.contMDiff.contMDiffOn) hB h hω hη⟩

/-- `bijective_fderiv_of_forall_dist_le`. -/
example (x : ℝ) : Function.Bijective (fderiv ℝ (fun x : ℝ => 2 * x) x) :=
  bijective_fderiv_of_forall_dist_le (U := univ) (K := 1) rfl isOpen_univ
    (fun x _ y _ => by
      rw [one_mul, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_two]
      linarith [abs_nonneg (x - y)]) (mem_univ x) (by fun_prop)

/-- `LpForm.existsUnique_forall_ae_eq`, `LpForm.mhasWeakExtDeriv_of_forall`: forms on `x < 1` and on
`x > 0` that agree on the intersection give a form on the line; if both have a weak derivative, so
has this form. -/
example (u : (b : Bool) → LpForm 𝓘(ℝ, ℝ) ℝ 0 2 (volume.restrict (cond b (Iio 1) (Ioi (0 : ℝ)))))
    (h : ∀ᵐ x : ℝ, x ∈ Ioo 0 1 → (u true).rep x = (u false).rep x) :
    ∃! w : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 volume,
      ∀ b : Bool, ∀ᵐ x : ℝ, x ∈ cond b (Iio 1) (Ioi (0 : ℝ)) → w.rep x = (u b).rep x := by
  refine LpForm.existsUnique_forall_ae_eq (by simp [isOpen_Iio, isOpen_Ioi])
    (Eventually.of_forall fun x => ?_) u ?_
  · rcases lt_or_ge x 1 with hx | hx
    · exact ⟨true, hx⟩
    · exact ⟨false, zero_lt_one.trans_le hx⟩
  · rintro (_ | _) (_ | _)
    · exact Eventually.of_forall fun _ _ _ => rfl
    · exact h.mono fun x hx h1 h2 => (hx ⟨h1, h2⟩).symm
    · exact h.mono fun x hx h1 h2 => hx ⟨h2, h1⟩
    · exact Eventually.of_forall fun _ _ _ => rfl

example {u : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 (volume : Measure ℝ)} {v : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 volume}
    (h : MHasWeakExtDeriv 𝓘(ℝ, ℝ) (Iio (1 : ℝ)) u.rep v.rep)
    (h' : MHasWeakExtDeriv 𝓘(ℝ, ℝ) (Ioi (0 : ℝ)) u.rep v.rep) :
    MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ u.rep v.rep := by
  refine LpForm.mhasWeakExtDeriv_of_forall (V := fun b : Bool => cond b (Iio 1) (Ioi (0 : ℝ)))
    isOpen_univ (fun x _ => mem_iUnion.2 ?_) (by
      rintro (_ | _)
      exacts [h', h])
  rcases lt_or_ge x 1 with hx | hx
  · exact ⟨true, hx⟩
  · exact ⟨false, zero_lt_one.trans_le hx⟩

end FormExamples
