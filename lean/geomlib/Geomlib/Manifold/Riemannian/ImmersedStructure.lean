/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.LipschitzMap
import Geomlib.Manifold.Riemannian.Construct
import Geomlib.Manifold.Riemannian.Gauss
import Geomlib.Manifold.Riemannian.LocalLipschitz

/-!
# The Riemannian manifold that an immersion defines

`M` is a topological space and `F : M → V` is a map to a Euclidean space. If near every point there
is a chart in which `F` is a smooth immersion, then these charts are smoothly compatible, and the
inner product of `V` induces a Riemannian metric on `M`.

## Main statements

* `ContDiffAt.exists_leftInverse_of_injective`: a smooth map with an injective derivative at a point
  has a smooth left inverse near it.
* `exists_isIsometricImmersion_of_charts`: the manifold structure and the metric.
* `IsIsometricImmersion.contMDiffAt_of_comp`: a continuous map `f` to `M` is smooth if `F ∘ f` is.
* `IsIsometricImmersion.isRiemannianManifold`: a criterion for a given distance of `M` to be the
  Riemannian distance.
-/

open Set Filter Module Bundle Manifold Function
open scoped Manifold Topology ContDiff NNReal

noncomputable section

/-! ### The manifold structure -/

/-- A smooth function with an injective derivative at `x` has a smooth left inverse near `x`. -/
theorem ContDiffAt.exists_leftInverse_of_injective {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : E → V} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (hi : Injective (fderiv ℝ f x)) :
    ∃ g : V → E, ContDiffAt ℝ ∞ g (f x) ∧ ∀ᶠ y in 𝓝 x, g (f y) = y := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨L', hL'⟩ := (fderiv ℝ f x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hi)
  let L : V →L[ℝ] E := L'.toContinuousLinearMap
  have h1 : ContDiffAt ℝ ∞ (fun y => L (f y)) x := L.contDiff.contDiffAt.comp x hf
  have h2 : HasFDerivAt (fun y => L (f y))
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) x := by
    refine (L.hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL' v
  refine ⟨fun v => h1.localInverse h2 (by simp) (L v),
    (h1.to_localInverse h2 (by simp)).comp (f x) L.contDiff.contDiffAt, ?_⟩
  exact (h1.hasStrictFDerivAt h2 (by simp)).eventually_left_inverse

/-- If `F` is an immersion in the chart `e`, then `e` is near every point of its domain a smooth
function of `F`. -/
theorem OpenPartialHomeomorph.exists_eventually_eq_of_immersion {M E V : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (e : OpenPartialHomeomorph M E) {F : M → V} {x : M}
    (hx : x ∈ e.source) (hF : ContDiffAt ℝ ∞ (F ∘ e.symm) (e x))
    (hi : Injective (fderiv ℝ (F ∘ e.symm) (e x))) :
    ∃ g : V → E, ContDiffAt ℝ ∞ g (F x) ∧ ∀ᶠ y in 𝓝 x, g (F y) = e y := by
  obtain ⟨g, hg, hg1⟩ := hF.exists_leftInverse_of_injective hi
  rw [Function.comp_apply, e.left_inv hx] at hg
  refine ⟨g, hg, ?_⟩
  filter_upwards [(e.continuousAt hx).eventually hg1, e.open_source.mem_nhds hx] with y h1 h2
  rwa [Function.comp_apply, e.left_inv h2] at h1

/-- **A space with a map `F` to a Euclidean space that is a smooth immersion in suitable charts is a
Riemannian manifold, and `F` is an isometric immersion.** The transition functions need no
hypothesis: they are smooth because `F` is an immersion in both charts. -/
theorem exists_isIsometricImmersion_of_charts {n : ℕ} {M V : Type*} [TopologicalSpace M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : M → V}
    (h : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source ∧
      ∀ y ∈ e.target, ContDiffAt ℝ ∞ (F ∘ e.symm) y ∧ Injective (fderiv ℝ (F ∘ e.symm) y)) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M)
      (_ : RiemannianBundle fun x : M => TangentSpace (𝓡 n) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        fun x : M => TangentSpace (𝓡 n) x), IsIsometricImmersion (𝓡 n) F := by
  choose e he hF using h
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := mem_range_self }
  have hm : IsManifold (𝓡 n) ∞ M := by
    refine isManifold_of_contDiffOn (𝓡 n) ∞ M ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ y ⟨hy, -⟩
    change y ∈ ((e a).symm ≫ₕ e b).source at hy
    change ContDiffWithinAt ℝ ∞ (fun z => e b ((e a).symm z)) _ y
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
    have h1 := hF b (e b ((e a).symm y)) ((e b).map_source hy.2)
    obtain ⟨g, hg, hg1⟩ := (e b).exists_eventually_eq_of_immersion hy.2 h1.1 h1.2
    refine (((hg.comp y (hF a y hy.1).1)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [((e a).continuousAt_symm hy.1).eventually hg1] with z hz
    exact hz.symm
  have hFs : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ F := fun x => by
    have h1 := (hF x (e x x) ((e x).map_source (he x))).1
    refine contMDiffAt_iff.2 ⟨?_, h1.contDiffWithinAt⟩
    refine ((h1.continuousAt.comp ((e x).continuousAt (he x))).congr ?_)
    filter_upwards [(e x).open_source.mem_nhds (he x)] with y hy
    change F ((e x).symm (e x y)) = F y
    rw [(e x).left_inv hy]
  have hinj : ∀ x, Injective (mfderiv (𝓡 n) 𝓘(ℝ, V) F x) := fun x => by
    rw [mfderiv, ite_eq_left ((hFs x).mdifferentiableAt (by simp))]
    have h1 := (hF x (e x x) ((e x).map_source (he x))).2
    have h2 : Injective (fderivWithin ℝ (writtenInExtChartAt (𝓡 n) 𝓘(ℝ, V) x F) (range (𝓡 n))
        (extChartAt (𝓡 n) x x)) := by
      rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
      exact h1
    exact h2
  have hFs' : ContMDiff (𝓡 n) 𝓘(ℝ, V) (∞ + 1) F := hFs
  let g := ContMDiffRiemannianMetric.ofImmersion F hFs' hinj
  let rb : RiemannianBundle fun x : M => TangentSpace (𝓡 n) x := ⟨g.toRiemannianMetric⟩
  exact ⟨cs, hm, rb, inferInstance, hFs, fun x u v => rfl⟩

section immersion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle fun x : M => TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M => TangentSpace I x]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : M → V}

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E fun x : M => TangentSpace I x] in
/-- A continuous map `f` to `M` is smooth at `y` if `F ∘ f` is smooth at `y`. -/
theorem IsIsometricImmersion.contMDiffAt_of_comp [FiniteDimensional ℝ V] [BoundarylessManifold I M]
    (hF : IsIsometricImmersion I F) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {f : N → M} {y : N} (hf : ContinuousAt f y)
    (h : ContMDiffAt J 𝓘(ℝ, V) ∞ (fun z => F (f z)) y) : ContMDiffAt J I ∞ f y := by
  rw [contMDiffAt_iff_target]
  refine ⟨hf, ?_⟩
  set x := f y with hx
  have h1 := (contMDiffAt_iff.1 (hF.contMDiff x)).2
  have h2 : range I ∈ 𝓝 (extChartAt I x x) :=
    range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint
  have h3 : Injective (fderiv ℝ (F ∘ (extChartAt I x).symm) (extChartAt I x x)) := by
    have h4 : Injective (mfderiv I 𝓘(ℝ, V) F x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h5 := hF.inner_eq x v v
      have h6 : d% F x v = 0 := hv
      rw [h6, inner_zero_left] at h5
      exact inner_self_eq_zero.1 h5.symm
    rw [mfderiv, ite_eq_left ((hF.contMDiff x).mdifferentiableAt (by simp))] at h4
    rw [← fderivWithin_of_mem_nhds h2]
    exact h4
  obtain ⟨g, hg, hg1⟩ := (h1.contDiffAt h2).exists_leftInverse_of_injective h3
  rw [Function.comp_apply, Function.comp_apply, extChartAt_to_inv] at hg
  refine (hg.contMDiffAt.comp y h).congr_of_eventuallyEq ?_
  filter_upwards [(hf.eventually ((continuousAt_extChartAt (I := I) x).eventually hg1)),
    hf.eventually (extChartAt_source_mem_nhds (I := I) x)] with z h5 h6
  change g (F ((extChartAt I x).symm (extChartAt I x (f z)))) = extChartAt I x (f z) at h5
  rw [(extChartAt I x).left_inv h6] at h5
  exact h5.symm

end immersion

/-! ### The distance -/

open scoped ENNReal in
/-- **A criterion for the Riemannian distance.** `M` is a metric space with a Riemannian metric
that is induced by `F : M → V`. If near every point `x` the distance to `x` is at most `K` times the
chord `|F y - F x|`, for every `K > 1`, and if the Riemannian distance is at most the distance of
`M`, then the two distances are equal. -/
theorem IsIsometricImmersion.isRiemannianManifold {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle fun x : M => TangentSpace I x]
    [IsContMDiffRiemannianBundle I ∞ E fun x : M => TangentSpace I x]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : M → V}
    (hF : IsIsometricImmersion I F)
    (h1 : ∀ (x : M) (K : ℝ≥0), 1 < K → ∀ᶠ y in 𝓝 x, edist y x ≤ K * edist (F y) (F x))
    (h2 : ∀ x y : M, riemannianEDist I x y ≤ edist x y) : IsRiemannianManifold I M := by
  have hc : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (I := I) (k := ∞) inferInstance
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  refine ⟨fun x y => le_antisymm ?_ (h2 x y)⟩
  -- the chord is at most the Riemannian distance
  have h3 : ∀ x y : M, edist (F x) (F y) ≤ riemannianEDist I x y := by
    let d : PseudoEMetricSpace M := .ofRiemannianMetric I M
    have h1 : LipschitzWith 1 F := lipschitzWith_of_norm_mfderiv_le (I := I) (J := 𝓘(ℝ, V))
      (hF.contMDiff.of_le (by simp)) one_ne_zero fun x v => by
        rw [NNReal.coe_one, one_mul]
        refine norm_tangentSpace_vectorSpace.trans_le ?_
        have h := hF.inner_eq x v v
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
        exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h).le
    intro x y
    have h2 := h1 x y
    rwa [ENNReal.coe_one, one_mul] at h2
  have h4 : ∀ K : ℝ≥0, 1 < K → edist x y ≤ K * riemannianEDist I x y := fun K hK => by
    let d₀ : PseudoEMetricSpace M := inferInstance
    let d : PseudoEMetricSpace M := .ofRiemannianMetric I M
    have h5 : @LipschitzWith M M d d₀ K (fun x => x) := by
      refine @lipschitzWith_of_forall_eventually_edist_le E H M M _ _ _ I d _ _ _ d₀ (fun x => x) K
        (zero_lt_one.trans hK).ne' fun z => ?_
      exact (h1 z K hK).mono fun w hw => hw.trans (mul_le_mul_right (h3 w z) _)
    exact h5 x y
  rcases eq_or_ne (riemannianEDist I x y) ⊤ with ht | ht
  · rw [ht]; exact le_top
  have h5 : Tendsto (fun K : ℝ≥0 => (K : ℝ≥0∞) * riemannianEDist I x y) (𝓝[>] 1)
      (𝓝 (((1 : ℝ≥0) : ℝ≥0∞) * riemannianEDist I x y)) :=
    (ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.2 tendsto_id) (.inr ht)).mono_left
      nhdsWithin_le_nhds
  rw [ENNReal.coe_one, one_mul] at h5
  exact ge_of_tendsto h5 (eventually_nhdsWithin_of_forall h4)
