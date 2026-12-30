/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.SmoothMetric

/-!
# Construction of Riemannian metrics

The theorems of this library take the metric from the classes
`RiemannianBundle (fun x : M => TangentSpace I x)` and
`IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)`. This file gives ways to define
these instances for a concrete manifold.

## Main statements

* `ContMDiffRiemannianMetric.ofImmersion f`: the metric that an immersion `f` of `M` in a Euclidean
  space induces, `⟪v, w⟫ = ⟪df v, df w⟫`. The instances are then
  `⟨(ContMDiffRiemannianMetric.ofImmersion f _ _).toRiemannianMetric⟩` and
  `ContMDiffRiemannianMetric.isContinuousRiemannianBundle _`.
* `metricInChart_of_immersion`: this metric in a chart is the matrix of the inner products of the
  partial derivatives of `f ∘ e.symm`.
* `isContinuousRiemannianBundle_of_charts`, `isContMDiffRiemannianBundle_of_charts`: a metric is
  continuous, or of class `C^k`, if near every point it is so in one smooth chart. This is the
  converse of `continuousOn_metricInChart`.
* `isContDiffMetric_of_charts`: for `IsContDiffMetric I M k` one smooth chart near every point is
  enough.
* `IsContDiffMetric.isContinuousRiemannianBundle`.
* `IsContMDiffRiemannianBundle.isContinuousRiemannianBundle`: a metric of class `C^k` in the sense
  of Mathlib is continuous. This is not an instance: the class `IsContinuousRiemannianBundle` does
  not contain the model `I` and the number `k`.
-/

open Set Filter Module Bundle Bornology
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] {k r : WithTop ℕ∞}

/-- A positive definite bilinear form on a finite-dimensional space defines the topology: its unit
ball is bounded. -/
theorem ContinuousLinearMap.isVonNBounded_of_pos [FiniteDimensional ℝ E] (b : E →L[ℝ] E →L[ℝ] ℝ)
    (hb : ∀ v, v ≠ 0 → 0 < b v v) : IsVonNBounded ℝ {v : E | b v v < 1} := by
  obtain ⟨C, hC, h⟩ := (isCompact_singleton (x := ())).exists_bilin_comparison
    (g := fun _ : Unit => b) continuousOn_const fun _ _ => hb
  refine (NormedSpace.isVonNBounded_iff ℝ).2 ((Metric.isBounded_closedBall (x := (0 : E))
    (r := √C)).subset fun v hv => mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_))
  have hv' : b v v < 1 := hv
  nlinarith [(h () rfl v).2]

section bilinear

variable [NormedSpace ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- Let `f` be a map from `M` to a vector space `V` and `b x` bilinear forms on `V`. The bilinear
forms `(v, w) ↦ b x (df_x v) (df_x w)` on the tangent spaces of `M` are of class `C^k` if `b` is and
`f` is of class `C^(k+1)`. -/
theorem contMDiffAt_bilinearComp_mfderiv {f : M → V} {b : M → V →L[ℝ] V →L[ℝ] ℝ} {x₀ : M}
    (hf : ContMDiffAt I 𝓘(ℝ, V) r f x₀) (hk : k + 1 ≤ r)
    (hb : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) k b x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((b x).bilinearComp (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V)
          (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V) : E →L[ℝ] E →L[ℝ] ℝ)) x₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hA : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] V) k
      (inTangentCoordinates I 𝓘(ℝ, V) id f (mfderiv I 𝓘(ℝ, V) f) x₀) x₀ :=
    hf.mfderiv_const hk
  have hB : ContDiff ℝ k fun p : (V →L[ℝ] V →L[ℝ] ℝ) × (E →L[ℝ] V) =>
      p.1.bilinearComp p.2 p.2 := by
    refine contDiff_clm_apply_iff.2 fun u => contDiff_clm_apply_iff.2 fun w => ?_
    simp only [ContinuousLinearMap.bilinearComp_apply]
    fun_prop
  refine (hB.contDiffAt.comp_contMDiffAt (hb.prodMk_space hA)).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I : M → Type _) x₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x₀)] with x hx
  ext u w
  refine (inCoordinates_apply_eq₂ (E₁ := (TangentSpace I : M → Type _))
    (E₂ := (TangentSpace I : M → Type _)) (E₃ := Bundle.Trivial M ℝ) hx hx (mem_univ _)).trans ?_
  simp only [Function.comp, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_model_space]
  refine (LinearMap.congr_fun (Bundle.Trivial.linearMapAt_trivialization ℝ M ℝ x) _).trans ?_
  change b x (mfderiv I 𝓘(ℝ, V) f x _ : V) (mfderiv I 𝓘(ℝ, V) f x _ : V) =
    b x (mfderiv I 𝓘(ℝ, V) f x (Trivialization.symmL ℝ _ x u) : V)
      (mfderiv I 𝓘(ℝ, V) f x (Trivialization.symmL ℝ _ x w) : V)
  rw [Trivialization.symmL_apply, Trivialization.symmL_apply]
  · rfl
  · exact hx
  · exact hx

end bilinear

/-! ### The metric of an immersion -/

section immersion

variable [InnerProductSpace ℝ V] [IsManifold I ∞ M]

/-- **The metric induced by an immersion** `f` of `M` in a Euclidean space `V`:
`⟪v, w⟫ = ⟪df v, df w⟫`. It is of class `C^k` for a map of class `C^(k+1)`. The space `V` may have
infinite dimension. -/
noncomputable def Bundle.ContMDiffRiemannianMetric.ofImmersion [FiniteDimensional ℝ E] (f : M → V)
    (hf : ContMDiff I 𝓘(ℝ, V) (k + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x)) :
    ContMDiffRiemannianMetric I k E (TangentSpace I : M → Type _) where
  inner x := ((innerSL ℝ (E := V)).bilinearComp (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V)
    (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V) : E →L[ℝ] E →L[ℝ] ℝ)
  symm _ _ _ := real_inner_comm (F := V) _ _
  pos x _ hv := real_inner_self_pos.2 fun h => hv (hinj x
    (h.trans (map_zero (mfderiv I 𝓘(ℝ, V) f x)).symm))
  isVonNBounded x := ContinuousLinearMap.isVonNBounded_of_pos (E := E) _ fun _ hv =>
    real_inner_self_pos.2 fun h => hv (hinj x (h.trans (map_zero (mfderiv I 𝓘(ℝ, V) f x)).symm))
  contMDiff x₀ := contMDiffAt_bilinearComp_mfderiv (hf x₀) le_rfl contMDiffAt_const

theorem Bundle.ContMDiffRiemannianMetric.ofImmersion_inner [FiniteDimensional ℝ E] (f : M → V)
    (hf : ContMDiff I 𝓘(ℝ, V) (k + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) f x)) (x : M) (v w : TangentSpace I x) :
    (ContMDiffRiemannianMetric.ofImmersion f hf hinj).inner x v w =
      Inner.inner ℝ (mfderiv I 𝓘(ℝ, V) f x v : V) (mfderiv I 𝓘(ℝ, V) f x w : V) := rfl

/-- The metric on the tangent spaces that is given by a term `g` is continuous. -/
theorem Bundle.ContMDiffRiemannianMetric.isContinuousRiemannianBundle
    (g : ContMDiffRiemannianMetric I k E (TangentSpace I : M → Type _)) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩

end immersion

variable [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- **The metric of an immersion in a chart**: if `⟪v, w⟫ = ⟪df v, df w⟫` on the tangent spaces of
`M`, then the coefficients of the metric in the chart `e` are the inner products of the derivatives
of `f ∘ e.symm`. -/
theorem metricInChart_of_immersion [InnerProductSpace ℝ V] {e : OpenPartialHomeomorph M E}
    (he : IsSmoothChart I e) {f : M → V} {y : E} (hy : y ∈ e.target)
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f (e.symm y))
    (hi : ∀ v w : TangentSpace I (e.symm y), inner ℝ v w =
      inner ℝ (mfderiv I 𝓘(ℝ, V) f (e.symm y) v : V) (mfderiv I 𝓘(ℝ, V) f (e.symm y) w : V))
    (u w : E) : metricInChart I e y u w =
      inner ℝ (fderiv ℝ (f ∘ e.symm) y u) (fderiv ℝ (f ∘ e.symm) y w) := by
  let A : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) f (e.symm y)
  let B : E →L[ℝ] E := chartDerivSymm I e y
  have h1 : HasFDerivAt (f ∘ e.symm) (A ∘L B) y := hasMFDerivAt_iff_hasFDerivAt.1
    (hf.hasMFDerivAt.comp y (he.mdifferentiableAt_symm hy).hasMFDerivAt)
  rw [h1.fderiv]
  exact hi _ _

/-! ### Criteria for the regularity of a metric -/

section criterion

variable [IsManifold I ∞ M]

/-- **A metric of class `C^k` in the sense of Mathlib is continuous.** -/
theorem IsContMDiffRiemannianBundle.isContinuousRiemannianBundle
    (h : IsContMDiffRiemannianBundle I k E (fun x : M => TangentSpace I x)) :
    IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := by
  obtain ⟨g, hg, h⟩ := h.exists_contMDiff
  exact ⟨g, hg.continuous, h⟩

variable [FiniteDimensional ℝ E]

/-- **A metric is of class `C^k`** in the sense of Mathlib if near every point it is of class `C^k`
in one smooth chart. This is the converse of `isContDiffMetric_of_isContMDiffRiemannianBundle`.
Smooth charts have their source in the interior of `M`, so `M` has no boundary here. -/
theorem isContMDiffRiemannianBundle_of_charts (hk : k ≤ ∞)
    (h : ∀ x : M, ∃ e : OpenPartialHomeomorph M E, IsSmoothChart I e ∧ x ∈ e.source ∧
      ContDiffAt ℝ k (metricInChart I e) (e x)) :
    IsContMDiffRiemannianBundle I k E (fun x : M => TangentSpace I x) := by
  have hk1 : k + 1 ≤ ∞ := by
    have h1 : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
    rw [← h1]
    gcongr
  refine ⟨fun x => innerSL ℝ (E := TangentSpace I x), fun x₀ => ?_, fun _ _ _ => rfl⟩
  obtain ⟨e, he, hx₀, hg⟩ := h x₀
  have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ e x₀ := he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx₀)
  refine (contMDiffAt_bilinearComp_mfderiv h1 hk1
    (hg.contMDiffAt.comp x₀ (h1.of_le hk))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx₀] with x hx
  refine congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x) ?_
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h2 := metricInChart_apply_chart (I := I) he hx (he.mfderivEquiv hx v) (he.mfderivEquiv hx w)
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at h2
  exact h2.symm

/-- **A metric is continuous** if near every point it is continuous in one smooth chart. This is the
converse of `continuousOn_metricInChart`. -/
theorem isContinuousRiemannianBundle_of_charts
    (h : ∀ x : M, ∃ e : OpenPartialHomeomorph M E, IsSmoothChart I e ∧ x ∈ e.source ∧
      ∀ᶠ y in 𝓝 (e x), ContinuousAt (metricInChart I e) y) :
    IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
  (isContMDiffRiemannianBundle_of_charts (k := 0) (by simp) fun x => by
    obtain ⟨e, he, hx, h1⟩ := h x
    exact ⟨e, he, hx, contDiffAt_zero.2 ⟨_, h1, fun y hy => hy.continuousWithinAt⟩⟩
    ).isContinuousRiemannianBundle

/-- **For `IsContDiffMetric` one chart near every point is enough.** -/
theorem isContDiffMetric_of_charts (hk : k ≤ ∞)
    (h : ∀ x : M, ∃ e : OpenPartialHomeomorph M E, IsSmoothChart I e ∧ x ∈ e.source ∧
      ContDiffAt ℝ k (metricInChart I e) (e x)) : IsContDiffMetric I M k :=
  have := isContMDiffRiemannianBundle_of_charts hk h
  isContDiffMetric_of_isContMDiffRiemannianBundle hk

variable [BoundarylessManifold I M]

/-- On a manifold without boundary a metric that is of class `C^k` in every smooth chart is of class
`C^k` in the sense of Mathlib. -/
theorem IsContDiffMetric.isContMDiffRiemannianBundle (h : IsContDiffMetric I M k) (hk : k ≤ ∞) :
    IsContMDiffRiemannianBundle I k E (fun x : M => TangentSpace I x) :=
  isContMDiffRiemannianBundle_of_charts hk fun x =>
    ⟨_, isSmoothChart_interiorChartAt x, mem_interiorChartAt_source x,
      (h _ (isSmoothChart_interiorChartAt x)).contDiffAt ((interiorChartAt I x).open_target.mem_nhds
        ((interiorChartAt I x).map_source (mem_interiorChartAt_source x)))⟩

/-- On a manifold without boundary a metric that is of class `C^k` in every smooth chart is
continuous. -/
theorem IsContDiffMetric.isContinuousRiemannianBundle (h : IsContDiffMetric I M k) :
    IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
  ((h.of_le (l := 0) zero_le).isContMDiffRiemannianBundle (by simp)).isContinuousRiemannianBundle

end criterion
