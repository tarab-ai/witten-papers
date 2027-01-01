/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Construct
import Geomlib.Manifold.Riemannian.LocalIsometry
import Mathlib.Geometry.Manifold.ContMDiffTransitions

/-!
# The Riemannian metric on a quotient

`N` is a Riemannian manifold, `q : N → M` is a surjective local homeomorphism onto a topological
space `M`, and any two points of a fibre of `q` are related by a local isometry of `N` that
preserves `q`. Then `M` is a Riemannian manifold, and `q` is a local isometry. The model of `M` can
be any vector space of the same dimension; with `q = id` this gives the change of the model space.

## Definitions

* `HasIsometricTransitions I q`: the condition on the fibres of `q`.
* `descentChart`, `descentChartedSpace`: the charts of `M`.

## Main statements

* `IsLocalHomeomorph.exists_riemannianMetric`: the manifold structure and the metric on `M`.
* `IsLocalRiemannianIsometry.isRiemannianManifold`: the distance of `M` is the Riemannian one.
* `IsLocalHomeomorph.exists_isRiemannianManifold`: both statements together.
* `IsLocalHomeomorph.isClosedRicciNonneg`: compact quotients of manifolds with `Ric ≥ 0`.
-/

open Set Filter Module Bundle
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type*} [TopologicalSpace M] {q : N → M} {g : M → N}

variable (I) in
/-- Two points `x`, `y` of the same fibre of `q` are related by a map `σ` that is smooth at `x`,
preserves `q`, and has an isometric derivative at `x`. -/
def HasIsometricTransitions [RiemannianBundle (fun x : N => TangentSpace I x)] (q : N → M) : Prop :=
  ∀ ⦃x y : N⦄, q x = q y → ∃ σ : N → N, σ x = y ∧ ContMDiffAt I I ∞ σ x ∧ q ∘ σ =ᶠ[𝓝 x] q ∧
    ∀ u v : TangentSpace I x, (inner ℝ (mfderiv I I σ x u) (mfderiv I I σ x v) : ℝ) = inner ℝ u v

variable (I) in
/-- The chart of `M` that comes from the chart of `N` at `x`. -/
def descentChart (hq : IsLocalHomeomorph q) (L : E ≃L[ℝ] E') (x : N) : OpenPartialHomeomorph M E' :=
  (hq.localInverseAt x).trans
    ((interiorChartAt I x).trans L.toHomeomorph.toOpenPartialHomeomorph)

variable {hq : IsLocalHomeomorph q} {L : E ≃L[ℝ] E'}

theorem descentChart_apply (x : N) (z : M) :
    descentChart I hq L x z = L (interiorChartAt I x (hq.localInverseAt x z)) := rfl

theorem descentChart_symm_apply (x : N) (p : E') :
    (descentChart I hq L x).symm p = q ((interiorChartAt I x).symm (L.symm p)) :=
  congrFun (hq.localInverseAt_symm x) _

theorem mem_descentChart_source {x : N} {z : M} : z ∈ (descentChart I hq L x).source ↔
    z ∈ (hq.localInverseAt x).source ∧ hq.localInverseAt x z ∈ (interiorChartAt I x).source := by
  simp [descentChart]

theorem mem_descentChart_target {x : N} {p : E'} : p ∈ (descentChart I hq L x).target ↔
    L.symm p ∈ (interiorChartAt I x).target ∧
      (interiorChartAt I x).symm (L.symm p) ∈ (hq.localInverseAt x).target := by
  simp [descentChart]

theorem mem_descentChart_source_self [BoundarylessManifold I N] (x : N) :
    q x ∈ (descentChart I hq L x).source :=
  mem_descentChart_source.2 ⟨hq.apply_self_mem_localInverseAt_source, by
    rw [hq.localInverseAt_apply_self]
    exact mem_interiorChartAt_source x⟩

variable (I) in
/-- The charts `descentChart` as a charted space. -/
abbrev descentChartedSpace [BoundarylessManifold I N] (hq : IsLocalHomeomorph q) (L : E ≃L[ℝ] E')
    (hg : Function.RightInverse g q) : ChartedSpace E' M where
  atlas := range fun y => descentChart I hq L (g y)
  chartAt y := descentChart I hq L (g y)
  mem_chart_source y := by
    have h := mem_descentChart_source_self (I := I) (hq := hq) (L := L) (g y)
    rwa [hg y] at h
  chart_mem_atlas y := ⟨y, rfl⟩

theorem contDiffOn_descentChart [IsManifold I ∞ N] (hσ : ContMDiffTransitions I ∞ q) (x y : N) :
    ContDiffOn ℝ ∞ (descentChart I hq L y ∘ (descentChart I hq L x).symm)
      ((descentChart I hq L x).symm.trans (descentChart I hq L y)).source := by
  intro p hp
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hp
  obtain ⟨h1, h2⟩ := mem_descentChart_target.1 hp.1
  have hp2 : q ((interiorChartAt I x).symm (L.symm p)) ∈ (descentChart I hq L y).source := by
    rw [← descentChart_symm_apply (hq := hq)]
    exact hp.2
  obtain ⟨h3, h4⟩ := mem_descentChart_source.1 hp2
  -- the four maps
  have k1 : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ L.symm p := L.symm.contDiff.contMDiff p
  have k2 : ContMDiffAt 𝓘(ℝ, E) I ∞ (interiorChartAt I x).symm (L.symm p) :=
    ((isSmoothChart_interiorChartAt x).contMDiffOn_symm _ h1).contMDiffAt
      ((interiorChartAt I x).open_target.mem_nhds h1)
  have k3 : ContMDiffAt I I ∞ (hq.localInverseAt y ∘ q)
      ((interiorChartAt I x).symm (L.symm p)) := by
    have h5 := hq.contMDiffOn_localInverseAt_symm_trans hσ x y
    have h6 : (interiorChartAt I x).symm (L.symm p) ∈
        ((hq.localInverseAt x).symm.trans (hq.localInverseAt y)).source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      exact ⟨h2, by rwa [mem_preimage, hq.localInverseAt_symm]⟩
    have h7 := (h5 _ h6).contMDiffAt (OpenPartialHomeomorph.open_source _ |>.mem_nhds h6)
    rwa [OpenPartialHomeomorph.coe_trans, hq.localInverseAt_symm] at h7
  have k4 : ContMDiffAt I 𝓘(ℝ, E) ∞ (interiorChartAt I y)
      ((hq.localInverseAt y ∘ q) ((interiorChartAt I x).symm (L.symm p))) :=
    ((isSmoothChart_interiorChartAt y).contMDiffOn _ h4).contMDiffAt
      ((interiorChartAt I y).open_source.mem_nhds h4)
  have k5 := (L.contDiff.contMDiff.contMDiffAt (n := ∞)).comp p
    (k4.comp p (k3.comp p (k2.comp p k1)))
  refine (contMDiffAt_iff_contDiffAt.1 (k5.congr_of_eventuallyEq (.of_forall fun z => ?_)))
    |>.contDiffWithinAt
  simp only [Function.comp_apply, descentChart_symm_apply, descentChart_apply]

theorem isManifold_descentChartedSpace [IsManifold I ∞ N] [BoundarylessManifold I N]
    (hσ : ContMDiffTransitions I ∞ q) (hg : Function.RightInverse g q) :
    letI := descentChartedSpace I hq L hg
    IsManifold 𝓘(ℝ, E') ∞ M := by
  let := descentChartedSpace I hq L hg
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  simpa using contDiffOn_descentChart (I := I) (hq := hq) (L := L) hσ (g x) (g y)

/-! ### The projection is smooth and has an invertible derivative -/

section smooth

variable [IsManifold I ∞ N] [BoundarylessManifold I N] [ChartedSpace E' M]

theorem contMDiffAt_of_descentChart {x : N} (hc : IsSmoothChart 𝓘(ℝ, E') (descentChart I hq L x)) :
    ContMDiffAt I 𝓘(ℝ, E') ∞ q x := by
  have h1 := mem_descentChart_source_self (I := I) (hq := hq) (L := L) x
  have k1 : ContMDiffAt I 𝓘(ℝ, E) ∞ (interiorChartAt I x) x :=
    ((isSmoothChart_interiorChartAt x).contMDiffOn _ (mem_interiorChartAt_source x)).contMDiffAt
      (interiorChartAt_source_mem_nhds x)
  have h2 : L (interiorChartAt I x x) = descentChart I hq L x (q x) := by
    rw [descentChart_apply, hq.localInverseAt_apply_self]
  have k2 : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ (descentChart I hq L x).symm
      (L (interiorChartAt I x x)) := by
    have h3 := (descentChart I hq L x).map_source h1
    rw [h2]
    exact (hc.contMDiffOn_symm _ h3).contMDiffAt
      ((descentChart I hq L x).open_target.mem_nhds h3)
  refine (k2.comp x ((L.contDiff.contMDiff.contMDiffAt (n := ∞)).comp x k1)).congr_of_eventuallyEq
    ?_
  filter_upwards [interiorChartAt_source_mem_nhds (I := I) x] with z hz
  rw [Function.comp_apply, Function.comp_apply, descentChart_symm_apply, L.symm_apply_apply,
    (interiorChartAt I x).left_inv hz]

theorem contMDiffAt_localInverseAt_of_descentChart {x : N}
    (hc : IsSmoothChart 𝓘(ℝ, E') (descentChart I hq L x)) :
    ContMDiffAt 𝓘(ℝ, E') I ∞ (hq.localInverseAt x) (q x) := by
  have h1 := mem_descentChart_source_self (I := I) (hq := hq) (L := L) x
  have h2 : L.symm (descentChart I hq L x (q x)) = interiorChartAt I x x := by
    rw [descentChart_apply, hq.localInverseAt_apply_self, L.symm_apply_apply]
  have h3 := (interiorChartAt I x).map_source (mem_interiorChartAt_source x)
  have k1 : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ (descentChart I hq L x) (q x) :=
    (hc.contMDiffOn _ h1).contMDiffAt ((descentChart I hq L x).open_source.mem_nhds h1)
  have k2 : ContMDiffAt 𝓘(ℝ, E) I ∞ (interiorChartAt I x).symm
      (L.symm (descentChart I hq L x (q x))) := by
    rw [h2]
    exact ((isSmoothChart_interiorChartAt x).contMDiffOn_symm _ h3).contMDiffAt
      ((interiorChartAt I x).open_target.mem_nhds h3)
  refine (k2.comp (q x) ((L.symm.contDiff.contMDiff.contMDiffAt (n := ∞)).comp (q x)
    k1)).congr_of_eventuallyEq ?_
  filter_upwards [(descentChart I hq L x).open_source.mem_nhds h1] with z hz
  rw [Function.comp_apply, Function.comp_apply, descentChart_apply, L.symm_apply_apply,
    (interiorChartAt I x).left_inv (mem_descentChart_source.1 hz).2]

variable (hσ : ContMDiffTransitions I ∞ q)
  (hc : ∀ x : N, ∃ x' : N, q x' = q x ∧ IsSmoothChart 𝓘(ℝ, E') (descentChart I hq L x'))
include hσ hc

theorem contMDiff_of_descentChart : ContMDiff I 𝓘(ℝ, E') ∞ q := fun x => by
  obtain ⟨x', hx, hc⟩ := hc x
  obtain ⟨σ, rfl, h1, h2⟩ := hσ hx.symm
  exact ((contMDiffAt_of_descentChart hc).comp x h1).congr_of_eventuallyEq h2.symm

theorem contMDiffAt_localInverseAt (x : N) :
    ContMDiffAt 𝓘(ℝ, E') I ∞ (hq.localInverseAt x) (q x) := by
  obtain ⟨x', hx, hc⟩ := hc x
  have k1 := contMDiffAt_localInverseAt_of_descentChart hc
  rw [hx] at k1
  have h0 : hq.localInverseAt x' (q x) = x' := by rw [← hx, hq.localInverseAt_apply_self]
  have h6 : x' ∈ ((hq.localInverseAt x').symm.trans (hq.localInverseAt x)).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨hq.self_mem_localInverseAt_target, ?_⟩
    rw [mem_preimage, hq.localInverseAt_symm, hx]
    exact hq.apply_self_mem_localInverseAt_source
  have k2 := (hq.contMDiffOn_localInverseAt_symm_trans hσ x' x _ h6).contMDiffAt
    (OpenPartialHomeomorph.open_source _ |>.mem_nhds h6)
  rw [OpenPartialHomeomorph.coe_trans, hq.localInverseAt_symm] at k2
  refine ContMDiffAt.congr_of_eventuallyEq (ContMDiffAt.comp (q x) (by rwa [h0]) k1) ?_
  have h7 : (hq.localInverseAt x').source ∈ 𝓝 (q x) :=
    (hq.localInverseAt x').open_source.mem_nhds (hx ▸ hq.apply_self_mem_localInverseAt_source)
  filter_upwards [h7] with z hz
  rw [Function.comp_apply, Function.comp_apply, hq.apply_localInverseAt_of_mem hz]

theorem isInvertible_mfderiv (x : N) : (mfderiv I 𝓘(ℝ, E') q x).IsInvertible := by
  have k1 := (contMDiff_of_descentChart hσ hc x).mdifferentiableAt (by simp)
  have k2 := (contMDiffAt_localInverseAt hσ hc x).mdifferentiableAt (by simp)
  have k1' : MDifferentiableAt I 𝓘(ℝ, E') q (hq.localInverseAt x (q x)) := by
    rwa [hq.localInverseAt_apply_self]
  have h1 := mfderiv_comp x k2 k1
  have h2 := mfderiv_comp (q x) k1' k2
  have h3 : hq.localInverseAt x ∘ q =ᶠ[𝓝 x] id := by
    filter_upwards [(hq.localInverseAt x).open_target.mem_nhds hq.self_mem_localInverseAt_target]
      with z hz
    have h4 := (hq.localInverseAt x).right_inv hz
    rwa [hq.localInverseAt_symm] at h4
  have h4 : q ∘ hq.localInverseAt x =ᶠ[𝓝 (q x)] id := by
    filter_upwards [(hq.localInverseAt x).open_source.mem_nhds
      hq.apply_self_mem_localInverseAt_source] with z hz
    exact hq.apply_localInverseAt_of_mem hz
  rw [h3.mfderiv_eq, mfderiv_id] at h1
  rw [h4.mfderiv_eq, mfderiv_id, hq.localInverseAt_apply_self] at h2
  exact ContinuousLinearMap.IsInvertible.of_inverse h2.symm h1.symm

end smooth

/-! ### The metric -/

omit [TopologicalSpace M] in
theorem HasIsometricTransitions.contMDiffTransitions
    [RiemannianBundle (fun x : N => TangentSpace I x)] (h : HasIsometricTransitions I q) :
    ContMDiffTransitions I ∞ q := fun {_ _} hxy =>
  let ⟨σ, h1, h2, h3, _⟩ := h hxy
  ⟨σ, h1, h2, h3⟩

section metric

variable [FiniteDimensional ℝ E'] [RiemannianBundle (fun x : N => TangentSpace I x)]
  [ChartedSpace E' M]

variable (I) in
/-- The scalar product on the tangent space of `M` at `y`, transported by the derivative of `q` at
the point `g y`. -/
def descentForm (q : N → M) (g : M → N) (y : M) : E' →L[ℝ] E' →L[ℝ] ℝ :=
  (innerSL ℝ (E := TangentSpace I (g y))).bilinearComp
    (mfderiv I 𝓘(ℝ, E') q (g y)).inverse (mfderiv I 𝓘(ℝ, E') q (g y)).inverse

omit [FiniteDimensional ℝ E'] in
theorem descentForm_apply (y : M) (u v : E') : descentForm I q g y u v =
    inner ℝ ((mfderiv I 𝓘(ℝ, E') q (g y)).inverse u) ((mfderiv I 𝓘(ℝ, E') q (g y)).inverse v) :=
  rfl

omit [FiniteDimensional ℝ E'] in
theorem descentForm_pos (hi : ∀ x, (mfderiv I 𝓘(ℝ, E') q x).IsInvertible) (y : M) (v : E')
    (hv : v ≠ 0) : 0 < descentForm I q g y v v := by
  obtain ⟨A, hA⟩ := hi (g y)
  refine real_inner_self_pos (F := TangentSpace I (g y)).2 fun h => hv ?_
  rw [← hA, ContinuousLinearMap.inverse_equiv] at h
  exact A.symm.map_eq_zero_iff.1 h

/-- The scalar products `descentForm` as a Riemannian metric. -/
def descentMetric (q : N → M) (g : M → N) (hi : ∀ x, (mfderiv I 𝓘(ℝ, E') q x).IsInvertible) :
    RiemannianMetric (fun y : M => TangentSpace 𝓘(ℝ, E') y) where
  inner := descentForm I q g
  symm y _ _ := real_inner_comm (F := TangentSpace I (g y)) _ _
  pos y v hv := descentForm_pos hi y v hv
  continuousAt y := by
    have h : Continuous fun v : E' => descentForm I q g y v v :=
      (descentForm I q g y).continuous.clm_apply continuous_id
    exact h.continuousAt
  isVonNBounded y := ContinuousLinearMap.isVonNBounded_of_pos (E := E') _ (descentForm_pos hi y)

omit [FiniteDimensional ℝ E'] in
/-- The derivative of `q` is an isometry for the scalar products `descentForm`. -/
theorem descentForm_mfderiv (hσ : HasIsometricTransitions I q) (hg : Function.RightInverse g q)
    (hs : ContMDiff I 𝓘(ℝ, E') ∞ q) (hi : ∀ x, (mfderiv I 𝓘(ℝ, E') q x).IsInvertible)
    (x : N) (u v : TangentSpace I x) :
    descentForm (E' := E') I q g (q x) (mfderiv I 𝓘(ℝ, E') q x u) (mfderiv I 𝓘(ℝ, E') q x v) =
      inner ℝ u v := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := hσ (hg (q x)).symm
  have h6 := mfderiv_comp x ((hs (σ x)).mdifferentiableAt (by simp))
    (h2.mdifferentiableAt (by simp))
  rw [h3.mfderiv_eq, h1] at h6
  obtain ⟨A, hA⟩ := hi (g (q x))
  have h5 : ∀ u : TangentSpace I x, (mfderiv I 𝓘(ℝ, E') q (g (q x))).inverse
      (mfderiv I 𝓘(ℝ, E') q x u : E') = (mfderiv I I σ x u : E) := fun u => by
    have h7 : (mfderiv I 𝓘(ℝ, E') q x u : E') = mfderiv I 𝓘(ℝ, E') q (g (q x))
        (mfderiv I I σ x u : E) := congrArg (fun B : E →L[ℝ] E' => B u) h6
    rw [h7, ← hA, ContinuousLinearMap.inverse_equiv]
    exact A.symm_apply_apply _
  refine (descentForm_apply (I := I) (q := q) (g := g) (E' := E') (q x) _ _).trans ?_
  rw [h5, h5, ← h4]
  exact TangentSpace.inner_congr_point (E := E) (I := I) h1.symm _ _

omit [FiniteDimensional ℝ E'] in
/-- The metric of `M` in the chart `descentChart` is the metric of `N` in the chart at `x`. -/
theorem metricInChart_descentChart [RiemannianBundle fun y : M => TangentSpace 𝓘(ℝ, E') y]
    {x : N} {p : E'}
    (h1 : MDifferentiableAt 𝓘(ℝ, E) I (interiorChartAt I x).symm (L.symm p))
    (h2 : MDifferentiableAt I 𝓘(ℝ, E') q ((interiorChartAt I x).symm (L.symm p)))
    (h : ∀ (x : N) (u v : TangentSpace I x), (inner ℝ (mfderiv I 𝓘(ℝ, E') q x u)
      (mfderiv I 𝓘(ℝ, E') q x v) : ℝ) = inner ℝ u v) (u w : E') :
    metricInChart 𝓘(ℝ, E') (descentChart I hq L x) p u w =
      metricInChart I (interiorChartAt I x) (L.symm p) (L.symm u) (L.symm w) := by
  have h0 : ⇑(descentChart I hq L x).symm = q ∘ (interiorChartAt I x).symm ∘ L.symm :=
    funext fun p => descentChart_symm_apply (hq := hq) x p
  have h3 : HasMFDerivAt 𝓘(ℝ, E') 𝓘(ℝ, E) L.symm p (L.symm : E' →L[ℝ] E) :=
    L.symm.hasFDerivAt.hasMFDerivAt
  have h4 := h2.hasMFDerivAt.comp p (h1.hasMFDerivAt.comp p h3)
  have h5 : ∀ u : E', (chartDerivSymm 𝓘(ℝ, E') (descentChart I hq L x) p u : E') =
      (mfderiv I 𝓘(ℝ, E') q ((interiorChartAt I x).symm (L.symm p))
        (chartDerivSymm I (interiorChartAt I x) (L.symm p) (L.symm u)) : E') := fun u => by
    rw [← h0] at h4
    exact congrArg (fun B : E' →L[ℝ] E' => B u) h4.mfderiv
  rw [metricInChart_apply, metricInChart_apply, ← h]
  refine (TangentSpace.inner_congr_point (E := E') (I := 𝓘(ℝ, E')) (congrFun h0 p) _ _).trans ?_
  rw [h5 u, h5 w]

end metric

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ N]
  [BoundarylessManifold I N] [RiemannianBundle (fun x : N => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]

/-- **The Riemannian metric on a quotient.** If `q : N → M` is a surjective local homeomorphism and
any two points of a fibre of `q` are related by a local isometry that preserves `q`, then `M` is a
Riemannian manifold, and `q` is a local isometry. The model space `E'` of `M` can be any space that
is isomorphic to the model space of `N`. -/
theorem IsLocalHomeomorph.exists_riemannianMetric (hq : IsLocalHomeomorph q)
    (hs : Function.Surjective q) (hσ : HasIsometricTransitions I q) (L : E ≃L[ℝ] E') :
    ∃ (_ : ChartedSpace E' M) (_ : IsManifold 𝓘(ℝ, E') ∞ M)
      (_ : RiemannianBundle fun y : M => TangentSpace 𝓘(ℝ, E') y)
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ E' fun y : M => TangentSpace 𝓘(ℝ, E') y),
      IsLocalRiemannianIsometry I 𝓘(ℝ, E') q ∧
        ∀ x, ContMDiffAt 𝓘(ℝ, E') I ∞ (hq.localInverseAt x) (q x) := by
  obtain ⟨g, hg⟩ := hs.hasRightInverse
  let := descentChartedSpace I hq L hg
  have hM := isManifold_descentChartedSpace (hq := hq) (L := L) hσ.contMDiffTransitions hg
  have hc : ∀ y, IsSmoothChart 𝓘(ℝ, E') (descentChart I hq L (g y)) := fun y =>
    isSmoothChart_iff_mem_maximalAtlas.2 (IsManifold.subset_maximalAtlas ⟨y, rfl⟩)
  have hc' : ∀ x : N, ∃ x' : N, q x' = q x ∧
      IsSmoothChart 𝓘(ℝ, E') (descentChart I hq L x') := fun x => ⟨g (q x), hg _, hc _⟩
  have hsm := contMDiff_of_descentChart hσ.contMDiffTransitions hc'
  have hi := isInvertible_mfderiv hσ.contMDiffTransitions hc'
  let _ : RiemannianBundle fun y : M => TangentSpace 𝓘(ℝ, E') y := ⟨descentMetric q g hi⟩
  have hiso : ∀ (x : N) (u v : TangentSpace I x), (inner ℝ (mfderiv I 𝓘(ℝ, E') q x u)
      (mfderiv I 𝓘(ℝ, E') q x v) : ℝ) = inner ℝ u v := descentForm_mfderiv hσ hg hsm hi
  refine ⟨inferInstance, hM, inferInstance, ?_, ⟨hsm, hi, hiso⟩,
    contMDiffAt_localInverseAt hσ.contMDiffTransitions hc'⟩
  refine isContMDiffRiemannianBundle_of_charts le_rfl fun y => ?_
  refine ⟨descentChart I hq L (g y), hc y, ?_, ?_⟩
  · have h := mem_descentChart_source_self (I := I) (hq := hq) (L := L) (g y)
    rwa [hg y] at h
  -- the metric in the chart of `M` is the metric in the chart of `N`
  set φ := interiorChartAt I (g y)
  have hφ : IsSmoothChart I φ := isSmoothChart_interiorChartAt (g y)
  have h1 : g y ∈ φ.source := mem_interiorChartAt_source _
  have hy : descentChart I hq L (g y) y = L (φ (g y)) := by
    have h := descentChart_apply (I := I) (hq := hq) (L := L) (g y) (q (g y))
    rwa [hq.localInverseAt_apply_self, hg y] at h
  have h2 : IsOpen ((L.symm : E' → E) ⁻¹' φ.target) := φ.open_target.preimage L.symm.continuous
  have h3 : L (φ (g y)) ∈ (L.symm : E' → E) ⁻¹' φ.target := by
    rw [mem_preimage, L.symm_apply_apply]
    exact φ.map_source h1
  have h4 : ContDiffOn ℝ ∞ (metricInChart I φ) φ.target :=
    isContDiffMetric_of_isContMDiffRiemannianBundle (I := I) (M := N) le_rfl φ hφ
  have h5 : ContDiffOn ℝ ∞ (metricInChart 𝓘(ℝ, E') (descentChart I hq L (g y)))
      ((L.symm : E' → E) ⁻¹' φ.target) := by
    refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun w => ?_
    have h6 : ContDiffOn ℝ ∞ (fun p => metricInChart I φ (L.symm p) (L.symm u) (L.symm w))
        ((L.symm : E' → E) ⁻¹' φ.target) :=
      ((h4.comp L.symm.contDiff.contDiffOn fun p hp => hp).clm_apply
        contDiffOn_const).clm_apply contDiffOn_const
    refine h6.congr fun p hp => ?_
    exact metricInChart_descentChart (hφ.mdifferentiableAt_symm hp)
      (hsm.mdifferentiable (by simp) _) hiso u w
  rw [hy]
  exact h5.contDiffAt (h2.mem_nhds h3)

/-! ### The distance -/

section distance

open Manifold

/-- A path in a space with a distance has at least the length of its chord if this holds for all
short pieces of the path. -/
theorem edist_le_pathELength_of_local {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M]
    [∀ x : M, ENorm (TangentSpace J x)] {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t, ∃ U ∈ 𝓝 t, ∀ s ∈ U, ∀ s' ∈ U, s ≤ s' → edist (γ s) (γ s') ≤ pathELength J γ s s') :
    edist (γ a) (γ b) ≤ pathELength J γ a b := by
  choose U hU h using h
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun i : ℝ => Subtype.val ⁻¹' interior (U i))
    (fun i => isOpen_interior.preimage continuous_subtypeVal)
    fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hU x)⟩
  have h1 : ∀ k, edist (γ a) (γ (t k)) ≤ pathELength J γ a (t k) := by
    intro k
    induction k with
    | zero => simp [ht0]
    | succ k ih =>
      obtain ⟨i, hi⟩ := ht k
      have h2 : (t k : ℝ) ≤ t (k + 1) := htm (Nat.le_succ k)
      have h3 := h i (t k) (interior_subset (hi (left_mem_Icc.2 (htm (Nat.le_succ k)))))
        (t (k + 1)) (interior_subset (hi (right_mem_Icc.2 (htm (Nat.le_succ k))))) h2
      calc edist (γ a) (γ (t (k + 1)))
          ≤ edist (γ a) (γ (t k)) + edist (γ (t k)) (γ (t (k + 1))) := edist_triangle _ _ _
        _ ≤ pathELength J γ a (t k) + pathELength J γ (t k) (t (k + 1)) := add_le_add ih h3
        _ = _ := pathELength_add (t k).2.1 h2
  simpa [hm m le_rfl] using h1 m

variable {N M : Type*} [PseudoEMetricSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [PseudoEMetricSpace M] [ChartedSpace H' M] [IsManifold J 1 M]
  [RiemannianBundle (fun x : M => TangentSpace J x)] {q : N → M}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I 1 N]
  [IsRiemannianManifold I N] [IsManifold J 1 M] in
/-- A local isometry preserves the length of paths. -/
theorem IsLocalRiemannianIsometry.pathELength_comp (hq : IsLocalRiemannianIsometry I J q)
    {γ : ℝ → N} {a b : ℝ} (h : ∀ t ∈ Icc a b, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    pathELength J (q ∘ γ) a b = pathELength I γ a b := by
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have h1 := mfderiv_comp t (hq.mdifferentiableAt (γ t)) (h t ht)
  have h2 : mfderiv 𝓘(ℝ, ℝ) J (q ∘ γ) t 1 = mfderiv I J q (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) :=
    congrArg (fun L : ℝ →L[ℝ] E' => L 1) h1
  rw [h2, ← ofReal_norm, ← ofReal_norm, hq.norm_mfderiv]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J 1 M] in
/-- **The distance of a quotient**: if `q` is a local isometry with smooth local inverses, does not
increase the distance, and points of `M` are joined by points of `N` at nearly the same distance,
then the distance of `M` is the Riemannian one. -/
theorem IsLocalRiemannianIsometry.isRiemannianManifold (hq : IsLocalRiemannianIsometry I J q)
    (hs : Function.Surjective q)
    (hl : ∀ x, ∃ s : M → N, s (q x) = x ∧ ContMDiffAt J I 1 s (q x) ∧ ∀ᶠ y in 𝓝 (q x), q (s y) = y)
    (h1 : ∀ x y, edist (q x) (q y) ≤ edist x y)
    (h2 : ∀ x y c, edist (q x) (q y) < c → ∃ x' y', q x' = q x ∧ q y' = q y ∧ edist x' y' ≤ c) :
    IsRiemannianManifold J M := by
  refine ⟨fun x y => le_antisymm (le_of_forall_gt fun c hc => ?_) (le_of_forall_gt fun c hc => ?_)⟩
  · obtain ⟨γ, h3, h4, h5, h6, -⟩ := exists_lt_locally_constant_of_riemannianEDist_lt hc
      (zero_lt_one (α := ℝ))
    refine lt_of_le_of_lt ?_ h6
    rw [← h3, ← h4]
    refine edist_le_pathELength_of_local zero_le_one fun t => ?_
    obtain ⟨x, hx⟩ := hs (γ t)
    obtain ⟨s, -, hs1, hs2⟩ := hl x
    rw [hx] at hs1 hs2
    have h7 : ContMDiffAt 𝓘(ℝ, ℝ) I 1 (s ∘ γ) t := hs1.comp t (h5 t)
    have h8 : ∀ᶠ r in 𝓝 t, ContMDiffAt 𝓘(ℝ, ℝ) I 1 (s ∘ γ) r ∧ q (s (γ r)) = γ r :=
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h7).and
        (h5.continuous.continuousAt.eventually hs2)
    obtain ⟨δ, hδ, hU⟩ := Metric.eventually_nhds_iff_ball.1 h8
    refine ⟨Metric.ball t δ, Metric.ball_mem_nhds t hδ, fun a ha b hb hab => ?_⟩
    have h9 : Icc a b ⊆ Metric.ball t δ := (convex_ball t δ).ordConnected.out ha hb
    calc edist (γ a) (γ b) = edist (q (s (γ a))) (q (s (γ b))) := by rw [(hU a ha).2, (hU b hb).2]
      _ ≤ edist (s (γ a)) (s (γ b)) := h1 _ _
      _ = riemannianEDist I (s (γ a)) (s (γ b)) := IsRiemannianManifold.out _ _
      _ ≤ pathELength I (s ∘ γ) a b := riemannianEDist_le_pathELength
        (fun r hr => (hU r (h9 hr)).1.contMDiffWithinAt) rfl rfl hab
      _ = pathELength J (q ∘ s ∘ γ) a b := (hq.pathELength_comp fun r hr =>
        (hU r (h9 hr)).1.mdifferentiableAt one_ne_zero).symm
      _ = pathELength J γ a b := pathELength_congr fun r hr => (hU r (h9 hr)).2
  · obtain ⟨c', hc1, hc2⟩ := exists_between hc
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    obtain ⟨x', y', hx, hy, h3⟩ := h2 x y c' hc1
    obtain ⟨γ, h4, h5, h6, h7, -⟩ := exists_lt_locally_constant_of_riemannianEDist_lt (I := I)
      (x := x') (y := y') (r := c) (by
        rw [← IsRiemannianManifold.out (I := I) x' y']
        exact h3.trans_lt hc2) (zero_lt_one (α := ℝ))
    refine lt_of_le_of_lt ?_ h7
    rw [← hq.pathELength_comp fun r _ => (h6 r).mdifferentiableAt one_ne_zero, ← hx, ← hy]
    exact riemannianEDist_le_pathELength
      ((hq.contMDiff.of_le (by simp)).comp h6).contMDiffOn (by simp [h4]) (by simp [h5]) zero_le_one

end distance

/-- **A quotient of a Riemannian manifold is a Riemannian manifold**, with its distance. Here `q`
does not increase the distance, and points of `M` are joined by points of `N` at nearly the same
distance; for the quotient by a group this says that the distance of `M` is the distance of the
fibres. -/
theorem IsLocalHomeomorph.exists_isRiemannianManifold {N M : Type*} [PseudoEMetricSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
    [RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
    [PseudoEMetricSpace M] {q : N → M} (hq : IsLocalHomeomorph q)
    (hs : Function.Surjective q) (hσ : HasIsometricTransitions I q) (L : E ≃L[ℝ] E')
    (h1 : ∀ x y, edist (q x) (q y) ≤ edist x y)
    (h2 : ∀ x y c, edist (q x) (q y) < c → ∃ x' y', q x' = q x ∧ q y' = q y ∧ edist x' y' ≤ c) :
    ∃ (_ : ChartedSpace E' M) (_ : IsManifold 𝓘(ℝ, E') ∞ M)
      (_ : RiemannianBundle fun y : M => TangentSpace 𝓘(ℝ, E') y)
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ E' fun y : M => TangentSpace 𝓘(ℝ, E') y)
      (_ : IsRiemannianManifold 𝓘(ℝ, E') M), IsLocalRiemannianIsometry I 𝓘(ℝ, E') q := by
  obtain ⟨i1, i2, i3, i4, h3, h4⟩ := hq.exists_riemannianMetric hs hσ L
  have := IsManifold.of_le (I := I) (M := N) (m := 1) (n := ∞) (by simp)
  have := IsManifold.of_le (I := 𝓘(ℝ, E')) (M := M) (m := 1) (n := ∞) (by simp)
  refine ⟨i1, i2, i3, i4, h3.isRiemannianManifold hs (fun x => ⟨hq.localInverseAt x,
    hq.localInverseAt_apply_self, (h4 x).of_le (by simp), ?_⟩) h1 h2, h3⟩
  filter_upwards [(hq.localInverseAt x).open_source.mem_nhds
    hq.apply_self_mem_localInverseAt_source] with z hz
  exact hq.apply_localInverseAt_of_mem hz

/-- An open map between metric spaces that preserves the distance on small balls is a local
homeomorphism. -/
theorem isLocalHomeomorph_of_isometry_ball {N M : Type*} [PseudoMetricSpace N] [MetricSpace M]
    [T0Space N] {q : N → M} (ho : IsOpenMap q)
    (h : ∀ x, ∃ r > 0, ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r, dist (q y) (q z) = dist y z) :
    IsLocalHomeomorph q := by
  let := MetricSpace.ofT0PseudoMetricSpace N
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => ?_
  obtain ⟨r, hr, h⟩ := h x
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
  have h1 : Isometry ((Metric.ball x r).domRestrict q) :=
    Isometry.of_dist_eq fun y z => h y y.2 z z.2
  exact .of_isEmbedding_isOpenMap h1.isEmbedding (ho.domRestrict Metric.isOpen_ball)

/-- **A compact quotient of a Riemannian manifold with `Ric ≥ 0`** is a closed manifold with
`Ric ≥ 0`. -/
theorem IsLocalHomeomorph.isClosedRicciNonneg {N M : Type*} [PseudoEMetricSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
    [RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
    [MetricSpace M] [CompactSpace M] [ConnectedSpace M] {n : ℕ} {q : N → M}
    (hq : IsLocalHomeomorph q) (hs : Function.Surjective q) (hσ : HasIsometricTransitions I q)
    (hn : finrank ℝ E = n) (h1 : ∀ x y, edist (q x) (q y) ≤ edist x y)
    (h2 : ∀ x y c, edist (q x) (q y) < c → ∃ x' y', q x' = q x ∧ q y' = q y ∧ edist x' y' ≤ c)
    (hR : RicciNonneg I N) : IsClosedRicciNonneg n M := by
  obtain ⟨i1, i2, i3, i4, i5, h3⟩ := hq.exists_isRiemannianManifold hs hσ
    (ContinuousLinearEquiv.ofFinrankEq (by simp [hn]) : E ≃L[ℝ] EuclideanSpace ℝ (Fin n)) h1 h2
  exact ⟨inferInstance, inferInstance, i1, i2, i3, i4, i5, (h3.ricciNonneg_iff hs).2 hR⟩

end
