/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SmoothFlow
import Geomlib.Manifold.Riemannian.Divergence
import Geomlib.Manifold.Riemannian.Geodesic
import Mathlib.Analysis.ODE.ExistUnique

/-!
# The equation of geodesics in a chart

In a chart with the metric `g` the equation of geodesics is `ẍ = A(x, ẋ)` with
`g(A, v) = ½ (D_v g)(ẋ, ẋ) - (D_ẋ g)(ẋ, v)`. So the geodesics through points near a given point
are given by a smooth local flow, and a geodesic is determined by its point and its velocity at one
time.

## Main definitions

* `IsGeodesicOn γ s`: `γ` is a geodesic on the open set `s` of times.
* `geodesicAccel g y ξ`: the acceleration `A(y, ξ)` of the geodesics for the metric `g`.

## Main statements

* `IsParallelOn.hasDerivWithinAt_metricInChart`: `d/dt g(ẋ, v) = ½ (D_v g)(ẋ, ẋ)`.
* `isGeodesicOn_symm_comp_iff`, `isGeodesicOn_iff_chart`: the equation of geodesics in a chart.
* `exists_smooth_local_geodesics`: smooth families of geodesics in a chart.
* `IsGeodesicOn.eqOn`: a geodesic is determined on an interval by its point and its velocity at one
  time.
* `IsGeodesicOn.exists_glue`: geodesics on two intervals with a common point fit together.
* `IsGeodesicOn.comp_affine`, `IsGeodesic.comp_affine`: change of the time.
* `IsGeodesicOn.norm_velocity_eq`: a geodesic has constant speed.
-/

open Set Filter Module Bundle CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

/-! ### The acceleration -/

section accel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The acceleration of the geodesics in a chart with the metric `g`: `ẍ = A(x, ẋ)`, where
`g(A, v) = ½ (D_v g)(ẋ, ẋ) - (D_ẋ g)(ẋ, v)`. -/
def geodesicAccel (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y ξ : E) : E :=
  (g y).inverse ((2⁻¹ : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ ξ).comp
    ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ).comp (fderiv ℝ g y))) - fderiv ℝ g y ξ ξ)

variable {g : E → E →L[ℝ] E →L[ℝ] ℝ} {y ξ : E}

/-- The equation that defines the acceleration. -/
theorem apply_geodesicAccel (hg : (g y).IsInvertible) (v : E) :
    g y (geodesicAccel g y ξ) v = 2⁻¹ * fderiv ℝ g y v ξ ξ - fderiv ℝ g y ξ ξ v := by
  have h := (hg.inverse_apply_eq (y := (2⁻¹ : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ ξ).comp
    ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ).comp (fderiv ℝ g y))) - fderiv ℝ g y ξ ξ)
    (x := geodesicAccel g y ξ)).1 rfl
  rw [← h]
  rfl

/-- The acceleration is the only vector with `g(A, v) = ½ (D_v g)(ξ, ξ) - (D_ξ g)(ξ, v)`. -/
theorem eq_geodesicAccel (hg : (g y).IsInvertible) {a : E}
    (h : ∀ v, g y a v = 2⁻¹ * fderiv ℝ g y v ξ ξ - fderiv ℝ g y ξ ξ v) :
    a = geodesicAccel g y ξ := by
  obtain ⟨e, he⟩ := hg
  have h1 : Function.Injective (g y) := he ▸ e.injective
  refine h1 (ContinuousLinearMap.ext fun v => ?_)
  rw [h v, apply_geodesicAccel ⟨e, he⟩]

/-- For a constant metric the acceleration is `0`: the geodesics are lines. -/
theorem geodesicAccel_const (b : E →L[ℝ] E →L[ℝ] ℝ) (y ξ : E) :
    geodesicAccel (fun _ => b) y ξ = 0 := by
  simp [geodesicAccel]

/-- The acceleration is a smooth function of the point and the velocity. -/
theorem contDiffOn_geodesicAccel [CompleteSpace E] {O : Set E} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hinv : ∀ y ∈ O, (g y).IsInvertible) :
    ContDiffOn ℝ ∞ (fun z : E × E => geodesicAccel g z.1 z.2) (O ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : E × E => fderiv ℝ g z.1) (O ×ˢ univ) :=
    (hg.fderiv_of_isOpen hO (m := ∞) le_rfl).comp contDiffOn_fst fun z hz => hz.1
  have h0 : ContDiffOn ℝ ∞ (fun z : E × E => g z.1) (O ×ˢ univ) :=
    hg.comp contDiffOn_fst fun z hz => hz.1
  have h2 : ContDiffOn ℝ ∞ (fun z : E × E => (g z.1).inverse) (O ×ˢ univ) := fun z hz =>
    ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse) z
      (hinv z.1 hz.1).contDiffAt_map_inverse (h0 z hz)
  have h3 : ContDiffOn ℝ ∞ (fun z : E × E => z.2) (O ×ˢ univ) := contDiffOn_snd
  have h4 : ContDiffOn ℝ ∞ (fun z : E × E => ContinuousLinearMap.apply ℝ ℝ z.2) (O ×ˢ univ) :=
    (ContinuousLinearMap.contDiff _).comp_contDiffOn h3
  have h5 : ContDiffOn ℝ ∞ (fun z : E × E => ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) z.2)
      (O ×ˢ univ) := (ContinuousLinearMap.contDiff _).comp_contDiffOn h3
  exact h2.clm_apply (((h4.clm_comp (h5.clm_comp h1)).const_smul _).sub
    ((h1.clm_apply h3).clm_apply h3))

end accel

/-! ### Velocities -/

section velocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {c : OpenPartialHomeomorph M E}
  {γ γ' : ℝ → M} {t : ℝ}

/-- Velocities at equal points are compared as elements of the model space `E`. If they are equal,
then all functions on the tangent bundle have the same values. -/
theorem apply_tangent_congr {α : Type*} (Φ : ∀ x : M, TangentSpace I x → α) {x y : M} (h : x = y)
    {u : TangentSpace I x} {v : TangentSpace I y} (huv : (show E from u) = (show E from v)) :
    Φ x u = Φ y v := by
  subst h
  exact congrArg (Φ x) huv

/-- The velocities of two curves that agree near `t`. -/
theorem Filter.EventuallyEq.velocity_eq (h : γ =ᶠ[𝓝 t] γ') :
    (show E from velocity I γ t) = (show E from velocity I γ' t) := by
  have h1 : (mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] E) = mfderiv 𝓘(ℝ, ℝ) I γ' t := h.mfderiv_eq
  exact congrArg (fun L : ℝ →L[ℝ] E => L 1) h1

/-- The derivative of a curve in a chart is the image of the velocity. -/
theorem IsSmoothChart.hasDerivAt_comp_velocity (hc : IsSmoothChart I c)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (ht : γ t ∈ c.source) :
    HasDerivAt (c ∘ γ) (hc.mfderivEquiv ht (velocity I γ t)) t := by
  let L : ℝ →L[ℝ] E := (hc.mfderivEquiv ht : TangentSpace I (γ t) →L[ℝ] E).comp
    (mfderiv 𝓘(ℝ, ℝ) I γ t)
  have h : HasFDerivAt (c ∘ γ) L t :=
    ((hc.mdifferentiableAt ht).hasMFDerivAt.comp t hγ.hasMFDerivAt).hasFDerivAt
  exact h.hasDerivAt

/-- The velocity of a curve that is given in a chart. -/
theorem IsSmoothChart.velocity_symm_comp (hc : IsSmoothChart I c) {x : ℝ → E}
    (hx : DifferentiableAt ℝ x t) (hxt : x t ∈ c.target) :
    velocity I (fun t => c.symm (x t)) t = chartDerivSymm I c (x t) (deriv x t) := by
  have h1 := mfderiv_comp t (hc.mdifferentiableAt_symm hxt) hx.mdifferentiableAt
  have h2 := congrArg (fun L : ℝ →L[ℝ] TangentSpace I (c.symm (x t)) => L 1) h1
  refine h2.trans ?_
  rw [mfderiv_eq_fderiv]
  exact congrArg (mfderiv 𝓘(ℝ, E) I c.symm (x t))
    (fderiv_apply_one_eq_deriv (f := x) (x := t))

/-- The velocity of a curve at a point `x` is `v` if and only if the derivative in a chart is the
image of `v`. -/
theorem IsSmoothChart.velocity_eq_iff (hc : IsSmoothChart I c)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) {x : M} (hx : x ∈ c.source) (hγx : γ t = x)
    (v : TangentSpace I x) : (show E from velocity I γ t) = (show E from v) ↔
      deriv (c ∘ γ) t = hc.mfderivEquiv hx v := by
  subst hγx
  rw [(hc.hasDerivAt_comp_velocity hγ hx).deriv]
  exact (hc.mfderivEquiv hx).injective.eq_iff.symm

/-- Two curves have the same velocity at a common point if and only if the derivatives in a chart
are equal. -/
theorem IsSmoothChart.velocity_eq_velocity_iff (hc : IsSmoothChart I c)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) I γ' t)
    (ht : γ t ∈ c.source) (h : γ t = γ' t) :
    (show E from velocity I γ t) = (show E from velocity I γ' t) ↔
      deriv (c ∘ γ) t = deriv (c ∘ γ') t := by
  have ht' : γ' t ∈ c.source := h ▸ ht
  rw [hc.velocity_eq_iff hγ ht' h, (hc.hasDerivAt_comp_velocity hγ' ht').deriv]

end velocity

/-! ### The equation of geodesics in a chart -/

section chart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
  {x : ℝ → EuclideanSpace ℝ (Fin n)} {γ γ' : ℝ → M} {s s' : Set ℝ} {t : ℝ}

/-- The coordinate vector field of `v`, continued to a smooth field on the manifold. -/
theorem IsSmoothChart.exists_coordField' [T2Space M] (hc : IsSmoothChart (𝓡 n) c)
    (v : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ c.target) :
    ∃ X : ∀ x : M, TangentSpace (𝓡 n) x,
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) ∧
        ∀ᶠ z in 𝓝 y, X (c.symm z) = chartDerivSymm (𝓡 n) c z v := by
  classical
  let U : ∀ x : M, TangentSpace (𝓡 n) x := fun x =>
    if hx : x ∈ c.source then (hc.mfderivEquiv hx).symm v else 0
  have h1 : ∀ z ∈ c.target, fieldInChart (𝓡 n) c U z = v := fun z hz => by
    have h2 : U (c.symm z) = (hc.mfderivEquiv (c.map_target hz)).symm v :=
      dite_eq_left (c.map_target hz)
    rw [fieldInChart, h2]
    exact (hc.mfderivEquiv (c.map_target hz)).apply_symm_apply v
  have h3 : ContDiffOn ℝ ∞ (fieldInChart (𝓡 n) c U) c.target :=
    (contDiffOn_const (c := v)).congr h1
  have h4 := hc.contMDiffOn_of_fieldInChart h3 le_rfl
  obtain ⟨X, hX, hXU⟩ := exists_contMDiff_eventuallyEq (I := 𝓡 n) (x := c.symm y) (X := U) (by
    filter_upwards [c.open_source.mem_nhds (c.map_target hy)] with z hz
    exact h4.contMDiffAt (c.open_source.mem_nhds hz))
  refine ⟨X, hX, ?_⟩
  filter_upwards [(c.continuousAt_symm hy).eventually hXU, c.open_target.mem_nhds hy] with z hz hzt
  rw [hz, ← hc.chartDerivSymm_fieldInChart U hzt, h1 z hzt]

variable [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

/-- **The equation of geodesics in a chart**, with lower indices:
`d/dt g(ẋ, v) = ½ (D_v g)(ẋ, ẋ)`. -/
theorem IsParallelOn.hasDerivWithinAt_metricInChart [T2Space M] (hc : IsSmoothChart (𝓡 n) c)
    (hs : IsOpen s) (hx : DifferentiableOn ℝ x s) (hxt : MapsTo x s c.target)
    (h : IsParallelOn (𝓡 n) (fun t => c.symm (x t))
      (velocity (𝓡 n) fun t => c.symm (x t)) s) (ht : t ∈ s) (v : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun r => metricInChart (𝓡 n) c (x r) (deriv x r) v)
      (2⁻¹ * fderiv ℝ (fun z => metricInChart (𝓡 n) c z (deriv x t) (deriv x t)) (x t) v) t := by
  obtain ⟨X, hX, hXv⟩ := hc.exists_coordField' v (hxt ht)
  have hxd : ∀ r ∈ s, DifferentiableAt ℝ x r := fun r hr => (hx r hr).differentiableAt
    (hs.mem_nhds hr)
  have h1 := (h X hX t ht).hasDerivAt (hs.mem_nhds ht)
  have h2 : (fun r => metricInChart (𝓡 n) c (x r) (deriv x r) v) =ᶠ[𝓝 t] fun r =>
      (inner ℝ (velocity (𝓡 n) (fun t => c.symm (x t)) r) (X (c.symm (x r))) : ℝ) := by
    filter_upwards [(hxd t ht).continuousAt.eventually hXv, hs.mem_nhds ht] with r hr hrs
    rw [hr, hc.velocity_symm_comp (hxd r hrs) (hxt hrs), metricInChart_apply]
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  have h3 := hc.inner_leviCivitaConnection_self (hxt ht) (X := X)
    (hX.mdifferentiable (by simp) _) (deriv x t)
  have h4 : fieldInChart (𝓡 n) c X =ᶠ[𝓝 (x t)] fun _ => v := by
    filter_upwards [hXv, c.open_target.mem_nhds (hxt ht)] with z hz hzt
    rw [fieldInChart, hz]
    exact hc.mfderiv_chartDerivSymm hzt v
  rw [h4.fderiv_eq, h4.self_of_nhds] at h3
  rw [hc.velocity_symm_comp (hxd t ht) (hxt ht), real_inner_comm, h3]
  simp

/-- A geodesic on an open set `s` of times. -/
def IsGeodesicOn (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ s ∧ IsParallelOn (𝓡 n) γ (velocity (𝓡 n) γ) s

theorem isGeodesicOn_univ : IsGeodesicOn (n := n) γ univ ↔ IsGeodesic (𝓡 n) γ := by
  rw [IsGeodesicOn, IsGeodesic, contMDiffOn_univ]

theorem IsGeodesicOn.mono (h : IsGeodesicOn (n := n) γ s) (hs : s' ⊆ s) :
    IsGeodesicOn (n := n) γ s' := ⟨h.1.mono hs, h.2.mono hs⟩

theorem IsGeodesic.isGeodesicOn (h : IsGeodesic (𝓡 n) γ) (s : Set ℝ) :
    IsGeodesicOn (n := n) γ s := (isGeodesicOn_univ.2 h).mono (subset_univ s)

theorem IsGeodesicOn.contMDiffAt (h : IsGeodesicOn (n := n) γ s) (hs : IsOpen s) (ht : t ∈ s) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ t := h.1.contMDiffAt (hs.mem_nhds ht)

theorem IsGeodesicOn.mdifferentiableAt (h : IsGeodesicOn (n := n) γ s) (hs : IsOpen s)
    (ht : t ∈ s) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t :=
  (h.contMDiffAt hs ht).mdifferentiableAt (by simp)

/-- A curve that agrees with a geodesic on an open set of times is a geodesic there. -/
theorem IsGeodesicOn.congr (h : IsGeodesicOn (n := n) γ s) (hs : IsOpen s) (hγ : EqOn γ' γ s) :
    IsGeodesicOn (n := n) γ' s := by
  refine ⟨h.1.congr hγ, fun X hX t ht => ?_⟩
  have h1 : ∀ r ∈ s, γ' =ᶠ[𝓝 r] γ := fun r hr => hγ.eventuallyEq_of_mem (hs.mem_nhds hr)
  have h2 : ∀ r ∈ s, (inner ℝ (velocity (𝓡 n) γ' r) (X (γ' r)) : ℝ) =
      inner ℝ (velocity (𝓡 n) γ r) (X (γ r)) := fun r hr =>
    apply_tangent_congr (I := 𝓡 n) (fun y u => (inner ℝ u (X y) : ℝ)) (hγ hr) (h1 r hr).velocity_eq
  refine ((h.2 X hX t ht).congr h2 (h2 t ht)).congr_deriv ?_
  exact (apply_tangent_congr (I := 𝓡 n) (fun y u =>
    (inner ℝ u (leviCivitaConnection (𝓡 n) M X y u) : ℝ)) (hγ ht) (h1 t ht).velocity_eq).symm

/-- A geodesic on each of the open sets `s i` is a geodesic on their union. -/
theorem IsGeodesicOn.iUnion {ι : Sort*} {s : ι → Set ℝ} (hs : ∀ i, IsOpen (s i))
    (h : ∀ i, IsGeodesicOn (n := n) γ (s i)) : IsGeodesicOn (n := n) γ (⋃ i, s i) := by
  constructor
  · intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.1 ht
    exact ((h i).contMDiffAt (hs i) hi).contMDiffWithinAt
  · intro X hX t ht
    obtain ⟨i, hi⟩ := mem_iUnion.1 ht
    exact (((h i).2 X hX t hi).hasDerivAt ((hs i).mem_nhds hi)).hasDerivWithinAt

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] in
private theorem fderiv_apply_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E} (hg : DifferentiableAt ℝ g y) (a b v : E) :
    fderiv ℝ (fun z => g z a b) y v = fderiv ℝ g y v a b := by
  have h := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const a y)).clm_apply (hasFDerivAt_const b y)
  rw [h.fderiv]
  simp

/-- **The equation of geodesics in a chart**, for a curve that is given in the chart. -/
theorem isGeodesicOn_symm_comp_iff [T2Space M] (hc : IsSmoothChart (𝓡 n) c) (hs : IsOpen s)
    (hxt : MapsTo x s c.target) : IsGeodesicOn (n := n) (fun t => c.symm (x t)) s ↔
      ContDiffOn ℝ ∞ x s ∧ ∀ t ∈ s, HasDerivAt (deriv x)
        (geodesicAccel (metricInChart (𝓡 n) c) (x t) (deriv x t)) t := by
  set g := metricInChart (𝓡 n) c with hgdef
  have hg : ContDiffOn ℝ ∞ g c.target :=
    isContDiffMetric_of_isContMDiffRiemannianBundle le_rfl c hc
  have hgd : ∀ t ∈ s, DifferentiableAt ℝ g (x t) := fun t ht =>
    (hg.contDiffAt (c.open_target.mem_nhds (hxt ht))).differentiableAt (by simp)
  -- the product rule for `g(ẋ, v)`
  have hprod : ContDiffOn ℝ ∞ x s → ∀ t ∈ s, ∀ {a : EuclideanSpace ℝ (Fin n)},
      HasDerivAt (deriv x) a t → HasDerivAt (fun r => g (x r) (deriv x r))
        (fderiv ℝ g (x t) (deriv x t) (deriv x t) + g (x t) a) t := fun hx t ht a ha =>
    ((hgd t ht).hasFDerivAt.comp_hasDerivAt t
      ((hx.contDiffAt (hs.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt).clm_apply ha
  constructor
  · intro h
    have hx : ContDiffOn ℝ ∞ x s := by
      refine contMDiffOn_iff_contDiffOn.1 ((hc.contMDiffOn.comp h.1 fun t ht =>
        c.map_target (hxt ht)).congr fun t ht => (c.right_inv (hxt ht)).symm)
    refine ⟨hx, fun t ht => ?_⟩
    have h1 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
      (((hx.deriv_of_isOpen hs (m := ∞) le_rfl).contDiffAt (hs.mem_nhds ht)).differentiableAt
        (by simp)).hasDerivAt
    refine h1.congr_deriv (eq_geodesicAccel (hc.isInvertible_metricInChart (hxt ht)) fun v => ?_)
    have h2 := (hprod hx t ht h1).clm_apply (hasDerivAt_const t v)
    have h3 := h2.unique (h.2.hasDerivWithinAt_metricInChart hc hs
      (hx.differentiableOn (by simp)) hxt ht v)
    rw [fderiv_apply_apply (hgd t ht)] at h3
    simp only [map_zero, add_zero, _root_.add_apply] at h3
    linarith
  · rintro ⟨hx, h⟩
    refine ⟨hc.contMDiffOn_symm.comp (contMDiffOn_iff_contDiffOn.2 hx) hxt, fun X hX t ht => ?_⟩
    have hxd : ∀ r ∈ s, DifferentiableAt ℝ x r := fun r hr =>
      (hx.contDiffAt (hs.mem_nhds hr)).differentiableAt (by simp)
    set ξ := fieldInChart (𝓡 n) c X with hξ
    have hξd : DifferentiableAt ℝ ξ (x t) := ((hX.contDiffOn_fieldInChart hc le_rfl).contDiffAt
      (c.open_target.mem_nhds (hxt ht))).differentiableAt (by simp)
    have h1 : (fun r => (inner ℝ (velocity (𝓡 n) (fun t => c.symm (x t)) r)
        (X (c.symm (x r))) : ℝ)) =ᶠ[𝓝 t] fun r => g (x r) (deriv x r) (ξ (x r)) := by
      filter_upwards [hs.mem_nhds ht] with r hr
      rw [hc.velocity_symm_comp (hxd r hr) (hxt hr), hgdef, metricInChart_apply, hξ,
        hc.chartDerivSymm_fieldInChart X (hxt hr)]
    have h2 := (hprod hx t ht (h t ht)).clm_apply
      (hξd.hasFDerivAt.comp_hasDerivAt t (hxd t ht).hasDerivAt)
    refine ((h2.congr_of_eventuallyEq h1).congr_deriv ?_).hasDerivWithinAt
    have h3 := hc.inner_leviCivitaConnection_self (hxt ht) (X := X)
      (hX.mdifferentiable (by simp) _) (deriv x t)
    rw [hc.velocity_symm_comp (hxd t ht) (hxt ht), real_inner_comm, h3, ← hgdef, ← hξ,
      fderiv_apply_apply (hgd t ht), hgdef,
      metricInChart_comm c (x t) (fderiv ℝ ξ (x t) (deriv x t)), ← hgdef, _root_.add_apply,
      apply_geodesicAccel (g := g) (hc.isInvertible_metricInChart (hxt ht)), Function.comp_apply]
    ring

/-- **The equation of geodesics in a chart.** -/
theorem isGeodesicOn_iff_chart [T2Space M] {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hc : IsSmoothChart (𝓡 n) c) {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s)
    (hγ : MapsTo γ s c.source) : IsGeodesicOn (n := n) γ s ↔
      ContDiffOn ℝ ∞ (c ∘ γ) s ∧ ∀ t ∈ s, HasDerivAt (deriv (c ∘ γ))
        (geodesicAccel (metricInChart (𝓡 n) c) (c (γ t)) (deriv (c ∘ γ) t)) t := by
  have h1 : EqOn (fun t => c.symm ((c ∘ γ) t)) γ s := fun t ht => c.left_inv (hγ ht)
  have h2 := isGeodesicOn_symm_comp_iff hc hs (x := c ∘ γ) fun t ht => c.map_source (hγ ht)
  exact ⟨fun h => h2.1 (h.congr hs h1), fun h => (h2.2 h).congr hs h1.symm⟩

end chart

section local_theory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

/-! ### Smooth families of geodesics -/

/-- The vector field `(x, ξ) ↦ (ξ, A(x, ξ))` of the geodesic flow in a chart is smooth. -/
private theorem contDiffOn_geodesicField {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hc : IsSmoothChart (𝓡 n) c) :
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (z.2, geodesicAccel (metricInChart (𝓡 n) c) z.1 z.2)) (c.target ×ˢ univ) :=
  contDiffOn_snd.prodMk (contDiffOn_geodesicAccel c.open_target
    (isContDiffMetric_of_isContMDiffRiemannianBundle le_rfl c hc)
    fun _ hy => hc.isInvertible_metricInChart hy)

/-- **Smooth local geodesics**: in a chart, near the point and the velocity `z₀`. -/
theorem exists_smooth_local_geodesics [T2Space M]
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hc : IsSmoothChart (𝓡 n) c)
    {z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z₀.1 ∈ c.target) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)), IsOpen U ∧ z₀ ∈ U ∧
      ∃ δ > 0, ∃ φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ →
        EuclideanSpace ℝ (Fin n), ContDiffOn ℝ ∞ φ (U ×ˢ Ioo (-δ) δ) ∧ ∀ z ∈ U,
          (∀ t ∈ Ioo (-δ) δ, φ (z, t) ∈ c.target) ∧ φ (z, 0) = z.1 ∧
          deriv (fun t => φ (z, t)) 0 = z.2 ∧
          IsGeodesicOn (n := n) (fun t => c.symm (φ (z, t))) (Ioo (-δ) δ) := by
  obtain ⟨U, hU, hzU, δ, hδ, ψ, hψ, h⟩ := exists_contDiffOn_flow (c.open_target.prod isOpen_univ)
    (contDiffOn_geodesicField hc) (x₀ := z₀) ⟨hz, mem_univ _⟩
  refine ⟨U, hU, hzU, δ, hδ, fun w => (ψ w).1, contDiff_fst.comp_contDiffOn hψ, fun z hzU => ?_⟩
  obtain ⟨h0, h1⟩ := h z hzU
  have h2 : ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun r => (ψ (z, r)).1) (ψ (z, t)).2 t := fun t ht =>
    (h1 t ht).2.fst
  have h3 : ∀ t ∈ Ioo (-δ) δ, ψ (z, t) ∈ c.target ×ˢ univ := fun t ht => (h1 t ht).1
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  refine ⟨fun t ht => (h3 t ht).1, congrArg Prod.fst h0, ?_, ?_⟩
  · rw [(h2 0 h0δ).deriv, h0]
  · refine (isGeodesicOn_symm_comp_iff hc isOpen_Ioo fun t ht => (h3 t ht).1).2 ⟨?_, fun t ht => ?_⟩
    · exact contDiff_fst.comp_contDiffOn (hψ.comp (contDiff_prodMk_right z).contDiffOn
        fun t ht => ⟨hzU, ht⟩)
    · have h4 : deriv (fun r => (ψ (z, r)).1) =ᶠ[𝓝 t] fun r => (ψ (z, r)).2 := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using (h2 r hr).deriv
      rw [h4.self_of_nhds]
      have h5 : HasDerivAt (fun r => (ψ (z, r)).2)
        (geodesicAccel (metricInChart (𝓡 n) c) (ψ (z, t)).1 (ψ (z, t)).2) t := (h1 t ht).2.snd
      exact h5.congr_of_eventuallyEq h4

/-! ### Uniqueness, gluing, change of the time -/

/-- Two geodesics with the same point and the same derivative in a chart at the time `t` agree near
`t`. -/
theorem IsGeodesicOn.eventuallyEq_of_chart [T2Space M]
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hc : IsSmoothChart (𝓡 n) c)
    {γ₁ γ₂ : ℝ → M} {s : Set ℝ} {t : ℝ} (hs : IsOpen s) (h₁ : IsGeodesicOn (n := n) γ₁ s)
    (h₂ : IsGeodesicOn (n := n) γ₂ s) (ht : t ∈ s) (hp : γ₁ t = γ₂ t) (hpc : γ₁ t ∈ c.source)
    (hd : deriv (c ∘ γ₁) t = deriv (c ∘ γ₂) t) : γ₁ =ᶠ[𝓝 t] γ₂ := by
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun z =>
    (z.2, geodesicAccel (metricInChart (𝓡 n) c) z.1 z.2)
  let y : (ℝ → M) → ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun γ r =>
    (c (γ r), deriv (c ∘ γ) r)
  -- both curves solve the equation near `t`
  have key : ∀ {γ : ℝ → M}, IsGeodesicOn (n := n) γ s → γ t ∈ c.source →
      ∀ᶠ r in 𝓝 t, γ r ∈ c.source ∧ HasDerivAt (y γ) (Φ (y γ r)) r := by
    intro γ hγ hγt
    have h1 : γ ⁻¹' c.source ∈ 𝓝 t :=
      (hγ.contMDiffAt hs ht).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hγt)
    obtain ⟨u, hu, huo, htu⟩ := mem_nhds_iff.1 (inter_mem h1 (hs.mem_nhds ht))
    obtain ⟨h2, h3⟩ := (isGeodesicOn_iff_chart hc huo fun r hr => (hu hr).1).1
      (hγ.mono fun r hr => (hu hr).2)
    filter_upwards [huo.mem_nhds htu] with r hr
    exact ⟨(hu hr).1, (((h2.contDiffAt (huo.mem_nhds hr)).differentiableAt
      (by simp)).hasDerivAt).prodMk (h3 r hr)⟩
  have hpc' : γ₂ t ∈ c.source := hp ▸ hpc
  have hy : y γ₁ t = y γ₂ t := Prod.ext (congrArg c hp) hd
  have hΦ : ContDiffAt ℝ 1 Φ (y γ₁ t) := ((contDiffOn_geodesicField hc).contDiffAt
    ((c.open_target.prod isOpen_univ).mem_nhds ⟨c.map_source hpc, mem_univ _⟩)).of_le (by simp)
  obtain ⟨K, u, hu, hK⟩ := hΦ.exists_lipschitzOnWith
  have h1 := key h₁ hpc
  have h2 := key h₂ hpc'
  have h3 : y γ₁ =ᶠ[𝓝 t] y γ₂ := by
    refine ODE_solution_unique_of_eventually (v := fun _ => Φ) (s := fun _ => u) (K := K)
      (.of_forall fun _ => hK) ((h1.mono fun r hr => hr.2).and ?_)
      ((h2.mono fun r hr => hr.2).and ?_) hy
    · exact h1.self_of_nhds.2.continuousAt.eventually hu
    · refine h2.self_of_nhds.2.continuousAt.eventually ?_
      rwa [hy] at hu
  filter_upwards [h1, h2, h3] with r hr1 hr2 hr3
  exact c.injOn hr1.1 hr2.1 (congrArg Prod.fst hr3)

/-- **A geodesic is determined on an interval by its point and its velocity at one time.** The
tangent spaces at the two equal points are the same vector space for Lean, so the velocities can be
compared. -/
theorem IsGeodesicOn.eqOn [T2Space M] {γ₁ γ₂ : ℝ → M} {a b t₀ : ℝ}
    (h₁ : IsGeodesicOn (n := n) γ₁ (Ioo a b)) (h₂ : IsGeodesicOn (n := n) γ₂ (Ioo a b))
    (ht : t₀ ∈ Ioo a b) (hp : γ₁ t₀ = γ₂ t₀)
    (hv : (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ₁ t₀) =
      (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ₂ t₀)) : EqOn γ₁ γ₂ (Ioo a b) := by
  -- the open set of the times near which the geodesics agree
  let T : Set ℝ := {t | γ₁ =ᶠ[𝓝 t] γ₂}
  have hT : IsOpen T := isOpen_iff_mem_nhds.2 fun t ht => eventually_eventually_nhds.2 ht
  have h0 : t₀ ∈ T := by
    have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) (γ₁ t₀)
    have hxc := mem_interiorChartAt_source (I := 𝓡 n) (γ₁ t₀)
    refine h₁.eventuallyEq_of_chart hc isOpen_Ioo h₂ ht hp hxc ?_
    exact (hc.velocity_eq_velocity_iff (h₁.mdifferentiableAt isOpen_Ioo ht)
      (h₂.mdifferentiableAt isOpen_Ioo ht) hxc hp).1 hv
  have h3 : Ioo a b ⊆ T := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset hT ⟨t₀, ht, h0⟩ ?_
    rintro t ⟨htT, hts⟩
    -- the derivatives in a chart at the point `γ₁ t` are continuous
    have hf : ∃ᶠ r in 𝓝 t, r ∈ T := mem_closure_iff_frequently.1 htT
    have hpt : γ₁ t = γ₂ t := by
      have h4 := (h₁.contMDiffAt isOpen_Ioo hts).continuousAt
      have h5 := (h₂.contMDiffAt isOpen_Ioo hts).continuousAt
      by_contra hne
      exact hf (((h4.ne_iff_eventually_ne h5).1 hne).mono fun r hr hrT => hr hrT.self_of_nhds)
    have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) (γ₁ t)
    have hxc := mem_interiorChartAt_source (I := 𝓡 n) (γ₁ t)
    set c := interiorChartAt (𝓡 n) (γ₁ t)
    have hcont : ∀ {γ : ℝ → M}, IsGeodesicOn (n := n) γ (Ioo a b) → γ t ∈ c.source →
        ContinuousAt (deriv (c ∘ γ)) t := by
      intro γ hγ hγt
      have h4 : ContDiffAt ℝ ∞ (c ∘ γ) t := ((hc.contMDiffOn.contMDiffAt
        (c.open_source.mem_nhds hγt)).comp t (hγ.contMDiffAt isOpen_Ioo hts)).contDiffAt
      have h5 : ContinuousAt (fun r => fderiv ℝ (c ∘ γ) r 1) t :=
        (h4.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
      simpa only [fderiv_apply_one_eq_deriv] using h5
    refine h₁.eventuallyEq_of_chart hc isOpen_Ioo h₂ hts hpt hxc ?_
    by_contra hne
    refine hf ((((hcont h₁ hxc).ne_iff_eventually_ne (hcont h₂ (hpt ▸ hxc))).1 hne).mono
      fun r hr hrT => hr ?_)
    exact (hrT.fun_comp c).deriv_eq
  exact fun t ht => (h3 ht).self_of_nhds

/-- Geodesics on two intervals with a common point fit together. -/
theorem IsGeodesicOn.exists_glue [T2Space M] {γ₁ γ₂ : ℝ → M} {a b c d t₀ : ℝ}
    (h₁ : IsGeodesicOn (n := n) γ₁ (Ioo a b)) (h₂ : IsGeodesicOn (n := n) γ₂ (Ioo c d))
    (ht : t₀ ∈ Ioo a b ∩ Ioo c d) (hp : γ₁ t₀ = γ₂ t₀)
    (hv : (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ₁ t₀) =
      (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ₂ t₀)) :
    ∃ γ : ℝ → M, IsGeodesicOn (n := n) γ (Ioo a b ∪ Ioo c d) ∧ EqOn γ γ₁ (Ioo a b) ∧
      EqOn γ γ₂ (Ioo c d) := by
  classical
  have h3 : EqOn γ₁ γ₂ (Ioo a b ∩ Ioo c d) := by
    rw [Ioo_inter_Ioo] at ht ⊢
    exact (h₁.mono (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _))).eqOn
      (h₂.mono (Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _))) ht hp hv
  have h4 : EqOn ((Ioo a b).piecewise γ₁ γ₂) γ₁ (Ioo a b) := piecewise_eqOn _ _ _
  have h5 : EqOn ((Ioo a b).piecewise γ₁ γ₂) γ₂ (Ioo c d) := fun t ht => by
    by_cases h : t ∈ Ioo a b
    · rw [piecewise_eq_of_mem _ _ _ h, h3 ⟨h, ht⟩]
    · exact piecewise_eq_of_notMem _ _ _ h
  refine ⟨(Ioo a b).piecewise γ₁ γ₂, ?_, h4, h5⟩
  rw [union_eq_iUnion]
  refine IsGeodesicOn.iUnion (fun i => by cases i <;> exact isOpen_Ioo) fun i => ?_
  cases i
  · exact h₂.congr isOpen_Ioo h5
  · exact h₁.congr isOpen_Ioo h4

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- The velocity of `t ↦ γ(a t + b)`. -/
theorem velocity_comp_affine {γ : ℝ → M} {a b t : ℝ}
    (h : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ (a * t + b)) :
    velocity (𝓡 n) (fun t => γ (a * t + b)) t = a • velocity (𝓡 n) γ (a * t + b) := by
  have h1 : HasDerivAt (fun t : ℝ => a * t + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have h2 := mfderiv_comp t h h1.differentiableAt.mdifferentiableAt
  have h3 := congrArg (fun L : ℝ →L[ℝ] TangentSpace (𝓡 n) (γ (a * t + b)) => L 1) h2
  refine h3.trans ?_
  have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => a * t + b) t (1 : ℝ) = a • (1 : ℝ) := by
    rw [mfderiv_eq_fderiv, smul_eq_mul, mul_one]
    exact (fderiv_apply_one_eq_deriv (f := fun t : ℝ => a * t + b)).trans h1.deriv
  refine (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (a * t + b)) h4).trans ?_
  exact map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (a * t + b)) a (1 : ℝ)

/-- **Change of the time**: `t ↦ γ(a t + b)`. -/
theorem IsGeodesicOn.comp_affine {γ : ℝ → M} {s : Set ℝ} (h : IsGeodesicOn (n := n) γ s)
    (hs : IsOpen s) (a b : ℝ) :
    IsGeodesicOn (n := n) (fun t => γ (a * t + b)) ((fun t => a * t + b) ⁻¹' s) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => a * t + b := by fun_prop
  refine ⟨h.1.comp h1.contMDiff.contMDiffOn fun t ht => ht, fun X hX t ht => ?_⟩
  have h2 : ∀ r ∈ (fun t => a * t + b) ⁻¹' s,
      velocity (𝓡 n) (fun t => γ (a * t + b)) r = a • velocity (𝓡 n) γ (a * r + b) :=
    fun r hr => velocity_comp_affine (h.mdifferentiableAt hs hr)
  have h3 : HasDerivAt (fun t : ℝ => a * t + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have h4 := ((((h.2 X hX _ ht).hasDerivAt (hs.mem_nhds ht)).comp t h3).const_mul a)
  refine (h4.hasDerivWithinAt.congr (fun r hr => ?_) ?_).congr_deriv ?_
  · rw [h2 r hr, real_inner_smul_left]
    rfl
  · rw [h2 t ht, real_inner_smul_left]
    rfl
  · rw [h2 t ht, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring

/-- **Change of the time**: `t ↦ γ(a t + b)`. -/
theorem IsGeodesic.comp_affine {γ : ℝ → M} (h : IsGeodesic (𝓡 n) γ) (a b : ℝ) :
    IsGeodesic (𝓡 n) fun t => γ (a * t + b) :=
  isGeodesicOn_univ.1 ((isGeodesicOn_univ.2 h).comp_affine isOpen_univ a b)

/-- **A geodesic has constant speed.** -/
theorem IsGeodesicOn.norm_velocity_eq [T2Space M] {γ : ℝ → M} {a b t t' : ℝ}
    (h : IsGeodesicOn (n := n) γ (Ioo a b)) (ht : t ∈ Ioo a b) (ht' : t' ∈ Ioo a b) :
    ‖velocity (𝓡 n) γ t‖ = ‖velocity (𝓡 n) γ t'‖ := by
  have h1 : ∀ r ∈ Ioo a b, HasDerivAt
      (fun r => (inner ℝ (velocity (𝓡 n) γ r) (velocity (𝓡 n) γ r) : ℝ)) 0 r := fun r hr =>
    (h.2.hasDerivWithinAt_inner h.2 (h.mdifferentiableAt isOpen_Ioo hr) hr).hasDerivAt
      (isOpen_Ioo.mem_nhds hr)
  have h2 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (h1 r hr).differentiableAt.differentiableWithinAt) (fun r hr => (h1 r hr).deriv)
    ht ht'
  simp only [real_inner_self_eq_norm_sq] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

end local_theory

end
