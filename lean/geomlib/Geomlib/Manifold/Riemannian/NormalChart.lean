/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SmoothInverse
import Geomlib.Manifold.Riemannian.GeodesicEquation
import Geomlib.Manifold.Riemannian.PolarCoordinates
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# The lemma of Gauss and normal charts

`e` is the exponential map at `p`, in the sense of `IsExpAt`. No completeness is used. Where the
Jacobian of `e` is not `0`, a local inverse of `e` is a chart, a *normal chart*. In such a chart the
function `f = ½ |e⁻¹|²` has the gradient `y ↦ y`, so its Hessian is the radial derivative of the
metric, and its Laplacian the radial derivative of the density.

## Main definitions

* `IsHalfSq e w f`: `f` is a smooth function on the manifold with `f (e y) = ½ |y|²` for `y` near
  `w`.

## Main statements

* `jacobianAt_pos_iff_injective`: the Jacobian is positive where the differential is injective.
* `hasDerivAt_inner_mfderiv_of_isGeodesic`: the first variation of a family of geodesics.
* `IsExpAt.inner_mfderiv`: **the lemma of Gauss**, `⟪de_w w, de_w u⟫ = ⟪w, u⟫`.
* `IsExpAt.mfderiv_zero`, `IsExpAt.jacobianAt_zero`: the differential at `0` is the identity.
* `ContMDiff.exists_chart_of_jacobianAt_pos`: a local inverse of a smooth map is a chart, where the
  Jacobian is not `0`; `IsExpAt.exists_normalChart`: normal charts.
* `ContMDiff.exists_injOn_of_jacobianAt_pos`: there the map is injective near the point.
* `ContMDiff.exists_comp_eventuallyEq`: the function `F ∘ e⁻¹`, continued to the manifold.
* `ContMDiff.divAt_eq_trace_add`: `div X = tr DA + D(log J)(A)` for a vector field `X = de(A)`.
* `IsExpAt.exists_isHalfSq`: the function `½ |e⁻¹|²`, continued to the manifold.
* `IsHalfSq.gradAt_eq`, `IsHalfSq.eikonal`: its gradient is the radial field, `|∇f|² = 2 f`.
* `IsHalfSq.hasDerivAt_norm_sq`: its Hessian.
* `IsHalfSq.hasDerivAt_log_jacobianAt`: its Laplacian is the radial derivative of `log J`, plus `n`.
* `isHalfSq_vectorSpace`: in a Euclidean space it is `½ |x - p|²`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Chapter 3.
-/

open Set Filter Module Bundle CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

/-! ### Smooth maps from a tangent space, and the lemma of Gauss -/

section smooth_map

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  {p : M} {e : TangentSpace (𝓡 n) p → M} {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

omit [IsManifold (𝓡 n) ∞ M] in
/-- A smooth map from a tangent space is smooth in a smooth chart. -/
theorem contDiffAt_chart_comp_self (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    (hc : IsSmoothChart (𝓡 n) c) {w : TangentSpace (𝓡 n) p} (hw : e w ∈ c.source) :
    ContDiffAt ℝ ∞ (c ∘ e) w :=
  ((hc.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hw)).comp w (he w)).contDiffAt

omit [IsManifold (𝓡 n) ∞ M] in
/-- The differential of a smooth map from a tangent space, in a smooth chart. -/
theorem fderiv_chart_comp_self (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    (hc : IsSmoothChart (𝓡 n) c) {w : TangentSpace (𝓡 n) p} (hw : e w ∈ c.source)
    (u : TangentSpace (𝓡 n) p) : fderiv ℝ (c ∘ e) w u =
      hc.mfderivEquiv hw (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u) := by
  have h3 := mfderiv_comp w (hc.mdifferentiableAt hw) (he.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h3
  exact congrArg (fun L : TangentSpace (𝓡 n) p →L[ℝ] EuclideanSpace ℝ (Fin n) => L u) h3

omit [IsManifold (𝓡 n) ∞ M] in
/-- The scalar product of the images of two vectors, in a smooth chart. -/
theorem metricInChart_fderiv_chart_comp (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    (hc : IsSmoothChart (𝓡 n) c) {w : TangentSpace (𝓡 n) p} (hw : e w ∈ c.source)
    (u v : TangentSpace (𝓡 n) p) :
    metricInChart (𝓡 n) c ((c ∘ e) w) (fderiv ℝ (c ∘ e) w u) (fderiv ℝ (c ∘ e) w v) =
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u)
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w v) := by
  rw [fderiv_chart_comp_self he hc hw, fderiv_chart_comp_self he hc hw, Function.comp_apply,
    metricInChart_apply_chart hc hw, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The differential of a smooth map on smooth fields is smooth. -/
theorem contMDiff_mfderiv_apply (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    {A : TangentSpace (𝓡 n) p → TangentSpace (𝓡 n) p} (hA : ContDiff ℝ ∞ A) :
    ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n).tangent ∞ (fun w : TangentSpace (𝓡 n) p =>
      (⟨e w, mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w (A w)⟩ : TangentBundle (𝓡 n) M)) := by
  have h1 : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) 𝓘(ℝ, TangentSpace (𝓡 n) p).tangent ∞
      (fun w : TangentSpace (𝓡 n) p =>
        (⟨w, A w⟩ : TangentBundle 𝓘(ℝ, TangentSpace (𝓡 n) p) (TangentSpace (𝓡 n) p))) :=
    contMDiff_vectorSpace_iff_contDiff.2 hA
  exact (he.contMDiff_tangentMap (m := ∞) le_rfl).comp h1

/-- The scalar product of the images of two smooth fields is smooth. -/
theorem contDiff_inner_mfderiv [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]
    (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    {A B : TangentSpace (𝓡 n) p → TangentSpace (𝓡 n) p} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ fun w : TangentSpace (𝓡 n) p =>
      (inner ℝ (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w (A w))
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w (B w)) : ℝ) :=
  (ContMDiff.inner_bundle (contMDiff_mfderiv_apply he hA) (contMDiff_mfderiv_apply he hB)).contDiff

omit [IsManifold (𝓡 n) ∞ M] in
/-- The Jacobian is positive exactly where the differential is injective. -/
theorem jacobianAt_pos_iff_injective (e : TangentSpace (𝓡 n) p → M) (w : TangentSpace (𝓡 n) p) :
    0 < jacobianAt (𝓡 n) e w ↔
      Function.Injective (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w) := by
  classical
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)
  let L := mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w
  let v : Fin (finrank ℝ (TangentSpace (𝓡 n) p)) → TangentSpace (𝓡 n) (e w) := fun i => L (b i)
  have h1 : jacobianAt (𝓡 n) e w = √(Matrix.gram ℝ v).det := rfl
  have h2 : 0 ≤ (Matrix.gram ℝ v).det := (Matrix.posSemidef_gram ℝ v).det_nonneg
  rw [h1, Real.sqrt_pos, h2.lt_iff_ne', Matrix.det_gram_ne_zero_iff_linearIndependent]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h3 : Submodule.span ℝ (range b) = ⊤ := by rw [← b.coe_toBasis, b.toBasis.span_eq]
    exact LinearMap.injective_of_linearIndependent (f := L.toLinearMap) (v := b) h3 h
  · exact b.orthonormal.linearIndependent.map' L.toLinearMap (LinearMap.ker_eq_bot.2 h)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The velocity of the curve `t ↦ e (t v)`. -/
theorem velocity_smul (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    (v : TangentSpace (𝓡 n) p) (t : ℝ) : velocity (𝓡 n) (fun t : ℝ => e (t • v)) t =
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) v := by
  have h1 : HasDerivAt (fun t : ℝ => t • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have h2 := mfderiv_comp t (g := e) (f := fun t : ℝ => t • v) (I' := 𝓘(ℝ, TangentSpace (𝓡 n) p))
    (he.mdifferentiableAt (by simp)) h1.differentiableAt.mdifferentiableAt
  refine (congrArg (fun L : ℝ →L[ℝ] TangentSpace (𝓡 n) (e (t • v)) => L 1) h2).trans ?_
  rw [mfderiv_eq_fderiv]
  exact congrArg (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v))
    ((fderiv_apply_one_eq_deriv (f := fun t : ℝ => t • v) (x := t)).trans h1.deriv)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The velocity of the curve `t ↦ e (w + t v)`. -/
theorem velocity_add_smul (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    (w v : TangentSpace (𝓡 n) p) (t : ℝ) : velocity (𝓡 n) (fun t : ℝ => e (w + t • v)) t =
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (w + t • v) v := by
  have h1 : HasDerivAt (fun t : ℝ => w + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add w
  have h2 := mfderiv_comp t (g := e) (f := fun t : ℝ => w + t • v)
    (I' := 𝓘(ℝ, TangentSpace (𝓡 n) p)) (he.mdifferentiableAt (by simp))
    h1.differentiableAt.mdifferentiableAt
  refine (congrArg (fun L : ℝ →L[ℝ] TangentSpace (𝓡 n) (e (w + t • v)) => L 1) h2).trans ?_
  rw [mfderiv_eq_fderiv]
  exact congrArg (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (w + t • v))
    ((fderiv_apply_one_eq_deriv (f := fun t : ℝ => w + t • v) (x := t)).trans h1.deriv)

end smooth_map

section calculus

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The computation in the first variation of a family of geodesics: `ψ` is a map in a chart with
the metric `g`, and `r ↦ ψ (w + r ν)` satisfies the equation of geodesics at the time `t`. -/
private theorem hasDerivAt_metric_geodesic {ψ : V → E} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {w ν : V}
    {t : ℝ} (hψ : ContDiffAt ℝ ∞ ψ (w + t • ν)) (hg : DifferentiableAt ℝ g (ψ (w + t • ν)))
    (hs : ∀ a b, g (ψ (w + t • ν)) a b = g (ψ (w + t • ν)) b a)
    (h : ∀ v, HasDerivAt (fun r : ℝ => g (ψ (w + r • ν)) (fderiv ℝ ψ (w + r • ν) ν) v)
      (2⁻¹ * fderiv ℝ g (ψ (w + t • ν)) v (fderiv ℝ ψ (w + t • ν) ν)
        (fderiv ℝ ψ (w + t • ν) ν)) t) (u : V) :
    HasDerivAt (fun r : ℝ => g (ψ (w + r • ν)) (fderiv ℝ ψ (w + r • ν) ν)
        (fderiv ℝ ψ (w + r • ν) u))
      (2⁻¹ * fderiv ℝ (fun z => g (ψ z) (fderiv ℝ ψ z ν) (fderiv ℝ ψ z ν)) (w + t • ν) u) t := by
  have hψ1 : DifferentiableAt ℝ ψ (w + t • ν) := hψ.differentiableAt (by simp)
  have hψ2 : DifferentiableAt ℝ (fderiv ℝ ψ) (w + t • ν) :=
    (hψ.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hsymm := (hψ.isSymmSndFDerivAt (by simp)) ν u
  have hr : HasDerivAt (fun r : ℝ => w + r • ν) ν t := by
    simpa using ((hasDerivAt_id t).smul_const ν).const_add w
  -- the derivative of `|Dψ(z) ν|²`
  have a1 := hψ2.hasFDerivAt.clm_apply (hasFDerivAt_const ν (w + t • ν))
  have a2 := ((hg.hasFDerivAt.comp _ hψ1.hasFDerivAt).clm_apply a1).clm_apply a1
  have a3 := congrArg (fun L : V →L[ℝ] ℝ => L u) a2.fderiv
  -- the derivative along the geodesic
  have b1 := (hg.hasFDerivAt.comp _ hψ1.hasFDerivAt).comp_hasDerivAt t hr
  have b2 := hψ2.hasFDerivAt.comp_hasDerivAt t hr
  have b4 := b1.clm_apply (b2.clm_apply (hasDerivAt_const t ν))
  have b5 := b4.clm_apply (b2.clm_apply (hasDerivAt_const t u))
  have b6 := (b4.clm_apply (hasDerivAt_const t (fderiv ℝ ψ (w + t • ν) u))).unique (h _)
  refine b5.congr_deriv ?_
  refine Eq.trans ?_ (congrArg (2⁻¹ * ·) a3).symm
  simp only [Function.comp_apply, map_zero, add_zero, zero_add, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, _root_.zero_apply,
    hs _ (fderiv ℝ ψ (w + t • ν) ν), hsymm] at b6 ⊢
  linear_combination b6

end calculus

section gauss

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]
  {p : M} {e : TangentSpace (𝓡 n) p → M}

/-- **The first variation of a family of geodesics**: along a geodesic `t ↦ e (w + t ν)` the scalar
product of the velocity `de(ν)` and the variation field `de(u)` has the derivative
`½ D_u |de(ν)|²`. -/
theorem hasDerivAt_inner_mfderiv_of_isGeodesic
    (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e) {w ν : TangentSpace (𝓡 n) p}
    (hγ : IsGeodesic (𝓡 n) fun t : ℝ => e (w + t • ν)) (u : TangentSpace (𝓡 n) p) (t : ℝ) :
    HasDerivAt (fun r : ℝ => (inner ℝ
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (w + r • ν) ν)
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (w + r • ν) u) : ℝ))
      (2⁻¹ * fderiv ℝ (fun z => (inner ℝ
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e z ν)
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e z ν) : ℝ)) (w + t • ν) u) t := by
  have hx := mem_interiorChartAt_source (I := 𝓡 n) (e (w + t • ν))
  have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) (e (w + t • ν))
  set c := interiorChartAt (𝓡 n) (e (w + t • ν))
  have hψ : ∀ {z}, e z ∈ c.source → ContDiffAt ℝ ∞ (c ∘ e) z := fun hz =>
    contDiffAt_chart_comp_self he hc hz
  have hct : (c ∘ e) (w + t • ν) ∈ c.target := c.map_source hx
  have hg : DifferentiableAt ℝ (metricInChart (𝓡 n) c) ((c ∘ e) (w + t • ν)) :=
    ((isContDiffMetric_of_isContMDiffRiemannianBundle (I := 𝓡 n) (M := M) (k := 1) (by simp) c
      hc).contDiffAt (c.open_target.mem_nhds hct)).differentiableAt one_ne_zero
  have hs : IsOpen {r : ℝ | e (w + r • ν) ∈ c.source} :=
    c.open_source.preimage hγ.1.continuous
  have hr : ∀ r : ℝ, HasDerivAt (fun r : ℝ => w + r • ν) ν r := fun r => by
    simpa using ((hasDerivAt_id r).smul_const ν).const_add w
  have hd : ∀ r ∈ {r : ℝ | e (w + r • ν) ∈ c.source}, HasDerivAt (fun r : ℝ => (c ∘ e) (w + r • ν))
      (fderiv ℝ (c ∘ e) (w + r • ν) ν) r := fun r hr' =>
    HasFDerivAt.comp_hasDerivAt r ((hψ hr').differentiableAt (by simp)).hasFDerivAt (hr r)
  have key := hasDerivAt_metric_geodesic (hψ hx) hg (metricInChart_comm c _) (fun v => ?_) u
  · refine (key.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hs.mem_nhds hx] with r hr'
      exact (metricInChart_fderiv_chart_comp he hc hr' _ _).symm
    · congr 2
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [(c.open_source.preimage he.continuous).mem_nhds hx] with z hz
      exact metricInChart_fderiv_chart_comp he hc hz _ _
  · have h1 := IsParallelOn.hasDerivWithinAt_metricInChart hc hs
      (x := fun r : ℝ => (c ∘ e) (w + r • ν))
      (fun r hr' => (hd r hr').differentiableAt.differentiableWithinAt)
      (fun r hr' => c.map_source hr')
      ((hγ.isGeodesicOn _).congr hs fun r hr' => c.left_inv hr').2 hx v
    rw [(hd t hx).deriv] at h1
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hs.mem_nhds hx] with r hr'
      rw [(hd r hr').deriv]
    · have h2 := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const (fderiv ℝ (c ∘ e) (w + t • ν) ν)
        ((c ∘ e) (w + t • ν)))).clm_apply (hasFDerivAt_const (fderiv ℝ (c ∘ e) (w + t • ν) ν)
          ((c ∘ e) (w + t • ν)))
      rw [h2.fderiv]
      simp

/-- A geodesic from `p` has constant speed: `|de_w w| = |w|`. -/
theorem IsExpAt.norm_mfderiv_self (he : IsExpAt (𝓡 n) p e) (w : TangentSpace (𝓡 n) p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w w‖ = ‖w‖ := by
  have h1 := he.norm_velocity w 1
  rw [velocity_smul he.contMDiff w 1] at h1
  have h2 : ∀ y : TangentSpace (𝓡 n) p, y = w →
      ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e y w‖ =
        ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w w‖ := by
    rintro y rfl
    rfl
  rw [← h2 _ (one_smul ℝ w), h1]

/-- The derivative of `⟪de(w), de(t u)⟫` along the geodesic `t ↦ e (t w)`. -/
private theorem IsExpAt.hasDerivAt_inner_mfderiv (he : IsExpAt (𝓡 n) p e)
    (w u : TangentSpace (𝓡 n) p) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun r : ℝ => (inner ℝ
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (r • w) w)
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (r • w) (r • u)) : ℝ)) (inner ℝ w u) t := by
  let G : TangentSpace (𝓡 n) p → TangentSpace (𝓡 n) p → TangentSpace (𝓡 n) p → ℝ := fun a b z =>
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e z a)
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e z b)
  have hG : ∀ a b, Differentiable ℝ (G a b) := fun a b =>
    (contDiff_inner_mfderiv he.contMDiff contDiff_const contDiff_const).differentiable (by simp)
  have h1 : HasDerivAt (fun r : ℝ => G w u (r • w)) (2⁻¹ * fderiv ℝ (G w w) (t • w) u) t := by
    have h2 := hasDerivAt_inner_mfderiv_of_isGeodesic he.contMDiff (w := 0) (ν := w)
      (by simpa only [zero_add] using he.isGeodesic w) u t
    refine (h2.congr_of_eventuallyEq (.of_forall fun r => ?_)).congr_deriv ?_
    · change G w u (r • w) = G w u (0 + r • w)
      rw [zero_add]
    · change 2⁻¹ * fderiv ℝ (G w w) (0 + t • w) u = _
      rw [zero_add]
  -- the derivative of `|de_z z|² = |z|²` in the direction `u`
  have hc : HasDerivAt (fun r : ℝ => t • w + r • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (t • w)
  have h0 : t • w + (0 : ℝ) • u = t • w := by simp
  have a1 : ∀ a b, HasDerivAt (fun r : ℝ => G a b (t • w + r • u)) (fderiv ℝ (G a b) (t • w) u) 0 :=
    fun a b => HasFDerivAt.comp_hasDerivAt (l := G a b) (0 : ℝ)
      (by rw [h0]; exact (hG a b _).hasFDerivAt) hc
  have a2 : ∀ r : ℝ, t ^ 2 * G w w (t • w + r • u) + 2 * t * (r * G w u (t • w + r • u)) +
      r ^ 2 * G u u (t • w + r • u) = ‖t • w + r • u‖ ^ 2 := fun r => by
    rw [← he.norm_mfderiv_self (t • w + r • u)]
    have h3 := ((mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • w + r • u)).map_add (t • w)
      (r • u)).trans (congrArg₂ (· + ·) (map_smul _ t w) (map_smul _ r u))
    have h4 : ∀ a b : TangentSpace (𝓡 n) (e (t • w + r • u)),
        t ^ 2 * inner ℝ a a + 2 * t * (r * inner ℝ a b) + r ^ 2 * inner ℝ b b =
          ‖t • a + r • b‖ ^ 2 := fun a b => by
      rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
      ring
    exact (h4 _ _).trans (congrArg (fun v => ‖v‖ ^ 2) h3).symm
  have a3 := (((a1 w w).const_mul (t ^ 2)).add
    (((hasDerivAt_id (0 : ℝ)).mul (a1 w u)).const_mul (2 * t))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul (a1 u u))
  have a4 : HasDerivAt (fun r : ℝ => ‖t • w + r • u‖ ^ 2) (2 * inner ℝ (t • w) u) 0 := by
    have h3 := hc.norm_sq
    rwa [h0] at h3
  have a5 := (a3.congr_of_eventuallyEq (.of_forall fun r => (a2 r).symm)).unique a4
  have h2 := (hasDerivAt_id t).mul h1
  refine (h2.congr_of_eventuallyEq (.of_forall fun r => ?_)).congr_deriv ?_
  · exact (congrArg (inner ℝ _) (map_smul _ r u)).trans (inner_smul_right _ _ _)
  · refine mul_left_cancel₀ (mul_ne_zero two_ne_zero ht) ?_
    simp only [Pi.pow_apply, id, h0, inner_smul_left, RCLike.conj_to_real] at a5 ⊢
    linear_combination a5

/-- **The lemma of Gauss.** -/
theorem IsExpAt.inner_mfderiv (he : IsExpAt (𝓡 n) p e) (w u : TangentSpace (𝓡 n) p) :
    (inner ℝ (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w w)
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u) : ℝ) = inner ℝ w u := by
  let F : ℝ → ℝ := fun r => (inner ℝ
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (r • w) w)
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (r • w) (r • u)) : ℝ)
  let G : TangentSpace (𝓡 n) p → ℝ := fun z => inner ℝ
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e z w)
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e z u)
  have hF : ∀ r, F r = r * G (r • w) := fun r =>
    (congrArg (inner ℝ _) (ContinuousLinearMap.map_smul _ r u)).trans (inner_smul_right _ _ _)
  have hG : Continuous G :=
    (contDiff_inner_mfderiv he.contMDiff contDiff_const contDiff_const).continuous
  have hFc : Continuous F := by
    rw [show F = fun r => r * G (r • w) from funext hF]
    exact continuous_id.mul (hG.comp (continuous_id.smul continuous_const))
  obtain ⟨r, -, h⟩ := exists_hasDerivAt_eq_slope F (fun _ => (inner ℝ w u : ℝ)) one_pos
    hFc.continuousOn fun r hr => he.hasDerivAt_inner_mfderiv w u hr.1.ne'
  rw [hF, hF, one_smul, zero_mul, one_mul, sub_zero, sub_zero, div_one] at h
  exact h.symm

/-- The differential of the exponential map at `0` is the identity. -/
theorem IsExpAt.mfderiv_zero (he : IsExpAt (𝓡 n) p e) (u : TangentSpace (𝓡 n) p) :
    (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e 0 u) =
      (show EuclideanSpace ℝ (Fin n) from u) := by
  have h2 : ∀ y : TangentSpace (𝓡 n) p, y = 0 →
      (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e y u) =
        (show EuclideanSpace ℝ (Fin n) from
          mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e 0 u) := by
    rintro y rfl
    rfl
  exact (h2 _ (zero_smul ℝ u)).symm.trans
    ((velocity_smul he.contMDiff u 0).symm.trans (he.velocity_zero u))

/-- The differential of the exponential map at `0` is an isometry. -/
theorem IsExpAt.inner_mfderiv_zero (he : IsExpAt (𝓡 n) p e) (u v : TangentSpace (𝓡 n) p) :
    (inner ℝ (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e 0 u)
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e 0 v) : ℝ) = inner ℝ u v :=
  (TangentSpace.inner_congr_point (I := 𝓡 n) he.map_zero _ _).trans
    (congrArg₂ (inner ℝ (E := TangentSpace (𝓡 n) p)) (he.mfderiv_zero u) (he.mfderiv_zero v))

/-- The Jacobian at `0`. -/
theorem IsExpAt.jacobianAt_zero (he : IsExpAt (𝓡 n) p e) : jacobianAt (𝓡 n) e 0 = 1 := by
  have h1 : (Matrix.of fun i j => (inner ℝ
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e 0
        (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p) i))
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e 0
        (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p) j)) : ℝ)) = 1 := by
    ext i j
    rw [Matrix.of_apply, he.inner_mfderiv_zero, Matrix.one_apply]
    exact orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)).orthonormal i j
  rw [jacobianAt, h1, Matrix.det_one, Real.sqrt_one]

end gauss

/-! ### Normal charts -/

section normal

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]
  {p : M} {e : TangentSpace (𝓡 n) p → M}

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- **A local inverse of a smooth map** from a tangent space is a chart, where the Jacobian is not
`0`. -/
theorem ContMDiff.exists_chart_of_jacobianAt_pos
    (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p) {w : EuclideanSpace ℝ (Fin n)}
    (hw : 0 < jacobianAt (𝓡 n) e (ι w)) :
    ∃ b : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsSmoothChart (𝓡 n) b ∧
      w ∈ b.target ∧ ∀ y ∈ b.target, b.symm y = e (ι y) := by
  have hx := mem_interiorChartAt_source (I := 𝓡 n) (e (ι w))
  have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) (e (ι w))
  set c := interiorChartAt (𝓡 n) (e (ι w))
  have hU : IsOpen ((e ∘ ι) ⁻¹' c.source) :=
    c.open_source.preimage (he.continuous.comp ι.continuous)
  have h1 : ContDiffOn ℝ ∞ (c ∘ e ∘ ι) ((e ∘ ι) ⁻¹' c.source) := fun y hy =>
    (contDiffAt_chart_comp he hc hy).contDiffWithinAt
  have h2 : (fderiv ℝ (c ∘ e ∘ ι) w).det ≠ 0 := by
    intro h
    rw [jacobianAt_eq he hc hx, h, abs_zero, zero_mul] at hw
    exact lt_irrefl _ hw
  obtain ⟨Φ, hwΦ, hΦU, hΦ, hΦs, hΦs'⟩ := h1.exists_openPartialHomeomorph hU (a := w) hx
    ⟨(fderiv ℝ (c ∘ e ∘ ι) w).toContinuousLinearEquivOfDetNeZero h2,
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ h2⟩
  have h3 : (c.trans Φ.symm).target = Φ.source := by
    ext y
    rw [OpenPartialHomeomorph.trans_target, Φ.symm_target, Φ.symm_symm, mem_inter_iff,
      mem_preimage, and_iff_left_iff_imp]
    intro hy
    rw [hΦ]
    exact c.map_source (hΦU hy)
  refine ⟨c.trans Φ.symm, hc.trans hΦs' (by simpa using hΦs), h3 ▸ hwΦ, fun y hy => ?_⟩
  rw [h3] at hy
  change c.symm (Φ y) = _
  rw [hΦ]
  exact c.left_inv (hΦU hy)

/-- **Normal charts**: where the Jacobian is not `0`, a local inverse of `e` is a chart. -/
theorem IsExpAt.exists_normalChart (he : IsExpAt (𝓡 n) p e)
    (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p) {w : EuclideanSpace ℝ (Fin n)}
    (hw : 0 < jacobianAt (𝓡 n) e (ι w)) :
    ∃ b : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsSmoothChart (𝓡 n) b ∧
      w ∈ b.target ∧ ∀ y ∈ b.target, b.symm y = e (ι y) :=
  he.contMDiff.exists_chart_of_jacobianAt_pos ι hw

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- The tangent space at a point is isometric to the Euclidean space. -/
theorem nonempty_tangentSpace_linearIsometryEquiv (p : M) :
    Nonempty (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p) :=
  ⟨(stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).equiv
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)) (Equiv.refl _)⟩

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- Where the Jacobian is positive, a smooth map from a tangent space is injective near the
point. -/
theorem ContMDiff.exists_injOn_of_jacobianAt_pos
    (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e) {w : TangentSpace (𝓡 n) p}
    (hw : 0 < jacobianAt (𝓡 n) e w) : ∃ V ∈ 𝓝 w, InjOn e V := by
  obtain ⟨ι⟩ := nonempty_tangentSpace_linearIsometryEquiv (n := n) p
  obtain ⟨b, -, hwb, hb⟩ := he.exists_chart_of_jacobianAt_pos ι (w := ι.symm w) (by simpa using hw)
  refine ⟨ι.symm ⁻¹' b.target, ι.symm.continuous.continuousAt.preimage_mem_nhds
    (b.open_target.mem_nhds hwb), fun u hu v hv huv => ι.symm.injective ?_⟩
  refine b.symm.injOn hu hv ?_
  rw [hb _ hu, hb _ hv, ι.apply_symm_apply, ι.apply_symm_apply, huv]

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- The differential of `e` is bijective where the Jacobian is not `0`. -/
theorem bijective_mfderiv_of_jacobianAt_pos {w : TangentSpace (𝓡 n) p}
    (hw : 0 < jacobianAt (𝓡 n) e w) :
    Function.Bijective (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w) := by
  have h1 := (jacobianAt_pos_iff_injective e w).1 hw
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w).toLinearMap
  exact ⟨h1, LinearMap.surjective_of_injective (f := L) h1⟩

section chart

variable {ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p}
  {b : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- The coordinate vector fields of a normal chart are the images of the constant vectors under the
differential of `e`. -/
theorem chartDerivSymm_normalChart (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    (hb : ∀ y ∈ b.target, b.symm y = e (ι y)) (hy : y ∈ b.target)
    (a : EuclideanSpace ℝ (Fin n)) :
    (show EuclideanSpace ℝ (Fin n) from chartDerivSymm (𝓡 n) b y a) =
      (show EuclideanSpace ℝ (Fin n) from
        mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (ι y) (ι a)) := by
  have h1 : b.symm =ᶠ[𝓝 y] e ∘ ι := by
    filter_upwards [b.open_target.mem_nhds hy] with z hz using hb z hz
  have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, TangentSpace (𝓡 n) p) ι y :=
    ι.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
  have h3 := mfderiv_comp y (he.mdifferentiableAt (by simp) (x := ι y)) h2
  have h4 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, TangentSpace (𝓡 n) p) ι y :
      EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) p) =
      (ι.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) p) := by
    rw [mfderiv_eq_fderiv]
    exact ι.toContinuousLinearEquiv.fderiv
  rw [h4] at h3
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L a)
    h1.mfderiv_eq).trans
      (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L a) h3)

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- A function of a point and two tangent vectors depends only on the point and the vectors of the
model space. -/
theorem TangentSpace.congr_point₂ {β : Type*}
    (F : ∀ x : M, TangentSpace (𝓡 n) x → TangentSpace (𝓡 n) x → β) {q q' : M} (h : q = q')
    {u v u' v' : EuclideanSpace ℝ (Fin n)} (hu : u = u') (hv : v = v') :
    F q u v = F q' u' v' := by
  subst h hu hv
  rfl

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- The metric in a normal chart. -/
theorem metricInChart_normalChart (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    (hb : ∀ y ∈ b.target, b.symm y = e (ι y)) (hy : y ∈ b.target)
    (a a' : EuclideanSpace ℝ (Fin n)) : metricInChart (𝓡 n) b y a a' =
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (ι y) (ι a))
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (ι y) (ι a')) :=
  TangentSpace.congr_point₂ (fun _ u v => (inner ℝ u v : ℝ)) (hb y hy)
    (chartDerivSymm_normalChart he hb hy a) (chartDerivSymm_normalChart he hb hy a')

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- The Jacobian in a normal chart. -/
theorem jacobianAt_normalChart (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    (hb : ∀ y ∈ b.target, b.symm y = e (ι y)) (hy : y ∈ b.target) :
    jacobianAt (𝓡 n) e (ι y) = (metricInChart (𝓡 n) b y).gramDensity
      ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)).map ι.symm).toBasis := by
  rw [jacobianAt, ContinuousLinearMap.gramDensity]
  congr 2
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, metricInChart_normalChart he hb hy]
  simp

end chart

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- A smooth map from a tangent space is open at the points where the Jacobian is not `0`. -/
theorem ContMDiff.eventually_of_eventually_comp
    (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    {w : TangentSpace (𝓡 n) p} (hw : 0 < jacobianAt (𝓡 n) e w) {Q : M → Prop}
    (h : ∀ᶠ y in 𝓝 w, Q (e y)) : ∀ᶠ x in 𝓝 (e w), Q x := by
  obtain ⟨ι⟩ := nonempty_tangentSpace_linearIsometryEquiv (n := n) p
  obtain ⟨w, rfl⟩ := ι.surjective w
  obtain ⟨b, -, hwb, hb⟩ := he.exists_chart_of_jacobianAt_pos ι hw
  rw [← hb w hwb, ← b.symm.map_nhds_eq (x := w) hwb, eventually_map]
  filter_upwards [ι.continuous.continuousAt.eventually h, b.open_target.mem_nhds hwb] with y h1 h2
  rwa [hb y h2]

/-- `e` is open at the points where the Jacobian is not `0`. -/
theorem IsExpAt.eventually_of_eventually_comp (he : IsExpAt (𝓡 n) p e)
    {w : TangentSpace (𝓡 n) p} (hw : 0 < jacobianAt (𝓡 n) e w) {Q : M → Prop}
    (h : ∀ᶠ y in 𝓝 w, Q (e y)) : ∀ᶠ x in 𝓝 (e w), Q x :=
  he.contMDiff.eventually_of_eventually_comp hw h

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- The function `F ∘ e⁻¹` near `e w`, continued to a smooth function on the manifold. -/
theorem ContMDiff.exists_comp_eventuallyEq
    (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e) {w : TangentSpace (𝓡 n) p}
    (hw : 0 < jacobianAt (𝓡 n) e w) {F : TangentSpace (𝓡 n) p → ℝ} (hF : ContDiff ℝ ∞ F) :
    ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ᶠ y in 𝓝 w, f (e y) = F y := by
  obtain ⟨ι⟩ := nonempty_tangentSpace_linearIsometryEquiv (n := n) p
  obtain ⟨w, rfl⟩ := ι.surjective w
  obtain ⟨b, hbs, hwb, hb⟩ := he.exists_chart_of_jacobianAt_pos ι hw
  have hx : e (ι w) ∈ b.source := hb w hwb ▸ b.map_target hwb
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (e (ι w))).mem_iff.1
    (b.open_source.mem_nhds hx)
  refine ⟨fun x => χ x * F (ι (b x)), fun x => ?_, ?_⟩
  · by_cases h : x ∈ b.source
    · have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => F (ι (b x))) x :=
        (hF.comp ι.toContinuousLinearEquiv.contDiff).contMDiff.contMDiffAt.comp x
          (hbs.contMDiffOn.contMDiffAt (b.open_source.mem_nhds h))
      exact χ.contMDiff.contMDiffAt.mul h1
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h' => h (hχ h')] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · have h1 := (he.continuous.tendsto (ι w)).eventually χ.eventuallyEq_one
    have h2 : ι.symm ⁻¹' b.target ∈ 𝓝 (ι w) :=
      ι.symm.continuous.continuousAt.preimage_mem_nhds
        (b.open_target.mem_nhds (by rwa [ι.symm_apply_apply]))
    filter_upwards [h1, h2] with y hy hy'
    have h3 := hb _ hy'
    rw [ι.apply_symm_apply] at h3
    rw [hy, Pi.one_apply, one_mul, ← h3, b.right_inv hy', ι.apply_symm_apply]

/-- **The divergence and the Jacobian**: if the vector field `X` is the image `de(A)` of a vector
field `A` of the tangent space, then `div X = tr DA + D(log J)(A)`. -/
theorem ContMDiff.divAt_eq_trace_add (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    {w : TangentSpace (𝓡 n) p} (hw : 0 < jacobianAt (𝓡 n) e w)
    {X : ∀ x : M, TangentSpace (𝓡 n) x} (hX : CMDiff 1 (T% X))
    {A : TangentSpace (𝓡 n) p → TangentSpace (𝓡 n) p} (hA : DifferentiableAt ℝ A w)
    (h : ∀ᶠ y in 𝓝 w, X (e y) = mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e y (A y)) :
    DifferentiableAt ℝ (fun y => Real.log (jacobianAt (𝓡 n) e y)) w ∧
      divAt (𝓡 n) X (e w) = LinearMap.trace ℝ _ (fderiv ℝ A w).toLinearMap +
        fderiv ℝ (fun y => Real.log (jacobianAt (𝓡 n) e y)) w (A w) := by
  obtain ⟨ι⟩ := nonempty_tangentSpace_linearIsometryEquiv (n := n) p
  obtain ⟨w, rfl⟩ := ι.surjective w
  obtain ⟨b, hbs, hwb, hb⟩ := he.exists_chart_of_jacobianAt_pos ι hw
  -- the field in the chart
  let κ := ι.toContinuousLinearEquiv
  have h1 : fieldInChart (𝓡 n) b X =ᶠ[𝓝 w] fun y => ι.symm (A (ι y)) := by
    filter_upwards [b.open_target.mem_nhds hwb, ι.continuous.continuousAt.eventually h] with y hy h2
    refine (hbs.bijective_chartDerivSymm hy).1 ?_
    rw [hbs.chartDerivSymm_fieldInChart _ hy]
    have h3 : (show EuclideanSpace ℝ (Fin n) from X (b.symm y)) =
        (show EuclideanSpace ℝ (Fin n) from X (e (ι y))) :=
      congrArg (fun x => (show EuclideanSpace ℝ (Fin n) from X x)) (hb y hy)
    refine (h3.trans h2).trans (Eq.trans ?_ (chartDerivSymm_normalChart he hb hy _).symm)
    rw [ι.apply_symm_apply]
  -- the Jacobian is a multiple of the density of the metric
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y ∈ b.target, jacobianAt (𝓡 n) e (ι y) =
      C * chartDensity (𝓡 n) b y := by
    let B := ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)).map ι.symm).toBasis
    let T := (finBasis ℝ (EuclideanSpace ℝ (Fin n))).equiv B (Equiv.refl _)
    refine ⟨|(T.toLinearMap.toContinuousLinearMap).det|, fun y hy => ?_⟩
    rw [jacobianAt_normalChart he hb hy, chartDensity, ← ContinuousLinearMap.gramDensity_comp]
    congr 1
    funext i
    exact ((finBasis ℝ (EuclideanSpace ℝ (Fin n))).equiv_apply i B (Equiv.refl _)).symm
  have hC0 : C ≠ 0 := by
    rintro rfl
    rw [hC w hwb, zero_mul] at hw
    exact lt_irrefl _ hw
  -- the derivative of the density
  have hρ : HasFDerivAt (chartDensity (𝓡 n) b) (fderiv ℝ (chartDensity (𝓡 n) b) w) w :=
    ((((isContDiffMetric_of_isContMDiffRiemannianBundle (I := 𝓡 n) (M := M) (k := 1)
      (by simp)).contDiffOn_chartDensity hbs).contDiffAt
        (b.open_target.mem_nhds hwb)).differentiableAt one_ne_zero).hasFDerivAt
  have hρ0 := chartDensity_pos hbs hwb
  have h2 : HasFDerivAt (fun y => ι.symm (A (ι y)))
      ((κ.symm : TangentSpace (𝓡 n) p →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L fderiv ℝ A (ι w) ∘L
        (κ : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) p)) w :=
    κ.symm.hasFDerivAt.comp w (HasFDerivAt.comp w (f := κ) hA.hasFDerivAt κ.hasFDerivAt)
  have h3 := hbs.trace_fderiv_smul_fieldInChart hwb hX
  have h4 : (fun z => chartDensity (𝓡 n) b z • fieldInChart (𝓡 n) b X z) =ᶠ[𝓝 w]
      fun z => chartDensity (𝓡 n) b z • ι.symm (A (ι z)) := h1.mono fun z hz => by simp only [hz]
  have h5 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      ((κ.symm : TangentSpace (𝓡 n) p →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘L fderiv ℝ A (ι w) ∘L
        (κ : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) p)).toLinearMap =
        LinearMap.trace ℝ _ (fderiv ℝ A (ι w)).toLinearMap :=
    LinearMap.trace_conj' (fderiv ℝ A (ι w)).toLinearMap κ.symm.toLinearEquiv
  have h6 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      ((fderiv ℝ (chartDensity (𝓡 n) b) w).smulRight (ι.symm (A (ι w)))).toLinearMap =
        fderiv ℝ (chartDensity (𝓡 n) b) w (ι.symm (A (ι w))) := LinearMap.trace_smulRight _ _
  have h7 : HasFDerivAt (fun z => chartDensity (𝓡 n) b z • ι.symm (A (ι z))) _ w := hρ.smul h2
  rw [h4.fderiv_eq, h7.fderiv, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, h5, h6, hb w hwb, smul_eq_mul] at h3
  -- the logarithm of the Jacobian
  have h8 : HasFDerivAt (fun y => Real.log (C * chartDensity (𝓡 n) b (ι.symm y)))
      ((C * chartDensity (𝓡 n) b w)⁻¹ • C • (fderiv ℝ (chartDensity (𝓡 n) b) w ∘L
        (κ.symm : TangentSpace (𝓡 n) p →L[ℝ] EuclideanSpace ℝ (Fin n)))) (ι w) := by
    have h9 : HasFDerivAt (chartDensity (𝓡 n) b) (fderiv ℝ (chartDensity (𝓡 n) b) w)
        (κ.symm (ι w)) := by
      rw [show κ.symm (ι w) = w from ι.symm_apply_apply w]
      exact hρ
    have h10 := ((h9.comp (ι w) κ.symm.hasFDerivAt).const_mul C).log (by
      rw [Function.comp_apply, show κ.symm (ι w) = w from ι.symm_apply_apply w]
      exact mul_ne_zero hC0 hρ0.ne')
    rw [Function.comp_apply, show κ.symm (ι w) = w from ι.symm_apply_apply w] at h10
    exact h10
  have h9 : (fun y => Real.log (jacobianAt (𝓡 n) e y)) =ᶠ[𝓝 (ι w)]
      fun y => Real.log (C * chartDensity (𝓡 n) b (ι.symm y)) := by
    have h10 : ι.symm ⁻¹' b.target ∈ 𝓝 (ι w) :=
      ι.symm.continuous.continuousAt.preimage_mem_nhds
        (b.open_target.mem_nhds (by rwa [ι.symm_apply_apply]))
    filter_upwards [h10] with y hy
    rw [← hC _ hy, ι.apply_symm_apply]
  have h10 := h8.congr_of_eventuallyEq h9
  refine ⟨h10.differentiableAt, ?_⟩
  rw [h10.fderiv]
  change _ = _ + (C * chartDensity (𝓡 n) b w)⁻¹ *
    (C * fderiv ℝ (chartDensity (𝓡 n) b) w (ι.symm (A (ι w))))
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hC0, one_mul, eq_comm]
  refine mul_left_cancel₀ hρ0.ne' ?_
  rw [mul_add, mul_inv_cancel_left₀ hρ0.ne', h3]

end normal

/-! ### The function `½ |e⁻¹|²` -/

/-- The derivative along a ray. -/
private theorem hasDerivAt_comp_smul_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} {w : V} (hF : DifferentiableAt ℝ F w) :
    HasDerivAt (fun r : ℝ => F (r • w)) (fderiv ℝ F w w) 1 := by
  have hr : HasDerivAt (fun r : ℝ => r • w) w 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
  have h1 : HasFDerivAt F (fderiv ℝ F w) ((1 : ℝ) • w) := by
    rw [one_smul]
    exact hF.hasFDerivAt
  exact h1.comp_hasDerivAt (1 : ℝ) hr

private theorem eventually_smul_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set V} {w : V} (hU : U ∈ 𝓝 w) : ∀ᶠ r in 𝓝 (1 : ℝ), r • w ∈ U := by
  have h1 : Tendsto (fun r : ℝ => r • w) (𝓝 1) (𝓝 ((1 : ℝ) • w)) :=
    (continuous_id.smul continuous_const).tendsto 1
  rw [one_smul] at h1
  exact h1 hU

section halfsq

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]
  {p : M} {e : TangentSpace (𝓡 n) p → M}

/-- `f` is half the square of the distance to `p`, measured along the geodesics near `w`: near
`e w` it is `½ |e⁻¹|²` for the local inverse of `e`. -/
def IsHalfSq (e : TangentSpace (𝓡 n) p → M) (w : TangentSpace (𝓡 n) p) (f : M → ℝ) : Prop :=
  ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ᶠ y in 𝓝 w, f (e y) = ‖y‖ ^ 2 / 2

/-- The function `½ |e⁻¹|²` near `e w`, continued to a smooth function on the manifold. -/
theorem IsExpAt.exists_isHalfSq (he : IsExpAt (𝓡 n) p e) {w : TangentSpace (𝓡 n) p}
    (hw : 0 < jacobianAt (𝓡 n) e w) : ∃ f : M → ℝ, IsHalfSq e w f :=
  he.contMDiff.exists_comp_eventuallyEq hw (F := fun y => ‖y‖ ^ 2 / 2)
    ((contDiff_norm_sq ℝ).div_const 2)

variable {w : TangentSpace (𝓡 n) p} {f f' : M → ℝ}

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- The property `IsHalfSq` is open in `w`. -/
theorem IsHalfSq.eventually (hf : IsHalfSq e w f) : ∀ᶠ y in 𝓝 w, IsHalfSq e y f :=
  (eventually_eventually_nhds.2 hf.2).mono fun _ hy => ⟨hf.1, hy⟩

/-- Two functions with the property `IsHalfSq` agree near `e w`. -/
theorem IsHalfSq.eventuallyEq (hf : IsHalfSq e w f) (hf' : IsHalfSq e w f')
    (he : IsExpAt (𝓡 n) p e) (hw : 0 < jacobianAt (𝓡 n) e w) : f =ᶠ[𝓝 (e w)] f' :=
  he.eventually_of_eventually_comp hw (by
    filter_upwards [hf.2, hf'.2] with y h1 h2
    rw [h1, h2])

/-- The Jacobian is positive near a point where it is positive. -/
theorem eventually_jacobianAt_pos (he : ContMDiff 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) ∞ e)
    (hw : 0 < jacobianAt (𝓡 n) e w) : ∀ᶠ y in 𝓝 w, 0 < jacobianAt (𝓡 n) e y :=
  (continuous_jacobianAt he).continuousAt.eventually (eventually_gt_nhds hw)

/-- The gradient of `½ |e⁻¹|²` is the radial field. -/
theorem IsHalfSq.gradAt_eq (hf : IsHalfSq e w f) (he : IsExpAt (𝓡 n) p e)
    (hw : 0 < jacobianAt (𝓡 n) e w) :
    gradAt (𝓡 n) f (e w) = mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w w := by
  refine ext_inner_right ℝ fun v => ?_
  obtain ⟨u, rfl⟩ := (bijective_mfderiv_of_jacobianAt_pos hw).2 v
  rw [inner_gradAt]
  refine Eq.trans ?_ (he.inner_mfderiv w u).symm
  have h1 := mfderiv_comp w (hf.1.mdifferentiableAt (by simp) (x := e w))
    (he.contMDiff.mdifferentiableAt (by simp))
  have h2 : (f ∘ e) =ᶠ[𝓝 w] fun y => ‖y‖ ^ 2 / 2 := hf.2
  have h3 : HasFDerivAt (fun y : TangentSpace (𝓡 n) p => ‖y‖ ^ 2 / 2) (innerSL ℝ w) w := by
    have h4 := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt).mul_const (2⁻¹ : ℝ)
    simp only [← div_eq_mul_inv] at h4
    refine h4.congr_fderiv ?_
    ext v
    simp
  rw [mfderiv_eq_fderiv, h2.fderiv_eq, h3.fderiv] at h1
  exact (congrArg (fun L : TangentSpace (𝓡 n) p →L[ℝ] ℝ => L u) h1).symm

/-- The equation `|∇f|² = 2 f`. -/
theorem IsHalfSq.eikonal (hf : IsHalfSq e w f) (he : IsExpAt (𝓡 n) p e)
    (hw : 0 < jacobianAt (𝓡 n) e w) : ∀ᶠ x in 𝓝 (e w), ‖gradAt (𝓡 n) f x‖ ^ 2 = 2 * f x := by
  refine he.eventually_of_eventually_comp hw ?_
  filter_upwards [hf.eventually, eventually_jacobianAt_pos he.contMDiff hw] with y h1 h2
  rw [h1.gradAt_eq he h2, he.norm_mfderiv_self, h1.2.self_of_nhds]
  ring

/-- The gradient of `½ |e⁻¹|²` in a normal chart is the radial field `y ↦ y`. -/
theorem IsHalfSq.fieldInChart_gradAt {ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
    TangentSpace (𝓡 n) p} {b : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} (hf : IsHalfSq e (ι y) f) (he : IsExpAt (𝓡 n) p e)
    (hbs : IsSmoothChart (𝓡 n) b) (hb : ∀ y ∈ b.target, b.symm y = e (ι y)) (hy : y ∈ b.target)
    (hw : 0 < jacobianAt (𝓡 n) e (ι y)) : fieldInChart (𝓡 n) b (gradAt (𝓡 n) f) y = y := by
  refine (hbs.bijective_chartDerivSymm hy).1 ?_
  rw [hbs.chartDerivSymm_fieldInChart _ hy]
  have h1 : (show EuclideanSpace ℝ (Fin n) from gradAt (𝓡 n) f (b.symm y)) =
      (show EuclideanSpace ℝ (Fin n) from gradAt (𝓡 n) f (e (ι y))) :=
    congrArg (fun x => (show EuclideanSpace ℝ (Fin n) from gradAt (𝓡 n) f x)) (hb y hy)
  exact (h1.trans (hf.gradAt_eq he hw)).trans
    (chartDerivSymm_normalChart he.contMDiff hb hy y).symm

/-- **The Hessian of `½ |e⁻¹|²` is the radial derivative of the metric**:
`Hess f(de u, de u) = |de u|² + ½ (d/ds) |de_{s w} u|²` at `s = 1`. -/
theorem IsHalfSq.hasDerivAt_norm_sq (hf : IsHalfSq e w f) (he : IsExpAt (𝓡 n) p e)
    (hw : 0 < jacobianAt (𝓡 n) e w) (u : TangentSpace (𝓡 n) p) :
    HasDerivAt (fun s : ℝ => ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (s • w) u‖ ^ 2)
      (2 * (hessAt (𝓡 n) f (e w) (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u)
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u) -
          ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u‖ ^ 2)) 1 := by
  obtain ⟨ι⟩ := nonempty_tangentSpace_linearIsometryEquiv (n := n) p
  obtain ⟨w, rfl⟩ := ι.surjective w
  obtain ⟨u, rfl⟩ := ι.surjective u
  obtain ⟨b, hbs, hwb, hb⟩ := he.exists_normalChart ι hw
  have hm := he.contMDiff
  -- the field in the chart
  have h1 : fieldInChart (𝓡 n) b (gradAt (𝓡 n) f) =ᶠ[𝓝 w] fun y => y := by
    filter_upwards [b.open_target.mem_nhds hwb, ι.continuous.continuousAt.eventually hf.eventually,
      ι.continuous.continuousAt.eventually (eventually_jacobianAt_pos hm hw)] with y h2 h3 h4
    exact h3.fieldInChart_gradAt he hbs hb h2 h4
  have h2 := hbs.inner_leviCivitaConnection_self hwb (X := gradAt (𝓡 n) f)
    (hf.1.gradAt.mdifferentiable (by simp) _) u
  rw [h1.fderiv_eq, h1.self_of_nhds, fderiv_fun_id, ContinuousLinearMap.id_apply] at h2
  have h3 : hessAt (𝓡 n) f (e (ι w)) (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (ι w) (ι u))
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (ι w) (ι u)) =
      hessAt (𝓡 n) f (b.symm w) (chartDerivSymm (𝓡 n) b w u) (chartDerivSymm (𝓡 n) b w u) :=
    (TangentSpace.congr_point₂ (fun x u v => hessAt (𝓡 n) f x u v) (hb w hwb)
      (chartDerivSymm_normalChart hm hb hwb u) (chartDerivSymm_normalChart hm hb hwb u)).symm
  have h4 : ∀ y ∈ b.target, metricInChart (𝓡 n) b y u u =
      ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (ι y) (ι u)‖ ^ 2 := fun y hy => by
    rw [metricInChart_normalChart hm hb hy, real_inner_self_eq_norm_sq]
  have hg : DifferentiableAt ℝ (fun z => metricInChart (𝓡 n) b z u u) w :=
    ((((isContDiffMetric_of_isContMDiffRiemannianBundle (I := 𝓡 n) (M := M) (k := 1) (by simp) b
      hbs).contDiffAt (b.open_target.mem_nhds hwb)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const u)).clm_apply (differentiableAt_const u)
  refine ((hasDerivAt_comp_smul_one hg).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_smul_mem (b.open_target.mem_nhds hwb)] with r hr
    rw [h4 _ hr, map_smul]
  · rw [h3, hessAt, h2, ← h4 w hwb]
    ring

/-- **The radial derivative of the Jacobian.** -/
theorem IsHalfSq.hasDerivAt_log_jacobianAt (hf : IsHalfSq e w f) (he : IsExpAt (𝓡 n) p e)
    (hw : 0 < jacobianAt (𝓡 n) e w) :
    HasDerivAt (fun s : ℝ => Real.log (jacobianAt (𝓡 n) e (s • w)))
      (laplaceAt (𝓡 n) f (e w) - n) 1 := by
  have h1 : ∀ᶠ y in 𝓝 w, gradAt (𝓡 n) f (e y) =
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e y y := by
    filter_upwards [hf.eventually, eventually_jacobianAt_pos he.contMDiff hw] with y h2 h3
    exact h2.gradAt_eq he h3
  obtain ⟨h2, h3⟩ := he.contMDiff.divAt_eq_trace_add hw (hf.1.gradAt.of_le (by simp))
    differentiableAt_id h1
  refine (hasDerivAt_comp_smul_one h2).congr_deriv ?_
  have h4 : LinearMap.trace ℝ (TangentSpace (𝓡 n) p)
      (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) p)).toLinearMap = n :=
    (LinearMap.trace_id ℝ (TangentSpace (𝓡 n) p)).trans
      (congrArg Nat.cast finrank_euclideanSpace_fin)
  rw [laplaceAt_eq_divAt_gradAt, h3, fderiv_id, h4, id, add_sub_cancel_left]

end halfsq

/-! ### Example -/

section vectorSpace

variable {n : ℕ}

/-- In a Euclidean space the function is `½ |x - p|²`. -/
theorem isHalfSq_vectorSpace (p : EuclideanSpace ℝ (Fin n)) (w : TangentSpace (𝓡 n) p) :
    IsHalfSq (n := n) (expVectorSpace p) w fun x => ‖x - p‖ ^ 2 / 2 := by
  refine ⟨?_, Eventually.of_forall fun y => ?_⟩
  · have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin n) => ‖x - p‖ ^ 2 / 2 :=
      ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const 2
    exact h.contMDiff
  · change ‖p + tangentIsometry p y - p‖ ^ 2 / 2 = _
    rw [add_sub_cancel_left, (tangentIsometry p).norm_map]

end vectorSpace

end
