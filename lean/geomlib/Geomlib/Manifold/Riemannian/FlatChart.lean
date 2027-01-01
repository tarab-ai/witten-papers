/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.LocalIsometry
import Geomlib.Manifold.Riemannian.HessianRiccati
import Geomlib.Manifold.Riemannian.LocalIsometryGeodesic
import Geomlib.Manifold.Riemannian.LocalLipschitz
import Geomlib.Analysis.RadialCutLaplacian

/-!
# Charts in which the metric is flat

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

A chart `c` of a Riemannian manifold is flat if the metric in the chart is the Euclidean one. Then
the Laplacian and the integral in the chart are those of `ℝⁿ`. An injective smooth map of an open
subset of `ℝⁿ` whose derivatives preserve the norm is the inverse of a flat chart.

## Main definitions

* `IsFlatChart c`.

## Main statements

* `exists_isFlatChart`: the chart of an injective smooth map that preserves the metric.
* `IsFlatChart.laplaceAt_symm`: `Δ_M f = Δ (f ∘ c⁻¹)`.
* `IsFlatChart.setIntegral_eq`: `∫ f` over the chart is `∫ f ∘ c⁻¹` over its target.
* `IsFlatChart.dist_symm`: in a flat ball the distance from the centre is the Euclidean one.
* `IsLocalRiemannianIsometry.laplaceAt_eq`: a local isometry preserves the Laplacian.
* `laplaceAt_congr_of_eventuallyEq`: the Laplacian depends only on the germ of the function.
-/

open Set Filter MeasureTheory Metric Module Bundle MetricMeasure CovariantDerivative
open scoped Manifold Topology ContDiff Laplacian Gradient

noncomputable section

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- A smooth chart in which the metric is the scalar product of `ℝⁿ`. -/
structure IsFlatChart (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop where
  isSmoothChart : IsSmoothChart (𝓡 n) c
  metricInChart_eq : ∀ y ∈ c.target, ∀ u w, metricInChart (𝓡 n) c y u w = inner ℝ u w

variable [IsManifold (𝓡 n) ∞ M]

/-- **An injective smooth map of an open subset of `ℝⁿ` whose derivatives preserve the norm is the
inverse of a flat chart.** -/
theorem exists_isFlatChart {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {e : EuclideanSpace ℝ (Fin n) → M} (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e U) (hinj : InjOn e U)
    (hi : ∀ x ∈ U, ∀ v : TangentSpace (𝓡 n) x, ‖mfderiv (𝓡 n) (𝓡 n) e x v‖ = ‖v‖) :
    ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsFlatChart c ∧
      c.source = e '' U ∧ c.target = U ∧ ∀ y, c.symm y = e y := by
  classical
  -- near every point `e` is a composition of charts
  have h1 : ∀ x ∈ U, ∃ b : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)), IsSmoothChart (𝓡 n) b ∧ x ∈ b.source ∧ b.source ⊆ U ∧
      MapsTo e b.source (interiorChartAt (𝓡 n) (e x)).source ∧
      ∀ y ∈ b.source, b y = interiorChartAt (𝓡 n) (e x) (e y) := fun x hx => by
    obtain ⟨b, hb, hxb, hbU, hm, hbe, -⟩ := exists_isSmoothChart_comp hU he hi
      (isSmoothChart_interiorChartAt (I := 𝓡 n) (e x)) hx (mem_interiorChartAt_source _)
    exact ⟨b, hb, hxb, hbU, hm, hbe⟩
  -- so the images of open sets are open
  have h2 : ∀ V ⊆ U, IsOpen V → IsOpen (e '' V) := fun V hVU hV => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, hb, hxb, hbU, hm, hbe⟩ := h1 x (hVU hx)
    set a := interiorChartAt (𝓡 n) (e x)
    have h3 : IsOpen (b '' (b.source ∩ V)) := b.isOpen_image_source_inter hV
    have h4 : b '' (b.source ∩ V) ⊆ a.target := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hbe y hy.1]
      exact a.map_source (hm hy.1)
    have h5 : IsOpen (a.symm '' (b '' (b.source ∩ V))) :=
      a.symm.isOpen_image_of_subset_source h3 h4
    have h6 : a.symm '' (b '' (b.source ∩ V)) ⊆ e '' V := by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [hbe y hy.1, a.left_inv (hm hy.1)]
      exact mem_image_of_mem e hy.2
    refine mem_of_superset (h5.mem_nhds ⟨b x, mem_image_of_mem b ⟨hxb, hx⟩, ?_⟩) h6
    rw [hbe x hxb, a.left_inv (hm hxb)]
  let g : M → EuclideanSpace ℝ (Fin n) := Function.invFunOn e U
  have hg : ∀ x ∈ U, g (e x) = x := fun x hx =>
    hinj (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  -- the inverse is smooth
  have hgs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ g (e '' U) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, hb, hxb, hbU, hm, hbe⟩ := h1 x hx
    have ha := isSmoothChart_interiorChartAt (I := 𝓡 n) (e x)
    have hxa : e x ∈ (interiorChartAt (𝓡 n) (e x)).source := hm hxb
    set a := interiorChartAt (𝓡 n) (e x)
    have h3 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (b.symm ∘ a) (e x) := by
      refine ContMDiffAt.comp (e x) ?_ (ha.contMDiffOn.contMDiffAt (a.open_source.mem_nhds hxa))
      refine hb.contMDiffOn_symm.contMDiffAt (b.open_target.mem_nhds ?_)
      rw [← hbe x hxb]
      exact b.map_source hxb
    refine (h3.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(h2 _ hbU b.open_source).mem_nhds (mem_image_of_mem e hxb)]
    rintro _ ⟨y, hy, rfl⟩
    rw [hg y (hbU hy), Function.comp_apply, ← hbe y hy, b.left_inv hy]
  let c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) :=
    { toFun := g
      invFun := e
      source := e '' U
      target := U
      map_source' := by
        rintro _ ⟨x, hx, rfl⟩
        rwa [hg x hx]
      map_target' := fun x hx => mem_image_of_mem e hx
      left_inv' := by
        rintro _ ⟨x, hx, rfl⟩
        rw [hg x hx]
      right_inv' := hg
      open_source := h2 U subset_rfl hU
      open_target := hU
      continuousOn_toFun := hgs.continuousOn
      continuousOn_invFun := he.continuousOn }
  refine ⟨c, ⟨⟨hgs, he⟩, fun y hy u w => ?_⟩, rfl, rfl, fun _ => rfl⟩
  exact inner_mfderiv_of_norm (hi y hy) u w

variable [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

/-- **The Laplacian depends only on the germ of the function.** -/
theorem laplaceAt_congr_of_eventuallyEq {f f' : M → ℝ} {x : M}
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) (h : f' =ᶠ[𝓝 x] f) :
    laplaceAt (𝓡 n) f' x = laplaceAt (𝓡 n) f x := by
  have hf' : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f' x := hf.congr_of_eventuallyEq h
  have h1 : ∀ᶠ y in 𝓝 x, gradAt (𝓡 n) f' y = gradAt (𝓡 n) f y := by
    filter_upwards [eventually_eventually_nhds.2 h] with y hy
    refine ext_inner_right ℝ fun z => ?_
    rw [inner_gradAt, inner_gradAt, mvfderiv_congr_of_eventuallyEq hy]
  simp only [laplaceAt, hessAt]
  rw [leviCivitaConnection_congr (contMDiffAt_gradAt hf') (contMDiffAt_gradAt hf) h1]

/-- **A local isometry preserves the Laplacian**: `(Δf) ∘ q = Δ(f ∘ q)`. -/
theorem IsLocalRiemannianIsometry.laplaceAt_eq {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [RiemannianBundle fun x : N => TangentSpace (𝓡 n) x]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : N => TangentSpace (𝓡 n) x] {q : N → M}
    (hq : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q) {f : M → ℝ} {x : N}
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (q x)) :
    laplaceAt (𝓡 n) f (q x) = laplaceAt (𝓡 n) (f ∘ q) x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)
  rw [laplaceAt_eq_sum_hessAt (f ∘ q) b, laplaceAt_eq_sum_hessAt f (b.map (hq.tangentEquiv x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [OrthonormalBasis.map_apply, hq.tangentEquiv_apply, hq.hessAt_eq hf]

namespace IsFlatChart

omit [IsManifold (𝓡 n) ∞ M] in
private theorem gramDensity_eq (hc : IsFlatChart c) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ c.target) (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
      (EuclideanSpace ℝ (Fin n))) :
    (metricInChart (𝓡 n) c y).gramDensity b = (innerSL ℝ).gramDensity b := by
  have h : metricInChart (𝓡 n) c y = innerSL ℝ := by
    ext u w
    exact congrFun (congrFun (funext fun u => funext fun w => hc.metricInChart_eq y hy u w) _) _
  rw [h]

/-- **The Laplacian in a flat chart** is that of `ℝⁿ`. -/
theorem laplaceAt_symm [T2Space M] (hc : IsFlatChart c) {f : M → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ c.target)
    (hf : ∀ᶠ z in 𝓝 (c.symm y), ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f z) :
    laplaceAt (𝓡 n) f (c.symm y) = Δ (f ∘ c.symm) y := by
  have hs := hc.isSmoothChart
  -- replace `f` by a smooth function on `M`, and its expression by a smooth function on `ℝⁿ`
  obtain ⟨g, hg, hgf⟩ := ContMDiffOn.exists_contMDiff_eventuallyEq (I := 𝓡 n) (f := f)
    (U := {z | ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f z}) (fun z hz => ContMDiffAt.contMDiffWithinAt hz) hf
  have h1 : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (g ∘ c.symm) c.target :=
    hg.comp_contMDiffOn hs.contMDiffOn_symm
  obtain ⟨φ, hφ, hφg⟩ := h1.exists_contMDiff_eventuallyEq (c.open_target.mem_nhds hy)
  have hφ' : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 hφ
  have h2 : f ∘ c.symm =ᶠ[𝓝 y] φ := by
    filter_upwards [hφg, (c.symm.continuousAt hy).eventually hgf] with z hz hz'
    rw [hz, Function.comp_apply, Function.comp_apply, hz']
  rw [(InnerProductSpace.laplacian_congr_nhds h2).self_of_nhds,
    laplaceAt_congr_of_eventuallyEq (hg _) hgf.symm,
    ← trace_fderiv_gradient (hφ'.of_le (by simp)), laplaceAt_eq_divAt_gradAt]
  -- the gradient in the chart
  have h3 : ∀ z ∈ c.target, φ =ᶠ[𝓝 z] g ∘ c.symm →
      fieldInChart (𝓡 n) c (gradAt (𝓡 n) g) z = ∇ φ z := fun z hz hzφ => by
    refine ext_inner_right ℝ fun w => ?_
    rw [← hc.metricInChart_eq z hz, hs.metricInChart_fieldInChart_gradAt hz, ← hzφ.fderiv_eq]
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
  have h4 := hs.trace_fderiv_smul_fieldInChart hy
    ((isContDiffMetric_of_isContMDiffRiemannianBundle (I := 𝓡 n) (M := M) (k := 1)
      (by simp)).contMDiff_gradAt hg (by simp))
  set δ := (innerSL ℝ).gramDensity (finBasis ℝ (EuclideanSpace ℝ (Fin n))) with hδ
  have h5 : (fun z => chartDensity (𝓡 n) c z • fieldInChart (𝓡 n) c (gradAt (𝓡 n) g) z)
      =ᶠ[𝓝 y] fun z => δ • ∇ φ z := by
    filter_upwards [c.open_target.mem_nhds hy, eventually_eventually_nhds.2 hφg] with z hz hz'
    rw [h3 z hz hz', chartDensity, hc.gramDensity_eq hz]
  have h6 : 0 < δ := by
    rw [hδ, ← hc.gramDensity_eq hy]
    exact chartDensity_pos hs hy
  have h7 : DifferentiableAt ℝ (∇ φ) y := by
    have h8 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ'.fderiv_right (by simp)
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      h8).differentiable one_ne_zero y
  rw [h5.fderiv_eq, fderiv_fun_const_smul h7, chartDensity, hc.gramDensity_eq hy, ← hδ] at h4
  have h8 : δ * LinearMap.trace ℝ _ (fderiv ℝ (∇ φ) y).toLinearMap =
      δ * divAt (𝓡 n) (gradAt (𝓡 n) g) (c.symm y) := by
    rw [← h4, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
  exact (mul_left_cancel₀ h6.ne' h8).symm

/-- **The integral over a flat chart** is that over its target. -/
theorem setIntegral_eq [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (hc : IsFlatChart c) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : M → G) :
    ∫ x in c.source, f x ∂riemannianVolume (𝓡 n) M = ∫ y in c.target, f (c.symm y) := by
  have := isContinuousRiemannianBundle_tangentSpace (I := 𝓡 n) (M := M)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [setIntegral_riemannianVolume_basis hc.isSmoothChart b.toBasis, b.addHaar_eq_volume]
  refine setIntegral_congr_fun c.open_target.measurableSet fun y hy => ?_
  have h2 : (Matrix.of fun i j => metricInChart (𝓡 n) c y (b.toBasis i) (b.toBasis j)) = 1 := by
    ext i j
    rw [Matrix.of_apply, hc.metricInChart_eq y hy, b.coe_toBasis, Matrix.one_apply]
    exact orthonormal_iff_ite.1 b.orthonormal i j
  simp only [ContinuousLinearMap.gramDensity, h2, Matrix.det_one, Real.sqrt_one, one_smul]

end IsFlatChart

/-! ### The distance -/

section dist

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M]
  {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

namespace IsFlatChart

omit [IsRiemannianManifold (𝓡 n) M] in
/-- The derivative of a flat chart preserves the norm. -/
theorem norm_mvfderiv (hc : IsFlatChart c) {x : M} (hx : x ∈ c.source)
    (v : TangentSpace (𝓡 n) x) : ‖mvfderiv (𝓡 n) c x v‖ = ‖v‖ := by
  have hs := hc.isSmoothChart
  let u : EuclideanSpace ℝ (Fin n) := hs.mfderivEquiv hx v
  have h1 : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hc.metricInChart_eq _ (c.map_source hx),
      metricInChart_apply_chart hs hx, ← real_inner_self_eq_norm_sq]
    have h2 : (hs.mfderivEquiv hx).symm u = v := (hs.mfderivEquiv hx).symm_apply_apply v
    rw [h2]
  exact (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg v)).1 h1

/-- **In a flat ball the distance from the centre is the Euclidean one.** -/
theorem dist_symm (hc : IsFlatChart c) {r : ℝ} (hr : ball 0 r ⊆ c.target)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 r) :
    dist (c.symm 0) (c.symm x) = ‖x‖ := by
  have hxr : ‖x‖ < r := mem_ball_zero_iff.1 hx
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 r :=
    mem_ball_self ((norm_nonneg x).trans_lt hxr)
  refine le_antisymm ?_ ?_
  · -- the segment from the centre
    have h1 : edist (c.symm 0) (c.symm x) ≤ ‖x‖ₑ := by
      have h2 : segment ℝ 0 x ⊆ c.target := ((convex_ball 0 r).segment_subset h0 hx).trans hr
      refine hc.isSmoothChart.edist_symm_le h2 fun w hw => ?_
      have h3 : ‖chartDerivSymm (𝓡 n) c w (x - 0)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← metricInChart_apply, hc.metricInChart_eq w (h2 hw),
          sub_zero, real_inner_self_eq_norm_sq]
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3).le
    rw [edist_dist, ← ofReal_norm] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg x)).1 h1
  · -- the function `min (‖c y‖, s)`, continued by the constant `s`
    classical
    obtain ⟨s, hxs, hsr⟩ := exists_between hxr
    let f : M → ℝ := fun y => if y ∈ c.source then min ‖c y‖ s else s
    have hsub : closedBall (0 : EuclideanSpace ℝ (Fin n)) s ⊆ c.target :=
      (closedBall_subset_ball hsr).trans hr
    have hK : IsClosed (c.symm '' closedBall (0 : EuclideanSpace ℝ (Fin n)) s) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hsub)).isClosed
    have h1 : LipschitzWith 1 f := by
      refine lipschitzWith_of_forall_eventually_edist_le (𝓡 n) one_ne_zero fun y => ?_
      simp only [ENNReal.coe_one, one_mul]
      by_cases hy : y ∈ c.source
      · obtain ⟨ρ, hρ, hρs⟩ := EMetric.mem_nhds_iff.1 (c.open_source.mem_nhds hy)
        filter_upwards [eball_mem_nhds y hρ] with z hz
        have h2 : edist (c y) (c z) ≤ (1 : NNReal) * edist y z :=
          edist_le_of_enorm_mvfderiv_le (I := 𝓡 n) c.open_source
            (hc.isSmoothChart.contMDiffOn.of_le (by simp)) (fun w hw v => by
              rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm, hc.norm_mvfderiv hw])
            hρs (by rwa [edist_comm])
        have h3 : f y = min ‖c y‖ s := ite_eq_left hy
        have h4 : f z = min ‖c z‖ s := ite_eq_left (hρs hz)
        rw [h3, h4, edist_comm, edist_comm z]
        rw [ENNReal.coe_one, one_mul] at h2
        refine le_trans ?_ h2
        have h5 : LipschitzWith 1 fun w : EuclideanSpace ℝ (Fin n) => min ‖w‖ s :=
          lipschitzWith_one_norm.min_const s
        simpa using h5 (c y) (c z)
      · have h2 : y ∉ c.symm '' closedBall (0 : EuclideanSpace ℝ (Fin n)) s := by
          rintro ⟨w, hw, rfl⟩
          exact hy (c.map_target (hsub hw))
        filter_upwards [hK.isOpen_compl.mem_nhds h2] with z hz
        have h3 : f y = s := ite_eq_right hy
        have h4 : f z = s := by
          by_cases hzs : z ∈ c.source
          · have h5 : s < ‖c z‖ := by
              by_contra h6
              exact hz ⟨c z, mem_closedBall_zero_iff.2 (not_lt.1 h6), c.left_inv hzs⟩
            exact (ite_eq_left hzs).trans (min_eq_right h5.le)
          · exact ite_eq_right hzs
        rw [h3, h4, edist_self]
        exact zero_le
    have h2 := h1.dist_le_mul (c.symm x) (c.symm 0)
    have h3 : f (c.symm x) = ‖x‖ := by
      refine (ite_eq_left (c.map_target (hr hx))).trans ?_
      rw [c.right_inv (hr hx), min_eq_left hxs.le]
    have h4 : f (c.symm 0) = 0 := by
      refine (ite_eq_left (c.map_target (hr h0))).trans ?_
      rw [c.right_inv (hr h0), norm_zero, min_eq_left ((norm_nonneg x).trans hxs.le)]
    rwa [h3, h4, Real.dist_eq, sub_zero, abs_norm, NNReal.coe_one, one_mul, dist_comm] at h2

end IsFlatChart

end dist

end
