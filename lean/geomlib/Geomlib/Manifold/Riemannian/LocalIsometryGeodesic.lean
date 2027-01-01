/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SmoothInverse
import Geomlib.Manifold.Riemannian.HopfRinow
import Geomlib.Manifold.Riemannian.LocalIsometry

/-!
# Isometric maps and geodesics

Context (true and complete): pure mathematics, Riemannian geometry.

`q : N → M` is smooth on an open set `U` of `N`, `N` and `M` have the same dimension, and the
derivatives of `q` at the points of `U` preserve the norm.

## Main statements

* `IsLocalRiemannianIsometry.of_norm`, `IsLocalRiemannianIsometry.comp`.
* `exists_isSmoothChart_comp`: for a chart `c` of `M` the map `c ∘ q` is a chart of `N`, and the
  metrics in the two charts are the same.
* `IsGeodesicOn.comp_of_isometric`: `q` maps geodesics in `U` to geodesics.
* `IsExpAt.apply_of_isometric`: `q(exp_x w) = exp_{q x}(dq w)`, if the geodesic stays in `U`.
* `IsLocalRiemannianIsometry.apply_exp`: the same for a local isometry of the whole manifold.
* `IsLocalRiemannianIsometry.eq_of_mfderiv_eq`: a local isometry of a complete connected manifold is
  determined by its value and its derivative at one point.
* `IsLocalRiemannianIsometry.finite_fibre`: the fibres in a compact manifold are finite.
-/

open Set Filter Module Bundle
open scoped Manifold Topology ContDiff

noncomputable section

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [RiemannianBundle fun x : N => TangentSpace (𝓡 n) x]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  {q : N → M} {U : Set N}

omit [IsManifold (𝓡 n) ∞ N] [IsManifold (𝓡 n) ∞ M] in
/-- A linear map of tangent spaces that preserves the norm preserves the scalar product. -/
theorem inner_mfderiv_of_norm {x : N}
    (hi : ∀ u : TangentSpace (𝓡 n) x, ‖mfderiv (𝓡 n) (𝓡 n) q x u‖ = ‖u‖)
    (u v : TangentSpace (𝓡 n) x) :
    (inner ℝ (mfderiv (𝓡 n) (𝓡 n) q x u) (mfderiv (𝓡 n) (𝓡 n) q x v) : ℝ) = inner ℝ u v :=
  LinearIsometry.inner_map_map
    (⟨(mfderiv (𝓡 n) (𝓡 n) q x).toLinearMap, hi⟩ :
      TangentSpace (𝓡 n) x →ₗᵢ[ℝ] TangentSpace (𝓡 n) (q x)) u v

omit [IsManifold (𝓡 n) ∞ N] [IsManifold (𝓡 n) ∞ M] in
/-- A linear isometry of the tangent spaces, from a derivative that preserves the norm. -/
def tangentEquivOfNorm {x : N}
    (hi : ∀ u : TangentSpace (𝓡 n) x, ‖mfderiv (𝓡 n) (𝓡 n) q x u‖ = ‖u‖) :
    TangentSpace (𝓡 n) x ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) (q x) :=
  LinearIsometryEquiv.ofSurjective
    (⟨(mfderiv (𝓡 n) (𝓡 n) q x).toLinearMap, hi⟩ :
      TangentSpace (𝓡 n) x →ₗᵢ[ℝ] TangentSpace (𝓡 n) (q x)) <| by
    let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (mfderiv (𝓡 n) (𝓡 n) q x).toLinearMap
    exact LinearMap.surjective_of_injective (f := L) (LinearIsometry.injective
      (⟨(mfderiv (𝓡 n) (𝓡 n) q x).toLinearMap, hi⟩ :
        TangentSpace (𝓡 n) x →ₗᵢ[ℝ] TangentSpace (𝓡 n) (q x)))

omit [IsManifold (𝓡 n) ∞ N] [IsManifold (𝓡 n) ∞ M] in
theorem tangentEquivOfNorm_apply {x : N}
    (hi : ∀ u : TangentSpace (𝓡 n) x, ‖mfderiv (𝓡 n) (𝓡 n) q x u‖ = ‖u‖)
    (u : TangentSpace (𝓡 n) x) : tangentEquivOfNorm hi u = mfderiv (𝓡 n) (𝓡 n) q x u := rfl

omit [IsManifold (𝓡 n) ∞ N] [IsManifold (𝓡 n) ∞ M] in
/-- In equal dimensions a smooth map whose derivatives preserve the norm is a local isometry. -/
theorem IsLocalRiemannianIsometry.of_norm (hq : ContMDiff (𝓡 n) (𝓡 n) ∞ q)
    (hi : ∀ (x : N) (u : TangentSpace (𝓡 n) x), ‖mfderiv (𝓡 n) (𝓡 n) q x u‖ = ‖u‖) :
    IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q where
  contMDiff := hq
  isInvertible x := ⟨(tangentEquivOfNorm (hi x)).toContinuousLinearEquiv, by ext1 u; rfl⟩
  inner_eq x := inner_mfderiv_of_norm (hi x)

omit [IsManifold (𝓡 n) ∞ N] [IsManifold (𝓡 n) ∞ M] in
/-- The composition of local isometries. -/
theorem IsLocalRiemannianIsometry.comp {N' : Type*} [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N']
    [RiemannianBundle fun x : N' => TangentSpace (𝓡 n) x]
    (hq : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q) {f : N' → N}
    (hf : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) f) :
    IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (q ∘ f) := by
  refine .of_norm (hq.contMDiff.comp hf.contMDiff) fun x u => ?_
  have h1 := mfderiv_comp x (hq.mdifferentiableAt (f x)) (hf.mdifferentiableAt x)
  rw [h1]
  exact (hq.norm_mfderiv (f x) _).trans (hf.norm_mfderiv x u)

omit [IsManifold (𝓡 n) ∞ M] in
/-- **The inverse function theorem** for a smooth map that preserves the metric: a chart `c` of `M`
gives the chart `c ∘ q` of `N`, and the metric is the same function in both charts. -/
theorem exists_isSmoothChart_comp (hU : IsOpen U) (hq : ContMDiffOn (𝓡 n) (𝓡 n) ∞ q U)
    (hi : ∀ x ∈ U, ∀ u : TangentSpace (𝓡 n) x, ‖mfderiv (𝓡 n) (𝓡 n) q x u‖ = ‖u‖)
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hc : IsSmoothChart (𝓡 n) c) {x : N}
    (hx : x ∈ U) (hxc : q x ∈ c.source) :
    ∃ b : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), IsSmoothChart (𝓡 n) b ∧
      x ∈ b.source ∧ b.source ⊆ U ∧ MapsTo q b.source c.source ∧ (∀ y ∈ b.source, b y = c (q y)) ∧
        ∀ z ∈ b.target, metricInChart (𝓡 n) b z = metricInChart (𝓡 n) c z := by
  have hxa := mem_interiorChartAt_source (I := 𝓡 n) x
  have ha := isSmoothChart_interiorChartAt (I := 𝓡 n) x
  set a := interiorChartAt (𝓡 n) x
  have hq' : ∀ y ∈ U, ContMDiffAt (𝓡 n) (𝓡 n) ∞ q y := fun y hy =>
    hq.contMDiffAt (hU.mem_nhds hy)
  have hO : IsOpen (U ∩ q ⁻¹' c.source) := hq.continuousOn.isOpen_inter_preimage hU c.open_source
  set W := chartSet a (U ∩ q ⁻¹' c.source)
  have hW : IsOpen W := isOpen_chartSet a hO
  have h1 : ContDiffOn ℝ ∞ (fun z => c (q (a.symm z))) W := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    exact hc.contMDiffOn.comp (hq.comp (ha.contMDiffOn_symm.mono inter_subset_left)
      fun z hz => hz.2.1) fun z hz => hz.2.2
  have h2 : (fderiv ℝ (fun z => c (q (a.symm z))) (a x)).IsInvertible := by
    have hz : a x ∈ a.target := a.map_source hxa
    have hax : a.symm (a x) = x := a.left_inv hxa
    have key : ∀ y, y = x → ∀ (_ : a.symm (a x) = y),
        Function.Injective (fderiv ℝ (fun z => c (q (a.symm z))) (a x)) := by
      intro y hyx hy
      have hyU : a.symm (a x) ∈ U := by rwa [hy, hyx]
      have hyc : q (a.symm (a x)) ∈ c.source := by rwa [hy, hyx]
      have h3 := (hc.mdifferentiableAt hyc).hasMFDerivAt.comp (a x)
        (((hq' _ hyU).mdifferentiableAt (by simp)).hasMFDerivAt.comp (a x)
          (ha.mdifferentiableAt_symm hz).hasMFDerivAt)
      have h4 : fderiv ℝ (fun z => c (q (a.symm z))) (a x) = _ :=
        (mfderiv_eq_fderiv (𝕜 := ℝ)).symm.trans h3.mfderiv
      intro u v huv
      have h5 : ∀ u, fderiv ℝ (fun z => c (q (a.symm z))) (a x) u =
          hc.mfderivEquiv hyc (mfderiv (𝓡 n) (𝓡 n) q (a.symm (a x))
            (chartDerivSymm (𝓡 n) a (a x) u)) := fun u =>
        congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u) h4
      rw [h5, h5] at huv
      refine (ha.bijective_chartDerivSymm hz).injective ?_
      have h6 := (hc.mfderivEquiv hyc).injective huv
      rw [← sub_eq_zero, ← map_sub] at h6
      rw [← sub_eq_zero, ← norm_eq_zero, ← hi _ hyU, h6, norm_zero]
    have h3 := key x rfl hax
    exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ (fun z => c (q (a.symm z))) (a x)).toLinearMap
      h3).toContinuousLinearEquiv, by ext1 u; rfl⟩
  have hxW : a x ∈ W := mem_chartSet_of_mem hxa ⟨hx, hxc⟩
  obtain ⟨Φ, hΦx, hΦW, hΦ, hΦs, hΦs'⟩ := h1.exists_openPartialHomeomorph hW hxW h2
  have hbs : ∀ y ∈ (a.trans Φ).source, y ∈ U ∧ q y ∈ c.source ∧ (a.trans Φ) y = c (q y) := by
    intro y hy
    have h3 := (hΦW hy.2).2
    have h4 : a.symm (a y) = y := a.left_inv hy.1
    change a.symm (a y) ∈ U ∩ q ⁻¹' c.source at h3
    rw [h4] at h3
    refine ⟨h3.1, h3.2, ?_⟩
    change Φ (a y) = _
    rw [hΦ, a.left_inv hy.1]
  have hb : IsSmoothChart (𝓡 n) (a.trans Φ) := ha.trans hΦs hΦs'
  set b := a.trans Φ
  refine ⟨b, hb, ⟨hxa, hΦx⟩, fun y hy => (hbs y hy).1, fun y hy => (hbs y hy).2.1,
    fun y hy => (hbs y hy).2.2, fun z hz => ?_⟩
  have h3 : ∀ z ∈ b.target, z ∈ c.target ∧ c.symm z = q (b.symm z) := fun z hz => by
    have h4 := hbs _ (b.map_target hz)
    have h5 : z = c (q (b.symm z)) := (b.right_inv hz).symm.trans h4.2.2
    refine ⟨h5 ▸ c.map_source h4.2.1, (congrArg c.symm h5).trans (c.left_inv h4.2.1)⟩
  have h5 : b.symm z ∈ U := (hbs _ (b.map_target hz)).1
  have h6 := (((hq' _ h5).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    (hb.mdifferentiableAt_symm hz).hasMFDerivAt).congr_of_eventuallyEq
      (f₁ := c.symm) (by filter_upwards [b.open_target.mem_nhds hz] with y hy using (h3 y hy).2)
  have h7 : ∀ u : EuclideanSpace ℝ (Fin n), (show EuclideanSpace ℝ (Fin n) from
      chartDerivSymm (𝓡 n) c z u) = (show EuclideanSpace ℝ (Fin n) from
        mfderiv (𝓡 n) (𝓡 n) q (b.symm z) (chartDerivSymm (𝓡 n) b z u)) := fun u =>
    congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u) h6.mfderiv
  ext u v
  rw [metricInChart_apply, metricInChart_apply, ← inner_mfderiv_of_norm (hi _ h5)]
  refine Eq.trans ?_ (TangentSpace.inner_congr_point (I := 𝓡 n) (h3 z hz).2 _ _).symm
  exact (congrArg₂ (inner ℝ (E := TangentSpace (𝓡 n) (q (b.symm z)))) (h7 u) (h7 v)).symm

variable [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : N => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [T2Space N] [T2Space M]

/-- **A smooth map that preserves the metric maps geodesics to geodesics.** -/
theorem IsGeodesicOn.comp_of_isometric {γ : ℝ → N} {s : Set ℝ} (hγ : IsGeodesicOn (n := n) γ s)
    (hs : IsOpen s) (hU : IsOpen U) (hq : ContMDiffOn (𝓡 n) (𝓡 n) ∞ q U)
    (hi : ∀ x ∈ U, ∀ u : TangentSpace (𝓡 n) x, ‖mfderiv (𝓡 n) (𝓡 n) q x u‖ = ‖u‖)
    (hm : MapsTo γ s U) : IsGeodesicOn (n := n) (q ∘ γ) s := by
  -- near every time of `s`
  have key : ∀ t : s, ∃ r : Set ℝ, IsOpen r ∧ t.1 ∈ r ∧ IsGeodesicOn (n := n) (q ∘ γ) r := by
    rintro ⟨t, ht⟩
    have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) (q (γ t))
    have hxc := mem_interiorChartAt_source (I := 𝓡 n) (q (γ t))
    set c := interiorChartAt (𝓡 n) (q (γ t))
    obtain ⟨b, hb, hxb, -, hbc, hbq, hg⟩ := exists_isSmoothChart_comp hU hq hi hc (hm ht) hxc
    have h1 : γ ⁻¹' b.source ∈ 𝓝 t :=
      (hγ.contMDiffAt hs ht).continuousAt.preimage_mem_nhds (b.open_source.mem_nhds hxb)
    obtain ⟨r, hr, hro, htr⟩ := mem_nhds_iff.1 (inter_mem h1 (hs.mem_nhds ht))
    refine ⟨r, hro, htr, ?_⟩
    obtain ⟨h2, h3⟩ := (isGeodesicOn_iff_chart hb hro fun r hr' => (hr hr').1).1
      (hγ.mono fun r hr' => (hr hr').2)
    have h4 : EqOn (c ∘ q ∘ γ) (b ∘ γ) r := fun r hr' => (hbq _ (hr hr').1).symm
    have h5 : ∀ u ∈ r, deriv (c ∘ q ∘ γ) =ᶠ[𝓝 u] deriv (b ∘ γ) := fun u hu =>
      (h4.eventuallyEq_of_mem (hro.mem_nhds hu)).deriv
    refine (isGeodesicOn_iff_chart hc hro fun r hr' => hbc (hr hr').1).2
      ⟨h2.congr h4, fun u hu => ?_⟩
    have h6 : b (γ u) ∈ b.target := b.map_source (hr hu).1
    have h7 : metricInChart (𝓡 n) b =ᶠ[𝓝 (b (γ u))] metricInChart (𝓡 n) c := by
      filter_upwards [b.open_target.mem_nhds h6] with z hz using hg z hz
    have h8 := (h3 u hu).congr_of_eventuallyEq (h5 u hu)
    refine h8.congr_deriv ?_
    have h9 : c ((q ∘ γ) u) = b (γ u) := h4 hu
    change _ = geodesicAccel _ (c ((q ∘ γ) u)) (deriv (c ∘ q ∘ γ) u)
    rw [h9, (h5 u hu).self_of_nhds, geodesicAccel, geodesicAccel, h7.fderiv_eq, h7.self_of_nhds]
  choose r hr htr h using key
  exact (IsGeodesicOn.iUnion hr h).mono fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, htr ⟨t, ht⟩⟩

omit [IsManifold (𝓡 n) ∞ N] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle fun x : N => TangentSpace (𝓡 n) x]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : N => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [T2Space N] [T2Space M] in
/-- The velocity of the image of a curve. -/
private theorem velocity_comp_manifold {γ : ℝ → N} {t : ℝ}
    (hq : MDifferentiableAt (𝓡 n) (𝓡 n) q (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t) :
    velocity (𝓡 n) (q ∘ γ) t = mfderiv (𝓡 n) (𝓡 n) q (γ t) (velocity (𝓡 n) γ t) :=
  congrArg (fun L : ℝ →L[ℝ] TangentSpace (𝓡 n) (q (γ t)) => L 1) (mfderiv_comp t hq hγ)

/-- **The exponential map commutes with a map that preserves the metric**:
`q(exp_x w) = exp_{q x}(dq w)`, if the whole geodesic `t ↦ exp_x(t w)` lies in `U`. -/
theorem IsExpAt.apply_of_isometric {x : N} {e : TangentSpace (𝓡 n) x → N}
    (he : IsExpAt (𝓡 n) x e) {e' : TangentSpace (𝓡 n) (q x) → M} (he' : IsExpAt (𝓡 n) (q x) e')
    (hU : IsOpen U) (hq : ContMDiffOn (𝓡 n) (𝓡 n) ∞ q U)
    (hi : ∀ x ∈ U, ∀ u : TangentSpace (𝓡 n) x, ‖mfderiv (𝓡 n) (𝓡 n) q x u‖ = ‖u‖)
    {w : TangentSpace (𝓡 n) x} (hw : ∀ t : ℝ, e (t • w) ∈ U) :
    q (e w) = e' (mfderiv (𝓡 n) (𝓡 n) q x w) := by
  have h0 : e ((0 : ℝ) • w) = x := by rw [zero_smul, he.map_zero]
  have hqd : MDifferentiableAt (𝓡 n) (𝓡 n) q (e ((0 : ℝ) • w)) :=
    (hq.contMDiffAt (hU.mem_nhds (hw 0))).mdifferentiableAt (by simp)
  have h1 : IsGeodesic (𝓡 n) (q ∘ fun t : ℝ => e (t • w)) := isGeodesicOn_univ.1
    (((he.isGeodesic w).isGeodesicOn univ).comp_of_isometric isOpen_univ hU hq hi fun t _ => hw t)
  have h2 := h1.eq_of_velocity_eq (he'.isGeodesic (mfderiv (𝓡 n) (𝓡 n) q x w)) (by
    rw [Function.comp_apply, h0, zero_smul, he'.map_zero]) (by
      refine Eq.trans ?_ (he'.velocity_zero _).symm
      refine (velocity_comp_manifold (γ := fun t : ℝ => e (t • w)) hqd
        ((he.isGeodesic w).1.mdifferentiableAt (by simp))).trans ?_
      exact apply_tangent_congr (I := 𝓡 n) (fun y u => (show EuclideanSpace ℝ (Fin n) from
        mfderiv (𝓡 n) (𝓡 n) q y u)) h0 (he.velocity_zero w))
  simpa using congrFun h2 1

namespace IsLocalRiemannianIsometry

/-- **The exponential map commutes with a local isometry.** -/
theorem apply_exp (hq : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q) {x : N}
    {e : TangentSpace (𝓡 n) x → N} (he : IsExpAt (𝓡 n) x e) {e' : TangentSpace (𝓡 n) (q x) → M}
    (he' : IsExpAt (𝓡 n) (q x) e') (w : TangentSpace (𝓡 n) x) :
    q (e w) = e' (mfderiv (𝓡 n) (𝓡 n) q x w) :=
  he.apply_of_isometric he' isOpen_univ hq.contMDiff.contMDiffOn
    (fun x _ u => hq.norm_mfderiv x u) fun _ => mem_univ _

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : N => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [T2Space N] [T2Space M] in
/-- A local isometry is injective near every point. -/
theorem exists_injOn (hq : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q) (x : N) :
    ∃ O : Set N, IsOpen O ∧ x ∈ O ∧ InjOn q O := by
  obtain ⟨b, -, h1, -, -, h2, -⟩ := exists_isSmoothChart_comp isOpen_univ
    hq.contMDiff.contMDiffOn (fun x _ u => hq.norm_mfderiv x u)
    (isSmoothChart_interiorChartAt (I := 𝓡 n) (q x)) (mem_univ x) (mem_interiorChartAt_source _)
  exact ⟨b.source, b.open_source, h1, fun y hy z hz h => b.injOn hy hz (by
    rw [h2 y hy, h2 z hz, h])⟩

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : N => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [T2Space N] in
/-- The fibres of a local isometry of a compact manifold are finite. -/
theorem finite_fibre [CompactSpace N] (hq : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q) (z : M) :
    (q ⁻¹' {z}).Finite := by
  have h1 : IsCompact (q ⁻¹' {z}) :=
    (isClosed_singleton.preimage hq.contMDiff.continuous).isCompact
  refine h1.finite (isDiscrete_iff_discreteTopology.2 ?_)
  refine discreteTopology_subtype_iff'.2 fun x hx => ?_
  obtain ⟨O, hO, hxO, hi⟩ := hq.exists_injOn x
  refine ⟨O, hO, Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 ⟨hxO, hx⟩)⟩
  exact hi hy.1 hxO ((show q y = z from hy.2).trans (show q x = z from hx).symm)

end IsLocalRiemannianIsometry

section complete

variable {N : Type*} [MetricSpace N] [CompleteSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [RiemannianBundle fun x : N => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : N => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) N]
  {M : Type*} [MetricSpace M] [CompleteSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] {q q' : N → M}

namespace IsLocalRiemannianIsometry

/-- **A local isometry of a complete connected manifold is determined by its value and its
derivative at one point.** That `N` is connected follows from `IsRiemannianManifold`, because the
distance of two points is finite. -/
theorem eq_of_mfderiv_eq (hq : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q)
    (hq' : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q') {x : N} (h0 : q x = q' x)
    (h1 : ∀ u : TangentSpace (𝓡 n) x,
      (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) q x u) =
        (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) q' x u)) : q = q' := by
  obtain ⟨e, he⟩ := exists_isExpAt (n := n) x
  choose E hE using exists_isExpAt (n := n) (M := M)
  funext y
  obtain ⟨w, rfl, -⟩ := he.exists_norm_eq_dist y
  rw [hq.apply_exp he (hE _), hq'.apply_exp he (hE _)]
  exact apply_tangent_congr (I := 𝓡 n) (fun z u => E z u) h0 (h1 w)

/-- A local isometry from a complete manifold to a connected manifold is surjective. -/
theorem surjective [Nonempty N] (hq : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q) :
    Function.Surjective q := by
  obtain ⟨x⟩ : Nonempty N := inferInstance
  obtain ⟨e, he⟩ := exists_isExpAt (n := n) x
  obtain ⟨e', he'⟩ := exists_isExpAt (n := n) (q x)
  intro z
  obtain ⟨v, rfl, -⟩ := he'.exists_norm_eq_dist z
  obtain ⟨w, rfl⟩ := hq.surjective_mfderiv x v
  exact ⟨e w, hq.apply_exp he he' w⟩

/-- A local isometry does not increase distances. -/
theorem dist_le (hq : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q) (x y : N) :
    dist (q x) (q y) ≤ dist x y := by
  obtain ⟨e, he⟩ := exists_isExpAt (n := n) x
  obtain ⟨e', he'⟩ := exists_isExpAt (n := n) (q x)
  obtain ⟨w, rfl, hw⟩ := he.exists_norm_eq_dist y
  rw [hq.apply_exp he he', ← hw, ← hq.norm_mfderiv]
  exact he'.dist_le_norm _

/-- A point over `z` at the distance `d(q x, z)` from `x`. -/
theorem exists_dist_eq (hq : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) q) (x : N) (z : M) :
    ∃ y, q y = z ∧ dist x y = dist (q x) z := by
  obtain ⟨e, he⟩ := exists_isExpAt (n := n) x
  obtain ⟨e', he'⟩ := exists_isExpAt (n := n) (q x)
  obtain ⟨v, rfl, hv⟩ := he'.exists_norm_eq_dist z
  obtain ⟨w, rfl⟩ := hq.surjective_mfderiv x v
  have h1 := hq.apply_exp he he' w
  refine ⟨e w, h1, le_antisymm ?_ ?_⟩
  · rw [← hv, hq.norm_mfderiv]
    exact he.dist_le_norm w
  · rw [← h1]
    exact hq.dist_le x (e w)

end IsLocalRiemannianIsometry

end complete

end
