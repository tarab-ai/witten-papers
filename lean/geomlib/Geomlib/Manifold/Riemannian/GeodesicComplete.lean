/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.Distance
import Geomlib.Manifold.Riemannian.Construct
import Geomlib.Manifold.Riemannian.GeodesicEquation

/-!
# Geodesics of a complete manifold, the exponential map

On a compact set all geodesics with bounded speed exist for a common time. A geodesic with the speed
`R` stays for the times `|t| ≤ N` in the closed ball of radius `R N`; in a complete manifold this
ball is compact, so the geodesic can be continued to all times. The value at the time `1`, as a
function of the first velocity, is the exponential map. It is smooth, because the local flow of the
geodesics is smooth.

## Main statements

* `exists_uniform_time`: a common time of existence on a compact set.
* `IsGeodesicOn.dist_le`: the distance of two points of a geodesic is at most the length between
  them.
* `exists_isGeodesic`: in a complete manifold the geodesics exist for all times.
* `contMDiff_family_of_contMDiff`: **geodesics depend smoothly on the time and on a parameter**, if
  the initial points and the initial velocities do.
* `contMDiff_of_isGeodesic`: the geodesics from a point depend smoothly on the time and the first
  velocity.
* `exists_isExpAt`: **the exponential map of a complete manifold.**

## References

* M. P. do Carmo, *Riemannian Geometry*, Chapters 3 and 7.
-/

open Set Filter Module Bundle MeasureTheory Metric CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

section local_theory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

/-- Near a point all geodesics with bounded speed exist for a common time. -/
private theorem exists_uniform_time_nhds [T2Space M] (x : M) (R : ℝ) :
    ∃ N ∈ 𝓝 x, ∃ δ > 0, ∀ y ∈ N, ∀ v : TangentSpace (𝓡 n) y, ‖v‖ ≤ R → ∃ γ : ℝ → M,
      IsGeodesicOn (n := n) γ (Ioo (-δ) δ) ∧ γ 0 = y ∧
        (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ 0) =
          (show EuclideanSpace ℝ (Fin n) from v) := by
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x :=
    IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (k := ∞) inferInstance
  have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) x
  have hxc := mem_interiorChartAt_source (I := 𝓡 n) x
  set c := interiorChartAt (𝓡 n) x
  obtain ⟨U, hU, hzU, δ, hδ, φ, -, h⟩ := exists_smooth_local_geodesics hc
    (z₀ := (c x, 0)) (c.map_source hxc)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hU.mem_nhds hzU)
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
  obtain ⟨ρ, hρ, hρc⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (c.open_target.mem_nhds (c.map_source hxc))
  obtain ⟨C, hC, hCb⟩ := exists_norm_chartDerivSymm_comparison hc (isCompact_closedBall (c x) ρ) hρc
  -- the factor of the time
  let l : ℝ := r / (C * (|R| + 1))
  have hl : 0 < l := by positivity
  have hlr : l * (C * |R|) < r := by
    have h1 : l * (C * (|R| + 1)) = r := div_mul_cancel₀ _ (by positivity)
    have h2 : 0 < l * C := by positivity
    linarith
  have hcx : ContinuousAt c x := c.continuousAt hxc
  refine ⟨c.source ∩ c ⁻¹' (A ∩ closedBall (c x) ρ), inter_mem (c.open_source.mem_nhds hxc)
    (hcx.preimage_mem_nhds (inter_mem hA (closedBall_mem_nhds _ hρ))), l * δ, by positivity, ?_⟩
  rintro y ⟨hy, hyA, hyρ⟩ v hv
  set ξ := hc.mfderivEquiv hy v with hξ
  have hξn : ‖ξ‖ ≤ C * |R| := by
    refine ((hCb (c y) hyρ ξ).2).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    refine le_trans (le_of_eq ?_) (hv.trans (le_abs_self R))
    refine apply_tangent_congr (I := 𝓡 n) (fun x u => ‖u‖) (c.left_inv hy) ?_
    exact (hc.mfderivEquiv hy).symm_apply_apply v
  have hz : (c y, l • ξ) ∈ U := by
    refine hAB ⟨hyA, hrB (mem_ball_zero_iff.2 ?_)⟩
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    exact (mul_le_mul_of_nonneg_left hξn hl.le).trans_lt hlr
  obtain ⟨h1, h2, h3, h4⟩ := h _ hz
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hmap : ∀ t ∈ Ioo (-(l * δ)) (l * δ), l⁻¹ * t ∈ Ioo (-δ) δ := fun t ht => by
    rw [mem_Ioo, ← abs_lt] at ht ⊢
    rwa [abs_mul, abs_of_pos (inv_pos.2 hl), inv_mul_lt_iff₀ hl]
  have h5 : IsGeodesicOn (n := n) (fun t => c.symm (φ ((c y, l • ξ), l⁻¹ * t + 0)))
      (Ioo (-(l * δ)) (l * δ)) := by
    refine (h4.comp_affine isOpen_Ioo l⁻¹ 0).mono fun t ht => ?_
    rw [mem_preimage, add_zero]
    exact hmap t ht
  have h0l : (0 : ℝ) ∈ Ioo (-(l * δ)) (l * δ) := ⟨neg_lt_zero.2 (by positivity), by positivity⟩
  have h6 : c.symm (φ ((c y, l • ξ), l⁻¹ * 0 + 0)) = y := by
    rw [mul_zero, add_zero, h2, c.left_inv hy]
  refine ⟨_, h5, h6, ?_⟩
  refine (hc.velocity_eq_iff (h5.mdifferentiableAt isOpen_Ioo h0l) hy h6 v).2 ?_
  have h7 : (c ∘ fun t => c.symm (φ ((c y, l • ξ), l⁻¹ * t + 0))) =ᶠ[𝓝 0]
      fun t => φ ((c y, l • ξ), l⁻¹ * t) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0l] with t ht
    rw [Function.comp_apply, add_zero, c.right_inv (h1 _ (hmap t ht))]
  rw [h7.deriv_eq, deriv_comp_mul_left (f := fun t => φ ((c y, l • ξ), t)), mul_zero, h3,
    smul_smul, inv_mul_cancel₀ hl.ne', one_smul]

/-- On a compact set all geodesics with bounded speed exist for a common time. -/
theorem exists_uniform_time [T2Space M] {K : Set M} (hK : IsCompact K) (R : ℝ) :
    ∃ δ > 0, ∀ x ∈ K, ∀ v : TangentSpace (𝓡 n) x, ‖v‖ ≤ R → ∃ γ : ℝ → M,
      IsGeodesicOn (n := n) γ (Ioo (-δ) δ) ∧ γ 0 = x ∧
        (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ 0) =
          (show EuclideanSpace ℝ (Fin n) from v) := by
  refine hK.induction_on (p := fun K => ∃ δ > 0, ∀ x ∈ K, ∀ v : TangentSpace (𝓡 n) x, ‖v‖ ≤ R →
    ∃ γ : ℝ → M, IsGeodesicOn (n := n) γ (Ioo (-δ) δ) ∧ γ 0 = x ∧
      (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ 0) =
        (show EuclideanSpace ℝ (Fin n) from v)) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun x hx => hx.elim⟩
  · rintro s t hst ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩
    refine ⟨min δ δ', lt_min hδ hδ', fun x hx v hv => ?_⟩
    rcases hx with hx | hx
    · obtain ⟨γ, h1, h2⟩ := h x hx v hv
      exact ⟨γ, h1.mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)), h2⟩
    · obtain ⟨γ, h1, h2⟩ := h' x hx v hv
      exact ⟨γ, h1.mono (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)), h2⟩
  · intro x _
    obtain ⟨N, hN, h⟩ := exists_uniform_time_nhds (n := n) x R
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, h⟩

/-- **Smooth dependence, one step.** If at a time `s` near `t₁` the point and the velocity of the
geodesics `Γ v` are smooth functions of the parameter `v` near `v₀`, in a chart at `Γ v₀ t₁`, then
`Γ` is smooth near `(v₀, t₁)`. -/
private theorem eventually_contMDiffAt_of_near [T2Space M] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {Γ : P → ℝ → M} (h : ∀ v, IsGeodesic (𝓡 n) (Γ v)) (v₀ : P) (t₁ : ℝ)
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hc : IsSmoothChart (𝓡 n) c)
    (hxc : Γ v₀ t₁ ∈ c.source) : ∀ᶠ s in 𝓝 t₁, (∀ᶠ v in 𝓝 v₀, Γ v s ∈ c.source ∧
      ContDiffAt ℝ ∞ (fun v => (c (Γ v s), deriv (c ∘ Γ v) s)) v) →
        ∀ᶠ z in 𝓝 (v₀, t₁), ContMDiffAt 𝓘(ℝ, P × ℝ) (𝓡 n) ∞ (fun z : P × ℝ => Γ z.1 z.2) z := by
  obtain ⟨U, hU, hzU, δ, hδ, φ, hφ, hφg⟩ := exists_smooth_local_geodesics hc
    (z₀ := (c (Γ v₀ t₁), deriv (c ∘ Γ v₀) t₁)) (c.map_source hxc)
  -- the data of the geodesic `Γ v₀` are continuous at `t₁`
  have h1 : ContinuousAt (fun s => (c (Γ v₀ s), deriv (c ∘ Γ v₀) s)) t₁ := by
    have h4 : ContDiffAt ℝ ∞ (c ∘ Γ v₀) t₁ := ((hc.contMDiffOn.contMDiffAt
      (c.open_source.mem_nhds hxc)).comp t₁ (h v₀).1.contMDiffAt).contDiffAt
    have h5 : ContinuousAt (fun r => fderiv ℝ (c ∘ Γ v₀) r 1) t₁ :=
      (h4.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
    simp only [fderiv_apply_one_eq_deriv] at h5
    exact h4.continuousAt.prodMk h5
  filter_upwards [h1.eventually (hU.mem_nhds hzU), Ioo_mem_nhds (sub_lt_self t₁ hδ)
    (lt_add_of_pos_right t₁ hδ)] with s hsU hs hsd
  -- the geodesics near `v₀` are given by the local flow
  have h2 : ∀ᶠ v in 𝓝 v₀, Γ v s ∈ c.source ∧
      ContDiffAt ℝ ∞ (fun v => (c (Γ v s), deriv (c ∘ Γ v) s)) v ∧
        (c (Γ v s), deriv (c ∘ Γ v) s) ∈ U := by
    filter_upwards [hsd, hsd.self_of_nhds.2.continuousAt.eventually (hU.mem_nhds hsU)]
      with v hv hvU using ⟨hv.1, hv.2, hvU⟩
  have h3 : ∀ v, Γ v s ∈ c.source → (c (Γ v s), deriv (c ∘ Γ v) s) ∈ U →
      ∀ r ∈ Ioo (s - δ) (s + δ),
        Γ v r = c.symm (φ ((c (Γ v s), deriv (c ∘ Γ v) s), r - s)) := by
    intro v hvs hvU
    obtain ⟨g1, g2, g3, g4⟩ := hφg _ hvU
    have g5 : IsGeodesicOn (n := n)
        (fun r => c.symm (φ ((c (Γ v s), deriv (c ∘ Γ v) s), 1 * r + -s)))
        (Ioo (s - δ) (s + δ)) := by
      refine (g4.comp_affine isOpen_Ioo 1 (-s)).mono fun r hr => ?_
      rw [mem_preimage, one_mul, ← sub_eq_add_neg]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hss : s ∈ Ioo (s - δ) (s + δ) := ⟨sub_lt_self s hδ, lt_add_of_pos_right s hδ⟩
    have g6 : Γ v s = c.symm (φ ((c (Γ v s), deriv (c ∘ Γ v) s), 1 * s + -s)) := by
      rw [one_mul, add_neg_cancel, g2, c.left_inv hvs]
    have g7 := ((h v).isGeodesicOn (Ioo (s - δ) (s + δ))).eqOn g5 hss g6 ?_
    · intro r hr
      exact (g7 hr).trans (congrArg (fun t => c.symm (φ ((c (Γ v s), deriv (c ∘ Γ v) s), t)))
        (by ring))
    · refine (hc.velocity_eq_velocity_iff (((h v).isGeodesicOn _).mdifferentiableAt isOpen_Ioo hss)
        (g5.mdifferentiableAt isOpen_Ioo hss) hvs g6).2 ?_
      have g8 : (c ∘ fun r => c.symm (φ ((c (Γ v s), deriv (c ∘ Γ v) s), 1 * r + -s))) =ᶠ[𝓝 s]
          fun r => φ ((c (Γ v s), deriv (c ∘ Γ v) s), r - s) := by
        filter_upwards [isOpen_Ioo.mem_nhds hss] with r hr
        rw [Function.comp_apply, one_mul, ← sub_eq_add_neg, c.right_inv]
        exact g1 _ ⟨by linarith [hr.1], by linarith [hr.2]⟩
      rw [g8.deriv_eq, deriv_comp_sub_const (f := fun t => φ ((c (Γ v s), deriv (c ∘ Γ v) s), t)),
        sub_self, g3]
  -- the right-hand side is smooth
  have h4 : ∀ᶠ z in 𝓝 (v₀, t₁), (Γ z.1 s ∈ c.source ∧
      ContDiffAt ℝ ∞ (fun v => (c (Γ v s), deriv (c ∘ Γ v) s)) z.1 ∧
        (c (Γ z.1 s), deriv (c ∘ Γ z.1) s) ∈ U) ∧ z.2 ∈ Ioo (s - δ) (s + δ) := by
    refine ((continuousAt_fst : ContinuousAt Prod.fst (v₀, t₁)).eventually h2).and
      ((continuousAt_snd : ContinuousAt Prod.snd (v₀, t₁)).eventually ?_)
    exact Ioo_mem_nhds (by linarith [hs.2]) (by linarith [hs.1])
  filter_upwards [h4.eventually_nhds] with z hz
  obtain ⟨⟨k1, k2, k3⟩, k4⟩ := hz.self_of_nhds
  have k5 : z.2 - s ∈ Ioo (-δ) δ := ⟨by linarith [k4.1], by linarith [k4.2]⟩
  have k6 : ContDiffAt ℝ ∞ (fun z : P × ℝ =>
      φ ((c (Γ z.1 s), deriv (c ∘ Γ z.1) s), z.2 - s)) z := by
    have k7 : ContDiffAt ℝ ∞ φ ((c (Γ z.1 s), deriv (c ∘ Γ z.1) s), z.2 - s) :=
      hφ.contDiffAt ((hU.prod isOpen_Ioo).mem_nhds ⟨k3, k5⟩)
    have k8 : ContDiffAt ℝ ∞ (fun z : P × ℝ => (c (Γ z.1 s), deriv (c ∘ Γ z.1) s)) z :=
      ContDiffAt.comp (g := fun v => (c (Γ v s), deriv (c ∘ Γ v) s)) z k2 contDiffAt_fst
    exact ContDiffAt.comp (g := φ) z k7 (k8.prodMk (contDiffAt_snd.sub contDiffAt_const))
  have k9 := (hc.contMDiffOn_symm.contMDiffAt
    (c.open_target.mem_nhds ((hφg _ k3).1 _ k5))).comp z k6.contMDiffAt
  refine k9.congr_of_eventuallyEq ?_
  filter_upwards [hz] with w hw using h3 w.1 hw.1.1 hw.1.2.2 w.2 hw.2

/-- **Geodesics depend smoothly on the time and on a parameter**, if the initial point `q v` and
the initial velocity are smooth functions of the parameter `v`. -/
theorem contMDiff_family_of_contMDiff [T2Space M] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {Γ : P → ℝ → M} (h : ∀ v, IsGeodesic (𝓡 n) (Γ v)) {q : P → M}
    (hq : ContMDiff 𝓘(ℝ, P) (𝓡 n) ∞ q) (h0 : ∀ v, Γ v 0 = q v)
    (hd : ∀ {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}, IsSmoothChart (𝓡 n) c →
      ∀ v, q v ∈ c.source → ContDiffAt ℝ ∞ (fun v => deriv (c ∘ Γ v) 0) v) :
    ContMDiff 𝓘(ℝ, P × ℝ) (𝓡 n) ∞ fun z : P × ℝ => Γ z.1 z.2 := by
  suffices hS : ∀ v₀ : P, {t : ℝ | ∀ᶠ z in 𝓝 (v₀, t),
      ContMDiffAt 𝓘(ℝ, P × ℝ) (𝓡 n) ∞ (fun z : P × ℝ => Γ z.1 z.2) z} = univ from
    fun z => (eq_univ_iff_forall.1 (hS z.1) z.2).self_of_nhds
  intro v₀
  refine IsClopen.eq_univ ⟨?_, ?_⟩ ⟨0, ?_⟩
  · -- closed
    refine isClosed_iff_frequently.2 fun t₁ hf => ?_
    have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) (Γ v₀ t₁)
    have hxc := mem_interiorChartAt_source (I := 𝓡 n) (Γ v₀ t₁)
    set c := interiorChartAt (𝓡 n) (Γ v₀ t₁)
    have h1 := eventually_contMDiffAt_of_near h v₀ t₁ hc hxc
    have h2 : ∀ᶠ s in 𝓝 t₁, Γ v₀ s ∈ c.source :=
      (h v₀).1.continuous.continuousAt.eventually (c.open_source.mem_nhds hxc)
    obtain ⟨s, hs, hs1, hs2⟩ := (hf.and_eventually (h1.and h2)).exists
    refine hs1 ?_
    -- the point and the velocity at the time `s` are smooth functions of the parameter
    have hsm : ∀ᶠ z in 𝓝 (v₀, s), Γ z.1 z.2 ∈ c.source ∧
        ContDiffAt ℝ ∞ (fun z : P × ℝ => c (Γ z.1 z.2)) z := by
      have h3 : ∀ᶠ z in 𝓝 (v₀, s), Γ z.1 z.2 ∈ c.source :=
        hs.self_of_nhds.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hs2)
      filter_upwards [hs, h3] with z hz hz'
      exact ⟨hz', ((hc.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hz')).comp z hz).contDiffAt⟩
    have hsv : ContinuousAt (fun v : P => (v, s)) v₀ := by fun_prop
    filter_upwards [hsv.eventually hsm.eventually_nhds] with v hv
    obtain ⟨hv1, hv2⟩ := hv.self_of_nhds
    refine ⟨hv1, ?_⟩
    have h4 : ContDiffAt ℝ ∞ (fun v : P => (v, s)) v := by fun_prop
    refine (ContDiffAt.comp (g := fun z : P × ℝ => c (Γ z.1 z.2)) v hv2 h4).prodMk ?_
    have h5 : ContDiffAt ℝ ∞ (fun v : P =>
        fderiv ℝ (fun z : P × ℝ => c (Γ z.1 z.2)) (v, s) ((0 : P), (1 : ℝ))) v :=
      (ContDiffAt.comp (g := fderiv ℝ fun z : P × ℝ => c (Γ z.1 z.2)) v
        (hv2.fderiv_right (m := ∞) le_rfl) h4).clm_apply contDiffAt_const
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [(show ContinuousAt (fun v : P => (v, s)) v by fun_prop).eventually hv]
      with w hw
    exact ((hw.2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s w).prodMk (hasDerivAt_id s))).deriv
  · -- open
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    have h1 : ContinuousAt (fun t : ℝ => (v₀, t)) t := by fun_prop
    exact h1.eventually (Filter.Eventually.eventually_nhds ht)
  · -- the time `0`
    have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) (Γ v₀ 0)
    have hxc := mem_interiorChartAt_source (I := 𝓡 n) (Γ v₀ 0)
    set c := interiorChartAt (𝓡 n) (Γ v₀ 0)
    have hp : q v₀ ∈ c.source := h0 v₀ ▸ hxc
    have hp' : ∀ᶠ v in 𝓝 v₀, q v ∈ c.source :=
      hq.continuous.continuousAt.eventually (c.open_source.mem_nhds hp)
    refine (eventually_contMDiffAt_of_near h v₀ 0 hc hxc).self_of_nhds ?_
    filter_upwards [hp'] with v hv
    rw [h0 v]
    refine ⟨hv, ContDiffAt.prodMk ?_ (hd hc v hv)⟩
    simp only [h0]
    exact ((hc.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hv)).comp v (hq v)).contDiffAt

end local_theory

section complete

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

section distance

variable [IsRiemannianManifold (𝓡 n) M]

/-- The distance of two points of a geodesic is at most the length between them. -/
theorem IsGeodesicOn.dist_le {γ : ℝ → M} {a b t₀ t₁ t₂ : ℝ}
    (h : IsGeodesicOn (n := n) γ (Ioo a b)) (h₀ : t₀ ∈ Ioo a b) (h₁ : t₁ ∈ Ioo a b)
    (h₂ : t₂ ∈ Ioo a b) : dist (γ t₁) (γ t₂) ≤ ‖velocity (𝓡 n) γ t₀‖ * |t₂ - t₁| := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [dist_comm, abs_sub_comm]
    exact this h₂ h₁ (le_of_not_ge hle)
  rw [abs_of_nonneg (sub_nonneg.2 hle)]
  have hsub : Icc t₁ t₂ ⊆ Ioo a b := Icc_subset_Ioo h₁.1 h₂.2
  have h3 : edist (γ t₁) (γ t₂) ≤ ENNReal.ofReal (‖velocity (𝓡 n) γ t₀‖ * (t₂ - t₁)) := by
    rw [IsRiemannianManifold.out (I := 𝓡 n)]
    refine (Manifold.riemannianEDist_le_pathELength ((h.1.of_le (by simp)).mono hsub) rfl rfl
      hle).trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have h4 : ∀ t ∈ Icc t₁ t₂, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1‖ₑ =
        ENNReal.ofReal ‖velocity (𝓡 n) γ t₀‖ := fun t ht => by
      rw [← ofReal_norm]
      exact congrArg ENNReal.ofReal (h.norm_velocity_eq (hsub ht) h₀)
    rw [setLIntegral_congr_fun measurableSet_Icc h4, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Icc, ← ENNReal.ofReal_mul (norm_nonneg _)]
  rw [edist_dist] at h3
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (norm_nonneg _) (sub_nonneg.2 hle))).1 h3

/-- Continuation of a geodesic: at the time `t₁` the geodesics with the given speed exist for the
time `δ` from every point of a ball. -/
private theorem exists_extension {p : M} {v : TangentSpace (𝓡 n) p} {N δ a b t₁ : ℝ} (hδ : 0 < δ)
    (hK : ∀ x ∈ closedBall p (‖v‖ * N), ∀ w : TangentSpace (𝓡 n) x, ‖w‖ ≤ ‖v‖ → ∃ γ : ℝ → M,
      IsGeodesicOn (n := n) γ (Ioo (-δ) δ) ∧ γ 0 = x ∧
        (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ 0) =
          (show EuclideanSpace ℝ (Fin n) from w))
    (h0 : (0 : ℝ) ∈ Ioo a b) (h₁ : t₁ ∈ Ioo a b) (hN : |t₁| ≤ N)
    (h : ∃ γ : ℝ → M, IsGeodesicOn (n := n) γ (Ioo a b) ∧ γ 0 = p ∧
      (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ 0) =
        (show EuclideanSpace ℝ (Fin n) from v)) :
    ∃ γ : ℝ → M, IsGeodesicOn (n := n) γ (Ioo a b ∪ Ioo (t₁ - δ) (t₁ + δ)) ∧ γ 0 = p ∧
      (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ 0) =
        (show EuclideanSpace ℝ (Fin n) from v) := by
  obtain ⟨γ, hγ, hγ0, hγv⟩ := h
  have h2 : ‖velocity (𝓡 n) γ 0‖ = ‖v‖ :=
    apply_tangent_congr (I := 𝓡 n) (fun x u => ‖u‖) hγ0 hγv
  have h3 : γ t₁ ∈ closedBall p (‖v‖ * N) := by
    have h4 := hγ.dist_le h0 h₁ h0
    rw [h2, hγ0, zero_sub, abs_neg] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left hN (norm_nonneg _))
  obtain ⟨η, hη, hη0, hηv⟩ := hK _ h3 (velocity (𝓡 n) γ t₁)
    ((hγ.norm_velocity_eq h₁ h0).trans h2).le
  have h5 : IsGeodesicOn (n := n) (fun r => η (1 * r + -t₁)) (Ioo (t₁ - δ) (t₁ + δ)) := by
    refine (hη.comp_affine isOpen_Ioo 1 (-t₁)).mono fun r hr => ?_
    rw [mem_preimage, one_mul]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h6 : t₁ ∈ Ioo (t₁ - δ) (t₁ + δ) := ⟨sub_lt_self t₁ hδ, lt_add_of_pos_right t₁ hδ⟩
  have h7 : 1 * t₁ + -t₁ = 0 := by ring
  have h8 : ∀ {r : ℝ}, r = 0 → (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) η r) =
      (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) η 0) := by
    rintro r rfl
    rfl
  obtain ⟨γ', h9, h10, -⟩ := hγ.exists_glue h5 ⟨h₁, h6⟩ (by rw [h7, hη0]) (by
    have h11 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) η (1 * t₁ + -t₁) :=
      hη.mdifferentiableAt isOpen_Ioo (by rw [h7]; exact ⟨neg_lt_zero.2 hδ, hδ⟩)
    refine (hηv.symm.trans (h8 h7).symm).trans ?_
    exact ((velocity_comp_affine h11).trans (one_smul ℝ _)).symm)
  exact ⟨γ', h9, (h10 h0).trans hγ0,
    ((h10.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h0)).velocity_eq).trans hγv⟩

variable [CompleteSpace M]

/-- In a complete manifold a geodesic exists on every bounded interval. -/
private theorem exists_isGeodesicOn_Ioo (p : M) (v : TangentSpace (𝓡 n) p) {N : ℝ} (hN : 0 ≤ N) :
    ∃ γ : ℝ → M, IsGeodesicOn (n := n) γ (Ioo (-N) N) ∧ γ 0 = p ∧
      (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ 0) =
        (show EuclideanSpace ℝ (Fin n) from v) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have : ProperSpace M := (IsRiemannianManifold.hasIntermediatePoints (𝓡 n) M).properSpace
  obtain ⟨δ, hδ, hK⟩ := exists_uniform_time (n := n) (isCompact_closedBall p (‖v‖ * N)) ‖v‖
  -- the continuation by `δ / 2` in both directions
  have key : ∀ k : ℕ, ∃ γ : ℝ → M, IsGeodesicOn (n := n) γ
      (Ioo (-(min N (k * (δ / 2)) + δ / 2)) (min N (k * (δ / 2)) + δ / 2)) ∧ γ 0 = p ∧
        (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ 0) =
          (show EuclideanSpace ℝ (Fin n) from v) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨γ, h1, h2⟩ := hK p (mem_closedBall_self (by positivity)) v le_rfl
      refine ⟨γ, h1.mono ?_, h2⟩
      rw [Nat.cast_zero, zero_mul, min_eq_right hN, zero_add]
      exact Ioo_subset_Ioo (by linarith) (by linarith)
    | succ k ih =>
      set m := min N (k * (δ / 2)) with hm
      have hm0 : 0 ≤ m := le_min hN (by positivity)
      have hmN : |m| ≤ N := by rw [abs_of_nonneg hm0]; exact min_le_left _ _
      have hm' : min N ((k + 1 : ℕ) * (δ / 2)) ≤ m + δ / 2 := by
        rw [hm, Nat.cast_succ, add_mul, one_mul, min_add]
        exact min_le_min (by linarith) le_rfl
      obtain ⟨γ₁, h1, h2⟩ := exists_extension hδ hK (h0 := ⟨by linarith, by linarith⟩) (t₁ := m)
        ⟨by linarith, by linarith⟩ hmN ih
      have h3 : Ioo (-(m + δ / 2)) (m + δ) ⊆
          Ioo (-(m + δ / 2)) (m + δ / 2) ∪ Ioo (m - δ) (m + δ) := fun t ht => by
        rcases lt_or_ge t (m + δ / 2) with h | h
        · exact Or.inl ⟨ht.1, h⟩
        · exact Or.inr ⟨by linarith, ht.2⟩
      obtain ⟨γ₂, h4, h5⟩ := exists_extension hδ hK (h0 := ⟨by linarith, by linarith⟩) (t₁ := -m)
        ⟨by linarith, by linarith⟩ (by rwa [abs_neg]) ⟨γ₁, h1.mono h3, h2⟩
      refine ⟨γ₂, h4.mono fun t ht => ?_, h5⟩
      rcases lt_or_ge (-(m + δ / 2)) t with h | h
      · exact Or.inl ⟨h, by linarith [ht.2]⟩
      · exact Or.inr ⟨by linarith [ht.1], by linarith⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (N / (δ / 2))
  obtain ⟨γ, h1, h2⟩ := key k
  refine ⟨γ, h1.mono ?_, h2⟩
  rw [min_eq_left ((div_le_iff₀ (by positivity)).1 hk)]
  exact Ioo_subset_Ioo (by linarith) (by linarith)

/-- **In a complete manifold the geodesics exist for all times.** -/
theorem exists_isGeodesic (p : M) (v : TangentSpace (𝓡 n) p) : ∃ γ : ℝ → M,
    IsGeodesic (𝓡 n) γ ∧ γ 0 = p ∧ (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ 0) =
      (show EuclideanSpace ℝ (Fin n) from v) := by
  choose g hg hg0 hgv using fun N : ℕ => exists_isGeodesicOn_Ioo (n := n) p v (Nat.cast_nonneg N)
  -- the geodesics for different intervals agree
  have h1 : ∀ (N m : ℕ) (t : ℝ), |t| < N → |t| < m → g N t = g m t := by
    intro N m t hN hm
    have h2 : |t| < min (N : ℝ) m := lt_min hN hm
    have h3 := (abs_nonneg t).trans_lt h2
    exact ((hg N).mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))).eqOn
      ((hg m).mono (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)))
      ⟨neg_lt_zero.2 h3, h3⟩ ((hg0 N).trans (hg0 m).symm) ((hgv N).trans (hgv m).symm)
      (abs_lt.1 h2)
  let Γ : ℝ → M := fun t => g (⌈|t|⌉₊ + 1) t
  have h2 : ∀ N : ℕ, EqOn Γ (g N) (Ioo (-(N : ℝ)) N) := fun N t ht =>
    h1 _ _ t ((Nat.le_ceil _).trans_lt (by push_cast; linarith)) (abs_lt.2 ht)
  have h3 : IsGeodesic (𝓡 n) Γ := by
    have h4 : ⋃ N : ℕ, Ioo (-(N : ℝ)) N = univ := by
      refine eq_univ_of_forall fun t => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |t|
      exact mem_iUnion.2 ⟨N, abs_lt.1 hN⟩
    rw [← isGeodesicOn_univ, ← h4]
    exact IsGeodesicOn.iUnion (fun _ => isOpen_Ioo) fun N => (hg N).congr isOpen_Ioo (h2 N)
  have h4 : (0 : ℝ) ∈ Ioo (-((1 : ℕ) : ℝ)) (1 : ℕ) := by norm_num
  exact ⟨Γ, h3, (h2 1 h4).trans (hg0 1),
    (((h2 1).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h4)).velocity_eq).trans (hgv 1)⟩

end distance

/-- **Geodesics from `p` depend smoothly on the time and the first velocity.** -/
theorem contMDiff_of_isGeodesic {p : M} {Γ : TangentSpace (𝓡 n) p → ℝ → M}
    (h : ∀ v, IsGeodesic (𝓡 n) (Γ v)) (h0 : ∀ v, Γ v 0 = p)
    (hv : ∀ v, (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) (Γ v) 0) =
      (show EuclideanSpace ℝ (Fin n) from v)) :
    ContMDiff (𝓘(ℝ, TangentSpace (𝓡 n) p).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞
      fun z : TangentSpace (𝓡 n) p × ℝ => Γ z.1 z.2 := by
  have h1 := contMDiff_family_of_contMDiff (P := TangentSpace (𝓡 n) p) h (contMDiff_const (c := p))
      h0 fun {c} hc _ hp => by
    have h2 : (fun v => deriv (c ∘ Γ v) 0) = hc.mfderivEquiv hp := funext fun v =>
      (hc.velocity_eq_iff ((h v).1.mdifferentiableAt (by simp)) hp (h0 v) v).1 (hv v)
    rw [h2]
    exact (hc.mfderivEquiv hp).contDiff.contDiffAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1
  exact h1

/-- **The exponential map of a complete manifold.** -/
theorem exists_isExpAt [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] (p : M) :
    ∃ e : TangentSpace (𝓡 n) p → M, IsExpAt (𝓡 n) p e := by
  choose Γ h h0 hv using exists_isGeodesic (n := n) p
  -- the geodesic with the velocity `t v`
  have h1 : ∀ (v : TangentSpace (𝓡 n) p) (t : ℝ), Γ (t • v) 1 = Γ v t := by
    intro v t
    have h2 := (h v).comp_affine t 0
    have h3 : t * 0 + 0 = 0 := by ring
    have h4 : (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) (Γ v) (t * 0 + 0)) =
        (show EuclideanSpace ℝ (Fin n) from v) := by
      rw [h3]
      exact hv v
    have h5 := ((h (t • v)).isGeodesicOn (Ioo (-2) 2)).eqOn (h2.isGeodesicOn (Ioo (-2) 2))
      (t₀ := 0) (by norm_num) (by rw [h3, h0, h0]) ?_
    · have h6 : Γ (t • v) 1 = Γ v (t * 1 + 0) := h5 (by norm_num)
      rwa [mul_one, add_zero] at h6
    · refine (hv (t • v)).trans ?_
      refine Eq.trans ?_ (velocity_comp_affine ((h v).1.mdifferentiableAt (by simp))).symm
      exact congrArg (fun u : EuclideanSpace ℝ (Fin n) => t • u) h4.symm
  refine ⟨fun v => Γ v 1, ?_, ?_, fun v => ?_, fun v => ?_⟩
  · exact (contMDiff_of_isGeodesic h h0 hv).comp
      (contMDiff_id.prodMk (contMDiff_const (c := (1 : ℝ))))
  · have h2 := h1 0 0
    rwa [smul_zero, h0] at h2
  · simp only [h1]
    exact h v
  · have h2 : (fun t : ℝ => Γ (t • v) 1) = Γ v := funext (h1 v)
    exact (congrArg (fun γ : ℝ → M =>
      (show EuclideanSpace ℝ (Fin n) from velocity (𝓡 n) γ 0)) h2).trans (hv v)

end complete

/-- The hypotheses hold for a Euclidean space. -/
example {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    ∃ e : TangentSpace (𝓡 n) p → EuclideanSpace ℝ (Fin n), IsExpAt (𝓡 n) p e :=
  exists_isExpAt p

end
