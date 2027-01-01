/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.Distance
import Geomlib.Manifold.Riemannian.Curvature
import Geomlib.Spectral.RadialProfile

/-!
# The Hausdorff measure of the Riemannian distance is the Riemannian volume

`M` is a manifold with a continuous Riemannian metric whose distance is the infimum of the lengths
of paths (Mathlib's `IsRiemannianManifold`). The volume `riemannianVolume I M` is defined by the
metric in charts. Here we show that it is determined by the distance alone: it is the Hausdorff
measure of the dimension of `M`, normalised as in Mathlib's `μHE[n]`.

## Main statements

* `edist_le_of_enorm_mvfderiv_le`: a bound of the derivative of a function on a ball round `x`
  bounds the distance of its values at `x` and at the points of the ball.
* `exists_chart_lipschitz`: charts are nearly isometric. For every point there is a smooth chart
  in which the metric at the point is the inner product, and for every `K > 1` this chart and its
  inverse have the Lipschitz constant `K` on small balls.
* `MeasureTheory.Measure.le_of_forall_exists_nhds`: an inequality between measures is local.
* `euclideanHausdorffMeasure_eq_riemannianVolume`: `μHE[dim M] = riemannianVolume I M`;
  `vol_eq_riemannianVolume` is the same for `MetricMeasure.vol n M`.
* `hasDensityAt_vol`: the volume of small balls is nearly that of Euclidean balls.
* `isFiniteMeasure_vol`, `isOpenPosMeasure_vol`: the volume of a compact manifold is finite, and
  open sets have positive volume.
* `IsClosedRicciNonneg.hasDensityAt`, `IsClosedRicciNonneg.vol_real_univ_pos`: the same for closed
  manifolds with `Ric ≥ 0`.
-/

open Set Filter Manifold Bundle MeasureTheory Metric Module
open scoped Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Functions with a bounded derivative on a ball -/

section bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

/-- **A bound of the derivative on a ball round `x`** bounds the distance of `f x` and `f y`, for
`y` in the ball: a path that is almost as short as possible does not leave the ball. -/
theorem edist_le_of_enorm_mvfderiv_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : M → G} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, G) 1 f U) {C : ℝ≥0}
    (h : ∀ x ∈ U, ∀ v : TangentSpace I x, ‖mvfderiv I f x v‖ₑ ≤ C * ‖v‖ₑ) {x y : M} {r : ℝ≥0∞}
    (hr : eball x r ⊆ U) (hxy : edist x y < r) : edist (f x) (f y) ≤ C * edist x y := by
  have key : ∀ c, edist x y < c → c < r → edist (f x) (f y) ≤ C * c := by
    intro c hc hcr
    rw [IsRiemannianManifold.out (I := I) x y] at hc
    obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_lt_of_riemannianEDist_lt hc
    have hγU : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht => hr <| by
      rw [mem_eball', IsRiemannianManifold.out (I := I) x]
      refine lt_of_le_of_lt ?_ (hl.trans hcr)
      exact (riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) h0 rfl
        ht.1).trans (pathELength_mono le_rfl ht.2)
    have h2 : ContDiffOn ℝ 1 (f ∘ γ) (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.1 (hf.comp hγ hγU)
    have h3 := eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc h2 zero_le_one
    rw [edist_comm, eDist_eq_eNorm_sub, ← h0, ← h1]
    refine h3.trans (le_trans ?_ (mul_le_mul_right hl.le (C : ℝ≥0∞)))
    rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    have h4 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, G) (f ∘ γ) (Icc 0 1) t =
        (mfderiv I 𝓘(ℝ, G) f (γ t)).comp (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t) :=
      mfderiv_comp_mfderivWithin t (((hf.mdifferentiableOn one_ne_zero) _ (hγU t ht)
        ).mdifferentiableAt (hU.mem_nhds (hγU t ht))) (hγ.mdifferentiableOn one_ne_zero t ht)
        ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
    have h5 : derivWithin (f ∘ γ) (Icc 0 1) t =
        mvfderiv I f (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t (1 : ℝ)) := by
      rw [mfderivWithin_eq_fderivWithin] at h4
      exact congrArg (fun L : ℝ →L[ℝ] G => L 1) h4
    rw [h5]
    exact h _ (hγU t ht) _
  have hne : (𝓝[>] edist x y).NeBot := nhdsGT_neBot_of_exists_gt ⟨r, hxy⟩
  have h1 : Tendsto (fun c => (C : ℝ≥0∞) * c) (𝓝[>] edist x y) (𝓝 (C * edist x y)) :=
    ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).tendsto _).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT hxy] with c hc using key c hc.1 hc.2

end bound

/-! ### Charts that are nearly isometric -/

section chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}

section topological

variable [TopologicalSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsManifold I ∞ M] {e : OpenPartialHomeomorph M E} {x : M}

variable (I) in
/-- **A chart in which the metric at the point `x` is the inner product of the model space.** -/
theorem exists_isSmoothChart_metricInChart_eq_inner [BoundarylessManifold I M] (x : M) :
    ∃ e : OpenPartialHomeomorph M E, IsSmoothChart I e ∧ x ∈ e.source ∧
      ∀ u w : E, metricInChart I e (e x) u w = inner ℝ u w := by
  have hx := mem_interiorChartAt_source (I := I) x
  have he := isSmoothChart_interiorChartAt (I := I) x
  set e₀ := interiorChartAt I x
  -- an isometry of the tangent space and the model space
  let φ : TangentSpace I x ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ (TangentSpace I x)).equiv
    (stdOrthonormalBasis ℝ E) (Equiv.refl _)
  let L : E ≃L[ℝ] E := (he.mfderivEquiv hx).symm.trans φ.toContinuousLinearEquiv
  let e : OpenPartialHomeomorph M E := e₀.compDiffeomorphL (Diffeomorph.refl I M ∞) L
  have he' : IsSmoothChart I e := he.compDiffeomorphL _ L
  have hx' : x ∈ e.source := mem_source_compDiffeomorphL.2 hx
  refine ⟨e, he', hx', fun u w => ?_⟩
  have key : ∀ u, (he'.mfderivEquiv hx').symm u = φ.symm u := by
    intro u
    rw [ContinuousLinearEquiv.symm_apply_eq]
    have h1 : mfderiv I 𝓘(ℝ, E) (L ∘ e₀) x =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) L (e₀ x)).comp (mfderiv I 𝓘(ℝ, E) e₀ x) :=
      mfderiv_comp x L.differentiableAt.mdifferentiableAt (he.mdifferentiableAt hx)
    have h2 : he'.mfderivEquiv hx' (φ.symm u) = L (he.mfderivEquiv hx (φ.symm u)) := by
      change mfderiv I 𝓘(ℝ, E) (L ∘ e₀) x (φ.symm u) = _
      rw [h1, mfderiv_eq_fderiv, L.fderiv]
      rfl
    rw [h2]
    change u = φ ((he.mfderivEquiv hx).symm (he.mfderivEquiv hx (φ.symm u)))
    rw [ContinuousLinearEquiv.symm_apply_apply, φ.apply_symm_apply]
  rw [metricInChart_apply_chart he' hx', key, key]
  exact φ.symm.inner_map_map u w

/-- If the metric at `x` is the inner product, then near `x` the norm of the metric and the norm of
the model space differ by a factor that is close to `1`. -/
theorem IsSmoothChart.eventually_norm_chartDerivSymm
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] (he : IsSmoothChart I e)
    (hx : x ∈ e.source) (h : ∀ u w : E, metricInChart I e (e x) u w = inner ℝ u w) {K : ℝ}
    (hK : 1 < K) : ∀ᶠ y in 𝓝 (e x), ∀ u : E,
      ‖chartDerivSymm I e y u‖ ≤ K * ‖u‖ ∧ ‖u‖ ≤ K * ‖chartDerivSymm I e y u‖ := by
  have hK0 : 0 < K := one_pos.trans hK
  have hK2 : 1 < K ^ 2 := one_lt_pow₀ hK two_ne_zero
  set δ : ℝ := 1 - (K ^ 2)⁻¹ with hδ
  have hδ0 : 0 < δ := sub_pos.2 (inv_lt_one_of_one_lt₀ hK2)
  have h1 : δ ≤ K ^ 2 - 1 := by
    have h2 : δ * K ^ 2 = K ^ 2 - 1 := by rw [hδ]; field_simp
    nlinarith
  have h3 : ContinuousAt (metricInChart I e) (e x) :=
    (continuousOn_metricInChart he).continuousAt (e.open_target.mem_nhds (e.map_source hx))
  filter_upwards [Metric.continuousAt_iff'.1 h3 δ hδ0] with y hy u
  have h4 : |‖chartDerivSymm I e y u‖ ^ 2 - ‖u‖ ^ 2| ≤ δ * ‖u‖ ^ 2 := by
    have h5 := (metricInChart I e y - metricInChart I e (e x)).le_opNorm₂ u u
    rw [_root_.sub_apply, _root_.sub_apply, h, metricInChart_self, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs] at h5
    refine h5.trans ?_
    rw [mul_assoc, ← sq]
    rw [dist_eq_norm] at hy
    gcongr
  have h6 := abs_le.1 h4
  constructor
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow]
    nlinarith [sq_nonneg ‖u‖]
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow]
    have h7 : (1 - δ) * ‖u‖ ^ 2 ≤ ‖chartDerivSymm I e y u‖ ^ 2 := by linarith
    have h8 : K ^ 2 * (1 - δ) = 1 := by rw [hδ]; field_simp; ring
    calc ‖u‖ ^ 2 = K ^ 2 * ((1 - δ) * ‖u‖ ^ 2) := by rw [← mul_assoc, h8, one_mul]
      _ ≤ _ := by gcongr

end topological

variable [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {e : OpenPartialHomeomorph M E} {x : M}

/-- **A chart is nearly isometric near a point where the metric is the inner product**: on small
balls the chart and its inverse have a Lipschitz constant that is close to `1`. -/
theorem IsSmoothChart.eventually_lipschitzOnWith (he : IsSmoothChart I e)
    (hx : x ∈ e.source) (h : ∀ u w : E, metricInChart I e (e x) u w = inner ℝ u w) {K : ℝ≥0}
    (hK : 1 < K) : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall (e x) r ⊆ e.target ∧
      LipschitzOnWith K e (e.symm '' closedBall (e x) r) ∧
      LipschitzOnWith K e.symm (closedBall (e x) r) := by
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1
    ((he.eventually_norm_chartDerivSymm hx h (K := K) (by exact_mod_cast hK)).and
      (e.open_target.eventually_mem (e.map_source hx)))
  -- a ball of radius `3 ρ` round `x` in the part of the chart where the norms are comparable
  have hU : IsOpen (e.source ∩ e ⁻¹' O) := e.isOpen_inter_preimage hOo
  obtain ⟨ρ, hρ, hρU⟩ := EMetric.mem_nhds_iff.1 (hU.mem_nhds ⟨hx, hxO⟩)
  have h3 : (0 : ℝ≥0∞) < ρ / 3 := ENNReal.div_pos hρ.ne' (by simp)
  have h4 : ∀ᶠ y in 𝓝 (e x), e.symm y ∈ eball x (ρ / 3) := by
    have := (e.continuousAt_symm (e.map_source hx)).tendsto
    rw [e.left_inv hx] at this
    exact this (eball_mem_nhds x h3)
  obtain ⟨s, hs, hsO⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (h4.and (hOo.eventually_mem hxO))
  filter_upwards [Ioc_mem_nhdsGT hs] with r hr
  have hrs : closedBall (e x) r ⊆ closedBall (e x) s := closedBall_subset_closedBall hr.2
  have hrO : closedBall (e x) r ⊆ O := fun y hy => (hsO (hrs hy)).2
  have hrt : closedBall (e x) r ⊆ e.target := fun y hy => (hO y (hrO hy)).2
  refine ⟨hrt, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    have h5 : edist (e.symm y) (e.symm z) < ρ / 3 + ρ / 3 :=
      (edist_triangle_right _ _ x).trans_lt
        (ENNReal.add_lt_add (hsO (hrs hy)).1 (hsO (hrs hz)).1)
    refine edist_le_of_enorm_mvfderiv_le (I := I) hU
      ((he.contMDiffOn.of_le (by simp)).mono inter_subset_left) (fun p hp v => ?_)
      (r := ρ / 3 + ρ / 3) (fun p hp => hρU ?_) h5
    · have h6 := ((hO _ hp.2).1 (he.mfderivEquiv hp.1 v)).2
      have h7 : ‖chartDerivSymm I e (e p) (he.mfderivEquiv hp.1 v)‖ = ‖v‖ := by
        have h8 := metricInChart_apply_chart he hp.1 (he.mfderivEquiv hp.1 v)
          (he.mfderivEquiv hp.1 v)
        rw [metricInChart_self, ContinuousLinearEquiv.symm_apply_apply,
          real_inner_self_eq_norm_sq] at h8
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h8
      rw [h7] at h6
      change ‖he.mfderivEquiv hp.1 v‖ₑ ≤ _
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul K.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal h6
    · rw [mem_eball] at hp ⊢
      calc edist p x ≤ edist p (e.symm y) + edist (e.symm y) x := edist_triangle _ _ _
        _ < (ρ / 3 + ρ / 3) + ρ / 3 := ENNReal.add_lt_add hp (hsO (hrs hy)).1
        _ = ρ := ENNReal.add_thirds ρ
  · intro y hy z hz
    have hs := (convex_closedBall (e x) r).segment_subset hy hz
    refine he.edist_symm_le (hs.trans hrt) fun w hw => ?_
    have h1 := ((hO w (hrO (hs hw))).1 (z - y)).1
    rw [edist_comm, eDist_eq_eNorm_sub, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h1

variable (I) in
/-- **Charts are nearly isometric.** For every point `x` there is a smooth chart in which the metric
at `x` is the inner product, and for every `K > 1` this chart and its inverse have the Lipschitz
constant `K` on small balls. -/
theorem exists_chart_lipschitz [BoundarylessManifold I M] (x : M) :
    ∃ e : OpenPartialHomeomorph M E, IsSmoothChart I e ∧ x ∈ e.source ∧
      (∀ u w : E, metricInChart I e (e x) u w = inner ℝ u w) ∧
      ∀ K : ℝ≥0, 1 < K → ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall (e x) r ⊆ e.target ∧
        LipschitzOnWith K e (e.symm '' closedBall (e x) r) ∧
        LipschitzOnWith K e.symm (closedBall (e x) r) :=
  let ⟨e, he, hx, h⟩ := exists_isSmoothChart_metricInChart_eq_inner I x
  ⟨e, he, hx, h, fun _ hK => he.eventually_lipschitzOnWith hx h hK⟩

end chart

/-! ### The Hausdorff measure of the distance -/

section measure

/-- Lipschitz maps and the Euclidean Hausdorff measure. -/
theorem LipschitzOnWith.euclideanHausdorffMeasure_image_le {X Y : Type*} [EMetricSpace X]
    [EMetricSpace Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} {s : Set X} (h : LipschitzOnWith K f s) (d : ℕ) :
    μHE[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μHE[d] s := by
  have h1 := h.hausdorffMeasure_image_le (d := d) (Nat.cast_nonneg d)
  rw [ENNReal.rpow_natCast] at h1
  simp only [Measure.euclideanHausdorffMeasure_def, _root_.smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  rw [mul_left_comm]
  gcongr

/-- An inequality between two measures that holds for the small measurable sets near every point
holds for all sets. -/
theorem MeasureTheory.Measure.le_of_forall_exists_nhds {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X}
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ A ⊆ U, MeasurableSet A → μ A ≤ ν A) : μ ≤ ν := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Measure.le_iff.2 fun s _ => by rw [eq_empty_of_isEmpty s]; simp
  choose U hU h using h
  obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds fun x => interior_mem_nhds.2 (hU x)
  have hne : s.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.1 h0, biUnion_empty] at hsU
    exact empty_ne_univ hsU
  obtain ⟨f, rfl⟩ := hs.exists_eq_range hne
  rw [biUnion_range] at hsU
  let V : ℕ → Set X := disjointed fun k => interior (U (f k))
  have hV : ∀ k, MeasurableSet (V k) := fun k =>
    MeasurableSet.disjointed (fun k => isOpen_interior.measurableSet) k
  refine Measure.le_iff.2 fun A hA => ?_
  have hAV : A = ⋃ k, A ∩ V k := by
    rw [← inter_iUnion, iUnion_disjointed, hsU, inter_univ]
  have hd : Pairwise (Function.onFun Disjoint fun k => A ∩ V k) := fun i j hij =>
    (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right
  rw [hAV, measure_iUnion hd fun k => hA.inter (hV k), measure_iUnion hd fun k => hA.inter (hV k)]
  exact tsum_le_tsum fun k => h (f k) _
    (inter_subset_right.trans ((disjointed_subset _ k).trans interior_subset)) (hA.inter (hV k))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [EMetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsManifold I ∞ M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]

/-- The Hausdorff measure of the distance and the volume of the metric are comparable near every
point, with a constant that is as close to `1` as we like. -/
private theorem exists_nhds_comparison [SecondCountableTopology M] (x : M) {K : ℝ≥0} (hK : 1 < K) :
    ∃ U ∈ 𝓝 x, ∀ A ⊆ U, MeasurableSet A →
      μHE[finrank ℝ E] A ≤ (K : ℝ≥0∞) ^ (finrank ℝ E + 1) * riemannianVolume I M A ∧
        riemannianVolume I M A ≤ (K : ℝ≥0∞) ^ (finrank ℝ E + 1) * μHE[finrank ℝ E] A := by
  obtain ⟨e, he, hx, hg, hL⟩ := exists_chart_lipschitz I x
  have hK0 : 0 < K := one_pos.trans hK
  let b := stdOrthonormalBasis ℝ E
  let ρ : E → ℝ := fun y => (metricInChart I e y).gramDensity b.toBasis
  have hρ1 : ρ (e x) = 1 := by
    have h2 : (Matrix.of fun i j => metricInChart I e (e x) (b.toBasis i) (b.toBasis j)) = 1 := by
      ext i j
      rw [Matrix.of_apply, hg, b.coe_toBasis, Matrix.one_apply]
      exact orthonormal_iff_ite.1 b.orthonormal i j
    simp only [ρ]
    rw [ContinuousLinearMap.gramDensity, h2, Matrix.det_one, Real.sqrt_one]
  have hρ : ∀ᶠ y in 𝓝 (e x), (K : ℝ)⁻¹ < ρ y ∧ ρ y < K := by
    have h1 : ContinuousAt ρ (e x) := (ContinuousLinearMap.continuousOn_gramDensity
      (continuousOn_metricInChart_apply he) _).continuousAt (e.open_target.mem_nhds
        (e.map_source hx))
    have h2 : (K : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hK)
    have h3 : (1 : ℝ) < K := by exact_mod_cast hK
    rw [ContinuousAt, hρ1] at h1
    exact (h1.eventually_const_lt h2).and (h1.eventually_lt_const h3)
  obtain ⟨s, hs, hsρ⟩ := Metric.eventually_nhds_iff_ball.1 hρ
  obtain ⟨r, ⟨hrt, hr1, hr2⟩, hr0, hrs⟩ :=
    ((hL K hK).and (Ioo_mem_nhdsGT hs)).exists
  have hrρ : ∀ y ∈ closedBall (e x) r, (K : ℝ)⁻¹ < ρ y ∧ ρ y < K := fun y hy =>
    hsρ y (closedBall_subset_ball hrs hy)
  refine ⟨e.symm '' closedBall (e x) r, ?_, fun A hA hAm => ?_⟩
  · have h1 := e.symm.image_mem_nhds (e.map_source hx) (closedBall_mem_nhds (e x) hr0)
    rwa [e.left_inv hx] at h1
  have hAe : A ⊆ e.source := by
    rintro z hz
    obtain ⟨y, hy, rfl⟩ := hA hz
    exact e.map_target (hrt hy)
  set B := e.target ∩ e.symm ⁻¹' A with hB
  have hBm : MeasurableSet B := ContinuousOn.measurableSet_inter_preimage e.continuousOn_symm
    e.open_target.measurableSet hAm
  have hBA : e '' A = B := by
    rw [e.image_eq_target_inter_inv_preimage hAe]
  have hAB : e.symm '' B = A := by
    rw [← hBA, image_image]
    exact (image_congr fun z hz => e.left_inv (hAe hz)).trans (image_id' A)
  have hBr : B ⊆ closedBall (e x) r := by
    rw [← hBA]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hA hz
    rwa [e.right_inv (hrt hy)]
  -- the Hausdorff measure and Lebesgue measure in the chart
  have h1 : μHE[finrank ℝ E] A ≤ (K : ℝ≥0∞) ^ finrank ℝ E * volume B := by
    have := (hr2.mono hBr).euclideanHausdorffMeasure_image_le (finrank ℝ E)
    rwa [hAB, InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at this
  have h2 : volume B ≤ (K : ℝ≥0∞) ^ finrank ℝ E * μHE[finrank ℝ E] A := by
    have := (hr1.mono hA).euclideanHausdorffMeasure_image_le (finrank ℝ E)
    rwa [hBA, InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at this
  -- the volume of the metric and Lebesgue measure in the chart
  have h3 : riemannianVolume I M A = ∫⁻ y in B, ENNReal.ofReal (ρ y) := by
    rw [← Measure.restrict_eq_self (riemannianVolume I M) hAe,
      riemannianVolume_restrict_source he, chartVolume_eq e b.toBasis,
      OpenPartialHomeomorph.chartMeasure_apply hAm, b.addHaar_eq_volume]
    exact withDensity_apply _ hBm
  have h4 : riemannianVolume I M A ≤ K * volume B := by
    rw [h3, ← setLIntegral_const]
    refine setLIntegral_mono' hBm fun y hy => ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hrρ y (hBr hy)).2.le
  have h5 : volume B ≤ K * riemannianVolume I M A := by
    rw [h3, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← setLIntegral_one]
    refine setLIntegral_mono' hBm fun y hy => ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 := (hrρ y (hBr hy)).1.le
    rwa [inv_le_iff_one_le_mul₀' (by exact_mod_cast hK0)] at h6
  constructor
  · calc _ ≤ (K : ℝ≥0∞) ^ finrank ℝ E * volume B := h1
      _ ≤ (K : ℝ≥0∞) ^ finrank ℝ E * (K * riemannianVolume I M A) := by gcongr
      _ = _ := by ring
  · calc _ ≤ K * volume B := h4
      _ ≤ K * ((K : ℝ≥0∞) ^ finrank ℝ E * μHE[finrank ℝ E] A) := by gcongr
      _ = _ := by ring

variable (I M) in
/-- **The Hausdorff measure of the Riemannian distance is the Riemannian volume.** -/
theorem euclideanHausdorffMeasure_eq_riemannianVolume [SecondCountableTopology M] :
    (μHE[finrank ℝ E] : Measure M) = riemannianVolume I M := by
  have key : ∀ {μ ν : Measure M}, (∀ K : ℝ≥0, 1 < K → ∀ x, ∃ U ∈ 𝓝 x, ∀ A ⊆ U,
      MeasurableSet A → μ A ≤ (K : ℝ≥0∞) ^ (finrank ℝ E + 1) * ν A) → μ ≤ ν := by
    intro μ ν h
    refine Measure.le_iff.2 fun A _ => ?_
    have h1 : Tendsto (fun K : ℝ≥0 => (K : ℝ≥0∞) ^ (finrank ℝ E + 1) * ν A) (𝓝[>] 1)
        (𝓝 (((1 : ℝ≥0) : ℝ≥0∞) ^ (finrank ℝ E + 1) * ν A)) := by
      refine ENNReal.Tendsto.mul_const (Tendsto.mono_left ?_ nhdsWithin_le_nhds) (Or.inl (by simp))
      exact ((ENNReal.continuous_pow _).comp ENNReal.continuous_coe).tendsto _
    rw [ENNReal.coe_one, one_pow, one_mul] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    have h2 : μ ≤ ((K : ℝ≥0∞) ^ (finrank ℝ E + 1)) • ν :=
      Measure.le_of_forall_exists_nhds fun x => h K hK x
    exact h2 A
  refine le_antisymm (key fun K hK x => ?_) (key fun K hK x => ?_)
  · obtain ⟨U, hU, h⟩ := exists_nhds_comparison (I := I) x hK
    exact ⟨U, hU, fun A hA hAm => (h A hA hAm).1⟩
  · obtain ⟨U, hU, h⟩ := exists_nhds_comparison (I := I) x hK
    exact ⟨U, hU, fun A hA hAm => (h A hA hAm).2⟩

end measure

/-! ### The volume of `n`-dimensional Riemannian manifolds -/

section volume

open MetricMeasure

/-- A metric of class `C^1` is continuous. -/
instance isContinuousRiemannianBundle_tangentSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [h : IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)] :
    IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
  let ⟨g, hg, hg'⟩ := h.exists_contMDiff
  ⟨g, hg.continuous, hg'⟩

private theorem omega_pos' (n : ℕ) : 0 < omega n :=
  ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos _ (nonempty_ball.2 one_pos)).ne'
    measure_ball_lt_top.ne

private theorem volume_closedBall_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (omega n * r ^ n) := by
  rw [Measure.addHaar_closedBall _ _ hr, omega, Measure.real, finrank_euclideanSpace_fin,
    mul_comm (ENNReal.toReal _), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) fun x : M => TangentSpace (𝓡 n) x]
  [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **The volume of a Riemannian manifold**, defined by the distance alone, is the Riemannian
volume. -/
theorem vol_eq_riemannianVolume [SecondCountableTopology M] :
    vol n M = riemannianVolume (𝓡 n) M := by
  have h := euclideanHausdorffMeasure_eq_riemannianVolume (𝓡 n) M
  rwa [finrank_euclideanSpace_fin] at h

variable (n) in
/-- **Every point of a Riemannian manifold has the density `1`**: small balls have nearly the volume
of Euclidean balls. -/
theorem hasDensityAt_vol (p : M) : HasDensityAt n (vol n M) p 1 := by
  obtain ⟨e, he, hp, -, hL⟩ := exists_chart_lipschitz (𝓡 n) p
  have hω := omega_pos' n
  -- the quotient lies between `K⁻²ⁿ` and `K²ⁿ`
  have key : ∀ K : ℝ≥0, 1 < K → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (((K : ℝ) ^ (2 * n))⁻¹ ≤ (vol n M).real (closedBall p r) / (omega n * r ^ n)) ∧
        (vol n M).real (closedBall p r) / (omega n * r ^ n) ≤ (K : ℝ) ^ (2 * n) := by
    intro K hK
    have hK0 : (0 : ℝ) < K := by exact_mod_cast one_pos.trans hK
    have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
    obtain ⟨R, ⟨hRt, hR1, hR2⟩, hR0⟩ := ((hL K hK).and self_mem_nhdsWithin).exists
    have hR0 : 0 < R := hR0
    have hN : e.symm '' closedBall (e p) R ∈ 𝓝 p := by
      have h1 := e.symm.image_mem_nhds (e.map_source hp) (closedBall_mem_nhds (e p) hR0)
      rwa [e.left_inv hp] at h1
    obtain ⟨s, hs, hsN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
    have hpN : p ∈ e.symm '' closedBall (e p) R := mem_of_mem_nhds hN
    filter_upwards [Ioc_mem_nhdsGT (lt_min hs (div_pos hR0 hK0))] with r hr
    have hr0 : 0 < r := hr.1
    have hrs : r ≤ s := hr.2.trans (min_le_left _ _)
    have hrR : K * r ≤ R := by
      have := hr.2.trans (min_le_right _ _)
      rwa [le_div_iff₀ hK0, mul_comm] at this
    have hrR' : (K : ℝ)⁻¹ * r ≤ R := by
      refine le_trans ?_ hrR
      gcongr
      exact (inv_lt_one_of_one_lt₀ hK1).le.trans hK1.le
    -- the ball lies between two Euclidean balls
    have hup : closedBall p r ⊆ e.symm '' closedBall (e p) (K * r) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := hsN (closedBall_subset_closedBall hrs hz)
      refine ⟨y, ?_, rfl⟩
      have h1 := hR1.dist_le_mul _ ⟨y, hy, rfl⟩ _ hpN
      rw [e.right_inv (hRt hy)] at h1
      rw [mem_closedBall] at hz ⊢
      exact h1.trans (by gcongr)
    have hlow : e.symm '' closedBall (e p) ((K : ℝ)⁻¹ * r) ⊆ closedBall p r := by
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hR2.dist_le_mul y (closedBall_subset_closedBall hrR' hy) (e p)
        (mem_closedBall_self hR0.le)
      rw [e.left_inv hp] at h1
      rw [mem_closedBall] at hy ⊢
      calc _ ≤ K * dist y (e p) := h1
        _ ≤ K * ((K : ℝ)⁻¹ * r) := by gcongr
        _ = r := by field_simp
    have h1 : vol n M (closedBall p r) ≤ ENNReal.ofReal (K ^ (2 * n) * (omega n * r ^ n)) := by
      refine (measure_mono hup).trans (((hR2.mono
        (closedBall_subset_closedBall hrR)).euclideanHausdorffMeasure_image_le n).trans ?_)
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
        volume_closedBall_eq _ (by positivity), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_pow hK0.le, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    have h2 : ENNReal.ofReal (omega n * ((K : ℝ)⁻¹ * r) ^ n) ≤
        ENNReal.ofReal (K ^ n) * vol n M (closedBall p r) := by
      have h3 : e '' (e.symm '' closedBall (e p) ((K : ℝ)⁻¹ * r)) =
          closedBall (e p) ((K : ℝ)⁻¹ * r) := by
        rw [image_image]
        refine (image_congr fun y hy => e.right_inv (hRt ?_)).trans (image_id' _)
        exact closedBall_subset_closedBall hrR' hy
      have h4 := (hR1.mono (image_mono (f := e.symm)
        (closedBall_subset_closedBall hrR'))).euclideanHausdorffMeasure_image_le n
      rw [h3, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
        volume_closedBall_eq _ (by positivity), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_pow hK0.le] at h4
      exact h4.trans (mul_le_mul_right (measure_mono hlow) _)
    have hfin : vol n M (closedBall p r) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
    have h1' : (vol n M).real (closedBall p r) ≤ K ^ (2 * n) * (omega n * r ^ n) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    have h2' : omega n * ((K : ℝ)⁻¹ * r) ^ n ≤ K ^ n * (vol n M).real (closedBall p r) := by
      have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)] at h5
    constructor
    · rw [le_div_iff₀ (by positivity)]
      have h6 : ((K : ℝ) ^ (2 * n))⁻¹ * (omega n * r ^ n) =
          ((K : ℝ) ^ n)⁻¹ * (omega n * ((K : ℝ)⁻¹ * r) ^ n) := by
        rw [mul_pow, inv_pow, two_mul, pow_add, mul_inv]
        ring
      rw [h6, inv_mul_le_iff₀ (by positivity)]
      exact h2'
    · rwa [div_le_iff₀ (by positivity)]
  have hlim : Tendsto (fun K : ℝ≥0 => (K : ℝ) ^ (2 * n)) (𝓝[>] 1) (𝓝 1) := by
    have : Continuous fun K : ℝ≥0 => (K : ℝ) ^ (2 * n) := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h1 : Tendsto (fun K : ℝ≥0 => ((K : ℝ) ^ (2 * n))⁻¹) (𝓝[>] 1) (𝓝 1) := by
      simpa using hlim.inv₀ one_ne_zero
    obtain ⟨K, hK, hK1⟩ := ((h1.eventually_const_lt ha).and self_mem_nhdsWithin).exists
    exact (key K hK1).mono fun r hr => hK.trans_le hr.1
  · obtain ⟨K, hK, hK1⟩ := ((hlim.eventually_lt_const ha).and self_mem_nhdsWithin).exists
    exact (key K hK1).mono fun r hr => hr.2.trans_lt hK

variable (n M) in
theorem isLocallyFiniteMeasure_vol [SecondCountableTopology M] :
    IsLocallyFiniteMeasure (vol n M) := by
  rw [vol_eq_riemannianVolume]
  infer_instance

variable (n M) in
theorem isOpenPosMeasure_vol [SecondCountableTopology M] : (vol n M).IsOpenPosMeasure := by
  rw [vol_eq_riemannianVolume]
  infer_instance

variable (n M) in
/-- The volume of a compact Riemannian manifold is finite. -/
theorem isFiniteMeasure_vol [CompactSpace M] : IsFiniteMeasure (vol n M) :=
  have := isLocallyFiniteMeasure_vol n M
  ⟨isCompact_univ.measure_lt_top⟩

end volume

/-! ### Closed manifolds with `Ric ≥ 0` -/

namespace IsClosedRicciNonneg

open MetricMeasure

variable {n : ℕ} {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **In a closed Riemannian manifold small balls have the volume of Euclidean balls.** -/
theorem hasDensityAt (hM : IsClosedRicciNonneg n M) (p : M) : HasDensityAt n (vol n M) p 1 := by
  obtain ⟨_, _, _, _, _, _, _, -⟩ := hM
  exact hasDensityAt_vol n p

theorem isFiniteMeasure_vol (hM : IsClosedRicciNonneg n M) : IsFiniteMeasure (vol n M) := by
  obtain ⟨_, _, _, _, _, _, _, -⟩ := hM
  exact _root_.isFiniteMeasure_vol n M

theorem isOpenPosMeasure_vol (hM : IsClosedRicciNonneg n M) : (vol n M).IsOpenPosMeasure := by
  obtain ⟨_, _, _, _, _, _, _, -⟩ := hM
  exact _root_.isOpenPosMeasure_vol n M

/-- The volume of a closed Riemannian manifold is positive. -/
theorem vol_real_univ_pos (hM : IsClosedRicciNonneg n M) : 0 < (vol n M).real univ := by
  have h1 := hM.isFiniteMeasure_vol
  have h2 := hM.isOpenPosMeasure_vol
  have h3 : ConnectedSpace M := hM.2.1
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)

end IsClosedRicciNonneg
