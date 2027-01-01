/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.LipschitzMap
import Geomlib.Manifold.LipschitzApprox
import Geomlib.Manifold.Riemannian.Green

/-!
# The lowest eigenvalue of a Riemannian manifold

The lowest eigenvalue `firstEigenvalue μ` of a metric measure space is defined with Lipschitz
functions and their slope. On a compact Riemannian manifold with its volume it is the infimum of the
Rayleigh quotients of the smooth functions, and every positive eigenvalue of the Laplacian is an
upper bound.

## Main statements

* `lipAt_eq_enorm_mfderiv`: the slope of a differentiable function is the norm of its gradient.
* `LipschitzWith.exists_seq_tendsto_energy`: smooth functions approximate Lipschitz functions in
  energy and variance.
* `firstEigenvalue_eq_sInf_smooth`: the lowest eigenvalue with smooth functions.
* `firstEigenvalue_le_of_eigenfunction`: it is at most every positive eigenvalue of the Laplacian.
-/

open Set Filter MeasureTheory Metric Module Bundle
open scoped Manifold Topology NNReal ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

namespace MetricMeasure

section slope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [MetricSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [BoundarylessManifold I M] {u : M → ℝ} {x : M}

/-- **The slope of a differentiable function is the norm of its gradient.** -/
theorem lipAt_eq_enorm_mfderiv (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) :
    lipAt u x = ‖gradAt I u x‖ₑ := by
  obtain ⟨e, he, hx, hg, hL⟩ := exists_chart_lipschitz I x
  set L := fderiv ℝ (u ∘ e.symm) (e x) with hLdef
  have hxt := e.map_source hx
  -- the gradient in the chart
  have hn : ∀ v, ‖he.mfderivEquiv hx v‖ = ‖v‖ := fun v => by
    have h8 := metricInChart_apply_chart he hx (he.mfderivEquiv hx v) (he.mfderivEquiv hx v)
    rw [hg, real_inner_self_eq_norm_sq, ContinuousLinearEquiv.symm_apply_apply,
      real_inner_self_eq_norm_sq] at h8
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h8
  have hgL : ‖gradAt I u x‖ = ‖L‖ := by
    rw [norm_gradAt, mvfderiv_eq_fderiv_comp he u hx]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
    · exact (L.le_opNorm (he.mfderivEquiv hx v)).trans_eq (congrArg (‖L‖ * ·) (hn v))
    · obtain ⟨w, rfl⟩ := (he.mfderivEquiv hx).surjective v
      rw [hn]
      exact ContinuousLinearMap.le_opNorm (L ∘L (he.mfderivEquiv hx : TangentSpace I x →L[ℝ] E)) w
  have hd : HasFDerivAt (u ∘ e.symm) L (e x) :=
    ((mdifferentiableAt_iff_comp_chart_symm he u hxt).1 (by rwa [e.left_inv hx])).hasFDerivAt
  have hux : (u ∘ e.symm) (e x) = u x := congrArg u (e.left_inv hx)
  have hK : ∀ η : ℝ, 0 < η → 1 < 1 + η.toNNReal := fun η hη =>
    lt_add_of_pos_right 1 (Real.toNNReal_pos.2 hη)
  have hKc : ∀ η : ℝ, 0 < η → ((1 + η.toNNReal : ℝ≥0) : ℝ) = 1 + η := fun η hη => by
    rw [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ hη.le]
  rw [← ofReal_norm, hgL]
  refine le_antisymm ?_ ?_
  · -- the upper bound
    have key : ∀ η : ℝ, 0 < η → lipAt u x ≤ ENNReal.ofReal ((‖L‖ + η) * (1 + η)) := by
      intro η hη
      obtain ⟨r, ⟨hr, hr1, -⟩, hr0⟩ :=
        ((hL (1 + η.toNNReal) (hK η hη)).and self_mem_nhdsWithin).exists
      refine limsup_le_of_le (by isBoundedDefault) ?_
      have h1 : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.eventually_mem hx
      have h2 : ∀ᶠ y in 𝓝 x, e y ∈ closedBall (e x) r :=
        e.continuousAt hx (closedBall_mem_nhds _ hr0)
      have h3 : ∀ᶠ y in 𝓝 x, ‖(u ∘ e.symm) (e y) - (u ∘ e.symm) (e x) - L (e y - e x)‖ ≤
          η * ‖e y - e x‖ :=
        (e.continuousAt hx).eventually ((hasFDerivAt_iff_isLittleO.1 hd).def hη)
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3,
        self_mem_nhdsWithin] with y hy1 hy2 hy3 hyx
      have h4 : dist (e y) (e x) ≤ (1 + η) * dist y x := by
        rw [← hKc η hη]
        exact hr1.dist_le_mul y ⟨e y, hy2, e.left_inv hy1⟩ x
          ⟨e x, mem_closedBall_self hr0.le, e.left_inv hx⟩
      rw [hux, Function.comp_apply, e.left_inv hy1] at hy3
      have h5 : ‖u y - u x‖ ≤ (‖L‖ + η) * (1 + η) * dist y x := by
        have h6 : ‖u y - u x‖ ≤ ‖u y - u x - L (e y - e x)‖ + ‖L (e y - e x)‖ := by
          simpa using norm_add_le (u y - u x - L (e y - e x)) (L (e y - e x))
        have h7 := L.le_opNorm (e y - e x)
        rw [dist_eq_norm] at h4
        calc ‖u y - u x‖ ≤ (‖L‖ + η) * ‖e y - e x‖ := by linarith
          _ ≤ (‖L‖ + η) * ((1 + η) * dist y x) := by gcongr
          _ = _ := (mul_assoc _ _ _).symm
      refine ENNReal.div_le_of_le_mul ?_
      rw [← ofReal_norm, edist_dist, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h5
    have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal ((‖L‖ + η) * (1 + η))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal ‖L‖)) := by
      have h2 : Continuous fun η : ℝ => ENNReal.ofReal ((‖L‖ + η) * (1 + η)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun η hη => key η hη)
  · -- the lower bound
    have key : ∀ v : E, ‖v‖ = 1 → ENNReal.ofReal ‖L v‖ ≤ lipAt u x := by
      intro v hv
      have hv0 : v ≠ 0 := fun h => by simp [h] at hv
      have h1 : ∀ η : ℝ, 0 < η → ENNReal.ofReal ((‖L v‖ - η) / (1 + η)) ≤ lipAt u x := by
        intro η hη
        obtain ⟨r, ⟨hr, -, hr1⟩, hr0⟩ :=
          ((hL (1 + η.toNNReal) (hK η hη)).and self_mem_nhdsWithin).exists
        -- the points `y t` on a line in the chart
        have hline : Tendsto (fun t : ℝ => e x + t • v) (𝓝[>] 0) (𝓝 (e x)) := by
          have h2 : Continuous fun t : ℝ => e x + t • v := by fun_prop
          simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
        have hball : ∀ᶠ t in 𝓝[>] (0 : ℝ), e x + t • v ∈ closedBall (e x) r :=
          hline (closedBall_mem_nhds _ hr0)
        have hy : Tendsto (fun t : ℝ => e.symm (e x + t • v)) (𝓝[>] 0) (𝓝[≠] x) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h2 := (e.continuousAt_symm hxt).tendsto.comp hline
            rwa [e.left_inv hx] at h2
          · filter_upwards [hball, self_mem_nhdsWithin] with t ht ht0 h
            have h3 : e x + t • v = e x := by
              rw [← e.right_inv (hr ht), show e.symm (e x + t • v) = x from h]
            exact smul_ne_zero (ne_of_gt (show 0 < t from ht0)) hv0 (left_eq_add.1 h3.symm)
        refine le_limsup_of_frequently_le (hy.frequently (Eventually.frequently ?_))
          (by isBoundedDefault)
        have h3 := hline.eventually ((hasFDerivAt_iff_isLittleO.1 hd).def hη)
        filter_upwards [hball, h3, self_mem_nhdsWithin,
          (tendsto_nhdsWithin_iff.1 hy).2] with t ht1 ht2 ht0 ht3
        have ht0' : 0 < t := ht0
        have h4 : dist (e.symm (e x + t • v)) x ≤ (1 + η) * t := by
          have := hr1.dist_le_mul _ ht1 _ (mem_closedBall_self hr0.le)
          rw [e.left_inv hx, dist_eq_norm (e x + t • v), add_sub_cancel_left, norm_smul, hv,
            mul_one, Real.norm_of_nonneg ht0'.le, hKc η hη] at this
          exact this
        rw [hux, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_of_nonneg ht0'.le,
          Function.comp_apply, map_smul] at ht2
        have h5 : (‖L v‖ - η) * t ≤ ‖u (e.symm (e x + t • v)) - u x‖ := by
          have h6 := norm_sub_norm_le (t • L v)
            (t • L v - (u (e.symm (e x + t • v)) - u x))
          rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht0'.le, norm_sub_rev (t • L v)] at h6
          linarith
        rw [ENNReal.le_div_iff_mul_le (Or.inl (edist_pos.2 ht3).ne') (Or.inl (edist_ne_top _ _)),
          ← ofReal_norm, edist_dist]
        calc ENNReal.ofReal ((‖L v‖ - η) / (1 + η)) *
              ENNReal.ofReal (dist (e.symm (e x + t • v)) x)
            ≤ ENNReal.ofReal ((‖L v‖ - η) / (1 + η)) * ENNReal.ofReal ((1 + η) * t) := by gcongr
          _ = ENNReal.ofReal ((‖L v‖ - η) * t) := by
              rw [← ENNReal.ofReal_mul' (by positivity)]
              congr 1
              field_simp
          _ ≤ _ := ENNReal.ofReal_le_ofReal h5
      have h2 : Tendsto (fun η : ℝ => ENNReal.ofReal ((‖L v‖ - η) / (1 + η))) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal ‖L v‖)) := by
        have h3 : ContinuousAt (fun η : ℝ => (‖L v‖ - η) / (1 + η)) 0 :=
          (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
            (by norm_num : (1 : ℝ) + 0 ≠ 0)
        have h4 : Tendsto (fun η : ℝ => (‖L v‖ - η) / (1 + η)) (𝓝[>] 0) (𝓝 ‖L v‖) := by
          have h5 := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
          rwa [sub_zero, add_zero, div_one] at h5
        exact ENNReal.tendsto_ofReal h4
      exact le_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun η hη => h1 η hη)
    by_cases htop : lipAt u x = ⊤
    · rw [htop]
      exact le_top
    · refine ENNReal.ofReal_le_of_le_toReal ?_
      refine L.opNorm_le_of_unit_norm ENNReal.toReal_nonneg fun v hv => ?_
      exact (ENNReal.ofReal_le_iff_le_toReal htop).1 (key v hv)

end slope

/-! ### Energy and variance of smooth approximations -/

/-- The Rayleigh quotients are bounded below by `0`. -/
private theorem bddBelow_rayleigh {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) :
    BddBelow {l | ∃ u : X → ℝ, (∃ K, LipschitzWith K u) ∧ 0 < variance μ u ∧
      l = energy μ u / variance μ u} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, -, h0, rfl⟩
  exact div_nonneg ENNReal.toReal_nonneg h0.le

section approximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [BoundarylessManifold I M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {u : M → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [CompactSpace M] [BorelSpace M] in
variable (I) in
/-- The energy of a locally Lipschitz function is the integral of the square of its gradient. -/
theorem energy_eq_integral_of_aestronglyMeasurable
    (hu : ∀ᵐ x ∂μ, MDifferentiableAt I 𝓘(ℝ, ℝ) u x)
    (hm : AEStronglyMeasurable (fun x => ‖gradAt I u x‖) μ) :
    energy μ u = ∫ x, ‖gradAt I u x‖ ^ 2 ∂μ := by
  rw [energy, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    (hm.pow 2)]
  congr 1
  refine lintegral_congr_ae (hu.mono fun x hx => ?_)
  simp only
  rw [lipAt_eq_enorm_mfderiv hx, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
variable (I) in
/-- A smooth function on a compact Riemannian manifold is Lipschitz. -/
theorem _root_.ContMDiff.exists_lipschitzWith (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    ∃ K, LipschitzWith K u := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hu.continuous_norm_gradAt (I := I)).continuousOn
  refine ⟨C.toNNReal + 1, lipschitzWith_of_norm_mfderiv_le (I := I) (hu.of_le (by simp))
    (by positivity) fun x v => ?_⟩
  have h1 : ‖mvfderiv I u x‖ ≤ C := by
    have := hC x (mem_univ x)
    rwa [norm_norm, norm_gradAt] at this
  rw [norm_tangentSpace_vectorSpace]
  refine (ContinuousLinearMap.le_of_opNorm_le _ h1 v).trans ?_
  rw [NNReal.coe_add, NNReal.coe_one]
  gcongr
  exact (Real.le_coe_toNNReal C).trans (le_add_of_nonneg_right zero_le_one)

/-- The variance is continuous for uniform convergence of continuous functions. -/
private theorem tendsto_variance [IsFiniteMeasure μ] {v : ℕ → M → ℝ} (hv : ∀ k, Continuous (v k))
    (hu : Continuous u) (h : TendstoUniformly v u atTop) :
    Tendsto (fun k => variance μ (v k)) atTop (𝓝 (variance μ u)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have h1 : ∀ᶠ k in atTop, ∀ x, ‖v k x‖ ≤ C + 1 := by
    filter_upwards [Metric.tendstoUniformly_iff.1 h 1 one_pos] with k hk x
    have h2 := norm_le_norm_add_norm_sub' (v k x) (u x)
    have h3 := hC x (mem_univ x)
    have h4 := hk x
    rw [dist_comm, dist_eq_norm] at h4
    linarith
  have h2 : Tendsto (fun k => ⨍ x, v k x ∂μ) atTop (𝓝 (⨍ x, u x ∂μ)) := by
    simp only [average_eq]
    refine Tendsto.const_smul ?_ _
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => C + 1)
      (Eventually.of_forall fun k => (hv k).aestronglyMeasurable)
      (h1.mono fun k hk => Eventually.of_forall hk) (integrable_const _)
      (Eventually.of_forall fun x => h.tendsto_at x)
  have h3 : ∀ᶠ k in atTop, ‖⨍ x, v k x ∂μ‖ ≤ ‖⨍ x, u x ∂μ‖ + 1 :=
    (h2.norm.eventually_lt_const (lt_add_one _)).mono fun k hk => hk.le
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => (C + 1 + (‖⨍ x, u x ∂μ‖ + 1)) ^ 2)
    (Eventually.of_forall fun k => (((hv k).sub continuous_const).pow 2).aestronglyMeasurable)
    ?_ (integrable_const _) (Eventually.of_forall fun x => ((h.tendsto_at x).sub h2).pow 2)
  filter_upwards [h1, h3] with k hk1 hk3
  refine Eventually.of_forall fun x => ?_
  rw [norm_pow]
  gcongr
  exact (norm_sub_le _ _).trans (add_le_add (hk1 x) hk3)

variable (I) in
/-- **Smooth functions approximate Lipschitz functions in energy and variance.** -/
theorem _root_.LipschitzWith.exists_seq_tendsto_energy [IsFiniteMeasure μ]
    (hμ : IsLocallyHaarOn I univ μ) {K : ℝ≥0} (hu : LipschitzWith K u) :
    energy μ u = ∫ x, ‖gradAt I u x‖ ^ 2 ∂μ ∧
    ∃ v : ℕ → M → ℝ, (∀ k, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v k)) ∧
      Tendsto (fun k => ∫ x, ‖gradAt I (v k) x‖ ^ 2 ∂μ) atTop (𝓝 (energy μ u)) ∧
      Tendsto (fun k => variance μ (v k)) atTop (𝓝 (variance μ u)) := by
  have hu' : MLocallyLipschitzOn I univ u :=
    hu.locallyLipschitz.locallyLipschitzOn.mlocallyLipschitzOn
  obtain ⟨v, B, hv, hvu, hvB, hvd⟩ := hu'.exists_seq_contMDiff hμ
  have hc : ∀ k, Continuous fun x => ‖gradAt I (v k) x‖ := fun k => (hv k).continuous_norm_gradAt
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun k => ‖gradAt I (v k) x‖) atTop (𝓝 ‖gradAt I u x‖) :=
    hvd.mono fun x hx => by
      simp only [norm_gradAt]
      exact hx.norm
  have he : energy μ u = ∫ x, ‖gradAt I u x‖ ^ 2 ∂μ :=
    energy_eq_integral_of_aestronglyMeasurable I
      ((hμ.ae_mdifferentiableAt isOpen_univ hu').mono fun x hx => hx (mem_univ x))
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hc k).aestronglyMeasurable) hlim)
  refine ⟨he, v, hv, ?_, tendsto_variance (fun k => (hv k).continuous) hu.continuous hvu⟩
  rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
    (fun k => ((hc k).pow 2).aestronglyMeasurable) (integrable_const _) (fun k => ?_)
    (hlim.mono fun x hx => hx.pow 2)
  refine Eventually.of_forall fun x => ?_
  rw [norm_pow, norm_norm, norm_gradAt]
  gcongr
  exact hvB k x

variable (I) in
/-- The lowest eigenvalue is the infimum of the Rayleigh quotients of the smooth functions, for
every measure with a density that is locally bounded from above and below in charts. -/
theorem firstEigenvalue_eq_sInf_contMDiff [IsFiniteMeasure μ] (hμ : IsLocallyHaarOn I univ μ) :
    firstEigenvalue μ = sInf {l | ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧ 0 < variance μ u ∧
      l = (∫ x, ‖gradAt I u x‖ ^ 2 ∂μ) / variance μ u} := by
  set S' := {l | ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧ 0 < variance μ u ∧
      l = (∫ x, ‖gradAt I u x‖ ^ 2 ∂μ) / variance μ u}
  rw [firstEigenvalue]
  set S := {l | ∃ u : M → ℝ, (∃ K, LipschitzWith K u) ∧ 0 < variance μ u ∧
    l = energy μ u / variance μ u}
  have hS : S' ⊆ S := by
    rintro _ ⟨u, hu, h0, rfl⟩
    obtain ⟨K, hK⟩ := hu.exists_lipschitzWith I
    exact ⟨u, ⟨K, hK⟩, h0, by rw [(hK.exists_seq_tendsto_energy I hμ).1]⟩
  have happ : ∀ l ∈ S, ∀ ε : ℝ, 0 < ε → ∃ l' ∈ S', l' < l + ε := by
    rintro _ ⟨u, ⟨K, hK⟩, h0, rfl⟩ ε hε
    obtain ⟨-, v, hv, h1, h2⟩ := hK.exists_seq_tendsto_energy I hμ
    obtain ⟨k, hk1, hk2⟩ := ((h2.eventually_const_lt h0).and
      ((h1.div h2 h0.ne').eventually_lt_const (lt_add_of_pos_right _ hε))).exists
    exact ⟨_, ⟨v k, hv k, hk1, rfl⟩, hk2⟩
  have hbdd : BddBelow S := bddBelow_rayleigh μ
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, subset_empty_iff.1 (hS.trans h.subset)]
  · have h' : S'.Nonempty := by
      obtain ⟨l, hl⟩ := h
      obtain ⟨l', hl', -⟩ := happ l hl 1 one_pos
      exact ⟨l', hl'⟩
    refine le_antisymm (csInf_le_csInf hbdd h' hS) (le_csInf h fun l hl => ?_)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨l', hl', h1⟩ := happ l hl ε hε
    exact (csInf_le (hbdd.mono hS) hl').trans h1.le

end approximation

/-! ### Riemannian manifolds with their volume -/

section volume

variable {n : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) fun x : M => TangentSpace (𝓡 n) x]
  [IsRiemannianManifold (𝓡 n) M]

/-- **The lowest eigenvalue of a compact Riemannian manifold is the infimum of the Rayleigh
quotients of the smooth functions.** -/
theorem firstEigenvalue_eq_sInf_smooth : firstEigenvalue (vol n M) =
    sInf {l | ∃ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧ 0 < variance (vol n M) u ∧
      l = (∫ x, ‖gradAt (𝓡 n) u x‖ ^ 2 ∂vol n M) / variance (vol n M) u} := by
  have := isFiniteMeasure_vol n M
  refine firstEigenvalue_eq_sInf_contMDiff (𝓡 n) ?_
  rw [vol_eq_riemannianVolume]
  exact isLocallyHaarOn_riemannianVolume

omit [CompactSpace M] in
/-- The energy of a smooth function is the integral of the square of its gradient. -/
theorem energy_eq_integral_of_contMDiff {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) :
    energy (vol n M) u = ∫ x, ‖gradAt (𝓡 n) u x‖ ^ 2 ∂vol n M :=
  energy_eq_integral_of_aestronglyMeasurable (𝓡 n)
    (Eventually.of_forall (hu.mdifferentiable (by simp)))
    hu.continuous_norm_gradAt.aestronglyMeasurable

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
  fun x : M => TangentSpace (𝓡 n) x] in
/-- **Every positive eigenvalue of the Laplacian is an upper bound of the lowest eigenvalue**:
`λ₁ ≤ l` if there is a smooth function `u ≠ 0` with `-Δu = l u` and `l > 0`. -/
theorem firstEigenvalue_le_of_eigenfunction
    [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x]
    {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) {l : ℝ} (hl : 0 < l)
    (h : ∀ x, -laplaceAt (𝓡 n) u x = l * u x) (h0 : u ≠ 0) : firstEigenvalue (vol n M) ≤ l := by
  have := isFiniteMeasure_vol n M
  have := isOpenPosMeasure_vol n M
  have h1 : ∀ x, laplaceAt (𝓡 n) u x = -l * u x := fun x => by linarith [h x]
  have hK : ∃ K, LipschitzWith K u := hu.exists_lipschitzWith (𝓡 n)
  -- the mean of `u` is `0`
  have h2 : ∫ x, u x ∂vol n M = 0 := by
    have h3 := integral_laplaceAt hu
    simp only [h1] at h3
    rw [integral_const_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left (neg_ne_zero.2 hl.ne')
  have hv : variance (vol n M) u = ∫ x, u x ^ 2 ∂vol n M := by
    rw [variance, average_eq, h2, smul_zero]
    simp only [sub_zero]
  have hpos : 0 < ∫ x, u x ^ 2 ∂vol n M := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    exact (hu.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun x => sq_nonneg _) (pow_ne_zero 2 hx)
  -- Green's formula with the function `u` itself
  have he : energy (vol n M) u = l * ∫ x, u x ^ 2 ∂vol n M := by
    have h3 := integral_mul_laplaceAt hu hK (HasCompactSupport.of_compactSpace _)
    have h4 : ∀ x, u x * laplaceAt (𝓡 n) u x = -l * u x ^ 2 := fun x => by rw [h1]; ring
    have h5 : ∀ x, mvfderiv (𝓡 n) u x (gradAt (𝓡 n) u x) = ‖gradAt (𝓡 n) u x‖ ^ 2 := fun x => by
      rw [← inner_gradAt, real_inner_self_eq_norm_sq]
    simp only [h4, h5] at h3
    rw [integral_const_mul] at h3
    rw [energy_eq_integral_of_contMDiff hu]
    linarith
  refine csInf_le (bddBelow_rayleigh _) ⟨u, hK, hv ▸ hpos, ?_⟩
  rw [he, hv, mul_div_cancel_right₀ _ hpos.ne']

end volume

end MetricMeasure
