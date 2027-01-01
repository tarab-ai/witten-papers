/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.Mollify
import Geomlib.Manifold.LocallyHaar
import Geomlib.Manifold.Riemannian.MetricInChart

/-!
# Approximation of Lipschitz functions on a compact manifold by smooth functions

A locally Lipschitz function `u` on a compact Riemannian manifold is the uniform limit of smooth
functions whose derivatives are bounded by one constant and converge to the derivative of `u` at
almost every point. By dominated convergence the Dirichlet integrals converge.

## Main statements

* `IsSmoothChart.contDiff_indicator`, `IsSmoothChart.contMDiff_indicator`: smooth functions with
  compact support in a chart, extended by zero.
* `LipschitzWith.exists_seq_contDiff`: the approximation on a vector space, by mollification.
* `MLocallyLipschitzOn.exists_seq_contMDiff`: the approximation on a compact manifold.
-/

open Set Filter MeasureTheory Metric Module Bundle
open scoped Manifold Topology NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Mollification on a vector space -/

section vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A sequence of linear forms converges if it converges on the vectors of a basis. -/
private theorem tendsto_clm_of_basis {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) {α : Type*}
    {l : Filter α} {L : α → E →L[ℝ] ℝ} {L₀ : E →L[ℝ] ℝ}
    (h : ∀ i, Tendsto (fun k => L k (b i)) l (𝓝 (L₀ (b i)))) : Tendsto L l (𝓝 L₀) := by
  have key : ∀ T : E →L[ℝ] ℝ, T = ∑ i, T (b i) • (b.coord i).toContinuousLinearMap := by
    intro T
    ext v
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, _root_.sum_apply, _root_.smul_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [key L₀]
  refine Tendsto.congr (fun k => (key (L k)).symm) ?_
  exact tendsto_finsetSum _ fun i _ => (h i).smul_const _

/-- **Approximation of a Lipschitz function with compact support** by smooth functions with support
in a neighbourhood: the convergence is uniform, the Lipschitz constant is kept, and the derivatives
converge almost everywhere. -/
theorem LipschitzWith.exists_seq_contDiff (μ : Measure E) [μ.IsAddHaarMeasure] {φ : E → ℝ}
    {C : ℝ≥0} (hφ : LipschitzWith C φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℕ → E → ℝ, (∀ k, ContDiff ℝ ∞ (v k)) ∧ (∀ k, LipschitzWith C (v k)) ∧
      (∀ k, tsupport (v k) ⊆ cthickening δ (tsupport φ)) ∧ TendstoUniformly v φ atTop ∧
      ∀ᵐ x ∂μ, Tendsto (fun k => fderiv ℝ (v k) x) atTop (𝓝 (fderiv ℝ φ x)) := by
  have hr : ∀ k : ℕ, 0 < δ / (k + 1) := fun k => by positivity
  let β : ℕ → ContDiffBump (0 : E) := fun k =>
    ⟨δ / (k + 1) / 2, δ / (k + 1), half_pos (hr k), half_lt_self (hr k)⟩
  have hβ : Tendsto (fun k => (β k).rOut) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul δ
    simpa [β, div_eq_mul_inv] using this
  have hβδ : ∀ k, (β k).rOut ≤ δ := fun k =>
    div_le_self hδ.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  refine ⟨fun k => (β k).mollify μ φ, fun k =>
    (β k).contDiff_mollify hφ.continuous.locallyIntegrable, fun k => hφ.mollify (β k), fun k =>
    ((β k).tsupport_mollify_subset φ).trans (cthickening_mono (hβδ k) _), ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h1 : Tendsto (fun k => (C : ℝ) * (β k).rOut) atTop (𝓝 0) := by
      simpa using hβ.const_mul (C : ℝ)
    filter_upwards [h1.eventually_lt_const hε] with k hk x
    rw [dist_comm]
    exact (hφ.dist_mollify_le (β k) x).trans_lt hk
  · let b := finBasis ℝ E
    have h1 : ∀ i, ∀ᵐ x ∂μ, Tendsto (fun k => (β k).mollify μ (fun y => lineDeriv ℝ φ y (b i)) x)
        atTop (𝓝 (lineDeriv ℝ φ x (b i))) := fun i =>
      ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hβ
        (Eventually.of_forall fun k => le_of_eq (by simp only [β]; ring))
        (hφ.locallyIntegrable_lineDeriv (b i))
    filter_upwards [ae_all_iff.2 h1, hφ.ae_differentiableAt] with x hx hd
    refine tendsto_clm_of_basis b fun i => ?_
    rw [← hd.lineDeriv_eq_fderiv]
    exact (hx i).congr fun k => (hφ.fderiv_mollify_apply (β k) x (b i)).symm

end vector

/-! ### Extension by zero in a chart -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : OpenPartialHomeomorph M E} {G : Type*} [NormedAddCommGroup G]

omit [NormedSpace ℝ E] in
/-- The expression in a chart of a function with compact support in the chart, extended by zero: its
support. -/
theorem OpenPartialHomeomorph.tsupport_indicator_comp_symm_subset {ψ : M → G}
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ e.source) :
    tsupport (e.target.indicator (ψ ∘ e.symm)) ⊆ e '' tsupport ψ := by
  refine closure_minimal (fun y hy => ?_)
    (hc.isCompact.image_of_continuousOn (e.continuousOn.mono hs)).isClosed
  have hyt : y ∈ e.target := mem_of_indicator_ne_zero hy
  rw [Function.mem_support, indicator_of_mem hyt] at hy
  exact ⟨e.symm y, subset_tsupport _ hy, e.right_inv hyt⟩

omit [NormedSpace ℝ E] in
/-- A function with compact support in the target of a chart, transported to the manifold and
extended by zero: its support. -/
theorem OpenPartialHomeomorph.tsupport_indicator_comp_subset [T2Space M] {φ : E → G}
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ e.target) :
    tsupport (e.source.indicator (φ ∘ e)) ⊆ e.symm '' tsupport φ := by
  refine closure_minimal (fun x hx => ?_)
    (hc.isCompact.image_of_continuousOn (e.continuousOn_symm.mono hs)).isClosed
  have hxs : x ∈ e.source := mem_of_indicator_ne_zero hx
  rw [Function.mem_support, indicator_of_mem hxs] at hx
  exact ⟨e x, subset_tsupport _ hx, e.left_inv hxs⟩

variable [NormedSpace ℝ G]

/-- **Extension by zero, from the manifold to the vector space**: the expression in a chart of a
smooth function with compact support in the chart. -/
theorem IsSmoothChart.contDiff_indicator (he : IsSmoothChart I e) {ψ : M → G}
    (hψ : ContMDiff I 𝓘(ℝ, G) ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ e.source) :
    ContDiff ℝ ∞ (e.target.indicator (ψ ∘ e.symm)) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ e.target
  · have h1 : ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target :=
      contMDiffOn_iff_contDiffOn.1 (hψ.comp_contMDiffOn he.contMDiffOn_symm)
    refine (h1.contDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hy] with z hz using indicator_of_mem hz _
  · refine contDiffAt_const (c := (0 : G)) |>.congr_of_eventuallyEq ?_
    refine notMem_tsupport_iff_eventuallyEq.1 fun h => hy ?_
    obtain ⟨x, hx, rfl⟩ := e.tsupport_indicator_comp_symm_subset hc hs h
    exact e.map_source (hs hx)

/-- **Extension by zero, from the vector space to the manifold**: a smooth function with compact
support in the target of a chart gives a smooth function on the manifold. -/
theorem IsSmoothChart.contMDiff_indicator [T2Space M] (he : IsSmoothChart I e) {φ : E → G}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ e.target) :
    ContMDiff I 𝓘(ℝ, G) ∞ (e.source.indicator (φ ∘ e)) := by
  intro x
  by_cases hx : x ∈ e.source
  · have h1 : ContMDiffOn I 𝓘(ℝ, G) ∞ (φ ∘ e) e.source :=
      hφ.contMDiff.comp_contMDiffOn he.contMDiffOn
    refine (h1.contMDiffAt (e.open_source.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hx] with z hz using indicator_of_mem hz _
  · refine (contMDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    refine notMem_tsupport_iff_eventuallyEq.1 fun h => hx ?_
    obtain ⟨y, hy, rfl⟩ := e.tsupport_indicator_comp_subset hc hs h
    exact e.map_target (hs hy)

/-! ### Approximation on a manifold -/

section sum

/-- **The derivative of a finite sum** of functions on a manifold. -/
theorem mvfderiv_finsetSum {ι : Type*} (s : Finset ι) {f : ι → M → ℝ} {x : M}
    (h : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => ∑ i ∈ s, f i x) x ∧
      mvfderiv I (fun x => ∑ i ∈ s, f i x) x = ∑ i ∈ s, mvfderiv I (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨mdifferentiableAt_const, mvfderiv_const (0 : ℝ)⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := h a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨h3.add h1, (mvfderiv_add h3 h1).trans (by rw [h2])⟩

end sum

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M] {μ : Measure M}

/-- The approximation of the product of `u` and a smooth function with compact support in a
chart. -/
private theorem exists_seq_of_chart (hμ : IsLocallyHaarOn I univ μ) (he : IsSmoothChart I e)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ e.source) {u : M → ℝ} (hu : MLocallyLipschitzOn I univ u) :
    ∃ (v : ℕ → M → ℝ) (B : ℝ), (∀ k, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v k)) ∧
      TendstoUniformly v (fun x => ψ x * u x) atTop ∧ (∀ k x, ‖mvfderiv I (v k) x‖ ≤ B) ∧
      ∀ᵐ x ∂μ, Tendsto (fun k => mvfderiv I (v k) x) atTop
        (𝓝 (mvfderiv I (fun x => ψ x * u x) x)) := by
  have := FiniteDimensional.proper_real E
  set w : M → ℝ := fun x => ψ x * u x with hw
  have hwc : HasCompactSupport w := hc.mul_right
  have hws : tsupport w ⊆ e.source := (tsupport_mul_subset_left).trans hs
  -- the expression in the chart
  set φ : E → ℝ := e.target.indicator (w ∘ e.symm) with hφ
  set K : Set E := e '' tsupport w
  have hK : IsCompact K := hwc.isCompact.image_of_continuousOn (e.continuousOn.mono hws)
  have hKt : K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hws hx)
  have hφK : tsupport φ ⊆ K := e.tsupport_indicator_comp_symm_subset hwc hws
  obtain ⟨C, hC⟩ : ∃ C, LipschitzWith C φ := by
    have h1 : IsTestFunction e.target (e.target.indicator (ψ ∘ e.symm)) := by
      have h2 := e.tsupport_indicator_comp_symm_subset hc hs
      refine ⟨he.contDiff_indicator hψ hc hs, ?_, h2.trans ?_⟩
      · exact (hc.isCompact.image_of_continuousOn (e.continuousOn.mono hs)).of_isClosed_subset
          (isClosed_tsupport _) h2
      · rintro _ ⟨x, hx, rfl⟩
        exact e.map_source (hs hx)
    have h2 := hu e he
    rw [chartSet_univ] at h2
    obtain ⟨C, hC⟩ := h1.exists_lipschitzWith_mul e.open_target h2
    refine ⟨C, ?_⟩
    convert hC using 1
    funext y
    by_cases hy : y ∈ e.target
    · simp [hφ, hw, hy]
    · simp [hφ, hy]
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open e.open_target hKt
  obtain ⟨v, hv, hvC, hvs, hvu, hvd⟩ := hC.exists_seq_contDiff Measure.addHaar hδ
  set K' := cthickening δ K
  have hK' : IsCompact K' := hK.cthickening
  have hvK : ∀ k, tsupport (v k) ⊆ K' := fun k =>
    (hvs k).trans (cthickening_subset_of_subset δ hφK)
  have hvc : ∀ k, HasCompactSupport (v k) := fun k =>
    hK'.of_isClosed_subset (isClosed_tsupport _) (hvK k)
  have hvt : ∀ k, tsupport (v k) ⊆ e.target := fun k => (hvK k).trans hδK
  obtain ⟨D, hD, hDK⟩ := exists_norm_chartDerivSymm_comparison he hK' hδK
  -- the derivatives in the chart
  have hev : ∀ (f : E → ℝ) {y : E}, y ∈ e.target →
      (e.source.indicator (f ∘ e)) ∘ e.symm =ᶠ[𝓝 y] f := by
    intro f y hy
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    rw [Function.comp_apply, indicator_of_mem (e.map_target hz), Function.comp_apply,
      e.right_inv hz]
  refine ⟨fun k => e.source.indicator (v k ∘ e), C * D, fun k =>
    he.contMDiff_indicator (hv k) (hvc k) (hvt k), ?_, fun k x => ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff] at hvu ⊢
    intro ε hε
    filter_upwards [hvu ε hε] with k hk x
    by_cases hx : x ∈ e.source
    · have h1 := hk (e x)
      rw [hφ, indicator_of_mem (e.map_source hx), Function.comp_apply, e.left_inv hx] at h1
      rwa [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx (hws h), dist_self]
      exact hε
  · by_cases hx : x ∈ tsupport (e.source.indicator (v k ∘ e))
    swap
    · have h1 := notMem_tsupport_iff_eventuallyEq.1 hx
      have h2 : mvfderiv I (e.source.indicator (v k ∘ e)) x = 0 := by
        rw [mvfderiv, h1.mfderiv_eq]
        exact mvfderiv_const (0 : ℝ)
      rw [h2, norm_zero]
      positivity
    obtain ⟨y, hy, rfl⟩ := e.tsupport_indicator_comp_subset (hvc k) (hvt k) hx
    have hyt := hvt k hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    obtain ⟨p, rfl⟩ := (he.bijective_chartDerivSymm hyt).2 z
    have h2 : mvfderiv I (e.source.indicator (v k ∘ e)) (e.symm y) (chartDerivSymm I e y p) =
        fderiv ℝ (v k) y p := by
      rw [← (hev (v k) hyt).fderiv_eq, fderiv_comp_chart_symm he _ hyt]
      rfl
    rw [h2]
    calc ‖fderiv ℝ (v k) y p‖ ≤ C * ‖p‖ :=
          ContinuousLinearMap.le_of_opNorm_le _ (norm_fderiv_le_of_lipschitz ℝ (hvC k)) p
      _ ≤ C * (D * ‖chartDerivSymm I e y p‖) := by
        gcongr
        exact (hDK y (hvK k hy) p).2
      _ = _ := (mul_assoc _ _ _).symm
  · have h1 : ∀ᵐ x ∂μ, x ∈ e.source →
        Tendsto (fun k => fderiv ℝ (v k) (e x)) atTop (𝓝 (fderiv ℝ φ (e x))) := by
      refine (hμ.ae_chart_iff he).2 (hvd.mono fun y hy hyt => ?_)
      rw [chartSet_univ] at hyt
      rwa [e.right_inv hyt]
    filter_upwards [h1] with x hx
    by_cases hxe : x ∈ e.source
    · have hxt := e.map_source hxe
      have h2 : ∀ k, mvfderiv I (e.source.indicator (v k ∘ e)) x =
          fderiv ℝ (v k) (e x) ∘L (he.mfderivEquiv hxe : TangentSpace I x →L[ℝ] E) := fun k => by
        rw [mvfderiv_eq_fderiv_comp he _ hxe, (hev (v k) hxt).fderiv_eq]
      have h3 : mvfderiv I w x =
          fderiv ℝ φ (e x) ∘L (he.mfderivEquiv hxe : TangentSpace I x →L[ℝ] E) := by
        have h4 : φ =ᶠ[𝓝 (e x)] w ∘ e.symm := by
          filter_upwards [e.open_target.mem_nhds hxt] with z hz using indicator_of_mem hz _
        rw [mvfderiv_eq_fderiv_comp he _ hxe, h4.fderiv_eq]
      simp only [h2]
      rw [h3]
      exact ((continuous_id.clm_comp continuous_const).tendsto _).comp (hx hxe)
    · have h2 : ∀ k, mvfderiv I (e.source.indicator (v k ∘ e)) x = 0 := fun k => by
        have h3 : x ∉ tsupport (e.source.indicator (v k ∘ e)) := fun h => by
          obtain ⟨y, hy, rfl⟩ := e.tsupport_indicator_comp_subset (hvc k) (hvt k) h
          exact hxe (e.map_target (hvt k hy))
        rw [mvfderiv, (notMem_tsupport_iff_eventuallyEq.1 h3).mfderiv_eq]
        exact mvfderiv_const (0 : ℝ)
      have h3 : mvfderiv I w x = 0 := by
        rw [mvfderiv, (notMem_tsupport_iff_eventuallyEq.1 fun h => hxe (hws h)).mfderiv_eq]
        exact mvfderiv_const (0 : ℝ)
      simp only [h2]
      rw [h3]
      exact tendsto_const_nhds

/-- **Approximation of a locally Lipschitz function on a compact manifold** by smooth functions:
the convergence is uniform, the derivatives are bounded by one constant, and they converge to the
derivative at almost every point. -/
theorem MLocallyLipschitzOn.exists_seq_contMDiff [CompactSpace M] [BoundarylessManifold I M]
    [SecondCountableTopology M] (hμ : IsLocallyHaarOn I univ μ) {u : M → ℝ}
    (hu : MLocallyLipschitzOn I univ u) :
    ∃ (v : ℕ → M → ℝ) (B : ℝ), (∀ k, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v k)) ∧
      TendstoUniformly v u atTop ∧ (∀ k x, ‖mvfderiv I (v k) x‖ ≤ B) ∧
      ∀ᵐ x ∂μ, Tendsto (fun k => mvfderiv I (v k) x) atTop (𝓝 (mvfderiv I u x)) := by
  obtain ⟨t, ψ, h1, h2, h3, -, -, h4⟩ :=
    isCompact_univ.exists_smooth_partition (I := I) (M := M) isOpen_univ subset_rfl
  have hsum : ∀ x, ∑ i, ψ i x = 1 := fun x => h4.self_of_nhdsSet x (mem_univ x)
  have hψu : ∀ x, ∑ i, ψ i x * u x = u x := fun x => by
    rw [← Finset.sum_mul, hsum, one_mul]
  choose v B hv hvu hvB hvd using fun i : t => exists_seq_of_chart hμ
    (isSmoothChart_interiorChartAt (I := I) (i : M)) (h1 i) (h2 i)
      ((h3 i).trans inter_subset_left) hu
  have hd : ∀ (k : ℕ) (x : M), mvfderiv I (fun x => ∑ i, v i k x) x =
      ∑ i, mvfderiv I (v i k) x := fun k x =>
    (mvfderiv_finsetSum Finset.univ fun i _ => (hv i k).mdifferentiable (by simp) x).2
  refine ⟨fun k x => ∑ i, v i k x, ∑ i, B i, fun k => ?_, ?_, fun k x => ?_, ?_⟩
  · exact contMDiff_finsetSum fun i _ => hv i k
  · have h5 : u = fun x => ∑ i, ψ i x * u x := funext fun x => (hψu x).symm
    rw [h5]
    have h6 : ∀ s : Finset t, TendstoUniformly (fun k x => ∑ i ∈ s, v i k x)
        (fun x => ∑ i ∈ s, ψ i x * u x) atTop := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Metric.tendstoUniformly_iff.2 fun ε hε =>
          Eventually.of_forall fun _ _ => by simpa using hε
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hvu a).add ih
    simpa only [hψu] using h6 Finset.univ
  · rw [hd]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hvB i k x)
  · have h5 := hμ.ae_mdifferentiableAt isOpen_univ hu
    filter_upwards [ae_all_iff.2 hvd, h5] with x hx hux
    have h6 : mvfderiv I u x = ∑ i, mvfderiv I (fun x => ψ i x * u x) x := by
      have h7 := (mvfderiv_finsetSum (I := I) Finset.univ (f := fun i x => ψ i x * u x)
        fun i _ => ((h1 i).mdifferentiable (by simp) x).mul (hux (mem_univ x))).2
      rw [← h7]
      exact congrArg (fun f => mvfderiv I f x) (funext fun x => (hψu x).symm)
    simp only [hd]
    rw [h6]
    exact tendsto_finsetSum _ fun i _ => hx i
