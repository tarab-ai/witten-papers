/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.Cutoff
import Geomlib.Manifold.L2.Codiff

/-!
# On a complete manifold the test forms are a core of the exterior derivative

On a complete manifold `M` the maximal exterior derivative `LpForm.extDeriv` and the minimal
exterior derivative `LpForm.extDerivMin` on `L^p(μ)`, `1 ≤ p < ∞`, are the same operator. In other
words: a form in `L^p` with a weak exterior derivative in `L^p` is a limit of smooth forms with
compact support, together with the derivatives.

The measure `μ` is any measure that is locally comparable with Haar measure on `M`, for example the
Riemannian volume. Completeness is used only through `HasSmallCutoffs I M`, and it is needed: for
the open subset `(0, 1)` of the line, which is not complete, the two operators differ, see
`FormExamples.extDerivMin_ne_extDeriv`.

## Main statements

* `LpForm.extDerivMin_eq_extDeriv`: the theorem for complete manifolds.
* `LpForm.extDerivMin_eq_extDeriv_of_hasSmallCutoffs`: the theorem for manifolds with small
  cut-offs.
* `MHasWeakExtDeriv.exists_isTestForm_seq_of_hasSmallCutoffs`: the same for forms, by sequences.
* `LpForm.hasCore_testForms`: on a complete manifold the test forms are a core, for `p = 2`.

## Which distance

The theorems for complete manifolds take the distance on `M` from the class `EMetricSpace M`, and
`IsRiemannianManifold I M` says that it is the distance of the Riemannian metric.

* If `M` is compact, no distance is needed: use the theorems with `_of_hasSmallCutoffs` and
  `hasSmallCutoffs_of_compactSpace`.
* If the type `M` has no distance, use
  `have := Manifold.locallyCompact_of_finiteDimensional (M := M) I`,
  `let _ : EMetricSpace M := .ofRiemannianMetric I M` and
  `have : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩`, in this order. The first line is needed for
  `T3Space M`, which `ofRiemannianMetric` asks for.
* If `M` already has another distance, for example an open subset of a Euclidean space with the
  distance of the space, then this does not work, since the other distance is found first. Use the
  theorems with `_of_hasSmallCutoffs`: they do not speak of a distance. The property
  `HasSmallCutoffs I M` follows from `hasSmallCutoffs_of_completeSpace_ofRiemannianMetric` if `M`
  is complete for the Riemannian distance, and from `hasSmallCutoffs_of_exhaustion` without any
  distance. Or define the manifold as a new type that has only the topology and the charts.

See `Geomlib.Manifold.Complete.MetricExamples` for examples.

## References

* M. P. Gaffney, *A special Stokes's theorem for complete Riemannian manifolds*, Ann. of Math. 60
  (1954), 140-145.
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}
  {𝕜 : Type*} [RCLike 𝕜]

/-- A criterion for a core: the closed operator `T` has the core `S` if its graph is the closure of
a subspace `G` with first projection `S`. -/
private theorem hasCore_of_graph {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] {T : V →ₗ.[𝕜] W} (hT : T.IsClosed)
    {G : Submodule 𝕜 (V × W)} (hG : G ≤ T.graph) (hG' : T.graph ≤ G.topologicalClosure)
    {S : Submodule 𝕜 V} (hS : ∀ u, u ∈ S ↔ ∃ v, (u, v) ∈ G) : T.HasCore S := by
  have h2 : S ≤ T.domain := fun u hu => by
    obtain ⟨v, hv⟩ := (hS u).1 hu
    exact LinearPMap.mem_domain_of_mem_graph (hG hv)
  refine (LinearPMap.hasCore_iff_exists_seq hT h2).2 fun u => ?_
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.1 (hG' (T.mem_graph u))
  choose w hw hw' using fun k => (LinearPMap.mem_graph_iff _).1 (hG (hz k))
  refine ⟨w, fun k => (hS _).2 ⟨(z k).2, by rw [hw k]; exact hz k⟩, ?_, ?_⟩
  · simp only [hw]
    exact (continuous_fst.tendsto _).comp hlim
  · simp only [hw']
    exact (continuous_snd.tendsto _).comp hlim

section cutoffs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {p : ℝ≥0∞} {μ : Measure M}

/-- **Minimal = maximal, for manifolds with small cut-offs.** -/
theorem LpForm.extDerivMin_eq_extDeriv_of_hasSmallCutoffs [Fact (1 ≤ p)] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (h : HasSmallCutoffs I M) (hμ : IsLocallyHaarOn I univ μ) (hp : p ≠ ⊤) :
    extDerivMin I F n p μ univ 𝕜 = extDeriv I F n p μ univ 𝕜 := by
  refine le_antisymm (extDerivMin_le_extDeriv hμ) (LinearPMap.le_of_le_graph ?_)
  rintro ⟨u, v⟩ huv
  have hw := (mem_graph_extDeriv_iff hμ).1 huv
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := inferInstance
  -- cut-off functions for an exhaustion by compact sets
  let K := CompactExhaustion.choice M
  choose χ hχ using fun k : ℕ =>
    h (K k) (K.isCompact k) (1 / ((k : ℝ) + 1)) (by positivity)
  have hA : ∀ k, ∀ᵐ x ∂μ, ‖χ k x‖ ≤ 1 := fun k => Eventually.of_forall (hχ k).norm_le_one
  have hB : ∀ k, ∀ᵐ x ∂μ, ‖mvfderiv I (χ k) x‖ ≤ 1 / ((k : ℝ) + 1) := fun k =>
    Eventually.of_forall (hχ k).norm_mvfderiv_le
  have hu := u.memLpForm
  have hv := v.memLpForm
  have hm := fun k => (hχ k).mlocallyLipschitzOn.aestronglyMeasurable hμ
  have hg := fun k => smul_mem_graph_extDeriv (𝕜 := 𝕜) hμ (hχ k).mlocallyLipschitzOn (hA k) (hB k)
    hw hu hv
  -- the cut-off forms are in the graph of the minimal operator
  have hg' := fun k => mem_graph_extDerivMin_of_compact hμ hp (hg k)
    (hχ k).hasCompactSupport (subset_univ _) (by
    filter_upwards [coeFn_toLp (hu.bdd_smul (hm k) (hA k))] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_smul])
  refine (isClosed_extDerivMin (𝕜 := 𝕜) hμ).mem_of_tendsto (b := atTop) (Tendsto.prodMk_nhds ?_ ?_)
    (Eventually.of_forall hg')
  · refine tendsto_of_dominated hp hu.memLp_formNorm (fun k => ?_) ?_
    · filter_upwards [coeFn_toLp (hu.bdd_smul (hm k) (hA k)), hA k] with x hx hxA
      rw [hx, formNorm_smul]
      exact mul_le_of_le_one_left (formNorm_nonneg _) hxA
    · filter_upwards [ae_all_iff.2 fun k => coeFn_toLp (hu.bdd_smul (hm k) (hA k))] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (K.find x)] with k hk
      rw [hx k, (hχ k).eq_one x (K.subset hk (K.mem_find x)), one_smul, sub_self, formNorm_zero]
  · have hle : ∀ (k : ℕ) (x : M), formNorm (oneWedge (mvfderiv I (χ k) x) (u x)) ≤
        1 / ((k : ℝ) + 1) * formNorm (u x) := fun k x =>
      (formNorm_oneWedge_le ℝ _ _).trans (mul_le_mul_of_nonneg_right
        ((hχ k).norm_mvfderiv_le x) (formNorm_nonneg _))
    refine tendsto_of_dominated hp (hu.memLp_formNorm.add hv.memLp_formNorm) (fun k => ?_) ?_
    · filter_upwards [coeFn_toLp ((hu.oneWedge_mvfderiv (hB k)).add (hv.bdd_smul (hm k) (hA k))),
        hA k] with x hx hxA
      rw [hx]
      refine (formNorm_add_le _ _).trans (add_le_add ((hle k x).trans
        (mul_le_of_le_one_left (formNorm_nonneg _) ?_)) ?_)
      · exact (div_le_one (by positivity)).2 (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
      · rw [formNorm_smul]
        exact mul_le_of_le_one_left (formNorm_nonneg _) hxA
    · filter_upwards [ae_all_iff.2 fun k => coeFn_toLp
        ((hu.oneWedge_mvfderiv (hB k)).add (hv.bdd_smul (hm k) (hA k)))] with x hx
      have h2 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) * formNorm (u x)) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (formNorm (u x))
      refine squeeze_zero' (Eventually.of_forall fun k => formNorm_nonneg _) ?_ h2
      filter_upwards [eventually_ge_atTop (K.find x)] with k hk
      rw [hx k, (hχ k).eq_one x (K.subset hk (K.mem_find x)), one_smul, add_sub_cancel_right]
      exact hle k x

/-- **Approximation by test forms.** On a manifold with small cut-offs let `ω` be in `L^p(μ)` with a
weak exterior derivative `η` in `L^p(μ)`, `1 ≤ p < ∞`. There are smooth forms `α k` with compact
support such that `α k → ω` and `d (α k) → η` in `L^p(μ)`. -/
theorem MHasWeakExtDeriv.exists_isTestForm_seq_of_hasSmallCutoffs (h : HasSmallCutoffs I M)
    (hμ : IsLocallyHaarOn I univ μ) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hd : MHasWeakExtDeriv I univ ω η)
    (hω : MemLpForm I ω p μ) (hη : MemLpForm I η p μ) :
    ∃ α : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, (∀ k, IsTestForm I univ (α k)) ∧
      Tendsto (fun k => eLpNorm (fun x => formNorm (α k x - ω x)) p μ) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => formNorm (mextDeriv I (α k) x - η x)) p μ)
        atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have h1 := LpForm.toLp_mem_graph_extDeriv (𝕜 := ℝ) hμ hd hω hη
  rw [← LpForm.extDerivMin_eq_extDeriv_of_hasSmallCutoffs h hμ hp',
    LpForm.mem_graph_extDerivMin_iff hμ] at h1
  obtain ⟨α, hα, h2, h3⟩ := h1
  refine ⟨α, hα, h2.congr fun k => eLpNorm_congr_ae ?_, h3.congr fun k => eLpNorm_congr_ae ?_⟩
  · filter_upwards [LpForm.coeFn_toLp hω] with x hx
    rw [hx]
  · filter_upwards [LpForm.coeFn_toLp hη] with x hx
    rw [hx]

/-- **The test forms are a core** of the exterior derivative on `L²(μ)`: the operator is the closure
of its restriction to the smooth forms with compact support. -/
theorem LpForm.hasCore_testForms_of_hasSmallCutoffs [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    (h : HasSmallCutoffs I M) (hμ : IsLocallyHaarOn I univ μ) :
    (extDeriv I F n 2 μ univ 𝕜).HasCore (testForms I F n 2 μ univ 𝕜) := by
  have h0 := isClosed_extDeriv (I := I) (F := F) (n := n) (p := 2) (𝕜 := 𝕜) hμ
  have h1 := testGraph_le_graph_extDeriv (I := I) (F := F) (n := n) (p := 2) (𝕜 := 𝕜) hμ
  have h2 := graph_extDerivMin (I := I) (F := F) (n := n) (p := 2) (𝕜 := 𝕜) hμ
  have h3 := extDerivMin_eq_extDeriv_of_hasSmallCutoffs (F := F) (n := n) (p := 2) (𝕜 := 𝕜) h hμ
    ENNReal.ofNat_ne_top
  refine hasCore_of_graph (T := extDeriv I F n 2 μ univ 𝕜) h0
    (G := testGraph I F n 2 μ univ 𝕜) h1 ?_ fun u => ?_
  · rw [h3] at h2
    exact h2.le
  · constructor
    · rintro ⟨α, hα, hu⟩
      exact ⟨(hα.mextDeriv.memLpForm hμ 2).toLp, α, hα, hu, coeFn_toLp _⟩
    · rintro ⟨v, α, hα, hu, -⟩
      exact ⟨α, hα, hu⟩

end cutoffs

section complete

variable {M : Type*} [EMetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {p : ℝ≥0∞} {μ : Measure M}

/-- **On a complete manifold the minimal and the maximal exterior derivative are equal**, on
`L^p(μ)` for `1 ≤ p < ∞`: the smooth forms with compact support are dense in the domain of the
maximal operator for the norm of the graph.

Complete means `CompleteSpace M` for the extended distance on `M`, which by
`IsRiemannianManifold I M` is the infimum of the lengths of paths for the given metric on the
tangent spaces. Completeness is needed: for the open subset `(0, 1)` of the line, which is not
complete, the two operators are different for every `p`
(`FormExamples.extDerivMin_ne_extDeriv`). -/
theorem LpForm.extDerivMin_eq_extDeriv [CompleteSpace M] [Fact (1 ≤ p)] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (hμ : IsLocallyHaarOn I univ μ) (hp : p ≠ ⊤) :
    extDerivMin I F n p μ univ 𝕜 = extDeriv I F n p μ univ 𝕜 :=
  extDerivMin_eq_extDeriv_of_hasSmallCutoffs hasSmallCutoffs_of_completeSpace hμ hp

/-- **On a complete manifold the test forms are a core** of the exterior derivative on `L²(μ)`. -/
theorem LpForm.hasCore_testForms [CompleteSpace M] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    (hμ : IsLocallyHaarOn I univ μ) :
    (extDeriv I F n 2 μ univ 𝕜).HasCore (testForms I F n 2 μ univ 𝕜) :=
  hasCore_testForms_of_hasSmallCutoffs hasSmallCutoffs_of_completeSpace hμ

end complete
