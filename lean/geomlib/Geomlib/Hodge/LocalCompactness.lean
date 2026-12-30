/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.ConeCompact
import Geomlib.Hodge.Compact
import Geomlib.Manifold.L2.Moments
import Geomlib.Manifold.Star.StarWeak
import Geomlib.Operators.WeakLimit

/-!
# Local compactness for the system `d + δ`

If the forms `u_j` are bounded in `L²` and `du_j`, `δu_j` are bounded in `L²` on compact subsets of
an open set `O`, a subsequence of the `u_j` converges in `L²` on every compact subset of `O`. The
proof uses no elliptic estimate and holds for a Riemannian metric that is only continuous, and for
every measure that is locally comparable with Haar measure: for a cut-off function `χ` with support
in a convex chart set, `w = χ u` satisfies `‖w‖² = ⟨T w, δw⟩ + ⟨T dw, w⟩`, where the cone operator
`T` of `Geomlib.Hodge.ConvexChart` is compact.

## Main definitions

* `LocBoundedFormOn`: families of forms which are bounded in `L^p` on every compact subset of `O`.

## Main statements

* `exists_isCompactOperator_coneInChart`: the cone operator in a chart is compact on `L²`.
* `LpForm.tendsto_eLpNorm_restrict_of_weaklyTendsto`: weak convergence of `u_j` and local bounds for
  `du_j` and `δu_j` give convergence in `L²` on compact sets. In degree 0, where a condition on
  `du_j` is sufficient: `LpForm.tendsto_eLpNorm_restrict_of_weaklyTendsto_zero`.
* `LpForm.exists_subseq_tendsto_eLpNorm_restrict`: the theorem on subsequences.
* `LpForm.exists_subseq_tendsto_of_tight`, `LpForm.finiteDimensional_of_tight`: convergence in `L²`
  on `M` for uniform tails; a space of harmonic forms with uniform tails has finite dimension.
* On compact manifolds: `LpForm.hasCompactEmbedding_laplaceRoot`,
  `LpForm.hasCompactEmbedding_hodgeLaplacian`; the orthonormal basis of eigenforms
  `LpForm.exists_hilbertBasis_hodgeLaplacian`, and of eigenfunctions in degree 0
  `LpForm.exists_hilbertBasis_adjointCompSelf`; `LpForm.isCompactOperator_green`. The smooth
  versions are in `Geomlib.Hodge.HodgeTheorem`.
* `LpForm.finiteDimensional_harmonic_and_isClosed_range`: the Fredholm criterion for manifolds that
  need not be compact: the estimate `‖u‖ ≤ C (‖du‖ + ‖δu‖ + ‖u‖_{L²(K)})` with `K` compact.
-/

open Set Filter MeasureTheory Module Bundle Metric
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ENNReal NNReal LinearPMap InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem eLpNorm_le_restrict_add {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : Set X}
    {f : X → ℝ} {p : ℝ≥0∞} (hK : MeasurableSet K) (hp : 1 ≤ p) :
    eLpNorm f p μ ≤ eLpNorm f p (μ.restrict K) + eLpNorm f p (μ.restrict Kᶜ) := by
  conv_lhs => rw [← indicator_self_add_compl K f]
  refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet]
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hK.compl.nullMeasurableSet]

section abstract

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]

/-- In a finite-dimensional subspace a sequence which converges weakly to zero converges to zero. -/
private theorem tendsto_zero_of_weaklyTendsto_of_mem [CompleteSpace X] {V : Submodule 𝕜 X}
    [FiniteDimensional 𝕜 V] {x : ℕ → X} (hx : ∀ j, x j ∈ V)
    (h : ∀ y, Tendsto (fun j => ⟪y, x j⟫_𝕜) atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  have h1 : IsCompactOperator V.starProjection := by
    have h2 : IsCompactOperator V.orthogonalProjectionOnto := by
      have := FiniteDimensional.proper_rclike 𝕜 V
      exact isCompactOperator_id.comp_clm V.orthogonalProjectionOnto
    exact h2.clm_comp V.subtypeL
  have h2 := h1.tendsto_of_weaklyTendsto (x₀ := 0) (x := x) fun y => by
    simpa only [inner_zero_right] using h y
  rw [map_zero] at h2
  exact h2.congr fun j => Submodule.starProjection_eq_self_iff.2 (hx j)

/-- If `x_j → x` weakly and the `T x_j` are bounded, then `T x_j → T x` weakly. -/
private theorem weaklyTendsto_of_mem_graph [CompleteSpace X] {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace 𝕜 Y] [CompleteSpace Y] {T : X →ₗ.[𝕜] Y} (hT : T.IsClosed) {x : ℕ → X}
    {y : ℕ → Y} (hxy : ∀ j, (x j, y j) ∈ T.graph) {x₀ : X} {C : ℝ} (hC : ∀ j, ‖y j‖ ≤ C)
    (h : ∀ z, Tendsto (fun j => ⟪z, x j⟫_𝕜) atTop (𝓝 ⟪z, x₀⟫_𝕜)) :
    ∃ y₀, (x₀, y₀) ∈ T.graph ∧ ∀ z, Tendsto (fun j => ⟪z, y j⟫_𝕜) atTop (𝓝 ⟪z, y₀⟫_𝕜) := by
  choose u hu hu' using fun j => (LinearPMap.mem_graph_iff T).1 (hxy j)
  obtain ⟨h1, h2⟩ := hT.exists_mem_domain_of_weaklyTendsto (u := u) (x := x₀) (C := C)
    (fun z => by simpa only [hu] using h z) fun j => by simpa only [hu'] using hC j
  exact ⟨_, T.mem_graph ⟨x₀, h1⟩, fun z => by simpa only [hu'] using h2 z⟩

/-- The same for the weak limit zero. -/
private theorem weaklyTendsto_zero_of_mem_graph [CompleteSpace X] {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y] {T : X →ₗ.[𝕜] Y}
    (hT : T.IsClosed) {x : ℕ → X} {y : ℕ → Y} (hxy : ∀ j, (x j, y j) ∈ T.graph) {C : ℝ}
    (hC : ∀ j, ‖y j‖ ≤ C) (h : ∀ z, Tendsto (fun j => ⟪z, x j⟫_𝕜) atTop (𝓝 0)) (z : Y) :
    Tendsto (fun j => ⟪z, y j⟫_𝕜) atTop (𝓝 0) := by
  obtain ⟨y₀, h1, h2⟩ := weaklyTendsto_of_mem_graph hT hxy (x₀ := 0) hC fun z => by
    simpa only [inner_zero_right] using h z
  have h3 : y₀ = 0 := LinearPMap.mem_graph_snd_inj T h1 (Submodule.zero_mem _) rfl
  simpa only [h3, inner_zero_right] using h2 z

/-- If `x_j → x` weakly and `T x_j → 0`, then `T x = 0`. -/
private theorem mem_graph_of_weaklyTendsto_of_tendsto [CompleteSpace X] {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y] {T : X →ₗ.[𝕜] Y}
    (hT : T.IsClosed) {x : ℕ → X} {y : ℕ → Y} (hxy : ∀ j, (x j, y j) ∈ T.graph) {x₀ : X}
    (h : ∀ z, Tendsto (fun j => ⟪z, x j⟫_𝕜) atTop (𝓝 ⟪z, x₀⟫_𝕜)) (hy : Tendsto y atTop (𝓝 0)) :
    (x₀, (0 : Y)) ∈ T.graph := by
  obtain ⟨C, hC⟩ := hy.norm.bddAbove_range
  obtain ⟨y₀, h1, h2⟩ := weaklyTendsto_of_mem_graph hT hxy (C := C) (fun j => hC ⟨j, rfl⟩) h
  rwa [eq_of_weaklyTendsto h2 (hy.weaklyTendsto (𝕜 := 𝕜))] at h1

/-- An operator whose values have bounded graph norm for an operator with a compact embedding is
compact. -/
private theorem isCompactOperator_of_mem_graph {A : X →ₗ.[𝕜] X} (hA : A.HasCompactEmbedding)
    {G : X →L[𝕜] X} {C : ℝ} (h : ∀ z, ∃ w, (G z, w) ∈ A.graph ∧ ‖w‖ ≤ C * ‖z‖) :
    IsCompactOperator G := by
  refine (isCompactOperator_iff_seq (𝕜 := 𝕜) (G : X →ₗ[𝕜] X)).2 fun z R hz => ?_
  choose w hw hwC using fun j => h (z j)
  choose v hv hv' using fun j => (LinearPMap.mem_graph_iff A).1 (hw j)
  dsimp only at hv hv'
  have hR : 0 ≤ R := (norm_nonneg _).trans (hz 0)
  obtain ⟨x, φ, hφ, hx⟩ := hA.exists_seq v (max (‖G‖ * R) (|C| * R))
    (fun j => by
      rw [hv]
      exact ((G.le_opNorm _).trans (by gcongr; exact hz j)).trans (le_max_left _ _))
    fun j => by
      rw [hv']
      refine ((hwC j).trans ?_).trans (le_max_right _ _)
      exact mul_le_mul (le_abs_self C) (hz j) (norm_nonneg _) (abs_nonneg C)
  simp only [hv] at hx
  exact ⟨x, φ, hφ, hx⟩

/-- The eigenvectors of `T† T`, if `T` has a compact embedding. -/
private theorem exists_hilbertBasis_adjointCompSelf [CompleteSpace X] {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y] {T : X →ₗ.[𝕜] Y}
    (hT : T.IsClosed) (hd : Dense (T.domain : Set X)) (hc : T.HasCompactEmbedding) :
    ∃ (ι : Type) (b : HilbertBasis ι 𝕜 X) (l : ι → ℝ), (∀ i, 0 ≤ l i) ∧
      (∀ i, (b i, (l i : 𝕜) • b i) ∈ T.adjointCompSelf.graph) ∧ Tendsto l cofinite atTop := by
  obtain ⟨ι, b, s, h1, h2, h3⟩ := hc.exists_isSingularBasis hT hd
  exact ⟨ι, b, fun i => s i ^ 2, fun i => sq_nonneg _, fun i => LinearPMap.mem_eigenspace_iff.1
    ((LinearPMap.isSingularBasis_iff_adjointCompSelf hd).1 h1 i),
    (tendsto_pow_atTop two_ne_zero).comp h3⟩

section complex

variable {X₀ X₂ : Type*} [NormedAddCommGroup X₀] [InnerProductSpace 𝕜 X₀] [NormedAddCommGroup X₂]
  [InnerProductSpace 𝕜 X₂] [CompleteSpace X] [CompleteSpace X₀] {A : X₀ →ₗ.[𝕜] X}
  {B : X →ₗ.[𝕜] X₂}

omit [CompleteSpace X₀] in
private theorem norm_components_le {w : WithLp 2 (X₂ × X₀)} : ‖w.fst‖ ≤ ‖w‖ ∧ ‖w.snd‖ ≤ ‖w‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 w
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖w.snd‖]) (norm_nonneg _) |>.2,
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖w.fst‖]) (norm_nonneg _) |>.2⟩

omit [CompleteSpace X] in
/-- The compact embedding for the operator `u ↦ (B u, A† u)`, by sequences. -/
private theorem hasCompactEmbedding_laplaceRoot_of_seq
    (h : ∀ (u : ℕ → X) (v : ℕ → X₂) (w : ℕ → X₀) (C : ℝ), (∀ j, (u j, v j) ∈ B.graph) →
      (∀ j, (u j, w j) ∈ A†.graph) → (∀ j, ‖u j‖ ≤ C) → (∀ j, ‖v j‖ ≤ C) → (∀ j, ‖w j‖ ≤ C) →
      ∃ (x : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun j => u (φ j)) atTop (𝓝 x)) :
    (LinearPMap.laplaceRoot A B).HasCompactEmbedding := by
  refine LinearPMap.hasCompactEmbedding_iff_seq.2 fun u C h1 h2 => ?_
  have h3 (j : ℕ) := LinearPMap.mem_graph_laplaceRoot_iff.1
    ((LinearPMap.laplaceRoot A B).mem_graph (u j))
  exact h (fun j => u j) _ _ C (fun j => (h3 j).1) (fun j => (h3 j).2) h1
    (fun j => norm_components_le.1.trans (h2 j)) fun j => norm_components_le.2.trans (h2 j)

/-- The Fredholm property for a complex `A`, `B`, by sequences. -/
private theorem finiteDimensional_and_isClosed_range_of_seq [CompleteSpace X₂]
    (hA : Dense (A.domain : Set X₀)) (hA' : A.IsClosed) (hB' : B.IsClosed)
    (hAB : ∀ x, A x ∈ B.ker)
    (h : ∀ (u : ℕ → X) (v : ℕ → X₂) (w : ℕ → X₀), (∀ j, (u j, v j) ∈ B.graph) →
      (∀ j, (u j, w j) ∈ A†.graph) → (∀ j, ‖u j‖ ≤ 1) → Tendsto v atTop (𝓝 0) →
      Tendsto w atTop (𝓝 0) →
      ∃ (x : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun j => u (φ j)) atTop (𝓝 x)) :
    FiniteDimensional 𝕜 (B.ker ⊓ A†.ker : Submodule 𝕜 X) ∧ IsClosed (range A) ∧
      IsClosed (range B) := by
  have hc := LinearPMap.isClosed_laplaceRoot hA hB'
  obtain ⟨h1, h2⟩ := LinearPMap.finiteDimensional_ker_and_isClosed_range_of_seq hc
    fun u hu hu0 => by
    have h3 (j : ℕ) := LinearPMap.mem_graph_laplaceRoot_iff.1
      ((LinearPMap.laplaceRoot A B).mem_graph (u j))
    exact h (fun j => u j) _ _ (fun j => (h3 j).1) (fun j => (h3 j).2) hu
      (squeeze_zero_norm (fun j => norm_components_le.1) (tendsto_zero_iff_norm_tendsto_zero.1 hu0))
      (squeeze_zero_norm (fun j => norm_components_le.2) (tendsto_zero_iff_norm_tendsto_zero.1 hu0))
  rw [LinearPMap.ker_laplaceRoot] at h1
  exact ⟨h1, LinearPMap.isClosed_range_of_isClosed_range_laplaceRoot' hA hA' hB' hAB h2,
    LinearPMap.isClosed_range_of_isClosed_range_laplaceRoot hA hB' hAB h2⟩

private theorem hasCompactEmbedding_hodgeLaplacian_of [CompleteSpace X₂]
    (hA : Dense (A.domain : Set X₀)) (hA' : A.IsClosed) (hB : Dense (B.domain : Set X))
    (hB' : B.IsClosed) (hAB : ∀ x, A x ∈ B.ker)
    (h : (LinearPMap.laplaceRoot A B).HasCompactEmbedding) :
    (LinearPMap.hodgeLaplacian A B).HasCompactEmbedding := by
  have h1 := LinearPMap.isClosed_laplaceRoot hA hB'
  have h2 := LinearPMap.dense_domain_laplaceRoot hAB hA hA'.isClosable hB hB'
  rw [LinearPMap.hodgeLaplacian]
  exact (LinearPMap.hasCompactEmbedding_adjointCompSelf_iff (T := LinearPMap.laplaceRoot A B) h1
    h2).2 h

private theorem exists_hilbertBasis_hodgeLaplacian_of [CompleteSpace X₂]
    (hA : Dense (A.domain : Set X₀)) (hA' : A.IsClosed) (hB : Dense (B.domain : Set X))
    (hB' : B.IsClosed) (hAB : ∀ x, A x ∈ B.ker)
    (h : (LinearPMap.laplaceRoot A B).HasCompactEmbedding) :
    ∃ (ι : Type) (b : HilbertBasis ι 𝕜 X) (l : ι → ℝ), (∀ i, 0 ≤ l i) ∧
      (∀ i, (b i, (l i : 𝕜) • b i) ∈ (LinearPMap.hodgeLaplacian A B).graph) ∧
        Tendsto l cofinite atTop :=
  exists_hilbertBasis_adjointCompSelf (LinearPMap.isClosed_laplaceRoot hA hB')
    (LinearPMap.dense_domain_laplaceRoot hAB hA hA'.isClosable hB hB') h

end complex

end abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  {μ : Measure M} {O : Set M} {e : OpenPartialHomeomorph M E} {p : ℝ≥0∞}

/-! ### The cone operator in a chart is compact -/

section compactCone

variable {ρ : Measure E} [IsProbabilityMeasure ρ] {B L : Set E} {S : ℝ≥0}

/-- **The cone operator in a chart, as a compact operator** on `L²`. The operator is that of
`exists_clm_coneInChart`; the coefficients `F` have finite dimension. -/
theorem exists_isCompactOperator_coneInChart [FiniteDimensional ℝ F] (𝕜 : Type*) [RCLike 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (n : ℕ) (hμ : IsLocallyHaarOn I O μ)
    (he : IsSmoothChart I e) (hρ : ρ ≤ S • (Measure.addHaar : Measure E)) (hBc : IsCompact B)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) (hL : IsCompact L) (hLO : L ⊆ chartSet e O)
    (hLO' : convexJoin ℝ B L ⊆ chartSet e O) :
    ∃ T : LpForm I F (n + 1) 2 μ →L[𝕜] LpForm I F n 2 μ, IsCompactOperator T ∧
      (∀ ω, ∀ᵐ x ∂μ, x ∈ e.source ∩ e ⁻¹' L → T ω x = coneInChart I e ρ ω x) ∧
      ∀ ω, ∀ᵐ x ∂μ, x ∉ e.source ∩ e ⁻¹' L → T ω x = 0 := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hL' : IsCompact (convexJoin ℝ B L) := hBc.convexJoin hL
  obtain ⟨T, h1, h2, -⟩ := exists_clm_coneInChart (F := F) (p := 2) 𝕜 n hμ he hρ hBc hB hL hLO hLO'
  refine ⟨T, ?_, h1, h2⟩
  obtain ⟨J, hJ⟩ := LpForm.exists_clm_formInChart (F := F) (n := n + 1) (p := 2) ℝ hμ he hL' hLO'
  obtain ⟨C, -, hC⟩ := hμ.exists_eLpNorm_formInChart_le (F := F) (n := n) he hL hLO 2
  have hW : MeasurableSet (e.source ∩ e ⁻¹' L) :=
    (e.isCompact_source_inter_preimage hL (hLO.trans (chartSet_subset_target e O))).measurableSet
  -- the operator in the chart
  have h3 (u : LpForm I F (n + 1) 2 μ) : formInChart I e (T u) =ᵐ[Measure.addHaar.restrict L]
      coneForm ρ (J u) := by
    have h4 := ae_coneIntegrand_congr (n := n) (isConeBound_Icc hρ L) measurableSet_Icc subset_rfl
      hL.measurableSet hL'.measurableSet hB (fun x hx y hy => segment_subset_convexJoin hy hx)
      (hJ u).symm
    have h5 : formInChart I e (T u) =ᵐ[Measure.addHaar.restrict L]
        coneForm ρ (formInChart I e u) :=
      (hμ.ae_restrict_chart_iff he hL hLO).2 ((h1 u).mono fun x hx hx' =>
      ((formInChart_apply_chart_inj he hx'.1).2 (hx hx')).trans
        (formInChart_ofChart he _ (e.map_source hx'.1)))
    exact h5.trans (h4.mono fun y hy => integral_congr_ae hy)
  have h6 (u : LpForm I F (n + 1) 2 μ) : ENNReal.ofReal ‖T u‖ ≤
      C * eLpNorm (coneForm ρ (J u)) 2 (Measure.addHaar.restrict L) := by
    have h7 : eLpNorm (fun x => formNorm (T u x)) 2 μ =
        eLpNorm (fun x => formNorm (T u x)) 2 (μ.restrict (e.source ∩ e ⁻¹' L)) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hW.nullMeasurableSet]
      refine eLpNorm_congr_ae ((h2 u).mono fun x hx => ?_)
      by_cases hx' : x ∈ e.source ∩ e ⁻¹' L
      · rw [indicator_of_mem hx']
      · rw [indicator_of_notMem hx']
        exact (congrArg formNorm (hx hx')).trans formNorm_zero
    rw [LpForm.norm_def, ENNReal.ofReal_toReal (T u).memLpForm.memLp_formNorm.eLpNorm_lt_top.ne,
      h7, ← eLpNorm_congr_ae (h3 u)]
    exact (hC _ ((T u).memLpForm.restrict _).aestronglyMeasurable).2
  refine (isCompactOperator_iff_seq (𝕜 := 𝕜) (T : LpForm I F (n + 1) 2 μ →ₗ[𝕜] LpForm I F n 2 μ)).2
    fun u R hu => ?_
  obtain ⟨u₀, φ, hφ, -, hw⟩ := exists_subseq_weaklyTendsto (𝕜 := ℝ) hu
  refine ⟨T u₀, φ, hφ, ?_⟩
  have h8 := weaklyTendsto_iff_forall_dual.1 hw
  have h9 := tendsto_eLpNorm_coneForm_of_weaklyTendsto (ω := fun j => J (u (φ j) - u₀)) hρ hBc hB
    hL hL' subset_rfl (by simp) fun Λ => by
      have h10 := (h8 (Λ ∘L J)).sub_const ((Λ ∘L J) u₀)
      rw [sub_self] at h10
      exact h10.congr fun j => (map_sub (Λ ∘L J) _ _).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h11 : Tendsto (fun j => ENNReal.ofReal ‖T (u (φ j) - u₀)‖) atTop (𝓝 0) := by
    have h12 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h9 (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h12
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h12 (fun _ => bot_le)
      fun j => h6 _
  have h13 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h11
  refine (h13.congr fun j => ?_).trans (by simp)
  rw [Function.comp_apply, ENNReal.toReal_ofReal (norm_nonneg _), map_sub]
  rfl

end compactCone

/-! ### Locally bounded families -/

variable (I) in
/-- A family of forms is **locally bounded in `L^p`** on `O`: the forms are locally in `L^p` on `O`,
and on every compact subset of `O` the norms have a bound that does not depend on the index. -/
def LocBoundedFormOn {ι : Type*} (η : ι → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (p : ℝ≥0∞)
    (μ : Measure M) (O : Set M) : Prop :=
  (∀ j, LocMemLpFormOn I (η j) p μ O) ∧ ∀ K ⊆ O, IsCompact K →
    ∃ C : ℝ≥0, ∀ j, eLpNorm (fun x => formNorm (η j x)) p (μ.restrict K) ≤ C

namespace LocBoundedFormOn

variable {ι : Type*} {η η' : ι → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

omit [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  [MeasurableSpace E] [BorelSpace E] in
/-- A part of a locally bounded family is locally bounded. -/
theorem comp {κ : Type*} (h : LocBoundedFormOn I η p μ O) (φ : κ → ι) :
    LocBoundedFormOn I (fun j => η (φ j)) p μ O :=
  ⟨fun j => h.1 (φ j), fun K hK hKc => (h.2 K hK hKc).imp fun _ hC j => hC (φ j)⟩

omit [T2Space M] [MeasurableSpace E] [BorelSpace E] in
/-- The differences of the members of a locally bounded family and of one form. -/
theorem sub_const (h : LocBoundedFormOn I η p μ O) (hp : 1 ≤ p)
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hω : LocMemLpFormOn I ω p μ O) :
    LocBoundedFormOn I (fun j x => η j x - ω x) p μ O := by
  refine ⟨fun j => (h.1 j).sub hω, fun K hK hKc => ?_⟩
  obtain ⟨C, hC⟩ := h.2 K hK hKc
  have h1 := (hω K hK hKc).memLp_formNorm
  refine ⟨C + (eLpNorm (fun x => formNorm (ω x)) p (μ.restrict K)).toNNReal, fun j => ?_⟩
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal h1.eLpNorm_lt_top.ne]
  refine le_trans ?_ ((eLpNorm_add_le hp).trans (add_le_add (hC j) le_rfl))
  refine eLpNorm_mono (((h.1 j).sub hω K hK hKc).aestronglyMeasurable.formNorm ℝ) fun x => ?_
  rw [Pi.add_apply, Real.norm_of_nonneg (formNorm_nonneg _),
    Real.norm_of_nonneg (add_nonneg (formNorm_nonneg _) (formNorm_nonneg _))]
  exact formNorm_sub_le _ _

end LocBoundedFormOn

omit [T2Space M] [MeasurableSpace E] [BorelSpace E] in
/-- A bounded family in `L^p` is locally bounded. -/
theorem LpForm.locBoundedFormOn [Fact (1 ≤ p)] {ι : Type*} {u : ι → LpForm I F n p μ} {C : ℝ}
    (hC : ∀ j, ‖u j‖ ≤ C) (O : Set M) : LocBoundedFormOn I (fun j => u j) p μ O := by
  refine ⟨fun j => (u j).memLpForm.locMemLpFormOn O, fun K _ _ => ⟨C.toNNReal, fun j => ?_⟩⟩
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  have h1 := hC j
  rw [LpForm.norm_def] at h1
  exact ENNReal.le_ofReal_iff_toReal_le (u j).memLpForm.memLp_formNorm.eLpNorm_lt_top.ne
    ((norm_nonneg _).trans (hC j)) |>.2 h1

/-! ### Forms with compact support in a convex chart set -/

variable [CompleteSpace F] {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {K : Set M}

namespace LpForm

section chart

variable [FiniteDimensional ℝ F] {D : Set E} {a : E}

omit [T2Space M] in
/-- A ball in an open set, and a measure on it, for the cone operator. -/
private theorem exists_measure_of_mem {D : Set E} (hD : IsOpen D) (ha : a ∈ D) :
    ∃ (ρ : Measure E) (B : Set E) (S : ℝ≥0), IsProbabilityMeasure ρ ∧ IsCompact B ∧ B ⊆ D ∧
      (∀ᵐ y ∂ρ, y ∈ B) ∧ ρ ≤ S • (Measure.addHaar : Measure E) := by
  have := FiniteDimensional.proper_real E
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds ha)
  obtain ⟨ρ, h1, h2, h3⟩ := exists_isProbabilityMeasure_le_smul Measure.addHaar
    (isCompact_closedBall a r) (measure_closedBall_pos Measure.addHaar a hr).ne'
  exact ⟨ρ, _, _, h1, isCompact_closedBall a r, hrD, h2, h3⟩

/-- The compact operators of a chart set in positive degree: `⟪α, φ⟫ = ⟪T₁ α, δφ⟫ + ⟪T₂ dα, φ⟫`, if
`φ` vanishes outside `K`. -/
private theorem exists_inner_eq_add (hμ : IsLocallyHaarOn I univ μ) (he : IsSmoothChart I e)
    (hDo : IsOpen D) (hc : Convex ℝ D) (hD : D ⊆ e.target) (ha : a ∈ D) (hK : IsCompact K)
    (hKD : K ⊆ e.source ∩ e ⁻¹' D) (n : ℕ) :
    ∃ (T₁ : LpForm I F (n + 1) 2 μ →L[𝕜] LpForm I F n 2 μ)
      (T₂ : LpForm I F (n + 2) 2 μ →L[𝕜] LpForm I F (n + 1) 2 μ),
      IsCompactOperator T₁ ∧ IsCompactOperator T₂ ∧
      ∀ α β φ ζ, (α, β) ∈ (extDeriv I F (n + 1) 2 μ univ 𝕜).graph →
        (φ, ζ) ∈ (codiff I F n μ univ 𝕜).graph → φ ∈ supportedIn I F (n + 1) 2 μ K 𝕜 →
          ⟪α, φ⟫_𝕜 = ⟪T₁ α, ζ⟫_𝕜 + ⟪T₂ β, φ⟫_𝕜 := by
  obtain ⟨ρ, B, S, hρ1, hBc, hBD, hB, hρ⟩ := exists_measure_of_mem hDo ha
  have hL : IsCompact (e '' K) := hK.image_of_continuousOn
    (e.continuousOn.mono fun x hx => (hKD hx).1)
  have hLD : e '' K ⊆ D := image_subset_iff.2 fun x hx => (hKD hx).2
  have hL'D : convexJoin ℝ B (e '' K) ⊆ D := convexJoin_subset hBD hLD hc
  have hDu : D ⊆ chartSet e univ := by rwa [chartSet_univ]
  obtain ⟨T₁, hT₁, h1, -⟩ := exists_isCompactOperator_coneInChart (F := F) 𝕜 n hμ he hρ hBc hB hL
    (hLD.trans hDu) (hL'D.trans hDu)
  obtain ⟨T₂, hT₂, h2, -⟩ := exists_isCompactOperator_coneInChart (F := F) 𝕜 (n + 1) hμ he hρ hBc hB
    hL (hLD.trans hDu) (hL'D.trans hDu)
  refine ⟨T₁, T₂, hT₁, hT₂, fun α β φ ζ hαβ hφζ hφ => ?_⟩
  have hU : IsOpen (e.source ∩ e ⁻¹' D) := e.isOpen_inter_preimage hDo
  have hζ := mem_supportedIn_of_mem_graph_codiff hμ hK hφζ hφ
  have h0 := (mem_graph_extDeriv_iff hμ).1 hαβ
  have h3 := (h0.mono (subset_univ _) hU).coneInChart he hc hD hBc hBD hB hρ
  have h4 := (α.memLpForm.locMemLpFormOn _).coneInChart hμ he one_le_two hc hDu hρ hBc hBD hB
  have h5 := (β.memLpForm.locMemLpFormOn _).coneInChart hμ he one_le_two hc hDu hρ hBc hBD hB
  have hφ' : φ ∈ compactlySupportedIn I F (n + 1) 2 μ (e.source ∩ e ⁻¹' D) 𝕜 := ⟨K, hK, hKD, hφ⟩
  have h6 := h3.integral_formInner_codiff hμ h4 ((α.memLpForm.locMemLpFormOn _).sub h5) hφ' hφζ
  simp only [formInner_sub_left] at h6
  rw [integral_sub (integrable_formInner_of_mem (α.memLpForm.locMemLpFormOn _) hφ')
    (integrable_formInner_of_mem h5 hφ')] at h6
  have hmem (x : M) (hx : x ∈ K) : x ∈ e.source ∩ e ⁻¹' (e '' K) :=
    ⟨(hKD hx).1, mem_image_of_mem e hx⟩
  rw [inner_def, inner_def, inner_def, ← sub_eq_iff_eq_add,
    integral_formInner_congr_left hζ ((h1 α).mono fun x hx hxK => hx (hmem x hxK)),
    integral_formInner_congr_left hφ ((h2 β).mono fun x hx hxK => hx (hmem x hxK))]
  exact h6.symm

/-- The compact operator of a chart set in degree 0: `f` is the sum of a constant and of `T df`. -/
private theorem exists_eq_const_add (hμ : IsLocallyHaarOn I univ μ) (he : IsSmoothChart I e)
    (hDo : IsOpen D) (hc : Convex ℝ D) (hD : D ⊆ e.target) (ha : a ∈ D) (hK : IsCompact K)
    (hKD : K ⊆ e.source ∩ e ⁻¹' D) :
    ∃ T : LpForm I F 1 2 μ →L[𝕜] LpForm I F 0 2 μ, IsCompactOperator T ∧
      (∀ β, T β ∈ supportedIn I F 0 2 μ K 𝕜) ∧
      ∀ α β, (α, β) ∈ (extDeriv I F 0 2 μ univ 𝕜).graph →
        ∃ c : F, ∀ᵐ x ∂μ, x ∈ K → α x = mzeroForm I (fun _ => c) x + T β x := by
  obtain ⟨ρ, B, S, hρ1, hBc, hBD, hB, hρ⟩ := exists_measure_of_mem hDo ha
  have hL : IsCompact (e '' K) := hK.image_of_continuousOn
    (e.continuousOn.mono fun x hx => (hKD hx).1)
  have hLD : e '' K ⊆ D := image_subset_iff.2 fun x hx => (hKD hx).2
  have hL'D : convexJoin ℝ B (e '' K) ⊆ D := convexJoin_subset hBD hLD hc
  have hDu : D ⊆ chartSet e univ := by rwa [chartSet_univ]
  obtain ⟨T, hT, h1, h2⟩ := exists_isCompactOperator_coneInChart (F := F) 𝕜 0 hμ he hρ hBc hB hL
    (hLD.trans hDu) (hL'D.trans hDu)
  have hKe : e.source ∩ e ⁻¹' (e '' K) = K := by
    refine Subset.antisymm ?_ fun x hx => ⟨(hKD hx).1, mem_image_of_mem e hx⟩
    rintro x ⟨hx, y, hy, hxy⟩
    rwa [← e.injOn (hKD hy).1 hx hxy]
  rw [hKe] at h1 h2
  refine ⟨T, hT, h2, fun α β hαβ => ?_⟩
  have hU : IsOpen (e.source ∩ e ⁻¹' D) := e.isOpen_inter_preimage hDo
  obtain ⟨c, h3⟩ := (((mem_graph_extDeriv_iff hμ).1 hαβ).mono (subset_univ _)
    hU).ae_eq_const_add_coneInChart hμ he hc hD hBc hBD hB hρ
  refine ⟨c, ?_⟩
  filter_upwards [h1 β, h3] with x h4 h5 hx
  rw [h4 hx, h5 (hKD hx)]

/-- A weakly convergent sequence of forms of positive degree with support in a fixed compact subset
of a convex chart set converges, if `du_j` and `δu_j` are bounded. -/
private theorem tendsto_zero_of_chart_succ (hμ : IsLocallyHaarOn I univ μ) (he : IsSmoothChart I e)
    (hDo : IsOpen D) (hc : Convex ℝ D) (hD : D ⊆ e.target) (ha : a ∈ D) (hK : IsCompact K)
    (hKD : K ⊆ e.source ∩ e ⁻¹' D) {w : ℕ → LpForm I F (n + 1) 2 μ}
    {η : ℕ → LpForm I F (n + 2) 2 μ} {ζ : ℕ → LpForm I F n 2 μ} {C : ℝ}
    (hw : ∀ y, Tendsto (fun j => ⟪y, w j⟫_𝕜) atTop (𝓝 0))
    (hwK : ∀ j, w j ∈ supportedIn I F (n + 1) 2 μ K 𝕜)
    (hη : ∀ j, (w j, η j) ∈ (extDeriv I F (n + 1) 2 μ univ 𝕜).graph) (hηC : ∀ j, ‖η j‖ ≤ C)
    (hζ : ∀ j, (w j, ζ j) ∈ (codiff I F n μ univ 𝕜).graph) (hζC : ∀ j, ‖ζ j‖ ≤ C) :
    Tendsto w atTop (𝓝 0) := by
  obtain ⟨T₁, T₂, hT₁, hT₂, h⟩ := exists_inner_eq_add (F := F) (𝕜 := 𝕜) hμ he hDo hc hD ha hK hKD n
  have hw' (y) : Tendsto (fun j => ⟪y, w j⟫_𝕜) atTop (𝓝 ⟪y, (0 : LpForm I F (n + 1) 2 μ)⟫_𝕜) := by
    simpa only [inner_zero_right] using hw y
  have h1 := hT₁.tendsto_of_weaklyTendsto hw'
  have hη' (y) : Tendsto (fun j => ⟪y, η j⟫_𝕜) atTop (𝓝 0) :=
    weaklyTendsto_zero_of_mem_graph (T := extDeriv I F (n + 1) 2 μ univ 𝕜) (isClosed_extDeriv hμ)
      hη hηC hw y
  have h2 := hT₂.tendsto_of_weaklyTendsto (x := η) (x₀ := 0) fun y => by
    simpa only [inner_zero_right] using hη' y
  rw [map_zero] at h1 h2
  obtain ⟨R, hR⟩ := exists_norm_le_of_weaklyTendsto hw'
  have h3 (j : ℕ) : ‖w j‖ ^ 2 ≤ ‖T₁ (w j)‖ * C + ‖T₂ (η j)‖ * R := by
    have h4 := congrArg norm (h _ _ _ _ (hη j) (hζ j) (hwK j))
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h4
    rw [h4]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_inner_le_norm _ _).trans (by gcongr; exact hζC j))
      ((norm_inner_le_norm _ _).trans (by gcongr; exact hR j)))
  have h4 : Tendsto (fun j => ‖w j‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => by positivity) h3 ?_
    simpa using (h1.norm.mul_const C).add (h2.norm.mul_const R)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using h4.sqrt

variable (I 𝕜) in
/-- The functions that are constant on a compact set and zero outside. -/
private noncomputable def constOn (hμ : IsLocallyHaarOn I univ μ) (hK : IsCompact K) :
    F →ₗ[𝕜] LpForm I F 0 2 μ :=
  have h (c : F) : MemLpForm I
      (fun x => K.indicator (fun _ => (1 : ℝ)) x • mzeroForm I (fun _ => c) x) 2 μ := by
    refine LocMemLpFormOn.memLpForm (O := univ) ?_ hK (subset_univ K)
      (Eventually.of_forall fun x hx => by rw [indicator_of_notMem hx, zero_smul])
    exact fun L hL hLc => (LocMemLpFormOn.const hμ c 2 L hL hLc).indicator_smul hK.measurableSet
  { toFun := fun c => (h c).toLp
    map_add' := fun c c' => by
      rw [← toLp_add, MemLpForm.toLp_eq_toLp_iff]
      refine Eventually.of_forall fun x => ?_
      rw [← smul_add]
      rfl
    map_smul' := fun r c => by
      rw [RingHom.id_apply, ← toLp_const_smul, MemLpForm.toLp_eq_toLp_iff]
      refine Eventually.of_forall fun x => ?_
      rw [smul_comm]
      rfl }

omit [CompleteSpace F] [FiniteDimensional ℝ F] in
private theorem coeFn_constOn (hμ : IsLocallyHaarOn I univ μ) (hK : IsCompact K) (c : F) :
    ∀ᵐ x ∂μ, constOn I 𝕜 hμ hK c x =
      K.indicator (fun _ => (1 : ℝ)) x • mzeroForm I (fun _ => c) x := coeFn_toLp _

/-- A weakly convergent sequence of functions with support in a fixed compact subset of a convex
chart set converges, if the derivatives are bounded. -/
private theorem tendsto_zero_of_chart_zero (hμ : IsLocallyHaarOn I univ μ) (he : IsSmoothChart I e)
    (hDo : IsOpen D) (hc : Convex ℝ D) (hD : D ⊆ e.target) (ha : a ∈ D) (hK : IsCompact K)
    (hKD : K ⊆ e.source ∩ e ⁻¹' D) {w : ℕ → LpForm I F 0 2 μ} {η : ℕ → LpForm I F 1 2 μ} {C : ℝ}
    (hw : ∀ y, Tendsto (fun j => ⟪y, w j⟫_𝕜) atTop (𝓝 0))
    (hwK : ∀ j, w j ∈ supportedIn I F 0 2 μ K 𝕜)
    (hη : ∀ j, (w j, η j) ∈ (extDeriv I F 0 2 μ univ 𝕜).graph) (hηC : ∀ j, ‖η j‖ ≤ C) :
    Tendsto w atTop (𝓝 0) := by
  have : FiniteDimensional 𝕜 F := FiniteDimensional.right ℝ 𝕜 F
  obtain ⟨T, hT, hTK, h⟩ := exists_eq_const_add (F := F) (𝕜 := 𝕜) hμ he hDo hc hD ha hK hKD
  have hη' (y) : Tendsto (fun j => ⟪y, η j⟫_𝕜) atTop (𝓝 0) :=
    weaklyTendsto_zero_of_mem_graph (T := extDeriv I F 0 2 μ univ 𝕜) (isClosed_extDeriv hμ)
      hη hηC hw y
  have h1 := hT.tendsto_of_weaklyTendsto (x := η) (x₀ := 0) fun y => by
    simpa only [inner_zero_right] using hη' y
  rw [map_zero] at h1
  -- the difference is constant on `K`
  have h2 (j : ℕ) : w j - T (η j) ∈ (constOn I 𝕜 (F := F) hμ hK).range := by
    obtain ⟨c, hc⟩ := h _ _ (hη j)
    refine ⟨c, LpForm.ext ?_⟩
    filter_upwards [hc, coeFn_constOn (𝕜 := 𝕜) hμ hK c, coeFn_sub (w j) (T (η j)),
      mem_supportedIn_iff.1 (hwK j), mem_supportedIn_iff.1 (hTK (η j))] with x h3 h4 h5 h6 h7
    rw [h4, h5]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, one_smul, h3 hx, add_sub_cancel_right]
    · rw [indicator_of_notMem hx, zero_smul, h6 hx, h7 hx, sub_zero]
  have h3 := tendsto_zero_of_weaklyTendsto_of_mem h2 fun y => by
    simpa only [inner_sub_right, inner_zero_right, sub_zero] using
      (hw y).sub (h1.weaklyTendsto (𝕜 := 𝕜) y)
  simpa using h3.add h1

end chart

/-! ### Cut-off functions -/

section cutoff

variable {χ : M → ℝ}

omit [T2Space M] [CompleteSpace F] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_toLp_le_mul {m : ℕ} {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : MemLpForm I ω 2 μ) (u : LpForm I F m 2 μ) {B : ℝ}
    (hB : ∀ x, formNorm (ω x) ≤ B * formNorm (u x)) : ‖h.toLp‖ ≤ B * ‖u‖ := by
  rcases le_or_gt 0 B with hB0 | hB0
  · rw [norm_toLp, norm_def, ← ENNReal.toReal_ofReal hB0, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      u.memLpForm.memLp_formNorm.eLpNorm_lt_top.ne) (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (h.aestronglyMeasurable.formNorm ℝ) (Eventually.of_forall fun x => ?_) 2)
    rw [Real.norm_of_nonneg (formNorm_nonneg _), Real.norm_of_nonneg (formNorm_nonneg _)]
    exact hB x
  · have h1 (x : M) : formNorm (u x) = 0 := le_antisymm
      (nonpos_of_mul_nonneg_right ((formNorm_nonneg _).trans (hB x)) hB0) (formNorm_nonneg _)
    have h2 (x : M) : formNorm (ω x) = 0 := le_antisymm
      ((hB x).trans_eq (by rw [h1, mul_zero])) (formNorm_nonneg _)
    rw [norm_toLp, norm_def]
    simp only [h1, h2]
    simp

omit [T2Space M] [CompleteSpace F] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_toLp_le_of_restrict {ω η : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : MemLpForm I ω 2 μ) {S : Set M} (hS : MeasurableSet S)
    (h1 : ∀ x ∈ S, formNorm (ω x) ≤ formNorm (η x)) (h2 : ∀ x ∉ S, ω x = 0) {C : ℝ≥0}
    (hC : eLpNorm (fun x => formNorm (η x)) 2 (μ.restrict S) ≤ C) : ‖h.toLp‖ ≤ C := by
  rw [norm_toLp]
  refine ENNReal.toReal_le_coe_of_le_coe (le_trans ?_ hC)
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
  refine eLpNorm_mono (h.aestronglyMeasurable.formNorm ℝ) fun x => ?_
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, Real.norm_of_nonneg (formNorm_nonneg _),
      Real.norm_of_nonneg (formNorm_nonneg _)]
    exact h1 x hx
  · rw [h2 x hx, formNorm_zero, norm_zero]
    exact norm_nonneg _

variable (μ F 𝕜 n) in
omit [T2Space M] [CompleteSpace F] [MeasurableSpace E] [BorelSpace E] in
/-- The multiplication by a continuous function with values in `[0, 1]`, as an operator. -/
private theorem exists_clm_smul (hχ : Continuous χ) (h01 : ∀ x, χ x ∈ Icc 0 1) :
    ∃ A : LpForm I F n 2 μ →L[𝕜] LpForm I F n 2 μ, ∀ u, ∀ᵐ x ∂μ, A u x = χ x • u x := by
  have h1 (x : M) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (h01 x).1]
    exact (h01 x).2
  have h (u : LpForm I F n 2 μ) : MemLpForm I (fun x => χ x • u x) 2 μ :=
    u.memLpForm.bdd_smul hχ.aestronglyMeasurable (Eventually.of_forall h1)
  let A₀ : LpForm I F n 2 μ →ₗ[𝕜] LpForm I F n 2 μ :=
    { toFun := fun u => (h u).toLp
      map_add' := fun u v => by
        rw [← toLp_add, MemLpForm.toLp_eq_toLp_iff]
        filter_upwards [coeFn_add u v] with x hx
        rw [hx, smul_add]
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← toLp_const_smul, MemLpForm.toLp_eq_toLp_iff]
        filter_upwards [coeFn_smul c u] with x hx
        rw [hx, smul_comm] }
  refine ⟨A₀.mkContinuous 1 fun u => norm_toLp_le_mul (h u) u fun x => ?_,
    fun u => coeFn_toLp (h u)⟩
  rw [formNorm_smul]
  exact mul_le_mul_of_nonneg_right (h1 x) (formNorm_nonneg _)

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology M] [T2Space M] in
private theorem exists_norm_mvfderiv_le (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, ∀ x, ‖mvfderiv I χ x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (hχ.mlocallyLipschitzOn isOpen_univ).exists_norm_mvfderiv_le isOpen_univ hc
    (subset_univ _)
  refine ⟨max B 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport χ
  · exact (hB x hx).trans (le_max_left _ _)
  · rw [mvfderiv_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

/-- The product with a cut-off function maps forms with a derivative that is locally in `L²` into
the domain of `d`, with bounds. -/
private theorem exists_cutoff_extDeriv (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O)
    (h01 : ∀ x, χ x ∈ Icc 0 1) {A : LpForm I F n 2 μ →L[𝕜] LpForm I F n 2 μ}
    (hA : ∀ u, ∀ᵐ x ∂μ, A u x = χ x • u x) :
    ∃ B : ℝ, ∀ (u : LpForm I F n 2 μ) (η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F)
      (C : ℝ≥0), MHasWeakExtDeriv I O u η → LocMemLpFormOn I η 2 μ O →
        eLpNorm (fun x => formNorm (η x)) 2 (μ.restrict (tsupport χ)) ≤ C →
          ∃ a, (A u, a) ∈ (extDeriv I F n 2 μ univ 𝕜).graph ∧ ‖a‖ ≤ B * ‖u‖ + C := by
  obtain ⟨B, hB⟩ := exists_norm_mvfderiv_le hχ hc
  refine ⟨B, fun u η C h hη hC => ?_⟩
  have h1 := (u.memLpForm.locMemLpFormOn O).cutoff_oneWedge hO hχ hc hs
  have h2 := hη.cutoff_smul hχ hc hs
  refine ⟨h1.toLp + h2.toLp, ?_, (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · rw [← toLp_add, mem_graph_extDeriv_iff hμ]
    exact (h.cutoff_smul hχ hs).congr_ae hμ subset_rfl ((hA u).mono fun x hx _ => hx.symm)
      ((coeFn_toLp (h1.add h2)).mono fun x hx _ => hx.symm)
  · refine norm_toLp_le_mul h1 u fun x => (formNorm_oneWedge_le ℝ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (hB x) (formNorm_nonneg _)
  · refine norm_toLp_le_of_restrict h2 hc.isCompact.measurableSet (fun x _ => ?_)
      (fun x hx => ?_) hC
    · rw [formNorm_smul, Real.norm_of_nonneg (h01 x).1]
      exact mul_le_of_le_one_left (formNorm_nonneg _) (h01 x).2
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- The product with a cut-off function maps forms with a codifferential that is locally in `L²`
into the domain of `δ`, with bounds. -/
private theorem exists_cutoff_codiff (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O)
    (h01 : ∀ x, χ x ∈ Icc 0 1) {A : LpForm I F (n + 1) 2 μ →L[𝕜] LpForm I F (n + 1) 2 μ}
    (hA : ∀ u, ∀ᵐ x ∂μ, A u x = χ x • u x) :
    ∃ B : ℝ, ∀ (u : LpForm I F (n + 1) 2 μ) (ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)
      (C : ℝ≥0), MHasWeakCodiff I O μ u ζ → LocMemLpFormOn I ζ 2 μ O →
        eLpNorm (fun x => formNorm (ζ x)) 2 (μ.restrict (tsupport χ)) ≤ C →
          ∃ a, (A u, a) ∈ (codiff I F n μ univ 𝕜).graph ∧ ‖a‖ ≤ B * ‖u‖ + C := by
  obtain ⟨B, hB⟩ := exists_norm_mvfderiv_le hχ hc
  refine ⟨B, fun u ζ C h hζ hC => ?_⟩
  have hu := u.memLpForm.locMemLpFormOn O
  have h1 := hu.cutoff_curryLeft hO hχ hc hs
  have h2 := hζ.cutoff_smul hχ hc hs
  have hAu : A u ∈ supportedIn I F (n + 1) 2 μ (tsupport χ) 𝕜 :=
    mem_supportedIn_iff.2 ((hA u).mono fun x hx hx' => by
      rw [hx, image_eq_zero_of_notMem_tsupport hx', zero_smul])
  refine ⟨h2.toLp - h1.toLp, ?_, ?_⟩
  · rw [← toLp_sub, mem_graph_codiff_iff_of_isCompact hμ hc.isCompact (subset_univ _) hAu]
    have hr {m : ℕ} {ω : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F}
        (h' : LocMemLpFormOn I ω 2 μ O) : LocMemLpFormOn I ω 2 (μ.restrict O) O := fun L hL hLc =>
      (h' L hL hLc).mono_measure (Measure.restrict_mono_measure Measure.restrict_le_self _)
    have h3 := mhasWeakCodiff_restrict_iff.1 ((mhasWeakCodiff_restrict_iff.2 h).lipschitz_smul
      (hμ.restrict hO (subset_univ O)) (hr hu) (hr hζ) (hχ.mlocallyLipschitzOn hO))
    refine (h3.of_isCompact hμ hc.isCompact hs (Eventually.of_forall fun x hx => ?_)
      (Eventually.of_forall fun x hx => ?_)).congr_ae ((hA u).mono fun x hx _ => hx.symm)
        ((coeFn_toLp (h2.sub h1)).mono fun x hx _ => hx.symm)
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, mvfderiv_eq_zero_of_notMem_tsupport hx]
      ext
      simp [oneFormSharp]
  · refine (norm_sub_le _ _).trans ((add_le_add ?_ ?_).trans_eq (add_comm (C : ℝ) _))
    · refine norm_toLp_le_of_restrict h2 hc.isCompact.measurableSet (fun x _ => ?_)
        (fun x hx => ?_) hC
      · rw [formNorm_smul, Real.norm_of_nonneg (h01 x).1]
        exact mul_le_of_le_one_left (formNorm_nonneg _) (h01 x).2
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
    · refine norm_toLp_le_mul h1 u fun x => (formNorm_curryLeft_le ℝ _ _).trans ?_
      rw [norm_oneFormSharp]
      exact mul_le_mul_of_nonneg_right (hB x) (formNorm_nonneg _)

end cutoff

/-! ### The theorem on local compactness -/

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [CompleteSpace F]
  [MeasurableSpace E] [BorelSpace E] [BorelSpace M] in
/-- Convergence in `L^p` on a compact set follows from convergence near every point. -/
private theorem tendsto_eLpNorm_of_locally {ι : Type*} {l : Filter ι} (hp : 1 ≤ p) {f : ι → M → ℝ}
    (hf : ∀ j, AEStronglyMeasurable (f j) μ) (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ V ∈ 𝓝 x, MeasurableSet V ∧
      Tendsto (fun j => eLpNorm (f j) p (μ.restrict V)) l (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) p (μ.restrict K)) l (𝓝 0) := by
  have key : ∃ V, K ⊆ V ∧ MeasurableSet V ∧
      Tendsto (fun j => eLpNorm (f j) p (μ.restrict V)) l (𝓝 0) := by
    refine hK.induction_on (p := fun S => ∃ V, S ⊆ V ∧ MeasurableSet V ∧
      Tendsto (fun j => eLpNorm (f j) p (μ.restrict V)) l (𝓝 0)) ⟨∅, subset_rfl, .empty, by
        simpa using tendsto_const_nhds⟩
      (fun S T hST ⟨V, h1, h2⟩ => ⟨V, hST.trans h1, h2⟩) ?_ fun x hx => ?_
    · rintro S T ⟨V, h1, h2, h3⟩ ⟨W, h1', h2', h3'⟩
      refine ⟨V ∪ W, union_subset_union h1 h1', h2.union h2', ?_⟩
      have h4 := h3.add h3'
      rw [add_zero] at h4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => bot_le)
        fun j => ?_
      have hV := (hf j).indicator h2
      have hW := (hf j).indicator h2'
      dsimp only
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict (h2.union h2').nullMeasurableSet,
        ← eLpNorm_indicator_eq_eLpNorm_restrict h2.nullMeasurableSet,
        ← eLpNorm_indicator_eq_eLpNorm_restrict h2'.nullMeasurableSet, ← eLpNorm_norm _ hV,
        ← eLpNorm_norm _ hW]
      refine le_trans ?_ (eLpNorm_add_le hp)
      refine eLpNorm_mono ((hf j).indicator (h2.union h2')) fun x => ?_
      rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      by_cases hx : x ∈ V
      · rw [indicator_of_mem (Or.inl hx), indicator_of_mem hx]
        exact le_add_of_nonneg_right (norm_nonneg _)
      by_cases hx' : x ∈ W
      · rw [indicator_of_mem (Or.inr hx'), indicator_of_mem hx']
        exact le_add_of_nonneg_left (norm_nonneg _)
      · rw [indicator_of_notMem (fun h => (mem_union _ _ _).1 h |>.elim hx hx'), norm_zero]
        positivity
    · obtain ⟨V, h1, h2, h3⟩ := h x hx
      exact ⟨V, mem_nhdsWithin_of_mem_nhds h1, V, subset_rfl, h2, h3⟩
  obtain ⟨V, h1, -, h2⟩ := key
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
    fun j => eLpNorm_mono_measure _ (Measure.restrict_mono h1 le_rfl)

omit [CompleteSpace F] [MeasurableSpace E] [BorelSpace E] in
/-- The reduction of the theorem on local compactness to products with cut-off functions that have
support in a convex chart set. -/
private theorem tendsto_eLpNorm_of_forall_cutoff (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {u : ℕ → LpForm I F n 2 μ}
    (h : ∀ (e : OpenPartialHomeomorph M E) (D : Set E) (a : E) (χ : M → ℝ)
      (A : LpForm I F n 2 μ →L[𝕜] LpForm I F n 2 μ), IsSmoothChart I e → IsOpen D → Convex ℝ D →
      D ⊆ e.target → a ∈ D → ContMDiff I 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ e.source ∩ e ⁻¹' D → tsupport χ ⊆ O → (∀ x, χ x ∈ Icc 0 1) →
      (∀ u, ∀ᵐ x ∂μ, A u x = χ x • u x) → Tendsto (fun j => A (u j)) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => formNorm (u j x)) 2 (μ.restrict K)) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_of_locally one_le_two
    (fun j => (u j).memLpForm.aestronglyMeasurable.formNorm ℝ) hK fun x hx => ?_
  have he := isSmoothChart_interiorChartAt (I := I) x
  have hxe := mem_interiorChartAt_source (I := I) x
  generalize interiorChartAt I x = e at he hxe
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 (isOpen_chartSet e hO) _
    (mem_chartSet_of_mem hxe (hKO hx))
  have hD : ball (e x) r ⊆ e.target := hrO.trans (chartSet_subset_target e O)
  obtain ⟨χ, hχ, hc, hs, h1, h01⟩ := (isCompact_singleton (x := x)).exists_cutoff I
    (e.isOpen_inter_preimage isOpen_ball) (singleton_subset_iff.2 ⟨hxe, mem_ball_self hr⟩)
  rw [nhdsSet_singleton] at h1
  obtain ⟨A, hA⟩ := exists_clm_smul (I := I) F n μ 𝕜 hχ.continuous h01
  have h2 := h e _ _ χ A he isOpen_ball (convex_ball _ _) hD (mem_ball_self hr) hχ hc hs
    (hs.trans (source_inter_preimage_subset hrO)) h01 hA
  have hV : MeasurableSet {y | χ y = 1} :=
    (isClosed_eq hχ.continuous continuous_const).measurableSet
  refine ⟨{y | χ y = 1}, h1, hV, ?_⟩
  have h3 := ENNReal.tendsto_ofReal h2.norm
  rw [norm_zero, ENNReal.ofReal_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
    fun j => ?_
  dsimp only
  rw [norm_def, ENNReal.ofReal_toReal (A (u j)).memLpForm.memLp_formNorm.eLpNorm_lt_top.ne]
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem hV, ae_restrict_of_ae (hA (u j))] with y hy h4
  rw [h4, show χ y = 1 from hy, one_smul]

variable [FiniteDimensional ℝ F]

/-- Local compactness for the weak limit zero, in positive degree. -/
private theorem tendsto_eLpNorm_restrict_aux (hμ : IsLocallyHaarOn I univ μ)
    (hO : IsOpen O) {u : ℕ → LpForm I F (n + 1) 2 μ}
    {η : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F}
    {ζ : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hu : ∀ y, Tendsto (fun j => ⟪y, u j⟫_𝕜) atTop (𝓝 0))
    (hη : ∀ j, MHasWeakExtDeriv I O (u j) (η j)) (hηb : LocBoundedFormOn I η 2 μ O)
    (hζ : ∀ j, MHasWeakCodiff I O μ (u j) (ζ j)) (hζb : LocBoundedFormOn I ζ 2 μ O)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    Tendsto (fun j => eLpNorm (fun x => formNorm (u j x)) 2 (μ.restrict K)) atTop (𝓝 0) := by
  have hu' (y) : Tendsto (fun j => ⟪y, u j⟫_𝕜) atTop
      (𝓝 ⟪y, (0 : LpForm I F (n + 1) 2 μ)⟫_𝕜) := by simpa only [inner_zero_right] using hu y
  obtain ⟨R, hR⟩ := exists_norm_le_of_weaklyTendsto hu'
  refine tendsto_eLpNorm_of_forall_cutoff (𝕜 := 𝕜) hO hK hKO
    fun e D a χ A he hDo hDc hD ha hχ hc hs hsO h01 hA => ?_
  obtain ⟨C₁, hC₁⟩ := hηb.2 _ hsO hc.isCompact
  obtain ⟨C₂, hC₂⟩ := hζb.2 _ hsO hc.isCompact
  obtain ⟨B₁, hB₁⟩ := exists_cutoff_extDeriv hμ hO hχ hc hsO h01 hA
  obtain ⟨B₂, hB₂⟩ := exists_cutoff_codiff hμ hO hχ hc hsO h01 hA
  choose v hv hvC using fun j => hB₁ (u j) (η j) C₁ (hη j) (hηb.1 j) (hC₁ j)
  choose w hw hwC using fun j => hB₂ (u j) (ζ j) C₂ (hζ j) (hζb.1 j) (hC₂ j)
  have hle {B C : ℝ} (j : ℕ) : B * ‖u j‖ + C ≤ |B| * R + C := by
    gcongr
    exacts [le_abs_self B, hR j]
  refine tendsto_zero_of_chart_succ (𝕜 := 𝕜) (C := max (|B₁| * R + C₁) (|B₂| * R + C₂)) hμ he
    hDo hDc hD ha hc.isCompact hs (fun y => ?_) (fun j => ?_) hv
    (fun j => ((hvC j).trans (hle j)).trans (le_max_left _ _)) hw
    fun j => ((hwC j).trans (hle j)).trans (le_max_right _ _)
  · simpa only [map_zero, inner_zero_right] using A.weaklyTendsto hu' y
  · exact mem_supportedIn_iff.2 ((hA (u j)).mono fun x hx hx' => by
      rw [hx, image_eq_zero_of_notMem_tsupport hx', zero_smul])

/-- Local compactness for the weak limit zero, in degree 0. -/
private theorem tendsto_eLpNorm_restrict_aux_zero (hμ : IsLocallyHaarOn I univ μ)
    (hO : IsOpen O) {u : ℕ → LpForm I F 0 2 μ}
    {η : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F}
    (hu : ∀ y, Tendsto (fun j => ⟪y, u j⟫_𝕜) atTop (𝓝 0))
    (hη : ∀ j, MHasWeakExtDeriv I O (u j) (η j)) (hηb : LocBoundedFormOn I η 2 μ O)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    Tendsto (fun j => eLpNorm (fun x => formNorm (u j x)) 2 (μ.restrict K)) atTop (𝓝 0) := by
  have hu' (y) : Tendsto (fun j => ⟪y, u j⟫_𝕜) atTop (𝓝 ⟪y, (0 : LpForm I F 0 2 μ)⟫_𝕜) := by
    simpa only [inner_zero_right] using hu y
  obtain ⟨R, hR⟩ := exists_norm_le_of_weaklyTendsto hu'
  refine tendsto_eLpNorm_of_forall_cutoff (𝕜 := 𝕜) hO hK hKO
    fun e D a χ A he hDo hDc hD ha hχ hc hs hsO h01 hA => ?_
  obtain ⟨C₁, hC₁⟩ := hηb.2 _ hsO hc.isCompact
  obtain ⟨B₁, hB₁⟩ := exists_cutoff_extDeriv hμ hO hχ hc hsO h01 hA
  choose v hv hvC using fun j => hB₁ (u j) (η j) C₁ (hη j) (hηb.1 j) (hC₁ j)
  refine tendsto_zero_of_chart_zero (𝕜 := 𝕜) (C := |B₁| * R + C₁) hμ he hDo hDc hD ha hc.isCompact
    hs (fun y => ?_) (fun j => ?_) hv fun j => (hvC j).trans ?_
  · simpa only [map_zero, inner_zero_right] using A.weaklyTendsto hu' y
  · exact mem_supportedIn_iff.2 ((hA (u j)).mono fun x hx hx' => by
      rw [hx, image_eq_zero_of_notMem_tsupport hx', zero_smul])
  · gcongr
    exacts [le_abs_self B₁, hR j]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [FiniteDimensional ℝ F] in
/-- Gluing of forms with a local property `P` that determines them. -/
private theorem exists_glue (hO : IsOpen O)
    {P : Set M → (∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) → Prop}
    (hu : ∀ V v w, P V v → P V w → ∀ᵐ x ∂μ, x ∈ V → v x = w x)
    (hm : ∀ V W v, P V v → IsOpen W → W ⊆ V → P W v)
    (hc : ∀ V v w, P V v → (∀ᵐ x ∂μ, x ∈ V → v x = w x) → P V w)
    (hl : ∀ v, (∀ x ∈ O, ∃ V, x ∈ V ∧ P V v) → P O v)
    (h : ∀ K ⊆ O, IsCompact K → ∃ V, IsOpen V ∧ K ⊆ V ∧ ∃ v : LpForm I F n 2 μ, P V v) :
    ∃ w, LocMemLpFormOn I w 2 μ O ∧ P O w := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K, hK, hK', hKO, hex⟩ := hO.exists_exhaustion
  choose V hV hKV v hv using fun j => h (K j) (hKO j) (hK j)
  obtain ⟨w, h1, h2⟩ := exists_locMemLpFormOn_of_compatible (p := 2) hex (v := v) fun j => by
    have hVo := (hV (j + 1)).inter (hV j)
    filter_upwards [hu _ _ _ (hm _ _ _ (hv (j + 1)) hVo inter_subset_left)
      (hm _ _ _ (hv j) hVo inter_subset_right)] with x hx hxK
    exact hx ⟨hKV _ (K.monotone j.le_succ hxK), hKV _ hxK⟩
  refine ⟨w, h1, hl w fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := hex {x} isCompact_singleton (singleton_subset_iff.2 hx)
  refine ⟨interior (K (j + 1)), hK' j (hj rfl), hc _ _ _ (hm _ _ _ (hv (j + 1)) isOpen_interior
    (interior_subset.trans (hKV _))) ((h2 (j + 1)).mono fun y hy hy' => ?_)⟩
  exact (hy (interior_subset hy')).symm

omit [FiniteDimensional ℝ F] in
/-- **The weak limit has a weak derivative**: if `u_j → u₀` weakly in `L²` and the `du_j` are
locally bounded in `L²` on `O`, then `du₀` exists on `O` and is locally in `L²`. -/
theorem exists_mhasWeakExtDeriv_of_weaklyTendsto (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    {u : ℕ → LpForm I F n 2 μ} {u₀ : LpForm I F n 2 μ}
    {η : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    (hu : ∀ y, Tendsto (fun j => ⟪y, u j⟫_𝕜) atTop (𝓝 ⟪y, u₀⟫_𝕜))
    (hη : ∀ j, MHasWeakExtDeriv I O (u j) (η j)) (hηb : LocBoundedFormOn I η 2 μ O) :
    ∃ η₀, LocMemLpFormOn I η₀ 2 μ O ∧ MHasWeakExtDeriv I O u₀ η₀ := by
  obtain ⟨R, hR⟩ := exists_norm_le_of_weaklyTendsto hu
  refine exists_glue (P := fun V v => MHasWeakExtDeriv I V u₀ v) hO
    (fun V v w h h' => h.unique_ae h' hμ) (fun V W v h hW hWV => h.mono hWV hW)
    (fun V v w h h' => h.congr_ae hμ (subset_univ _) (Eventually.of_forall fun _ _ => rfl) h')
    (fun v h => .of_locally hO h) fun K hKO hK => ?_
  obtain ⟨χ, hχ, hc, hs, h1, h01⟩ := hK.exists_cutoff I hO hKO
  obtain ⟨V, hV, hKV, h2⟩ := mem_nhdsSet_iff_exists.1 h1
  obtain ⟨A, hA⟩ := exists_clm_smul (I := I) F n μ 𝕜 hχ.continuous h01
  obtain ⟨C, hC⟩ := hηb.2 _ hs hc.isCompact
  obtain ⟨B, hB⟩ := exists_cutoff_extDeriv hμ hO hχ hc hs h01 hA
  choose v hv hvC using fun j => hB (u j) (η j) C (hη j) (hηb.1 j) (hC j)
  obtain ⟨v₀, h3, -⟩ := weaklyTendsto_of_mem_graph (T := extDeriv I F n 2 μ univ 𝕜)
    (isClosed_extDeriv hμ) hv (x₀ := A u₀) (C := |B| * R + C) (fun j => (hvC j).trans (by
      gcongr
      exacts [le_abs_self B, hR j])) (A.weaklyTendsto hu)
  refine ⟨V, hV, hKV, v₀, ?_⟩
  refine (((mem_graph_extDeriv_iff hμ).1 h3).mono (subset_univ V) hV).congr_ae hμ (subset_univ _)
    ((hA u₀).mono fun x hx hxV => ?_) (Eventually.of_forall fun _ _ => rfl)
  rw [hx, show χ x = 1 from h2 hxV, one_smul]

omit [FiniteDimensional ℝ F] in
/-- **The weak limit has a weak codifferential**: if `u_j → u₀` weakly in `L²` and the `δu_j` are
locally bounded in `L²` on `O`, then `δu₀` exists on `O` and is locally in `L²`. -/
theorem exists_mhasWeakCodiff_of_weaklyTendsto (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    {u : ℕ → LpForm I F (n + 1) 2 μ} {u₀ : LpForm I F (n + 1) 2 μ}
    {ζ : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hu : ∀ y, Tendsto (fun j => ⟪y, u j⟫_𝕜) atTop (𝓝 ⟪y, u₀⟫_𝕜))
    (hζ : ∀ j, MHasWeakCodiff I O μ (u j) (ζ j)) (hζb : LocBoundedFormOn I ζ 2 μ O) :
    ∃ ζ₀, LocMemLpFormOn I ζ₀ 2 μ O ∧ MHasWeakCodiff I O μ u₀ ζ₀ := by
  obtain ⟨R, hR⟩ := exists_norm_le_of_weaklyTendsto hu
  refine exists_glue (P := fun V v => MHasWeakCodiff I V μ u₀ v) hO (fun V v w h h' => ?_)
    (fun V W v h hW hWV => h.mono hW hWV)
    (fun V v w h h' => h.congr_ae (Eventually.of_forall fun _ _ => rfl) h')
    (fun v h => .of_locally_of_subset hμ hO (subset_univ O) h) fun K hKO hK => ?_
  · have h1 := (mhasWeakCodiff_restrict_iff.2 h).unique_ae (mhasWeakCodiff_restrict_iff.2 h')
      (hμ.restrict h.isOpen (subset_univ V))
    filter_upwards [(ae_restrict_iff' h.isOpen.measurableSet).1 h1] with x hx hxV using hx hxV hxV
  obtain ⟨χ, hχ, hc, hs, h1, h01⟩ := hK.exists_cutoff I hO hKO
  obtain ⟨V, hV, hKV, h2⟩ := mem_nhdsSet_iff_exists.1 h1
  obtain ⟨A, hA⟩ := exists_clm_smul (I := I) F (n + 1) μ 𝕜 hχ.continuous h01
  obtain ⟨C, hC⟩ := hζb.2 _ hs hc.isCompact
  obtain ⟨B, hB⟩ := exists_cutoff_codiff hμ hO hχ hc hs h01 hA
  choose v hv hvC using fun j => hB (u j) (ζ j) C (hζ j) (hζb.1 j) (hC j)
  obtain ⟨v₀, h3, -⟩ := weaklyTendsto_of_mem_graph (T := codiff I F n μ univ 𝕜)
    (isClosed_codiff hμ) hv (x₀ := A u₀) (C := |B| * R + C) (fun j => (hvC j).trans (by
      gcongr
      exacts [le_abs_self B, hR j])) (A.weaklyTendsto hu)
  refine ⟨V, hV, hKV, v₀, ?_⟩
  have hAu : A u₀ ∈ supportedIn I F (n + 1) 2 μ (tsupport χ) 𝕜 :=
    mem_supportedIn_iff.2 ((hA u₀).mono fun x hx hx' => by
      rw [hx, image_eq_zero_of_notMem_tsupport hx', zero_smul])
  refine (((mem_graph_codiff_iff_of_isCompact hμ hc.isCompact (subset_univ _) hAu).1 h3).mono hV
    (subset_univ V)).congr_ae ((hA u₀).mono fun x hx hxV => ?_)
      (Eventually.of_forall fun _ _ => rfl)
  rw [hx, show χ x = 1 from h2 hxV, one_smul]

omit [FiniteDimensional ℝ F]

variable [FiniteDimensional 𝕜 F]

/-- **Local compactness for the system `d + δ`.** Let `u_j → u₀` weakly in `L²`, and let `du_j` and
`δu_j` be locally bounded in `L²` on the open set `O`. Then `u_j → u₀` in `L²` on every compact
subset of `O`. The Riemannian metric is only continuous. -/
theorem tendsto_eLpNorm_restrict_of_weaklyTendsto (hμ : IsLocallyHaarOn I univ μ)
    (hO : IsOpen O) {u : ℕ → LpForm I F (n + 1) 2 μ} {u₀ : LpForm I F (n + 1) 2 μ}
    {η : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F}
    {ζ : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hu : ∀ y, Tendsto (fun j => ⟪y, u j⟫_𝕜) atTop (𝓝 ⟪y, u₀⟫_𝕜))
    (hη : ∀ j, MHasWeakExtDeriv I O (u j) (η j)) (hηb : LocBoundedFormOn I η 2 μ O)
    (hζ : ∀ j, MHasWeakCodiff I O μ (u j) (ζ j)) (hζb : LocBoundedFormOn I ζ 2 μ O)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    Tendsto (fun j => eLpNorm (fun x => formNorm (u j x - u₀ x)) 2 (μ.restrict K)) atTop
      (𝓝 0) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ 𝕜 F
  obtain ⟨η₀, h1, h2⟩ := exists_mhasWeakExtDeriv_of_weaklyTendsto hμ hO hu hη hηb
  obtain ⟨ζ₀, h3, h4⟩ := exists_mhasWeakCodiff_of_weaklyTendsto hμ hO hu hζ hζb
  have h5 (j : ℕ) : ∀ᵐ x ∂μ, x ∈ O → u j x - u₀ x = (u j - u₀) x :=
    (coeFn_sub (u j) u₀).mono fun x hx _ => hx.symm
  have h6 := tendsto_eLpNorm_restrict_aux (𝕜 := 𝕜) (u := fun j => u j - u₀) hμ hO (fun y => by
      simpa only [inner_sub_right, sub_self] using (hu y).sub_const ⟪y, u₀⟫_𝕜)
    (fun j => ((hη j).sub h2).congr_ae hμ (subset_univ O) (h5 j)
      (Eventually.of_forall fun _ _ => rfl)) (hηb.sub_const one_le_two h1)
    (fun j => ?_) (hζb.sub_const one_le_two h3) hK hKO
  · refine h6.congr fun j => eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (coeFn_sub (u j) u₀)] with x hx
    rw [hx]
  · exact (mhasWeakCodiff_restrict_iff.1 ((mhasWeakCodiff_restrict_iff.2 (hζ j)).sub
      (mhasWeakCodiff_restrict_iff.2 h4) (hμ.restrict hO (subset_univ O)))).congr_ae (h5 j)
        (Eventually.of_forall fun _ _ => rfl)

/-- **Local compactness in degree 0.** Let `u_j → u₀` weakly in `L²`, and let the `du_j` be locally
bounded in `L²` on `O`. Then `u_j → u₀` in `L²` on every compact subset of `O`. -/
theorem tendsto_eLpNorm_restrict_of_weaklyTendsto_zero (hμ : IsLocallyHaarOn I univ μ)
    (hO : IsOpen O) {u : ℕ → LpForm I F 0 2 μ} {u₀ : LpForm I F 0 2 μ}
    {η : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F}
    (hu : ∀ y, Tendsto (fun j => ⟪y, u j⟫_𝕜) atTop (𝓝 ⟪y, u₀⟫_𝕜))
    (hη : ∀ j, MHasWeakExtDeriv I O (u j) (η j)) (hηb : LocBoundedFormOn I η 2 μ O)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    Tendsto (fun j => eLpNorm (fun x => formNorm (u j x - u₀ x)) 2 (μ.restrict K)) atTop
      (𝓝 0) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ 𝕜 F
  obtain ⟨η₀, h1, h2⟩ := exists_mhasWeakExtDeriv_of_weaklyTendsto hμ hO hu hη hηb
  have h6 := tendsto_eLpNorm_restrict_aux_zero (𝕜 := 𝕜) (u := fun j => u j - u₀) hμ hO (fun y => by
      simpa only [inner_sub_right, sub_self] using (hu y).sub_const ⟪y, u₀⟫_𝕜)
    (fun j => ((hη j).sub h2).congr_ae hμ (subset_univ O)
      ((coeFn_sub (u j) u₀).mono fun x hx _ => hx.symm)
      (Eventually.of_forall fun _ _ => rfl)) (hηb.sub_const one_le_two h1) hK hKO
  refine h6.congr fun j => eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (coeFn_sub (u j) u₀)] with x hx
  rw [hx]

/-- **Compactness.** Let the `u_j` be bounded in `L²` and `du_j`, `δu_j` locally bounded in `L²` on
the open set `O`. Then a subsequence converges weakly in `L²`, and in the norm of `L²` on every
compact subset of `O`. The limit has a derivative and a codifferential on `O` which are locally in
`L²`. -/
theorem exists_subseq_tendsto_eLpNorm_restrict (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    {u : ℕ → LpForm I F (n + 1) 2 μ} {C : ℝ} (hC : ∀ j, ‖u j‖ ≤ C)
    {η : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F}
    {ζ : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hη : ∀ j, MHasWeakExtDeriv I O (u j) (η j)) (hηb : LocBoundedFormOn I η 2 μ O)
    (hζ : ∀ j, MHasWeakCodiff I O μ (u j) (ζ j)) (hζb : LocBoundedFormOn I ζ 2 μ O) :
    ∃ (u₀ : LpForm I F (n + 1) 2 μ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ y, Tendsto (fun j => ⟪y, u (φ j)⟫_𝕜) atTop (𝓝 ⟪y, u₀⟫_𝕜)) ∧
      (∀ K ⊆ O, IsCompact K → Tendsto (fun j => eLpNorm (fun x => formNorm (u (φ j) x - u₀ x)) 2
        (μ.restrict K)) atTop (𝓝 0)) ∧
      (∃ η₀, LocMemLpFormOn I η₀ 2 μ O ∧ MHasWeakExtDeriv I O u₀ η₀) ∧
      ∃ ζ₀, LocMemLpFormOn I ζ₀ 2 μ O ∧ MHasWeakCodiff I O μ u₀ ζ₀ := by
  obtain ⟨u₀, φ, hφ, -, hw⟩ := exists_subseq_weaklyTendsto (𝕜 := 𝕜) hC
  exact ⟨u₀, φ, hφ, hw, fun K hKO hK => tendsto_eLpNorm_restrict_of_weaklyTendsto hμ hO hw
    (fun j => hη (φ j)) (hηb.comp φ) (fun j => hζ (φ j)) (hζb.comp φ) hK hKO,
    exists_mhasWeakExtDeriv_of_weaklyTendsto hμ hO hw (fun j => hη (φ j)) (hηb.comp φ),
    exists_mhasWeakCodiff_of_weaklyTendsto hμ hO hw (fun j => hζ (φ j)) (hζb.comp φ)⟩

/-- **Compactness in degree 0**, with a condition on `du_j` only. -/
theorem exists_subseq_tendsto_eLpNorm_restrict_zero (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    {u : ℕ → LpForm I F 0 2 μ} {C : ℝ} (hC : ∀ j, ‖u j‖ ≤ C)
    {η : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F}
    (hη : ∀ j, MHasWeakExtDeriv I O (u j) (η j)) (hηb : LocBoundedFormOn I η 2 μ O) :
    ∃ (u₀ : LpForm I F 0 2 μ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ y, Tendsto (fun j => ⟪y, u (φ j)⟫_𝕜) atTop (𝓝 ⟪y, u₀⟫_𝕜)) ∧
      (∀ K ⊆ O, IsCompact K → Tendsto (fun j => eLpNorm (fun x => formNorm (u (φ j) x - u₀ x)) 2
        (μ.restrict K)) atTop (𝓝 0)) ∧
      ∃ η₀, LocMemLpFormOn I η₀ 2 μ O ∧ MHasWeakExtDeriv I O u₀ η₀ := by
  obtain ⟨u₀, φ, hφ, -, hw⟩ := exists_subseq_weaklyTendsto (𝕜 := 𝕜) hC
  exact ⟨u₀, φ, hφ, hw, fun K hKO hK => tendsto_eLpNorm_restrict_of_weaklyTendsto_zero hμ hO hw
    (fun j => hη (φ j)) (hηb.comp φ) hK hKO,
    exists_mhasWeakExtDeriv_of_weaklyTendsto hμ hO hw (fun j => hη (φ j)) (hηb.comp φ)⟩

/-! ### Uniform tails -/

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompleteSpace F] [FiniteDimensional 𝕜 F] in
/-- The norm is at most the sum of the norms over a set and over its complement. -/
theorem norm_le_restrict_add (u : LpForm I F n 2 μ) (hK : MeasurableSet K) :
    ‖u‖ ≤ (eLpNorm (fun x => formNorm (u x)) 2 (μ.restrict K)).toReal +
      (eLpNorm (fun x => formNorm (u x)) 2 (μ.restrict Kᶜ)).toReal := by
  have h (S : Set M) : eLpNorm (fun x => formNorm (u x)) 2 (μ.restrict S) ≠ ⊤ :=
    (u.memLpForm.restrict S).memLp_formNorm.eLpNorm_lt_top.ne
  rw [norm_def, ← ENNReal.toReal_add (h _) (h _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h _, h _⟩)
    (eLpNorm_le_restrict_add hK one_le_two)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional 𝕜 F] in
/-- A weakly convergent sequence converges in `L²`, if it converges in `L²` on compact sets and if
the parts of the norms outside compact sets are uniformly small. -/
theorem tendsto_of_weaklyTendsto_of_tight {u : ℕ → LpForm I F n 2 μ} {u₀ : LpForm I F n 2 μ}
    (hu : ∀ y, Tendsto (fun j => ⟪y, u j⟫_𝕜) atTop (𝓝 ⟪y, u₀⟫_𝕜))
    (hloc : ∀ K : Set M, IsCompact K → Tendsto (fun j =>
      eLpNorm (fun x => formNorm (u j x - u₀ x)) 2 (μ.restrict K)) atTop (𝓝 0))
    (ht : ∀ ε : ℝ≥0, 0 < ε → ∃ K : Set M, IsCompact K ∧
      ∀ j, eLpNorm (fun x => formNorm (u j x)) 2 (μ.restrict Kᶜ) ≤ ε) :
    Tendsto u atTop (𝓝 u₀) := by
  rw [tendsto_iff, ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.div_pos hε.ne'
    (ENNReal.ofNat_ne_top (n := 3)))
  obtain ⟨K, hK, hKu⟩ := ht δ (ENNReal.coe_pos.1 hδ)
  -- the tail of the limit
  have hle : μ.restrict Kᶜ ≤ μ := Measure.restrict_le_self
  have h1 (v : LpForm I F n 2 μ) : ENNReal.ofReal ‖ofMeasureLE 𝕜 hle v‖ =
      eLpNorm (fun x => formNorm (v x)) 2 (μ.restrict Kᶜ) := by
    rw [norm_def, ENNReal.ofReal_toReal
      (ofMeasureLE 𝕜 hle v).memLpForm.memLp_formNorm.eLpNorm_lt_top.ne]
    refine eLpNorm_congr_ae ((coeFn_ofMeasureLE 𝕜 hle v).mono fun x hx => ?_)
    dsimp only
    rw [hx]
  have h2 : eLpNorm (fun x => formNorm (u₀ x)) 2 (μ.restrict Kᶜ) ≤ δ := by
    have h3 := norm_le_of_weaklyTendsto (C := (δ : ℝ))
      ((ofMeasureLE 𝕜 hle).weaklyTendsto hu)
      (Frequently.of_forall fun j => by
        have h4 := (h1 (u j)).trans_le (hKu j)
        rwa [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal] at h4)
    rw [← h1, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
    exact h3
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hloc K hK) δ hδ] with j hj
  have hm := ((u j).memLpForm.sub u₀.memLpForm).aestronglyMeasurable.formNorm ℝ
  have h3 : eLpNorm (fun x => formNorm (u j x - u₀ x)) 2 (μ.restrict Kᶜ) ≤ δ + δ := by
    refine le_trans ?_ ((eLpNorm_add_le one_le_two).trans (add_le_add (hKu j) h2))
    refine eLpNorm_mono hm.restrict fun x => ?_
    rw [Pi.add_apply, Real.norm_of_nonneg (formNorm_nonneg _),
      Real.norm_of_nonneg (add_nonneg (formNorm_nonneg _) (formNorm_nonneg _))]
    exact formNorm_sub_le _ _
  have h4 : eLpNorm (fun x => formNorm (u j x - u₀ x)) 2 μ ≤ δ + (δ + δ) :=
    (eLpNorm_le_restrict_add hK.measurableSet one_le_two).trans (add_le_add hj h3)
  refine h4.trans ?_
  calc (δ : ℝ≥0∞) + (δ + δ) = 3 * δ := by ring
    _ ≤ 3 * (ε / 3) := by gcongr
    _ = ε := ENNReal.mul_div_cancel (by simp) (by simp)

/-- **Compactness with uniform tails**, in positive degree: if in addition to the conditions of
`LpForm.exists_subseq_tendsto_eLpNorm_restrict` on `M` the parts of the norms outside compact sets
are uniformly small, a subsequence converges in `L²`. -/
theorem exists_subseq_tendsto_of_tight (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] (hμ : IsLocallyHaarOn I univ μ)
    {u : ℕ → LpForm I F (n + 1) 2 μ} {C : ℝ} (hC : ∀ j, ‖u j‖ ≤ C)
    {η : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F}
    {ζ : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hη : ∀ j, MHasWeakExtDeriv I univ (u j) (η j)) (hηb : LocBoundedFormOn I η 2 μ univ)
    (hζ : ∀ j, MHasWeakCodiff I univ μ (u j) (ζ j)) (hζb : LocBoundedFormOn I ζ 2 μ univ)
    (ht : ∀ ε : ℝ≥0, 0 < ε → ∃ K : Set M, IsCompact K ∧
      ∀ j, eLpNorm (fun x => formNorm (u j x)) 2 (μ.restrict Kᶜ) ≤ ε) :
    ∃ (u₀ : LpForm I F (n + 1) 2 μ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j => u (φ j)) atTop (𝓝 u₀) := by
  obtain ⟨u₀, φ, hφ, hw, h1, -⟩ :=
    exists_subseq_tendsto_eLpNorm_restrict 𝕜 hμ isOpen_univ hC hη hηb hζ hζb
  exact ⟨u₀, φ, hφ, tendsto_of_weaklyTendsto_of_tight hw (fun K hK => h1 K (subset_univ K) hK)
    fun ε hε => (ht ε hε).imp fun K hK => ⟨hK.1, fun j => hK.2 (φ j)⟩⟩

/-- **Compactness with uniform tails** in degree 0. -/
theorem exists_subseq_tendsto_of_tight_zero (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] (hμ : IsLocallyHaarOn I univ μ)
    {u : ℕ → LpForm I F 0 2 μ} {C : ℝ} (hC : ∀ j, ‖u j‖ ≤ C)
    {η : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F}
    (hη : ∀ j, MHasWeakExtDeriv I univ (u j) (η j)) (hηb : LocBoundedFormOn I η 2 μ univ)
    (ht : ∀ ε : ℝ≥0, 0 < ε → ∃ K : Set M, IsCompact K ∧
      ∀ j, eLpNorm (fun x => formNorm (u j x)) 2 (μ.restrict Kᶜ) ≤ ε) :
    ∃ (u₀ : LpForm I F 0 2 μ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j => u (φ j)) atTop (𝓝 u₀) := by
  obtain ⟨u₀, φ, hφ, hw, h1, -⟩ :=
    exists_subseq_tendsto_eLpNorm_restrict_zero 𝕜 hμ isOpen_univ hC hη hηb
  exact ⟨u₀, φ, hφ, tendsto_of_weaklyTendsto_of_tight hw (fun K hK => h1 K (subset_univ K) hK)
    fun ε hε => (ht ε hε).imp fun K hK => ⟨hK.1, fun j => hK.2 (φ j)⟩⟩

omit [FiniteDimensional 𝕜 F] in
private theorem weakCodiff_of_mem_graph (hμ : IsLocallyHaarOn I univ μ)
    {u : LpForm I F (n + 1) 2 μ} {w : LpForm I F n 2 μ}
    (h : (u, w) ∈ (codiff I F n μ univ 𝕜).graph) : MHasWeakCodiff I univ μ u w := by
  obtain ⟨v, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 h
  exact mhasWeakCodiff_codiff hμ v

private theorem finiteDimensional_of_tight_zero (hμ : IsLocallyHaarOn I univ μ)
    {V : Submodule 𝕜 (LpForm I F 0 2 μ)} (hV : V ≤ (extDeriv I F 0 2 μ univ 𝕜).ker)
    (ht : ∀ ε : ℝ≥0, 0 < ε → ∃ K : Set M, IsCompact K ∧ ∀ u ∈ V, ‖u‖ ≤ 1 →
      eLpNorm (fun x => formNorm (u x)) 2 (μ.restrict Kᶜ) ≤ ε) : FiniteDimensional 𝕜 V := by
  refine Submodule.finiteDimensional_of_seq fun u hu hb => ?_
  have h1 (j : ℕ) : MHasWeakExtDeriv I univ (u j) (0 : LpForm I F 1 2 μ) :=
    (mem_graph_extDeriv_iff (𝕜 := 𝕜) hμ).1 ((LinearPMap.mem_ker_iff_mem_graph
      (T := extDeriv I F 0 2 μ univ 𝕜)).1 (hV (hu j)))
  exact exists_subseq_tendsto_of_tight_zero 𝕜 (η := fun _ x => (0 : LpForm I F 1 2 μ) x) hμ hb h1
    (locBoundedFormOn (u := fun _ => (0 : LpForm I F 1 2 μ)) (C := 0) (fun _ => norm_zero.le) univ)
    fun ε hε => (ht ε hε).imp fun K hK => ⟨hK.1, fun j => hK.2 _ (hu j) (hb j)⟩

private theorem finiteDimensional_of_tight_succ (hμ : IsLocallyHaarOn I univ μ)
    {V : Submodule 𝕜 (LpForm I F (n + 1) 2 μ)} (hV : V ≤ (extDeriv I F (n + 1) 2 μ univ 𝕜).ker)
    (hV' : V ≤ (codiff I F n μ univ 𝕜).ker)
    (ht : ∀ ε : ℝ≥0, 0 < ε → ∃ K : Set M, IsCompact K ∧ ∀ u ∈ V, ‖u‖ ≤ 1 →
      eLpNorm (fun x => formNorm (u x)) 2 (μ.restrict Kᶜ) ≤ ε) : FiniteDimensional 𝕜 V := by
  refine Submodule.finiteDimensional_of_seq fun u hu hb => ?_
  have h1 (j : ℕ) : MHasWeakExtDeriv I univ (u j) (0 : LpForm I F (n + 2) 2 μ) :=
    (mem_graph_extDeriv_iff (𝕜 := 𝕜) hμ).1 ((LinearPMap.mem_ker_iff_mem_graph
      (T := extDeriv I F (n + 1) 2 μ univ 𝕜)).1 (hV (hu j)))
  have h2 (j : ℕ) : MHasWeakCodiff I univ μ (u j) (0 : LpForm I F n 2 μ) :=
    weakCodiff_of_mem_graph (𝕜 := 𝕜) hμ ((LinearPMap.mem_ker_iff_mem_graph
      (T := codiff I F n μ univ 𝕜)).1 (hV' (hu j)))
  exact exists_subseq_tendsto_of_tight 𝕜 (η := fun _ x => (0 : LpForm I F (n + 2) 2 μ) x)
    (ζ := fun _ x => (0 : LpForm I F n 2 μ) x) hμ hb h1
    (locBoundedFormOn (u := fun _ => (0 : LpForm I F (n + 2) 2 μ)) (C := 0)
      (fun _ => norm_zero.le) univ) h2
    (locBoundedFormOn (u := fun _ => (0 : LpForm I F n 2 μ)) (C := 0) (fun _ => norm_zero.le) univ)
    fun ε hε => (ht ε hε).imp fun K hK => ⟨hK.1, fun j => hK.2 _ (hu j) (hb j)⟩

/-- **A space of harmonic forms with uniform tails has finite dimension**: for every `ε > 0` there
is a compact set outside which the forms of the unit ball have norm at most `ε`. -/
theorem finiteDimensional_of_tight (hμ : IsLocallyHaarOn I univ μ)
    {V : Submodule 𝕜 (LpForm I F n 2 μ)} (hV : V ≤ harmonic I F μ univ 𝕜 n)
    (ht : ∀ ε : ℝ≥0, 0 < ε → ∃ K : Set M, IsCompact K ∧ ∀ u ∈ V, ‖u‖ ≤ 1 →
      eLpNorm (fun x => formNorm (u x)) 2 (μ.restrict Kᶜ) ≤ ε) : FiniteDimensional 𝕜 V := by
  rcases n with _ | n
  · exact finiteDimensional_of_tight_zero hμ hV ht
  · exact finiteDimensional_of_tight_succ hμ (hV.trans inf_le_left) (hV.trans inf_le_right) ht

/-! ### Compact manifolds -/

section compact

variable [CompactSpace M]

/-- **On a compact manifold the domain of `(d, δ)` is compactly embedded in `L²`**, in positive
degree, for a Riemannian metric that is only continuous. -/
theorem hasCompactEmbedding_laplaceRoot (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    (LinearPMap.laplaceRoot (extDeriv I F n 2 μ univ 𝕜)
      (extDeriv I F (n + 1) 2 μ univ 𝕜)).HasCompactEmbedding :=
  hasCompactEmbedding_laplaceRoot_of_seq fun u v w C hv hw hu hvC hwC =>
    exists_subseq_tendsto_of_tight 𝕜 hμ hu
      (fun j => (mem_graph_extDeriv_iff (𝕜 := 𝕜) hμ).1 (hv j)) (locBoundedFormOn hvC univ)
      (fun j => weakCodiff_of_mem_graph (𝕜 := 𝕜) hμ (hw j)) (locBoundedFormOn hwC univ)
      fun ε _ => ⟨univ, isCompact_univ, fun j => by simp⟩

/-- **On a compact manifold the domain of `d` in degree 0 is compactly embedded in `L²`.** -/
theorem hasCompactEmbedding_extDeriv_zero (hμ : IsLocallyHaarOn I univ μ) :
    (extDeriv I F 0 2 μ univ 𝕜).HasCompactEmbedding :=
  LinearPMap.hasCompactEmbedding_iff_seq.2 fun u _ h1 h2 =>
    exists_subseq_tendsto_of_tight_zero 𝕜 hμ h1
      (fun j => (mem_graph_extDeriv_iff (𝕜 := 𝕜) hμ).1
        ((extDeriv I F 0 2 μ univ 𝕜).mem_graph (u j)))
      (locBoundedFormOn h2 univ) fun ε _ => ⟨univ, isCompact_univ, fun j => by simp⟩

/-- **On a compact manifold the domain of the Hodge Laplacian is compactly embedded in `L²`**, in
positive degree. In particular its resolvent is compact. -/
theorem hasCompactEmbedding_hodgeLaplacian (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    (LinearPMap.hodgeLaplacian (extDeriv I F n 2 μ univ 𝕜)
      (extDeriv I F (n + 1) 2 μ univ 𝕜)).HasCompactEmbedding :=
  hasCompactEmbedding_hodgeLaplacian_of (A := extDeriv I F n 2 μ univ 𝕜)
    (B := extDeriv I F (n + 1) 2 μ univ 𝕜) (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)
    (isClosed_extDeriv hμ) (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top) (isClosed_extDeriv hμ)
    (extDeriv_mem_ker_extDeriv hμ) (hasCompactEmbedding_laplaceRoot hμ n)

/-- The domain of the Laplace operator `δd` on functions is compactly embedded in `L²`. -/
theorem hasCompactEmbedding_adjointCompSelf (hμ : IsLocallyHaarOn I univ μ) :
    (extDeriv I F 0 2 μ univ 𝕜).adjointCompSelf.HasCompactEmbedding :=
  (LinearPMap.hasCompactEmbedding_adjointCompSelf_iff (T := extDeriv I F 0 2 μ univ 𝕜)
    (isClosed_extDeriv hμ) (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)).2
      (hasCompactEmbedding_extDeriv_zero hμ)

/-- **Orthonormal basis of eigenforms** of the Hodge Laplacian on a compact manifold, in positive
degree: the eigenvalues are not negative and tend to infinity, so that every eigenvalue has finite
multiplicity. -/
theorem exists_hilbertBasis_hodgeLaplacian (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    ∃ (ι : Type) (b : HilbertBasis ι 𝕜 (LpForm I F (n + 1) 2 μ)) (l : ι → ℝ), (∀ i, 0 ≤ l i) ∧
      (∀ i, (b i, (l i : 𝕜) • b i) ∈ (LinearPMap.hodgeLaplacian (extDeriv I F n 2 μ univ 𝕜)
        (extDeriv I F (n + 1) 2 μ univ 𝕜)).graph) ∧ Tendsto l cofinite atTop :=
  exists_hilbertBasis_hodgeLaplacian_of (A := extDeriv I F n 2 μ univ 𝕜)
    (B := extDeriv I F (n + 1) 2 μ univ 𝕜) (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)
    (isClosed_extDeriv hμ) (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top) (isClosed_extDeriv hμ)
    (extDeriv_mem_ker_extDeriv hμ) (hasCompactEmbedding_laplaceRoot hμ n)

/-- **Orthonormal basis of eigenfunctions** of the Laplace operator `δd` on a compact manifold. -/
theorem exists_hilbertBasis_adjointCompSelf (hμ : IsLocallyHaarOn I univ μ) :
    ∃ (ι : Type) (b : HilbertBasis ι 𝕜 (LpForm I F 0 2 μ)) (l : ι → ℝ), (∀ i, 0 ≤ l i) ∧
      (∀ i, (b i, (l i : 𝕜) • b i) ∈ (extDeriv I F 0 2 μ univ 𝕜).adjointCompSelf.graph) ∧
        Tendsto l cofinite atTop :=
  _root_.exists_hilbertBasis_adjointCompSelf (T := extDeriv I F 0 2 μ univ 𝕜) (isClosed_extDeriv hμ)
    (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top) (hasCompactEmbedding_extDeriv_zero hμ)

omit [FiniteDimensional 𝕜 F] [CompactSpace M] in
private theorem norm_sub_starProjection_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] (V : Submodule 𝕜 X) [V.HasOrthogonalProjection] (z : X) :
    ‖z - V.starProjection z‖ ≤ 1 * ‖z‖ := by
  rw [one_mul, ← Submodule.starProjection_orthogonal_val]
  exact Vᗮ.norm_starProjection_apply_le z

/-- **The Green operator of a compact manifold is compact**, in every degree. -/
theorem isCompactOperator_green (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    IsCompactOperator (green I F μ 𝕜 hμ n) := by
  have := hasOrthogonalProjection_harmonic (F := F) (𝕜 := 𝕜) hμ n
  rcases n with _ | n
  · exact isCompactOperator_of_mem_graph (hasCompactEmbedding_adjointCompSelf hμ) fun z =>
      ⟨_, green_mem_graph_adjointCompSelf hμ z, norm_sub_starProjection_le _ z⟩
  · exact isCompactOperator_of_mem_graph (hasCompactEmbedding_hodgeLaplacian hμ n) fun z =>
      ⟨_, green_mem_graph_hodgeLaplacian hμ z, norm_sub_starProjection_le _ z⟩

end compact

/-! ### The Fredholm criterion -/

/-- **The Fredholm criterion in positive degree.** Let `K` be compact and
`‖u‖ ≤ C (‖du‖ + ‖δu‖ + ‖u‖_{L²(K)})` for all `u` in the domains of `d` and `δ`. Then the space of
harmonic forms has finite dimension, and the ranges of the derivatives in this degree and in the
degree before are closed. -/
theorem finiteDimensional_harmonic_and_isClosed_range (hμ : IsLocallyHaarOn I univ μ)
    (hK : IsCompact K) {C : ℝ}
    (h : ∀ u v w, (u, v) ∈ (extDeriv I F (n + 1) 2 μ univ 𝕜).graph →
      (u, w) ∈ (codiff I F n μ univ 𝕜).graph → ‖u‖ ≤ C * (‖v‖ + ‖w‖ +
        (eLpNorm (fun x => formNorm (u x)) 2 (μ.restrict K)).toReal)) :
    FiniteDimensional 𝕜 (harmonic I F μ univ 𝕜 (n + 1)) ∧
      IsClosed (range (extDeriv I F n 2 μ univ 𝕜)) ∧
      IsClosed (range (extDeriv I F (n + 1) 2 μ univ 𝕜)) := by
  refine finiteDimensional_and_isClosed_range_of_seq
    (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top) (isClosed_extDeriv hμ) (isClosed_extDeriv hμ)
    (extDeriv_mem_ker_extDeriv hμ) fun u v w hv hw hu hv0 hw0 => ?_
  obtain ⟨C₁, hC₁⟩ := hv0.norm.bddAbove_range
  obtain ⟨C₂, hC₂⟩ := hw0.norm.bddAbove_range
  obtain ⟨u₀, φ, hφ, hφw, hloc, -⟩ := exists_subseq_tendsto_eLpNorm_restrict 𝕜 hμ isOpen_univ hu
    (fun j => (mem_graph_extDeriv_iff (𝕜 := 𝕜) hμ).1 (hv j))
    (locBoundedFormOn (fun j => hC₁ ⟨j, rfl⟩) univ)
    (fun j => weakCodiff_of_mem_graph (𝕜 := 𝕜) hμ (hw j))
    (locBoundedFormOn (fun j => hC₂ ⟨j, rfl⟩) univ)
  refine ⟨u₀, φ, hφ, ?_⟩
  have hv1 := hv0.comp hφ.tendsto_atTop
  have hw1 := hw0.comp hφ.tendsto_atTop
  -- the weak limit is harmonic
  have h1 := mem_graph_of_weaklyTendsto_of_tendsto (T := extDeriv I F (n + 1) 2 μ univ 𝕜)
    (isClosed_extDeriv hμ) (fun j => hv (φ j)) hφw hv1
  have h2 := mem_graph_of_weaklyTendsto_of_tendsto (T := codiff I F n μ univ 𝕜)
    (isClosed_codiff hμ) (fun j => hw (φ j)) hφw hw1
  have h3 (j : ℕ) : ‖u (φ j) - u₀‖ ≤ C * (‖v (φ j)‖ + ‖w (φ j)‖ +
      (eLpNorm (fun x => formNorm (u (φ j) x - u₀ x)) 2 (μ.restrict K)).toReal) := by
    have h4 := h _ _ _ (Submodule.sub_mem _ (hv (φ j)) h1) (Submodule.sub_mem _ (hw (φ j)) h2)
    dsimp only at h4
    rw [sub_zero, sub_zero] at h4
    refine h4.trans_eq ?_
    congr 3
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (coeFn_sub (u (φ j)) u₀)] with x hx
    exact congrArg formNorm hx
  have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hloc K (subset_univ K) hK)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) h3 ?_
  simpa using ((hv1.norm.add hw1.norm).add h4).const_mul C

/-- **The Fredholm criterion in degree 0.** Let `K` be compact and
`‖u‖ ≤ C (‖du‖ + ‖u‖_{L²(K)})` for all `u` in the domain of `d`. Then the space of harmonic
functions has finite dimension, and the range of the derivative is closed. -/
theorem finiteDimensional_harmonic_and_isClosed_range_zero (hμ : IsLocallyHaarOn I univ μ)
    (hK : IsCompact K) {C : ℝ}
    (h : ∀ u v, (u, v) ∈ (extDeriv I F 0 2 μ univ 𝕜).graph → ‖u‖ ≤ C * (‖v‖ +
        (eLpNorm (fun x => formNorm (u x)) 2 (μ.restrict K)).toReal)) :
    FiniteDimensional 𝕜 (harmonic I F μ univ 𝕜 0) ∧
      IsClosed (range (extDeriv I F 0 2 μ univ 𝕜)) := by
  refine LinearPMap.finiteDimensional_ker_and_isClosed_range_of_seq
    (T := extDeriv I F 0 2 μ univ 𝕜) (isClosed_extDeriv hμ) fun u hu hv0 => ?_
  have hv (j : ℕ) := (extDeriv I F 0 2 μ univ 𝕜).mem_graph (u j)
  obtain ⟨C₁, hC₁⟩ := hv0.norm.bddAbove_range
  obtain ⟨u₀, φ, hφ, hφw, hloc, -⟩ := exists_subseq_tendsto_eLpNorm_restrict_zero 𝕜 hμ isOpen_univ
    hu (fun j => (mem_graph_extDeriv_iff (𝕜 := 𝕜) hμ).1 (hv j))
    (locBoundedFormOn (fun j => hC₁ ⟨j, rfl⟩) univ)
  refine ⟨u₀, φ, hφ, ?_⟩
  have hv1 := hv0.comp hφ.tendsto_atTop
  have h1 := mem_graph_of_weaklyTendsto_of_tendsto (T := extDeriv I F 0 2 μ univ 𝕜)
    (isClosed_extDeriv hμ) (fun j => hv (φ j)) hφw hv1
  have h3 (j : ℕ) : ‖(u (φ j) : LpForm I F 0 2 μ) - u₀‖ ≤
      C * (‖extDeriv I F 0 2 μ univ 𝕜 (u (φ j))‖ + (eLpNorm (fun x =>
        formNorm ((u (φ j) : LpForm I F 0 2 μ) x - u₀ x)) 2 (μ.restrict K)).toReal) := by
    have h4 := h _ _ (Submodule.sub_mem _ (hv (φ j)) h1)
    dsimp only at h4
    rw [sub_zero] at h4
    refine h4.trans_eq ?_
    congr 3
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (coeFn_sub (u (φ j) : LpForm I F 0 2 μ) u₀)] with x hx
    exact congrArg formNorm hx
  have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hloc K (subset_univ K) hK)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) h3 ?_
  simpa using (hv1.norm.add h4).const_mul C

end LpForm
