/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.Dense
import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# The exterior derivative as an operator on `L^p`

Let `O` be an open subset of `M` and `μ` a measure on `M` that is locally comparable with Haar
measure on `O`. There are two closed operators from forms of degree `n` to forms of degree `n + 1`
in `L^p(μ)`, `1 ≤ p < ∞`, for the exterior derivative.

* The **maximal** operator `LpForm.extDeriv I F n p μ O 𝕜`: its domain consists of all forms in
  `L^p` which have a weak exterior derivative on `O` in `L^p`.
* The **minimal** operator `LpForm.extDerivMin I F n p μ O 𝕜`: the closure of the exterior
  derivative on test forms, that is, on smooth forms with compact support in `O`.

They are different in general: see `FormExamples.extDerivMin_ne_extDeriv` for an interval.

## Main statements

* `LpForm.mem_graph_extDeriv_iff`: the graph of the maximal operator.
* `LpForm.isClosed_extDeriv`, `LpForm.dense_domain_extDeriv`, `LpForm.extDeriv_mem_ker_extDeriv`.
* `LpForm.graph_extDerivMin`, `LpForm.isClosed_extDerivMin`, `LpForm.dense_domain_extDerivMin`,
  `LpForm.extDerivMin_le_extDeriv`, `LpForm.extDerivMin_mem_ker_extDerivMin`.
* `LpForm.smul_mem_graph_extDeriv`: the product rule.
* `LpForm.ofMeasureLE_mem_graph_extDeriv`, `LpForm.existsUnique_forall_ae_eq`,
  `LpForm.mhasWeakExtDeriv_of_forall`: restriction to open subsets and gluing.

## References

* J. Brüning, M. Lesch, *Hilbert complexes*, J. Funct. Anal. 108 (1992), 88-132.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The kernel of a partially defined linear map, by the graph. -/
private theorem mem_ker_of_mem_graph {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {T : V →ₗ.[R] W} {x : V} (h : (x, (0 : W)) ∈ T.graph) :
    x ∈ T.ker := by
  obtain ⟨y, rfl, h2⟩ := (LinearPMap.mem_graph_iff _).1 h
  exact LinearPMap.mem_ker_iff.2 ⟨y, rfl, h2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure M} {O U : Set M}

namespace LpForm

/-- **The weak exterior derivative is closed in `L^p`.** -/
theorem mhasWeakExtDeriv_of_tendsto [CompleteSpace F] {ι : Type*} {l : Filter ι} [l.NeBot]
    (hμ : IsLocallyHaarOn I O μ) (hO : IsOpen U) (hU : U ⊆ O)
    {u : ι → LpForm I F n p μ} {u₀ : LpForm I F n p μ}
    {v : ι → LpForm I F (n + 1) p μ} {v₀ : LpForm I F (n + 1) p μ}
    (h : ∀ i, MHasWeakExtDeriv I U (u i) (v i)) (hu : Tendsto u l (𝓝 u₀))
    (hv : Tendsto v l (𝓝 v₀)) : MHasWeakExtDeriv I U u₀ v₀ :=
  .of_tendsto_eLpNorm Fact.out h fun x hx =>
    ⟨interiorChartAt I x, isSmoothChart_interiorChartAt x, mem_interiorChartAt_source x, U,
      subset_rfl, hO, hx, fun _ hK hKc =>
        ⟨tendsto_eLpNorm_formInChart_sub hu hμ (isSmoothChart_interiorChartAt x) hKc
          (hK.trans (chartSet_mono _ hU)),
        tendsto_eLpNorm_formInChart_sub hv hμ (isSmoothChart_interiorChartAt x) hKc
          (hK.trans (chartSet_mono _ hU))⟩⟩

section operator

variable (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-! ### The maximal operator -/

variable (I F n p μ O) in
/-- The graph of the weak exterior derivative on `O`: the pairs of elements of `LpForm` which are
represented by forms `ω`, `η` with `dω = η` in the weak sense on the interior of `O`. In all
theorems `O` is open. -/
def weakGraph : Submodule 𝕜 (LpForm I F n p μ × LpForm I F (n + 1) p μ) where
  carrier := {w | ∃ ω η, (∀ᵐ x ∂μ, w.1 x = ω x) ∧ (∀ᵐ x ∂μ, w.2 x = η x) ∧
    MHasWeakExtDeriv I (interior O) ω η}
  add_mem' := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ ⟨ω, η, h1, h2, h3⟩ ⟨ω', η', h1', h2', h3'⟩
    refine ⟨_, _, ?_, ?_, h3.add h3'⟩
    · filter_upwards [coeFn_add u u', h1, h1'] with x hx h4 h5
      exact hx.trans (congrArg₂ _ h4 h5)
    · filter_upwards [coeFn_add v v', h2, h2'] with x hx h4 h5
      exact hx.trans (congrArg₂ _ h4 h5)
  zero_mem' := ⟨_, _, coeFn_zero, coeFn_zero, .zero isOpen_interior⟩
  smul_mem' := by
    rintro c ⟨u, v⟩ ⟨ω, η, h1, h2, h3⟩
    refine ⟨_, _, ?_, ?_, h3.const_smul c⟩
    · filter_upwards [coeFn_smul c u, h1] with x hx h4
      exact hx.trans (congrArg _ h4)
    · filter_upwards [coeFn_smul c v, h2] with x hx h4
      exact hx.trans (congrArg _ h4)

variable (I F n p μ O) in
/-- **The exterior derivative on `L^p(μ)`, maximal operator.** Its domain consists of the forms in
`L^p(μ)` which have a weak exterior derivative on the open set `O` that is again in `L^p(μ)`.

The operator has this meaning if `μ` is locally comparable with Haar measure on `O`
(`IsLocallyHaarOn I O μ`, assumed in all theorems): then the weak derivative is determined almost
everywhere, and `mem_graph_extDeriv_iff` describes the graph. For other measures the graph of the
weak derivative need not be the graph of a function, and the definition gives a value without
meaning. -/
noncomputable def extDeriv : LpForm I F n p μ →ₗ.[𝕜] LpForm I F (n + 1) p μ :=
  (weakGraph I F n p μ O 𝕜).toLinearPMap

variable {𝕜}

theorem mem_weakGraph_iff (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F n p μ}
    {v : LpForm I F (n + 1) p μ} : (u, v) ∈ weakGraph I F n p μ O 𝕜 ↔ MHasWeakExtDeriv I O u v := by
  constructor
  · rintro ⟨ω, η, h1, h2, h3⟩
    rw [hμ.isOpen.interior_eq] at h3
    exact h3.congr_ae hμ subset_rfl (h1.mono fun x hx _ => hx.symm) (h2.mono fun x hx _ => hx.symm)
  · intro h
    refine ⟨u, v, Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ => rfl, ?_⟩
    rwa [hμ.isOpen.interior_eq]

variable [CompleteSpace F]

/-- The weak exterior derivative is determined almost everywhere, as an element of `LpForm`. -/
theorem eq_of_mhasWeakExtDeriv (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F n p μ}
    {v v' : LpForm I F (n + 1) p μ} (h : MHasWeakExtDeriv I O u v)
    (h' : MHasWeakExtDeriv I O u v') : v = v' := LpForm.ext <| by
  filter_upwards [h.unique_ae h' hμ, ae_iff.2 hμ.measure_compl] with x hx hxO using hx hxO

theorem graph_extDeriv (hμ : IsLocallyHaarOn I O μ) :
    (extDeriv I F n p μ O 𝕜).graph = weakGraph I F n p μ O 𝕜 := by
  refine Submodule.toLinearPMap_graph_eq _ ?_
  rintro ⟨u, v⟩ h (rfl : u = 0)
  refine eq_of_mhasWeakExtDeriv hμ ((mem_weakGraph_iff (𝕜 := 𝕜) hμ).1 h)
    ((mem_weakGraph_iff (𝕜 := 𝕜) hμ).1 (Submodule.zero_mem _))

/-- **The graph of the exterior derivative.** The pair `(u, v)` is in the graph if and only if `v`
is the weak exterior derivative of `u` on `O`. -/
theorem mem_graph_extDeriv_iff (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F n p μ}
    {v : LpForm I F (n + 1) p μ} :
    (u, v) ∈ (extDeriv I F n p μ O 𝕜).graph ↔ MHasWeakExtDeriv I O u v := by
  rw [graph_extDeriv hμ, mem_weakGraph_iff hμ]

/-- The domain of the exterior derivative. -/
theorem mem_domain_extDeriv_iff (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F n p μ} :
    u ∈ (extDeriv I F n p μ O 𝕜).domain ↔
      ∃ v : LpForm I F (n + 1) p μ, MHasWeakExtDeriv I O u v := by
  simp only [LinearPMap.mem_domain_iff, mem_graph_extDeriv_iff hμ]

theorem mhasWeakExtDeriv_extDeriv (hμ : IsLocallyHaarOn I O μ)
    (u : (extDeriv I F n p μ O 𝕜).domain) :
    MHasWeakExtDeriv I O (u : LpForm I F n p μ) (extDeriv I F n p μ O 𝕜 u) :=
  (mem_graph_extDeriv_iff hμ).1 ((extDeriv I F n p μ O 𝕜).mem_graph u)

theorem extDeriv_eq_iff (hμ : IsLocallyHaarOn I O μ) {u : (extDeriv I F n p μ O 𝕜).domain}
    {v : LpForm I F (n + 1) p μ} :
    extDeriv I F n p μ O 𝕜 u = v ↔ MHasWeakExtDeriv I O (u : LpForm I F n p μ) v :=
  ⟨fun h => h ▸ mhasWeakExtDeriv_extDeriv hμ u,
    fun h => eq_of_mhasWeakExtDeriv hμ (mhasWeakExtDeriv_extDeriv hμ u) h⟩

/-- The classes of two forms in `L^p` with `dω = η` weakly. -/
theorem toLp_mem_graph_extDeriv (hμ : IsLocallyHaarOn I O μ)
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv I O ω η)
    (hω : MemLpForm I ω p μ) (hη : MemLpForm I η p μ) :
    (hω.toLp, hη.toLp) ∈ (extDeriv I F n p μ O 𝕜).graph := by
  rw [mem_graph_extDeriv_iff hμ]
  exact h.congr_ae hμ subset_rfl ((coeFn_toLp hω).mono fun x hx _ => hx.symm)
    ((coeFn_toLp hη).mono fun x hx _ => hx.symm)

/-- **The maximal operator is closed.** -/
theorem isClosed_extDeriv (hμ : IsLocallyHaarOn I O μ) : (extDeriv I F n p μ O 𝕜).IsClosed := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.1 hw
  exact (mem_graph_extDeriv_iff hμ).2 (mhasWeakExtDeriv_of_tendsto hμ hμ.isOpen subset_rfl
    (fun k => (mem_graph_extDeriv_iff hμ).1 (hz k)) ((continuous_fst.tendsto _).comp hlim)
      ((continuous_snd.tendsto _).comp hlim))

/-- **`d ∘ d = 0`** for the maximal operator: `d u` is in the domain, and `d (d u) = 0`. -/
theorem extDeriv_mem_ker_extDeriv (hμ : IsLocallyHaarOn I O μ)
    (u : (extDeriv I F n p μ O 𝕜).domain) :
    extDeriv I F n p μ O 𝕜 u ∈ (extDeriv I F (n + 1) p μ O 𝕜).ker := by
  refine mem_ker_of_mem_graph ((mem_graph_extDeriv_iff hμ).2 ?_)
  exact (mhasWeakExtDeriv_extDeriv hμ u).weak_dd.congr_ae hμ subset_rfl
    (Eventually.of_forall fun _ _ => rfl) (coeFn_zero.mono fun x hx _ => hx.symm)

/-! ### The minimal operator -/

variable (I F n p μ O 𝕜) in
omit [CompleteSpace F] in
/-- The graph of the exterior derivative on test forms with support in `O`. -/
def testGraph : Submodule 𝕜 (LpForm I F n p μ × LpForm I F (n + 1) p μ) where
  carrier := {w | ∃ α, IsTestForm I O α ∧ (∀ᵐ x ∂μ, w.1 x = α x) ∧
    ∀ᵐ x ∂μ, w.2 x = mextDeriv I α x}
  add_mem' := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ ⟨α, hα, h1, h2⟩ ⟨β, hβ, h1', h2'⟩
    refine ⟨_, hα.add hβ, ?_, ?_⟩
    · filter_upwards [coeFn_add u u', h1, h1'] with x hx h3 h4
      exact hx.trans (congrArg₂ _ h3 h4)
    · filter_upwards [coeFn_add v v', h2, h2'] with x hx h3 h4
      rw [mextDeriv_add (hα.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp) trivial)
        (hβ.contMDiffFormOn.mdifferentiableFormAt isOpen_univ (by simp) trivial)]
      exact hx.trans (congrArg₂ _ h3 h4)
  zero_mem' := ⟨_, .zero, coeFn_zero, coeFn_zero.mono fun x hx => hx.trans mextDeriv_zero.symm⟩
  smul_mem' := by
    rintro c ⟨u, v⟩ ⟨α, hα, h1, h2⟩
    refine ⟨_, hα.const_smul c, ?_, ?_⟩
    · filter_upwards [coeFn_smul c u, h1] with x hx h3
      exact hx.trans (congrArg _ h3)
    · filter_upwards [coeFn_smul c v, h2] with x hx h3
      rw [mextDeriv_const_smul]
      exact hx.trans (congrArg _ h3)

variable (I F n p μ O 𝕜) in
omit [CompleteSpace F] in
/-- **The exterior derivative on `L^p(μ)`, minimal operator**: the closure of the exterior
derivative on the smooth forms with compact support in the open set `O`. As for `extDeriv`, this is
its meaning if `IsLocallyHaarOn I O μ` holds (`graph_extDerivMin`); for other measures the closure
need not be the graph of a function. -/
noncomputable def extDerivMin : LpForm I F n p μ →ₗ.[𝕜] LpForm I F (n + 1) p μ :=
  (testGraph I F n p μ O 𝕜).topologicalClosure.toLinearPMap

theorem testGraph_le_graph_extDeriv (hμ : IsLocallyHaarOn I O μ) :
    testGraph I F n p μ O 𝕜 ≤ (extDeriv I F n p μ O 𝕜).graph := by
  rintro ⟨u, v⟩ ⟨α, hα, h1, h2⟩
  rw [mem_graph_extDeriv_iff hμ]
  exact ((MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ
    (hα.contMDiffFormOn.of_le (by simp))).mono (subset_univ O) hμ.isOpen).congr_ae hμ subset_rfl
      (h1.mono fun x hx _ => hx.symm) (h2.mono fun x hx _ => hx.symm)

/-- The graph of the minimal operator is the closure of the graph on test forms. -/
theorem graph_extDerivMin (hμ : IsLocallyHaarOn I O μ) :
    (extDerivMin I F n p μ O 𝕜).graph = (testGraph I F n p μ O 𝕜).topologicalClosure := by
  refine Submodule.toLinearPMap_graph_eq _ fun w hw h0 => ?_
  exact LinearPMap.graph_fst_eq_zero_snd (extDeriv I F n p μ O 𝕜)
    (Submodule.topologicalClosure_minimal _ (testGraph_le_graph_extDeriv hμ)
      (isClosed_extDeriv hμ) hw) h0

/-- **The minimal operator is a restriction of the maximal operator.** -/
theorem extDerivMin_le_extDeriv (hμ : IsLocallyHaarOn I O μ) :
    extDerivMin I F n p μ O 𝕜 ≤ extDeriv I F n p μ O 𝕜 := by
  refine LinearPMap.le_of_le_graph ?_
  rw [graph_extDerivMin hμ]
  exact Submodule.topologicalClosure_minimal _ (testGraph_le_graph_extDeriv hμ)
    (isClosed_extDeriv hμ)

/-- **The minimal operator is closed.** -/
theorem isClosed_extDerivMin (hμ : IsLocallyHaarOn I O μ) :
    (extDerivMin I F n p μ O 𝕜).IsClosed := by
  rw [LinearPMap.IsClosed, graph_extDerivMin hμ]
  exact Submodule.isClosed_topologicalClosure _

omit [CompleteSpace F] in
theorem toLp_mem_testGraph (hμ : IsLocallyHaarOn I O μ)
    {α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hα : IsTestForm I O α) :
    ((hα.memLpForm hμ p).toLp, (hα.mextDeriv.memLpForm hμ p).toLp) ∈ testGraph I F n p μ O 𝕜 :=
  ⟨α, hα, coeFn_toLp _, coeFn_toLp _⟩

/-- **The graph of the minimal operator, by sequences of test forms.** -/
theorem mem_graph_extDerivMin_iff (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F n p μ}
    {v : LpForm I F (n + 1) p μ} : (u, v) ∈ (extDerivMin I F n p μ O 𝕜).graph ↔
      ∃ α : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, (∀ k, IsTestForm I O (α k)) ∧
        Tendsto (fun k => eLpNorm (fun x => formNorm (α k x - u x)) p μ) atTop (𝓝 0) ∧
        Tendsto (fun k => eLpNorm (fun x => formNorm (mextDeriv I (α k) x - v x)) p μ)
          atTop (𝓝 0) := by
  rw [graph_extDerivMin hμ, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  constructor
  · intro h
    obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.1 h
    choose α hα h1 h2 using hz
    refine ⟨α, hα, ?_, ?_⟩
    · refine (tendsto_iff.1 ((continuous_fst.tendsto _).comp hlim)).congr fun k => ?_
      refine eLpNorm_congr_ae ((h1 k).mono fun x hx => ?_)
      exact congrArg (fun a => formNorm (a - u x)) hx
    · refine (tendsto_iff.1 ((continuous_snd.tendsto _).comp hlim)).congr fun k => ?_
      refine eLpNorm_congr_ae ((h2 k).mono fun x hx => ?_)
      exact congrArg (fun a => formNorm (a - v x)) hx
  · rintro ⟨α, hα, h1, h2⟩
    refine mem_closure_of_tendsto (b := atTop) (f := fun k =>
      (((hα k).memLpForm hμ p).toLp, ((hα k).mextDeriv.memLpForm hμ p).toLp)) ?_
      (Eventually.of_forall fun k => toLp_mem_testGraph hμ (hα k))
    refine Tendsto.prodMk_nhds ?_ ?_
    · rw [← toLp_coeFn u, tendsto_toLp_iff]
      exact h1
    · rw [← toLp_coeFn v, tendsto_toLp_iff]
      exact h2

/-- **The minimal operator is densely defined.** -/
theorem dense_domain_extDerivMin [T2Space M] (hμ : IsLocallyHaarOn I O μ) (hp : p ≠ ⊤) :
    Dense ((extDerivMin I F n p μ O 𝕜).domain : Set (LpForm I F n p μ)) := by
  refine (dense_testForms ℝ hμ hp).mono ?_
  rintro u ⟨α, hα, h⟩
  have h1 : u = (hα.memLpForm hμ p).toLp := ((toLp_eq_iff _).2 (h.mono fun x hx => hx.symm)).symm
  rw [h1]
  refine LinearPMap.mem_domain_of_mem_graph (y := (hα.mextDeriv.memLpForm hμ p).toLp) ?_
  rw [graph_extDerivMin hμ]
  exact Submodule.le_topologicalClosure _ (toLp_mem_testGraph hμ hα)

/-- **The maximal operator is densely defined.** -/
theorem dense_domain_extDeriv [T2Space M] (hμ : IsLocallyHaarOn I O μ) (hp : p ≠ ⊤) :
    Dense ((extDeriv I F n p μ O 𝕜).domain : Set (LpForm I F n p μ)) :=
  (dense_domain_extDerivMin (𝕜 := 𝕜) hμ hp).mono (extDerivMin_le_extDeriv hμ).1

/-- **`d ∘ d = 0`** for the minimal operator. -/
theorem extDerivMin_mem_ker_extDerivMin (hμ : IsLocallyHaarOn I O μ)
    (u : (extDerivMin I F n p μ O 𝕜).domain) :
    extDerivMin I F n p μ O 𝕜 u ∈ (extDerivMin I F (n + 1) p μ O 𝕜).ker := by
  refine mem_ker_of_mem_graph ?_
  rw [graph_extDerivMin hμ]
  have h := (extDerivMin I F n p μ O 𝕜).mem_graph u
  rw [graph_extDerivMin hμ] at h
  refine map_mem_closure (f := fun w : LpForm I F n p μ × LpForm I F (n + 1) p μ =>
    (w.2, (0 : LpForm I F (n + 2) p μ))) (by fun_prop) h ?_
  rintro w ⟨α, hα, -, h2⟩
  refine ⟨mextDeriv I α, hα.mextDeriv, h2, coeFn_zero.mono fun x hx => hx.trans ?_⟩
  exact (mextDeriv_mextDeriv hα.contMDiffFormOn isOpen_univ (by simp) trivial).symm

/-! ### Product rule and restriction -/

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [CompleteSpace F]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [SecondCountableTopology M] in
/-- A function that is locally Lipschitz on `O` is measurable for a measure on `O`. -/
theorem _root_.MLocallyLipschitzOn.aestronglyMeasurable {χ : M → ℝ}
    (hχ : MLocallyLipschitzOn I O χ) (hμ : IsLocallyHaarOn I O μ) : AEStronglyMeasurable χ μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hμ.measure_compl : ∀ᵐ x ∂μ, x ∈ O)]
  exact hχ.continuousOn.aestronglyMeasurable hμ.isOpen.measurableSet

/-- **Product rule.** Let `χ` be a bounded, locally Lipschitz function on `O` with bounded
derivative. If `ω` is in the domain of `d`, so is `χ ω`, and `d(χ ω) = dχ ∧ ω + χ dω`. -/
theorem smul_mem_graph_extDeriv (hμ : IsLocallyHaarOn I O μ) {χ : M → ℝ}
    (hχ : MLocallyLipschitzOn I O χ) {A B : ℝ}
    (hA : ∀ᵐ x ∂μ, ‖χ x‖ ≤ A) (hB : ∀ᵐ x ∂μ, ‖mvfderiv I χ x‖ ≤ B)
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv I O ω η)
    (hω : MemLpForm I ω p μ) (hη : MemLpForm I η p μ) :
    ((hω.bdd_smul (hχ.aestronglyMeasurable hμ) hA).toLp,
      ((hω.oneWedge_mvfderiv hB).add (hη.bdd_smul (hχ.aestronglyMeasurable hμ) hA)).toLp) ∈
      (extDeriv I F n p μ O 𝕜).graph :=
  toLp_mem_graph_extDeriv hμ (h.lipschitz_smul hχ) _ _

/-- **`d(dχ ∧ ω) = -dχ ∧ dω`** for a locally Lipschitz function `χ` with bounded derivative. If `ω`
is in the domain of `d`, so is `dχ ∧ ω`. -/
theorem oneWedge_mvfderiv_mem_graph_extDeriv (hμ : IsLocallyHaarOn I O μ) {χ : M → ℝ}
    (hχ : MLocallyLipschitzOn I O χ) {B : ℝ} (hB : ∀ᵐ x ∂μ, ‖mvfderiv I χ x‖ ≤ B)
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv I O ω η)
    (hω : MemLpForm I ω p μ) (hη : MemLpForm I η p μ) :
    ((hω.oneWedge_mvfderiv hB).toLp, (hη.oneWedge_mvfderiv hB).neg.toLp) ∈
      (extDeriv I F (n + 1) p μ O 𝕜).graph :=
  toLp_mem_graph_extDeriv hμ (h.oneWedge_mvfderiv hχ) _ _

/-- **Restriction to a smaller open set.** -/
theorem ofMeasureLE_mem_graph_extDeriv (hμ : IsLocallyHaarOn I O μ) (hU : IsOpen U) (hUO : U ⊆ O)
    {u : LpForm I F n p μ} {v : LpForm I F (n + 1) p μ}
    (h : (u, v) ∈ (extDeriv I F n p μ O 𝕜).graph) :
    (ofMeasureLE 𝕜 (Measure.restrict_le_self (s := U)) u,
      ofMeasureLE 𝕜 (Measure.restrict_le_self (s := U)) v) ∈
        (extDeriv I F n p (μ.restrict U) U 𝕜).graph :=
  toLp_mem_graph_extDeriv (hμ.restrict hU hUO)
    (((mem_graph_extDeriv_iff hμ).1 h).mono hUO hU) _ _

end operator

/-! ### Gluing -/

section glue

variable {ι : Type*} [Finite ι] {V : ι → Set M}

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Gluing of forms in `L^p`.** Let finitely many open sets cover almost all of `M`. Forms in
`L^p` on these sets, which agree on the intersections, are the restrictions of exactly one form in
`L^p`. -/
theorem existsUnique_forall_ae_eq (hV : ∀ i, IsOpen (V i)) (hcov : ∀ᵐ x ∂μ, ∃ i, x ∈ V i)
    (u : ∀ i, LpForm I F n p (μ.restrict (V i)))
    (h : ∀ i j, ∀ᵐ x ∂μ, x ∈ V i → x ∈ V j → u i x = u j x) :
    ∃! w : LpForm I F n p μ, ∀ i, ∀ᵐ x ∂μ, x ∈ V i → w x = u i x := by
  classical
  have := Fintype.ofFinite ι
  let ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F := fun x =>
    if hx : ∃ i, x ∈ V i then u hx.choose x else 0
  have hω : ∀ᵐ x ∂μ, ∀ i, x ∈ V i → ω x = u i x := by
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h i)] with x hx i hi
    have hex : ∃ i, x ∈ V i := ⟨i, hi⟩
    simp only [ω, hex, dite_true]
    exact hx _ i hex.choose_spec hi
  have hmem : ∀ i, MemLpForm I ω p (μ.restrict (V i)) := fun i =>
    (u i).memLpForm.congr_ae <| by
      filter_upwards [ae_restrict_of_ae hω, ae_restrict_mem (hV i).measurableSet] with x hx hi
        using (hx i hi).symm
  have hμ : μ.restrict (⋃ i, V i) = μ := Measure.restrict_eq_self_of_ae_mem <| by
    filter_upwards [hcov] with x hx using mem_iUnion.2 hx
  have hωm : AEStronglyMeasurableForm I ω μ := by
    intro e he
    rw [← hμ, Measure.restrict_restrict e.open_source.measurableSet, inter_iUnion,
      aestronglyMeasurable_iUnion_iff]
    intro i
    have h1 := (hmem i).aestronglyMeasurable e he
    rwa [Measure.restrict_restrict e.open_source.measurableSet] at h1
  have hωp : MemLpForm I ω p μ := by
    refine ⟨hωm, ?_⟩
    have h1 : MemLp (fun x => ∑ i, (V i).indicator (fun x => formNorm (ω x)) x) p μ :=
      memLp_finsetSum _ fun i _ =>
        (memLp_indicator_iff_restrict (hV i).nullMeasurableSet).2 (hmem i).memLp_formNorm
    refine h1.of_le (hωm.formNorm ℝ) ?_
    filter_upwards [hcov] with x ⟨i, hi⟩
    have h2 : ∀ j, 0 ≤ (V j).indicator (fun x => formNorm (ω x)) x := fun j =>
      indicator_nonneg (fun _ _ => formNorm_nonneg _) x
    rw [Real.norm_of_nonneg (formNorm_nonneg _), Real.norm_of_nonneg (Finset.sum_nonneg fun j _ =>
      h2 j)]
    calc formNorm (ω x) = (V i).indicator (fun x => formNorm (ω x)) x := by
          rw [indicator_of_mem hi]
      _ ≤ _ := Finset.single_le_sum (fun j _ => h2 j) (Finset.mem_univ i)
  refine ⟨hωp.toLp, fun i => ?_, fun w hw => ?_⟩
  · filter_upwards [coeFn_toLp hωp, hω] with x h1 h2 hx
    rw [h1, h2 i hx]
  · refine LpForm.ext ?_
    filter_upwards [coeFn_toLp hωp, hω, hcov, ae_all_iff.2 hw] with x h1 h2 ⟨i, hi⟩ h3
    rw [h1, h2 i hi, h3 i hi]

/-- **Gluing for the exterior derivative.** If the restrictions of `u` and `v` to finitely or
infinitely many open sets that cover `O` satisfy `du = v`, then `du = v` on `O`. -/
theorem mhasWeakExtDeriv_of_forall [CompleteSpace F] {κ : Type*} {V : κ → Set M} (hO : IsOpen O)
    (hcov : O ⊆ ⋃ i, V i) {u : LpForm I F n p μ} {v : LpForm I F (n + 1) p μ}
    (h : ∀ i, MHasWeakExtDeriv I (V i) u v) : MHasWeakExtDeriv I O u v :=
  .of_locally hO fun _ hx =>
    let ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    ⟨V i, hi, h i⟩

end glue

end LpForm
