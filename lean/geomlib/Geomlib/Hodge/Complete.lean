/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Compact
import Geomlib.Hodge.HarmonicSmooth
import Geomlib.Hodge.HomotopyLp
import Geomlib.Manifold.Complete.Gaffney

/-!
# Harmonic forms in `L²` on manifolds that are not compact

`M` is a Riemannian manifold, `𝓗` the space of the harmonic forms in `L²`. No orientation is needed.

* On every manifold a closed form in `L²` is the sum of a harmonic form and of an element of the
  closure of the exact forms (`LpForm.harmonic_sup_range_extDeriv`,
  `LpForm.mem_closure_range_extDeriv_iff`). The difference is `dv` with `v` locally in `L²`: this is
  `LpForm.sub_starProjection_harmonic_mem_locExact` in `Geomlib.Hodge.MiddleDegree`.
* **The theorem of Kodaira** (`LpForm.exists_mem_closedCoclosed_isTestForm_seq`): on every manifold
  a closed form in `L²` is the sum of a form `h` in `L²` with `dh = 0` and `δh = 0` in the weak
  sense and of a limit of forms `dα`, `α` smooth with compact support. The forms `h` are the space
  `LpForm.closedCoclosed`. The decomposition `L² = closedCoclosed ⊕ cl(dC_c^∞) ⊕ cl(im δ)` is
  `LpForm.exists_closedCoclosed_add_add`, with three theorems on orthogonality. If the metric is
  smooth, the forms in `closedCoclosed` are smooth
  (`LpForm.exists_contMDiffFormOn_of_mem_closedCoclosed`).
* `𝓗`, with its condition at the boundary, is contained in `LpForm.closedCoclosed`. The two spaces
  are equal if `M` has small cut-offs, for example if `M` is complete
  (`LpForm.closedCoclosed_eq_harmonic`), and the closure of the exact forms then consists of the
  limits of the forms `dα` (`LpForm.mem_closure_range_extDeriv_iff_exists_isTestForm`,
  `LpForm.exists_isTestForm_seq_tendsto_sub_harmonic`). In general `𝓗` is smaller: on an interval
  `dx` is closed and coclosed, but not in `𝓗`.
* **Harmonic forms with a small primitive are zero.** It is enough that the primitive is in `L²`, on
  every manifold (`LpForm.eq_zero_of_mem_harmonic_of_mhasWeakExtDeriv`). On a complete manifold it
  is enough that `v / (1 + r)` is in `L²` for the primitive `v`, where `r` is the distance from a
  point (`LpForm.eq_zero_of_mem_harmonic_of_dist`).
  `MHasWeakExtDeriv.ae_eq_zero_of_memLpForm_inv_smul` is the same for other functions `r`.
* **Isometries in a flow** with a bounded velocity act trivially on `𝓗`
  (`LpForm.mpullbackForm_flow_ae_eq_of_mem_harmonic`), on every manifold.
* `mhasWeakCodiff_withDensity_iff`: the codifferential for the measure `ρ μ` is `ρ⁻¹ δ ρ`.

`Geomlib.Hodge.CompleteExamples` shows on the line with a weight that `𝓗` need not be zero and that
the conditions on the primitive cannot be omitted.
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge zero_oneWedge)
open scoped Manifold Topology ENNReal NNReal LinearPMap

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

section cutoffs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {μ : Measure M} {O : Set M}

namespace LpForm

/-! ### The harmonic part of a closed form -/

/-- The closed forms of positive degree in `L²` are the sum of the harmonic forms and of the closure
of the exact forms. This holds on every manifold. -/
theorem harmonic_sup_range_extDeriv (hμ : IsLocallyHaarOn I O μ) :
    harmonic I F μ O 𝕜 (n + 1) ⊔ (extDeriv I F n 2 μ O 𝕜).toFun.range.topologicalClosure =
      (extDeriv I F (n + 1) 2 μ O 𝕜).ker :=
  LinearPMap.harmonic_sup_range (A := extDeriv I F n 2 μ O 𝕜) (B := extDeriv I F (n + 1) 2 μ O 𝕜)
    (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ) (extDeriv_mem_ker_extDeriv hμ)

/-- A form in `L²` is in the closure of the exact forms if and only if it is closed and orthogonal
to the harmonic forms. This holds on every manifold. -/
theorem mem_closure_range_extDeriv_iff (hμ : IsLocallyHaarOn I O μ) {z : LpForm I F (n + 1) 2 μ} :
    z ∈ (extDeriv I F n 2 μ O 𝕜).toFun.range.topologicalClosure ↔
      z ∈ (extDeriv I F (n + 1) 2 μ O 𝕜).ker ∧ z ∈ (harmonic I F μ O 𝕜 (n + 1))ᗮ := by
  have h1 := Submodule.isOrtho_iff_le.1
    (isOrtho_harmonic_range_extDeriv (I := I) (F := F) (𝕜 := 𝕜) (n := n) hμ).symm
  rw [← harmonic_sup_range_extDeriv hμ]
  refine ⟨fun hz => ⟨Submodule.mem_sup_right hz, h1 hz⟩, fun ⟨hz, hz'⟩ => ?_⟩
  obtain ⟨h, hh, a, ha, rfl⟩ := Submodule.mem_sup.1 hz
  have h2 : h ∈ (harmonic I F μ O 𝕜 (n + 1))ᗮ := by
    simpa using Submodule.sub_mem _ hz' (h1 ha)
  rw [inner_self_eq_zero.1 (h2 h hh), zero_add]
  exact ha

/-! ### The theorem of Kodaira -/

omit [T2Space M] in
/-- The closure in `L²` of the forms `dα`, `α` smooth with compact support in `O`, is the closure of
the range of the minimal exterior derivative. -/
theorem mem_closure_range_extDerivMin_iff (hμ : IsLocallyHaarOn I O μ)
    {z : LpForm I F (n + 1) 2 μ} :
    z ∈ (extDerivMin I F n 2 μ O 𝕜).toFun.range.topologicalClosure ↔
      ∃ α : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, (∀ k, IsTestForm I O (α k)) ∧
        Tendsto (fun k => eLpNorm (fun x => formNorm (mextDeriv I (α k) x - z x)) 2 μ) atTop
          (𝓝 0) := by
  -- the derivatives of the test forms
  let G : Set (LpForm I F (n + 1) 2 μ) := {w | ∃ α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
    IsTestForm I O α ∧ ∀ᵐ x ∂μ, w x = mextDeriv I α x}
  -- a sequence of test forms gives a sequence in `G` with the same limit
  have key {α : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hα : ∀ k, IsTestForm I O (α k))
      {w : LpForm I F (n + 1) 2 μ} (hw : Tendsto (fun k => eLpNorm (fun x =>
        formNorm (mextDeriv I (α k) x - w x)) 2 μ) atTop (𝓝 0)) : w ∈ closure G := by
    have h3 (k : ℕ) := (hα k).mextDeriv.memLpForm hμ 2
    refine mem_closure_of_tendsto (f := fun k => (h3 k).toLp) (b := atTop) (tendsto_iff.2 ?_)
      (Eventually.of_forall fun k => ⟨α k, hα k, coeFn_toLp (h3 k)⟩)
    refine hw.congr fun k => eLpNorm_congr_ae ((coeFn_toLp (h3 k)).mono fun x hx => ?_)
    beta_reduce
    rw [hx]
  constructor
  · intro hz
    have h1 : ((extDerivMin I F n 2 μ O 𝕜).toFun.range : Set (LpForm I F (n + 1) 2 μ)) ⊆
        closure G := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨α, hα, -, h2⟩ := (mem_graph_extDerivMin_iff hμ).1 (LinearPMap.mem_graph _ y)
      exact key hα h2
    obtain ⟨w, hw, h2⟩ := mem_closure_iff_seq_limit.1
      (closure_minimal h1 isClosed_closure (show z ∈ closure _ from hz))
    choose α hα h3 using hw
    refine ⟨α, hα, (tendsto_iff.1 h2).congr fun k => eLpNorm_congr_ae ((h3 k).mono fun x hx => ?_)⟩
    beta_reduce
    rw [hx]
  · rintro ⟨α, hα, h1⟩
    refine closure_mono ?_ (key hα h1)
    rintro w ⟨β, hβ, hw⟩
    have h2 : ((hβ.memLpForm hμ 2).toLp, (hβ.mextDeriv.memLpForm hμ 2).toLp) ∈
        (extDerivMin I F n 2 μ O 𝕜).graph := by
      rw [graph_extDerivMin hμ]
      exact Submodule.le_topologicalClosure _ (toLp_mem_testGraph hμ hβ)
    obtain ⟨y, -, h3⟩ := (LinearPMap.mem_graph_iff _).1 h2
    exact ⟨y, h3.trans ((toLp_eq_iff _).2 (hw.mono fun _ hx => hx.symm))⟩

variable (I F n μ O) in
/-- **The forms `h` in `L²` that are closed and coclosed on `O` in the weak sense**: `dh = 0` and
`δh = 0`, tested with smooth forms with compact support in `O`. There is no condition at the
boundary. The space contains `harmonic`, in general it is larger: on the interval `(-1, 1)` the form
`dx` is in it but not in `harmonic`. -/
noncomputable def closedCoclosed (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] : Submodule 𝕜 (LpForm I F (n + 1) 2 μ) :=
  (extDeriv I F (n + 1) 2 μ O 𝕜).ker ⊓ (extDerivMin I F n 2 μ O 𝕜)†.ker

theorem mem_closedCoclosed_iff (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F (n + 1) 2 μ} :
    u ∈ closedCoclosed I F n μ O 𝕜 ↔
      MHasWeakExtDeriv I O u (fun _ => 0) ∧ MHasWeakCodiff I O μ u fun _ => 0 := by
  have h0 {m : ℕ} : ∀ᵐ x ∂μ, (0 : LpForm I F m 2 μ) x = 0 := coeFn_zero
  rw [closedCoclosed, Submodule.mem_inf, LinearPMap.mem_ker_iff_mem_graph,
    LinearPMap.mem_ker_iff_mem_graph, mem_graph_extDeriv_iff hμ,
    mem_graph_adjoint_extDerivMin_iff hμ]
  refine and_congr ⟨fun h1 => ?_, fun h1 => ?_⟩ ⟨fun h1 => ?_, fun h1 => ?_⟩
  · exact h1.congr_ae hμ subset_rfl (.of_forall fun _ _ => rfl) (h0.mono fun _ hx _ => hx)
  · exact h1.congr_ae hμ subset_rfl (.of_forall fun _ _ => rfl) (h0.mono fun _ hx _ => hx.symm)
  · exact h1.congr_ae (.of_forall fun _ _ => rfl) (h0.mono fun _ hx _ => hx)
  · exact h1.congr_ae (.of_forall fun _ _ => rfl) (h0.mono fun _ hx _ => hx.symm)

theorem harmonic_le_closedCoclosed (hμ : IsLocallyHaarOn I O μ) :
    harmonic I F μ O 𝕜 (n + 1) ≤ closedCoclosed I F n μ O 𝕜 := fun u hu => by
  refine ⟨hu.1, LinearPMap.mem_ker_iff_mem_graph.2 ((mem_graph_adjoint_extDerivMin_iff hμ).2 ?_)⟩
  exact mhasWeakCodiff_of_mem_graph hμ (LinearPMap.mem_ker_iff_mem_graph.1 hu.2)

omit [T2Space M] in
private theorem extDerivMin_mem_ker_extDeriv (hμ : IsLocallyHaarOn I O μ)
    (x : (extDerivMin I F n 2 μ O 𝕜).domain) :
    extDerivMin I F n 2 μ O 𝕜 x ∈ (extDeriv I F (n + 1) 2 μ O 𝕜).ker := by
  have h1 := (extDerivMin_le_extDeriv (𝕜 := 𝕜) hμ).2 (x := x)
    (y := ⟨x, (extDerivMin_le_extDeriv hμ).1 x.2⟩) rfl
  rw [h1]
  exact extDeriv_mem_ker_extDeriv hμ _

/-- **The forms in `closedCoclosed` are smooth on `O`**, and `ds = 0`, `δs = 0` in the classical
sense, if the metric is smooth, `F` has finite dimension and the measure is the volume, restricted
to `O`. There is no condition at the boundary of `O`. -/
theorem exists_contMDiffFormOn_of_mem_closedCoclosed [FiniteDimensional ℝ F]
    (hg : IsContDiffMetric I M ∞) (hO : IsOpen O) (hv : (riemannianVolume I M).restrict O = μ)
    {h : LpForm I F (n + 1) 2 μ} (h1 : h ∈ closedCoclosed I F n μ O 𝕜) :
    ∃ s : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F, ContMDiffFormOn I ∞ s O ∧
      (∀ᵐ x ∂riemannianVolume I M, x ∈ O → h x = s x) ∧ (∀ x ∈ O, mextDeriv I s x = 0) ∧
        ∀ x ∈ O, mcodiff I s x = 0 := by
  subst hv
  obtain ⟨h2, h3⟩ := (mem_closedCoclosed_iff
    ((isLocallyHaarOn_riemannianVolume (I := I) (M := M)).restrict hO (subset_univ O))).1 h1
  exact h2.exists_contMDiffFormOn_of_codiff (mhasWeakCodiff_restrict_iff.1 h3) hg
    (locMemLpFormOn_restrict_iff.1 (h.memLpForm.locMemLpFormOn O)) .zero .zero

/-- **The theorem of Kodaira.** Every closed form `z` in `L²` is the sum of a form `h` in `L²` that
is closed and coclosed in the weak sense and of a limit in `L²` of forms `dα`, where the forms `α`
are smooth and have compact support. The manifold is arbitrary, it need not be complete. By
`isOrtho_closedCoclosed_range_extDerivMin` the two parts are orthogonal, so `h` is determined by
`z`. -/
theorem exists_mem_closedCoclosed_isTestForm_seq (hμ : IsLocallyHaarOn I O μ)
    {z : LpForm I F (n + 1) 2 μ} (hz : z ∈ (extDeriv I F (n + 1) 2 μ O 𝕜).ker) :
    ∃ h ∈ closedCoclosed I F n μ O 𝕜,
      ∃ α : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, (∀ k, IsTestForm I O (α k)) ∧
        Tendsto (fun k => eLpNorm (fun x => formNorm (mextDeriv I (α k) x - (z - h) x)) 2 μ) atTop
          (𝓝 0) := by
  obtain ⟨h, hh, a, ha, rfl⟩ := Submodule.mem_sup.1 ((LinearPMap.harmonic_sup_range
    (A := extDerivMin I F n 2 μ O 𝕜) (B := extDeriv I F (n + 1) 2 μ O 𝕜)
      (dense_domain_extDerivMin hμ (by simp)) (isClosed_extDeriv hμ)
        (extDerivMin_mem_ker_extDeriv hμ)).ge hz)
  exact ⟨h, hh, (mem_closure_range_extDerivMin_iff (𝕜 := 𝕜) hμ).1 (by rwa [add_sub_cancel_left])⟩

/-! The three orthogonality relations of the decomposition of Kodaira. -/

theorem isOrtho_closedCoclosed_range_extDerivMin (hμ : IsLocallyHaarOn I O μ) :
    closedCoclosed I F n μ O 𝕜 ⟂ (extDerivMin I F n 2 μ O 𝕜).toFun.range.topologicalClosure :=
  LinearPMap.isOrtho_harmonic_range (A := extDerivMin I F n 2 μ O 𝕜)
    (B := extDeriv I F (n + 1) 2 μ O 𝕜) (dense_domain_extDerivMin hμ (by simp))

theorem isOrtho_closedCoclosed_range_codiff (hμ : IsLocallyHaarOn I O μ) :
    closedCoclosed I F n μ O 𝕜 ⟂ (codiff I F (n + 1) μ O 𝕜).toFun.range.topologicalClosure :=
  LinearPMap.isOrtho_harmonic_range_adjoint (A := extDerivMin I F n 2 μ O 𝕜)
    (B := extDeriv I F (n + 1) 2 μ O 𝕜) (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ)

theorem isOrtho_range_extDerivMin_range_codiff (hμ : IsLocallyHaarOn I O μ) :
    (extDerivMin I F n 2 μ O 𝕜).toFun.range.topologicalClosure ⟂
      (codiff I F (n + 1) μ O 𝕜).toFun.range.topologicalClosure :=
  LinearPMap.isOrtho_range_range_adjoint (A := extDerivMin I F n 2 μ O 𝕜)
    (B := extDeriv I F (n + 1) 2 μ O 𝕜) (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ)
    (extDerivMin_mem_ker_extDeriv hμ)

/-- **The decomposition of Kodaira**: `L² = {h | dh = 0, δh = 0} ⊕ cl(dC_c^∞) ⊕ cl(im δ)`, in
positive degree, on every manifold. Here `δ` is the adjoint of the maximal exterior derivative. For
`O = M` the closure of its range is by `closure_range_codiff` the closure of the space of the forms
`δψ`, where `ψ` has compact support. -/
theorem exists_closedCoclosed_add_add (hμ : IsLocallyHaarOn I O μ) (z : LpForm I F (n + 1) 2 μ) :
    ∃ h ∈ closedCoclosed I F n μ O 𝕜,
      ∃ a ∈ (extDerivMin I F n 2 μ O 𝕜).toFun.range.topologicalClosure,
      ∃ b ∈ (codiff I F (n + 1) μ O 𝕜).toFun.range.topologicalClosure, z = h + a + b :=
  LinearPMap.exists_harmonic_add_add (A := extDerivMin I F n 2 μ O 𝕜)
    (B := extDeriv I F (n + 1) 2 μ O 𝕜) (dense_domain_extDerivMin hμ (by simp))
    (dense_domain_extDeriv hμ (by simp)) (isClosed_extDeriv hμ) (extDerivMin_mem_ker_extDeriv hμ) z

/-- The range of the codifferential and the space of the forms `δψ`, where `ψ` has compact support,
have the same closure in `L²`. -/
theorem closure_range_codiff (hμ : IsLocallyHaarOn I univ μ) :
    (codiff I F n μ univ 𝕜).toFun.range.topologicalClosure =
      (compactCoexact I F n μ univ 𝕜).topologicalClosure := by
  have h1 : (extDeriv I F n 2 μ univ 𝕜).ker = (codiff I F n μ univ 𝕜).toFun.rangeᗮ :=
    LinearPMap.ker_eq_orthogonal_range_adjoint (dense_domain_extDeriv hμ (by simp))
      (isClosed_extDeriv hμ)
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.orthogonal_orthogonal_eq_closure,
    ← h1]
  congr 1
  ext v
  rw [LinearPMap.mem_ker_iff_mem_graph, mem_graph_extDeriv_iff hμ,
    mhasWeakExtDeriv_iff_forall_codiff 𝕜 hμ isOpen_univ (v.memLpForm.locMemLpFormOn univ)
      ((0 : LpForm I F (n + 1) 2 μ).memLpForm.locMemLpFormOn univ), Submodule.mem_orthogonal']
  simp only [← inner_def, inner_zero_left]
  exact ⟨fun h ζ ⟨ψ, hψ, hζ⟩ => h ψ hψ ζ hζ, fun h ψ hψ ζ hζ => h ζ ⟨ψ, hψ, hζ⟩⟩

/-! ### Manifolds with small cut-offs -/

/-- **On a manifold with small cut-offs, for example a complete manifold, the closure of the exact
forms consists of the limits in `L²` of forms `dα`**, where the forms `α` are smooth and have
compact support. -/
theorem mem_closure_range_extDeriv_iff_exists_isTestForm (h : HasSmallCutoffs I M)
    (hμ : IsLocallyHaarOn I univ μ) {z : LpForm I F (n + 1) 2 μ} :
    z ∈ (extDeriv I F n 2 μ univ 𝕜).toFun.range.topologicalClosure ↔
      ∃ α : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, (∀ k, IsTestForm I univ (α k)) ∧
        Tendsto (fun k => eLpNorm (fun x => formNorm (mextDeriv I (α k) x - z x)) 2 μ) atTop
          (𝓝 0) := by
  rw [← extDerivMin_eq_extDeriv_of_hasSmallCutoffs h hμ (by simp),
    mem_closure_range_extDerivMin_iff hμ]

/-- **On a manifold with small cut-offs the harmonic forms are the forms in `L²` that are weakly
closed and weakly coclosed.** -/
theorem closedCoclosed_eq_harmonic (h : HasSmallCutoffs I M) (hμ : IsLocallyHaarOn I univ μ) :
    closedCoclosed I F n μ univ 𝕜 = harmonic I F μ univ 𝕜 (n + 1) := by
  rw [closedCoclosed, extDerivMin_eq_extDeriv_of_hasSmallCutoffs h hμ (by simp)]
  rfl

theorem mem_harmonic_succ_iff_of_hasSmallCutoffs (h : HasSmallCutoffs I M)
    (hμ : IsLocallyHaarOn I univ μ) {u : LpForm I F (n + 1) 2 μ} :
    u ∈ harmonic I F μ univ 𝕜 (n + 1) ↔
      MHasWeakExtDeriv I univ u (fun _ => 0) ∧ MHasWeakCodiff I univ μ u fun _ => 0 := by
  rw [← closedCoclosed_eq_harmonic h hμ, mem_closedCoclosed_iff hμ]

/-- **The theorem of Kodaira on a manifold with small cut-offs**, for example a complete manifold:
every closed form `z` in `L²` is the sum of its harmonic part and of a limit in `L²` of forms `dα`,
where the forms `α` are smooth and have compact support. -/
theorem exists_isTestForm_seq_tendsto_sub_harmonic (h : HasSmallCutoffs I M)
    (hμ : IsLocallyHaarOn I univ μ) [(harmonic I F μ univ 𝕜 (n + 1)).HasOrthogonalProjection]
    {z : LpForm I F (n + 1) 2 μ} (hz : z ∈ (extDeriv I F (n + 1) 2 μ univ 𝕜).ker) :
    ∃ α : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, (∀ k, IsTestForm I univ (α k)) ∧
      Tendsto (fun k => eLpNorm (fun x => formNorm (mextDeriv I (α k) x -
        (z - (harmonic I F μ univ 𝕜 (n + 1)).starProjection z) x)) 2 μ) atTop (𝓝 0) := by
  refine (mem_closure_range_extDeriv_iff_exists_isTestForm (𝕜 := 𝕜) h hμ).1
    ((mem_closure_range_extDeriv_iff hμ).2 ⟨Submodule.sub_mem _ hz ?_, ?_⟩)
  · exact harmonic_le_ker _ (Submodule.starProjection_apply_mem _ z)
  · exact Submodule.sub_starProjection_mem_orthogonal z

/-! ### Harmonic forms with a primitive in `L²` -/

/-- **A harmonic form `h = dv` with `v` in `L²` is zero.** The manifold is arbitrary. If `v` is only
locally in `L²` this is false: on the line with the measure `exp (x²) dx` the form `exp (-x²) dx` is
harmonic. -/
theorem eq_zero_of_mem_harmonic_of_mhasWeakExtDeriv (hμ : IsLocallyHaarOn I O μ)
    {h : LpForm I F (n + 1) 2 μ} (hh : h ∈ harmonic I F μ O 𝕜 (n + 1))
    {v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hv : MemLpForm I v 2 μ)
    (hd : MHasWeakExtDeriv I O v h) : h = 0 := by
  have h1 : (hv.toLp, h) ∈ (extDeriv I F n 2 μ O 𝕜).graph := by
    rw [mem_graph_extDeriv_iff hμ]
    exact hd.congr_ae hμ subset_rfl ((coeFn_toLp hv).mono fun _ hx _ => hx.symm)
      (Eventually.of_forall fun _ _ => rfl)
  obtain ⟨y, -, h2⟩ := (LinearPMap.mem_graph_iff _).1 h1
  exact inner_self_eq_zero.1 (Submodule.isOrtho_iff_inner_eq.1
    (isOrtho_harmonic_range_extDeriv (𝕜 := 𝕜) hμ) h hh h
      (Submodule.le_topologicalClosure _ ⟨y, h2⟩))

end LpForm

/-! ### Primitives `v` with `v / (1 + |ρ|)` in `L²` -/

/-- **A coclosed form in `L²` with a primitive `v` such that `v / (1 + |ρ|)` is in `L²` is zero.**
Let `ρ` be a locally Lipschitz function on `M` with `‖dρ‖ ≤ C` whose sublevel sets are relatively
compact, for example the distance from a point of a complete manifold. Let `h` be a coclosed form in
`L²(μ)` with a primitive `v`, `dv = h`, that is locally in `L²`, and such that `v / (1 + |ρ|)` is in
`L²(μ)`. Then `h = 0`.

*Proof.* Let `χ_N` be `1` where `ρ ≤ N` and `0` where `ρ ≥ 2 N`, with `‖dχ_N‖ ≤ C / N`. Then
`0 = ∫ ⟨d(χ_N v), h⟩ = ∫ ⟨dχ_N ∧ v, h⟩ + ∫ χ_N ‖h‖²`, and the norm of `dχ_N ∧ v` is at most
`3 C ‖v‖ / (1 + |ρ|)`. So the first integral tends to zero, by dominated convergence. -/
theorem MHasWeakExtDeriv.ae_eq_zero_of_memLpForm_inv_smul (hμ : IsLocallyHaarOn I univ μ)
    {ρ : M → ℝ} (hρ : MLocallyLipschitzOn I univ ρ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖mvfderiv I ρ x‖ ≤ C)
    (hc : ∀ R : ℝ, IsCompact {x | ρ x ≤ R}) {v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {h : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hd : MHasWeakExtDeriv I univ v h)
    (hδ : MHasWeakCodiff I univ μ h fun _ => 0) (hh : MemLpForm I h 2 μ)
    (hv : LocMemLpFormOn I v 2 μ univ) (hv' : MemLpForm I (fun x => (1 + |ρ x|)⁻¹ • v x) 2 μ) :
    ∀ᵐ x ∂μ, h x = 0 := by
  let R : ℕ → ℝ := fun N => N + 1
  have hR (N : ℕ) : 0 < R N := by positivity
  have hRR (N : ℕ) : R N < 2 * R N := by linarith [hR N]
  let χ : ℕ → M → ℝ := fun N => Real.clampCutoff (R N) (2 * R N) ∘ ρ
  have hχ (N : ℕ) : MLocallyLipschitzOn I univ (χ N) :=
    MLocallyLipschitzOn.comp (Real.lipschitzWith_clampCutoff (hRR N)).locallyLipschitz hρ
  have hχ0 (N : ℕ) (x : M) (hx : 2 * R N ≤ ρ x) : χ N x = 0 := Real.clampCutoff_of_ge (hRR N) hx
  have hχ1 (N : ℕ) (x : M) (hx : ρ x ≤ R N) : χ N x = 1 := Real.clampCutoff_of_le (hRR N) hx
  -- the derivative of `χ_N` is zero where `χ_N` is `0` or `1`
  have hd0 (N : ℕ) (x : M) (hx : 2 * R N ≤ ρ x) : mvfderiv I (χ N) x = 0 :=
    IsLocalExtr.mvfderiv_eq_zero (Or.inl (Eventually.of_forall fun y => by
      rw [hχ0 N x hx]
      exact Real.clampCutoff_nonneg _ _ _))
  have hd1 (N : ℕ) (x : M) (hx : ρ x ≤ R N) : mvfderiv I (χ N) x = 0 :=
    IsLocalExtr.mvfderiv_eq_zero (Or.inr (Eventually.of_forall fun y => by
      rw [hχ1 N x hx]
      exact Real.clampCutoff_le_one _ _ _))
  -- the bound for `dχ_N ∧ v`
  have hb (N : ℕ) : ∀ᵐ x ∂μ, formNorm (oneWedge (mvfderiv I (χ N) x) (v x)) ≤
      3 * C * formNorm ((1 + |ρ x|)⁻¹ • v x) := by
    filter_upwards [hC, hμ.ae_mdifferentiableAt isOpen_univ hρ] with x hx hx'
    have hC0 : 0 ≤ C := (norm_nonneg _).trans hx
    have h0 : 0 ≤ 3 * C * formNorm ((1 + |ρ x|)⁻¹ • v x) := by
      have := formNorm_nonneg ((1 + |ρ x|)⁻¹ • v x)
      positivity
    rcases le_total (ρ x) (R N) with h1 | h1
    · rwa [hd1 N x h1, zero_oneWedge, formNorm_zero]
    rcases le_total (2 * R N) (ρ x) with h2 | h2
    · rwa [hd0 N x h2, zero_oneWedge, formNorm_zero]
    have h3 := norm_mvfderiv_clampCutoff_comp_le (hRR N) (hx' (mem_univ x))
    have h4 : 0 < 1 + |ρ x| := by positivity
    have h5 : 1 + |ρ x| ≤ 3 * R N := by
      rw [abs_of_nonneg ((hR N).le.trans h1)]
      have h6 : (1 : ℝ) ≤ R N := by simp [R]
      linarith
    have h6 := formNorm_nonneg (v x)
    refine (formNorm_oneWedge_le ℝ _ _).trans ?_
    rw [formNorm_smul, Real.norm_of_nonneg (inv_nonneg.2 h4.le), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (h3.trans ?_) h6
    rw [show 2 * R N - R N = R N by ring, ← div_eq_mul_inv, div_le_div_iff₀ (hR N) h4]
    nlinarith [mul_le_mul_of_nonneg_left h5 hC0, mul_le_mul_of_nonneg_right hx (hR N).le,
      mul_le_mul_of_nonneg_right hx h4.le]
  -- the integrals of `⟨d(χ_N v), h⟩` are zero
  let f : ℕ → M → ℝ := fun N x =>
    formInner ℝ (oneWedge (mvfderiv I (χ N) x) (v x) + χ N x • h x) (h x)
  have hχc (N : ℕ) : ContinuousOn (χ N) univ := (hχ N).continuousOn
  have hβ (N : ℕ) : MemLpForm I (fun x => oneWedge (mvfderiv I (χ N) x) (v x) + χ N x • h x) 2 μ :=
    ((hv.oneWedge_mvfderiv (hχ N) isOpen_univ).add ((hh.locMemLpFormOn univ).smul
      (hχc N))).memLpForm (hc (2 * R N)) (subset_univ _) (Eventually.of_forall fun x hx => by
        have h1 : 2 * R N ≤ ρ x := (not_le.1 (mt id hx)).le
        rw [hχ0 N x h1, hd0 N x h1, zero_smul, zero_oneWedge, add_zero])
  have hα (N : ℕ) : ∀ᵐ x ∂μ, x ∉ {x | ρ x ≤ 2 * R N} → χ N x • v x = 0 :=
    Eventually.of_forall fun x hx => by rw [hχ0 N x (not_le.1 (mt id hx)).le, zero_smul]
  have hf (N : ℕ) : ∫ x, f N x ∂μ = 0 :=
    (hδ.integral_eq_of_memLpForm hμ (hh.locMemLpFormOn univ) .zero (hd.lipschitz_smul (hχ N))
      ((hv.smul (hχc N)).memLpForm (hc (2 * R N)) (subset_univ _) (hα N)) (hβ N) (hc (2 * R N))
        (subset_univ _) (hα N)).trans (by simp only [formInner_zero_right, integral_zero])
  -- dominated convergence
  have h1 : Tendsto (fun N => ∫ x, f N x ∂μ) atTop (𝓝 (∫ x, formNorm (h x) ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 3 * C *
      (formNorm ((1 + |ρ x|)⁻¹ • v x) * formNorm (h x)) + formNorm (h x) ^ 2) (fun N => ?_)
      (((hv'.memLp_formNorm.integrable_mul hh.memLp_formNorm).const_mul _).add
        hh.memLp_formNorm.integrable_sq) (fun N => ?_) (Eventually.of_forall fun x => ?_)
    · exact ((hβ N).integrable_formInner ℝ hh).aestronglyMeasurable
    · filter_upwards [hb N] with x hx
      refine (norm_formInner_le _ _).trans ?_
      have h2 := formNorm_nonneg (h x)
      have h3 : formNorm (χ N x • h x) ≤ formNorm (h x) := by
        have h4 : ‖χ N x‖ ≤ 1 := by
          have h5 : 0 ≤ χ N x := Real.clampCutoff_nonneg _ _ _
          rw [Real.norm_of_nonneg h5]
          exact Real.clampCutoff_le_one _ _ _
        rw [formNorm_smul]
        exact mul_le_of_le_one_left h2 h4
      calc _ ≤ (3 * C * formNorm ((1 + |ρ x|)⁻¹ • v x) + formNorm (h x)) * formNorm (h x) :=
            mul_le_mul_of_nonneg_right ((formNorm_add_le _ _).trans (add_le_add hx h3)) h2
        _ = _ := by ring
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (ρ x)
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have h2 : ρ x ≤ R N := by
        have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
        simp only [R]
        linarith
      simp only [f]
      rw [hd1 N x h2, hχ1 N x h2, zero_oneWedge, zero_add, one_smul, formInner_self]
      rfl
  simp only [hf] at h1
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  have h3 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    hh.memLp_formNorm.integrable_sq).1 h2
  exact h3.mono fun x hx => formNorm_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

/-- **A harmonic form in `L²` with a primitive `v` such that `v / (1 + |ρ|)` is in `L²` is zero.**
See `MHasWeakExtDeriv.ae_eq_zero_of_memLpForm_inv_smul`. -/
theorem LpForm.eq_zero_of_mem_harmonic_of_memLpForm_inv_smul (hμ : IsLocallyHaarOn I univ μ)
    {ρ : M → ℝ} (hρ : MLocallyLipschitzOn I univ ρ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖mvfderiv I ρ x‖ ≤ C)
    (hc : ∀ R : ℝ, IsCompact {x | ρ x ≤ R}) {h : LpForm I F (n + 1) 2 μ}
    (hh : h ∈ harmonic I F μ univ 𝕜 (n + 1)) {v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hd : MHasWeakExtDeriv I univ v h) (hv : LocMemLpFormOn I v 2 μ univ)
    (hv' : MemLpForm I (fun x => (1 + |ρ x|)⁻¹ • v x) 2 μ) : h = 0 := by
  rw [harmonic_succ, Submodule.mem_inf] at hh
  have h1 := mhasWeakCodiff_of_mem_graph (𝕜 := 𝕜) hμ (LinearPMap.mem_ker_iff_mem_graph.1 hh.2)
  refine LpForm.ext ?_
  filter_upwards [hd.ae_eq_zero_of_memLpForm_inv_smul hμ hρ hC hc
    (h1.congr_ae (.of_forall fun _ _ => rfl) (coeFn_zero.mono fun _ hx _ => hx)) h.memLpForm hv hv',
    coeFn_zero (I := I) (F := F) (n := n + 1) (p := 2) (μ := μ)] with x h2 h3
  rw [h2, h3]

end cutoffs

/-! ### Complete manifolds -/

section complete

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {μ : Measure M}

/-- **Primitives on a complete manifold.** Let `r` be the distance from the point `x₀`. A harmonic
form `h` in `L²` is zero if it has a primitive `v` such that `v / (1 + r)` is in `L²`. A bound
`‖v‖ ≤ C (1 + r)` is not enough, see `HodgeExamples.mhasWeakExtDeriv_gaussPrimitive`: there `v` is
bounded and `h` is not zero. -/
theorem LpForm.eq_zero_of_mem_harmonic_of_dist (hμ : IsLocallyHaarOn I univ μ) (x₀ : M)
    {h : LpForm I F (n + 1) 2 μ} (hh : h ∈ harmonic I F μ univ 𝕜 (n + 1))
    {v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hd : MHasWeakExtDeriv I univ v h)
    (hv : LocMemLpFormOn I v 2 μ univ)
    (hv' : MemLpForm I (fun x => (1 + dist x x₀)⁻¹ • v x) 2 μ) : h = 0 := by
  have hl : LipschitzWith 1 fun x : M => dist x x₀ := LipschitzWith.dist_left x₀
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  refine eq_zero_of_mem_harmonic_of_memLpForm_inv_smul hμ (ρ := fun x => dist x x₀) (C := 1)
    (hl.locallyLipschitz.locallyLipschitzOn (s := univ)).mlocallyLipschitzOn
    (Eventually.of_forall fun x => norm_mvfderiv_dist_le x₀ x) (fun R => ?_) hh hd hv ?_
  · refine ((IsRiemannianManifold.hasIntermediatePoints I M).isCompact_infEDist_le
      (isCompact_singleton (x := x₀)) (r := ENNReal.ofReal R) (by simp)).of_isClosed_subset
        (isClosed_le (by fun_prop) continuous_const) fun x hx => ?_
    rw [mem_ofPred_eq, Metric.infEDist_singleton, edist_dist]
    exact ENNReal.ofReal_le_ofReal hx
  · simpa only [abs_of_nonneg dist_nonneg] using hv'

end complete

/-! ### Measures with a density -/

section density

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] {μ ν : Measure M} {O : Set M}

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [BorelSpace M] in
/-- Forms that are locally in `L^p` for `μ` and for a comparable measure `ν`. -/
private theorem LocMemLpFormOn.of_comparableOn {p : ℝ≥0∞}
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (h : LocMemLpFormOn I ω p μ O)
    (hc : ∀ K ⊆ O, IsCompact K → ComparableOn ν μ K) : LocMemLpFormOn I ω p ν O := by
  intro K hK hKc
  obtain ⟨C, h1, -⟩ := hc K hK hKc
  have h2 := h K hK hKc
  exact ⟨h2.aestronglyMeasurable.mono_ac
    ((Measure.absolutelyContinuous_of_le h1).trans Measure.smul_absolutelyContinuous),
    (h2.memLp_formNorm.smul_measure ENNReal.coe_ne_top).mono_measure h1⟩

private theorem comparableOn_withDensity {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] {μ : Measure M} {ρ : M → ℝ≥0} (hρ : Continuous ρ)
    (hpos : ∀ x, 0 < ρ x) {K : Set M} (hK : IsCompact K) :
    ComparableOn (μ.withDensity fun x => ρ x) μ K := by
  obtain ⟨b, hb⟩ := hK.bddAbove_image hρ.continuousOn
  obtain ⟨b', hb'⟩ := hK.bddAbove_image (hρ.inv₀ fun x => (hpos x).ne').continuousOn
  refine ComparableOn.of_forall_subset hK.measurableSet (C := b + b') fun A hA hAm => ?_
  rw [withDensity_apply _ hAm]
  constructor
  · calc ∫⁻ x in A, ρ x ∂μ ≤ ∫⁻ _ in A, (b : ℝ≥0∞) ∂μ :=
        setLIntegral_mono' hAm fun x hx => ENNReal.coe_le_coe.2 (hb ⟨x, hA hx, rfl⟩)
      _ = b * μ A := setLIntegral_const _ _
      _ ≤ _ := by
        gcongr
        exact le_self_add
  · calc μ A = ∫⁻ _ in A, 1 ∂μ := by simp
      _ ≤ ∫⁻ x in A, b' * ρ x ∂μ := by
        refine setLIntegral_mono' hAm fun x hx => ?_
        have h1 : (ρ x)⁻¹ ≤ b' := hb' ⟨x, hA hx, rfl⟩
        have h2 : 1 ≤ b' * ρ x := by
          rw [← inv_mul_cancel₀ (hpos x).ne']
          gcongr
        exact_mod_cast h2
      _ = b' * ∫⁻ x in A, ρ x ∂μ := lintegral_const_mul' _ _ ENNReal.coe_ne_top
      _ ≤ _ := by
        gcongr
        exact le_add_self

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- **The codifferential for the measure `ρ μ`** with a continuous density `ρ > 0`: `δ_ρ ω = ζ` if
and only if `δ (ρ ω) = ρ ζ`, both in the weak sense, where `δ` belongs to `μ`. -/
theorem mhasWeakCodiff_withDensity_iff [IsManifold I ∞ M] [BoundarylessManifold I M]
    [SecondCountableTopology M] [T2Space M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {ρ : M → ℝ≥0}
    (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    {ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} :
    MHasWeakCodiff I O (μ.withDensity fun x => ρ x) ω ζ ↔
      MHasWeakCodiff I O μ (fun x => (ρ x : ℝ) • ω x) fun x => (ρ x : ℝ) • ζ x := by
  have h0 (K : Set M) (_ : K ⊆ O) (hK : IsCompact K) := comparableOn_withDensity (μ := μ) hρ hpos hK
  have hc : ContinuousOn (fun x => (ρ x : ℝ)) O := (NNReal.continuous_coe.comp hρ).continuousOn
  have hne (x : M) : (ρ x : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (hpos x).ne'
  -- the local integrability
  have h1 {k : ℕ} {ω : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F} :
      LocMemLpFormOn I ω 1 (μ.withDensity fun x => ρ x) O ↔
        LocMemLpFormOn I (fun x => (ρ x : ℝ) • ω x) 1 μ O := by
    refine ⟨fun h => (h.of_comparableOn fun K hK hKc => (h0 K hK hKc).symm).smul hc, fun h => ?_⟩
    exact ((h.smul (hc.inv₀ fun x _ => hne x)).of_comparableOn h0).congr_ae
      (.of_forall fun x _ => inv_smul_smul₀ (hne x) (ω x))
  -- the integrals
  have h2 {k : ℕ} (α ω : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F) :
      ∫ x, formInner ℝ (α x) (ω x) ∂(μ.withDensity fun x => ρ x) =
        ∫ x, formInner ℝ (α x) ((ρ x : ℝ) • ω x) ∂μ := by
    rw [integral_withDensity_eq_integral_smul hρ.measurable]
    simp only [formInner_smul_right, NNReal.smul_def, smul_eq_mul]
  constructor
  · exact fun h => ⟨h.isOpen, h1.1 h.locMemLpFormOn, h1.1 h.locMemLpFormOn_codiff, fun α hα => by
      rw [← h2, ← h2, h.integral_eq α hα]⟩
  · exact fun h => ⟨h.isOpen, h1.2 h.locMemLpFormOn, h1.2 h.locMemLpFormOn_codiff, fun α hα => by
      rw [h2, h2, h.integral_eq α hα]⟩

end density

/-! ### Isometries in a flow -/

section isometries

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {μ : Measure M}

omit [CompleteSpace F] [MeasurableSpace E] [BorelSpace E] [T2Space M] in
private theorem LocMemLpFormOn.aestronglyMeasurableForm {p : ℝ≥0∞}
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (h : LocMemLpFormOn I ω p μ univ) :
    AEStronglyMeasurableForm I ω μ := by
  obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  rw [aestronglyMeasurableForm_iff_inFrame L, ← Measure.restrict_univ (μ := μ),
    ← iUnion_compactCovering, aestronglyMeasurable_iUnion_iff]
  exact fun j => (aestronglyMeasurableForm_iff_inFrame L).1
    (h _ (subset_univ _) (isCompact_compactCovering M j)).aestronglyMeasurable

variable {Φ : ℝ × M → M} {c : ℝ≥0}

/-- **A closed form in `L²` and its transport by isometries.** Let `Φ_t`, `t ∈ [0, 1]`, be a smooth
family of isometries of `M` with `Φ_0 = id` which do not increase the measure `μ`, with a velocity
`∂Φ/∂t` that is bounded by `c`. If `h` is a closed form in `L²(μ)`, then `Φ_1^* h` is in `L²(μ)`,
with a norm that is not larger, and `Φ_1^* h - h = dw` with `‖w‖ ≤ c ‖h‖`. -/
theorem LpForm.exists_mem_graph_extDeriv_mpullbackForm_sub (hμ : IsLocallyHaarOn I univ μ)
    (hΦ : IsLocalDiffeoHomotopyOn I I Φ univ univ) (h0 : ∀ x, Φ (0, x) = x)
    (hiso : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : M) (v : TangentSpace I x),
      ‖mfderiv I I (fun y => Φ (t, y)) x v‖ = ‖v‖)
    (hmap : ∀ t ∈ Icc (0 : ℝ) 1, μ.map (fun x => Φ (t, x)) ≤ μ)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖(mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ (s, x)) t (1 : ℝ) : TangentSpace I (Φ (t, x)))‖ ≤ c)
    {h : LpForm I F (n + 1) 2 μ} (hd : MHasWeakExtDeriv I univ h fun _ => 0) :
    ∃ (g : LpForm I F (n + 1) 2 μ) (w : LpForm I F n 2 μ),
      (∀ᵐ x ∂μ, g x = mpullbackForm I I (fun x => Φ (1, x)) h x) ∧ ‖g‖ ≤ ‖h‖ ∧
        ‖w‖ ≤ c * ‖h‖ ∧ (w, g - h) ∈ (extDeriv I F n 2 μ univ 𝕜).graph := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hfin := h.memLpForm.memLp_formNorm.eLpNorm_lt_top
  -- the primitive `w`
  have h2 := eLpNorm_homotopyOperator_le_of_isometry (u := h) hμ subset_rfl hμ subset_rfl hΦ
    one_le_two ENNReal.ofNat_ne_top (h.aestronglyMeasurable.restrict univ)
    (fun t ht x _ => hiso t ht x) (fun t ht => by
      simpa only [Measure.restrict_univ] using hmap t ht) fun t ht x _ => hc t ht x
  simp only [Measure.restrict_univ] at h2
  have hw : MemLpForm I (homotopyOperator I I Φ h) 2 μ :=
    ⟨h2.1, (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h2.2.trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin))⟩
  have hdw : MHasWeakExtDeriv I univ (homotopyOperator I I Φ h)
      fun x => mpullbackForm I I (fun x => Φ (1, x)) h x - h x :=
    (hd.homotopyOperator hμ subset_rfl hΦ).congr (fun _ _ => rfl) fun x _ => by
      rw [homotopyOperator_zero, sub_zero, show (fun x => Φ (0, x)) = id from funext h0,
        mpullbackForm_id]
  -- the norm of `Φ_1^* h` is at most the norm of `h`
  have hf : ContMDiffOn I I 1 (fun x => Φ (1, x)) univ :=
    (hΦ.contMDiffOn_slice h1).of_le one_le_two
  have hgm := (LocMemLpFormOn.mpullbackForm (h.memLpForm.locMemLpFormOn univ) hμ isOpen_univ
    subset_rfl hμ isOpen_univ subset_rfl hf (mapsTo_univ _ _) (hΦ.bijective 1 h1)
      one_le_two).aestronglyMeasurableForm
  have hn (x : M) : formNorm (mpullbackForm I I (fun x => Φ (1, x)) h x) =
      formNorm (h (Φ (1, x))) := by
    let L : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I (Φ (1, x)) :=
      ⟨LinearEquiv.ofBijective (mfderiv I I (fun y => Φ (1, y)) x).toLinearMap
        (hΦ.bijective 1 h1 x trivial), hiso 1 h1 x⟩
    exact formNorm_comp_linearIsometryEquiv ℝ L _
  have hg2 : eLpNorm (fun x => formNorm (mpullbackForm I I (fun x => Φ (1, x)) h x)) 2 μ ≤
      eLpNorm (fun x => formNorm (h x)) 2 μ := by
    simp only [hn]
    have h3 := (h.aestronglyMeasurable.formNorm ℝ).mono_measure (hmap 1 h1)
    exact (eLpNorm_map_measure h3 (continuousOn_univ.1 hf.continuousOn).aemeasurable).symm.trans_le
      (eLpNorm_mono_measure _ (hmap 1 h1))
  have hg : MemLpForm I (mpullbackForm I I (fun x => Φ (1, x)) h) 2 μ :=
    ⟨hgm, (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hg2.trans_lt hfin)⟩
  refine ⟨hg.toLp, hw.toLp, coeFn_toLp hg, ?_, ?_, ?_⟩
  · rw [norm_toLp, norm_def]
    exact ENNReal.toReal_mono hfin.ne hg2
  · rw [norm_toLp, norm_def, ← ENNReal.coe_toReal c, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin).ne h2.2
  · rw [mem_graph_extDeriv_iff hμ]
    refine hdw.congr_ae hμ subset_rfl ((coeFn_toLp hw).mono fun _ hx _ => hx.symm) ?_
    filter_upwards [coeFn_sub hg.toLp h, coeFn_toLp hg] with x h5 h6 _
    rw [h5, h6]

private theorem eq_of_inner_sub_eq_zero {X : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    {g h : X} (h1 : inner 𝕜 h (g - h) = 0) (h2 : ‖g‖ ≤ ‖h‖) : g = h := by
  have h3 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) h (g - h) h1
  rw [add_sub_cancel] at h3
  have h4 : ‖g - h‖ * ‖g - h‖ ≤ 0 := by nlinarith [norm_nonneg g]
  exact sub_eq_zero.1 (norm_eq_zero.1 (mul_self_eq_zero.1 (h4.antisymm (mul_self_nonneg _))))

/-- **Isometries in a flow act trivially on the harmonic forms in `L²`**: under the hypotheses of
`LpForm.exists_mem_graph_extDeriv_mpullbackForm_sub` one has `Φ_1^* h = h` for every harmonic form
`h` in `L²(μ)`. The manifold need not be complete. For a velocity that is not bounded this is false
in general: `dx` is a harmonic form in `L²` of the hyperbolic plane, in the disc model, and it is
not invariant under rotations.

*Proof.* `Φ_1^* h - h` is exact, so it is orthogonal to `h`. Hence
`‖h‖² + ‖Φ_1^* h - h‖² = ‖Φ_1^* h‖² ≤ ‖h‖²`. -/
theorem LpForm.mpullbackForm_ae_eq_of_mem_harmonic (hμ : IsLocallyHaarOn I univ μ)
    (hΦ : IsLocalDiffeoHomotopyOn I I Φ univ univ) (h0 : ∀ x, Φ (0, x) = x)
    (hiso : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : M) (v : TangentSpace I x),
      ‖mfderiv I I (fun y => Φ (t, y)) x v‖ = ‖v‖)
    (hmap : ∀ t ∈ Icc (0 : ℝ) 1, μ.map (fun x => Φ (t, x)) ≤ μ)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖(mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ (s, x)) t (1 : ℝ) : TangentSpace I (Φ (t, x)))‖ ≤ c)
    {h : LpForm I F n 2 μ} (hh : h ∈ harmonic I F μ univ 𝕜 n) :
    ∀ᵐ x ∂μ, mpullbackForm I I (fun x => Φ (1, x)) h x = h x := by
  have hd : MHasWeakExtDeriv I univ h fun _ => 0 := by
    have h1 : (h, (0 : LpForm I F (n + 1) 2 μ)) ∈ (extDeriv I F n 2 μ univ 𝕜).graph :=
      LinearPMap.mem_ker_iff_mem_graph.1 (harmonic_le_ker n hh)
    exact ((mem_graph_extDeriv_iff hμ).1 h1).congr_ae hμ subset_rfl (.of_forall fun _ _ => rfl)
      (coeFn_zero.mono fun _ hx _ => hx)
  match n, h, hh, hd with
  | 0, h, _, hd =>
    filter_upwards [hd.homotopyOperator_ae_eq hμ subset_rfl hΦ hμ] with x hx
    have h2 := hx trivial
    rwa [homotopyOperator_zero, show (fun x => Φ (0, x)) = id from funext h0, mpullbackForm_id,
      eq_comm, sub_eq_zero] at h2
  | n + 1, h, hh, hd =>
    obtain ⟨g, w, h1, h2, -, h3⟩ := exists_mem_graph_extDeriv_mpullbackForm_sub (𝕜 := 𝕜) hμ hΦ h0
      hiso hmap hc hd
    have h4 : inner 𝕜 h (g - h) = 0 := LinearPMap.inner_eq_zero_of_mem_ker_adjoint
      (A := extDeriv I F n 2 μ univ 𝕜) (dense_domain_extDeriv hμ (by simp)) hh.2 h3
    have h5 : g = h := eq_of_inner_sub_eq_zero h4 h2
    filter_upwards [h1] with x h6
    rw [← h6, h5]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] in
/-- A map whose derivative preserves the norm has a bijective derivative. -/
private theorem bijective_mfderiv_of_norm_eq {f : M → M} {x : M}
    (h : ∀ v : TangentSpace I x, ‖mfderiv I I f x v‖ = ‖v‖) :
    Function.Bijective (mfderiv I I f x) := by
  have h1 : Function.Injective (mfderiv I I f x).toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun v hv => norm_eq_zero.1 ((h v).symm.trans (by
      rw [show mfderiv I I f x v = 0 from hv, norm_zero]))
  exact ⟨h1, LinearMap.injective_iff_surjective (K := ℝ) (V := E).1 h1⟩

/-- **A flow of isometries with a bounded velocity acts trivially on the harmonic forms in `L²`.**
Here `Φ` is a map of class `C²` on `ℝ × M` with `Φ_0 = id`, all maps `Φ_t` are isometries which do
not increase the measure `μ`, and the velocity `∂Φ/∂t` is at most `c`. Then `Φ_t^* h = h` for all
`t` and every harmonic form `h` in `L²(μ)`. -/
theorem LpForm.mpullbackForm_flow_ae_eq_of_mem_harmonic (hμ : IsLocallyHaarOn I univ μ)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 Φ) (h0 : ∀ x, Φ (0, x) = x)
    (hiso : ∀ (t : ℝ) (x : M) (v : TangentSpace I x), ‖mfderiv I I (fun y => Φ (t, y)) x v‖ = ‖v‖)
    (hmap : ∀ t : ℝ, μ.map (fun x => Φ (t, x)) ≤ μ)
    (hc : ∀ (t : ℝ) (x : M),
      ‖(mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ (s, x)) t (1 : ℝ) : TangentSpace I (Φ (t, x)))‖ ≤ c)
    {h : LpForm I F n 2 μ} (hh : h ∈ harmonic I F μ univ 𝕜 n) (t : ℝ) :
    ∀ᵐ x ∂μ, mpullbackForm I I (fun x => Φ (t, x)) h x = h x := by
  -- the homotopy `Φ (s t, x)` for `s ∈ [0, 1]`
  let Ψ : ℝ × M → M := fun p => Φ (p.1 * t, p.2)
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 Ψ :=
    hΦ.comp ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd)
  have h2 (s : ℝ) (x : M) :
      (mfderiv 𝓘(ℝ, ℝ) I (fun s => Ψ (s, x)) s (1 : ℝ) : TangentSpace I (Φ (s * t, x))) =
        t • mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ (s, x)) (s * t) (1 : ℝ) := by
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s * t) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight t) :=
      ((hasFDerivAt_id s).smul_const t).hasMFDerivAt
    have h4 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => Φ (s, x)) (s * t) :=
      (hΦ.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable two_ne_zero _
    have h5 := (h4.hasMFDerivAt.comp s h3).mfderiv
    refine (congrArg (fun L : ℝ →L[ℝ] E => L 1) h5).trans ?_
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ (s, x)) (s * t)) (mul_comm (1 : ℝ) t)).trans
      ((mfderiv 𝓘(ℝ, ℝ) I (fun s => Φ (s, x)) (s * t)).map_smul_of_tower t (1 : ℝ))
  have h3 := mpullbackForm_ae_eq_of_mem_harmonic (Φ := Ψ) (c := ‖t‖₊ * c) hμ
    { isOpen_source := isOpen_univ
      isOpen_target := isOpen_univ
      exists_contMDiffOn := ⟨univ, isOpen_univ, subset_univ _, h1.contMDiffOn⟩
      mapsTo := mapsTo_univ _ _
      bijective := fun s _ x _ => bijective_mfderiv_of_norm_eq (hiso (s * t) x) }
    (fun x => by simp only [Ψ, zero_mul, h0]) (fun s _ => hiso (s * t)) (fun s _ => hmap (s * t))
    (fun s _ x => by
      rw [h2, norm_smul, NNReal.coe_mul, coe_nnNorm]
      exact mul_le_mul_of_nonneg_left (hc _ x) (norm_nonneg t)) hh
  simpa only [Ψ, one_mul] using h3

end isometries
