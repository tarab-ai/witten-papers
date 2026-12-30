/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.Codiff
import Geomlib.Manifold.L2.Comparison
import Geomlib.Operators.Exhaustion
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Forms with compact support in an open set

Let `O` be an open subset of a Riemannian manifold. The forms in `L²` with compact support in `O`
are not a closed subspace of `L²`; they are the union of the closed subspaces of the forms that
vanish outside a compact set `K ⊆ O`. On such forms the codifferential does not depend on a boundary
condition, and it does not enlarge the support. So one gets a complex, with the codifferential as
its operator; its cycles and boundaries are the coclosed and the coexact forms of this file. The
complex is dual to the complex of the forms that are locally in `L²` on `O`, with the exterior
derivative; see `Geomlib.Hodge.Duality`.

## Main definitions

* `LpForm.supportedIn`, `LpForm.compactlySupportedIn`: the forms in `L^p` that vanish outside the
  set `K`, and those that vanish outside some compact subset of `O`.
* `LpForm.compactCoclosed`, `LpForm.compactCoexact`: the forms `φ` with compact support in `O` and
  `δφ = 0`, and the forms `δψ`, where `ψ` has compact support in `O`. In degree 0 every form is
  coclosed.

## Main statements

* `IsOpen.exists_exhaustion`, `IsCompact.exists_cutoff`: exhaustions by compact sets and smooth
  cut-off functions.
* `LpForm.mem_graph_codiff_iff_of_isCompact`: for a form which vanishes outside a compact set, the
  weak codifferential is the codifferential as an operator in `L²`.
* `LpForm.mem_supportedIn_of_mem_graph_codiff`: `δ` does not enlarge the support.
* `LpForm.isClosed_compactCoclosed_inf`: the coclosed forms that vanish outside a compact subset of
  `O` are a closed subspace.
* `LpForm.exists_locMemLpFormOn_of_compatible`: gluing of forms given on an exhaustion.
* `MHasWeakExtDeriv.integral_formInner_codiff`: integration by parts, `⟨v, δψ⟩ = ⟨dv, ψ⟩`.
* `mhasWeakExtDeriv_iff_forall_codiff`: this formula characterizes the weak exterior derivative.
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ENNReal LinearPMap

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- An open subset `O` of a locally compact space with a countable basis is the union of an
increasing sequence of compact sets, each in the interior of the next one, and every compact subset
of `O` lies in one of them. -/
theorem IsOpen.exists_exhaustion {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] {O : Set X} (hO : IsOpen O) : ∃ K : ℕ →o Set X,
      (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ interior (K (n + 1))) ∧ (∀ n, K n ⊆ O) ∧
        ∀ L, IsCompact L → L ⊆ O → ∃ n, L ⊆ K n := by
  have := hO.locallyCompactSpace
  let K : CompactExhaustion O := default
  refine ⟨⟨fun n => (↑) '' K n, fun m n h => image_mono (K.subset h)⟩,
    fun n => (K.isCompact n).image continuous_subtypeVal, fun n => ?_, fun n => ?_,
    fun L hL hLO => ?_⟩
  · exact (image_mono (K.subset_interior_succ n)).trans
      (hO.isOpenEmbedding_subtypeVal.isOpenMap.image_interior_subset _)
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact
      (hO.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hL (by simpa))
    exact ⟨n, fun x hx => ⟨⟨x, hLO hx⟩, hn hx, rfl⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

theorem ContMDiff.mlocallyLipschitzOn {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {χ : M → ℝ} (h : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) {O : Set M} (hO : IsOpen O) :
    MLocallyLipschitzOn I O χ :=
  .of_contMDiffOn hO ((h.of_le (by simp)).contMDiffOn)

section topology

variable [IsManifold I ∞ M] [SecondCountableTopology M] [T2Space M]

variable (I) in
/-- **Cut-off functions**: for `K` compact and `O` open, `K ⊆ O`, there is a smooth function with
values in `[0, 1]` and compact support in `O` that is equal to `1` near `K`. -/
theorem IsCompact.exists_cutoff {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ ∀ x, χ x ∈ Icc 0 1 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨χ, h1, h2, h3⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hK.isClosed hKL
  have h4 : tsupport χ ⊆ L := closure_minimal (fun x hx => by_contra fun h => hx (h2 x h))
    hL.isClosed
  exact ⟨χ, χ.contMDiff, hL.of_isClosed_subset (isClosed_tsupport _) h4, h4.trans hLO, h1, h3⟩

end topology

variable [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {p : ℝ≥0∞} {μ : Measure M}
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {O U K L : Set M}

/-! ### The product with a cut-off function -/

section cutoff

variable [T2Space M] {χ : M → ℝ} {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

theorem LocMemLpFormOn.cutoff_smul (h : LocMemLpFormOn I ω p μ O)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O) :
    MemLpForm I (fun x => χ x • ω x) p μ :=
  (h.smul hχ.continuous.continuousOn).memLpForm hc hs (Eventually.of_forall fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])

theorem LocMemLpFormOn.cutoff_oneWedge (h : LocMemLpFormOn I ω p μ O) (hO : IsOpen O)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O) :
    MemLpForm I (fun x => oneWedge (mvfderiv I χ x) (ω x)) p μ :=
  (h.oneWedge_mvfderiv (hχ.mlocallyLipschitzOn hO) hO).memLpForm hc hs
    (Eventually.of_forall fun x hx => by
      rw [mvfderiv_eq_zero_of_notMem_tsupport hx]
      ext
      simp)

theorem LocMemLpFormOn.cutoff_curryLeft {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    (h : LocMemLpFormOn I ω p μ O) (hO : IsOpen O)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O) :
    MemLpForm I (fun x => (ω x).curryLeft (oneFormSharp (mvfderiv I χ x))) p μ :=
  (h.curryLeft_mvfderiv (hχ.mlocallyLipschitzOn hO) hO).memLpForm hc hs
    (Eventually.of_forall fun x hx => by
      rw [mvfderiv_eq_zero_of_notMem_tsupport hx]
      simp [oneFormSharp])

end cutoff

/-! ### Forms that vanish outside a set -/

namespace LpForm

section supportedIn

variable [Fact (1 ≤ p)] (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

variable (I F n p μ K) in
/-- The forms in `L^p` that vanish almost everywhere outside `K`. -/
def supportedIn : Submodule 𝕜 (LpForm I F n p μ) where
  carrier := {u | ∀ᵐ x ∂μ, x ∉ K → u x = 0}
  zero_mem' := coeFn_zero.mono fun _ hx _ => hx
  add_mem' {u v} hu hv := by
    filter_upwards [hu, hv, coeFn_add u v] with x h1 h2 h3 hx
    rw [h3, h1 hx, h2 hx, add_zero]
  smul_mem' c u hu := by
    filter_upwards [hu, coeFn_smul c u] with x h1 h2 hx
    rw [h2, h1 hx, smul_zero]

variable {𝕜} in
theorem mem_supportedIn_iff {u : LpForm I F n p μ} :
    u ∈ supportedIn I F n p μ K 𝕜 ↔ ∀ᵐ x ∂μ, x ∉ K → u x = 0 := Iff.rfl

variable {𝕜} in
theorem supportedIn_mono (h : K ⊆ L) : supportedIn I F n p μ K 𝕜 ≤ supportedIn I F n p μ L 𝕜 :=
  fun _ hu => mem_supportedIn_iff.2 <|
    (mem_supportedIn_iff.1 hu).mono fun _ hx hxL => hx fun hxK => hxL (h hxK)

variable (I F n p μ O) in
/-- **The forms in `L^p` with compact support in the open set `O`**: they vanish almost everywhere
outside a compact subset of `O`. -/
def compactlySupportedIn : Submodule 𝕜 (LpForm I F n p μ) where
  carrier := {u | ∃ K, IsCompact K ∧ K ⊆ O ∧ u ∈ supportedIn I F n p μ K 𝕜}
  zero_mem' := ⟨∅, isCompact_empty, empty_subset _, Submodule.zero_mem _⟩
  add_mem' := by
    rintro u v ⟨K, hK, hKO, hu⟩ ⟨L, hL, hLO, hv⟩
    exact ⟨K ∪ L, hK.union hL, union_subset hKO hLO, Submodule.add_mem _
      (supportedIn_mono subset_union_left hu) (supportedIn_mono subset_union_right hv)⟩
  smul_mem' := by
    rintro c u ⟨K, hK, hKO, hu⟩
    exact ⟨K, hK, hKO, Submodule.smul_mem _ c hu⟩

variable {𝕜}

theorem toLp_mem_supportedIn_iff {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : MemLpForm I ω p μ) :
    h.toLp ∈ supportedIn I F n p μ K 𝕜 ↔ ∀ᵐ x ∂μ, x ∉ K → ω x = 0 := by
  rw [mem_supportedIn_iff]
  refine eventually_congr ?_
  filter_upwards [coeFn_toLp h] with x hx
  rw [hx]

theorem mem_compactlySupportedIn_iff {u : LpForm I F n p μ} :
    u ∈ compactlySupportedIn I F n p μ O 𝕜 ↔
      ∃ K, IsCompact K ∧ K ⊆ O ∧ u ∈ supportedIn I F n p μ K 𝕜 := Iff.rfl

theorem compactlySupportedIn_mono (h : U ⊆ O) :
    compactlySupportedIn I F n p μ U 𝕜 ≤ compactlySupportedIn I F n p μ O 𝕜 := by
  rintro u ⟨K, hK, hKU, hu⟩
  exact ⟨K, hK, hKU.trans h, hu⟩

theorem supportedIn_le_compactlySupportedIn (hK : IsCompact K) (hKO : K ⊆ O) :
    supportedIn I F n p μ K 𝕜 ≤ compactlySupportedIn I F n p μ O 𝕜 :=
  fun _ hu => ⟨K, hK, hKO, hu⟩

@[simp]
theorem supportedIn_univ : supportedIn I F n p μ univ 𝕜 = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_supportedIn_iff.2 <|
    Eventually.of_forall fun x hx => (hx (mem_univ x)).elim

@[simp]
theorem supportedIn_empty : supportedIn I F n p μ ∅ 𝕜 = ⊥ := by
  refine eq_bot_iff.2 fun u hu => (Submodule.mem_bot 𝕜).2 (ext ?_)
  filter_upwards [mem_supportedIn_iff.1 hu, coeFn_zero (I := I) (F := F) (n := n) (p := p) (μ := μ)]
    with x hx h0
  rw [hx (notMem_empty x), h0]

@[simp]
theorem compactlySupportedIn_empty : compactlySupportedIn I F n p μ ∅ 𝕜 = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro u ⟨K, -, hK, hu⟩
  rwa [subset_empty_iff.1 hK, supportedIn_empty] at hu

theorem supportedIn_inf : supportedIn I F n p μ K 𝕜 ⊓ supportedIn I F n p μ L 𝕜 =
    supportedIn I F n p μ (K ∩ L) 𝕜 := by
  refine le_antisymm (fun u hu => ?_)
    (le_inf (supportedIn_mono inter_subset_left) (supportedIn_mono inter_subset_right))
  rw [mem_supportedIn_iff]
  filter_upwards [mem_supportedIn_iff.1 hu.1, mem_supportedIn_iff.1 hu.2] with x h1 h2 hx
  by_cases hxK : x ∈ K
  · exact h2 fun hxL => hx ⟨hxK, hxL⟩
  · exact h1 hxK

/-- The forms that vanish outside a measurable set are a closed subspace. -/
theorem isClosed_supportedIn (hK : MeasurableSet K) :
    IsClosed (supportedIn I F n p μ K 𝕜 : Set (LpForm I F n p μ)) := by
  let R := ofMeasureLE (I := I) (F := F) (n := n) (p := p) 𝕜
    (Measure.restrict_le_self (μ := μ) (s := Kᶜ))
  have h : (supportedIn I F n p μ K 𝕜 : Set (LpForm I F n p μ)) = R ⁻¹' {0} := by
    ext u
    rw [mem_preimage, mem_singleton_iff, ext_iff, SetLike.mem_coe, mem_supportedIn_iff]
    have h1 : (∀ᵐ x ∂μ, x ∉ K → u x = 0) ↔ ∀ᵐ x ∂(μ.restrict Kᶜ), u x = 0 :=
      (ae_restrict_iff' hK.compl).symm
    rw [h1]
    refine eventually_congr ?_
    filter_upwards [coeFn_ofMeasureLE 𝕜 (Measure.restrict_le_self (μ := μ) (s := Kᶜ)) u,
      coeFn_zero (I := I) (F := F) (n := n) (p := p) (μ := μ.restrict Kᶜ)] with x h2 h3
    rw [h2, h3]
  rw [h]
  exact isClosed_singleton.preimage R.continuous

variable (I F n p μ 𝕜) in
/-- The subspaces of forms which vanish outside the members of an increasing sequence of sets. -/
def supportedInHom (K : ℕ →o Set M) : ℕ →o Submodule 𝕜 (LpForm I F n p μ) where
  toFun j := supportedIn I F n p μ (K j) 𝕜
  monotone' _ _ h := supportedIn_mono (K.monotone h)

theorem mem_compactlySupportedIn_iff_exists_nat {K : ℕ →o Set M} (hK : ∀ j, IsCompact (K j))
    (hKO : ∀ j, K j ⊆ O) (h : ∀ L, IsCompact L → L ⊆ O → ∃ j, L ⊆ K j) {u : LpForm I F n p μ} :
    u ∈ compactlySupportedIn I F n p μ O 𝕜 ↔ ∃ j, u ∈ supportedInHom I F n p μ 𝕜 K j := by
  constructor
  · rintro ⟨L, hL, hLO, hu⟩
    obtain ⟨j, hj⟩ := h L hL hLO
    exact ⟨j, supportedIn_mono hj hu⟩
  · rintro ⟨j, hu⟩
    exact ⟨K j, hK j, hKO j, hu⟩

end supportedIn

end LpForm

section orthogonal

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- **The orthogonal complement** of the forms that vanish outside `K` consists of the forms that
vanish on `K`. -/
theorem LpForm.orthogonal_supportedIn (hK : MeasurableSet K) :
    (supportedIn I F n 2 μ K 𝕜)ᗮ = supportedIn I F n 2 μ Kᶜ 𝕜 := by
  ext u
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    have h1 := u.memLpForm.indicator_smul hK
    have h2 := h h1.toLp ((toLp_mem_supportedIn_iff h1).2 (Eventually.of_forall fun x hx => by
      rw [indicator_of_notMem hx, zero_smul]))
    have h3 : inner 𝕜 h1.toLp h1.toLp = inner 𝕜 h1.toLp u := by
      rw [inner_def, inner_def]
      refine integral_congr_ae ((coeFn_toLp h1).mono fun x hx => ?_)
      dsimp only
      by_cases hxK : x ∈ K
      · rw [hx, indicator_of_mem hxK, one_smul]
      · rw [hx, indicator_of_notMem hxK, zero_smul, formInner_zero_left, formInner_zero_left]
    rw [h2, inner_self_eq_zero, ← toLp_zero, MemLpForm.toLp_eq_toLp_iff] at h3
    refine mem_supportedIn_iff.2 (h3.mono fun x hx hxK => ?_)
    rwa [indicator_of_mem (notMem_compl_iff.1 hxK), one_smul] at hx
  · intro h v hv
    rw [inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [mem_supportedIn_iff.1 h, mem_supportedIn_iff.1 hv] with x h1 h2
    by_cases hxK : x ∈ K
    · rw [h1 (notMem_compl_iff.2 hxK), formInner_zero_right, Pi.zero_apply]
    · rw [h2 hxK, formInner_zero_left, Pi.zero_apply]

end orthogonal

/-! ### Weak derivatives and cut-off functions -/

section weak

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [T2Space M] {χ : M → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [MeasurableSpace E]
  [BorelSpace E] [T2Space M] in
theorem mvfderiv_eq_zero_of_eventually_eq_one {x : M} (h : ∀ᶠ y in 𝓝 x, χ y = 1) :
    mvfderiv I χ x = 0 :=
  IsLocalExtr.mvfderiv_eq_zero (Or.inr (h.mono fun y hy => by rw [hy, h.self_of_nhds]))

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- **The product of a form on `O` with a smooth function `χ` with compact support in `O`** has a
weak exterior derivative on the whole of `M`. -/
theorem MHasWeakExtDeriv.cutoff_smul {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv I O ω η)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ O) :
    MHasWeakExtDeriv I univ (fun x => χ x • ω x)
      (fun x => oneWedge (mvfderiv I χ x) (ω x) + χ x • η x) := by
  refine .of_locally isOpen_univ fun x _ => ?_
  by_cases hx : x ∈ tsupport χ
  · exact ⟨O, hs hx, h.lipschitz_smul (hχ.mlocallyLipschitzOn h.isOpen)⟩
  · refine ⟨(tsupport χ)ᶜ, hx, (MHasWeakExtDeriv.zero (isClosed_tsupport χ).isOpen_compl).congr
      (fun y hy => ?_) fun y hy => ?_⟩
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, mvfderiv_eq_zero_of_notMem_tsupport hy]
      ext
      simp

omit [CompleteSpace F] in
/-- A weak codifferential on `O` of a form with compact support in `O` is one on `M`. -/
theorem MHasWeakCodiff.of_isCompact {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    {ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (h : MHasWeakCodiff I O μ ω ζ)
    (hμ : IsLocallyHaarOn I univ μ) (hK : IsCompact K) (hKO : K ⊆ O)
    (h0 : ∀ᵐ x ∂μ, x ∉ K → ω x = 0) (h0' : ∀ᵐ x ∂μ, x ∉ K → ζ x = 0) :
    MHasWeakCodiff I univ μ ω ζ := by
  refine .of_locally hμ fun x _ => ?_
  by_cases hx : x ∈ K
  · exact ⟨O, hKO hx, h⟩
  · have h1 : MHasWeakCodiff I Kᶜ μ (fun x => (0 : TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F))
        fun x => (0 : TangentSpace I x [⋀^Fin n]→L[ℝ] F) :=
      ⟨hK.isClosed.isOpen_compl, LocMemLpFormOn.zero, LocMemLpFormOn.zero, fun α _ => by
        simp [formInner]⟩
    exact ⟨Kᶜ, hx, h1.congr_ae (h0.mono fun y hy hyK => (hy hyK).symm)
      (h0'.mono fun y hy hyK => (hy hyK).symm)⟩

end weak

/-! ### The codifferential of forms with compact support -/

namespace LpForm

section codiff

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [T2Space M] {𝕜 : Type*} [RCLike 𝕜]
  [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- The graph of the codifferential on `L²`, by the defining formula. -/
theorem mem_graph_codiff_iff_inner (hμ : IsLocallyHaarOn I O μ) {φ : LpForm I F (n + 1) 2 μ}
    {ζ : LpForm I F n 2 μ} : (φ, ζ) ∈ (codiff I F n μ O 𝕜).graph ↔
      ∀ (α : LpForm I F n 2 μ) (β : LpForm I F (n + 1) 2 μ), MHasWeakExtDeriv I O α β →
        inner 𝕜 β φ = inner 𝕜 α ζ := by
  refine (LinearPMap.mem_graph_adjoint_iff (T := extDeriv I F n 2 μ O 𝕜)
    (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)).trans ⟨fun h α β hαβ => ?_, fun h α => ?_⟩
  · obtain ⟨u, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1
      ((mem_graph_extDeriv_iff (𝕜 := 𝕜) hμ).2 hαβ)
    exact h u
  · exact h _ _ (mhasWeakExtDeriv_extDeriv hμ α)

theorem mem_graph_adjoint_extDerivMin_iff_inner (hμ : IsLocallyHaarOn I O μ)
    {φ : LpForm I F (n + 1) 2 μ} {ζ : LpForm I F n 2 μ}
    (h : (φ, ζ) ∈ (extDerivMin I F n 2 μ O 𝕜)†.graph) {α : LpForm I F n 2 μ}
    {β : LpForm I F (n + 1) 2 μ} (hαβ : (α, β) ∈ (extDerivMin I F n 2 μ O 𝕜).graph) :
    inner 𝕜 β φ = inner 𝕜 α ζ := by
  obtain ⟨u, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hαβ
  exact (LinearPMap.mem_graph_adjoint_iff (T := extDerivMin I F n 2 μ O 𝕜)
    (dense_domain_extDerivMin hμ ENNReal.ofNat_ne_top)).1 h u

/-- **For forms with compact support the weak codifferential is the codifferential on `L²`**, that
is, the adjoint of the maximal exterior derivative. No completeness of the metric is assumed. -/
theorem mem_graph_codiff_iff_of_isCompact (hμ : IsLocallyHaarOn I O μ) (hK : IsCompact K)
    (hKO : K ⊆ O) {φ : LpForm I F (n + 1) 2 μ} (hφ : φ ∈ supportedIn I F (n + 1) 2 μ K 𝕜)
    {ζ : LpForm I F n 2 μ} : (φ, ζ) ∈ (codiff I F n μ O 𝕜).graph ↔ MHasWeakCodiff I O μ φ ζ := by
  constructor
  · intro h
    obtain ⟨v, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 h
    dsimp only at h1 h2
    rw [← h1, ← h2]
    exact mhasWeakCodiff_codiff hμ v
  · intro h
    have hζ := h.ae_eq_zero_of_notMem hμ hK.isClosed (mem_supportedIn_iff.1 hφ)
    refine (mem_graph_codiff_iff_inner hμ).2 fun α β hαβ => ?_
    obtain ⟨χ, hχ, hc, hs, h1, -⟩ := hK.exists_cutoff I hμ.isOpen hKO
    have h2 := (α.memLpForm.locMemLpFormOn O).cutoff_smul hχ hc hs
    have h3 := ((α.memLpForm.locMemLpFormOn O).cutoff_oneWedge hμ.isOpen hχ hc hs).add
      ((β.memLpForm.locMemLpFormOn O).cutoff_smul hχ hc hs)
    have h4 : (h2.toLp, h3.toLp) ∈ (extDerivMin I F n 2 μ O 𝕜).graph := by
      refine mem_graph_extDerivMin_of_compact hμ ENNReal.ofNat_ne_top (toLp_mem_graph_extDeriv hμ
        (hαβ.lipschitz_smul (hχ.mlocallyLipschitzOn hμ.isOpen)) h2 h3) hc hs ?_
      filter_upwards [coeFn_toLp h2] with x hx hx'
      rw [hx, image_eq_zero_of_notMem_tsupport hx', zero_smul]
    have h5 := mem_graph_adjoint_extDerivMin_iff_inner hμ
      ((mem_graph_adjoint_extDerivMin_iff (𝕜 := 𝕜) hμ).2 h) h4
    have h6 (x) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, χ y = 1 := h1.filter_mono (nhds_le_nhdsSet hx)
    have h7 : inner 𝕜 h3.toLp φ = inner 𝕜 β φ := by
      rw [inner_def, inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_toLp h3, mem_supportedIn_iff.1 hφ] with x hx hx'
      by_cases hxK : x ∈ K
      · rw [hx, mvfderiv_eq_zero_of_eventually_eq_one (h6 x hxK), (h6 x hxK).self_of_nhds]
        congr 1
        ext
        simp
      · simp [hx' hxK, formInner]
    have h8 : inner 𝕜 h2.toLp ζ = inner 𝕜 α ζ := by
      rw [inner_def, inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_toLp h2, hζ] with x hx hx'
      by_cases hxK : x ∈ K
      · rw [hx, (h6 x hxK).self_of_nhds, one_smul]
      · simp [hx' hxK, formInner]
    rw [← h7, ← h8, h5]

/-- **The product rule** `δ(χ φ) = χ δφ - ι_{∇χ} φ` for a smooth function `χ`, if the product `χ φ`
has compact support. -/
theorem smul_mem_graph_codiff (hμ : IsLocallyHaarOn I univ μ) {φ : LpForm I F (n + 1) 2 μ}
    {ζ : LpForm I F n 2 μ} (h : MHasWeakCodiff I univ μ φ ζ) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hK : IsCompact K) (h0 : ∀ᵐ x ∂μ, x ∉ K → χ x • φ x = 0)
    (h1 : MemLpForm I (fun x => χ x • φ x) 2 μ)
    (h2 : MemLpForm I (fun x => χ x • ζ x - (φ x).curryLeft (oneFormSharp (mvfderiv I χ x))) 2 μ) :
    (h1.toLp, h2.toLp) ∈ (codiff I F n μ univ 𝕜).graph := by
  have h3 := h.lipschitz_smul hμ (φ.memLpForm.locMemLpFormOn univ)
    (ζ.memLpForm.locMemLpFormOn univ) (hχ.mlocallyLipschitzOn isOpen_univ)
  exact (mem_graph_codiff_iff_of_isCompact hμ hK (subset_univ K)
    ((toLp_mem_supportedIn_iff h1).2 h0)).2 (h3.congr_ae
      ((coeFn_toLp h1).mono fun x hx _ => hx.symm) ((coeFn_toLp h2).mono fun x hx _ => hx.symm))

/-- The codifferential of a form that vanishes outside a compact set `K` vanishes outside `K`. -/
theorem mem_supportedIn_of_mem_graph_codiff (hμ : IsLocallyHaarOn I univ μ) (hK : IsCompact K)
    {φ : LpForm I F (n + 1) 2 μ} {ζ : LpForm I F n 2 μ}
    (h : (φ, ζ) ∈ (codiff I F n μ univ 𝕜).graph) (hφ : φ ∈ supportedIn I F (n + 1) 2 μ K 𝕜) :
    ζ ∈ supportedIn I F n 2 μ K 𝕜 :=
  ((mem_graph_codiff_iff_of_isCompact hμ hK (subset_univ K) hφ).1 h).ae_eq_zero_of_notMem hμ
    hK.isClosed hφ

end codiff

section spaces

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] {𝕜 : Type*} [RCLike 𝕜]
  [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-! ### Coclosed and coexact forms with compact support -/

variable (I F μ O 𝕜) in
/-- **The coclosed forms in `L²` with compact support in `O`.** In degree zero this is no condition
on the derivative. -/
noncomputable def compactCoclosed : ∀ n : ℕ, Submodule 𝕜 (LpForm I F n 2 μ)
  | 0 => compactlySupportedIn I F 0 2 μ O 𝕜
  | n + 1 => compactlySupportedIn I F (n + 1) 2 μ O 𝕜 ⊓ (codiff I F n μ univ 𝕜).ker

variable (I F μ O 𝕜 n) in
/-- **The forms `δψ`**, where `ψ` is a form in the domain of the codifferential on `L²` with compact
support in `O`. -/
noncomputable def compactCoexact : Submodule 𝕜 (LpForm I F n 2 μ) where
  carrier := {φ | ∃ ψ ∈ compactlySupportedIn I F (n + 1) 2 μ O 𝕜,
    (ψ, φ) ∈ (codiff I F n μ univ 𝕜).graph}
  zero_mem' := ⟨0, Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' := by
    rintro φ φ' ⟨ψ, h1, h2⟩ ⟨ψ', h1', h2'⟩
    exact ⟨ψ + ψ', Submodule.add_mem _ h1 h1', Submodule.add_mem _ h2 h2'⟩
  smul_mem' := by
    rintro c φ ⟨ψ, h1, h2⟩
    exact ⟨c • ψ, Submodule.smul_mem _ c h1, Submodule.smul_mem _ c h2⟩

theorem mem_compactCoexact_iff {φ : LpForm I F n 2 μ} : φ ∈ compactCoexact I F n μ O 𝕜 ↔
    ∃ ψ ∈ compactlySupportedIn I F (n + 1) 2 μ O 𝕜, (ψ, φ) ∈ (codiff I F n μ univ 𝕜).graph :=
  Iff.rfl

theorem compactCoclosed_zero :
    compactCoclosed I F μ O 𝕜 0 = compactlySupportedIn I F 0 2 μ O 𝕜 := rfl

theorem mem_compactCoclosed_succ_iff {φ : LpForm I F (n + 1) 2 μ} :
    φ ∈ compactCoclosed I F μ O 𝕜 (n + 1) ↔ φ ∈ compactlySupportedIn I F (n + 1) 2 μ O 𝕜 ∧
      (φ, (0 : LpForm I F n 2 μ)) ∈ (codiff I F n μ univ 𝕜).graph :=
  and_congr_right' LinearPMap.mem_ker_iff_mem_graph

theorem compactCoclosed_le : ∀ n : ℕ,
    compactCoclosed I F μ O 𝕜 n ≤ compactlySupportedIn I F n 2 μ O 𝕜
  | 0 => le_rfl
  | _ + 1 => inf_le_left

theorem compactCoclosed_mono (h : U ⊆ O) : ∀ n : ℕ,
    compactCoclosed I F μ U 𝕜 n ≤ compactCoclosed I F μ O 𝕜 n
  | 0 => compactlySupportedIn_mono h
  | _ + 1 => inf_le_inf_right _ (compactlySupportedIn_mono h)

theorem compactCoexact_mono (h : U ⊆ O) :
    compactCoexact I F n μ U 𝕜 ≤ compactCoexact I F n μ O 𝕜 := by
  rintro φ ⟨ψ, h1, h2⟩
  exact ⟨ψ, compactlySupportedIn_mono h h1, h2⟩

/-- The coexact forms as the range of the codifferential on an increasing sequence of subspaces. -/
theorem compactCoexact_eq_rangeOn {K : ℕ →o Set M} (hK : ∀ j, IsCompact (K j))
    (hKO : ∀ j, K j ⊆ O) (h : ∀ L, IsCompact L → L ⊆ O → ∃ j, L ⊆ K j) :
    compactCoexact I F n μ O 𝕜 =
      (codiff I F n μ univ 𝕜).rangeOn (supportedInHom I F (n + 1) 2 μ 𝕜 K) := by
  ext φ
  constructor
  · rintro ⟨ψ, h1, h2⟩
    obtain ⟨j, hj⟩ := (mem_compactlySupportedIn_iff_exists_nat hK hKO h).1 h1
    obtain ⟨v, rfl, h3⟩ := (LinearPMap.mem_graph_iff _).1 h2
    exact ⟨j, v, hj, h3⟩
  · rintro ⟨j, v, hj, rfl⟩
    exact ⟨v, (mem_compactlySupportedIn_iff_exists_nat hK hKO h).2 ⟨j, hj⟩,
      LinearPMap.mem_graph _ v⟩

variable [T2Space M]

/-- **Coexact forms are coclosed**, for compact supports in `O`. -/
theorem compactCoexact_le (hμ : IsLocallyHaarOn I univ μ) : ∀ n : ℕ,
    compactCoexact I F n μ O 𝕜 ≤ compactCoclosed I F μ O 𝕜 n := by
  have key (n : ℕ) : compactCoexact I F n μ O 𝕜 ≤ compactlySupportedIn I F n 2 μ O 𝕜 := by
    rintro φ ⟨ψ, ⟨K, hK, hKO, hψ⟩, h⟩
    exact ⟨K, hK, hKO, mem_supportedIn_of_mem_graph_codiff hμ hK h hψ⟩
  rintro (_ | n)
  · exact key 0
  · refine le_inf (key (n + 1)) ?_
    rintro φ ⟨ψ, -, h⟩
    obtain ⟨v, -, rfl⟩ := (LinearPMap.mem_graph_iff _).1 h
    exact codiff_mem_ker_codiff hμ v

/-- The coclosed forms that vanish outside a fixed compact subset of `O` are a closed subspace. -/
theorem isClosed_compactCoclosed_inf (hμ : IsLocallyHaarOn I univ μ) (hK : IsCompact K)
    (hKO : K ⊆ O) : ∀ n : ℕ, IsClosed ((compactCoclosed I F μ O 𝕜 n ⊓
      supportedIn I F n 2 μ K 𝕜 : Submodule 𝕜 (LpForm I F n 2 μ)) : Set (LpForm I F n 2 μ))
  | 0 => by
    rw [compactCoclosed_zero, inf_eq_right.2 (supportedIn_le_compactlySupportedIn hK hKO)]
    exact isClosed_supportedIn hK.measurableSet
  | n + 1 => by
    rw [compactCoclosed, inf_right_comm,
      inf_eq_right.2 (supportedIn_le_compactlySupportedIn hK hKO)]
    exact (isClosed_supportedIn hK.measurableSet).inter
      (LinearPMap.isClosed_ker (isClosed_codiff hμ))

end spaces

end LpForm

/-! ### The weak exterior derivative by duality -/

section duality

/-- **Gluing.** Let `K 0 ⊆ K 1 ⊆ …` be sets such that every compact subset of `O` lies in one of
them. Forms `v j` in `L^p` with `v (j + 1) = v j` almost everywhere on `K j` are the restrictions of
one form which is locally in `L^p` on `O`. -/
theorem LpForm.exists_locMemLpFormOn_of_compatible [Fact (1 ≤ p)] {K : ℕ →o Set M}
    (h : ∀ L, IsCompact L → L ⊆ O → ∃ j, L ⊆ K j) [T2Space M] {v : ℕ → LpForm I F n p μ}
    (hv : ∀ j, ∀ᵐ x ∂μ, x ∈ K j → v (j + 1) x = v j x) :
    ∃ w : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, LocMemLpFormOn I w p μ O ∧
      ∀ j, ∀ᵐ x ∂μ, x ∈ K j → w x = v j x := by
  classical
  let w : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F := fun x =>
    if hx : ∃ j, x ∈ K j then v (Nat.find hx) x else 0
  have h1 : ∀ᵐ x ∂μ, ∀ j, x ∈ K j → w x = v j x := by
    filter_upwards [ae_all_iff.2 hv] with x hx j hj
    have h2 (i k : ℕ) (hi : x ∈ K i) : v (i + k) x = v i x := by
      induction k with
      | zero => rfl
      | succ k ih => rw [← add_assoc, hx _ (K.monotone (Nat.le_add_right i k) hi), ih]
    have h3 : ∃ j, x ∈ K j := ⟨j, hj⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.find_min' h3 hj)
    simp only [w, dite_eq_left h3]
    rw [← h2 _ k (Nat.find_spec h3), ← hk]
  refine ⟨w, fun L hLO hL => ?_, fun j => h1.mono fun x hx => hx j⟩
  obtain ⟨j, hj⟩ := h L hL hLO
  refine ((v j).memLpForm.restrict L).congr_ae ((ae_restrict_iff' hL.measurableSet).2 ?_)
  exact h1.mono fun x hx hxL => (hx j (hj hxL)).symm

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [T2Space M] {𝕜 : Type*} [RCLike 𝕜]
  [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
  {u : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [T2Space M] in
/-- A real factor can be moved to the other side of the pointwise inner product. -/
theorem formInner_smul_comm_real {x : M} (r : ℝ) (α β : TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    formInner 𝕜 (r • α) β = formInner 𝕜 α (r • β) := by
  have h (γ : TangentSpace I x [⋀^Fin n]→L[ℝ] F) : r • γ = (r : 𝕜) • γ := by
    ext w
    exact (algebraMap_smul 𝕜 r (γ w)).symm
  rw [h, h, formInner_smul_left, formInner_smul_right, RCLike.conj_ofReal]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [T2Space M] in
/-- In the integral `∫ ⟨ω, φ⟩` only the values of `ω` where `φ` is not zero matter. -/
theorem LpForm.integral_formInner_congr_left {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {φ : LpForm I F n 2 μ} (hφ : φ ∈ LpForm.supportedIn I F n 2 μ K 𝕜)
    (h : ∀ᵐ x ∂μ, x ∈ K → ω x = ω' x) :
    ∫ x, formInner 𝕜 (ω x) (φ x) ∂μ = ∫ x, formInner 𝕜 (ω' x) (φ x) ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [h, LpForm.mem_supportedIn_iff.1 hφ] with x h1 h2
  by_cases hx : x ∈ K
  · rw [h1 hx]
  · rw [h2 hx, formInner_zero_right, formInner_zero_right]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [T2Space M] in
/-- The inner product of a form which is locally in `L²` on `O` with a form with compact support in
`O` is integrable. -/
theorem LpForm.integrable_formInner_of_mem {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hω : LocMemLpFormOn I ω 2 μ O) {φ : LpForm I F n 2 μ}
    (hφ : φ ∈ compactlySupportedIn I F n 2 μ O 𝕜) :
    Integrable (fun x => formInner 𝕜 (ω x) (φ x)) μ := by
  obtain ⟨K, hK, hKO, hφK⟩ := hφ
  have h := (RCLike.conjCLE (K := 𝕜)).integrable_comp_iff.2
    (hω.integrable_formInner 𝕜 φ.memLpForm hK hKO hφK)
  exact h.congr (Eventually.of_forall fun x => formInner_conj_symm (𝕜 := 𝕜) (ω x) (φ x))

/-- **Integration by parts**: `⟨v, δψ⟩ = ⟨dv, ψ⟩`, if `v` and `dv` are locally in `L²` on `O` and
`ψ` is a form in the domain of the codifferential with compact support in `O`. -/
theorem MHasWeakExtDeriv.integral_formInner_codiff (h : MHasWeakExtDeriv I O v u)
    (hμ : IsLocallyHaarOn I univ μ) (hv : LocMemLpFormOn I v 2 μ O) (hu : LocMemLpFormOn I u 2 μ O)
    {ψ : LpForm I F (n + 1) 2 μ} {ζ : LpForm I F n 2 μ}
    (hψ : ψ ∈ LpForm.compactlySupportedIn I F (n + 1) 2 μ O 𝕜)
    (hg : (ψ, ζ) ∈ (LpForm.codiff I F n μ univ 𝕜).graph) :
    ∫ x, formInner 𝕜 (v x) (ζ x) ∂μ = ∫ x, formInner 𝕜 (u x) (ψ x) ∂μ := by
  obtain ⟨K, hK, hKO, hψK⟩ := hψ
  obtain ⟨χ, hχ, hc, hs, h1, -⟩ := hK.exists_cutoff I h.isOpen hKO
  have h6 (x) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, χ y = 1 := h1.filter_mono (nhds_le_nhdsSet hx)
  have h2 := hv.cutoff_smul hχ hc hs
  have h3 := (hv.cutoff_oneWedge h.isOpen hχ hc hs).add (hu.cutoff_smul hχ hc hs)
  have h4 := (LpForm.mem_graph_codiff_iff_inner hμ).1 hg h2.toLp h3.toLp
    ((h.cutoff_smul hχ hs).congr_ae hμ subset_rfl
      ((LpForm.coeFn_toLp h2).mono fun x hx _ => hx.symm)
      ((LpForm.coeFn_toLp h3).mono fun x hx _ => hx.symm))
  rw [LpForm.inner_def, LpForm.inner_def] at h4
  refine Eq.trans ?_ (h4.symm.trans ?_)
  · refine LpForm.integral_formInner_congr_left
      (LpForm.mem_supportedIn_of_mem_graph_codiff hμ hK hg hψK) ?_
    filter_upwards [LpForm.coeFn_toLp h2] with x hx hxK
    rw [hx, (h6 x hxK).self_of_nhds, one_smul]
  · refine LpForm.integral_formInner_congr_left hψK ?_
    filter_upwards [LpForm.coeFn_toLp h3] with x hx hxK
    rw [hx, mvfderiv_eq_zero_of_eventually_eq_one (h6 x hxK), (h6 x hxK).self_of_nhds]
    ext
    simp

/-- **The weak exterior derivative by duality.** Let `v` and `u` be locally in `L²` on the open set
`O`. Then `dv = u` weakly on `O` if and only if `⟨v, δψ⟩ = ⟨u, ψ⟩` for all forms `ψ` in the domain
of the codifferential on `L²` with compact support in `O`. -/
theorem mhasWeakExtDeriv_iff_forall_codiff (𝕜 : Type*) [RCLike 𝕜]
    [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (hμ : IsLocallyHaarOn I univ μ) (hO : IsOpen O)
    (hv : LocMemLpFormOn I v 2 μ O) (hu : LocMemLpFormOn I u 2 μ O) :
    MHasWeakExtDeriv I O v u ↔ ∀ ψ ∈ LpForm.compactlySupportedIn I F (n + 1) 2 μ O 𝕜,
      ∀ ζ : LpForm I F n 2 μ, (ψ, ζ) ∈ (LpForm.codiff I F n μ univ 𝕜).graph →
        ∫ x, formInner 𝕜 (v x) (ζ x) ∂μ = ∫ x, formInner 𝕜 (u x) (ψ x) ∂μ := by
  refine ⟨fun h ψ hψ ζ hg => h.integral_formInner_codiff hμ hv hu hψ hg, fun h => ?_⟩
  refine .of_locally hO fun x hx => ?_
  obtain ⟨χ, hχ, hc, hs, h1, -⟩ := (isCompact_singleton (x := x)).exists_cutoff I hO
    (singleton_subset_iff.2 hx)
  rw [nhdsSet_singleton] at h1
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 h1
  have h2 := hv.cutoff_smul hχ hc hs
  have h3 := (hv.cutoff_oneWedge hO hχ hc hs).add (hu.cutoff_smul hχ hc hs)
  suffices H : (h2.toLp, h3.toLp) ∈ (LpForm.extDeriv I F n 2 μ univ 𝕜).graph by
    refine ⟨V, hxV, ((((LpForm.mem_graph_extDeriv_iff hμ).1 H).congr_ae hμ subset_rfl
      ((LpForm.coeFn_toLp h2).mono fun x hx _ => hx)
      ((LpForm.coeFn_toLp h3).mono fun x hx _ => hx)).mono (subset_univ V) hVo).congr
      (fun y hy => ?_) fun y hy => ?_⟩
    · rw [hV y hy, one_smul]
    · rw [hV y hy, mvfderiv_eq_zero_of_eventually_eq_one (eventually_nhds_iff.2 ⟨V, hV, hVo, hy⟩)]
      ext
      simp
  rw [← LpForm.adjoint_codiff hμ]
  refine (LinearPMap.mem_graph_adjoint_iff (T := LpForm.codiff I F n μ univ 𝕜)
    (LpForm.dense_domain_codiff hμ)).2 fun ψ => ?_
  -- the product `χ ψ` is a form with compact support in `O`
  have hw := LpForm.mhasWeakCodiff_codiff hμ ψ
  set ψ₀ : LpForm I F (n + 1) 2 μ := (ψ : LpForm I F (n + 1) 2 μ) with hψ₀
  set ζ : LpForm I F n 2 μ := LpForm.codiff I F n μ univ 𝕜 ψ with hζ
  have hψO := ψ₀.memLpForm.locMemLpFormOn O
  have h4 := hψO.cutoff_smul hχ hc hs
  have h5 := ((ζ.memLpForm.locMemLpFormOn O).cutoff_smul hχ hc hs).sub
    (hψO.cutoff_curryLeft hO hχ hc hs)
  have h0 : ∀ᵐ x ∂μ, x ∉ tsupport χ → χ x • ψ₀ x = 0 := Eventually.of_forall fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have h6 := h h4.toLp ⟨tsupport χ, hc, hs, (LpForm.toLp_mem_supportedIn_iff h4).2 h0⟩ h5.toLp
    (LpForm.smul_mem_graph_codiff hμ hw hχ hc h0 h4 h5)
  have h7 : ∫ x, formInner 𝕜 (v x) (h5.toLp x) ∂μ = ∫ x, (formInner 𝕜 (χ x • v x) (ζ x) -
      formInner 𝕜 (oneWedge (mvfderiv I χ x) (v x)) (ψ₀ x)) ∂μ := by
    refine integral_congr_ae ((LpForm.coeFn_toLp h5).mono fun x hx => ?_)
    dsimp only
    rw [hx, formInner_sub_right, formInner_smul_comm_real,
      formInner_oneWedge fun w => (inner_oneFormSharp (mvfderiv I χ x) w).symm]
  have h8 : ∫ x, formInner 𝕜 (u x) (h4.toLp x) ∂μ = ∫ x, formInner 𝕜 (χ x • u x) (ψ₀ x) ∂μ := by
    refine integral_congr_ae ((LpForm.coeFn_toLp h4).mono fun x hx => ?_)
    dsimp only
    rw [hx, formInner_smul_comm_real]
  have h9 := h2.integrable_formInner 𝕜 ζ.memLpForm
  have h10 := (hv.cutoff_oneWedge hO hχ hc hs).integrable_formInner 𝕜 ψ₀.memLpForm
  have h11 := (hu.cutoff_smul hχ hc hs).integrable_formInner 𝕜 ψ₀.memLpForm
  rw [h7, h8, integral_sub h9 h10, sub_eq_iff_eq_add'] at h6
  rw [← inner_conj_symm, ← inner_conj_symm (𝕜 := 𝕜) ψ₀]
  refine congrArg _ ?_
  rw [LpForm.inner_def, LpForm.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (h6.trans ((integral_add h10 h11).symm.trans
    (integral_congr_ae ?_)))
  · filter_upwards [LpForm.coeFn_toLp h2] with x hx
    rw [hx]
  · filter_upwards [LpForm.coeFn_toLp h3] with x hx
    rw [hx, formInner_add_left]

end duality

/-! ### Degree zero -/

section degreeZero

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F]

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- The pointwise inner product of functions, as forms of degree 0. -/
theorem formInner_degree_zero {x : M} (α β : TangentSpace I x [⋀^Fin 0]→L[ℝ] F) :
    formInner 𝕜 α β = inner 𝕜 (α 0) (β 0) := by
  rw [formInner, Fintype.sum_unique, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
  exact congrArg₂ _ (congrArg α (Subsingleton.elim _ _)) (congrArg β (Subsingleton.elim _ _))

variable [IsScalarTower ℝ 𝕜 F] [T2Space M] [MeasurableSpace E] [BorelSpace E]

omit [T2Space M] in
/-- A form of degree 0 with compact support is an integrable function. -/
theorem LpForm.integrable_degree_zero (hμ : IsLocallyHaarOn I univ μ)
    {φ : LpForm I F 0 2 μ} (hφ : φ ∈ compactlySupportedIn I F 0 2 μ O 𝕜) :
    Integrable (fun x => φ x 0) μ := by
  obtain ⟨K, hK, -, hφK⟩ := hφ
  have : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_restrict.2 (hμ.measure_lt_top_of_isCompact hK (subset_univ K)).ne
  have h1 : mzeroForm I (fun x => φ x 0) = φ := funext fun x =>
    ContinuousAlternatingMap.ext fun _ => congrArg (φ x) (Subsingleton.elim _ _)
  have h2 : MemLp (fun x => φ x 0) 2 μ :=
    memLpForm_mzeroForm_iff.1 (h1.symm ▸ φ.memLpForm : MemLpForm I (mzeroForm I _) 2 μ)
  refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := K)
    ((h2.restrict K).integrable one_le_two) ((mem_supportedIn_iff.1 hφK).mono fun x hx hxK => ?_)
  rw [hx hxK]
  rfl

variable [CompleteSpace F]

omit [T2Space M] in
theorem LpForm.integral_formInner_const (hμ : IsLocallyHaarOn I univ μ)
    {φ : LpForm I F 0 2 μ} (hφ : φ ∈ compactlySupportedIn I F 0 2 μ O 𝕜) (c : F) :
    ∫ x, formInner 𝕜 (mzeroForm I (fun _ => c) x) (φ x) ∂μ = inner 𝕜 c (∫ x, φ x 0 ∂μ) := by
  rw [← integral_inner (integrable_degree_zero hμ hφ)]
  exact integral_congr_ae (Eventually.of_forall fun x => formInner_degree_zero _ _)

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [RiemannianBundle (fun x : M => TangentSpace I x)] in
/-- Constant functions are closed. -/
theorem MHasWeakExtDeriv.const (hO : IsOpen O) (c : F) :
    MHasWeakExtDeriv I O (mzeroForm I fun _ => c) fun _ => 0 := by
  have h := MHasWeakFDeriv.of_contMDiffOn (I := I) (u := fun _ : M => c) hO contMDiffOn_const
  refine MHasWeakExtDeriv.congr h (fun _ _ => rfl) fun x _ => ?_
  rw [moneForm, mvfderiv_const]
  rfl

omit [CompleteSpace F] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem LocMemLpFormOn.const (hμ : IsLocallyHaarOn I O μ) (c : F) (p : ℝ≥0∞) :
    LocMemLpFormOn I (mzeroForm I fun _ => c) p μ O := fun _ hKO hK =>
  have := isFiniteMeasure_restrict.2 (hμ.measure_lt_top_of_isCompact hK hKO).ne
  memLpForm_mzeroForm_iff.2 (memLp_const c)

/-- **The integral of a coexact function with compact support is zero.** -/
theorem LpForm.integral_eq_zero_of_mem_compactCoexact (hμ : IsLocallyHaarOn I univ μ)
    {φ : LpForm I F 0 2 μ} (hφ : φ ∈ compactCoexact I F 0 μ O 𝕜) : ∫ x, φ x 0 ∂μ = 0 := by
  obtain ⟨ψ, hψ, h⟩ := hφ
  have hφ' := (compactCoexact_mono (subset_univ O)).trans (compactCoexact_le hμ 0) ⟨ψ, hψ, h⟩
  have h1 (c : F) := (MHasWeakExtDeriv.const (I := I) isOpen_univ c).integral_formInner_codiff hμ
    (.const hμ c 2) .zero
    (compactlySupportedIn_mono (subset_univ O) hψ) h
  rw [← inner_self_eq_zero (𝕜 := 𝕜), ← integral_formInner_const hμ hφ', h1]
  simp

end degreeZero
