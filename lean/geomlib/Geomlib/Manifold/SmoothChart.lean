/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth charts with values in the model vector space

Let `M` be a smooth manifold with the model `I : ModelWithCorners ℝ E H`. The charts of Mathlib's
atlas have values in `H`. For calculus we use open partial homeomorphisms `e` from `M` to the vector
space `E` that are smooth in both directions: `IsSmoothChart I e`. So the model `I` is met at one
place only.

## Main statements

* `isSmoothChart_iff_mem_maximalAtlas`: for `I = 𝓘(ℝ, E)` these are the charts of the maximal atlas.
* `interiorChartAt I x`: Mathlib's extended chart at `x`, restricted to the interior of its target.
  It is a smooth chart (`isSmoothChart_interiorChartAt`), and it contains `x` if and only if `x` is
  an interior point (`mem_interiorChartAt_source_iff`).
* `IsSmoothChart.prod`: products of smooth charts are smooth charts of the product manifold.
* `IsSmoothChart.contDiffOn_transition`, `IsSmoothChart.bijective_fderiv_transition`: transition
  maps.
* `IsSmoothChart.mfderivEquiv`: a chart identifies the tangent spaces with `E`.
* `exists_countable_cover_interiorChartAt`, `IsCompact.exists_finite_cover_interiorChartAt`,
  `IsCompact.exists_smooth_partition`, `IsCompact.exists_smooth_partition_of_nhds`: countable and
  finite covers, partitions of unity.
-/

open Set Filter
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M]

/-! ### The part of a chart that belongs to a subset of the manifold -/

/-- The set in a chart which belongs to a subset of the manifold. -/
def chartSet {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] (e : OpenPartialHomeomorph M E)
    (U : Set M) : Set E := e.target ∩ e.symm ⁻¹' U

section chartSet

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] {e e' : OpenPartialHomeomorph M E}
  {U V : Set M}

theorem isOpen_chartSet (e : OpenPartialHomeomorph M E) (hU : IsOpen U) : IsOpen (chartSet e U) :=
  e.isOpen_inter_preimage_symm hU

theorem chartSet_mono (e : OpenPartialHomeomorph M E) (h : U ⊆ V) : chartSet e U ⊆ chartSet e V :=
  inter_subset_inter_right _ (preimage_mono h)

theorem chartSet_subset_target (e : OpenPartialHomeomorph M E) (U : Set M) :
    chartSet e U ⊆ e.target := inter_subset_left

@[simp]
theorem chartSet_univ (e : OpenPartialHomeomorph M E) : chartSet e univ = e.target := by
  simp [chartSet]

@[simp]
theorem chartSet_source (e : OpenPartialHomeomorph M E) : chartSet e e.source = e.target :=
  inter_eq_left.2 fun _ hy => e.map_target hy

@[simp]
theorem chartSet_refl (U : Set E) : chartSet (OpenPartialHomeomorph.refl E) U = U := by
  ext x
  simp [chartSet]

theorem mem_chartSet_of_mem {x : M} (hx : x ∈ e.source) (hU : x ∈ U) : e x ∈ chartSet e U :=
  ⟨e.map_source hx, by rwa [mem_preimage, e.left_inv hx]⟩

/-- The part of a chart over a compact set is compact. -/
theorem OpenPartialHomeomorph.isCompact_source_inter_preimage
    (e : OpenPartialHomeomorph M E) {K : Set E} (hK : IsCompact K) (hKe : K ⊆ e.target) :
    IsCompact (e.source ∩ e ⁻¹' K) := by
  rw [← e.symm_image_eq_source_inter_preimage hKe]
  exact hK.image_of_continuousOn (e.continuousOn_symm.mono hKe)

theorem source_inter_preimage_subset {K : Set E} (hK : K ⊆ chartSet e U) :
    e.source ∩ e ⁻¹' K ⊆ U := fun x hx => by
  have h := (hK hx.2).2
  rwa [mem_preimage, e.left_inv hx.1] at h

theorem image_chartSet (e : OpenPartialHomeomorph M E) (U : Set M) :
    e.symm '' chartSet e U = e.source ∩ U := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e.map_target hy.1, hy.2⟩
  · rintro ⟨hx, hU⟩
    exact ⟨e x, mem_chartSet_of_mem hx hU, e.left_inv hx⟩

theorem injOn_transition : InjOn (e ∘ e'.symm) (chartSet e' e.source) := by
  intro y hy z hz h
  exact e'.symm.injOn hy.1 hz.1 (e.injOn hy.2 hz.2 h)

theorem mapsTo_transition (U : Set M) :
    MapsTo (e ∘ e'.symm) (chartSet e' (e.source ∩ U)) (chartSet e U) :=
  fun _ hy => mem_chartSet_of_mem hy.2.1 hy.2.2

end chartSet

/-! ### Smooth charts -/

variable (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- A smooth chart with values in the model vector space `E`: an open partial homeomorphism from `M`
to `E` that is smooth in both directions. -/
structure IsSmoothChart (e : OpenPartialHomeomorph M E) : Prop where
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target

/-- A smooth chart is a partial diffeomorphism from `M` to `E`. -/
theorem PartialDiffeomorph.isSmoothChart (Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) :
    IsSmoothChart I Φ.toOpenPartialHomeomorph :=
  ⟨Φ.contMDiffOn_toFun, Φ.contMDiffOn_invFun⟩

theorem IsSmoothChart.refl : IsSmoothChart 𝓘(ℝ, E) (OpenPartialHomeomorph.refl E) :=
  ⟨contMDiffOn_id, contMDiffOn_id⟩

/-- For a manifold modelled on `E` itself the smooth charts are the charts of the maximal atlas. -/
theorem isSmoothChart_iff_mem_maximalAtlas {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {e : OpenPartialHomeomorph M E} :
    IsSmoothChart 𝓘(ℝ, E) e ↔ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := by
  refine ⟨fun h => ?_, fun h =>
    ⟨contMDiffOn_of_mem_maximalAtlas h, contMDiffOn_symm_of_mem_maximalAtlas h⟩⟩
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  exact ⟨h.contMDiffOn, h.contMDiffOn_symm⟩

section interiorChart

variable {I}

/-- Mathlib's extended chart at `x`, restricted to the interior of its target. -/
noncomputable def interiorChartAt (I : ModelWithCorners ℝ E H) (x : M) :
    OpenPartialHomeomorph M E where
  toPartialEquiv := (extChartAt I x).restr (extChartAt I x ⁻¹' interior (extChartAt I x).target)
  open_source := by
    rw [PartialEquiv.restr_source]
    exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      isOpen_interior
  open_target := by
    have : ((extChartAt I x).restr (extChartAt I x ⁻¹' interior (extChartAt I x).target)).target =
        interior (extChartAt I x).target := by
      ext y
      simp only [PartialEquiv.restr_target, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        rwa [(extChartAt I x).right_inv h1] at h2
      · intro h
        exact ⟨interior_subset h, by rwa [(extChartAt I x).right_inv (interior_subset h)]⟩
    rw [this]
    exact isOpen_interior
  continuousOn_toFun := (continuousOn_extChartAt x).mono inter_subset_left
  continuousOn_invFun := (continuousOn_extChartAt_symm x).mono inter_subset_left

theorem coe_interiorChartAt (x : M) : ⇑(interiorChartAt I x) = extChartAt I x := rfl

theorem coe_interiorChartAt_symm (x : M) :
    ⇑(interiorChartAt I x).symm = (extChartAt I x).symm := rfl

theorem interiorChartAt_source_subset (x : M) :
    (interiorChartAt I x).source ⊆ (chartAt H x).source := by
  intro y hy
  have := hy.1
  rwa [extChartAt_source] at this

theorem mem_interiorChartAt_source_iff {x : M} :
    x ∈ (interiorChartAt I x).source ↔ I.IsInteriorPoint x := by
  rw [I.isInteriorPoint_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_extChartAt_source x, h⟩⟩

@[simp]
theorem mem_interiorChartAt_source [BoundarylessManifold I M] (x : M) :
    x ∈ (interiorChartAt I x).source :=
  mem_interiorChartAt_source_iff.2 BoundarylessManifold.isInteriorPoint

theorem interiorChartAt_source_mem_nhds [BoundarylessManifold I M] (x : M) :
    (interiorChartAt I x).source ∈ 𝓝 x :=
  (interiorChartAt I x).open_source.mem_nhds (mem_interiorChartAt_source x)

theorem isSmoothChart_interiorChartAt [IsManifold I ∞ M] (x : M) :
    IsSmoothChart I (interiorChartAt I x) :=
  ⟨contMDiffOn_extChartAt.mono (interiorChartAt_source_subset x),
    (contMDiffOn_extChartAt_symm x).mono inter_subset_left⟩

end interiorChart

namespace IsSmoothChart

variable {I} {e e' : OpenPartialHomeomorph M E}

/-- A smooth chart as a partial diffeomorphism. -/
def toPartialDiffeomorph (he : IsSmoothChart I e) : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ where
  toPartialEquiv := e.toPartialEquiv
  open_source := e.open_source
  open_target := e.open_target
  contMDiffOn_toFun := he.contMDiffOn
  contMDiffOn_invFun := he.contMDiffOn_symm

/-- The restriction of a smooth chart to an open set. -/
theorem restrOpen (he : IsSmoothChart I e) {s : Set M} (hs : IsOpen s) :
    IsSmoothChart I (e.restrOpen s hs) :=
  ⟨he.contMDiffOn.mono inter_subset_left, he.contMDiffOn_symm.mono inter_subset_left⟩

/-- The composition of a smooth chart with a change of coordinates in the vector space. -/
theorem trans (he : IsSmoothChart I e) {g : OpenPartialHomeomorph E E}
    (hg : ContDiffOn ℝ ∞ g g.source) (hg' : ContDiffOn ℝ ∞ g.symm g.target) :
    IsSmoothChart I (e.trans g) :=
  ⟨hg.contMDiffOn.comp (he.contMDiffOn.mono inter_subset_left) fun _ hx => hx.2,
    he.contMDiffOn_symm.comp (hg'.contMDiffOn.mono inter_subset_left) fun _ hx => hx.2⟩

/-- The composition of a diffeomorphism `N → M` and a smooth chart of `M`. -/
theorem compDiffeomorph {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] (he : IsSmoothChart I e)
    (Φ : N ≃ₘ^∞⟮J, I⟯ M) :
    IsSmoothChart J (Φ.toHomeomorph.toOpenPartialHomeomorph.trans e) :=
  ⟨he.contMDiffOn.comp Φ.contMDiff.contMDiffOn fun _ hx => hx.2,
    Φ.symm.contMDiff.comp_contMDiffOn (he.contMDiffOn_symm.mono inter_subset_left)⟩

/-- **Products** of smooth charts are smooth charts of the product manifold. -/
theorem prod {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {g : OpenPartialHomeomorph N E'} (he : IsSmoothChart I e)
    (hg : IsSmoothChart J g) : IsSmoothChart (I.prod J) (e.prod g) := by
  constructor
  · exact (he.contMDiffOn.comp contMDiffOn_fst
      fun x (hx : x ∈ e.source ×ˢ g.source) => hx.1).prodMk_space
      (hg.contMDiffOn.comp contMDiffOn_snd fun x (hx : x ∈ e.source ×ˢ g.source) => hx.2)
  · exact (he.contMDiffOn_symm.comp contDiff_fst.contMDiff.contMDiffOn
      fun x (hx : x ∈ e.target ×ˢ g.target) => hx.1).prodMk
      (hg.contMDiffOn_symm.comp contDiff_snd.contMDiff.contMDiffOn
        fun x (hx : x ∈ e.target ×ˢ g.target) => hx.2)

theorem mdifferentiableAt (he : IsSmoothChart I e) {x : M} (hx : x ∈ e.source) :
    MDifferentiableAt I 𝓘(ℝ, E) e x :=
  (he.contMDiffOn.mdifferentiableOn (by simp) x hx).mdifferentiableAt
    (e.open_source.mem_nhds hx)

theorem mdifferentiableAt_symm (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target) :
    MDifferentiableAt 𝓘(ℝ, E) I e.symm y :=
  (he.contMDiffOn_symm.mdifferentiableOn (by simp) y hy).mdifferentiableAt
    (e.open_target.mem_nhds hy)

theorem mdifferentiable (he : IsSmoothChart I e) : e.MDifferentiable I 𝓘(ℝ, E) :=
  ⟨he.contMDiffOn.mdifferentiableOn (by simp), he.contMDiffOn_symm.mdifferentiableOn (by simp)⟩

/-! ### Transition maps -/

theorem contDiffOn_transition (he : IsSmoothChart I e) (he' : IsSmoothChart I e') :
    ContDiffOn ℝ ∞ (e ∘ e'.symm) (chartSet e' e.source) :=
  contMDiffOn_iff_contDiffOn.1
    (he.contMDiffOn.comp (he'.contMDiffOn_symm.mono inter_subset_left) fun _ hy => hy.2)

theorem differentiableAt_transition (he : IsSmoothChart I e) (he' : IsSmoothChart I e') {y : E}
    (hy : y ∈ chartSet e' e.source) : DifferentiableAt ℝ (e ∘ e'.symm) y :=
  ((he.contDiffOn_transition he').differentiableOn (by simp)).differentiableAt
    ((isOpen_chartSet e' e.open_source).mem_nhds hy)

private theorem fderiv_transition_comp (he : IsSmoothChart I e) (he' : IsSmoothChart I e') {y : E}
    (hy : y ∈ chartSet e' e.source) (v : E) :
    fderiv ℝ (e' ∘ e.symm) ((e ∘ e'.symm) y) (fderiv ℝ (e ∘ e'.symm) y v) = v := by
  have hz : (e ∘ e'.symm) y ∈ chartSet e e'.source :=
    mem_chartSet_of_mem hy.2 (e'.map_target hy.1)
  have hid : (e' ∘ e.symm) ∘ (e ∘ e'.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [(isOpen_chartSet e' e.open_source).mem_nhds hy] with w hw
    change e' (e.symm (e (e'.symm w))) = w
    rw [e.left_inv hw.2, e'.right_inv hw.1]
  have h := fderiv_comp y (he'.differentiableAt_transition he hz)
    (he.differentiableAt_transition he' hy)
  rw [hid.fderiv_eq, fderiv_id] at h
  exact (congrArg (fun L : E →L[ℝ] E => L v) h).symm

/-- The derivative of a transition map is bijective. -/
theorem bijective_fderiv_transition (he : IsSmoothChart I e) (he' : IsSmoothChart I e') {y : E}
    (hy : y ∈ chartSet e' e.source) : Function.Bijective (fderiv ℝ (e ∘ e'.symm) y) := by
  have hz : (e ∘ e'.symm) y ∈ chartSet e e'.source :=
    mem_chartSet_of_mem hy.2 (e'.map_target hy.1)
  have hy' : (e' ∘ e.symm) ((e ∘ e'.symm) y) = y := by
    change e' (e.symm (e (e'.symm y))) = y
    rw [e.left_inv hy.2, e'.right_inv hy.1]
  refine Function.bijective_iff_has_inverse.2
    ⟨fderiv ℝ (e' ∘ e.symm) ((e ∘ e'.symm) y), he.fderiv_transition_comp he' hy, fun v => ?_⟩
  have h := he'.fderiv_transition_comp he hz v
  rwa [hy'] at h

/-! ### The derivative of a chart -/

/-- A smooth chart identifies the tangent space at a point of its source with `E`, by its
derivative. -/
noncomputable def mfderivEquiv (he : IsSmoothChart I e) {x : M} (hx : x ∈ e.source) :
    TangentSpace I x ≃L[ℝ] E :=
  (he.mdifferentiable.mfderiv hx).trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x))

theorem mfderivEquiv_apply (he : IsSmoothChart I e) {x : M} (hx : x ∈ e.source)
    (v : TangentSpace I x) : he.mfderivEquiv hx v = mfderiv I 𝓘(ℝ, E) e x v := rfl

theorem mfderivEquiv_symm_apply (he : IsSmoothChart I e) {x : M} (hx : x ∈ e.source) (v : E) :
    (he.mfderivEquiv hx).symm v = mfderiv 𝓘(ℝ, E) I e.symm (e x) v := rfl

end IsSmoothChart

/-! ### Countable and finite covers by charts -/

section covers

variable [BoundarylessManifold I M]

/-- Countably many smooth charts cover the manifold. -/
theorem exists_countable_cover_interiorChartAt [SecondCountableTopology M] :
    ∃ s : Set M, s.Countable ∧ ⋃ x ∈ s, (interiorChartAt I x).source = univ :=
  TopologicalSpace.countable_cover_nhds interiorChartAt_source_mem_nhds

variable {I}

/-- A compact set `K` inside an open set `O` is a finite union of compact sets, each of them inside
`O` and inside the source of a smooth chart. -/
theorem IsCompact.exists_finite_cover_interiorChartAt [T2Space M] {K O : Set M} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (t : Finset M) (L : M → Set M), (∀ x, IsCompact (L x)) ∧
      (∀ x, L x ⊆ (interiorChartAt I x).source ∩ O) ∧ K = ⋃ x ∈ t, L x := by
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => (interiorChartAt I x).source ∩ O)
    fun x hx => inter_mem (interiorChartAt_source_mem_nhds x) (hO.mem_nhds (hKO hx))
  obtain ⟨L, h1, h2, h3⟩ := hK.finite_compact_cover t
    (fun x => (interiorChartAt I x).source ∩ O)
    (fun x _ => (interiorChartAt I x).open_source.inter hO) ht
  exact ⟨t, L, h1, h2, h3⟩

omit [BoundarylessManifold I M] in
/-- **Partition of unity** near a compact set `K`, for given neighbourhoods `W x` of its points:
finitely many smooth functions `ψ x`, `x ∈ t ⊆ K`, with values in `[0, 1]` and with compact support
inside `W x`, whose sum is at most `1` everywhere and equal to `1` near `K`. -/
theorem IsCompact.exists_smooth_partition_of_nhds [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {K : Set M} (hK : IsCompact K) {W : M → Set M}
    (hW : ∀ x ∈ K, W x ∈ 𝓝 x) :
    ∃ (t : Finset M) (ψ : t → M → ℝ), (∀ x ∈ t, x ∈ K) ∧ (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ψ i)) ∧
      (∀ i, HasCompactSupport (ψ i)) ∧ (∀ i, tsupport (ψ i) ⊆ W i) ∧ (∀ i x, 0 ≤ ψ i x) ∧
      (∀ x, ∑ i, ψ i x ≤ 1) ∧ ∀ᶠ x in 𝓝ˢ K, ∑ i, ψ i x = 1 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hV : ∀ x ∈ K, ∃ V, IsOpen V ∧ x ∈ V ∧ closure V ⊆ W x ∧ IsCompact (closure V) := by
    intro x hx
    obtain ⟨V, h1, h2, h3, h4⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton (x := x)) isOpen_interior
      (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 (hW x hx)))
    exact ⟨V, h1, singleton_subset_iff.1 h2, h3.trans interior_subset, h4⟩
  choose! V hVo hxV hVs hVc using hV
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover V fun x hx => (hVo x hx).mem_nhds (hxV x hx)
  obtain ⟨K', hK', hKK', hK't⟩ := exists_compact_between hK
    (isOpen_biUnion fun x hx => hVo x (htK x hx)) ht
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hK'.isClosed
    (fun i : t => V i) (fun i => hVo _ (htK i i.2)) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hK't hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  have hsum : ∀ x, ∑ i, ρ i x = ∑ᶠ i, ρ i x := fun x => (finsum_eq_sum_of_fintype _).symm
  refine ⟨t, fun i => ρ i, htK, fun i => (ρ i).contMDiff, fun i => ?_, fun i => ?_,
    fun i x => ρ.nonneg i x, fun x => ?_, ?_⟩
  · exact (hVc _ (htK i i.2)).of_isClosed_subset (isClosed_tsupport _)
      ((hρ i).trans subset_closure)
  · exact ((hρ i).trans subset_closure).trans (hVs _ (htK i i.2))
  · rw [hsum]
    exact ρ.sum_le_one x
  · refine mem_nhdsSet_iff_forall.2 fun x hx => ?_
    filter_upwards [mem_interior_iff_mem_nhds.1 (hKK' hx)] with y hy
    rw [hsum]
    exact ρ.sum_eq_one hy

/-- **Partition of unity** near a compact set `K` inside an open set `O`: finitely many smooth
functions `ψ i` with values in `[0, 1]`, with compact support inside `O` and inside the source of a
smooth chart, whose sum is at most `1` everywhere and equal to `1` near `K`. -/
theorem IsCompact.exists_smooth_partition [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (t : Finset M) (ψ : t → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ψ i)) ∧
      (∀ i, HasCompactSupport (ψ i)) ∧
      (∀ i, tsupport (ψ i) ⊆ (interiorChartAt I (i : M)).source ∩ O) ∧ (∀ i x, 0 ≤ ψ i x) ∧
      (∀ x, ∑ i, ψ i x ≤ 1) ∧ ∀ᶠ x in 𝓝ˢ K, ∑ i, ψ i x = 1 := by
  obtain ⟨t, ψ, -, h⟩ := hK.exists_smooth_partition_of_nhds (I := I)
    (W := fun x => (interiorChartAt I x).source ∩ O) fun x hx =>
      inter_mem (interiorChartAt_source_mem_nhds x) (hO.mem_nhds (hKO hx))
  exact ⟨t, ψ, h⟩

end covers

/-! ### Charts and diffeomorphisms -/

section diffeomorph

variable {I} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]

/-- The chart `L ∘ g ∘ f` of `M`, for a diffeomorphism `f : M → N`, a chart `g` of `N` and a linear
equivalence `L` of the model spaces. -/
noncomputable def OpenPartialHomeomorph.compDiffeomorphL (g : OpenPartialHomeomorph N E')
    (f : M ≃ₘ^∞⟮I, J⟯ N) (L : E' ≃L[ℝ] E) : OpenPartialHomeomorph M E :=
  (f.toHomeomorph.toOpenPartialHomeomorph.trans g).trans L.toHomeomorph.toOpenPartialHomeomorph

variable {g : OpenPartialHomeomorph N E'} {f : M ≃ₘ^∞⟮I, J⟯ N} {L : E' ≃L[ℝ] E}

theorem compDiffeomorphL_apply (x : M) : g.compDiffeomorphL f L x = L (g (f x)) := rfl

theorem compDiffeomorphL_symm_apply (y : E) :
    (g.compDiffeomorphL f L).symm y = f.symm (g.symm (L.symm y)) := rfl

theorem mem_source_compDiffeomorphL {x : M} :
    x ∈ (g.compDiffeomorphL f L).source ↔ f x ∈ g.source := by
  simp [OpenPartialHomeomorph.compDiffeomorphL]

theorem mem_target_compDiffeomorphL {y : E} :
    y ∈ (g.compDiffeomorphL f L).target ↔ L.symm y ∈ g.target := by
  simp [OpenPartialHomeomorph.compDiffeomorphL]

theorem IsSmoothChart.compDiffeomorphL (hg : IsSmoothChart J g) (f : M ≃ₘ^∞⟮I, J⟯ N)
    (L : E' ≃L[ℝ] E) : IsSmoothChart I (g.compDiffeomorphL f L) := by
  constructor
  · exact L.contDiff.contMDiff.comp_contMDiffOn (hg.contMDiffOn.comp f.contMDiff.contMDiffOn
      fun x hx => mem_source_compDiffeomorphL.1 hx)
  · exact f.symm.contMDiff.comp_contMDiffOn (hg.contMDiffOn_symm.comp
      L.symm.contDiff.contMDiff.contMDiffOn fun y hy => mem_target_compDiffeomorphL.1 hy)

/-- In the chart `L ∘ g ∘ f` of `M` and the chart `g` of `N` the diffeomorphism `f` is the linear
map `L⁻¹`. -/
theorem comp_compDiffeomorphL_symm {y : E} (hy : y ∈ (g.compDiffeomorphL f L).target) :
    (g ∘ f ∘ (g.compDiffeomorphL f L).symm) y = L.symm y := by
  simp [compDiffeomorphL_symm_apply, g.right_inv (mem_target_compDiffeomorphL.1 hy)]

end diffeomorph
