/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.ConvexChart

/-!
# Countable dimension of the cohomology with compact support

For every open subset `O` of a manifold with a countable basis the coclosed forms in `L²` with
compact support in `O` have countable dimension modulo the coexact ones. The proof needs no finite
cover and no partition of unity with many functions: the statement holds for sets that are convex in
a chart, it passes to the union of two sets by one cut-off function, and to the union of an
increasing sequence.

## Main statements

* `LpForm.CountableCohomology`: the property, for all degrees.
* `LpForm.integralDegreeZero`: the integral of a function with compact support, as a linear map.
* `LpForm.countableCohomology_of_convex`: sets that are convex in a chart.
* `LpForm.CountableCohomology.union`, `LpForm.CountableCohomology.iUnion`: the two steps.
* `LpForm.countableCohomology`: every open set.
-/

open Set Filter MeasureTheory Module Bundle Metric
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}
  {μ : Measure M} {O U V : Set M} {K : Set M}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

namespace LpForm

variable (I F μ O 𝕜) in
/-- **The cohomology with compact support in `O` has countable dimension**: in every degree the
coclosed forms with compact support in `O` are contained in the sum of the coexact ones and a space
with a countable spanning set. -/
def CountableCohomology : Prop :=
  ∀ k, (compactCoclosed I F μ O 𝕜 k).CountableMod (compactCoexact I F k μ O 𝕜)

omit [T2Space M] in
theorem mem_compactCoclosed_of_mem : ∀ {n : ℕ} {φ : LpForm I F n 2 μ},
    φ ∈ compactCoclosed I F μ O 𝕜 n → φ ∈ compactlySupportedIn I F n 2 μ U 𝕜 →
      φ ∈ compactCoclosed I F μ U 𝕜 n
  | 0, _, _, h => h
  | _ + 1, _, h, h' => ⟨h', h.2⟩

/-! ### Small sets -/

omit [T2Space M] in
variable (I F μ 𝕜) in
theorem countableCohomology_empty : CountableCohomology I F μ ∅ 𝕜 := fun k =>
  Submodule.countableMod_of_le ((compactCoclosed_le k).trans (by simp))

variable (I F O 𝕜) in
/-- The integral of a function with compact support, as a linear map. -/
noncomputable def integralDegreeZero (hμ : IsLocallyHaarOn I univ μ) :
    compactlySupportedIn I F 0 2 μ O 𝕜 →ₗ[𝕜] F where
  toFun φ := ∫ x, (φ : LpForm I F 0 2 μ) x 0 ∂μ
  map_add' φ ψ := by
    rw [← integral_add (integrable_degree_zero hμ φ.2) (integrable_degree_zero hμ ψ.2)]
    refine integral_congr_ae ((coeFn_add (φ : LpForm I F 0 2 μ) ψ).mono fun x hx => ?_)
    exact congrArg (fun α : TangentSpace I x [⋀^Fin 0]→L[ℝ] F => α 0) hx
  map_smul' c φ := by
    rw [RingHom.id_apply, ← integral_smul]
    refine integral_congr_ae ((coeFn_smul c (φ : LpForm I F 0 2 μ)).mono fun x hx => ?_)
    exact congrArg (fun α : TangentSpace I x [⋀^Fin 0]→L[ℝ] F => α 0) hx

omit [T2Space M] [CompleteSpace F] in
theorem integralDegreeZero_apply (hμ : IsLocallyHaarOn I univ μ)
    (φ : compactlySupportedIn I F 0 2 μ O 𝕜) :
    integralDegreeZero I F O 𝕜 hμ φ = ∫ x, (φ : LpForm I F 0 2 μ) x 0 ∂μ := rfl

/-- **Sets that are convex in a chart**: the cohomology with compact support has countable
dimension. More precisely, a form of degree 0 is coexact if and only if its integral is zero
(`LpForm.mem_compactCoexact_zero_iff_of_convex`), and every coclosed form of positive degree is
coexact (`LpForm.compactCoclosed_eq_compactCoexact_of_convex`). -/
theorem countableCohomology_of_convex [FiniteDimensional 𝕜 F] (hμ : IsLocallyHaarOn I univ μ)
    {e : OpenPartialHomeomorph M E} (he : IsSmoothChart I e) {D : Set E} (hDo : IsOpen D)
    (hc : Convex ℝ D) (hD : D ⊆ e.target) : CountableCohomology I F μ (e.source ∩ e ⁻¹' D) 𝕜 := by
  rintro (_ | k)
  · rw [compactCoclosed_zero]
    refine Submodule.CountableMod.of_linearMap (Z' := ⊤) (E' := ⊥) (integralDegreeZero I F _ 𝕜 hμ)
      (fun _ => Submodule.mem_top) ?_ (Submodule.countableMod_of_le ?_)
    · let b := Module.finBasis 𝕜 F
      exact ⟨range b, countable_range b, by rw [b.span_eq, bot_sup_eq]⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      exact (mem_compactCoexact_zero_iff_of_convex hμ he hDo hc hD φ.2).2 hφ
  · exact Submodule.countableMod_of_le
      (compactCoclosed_eq_compactCoexact_of_convex hμ he hDo hc hD k).le

/-! ### Increasing unions -/

omit [T2Space M] in
theorem CountableCohomology.iUnion {O : ℕ → Set M} (hO : ∀ j, IsOpen (O j)) (hm : Monotone O)
    (h : ∀ j, CountableCohomology I F μ (O j) 𝕜) : CountableCohomology I F μ (⋃ j, O j) 𝕜 := by
  intro k
  refine Submodule.CountableMod.of_forall_exists_mem
    (Z' := fun j => compactCoclosed I F μ (O j) 𝕜 k) (fun φ hφ => ?_)
    fun j => (h j k).mono le_rfl (compactCoexact_mono (subset_iUnion O j))
  obtain ⟨K, hK, hKO, hφK⟩ := compactCoclosed_le k hφ
  obtain ⟨j, hj⟩ := hK.elim_directed_cover O hO hKO hm.directed_le
  exact ⟨j, mem_compactCoclosed_of_mem hφ ⟨K, hK, hj, hφK⟩⟩

/-! ### The union of two sets -/

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [BoundarylessManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- A cut-off function for a compact subset `K` of the union of two open sets. -/
private theorem exists_cutoff_union (hK : IsCompact K) (hU : IsOpen U) (hV : IsOpen V)
    (h : K ⊆ U ∪ V) : ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ ∃ K' ⊆ V, IsCompact K' ∧ ∀ x ∈ K, x ∉ K' → ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨χ, h1, h2, h3, h4, -⟩ := (hK.diff hV).exists_cutoff I hU
    (sdiff_subset_iff.2 (union_comm U V ▸ h))
  refine ⟨χ, h1, h2, h3, K \ interior {y | χ y = 1}, fun x hx => ?_, hK.diff isOpen_interior,
    fun x hx hx' => ?_⟩
  · by_contra hxV
    have h5 : x ∈ K \ V := ⟨hx.1, hxV⟩
    exact hx.2 (mem_interior_iff_mem_nhds.2 (h4.filter_mono (nhds_le_nhdsSet h5)))
  · exact mem_interior_iff_mem_nhds.1 (not_not.1 fun h5 => hx' ⟨hx, h5⟩)

variable (I F n μ 𝕜) in
/-- The contraction with the gradient of a smooth function with compact support. -/
private noncomputable def contraction (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hc : HasCompactSupport χ) : LpForm I F (n + 1) 2 μ →ₗ[𝕜] LpForm I F n 2 μ :=
  have h (φ : LpForm I F (n + 1) 2 μ) := (φ.memLpForm.locMemLpFormOn univ).cutoff_curryLeft
    isOpen_univ hχ hc (subset_univ _)
  { toFun := fun φ => (h φ).toLp
    map_add' := fun φ ψ => by
      rw [← toLp_add, MemLpForm.toLp_eq_toLp_iff]
      filter_upwards [coeFn_add φ ψ] with x hx
      rw [hx]
      rfl
    map_smul' := fun c φ => by
      rw [RingHom.id_apply, ← toLp_const_smul, MemLpForm.toLp_eq_toLp_iff]
      filter_upwards [coeFn_smul c φ] with x hx
      rw [hx]
      rfl }

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] [T2Space M] in
/-- The two parts of a form. -/
private theorem split {χ : M → ℝ}
    {K' : Set M} (h1 : ∀ x ∈ K, x ∉ K' → ∀ᶠ y in 𝓝 x, χ y = 1) {φ : LpForm I F n 2 μ}
    (hφK : φ ∈ supportedIn I F n 2 μ K 𝕜) (h : MemLpForm I (fun x => χ x • φ x) 2 μ) :
    h.toLp ∈ supportedIn I F n 2 μ (tsupport χ) 𝕜 ∧
      φ - h.toLp ∈ supportedIn I F n 2 μ K' 𝕜 := by
  refine ⟨(toLp_mem_supportedIn_iff h).2 (Eventually.of_forall fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]), mem_supportedIn_iff.2 ?_⟩
  filter_upwards [coeFn_sub φ h.toLp, coeFn_toLp h, mem_supportedIn_iff.1 hφK] with x h2 h3 h4 hx
  rw [h2, h3]
  by_cases hxK : x ∈ K
  · rw [(h1 x hxK hx).self_of_nhds, one_smul, sub_self]
  · rw [h4 hxK, smul_zero, sub_zero]

/-- The two parts of a coclosed form, and the image of the connecting homomorphism. -/
private theorem parts {χ : M → ℝ} (hμ : IsLocallyHaarOn I univ μ)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hK : IsCompact K) {K' : Set M} (hK' : IsCompact K') (hKV : K' ⊆ V)
    (h1 : ∀ x ∈ K, x ∉ K' → ∀ᶠ y in 𝓝 x, χ y = 1) {φ : LpForm I F (n + 1) 2 μ}
    (hφ : (φ, (0 : LpForm I F n 2 μ)) ∈ (codiff I F n μ univ 𝕜).graph)
    (hφK : φ ∈ supportedIn I F (n + 1) 2 μ K 𝕜) :
    ∃ φ₁ ∈ compactlySupportedIn I F (n + 1) 2 μ U 𝕜,
      ∃ φ₂ ∈ compactlySupportedIn I F (n + 1) 2 μ V 𝕜, φ = φ₁ + φ₂ ∧
        (φ₁, -contraction I F n μ 𝕜 χ hχ hc φ) ∈ (codiff I F n μ univ 𝕜).graph ∧
        (φ₂, contraction I F n μ 𝕜 χ hχ hc φ) ∈ (codiff I F n μ univ 𝕜).graph ∧
        contraction I F n μ 𝕜 χ hχ hc φ ∈ compactlySupportedIn I F n 2 μ (U ∩ V) 𝕜 := by
  have h2 := (φ.memLpForm.locMemLpFormOn univ).cutoff_smul hχ hc (subset_univ _)
  obtain ⟨h3, h4⟩ := split h1 hφK h2
  have h5 : (h2.toLp, -contraction I F n μ 𝕜 χ hχ hc φ) ∈ (codiff I F n μ univ 𝕜).graph := by
    have h6 := (φ.memLpForm.locMemLpFormOn univ).cutoff_curryLeft isOpen_univ hχ hc (subset_univ _)
    have h7 := (((0 : LpForm I F n 2 μ).memLpForm.locMemLpFormOn univ).cutoff_smul hχ hc
      (subset_univ _)).sub h6
    have h8 := smul_mem_graph_codiff (𝕜 := 𝕜) hμ
      ((mem_graph_codiff_iff_of_isCompact hμ hK (subset_univ K) hφK).1 hφ) hχ hc
      (Eventually.of_forall fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]) h2 h7
    have h9 : h7.toLp = -contraction I F n μ 𝕜 χ hχ hc φ := by
      change _ = -h6.toLp
      rw [← toLp_neg, MemLpForm.toLp_eq_toLp_iff]
      filter_upwards [coeFn_zero (I := I) (F := F) (n := n) (p := 2) (μ := μ)] with x hx
      rw [hx, smul_zero, zero_sub]
    rwa [h9] at h8
  have h6 : (φ - h2.toLp, contraction I F n μ 𝕜 χ hχ hc φ) ∈ (codiff I F n μ univ 𝕜).graph := by
    simpa using Submodule.sub_mem _ hφ h5
  refine ⟨_, ⟨_, hc, hχU, h3⟩, _, ⟨_, hK', hKV, h4⟩, (add_sub_cancel _ _).symm, h5, h6,
    tsupport χ ∩ K', hc.isCompact.inter hK', inter_subset_inter hχU hKV, ?_⟩
  rw [← supportedIn_inf]
  exact ⟨neg_mem_iff.1 (mem_supportedIn_of_mem_graph_codiff hμ hc h5 h3),
    mem_supportedIn_of_mem_graph_codiff hμ hK' h6 h4⟩

theorem CountableCohomology.union (hμ : IsLocallyHaarOn I univ μ) (hU : IsOpen U) (hV : IsOpen V)
    (h1 : CountableCohomology I F μ U 𝕜) (h2 : CountableCohomology I F μ V 𝕜)
    (h3 : CountableCohomology I F μ (U ∩ V) 𝕜) : CountableCohomology I F μ (U ∪ V) 𝕜 := by
  have key (k : ℕ) : (compactCoclosed I F μ U 𝕜 k ⊔ compactCoclosed I F μ V 𝕜 k).CountableMod
      (compactCoexact I F k μ (U ∪ V) 𝕜) :=
    ((h1 k).mono le_rfl (compactCoexact_mono subset_union_left)).sup
      ((h2 k).mono le_rfl (compactCoexact_mono subset_union_right))
  rintro (_ | k)
  · refine (Submodule.countableMod_of_le ?_).trans (key 0)
    rintro φ ⟨K, hK, hKO, hφK⟩
    obtain ⟨χ, hχ, hc, hχU, K', hKV, hK', h4⟩ := exists_cutoff_union (I := I) hK hU hV hKO
    have h5 := (φ.memLpForm.locMemLpFormOn univ).cutoff_smul hχ hc (subset_univ _)
    obtain ⟨h6, h7⟩ := split h4 hφK h5
    rw [← add_sub_cancel h5.toLp φ]
    exact Submodule.add_mem_sup ⟨_, hc, hχU, h6⟩ ⟨_, hK', hKV, h7⟩
  · have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
    obtain ⟨K, hK, -, hKO, hKe⟩ := (hU.union hV).exists_exhaustion
    refine Submodule.CountableMod.of_forall_exists_mem (Z' := fun j =>
      compactCoclosed I F μ (U ∪ V) 𝕜 (k + 1) ⊓ supportedInHom I F (k + 1) 2 μ 𝕜 K j)
      (fun φ hφ => ?_) fun j => ?_
    · obtain ⟨j, hj⟩ := (mem_compactlySupportedIn_iff_exists_nat hK hKO hKe).1 hφ.1
      exact ⟨j, hφ, hj⟩
    · obtain ⟨χ, hχ, hc, hχU, K', hKV, hK', h4⟩ :=
        exists_cutoff_union (I := I) (hK j) hU hV (hKO j)
      have h5 (φ) (hφ : φ ∈ compactCoclosed I F μ (U ∪ V) 𝕜 (k + 1) ⊓
          supportedInHom I F (k + 1) 2 μ 𝕜 K j) := parts hμ hχ hc hχU (hK j) hK' hKV h4
        (mem_compactCoclosed_succ_iff.1 hφ.1).2 hφ.2
      refine Submodule.CountableMod.of_linearMap
        ((contraction I F k μ 𝕜 χ hχ hc).comp (Submodule.subtype _)) (fun φ => ?_) (h3 k) ?_
      · obtain ⟨φ₁, -, φ₂, h6, -, -, h7, h8⟩ := h5 φ φ.2
        exact mem_compactCoclosed_of_mem (compactCoexact_le hμ k ⟨φ₂, h6, h7⟩) h8
      · refine (Submodule.countableMod_of_le ?_).trans (key (k + 1))
        rintro _ ⟨φ, ⟨σ, hσ, h9⟩, rfl⟩
        obtain ⟨φ₁, h10, φ₂, h6, h11, h12, h7, -⟩ := h5 φ φ.2
        have h13 : φ₁ + σ ∈ compactCoclosed I F μ U 𝕜 (k + 1) := by
          refine mem_compactCoclosed_succ_iff.2 ⟨Submodule.add_mem _ h10
            (compactlySupportedIn_mono inter_subset_left hσ), ?_⟩
          simpa using Submodule.add_mem _ h12 h9
        have h14 : φ₂ - σ ∈ compactCoclosed I F μ V 𝕜 (k + 1) := by
          refine mem_compactCoclosed_succ_iff.2 ⟨Submodule.sub_mem _ h6
            (compactlySupportedIn_mono inter_subset_right hσ), ?_⟩
          simpa using Submodule.sub_mem _ h7 h9
        have h15 : (φ : LpForm I F (k + 1) 2 μ) = (φ₁ + σ) + (φ₂ - σ) := by
          rw [h11]
          abel
        change (φ : LpForm I F (k + 1) 2 μ) ∈ _
        rw [h15]
        exact Submodule.add_mem_sup h13 h14

/-! ### All open sets -/

/-- Finite and countable unions of members of a family of good open sets which is closed under
intersections. -/
private theorem countableCohomology_iUnion_of_inter (hμ : IsLocallyHaarOn I univ μ)
    {S : Set (Set M)} (hS : ∀ A ∈ S, ∀ B ∈ S, A ∩ B ∈ S) (hSo : ∀ A ∈ S, IsOpen A)
    (h : ∀ A ∈ S, CountableCohomology I F μ A 𝕜) {ι : Type*} [Countable ι] {U : ι → Set M}
    (hU : ∀ i, U i ∈ S) : CountableCohomology I F μ (⋃ i, U i) 𝕜 := by
  have key (j : ℕ) : ∀ U : ℕ → Set M, (∀ i, U i ∈ S) →
      CountableCohomology I F μ (⋃ i < j, U i) 𝕜 := by
    induction j with
    | zero => exact fun U _ => by simpa using countableCohomology_empty I F μ 𝕜
    | succ j ih =>
      intro U hU
      rw [biUnion_lt_succ]
      refine (ih U hU).union hμ (isOpen_iUnion fun i =>
        isOpen_iUnion fun _ => hSo _ (hU i)) (hSo _ (hU j))
        (h _ (hU j)) ?_
      rw [iUnion₂_inter]
      exact ih (fun i => U i ∩ U j) fun i => hS _ (hU i) _ (hU j)
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using countableCohomology_empty I F μ 𝕜
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    have h1 : ⋃ i, U i = ⋃ j : ℕ, ⋃ i < j, U (f i) := by
      rw [← hf.iUnion_comp]
      ext x
      simp only [mem_iUnion, exists_prop]
      exact ⟨fun ⟨i, hi⟩ => ⟨i + 1, i, i.lt_succ_self, hi⟩, fun ⟨_, i, _, hi⟩ => ⟨i, hi⟩⟩
    rw [h1]
    exact .iUnion (fun j => isOpen_iUnion fun i => isOpen_iUnion fun _ => hSo _ (hU (f i)))
      (fun j k hjk => iUnion_mono fun i => iUnion_subset_iUnion_const fun hi =>
        lt_of_lt_of_le hi hjk)
      fun j => key j _ fun i => hU (f i)

/-- The open subsets of the domain of a chart. -/
private theorem countableCohomology_of_subset_source [FiniteDimensional 𝕜 F]
    (hμ : IsLocallyHaarOn I univ μ) {e : OpenPartialHomeomorph M E} (he : IsSmoothChart I e)
    (hO : IsOpen O) (hOe : O ⊆ e.source) : CountableCohomology I F μ O 𝕜 := by
  have h1 : ∀ y ∈ chartSet e O, ∃ r > 0, ball y r ⊆ chartSet e O :=
    Metric.isOpen_iff.1 (isOpen_chartSet e hO)
  choose! r hr hrO using h1
  obtain ⟨T, hT, hTc, h2⟩ := TopologicalSpace.isOpen_biUnion_countable (chartSet e O)
    (fun y => ball y (r y)) fun y _ => isOpen_ball
  have h3 : O = ⋃ y : T, e.source ∩ e ⁻¹' ball (y : E) (r y) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · intro hx
      have h4 : e x ∈ ⋃ y ∈ chartSet e O, ball y (r y) := mem_iUnion₂.2
        ⟨e x, mem_chartSet_of_mem (hOe hx) hx,
          mem_ball_self (hr _ (mem_chartSet_of_mem (hOe hx) hx))⟩
      rw [← h2] at h4
      obtain ⟨y, hy, h5⟩ := mem_iUnion₂.1 h4
      exact ⟨⟨y, hy⟩, hOe hx, h5⟩
    · rintro ⟨y, hx, h5⟩
      have h6 := (hrO y (hT y.2) h5).2
      rwa [mem_preimage, e.left_inv hx] at h6
  have := hTc.to_subtype
  rw [h3]
  refine countableCohomology_iUnion_of_inter hμ
    (S := {A | ∃ D, IsOpen D ∧ Convex ℝ D ∧ D ⊆ e.target ∧ A = e.source ∩ e ⁻¹' D}) ?_ ?_ ?_
    fun y => ⟨_, isOpen_ball, convex_ball _ _,
      (hrO y (hT y.2)).trans (chartSet_subset_target e O), rfl⟩
  · rintro _ ⟨D, h4, h5, h6, rfl⟩ _ ⟨D', h4', h5', h6', rfl⟩
    exact ⟨D ∩ D', h4.inter h4', h5.inter h5', inter_subset_left.trans h6, by
      rw [preimage_inter, ← inter_inter_distrib_left]⟩
  · rintro _ ⟨D, h4, -, -, rfl⟩
    exact e.isOpen_inter_preimage h4
  · rintro _ ⟨D, h4, h5, h6, rfl⟩
    exact countableCohomology_of_convex hμ he h4 h5 h6

/-- **The cohomology with compact support of every open set has countable dimension**, for values in
a finite-dimensional space. -/
theorem countableCohomology [FiniteDimensional 𝕜 F] (hμ : IsLocallyHaarOn I univ μ)
    (hO : IsOpen O) : CountableCohomology I F μ O 𝕜 := by
  obtain ⟨T, hT, h1⟩ := exists_countable_cover_interiorChartAt (M := M) I
  have h2 : O = ⋃ x : T, O ∩ (interiorChartAt I (x : M)).source := by
    rw [← inter_iUnion, iUnion_coe_set, h1, inter_univ]
  have := hT.to_subtype
  rw [h2]
  refine countableCohomology_iUnion_of_inter hμ (S := {A | IsOpen A ∧
    ∃ e : OpenPartialHomeomorph M E, IsSmoothChart I e ∧ A ⊆ e.source}) ?_ (fun A hA => hA.1) ?_
    fun x => ⟨hO.inter (interiorChartAt I (x : M)).open_source, _,
      isSmoothChart_interiorChartAt (x : M), inter_subset_right⟩
  · rintro A ⟨h3, e, he, h4⟩ B ⟨h3', -⟩
    exact ⟨h3.inter h3', e, he, inter_subset_left.trans h4⟩
  · rintro A ⟨h3, e, he, h4⟩
    exact countableCohomology_of_subset_source hμ he h3 h4

end LpForm
