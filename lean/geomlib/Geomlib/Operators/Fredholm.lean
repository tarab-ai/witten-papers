/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Count
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Closed Fredholm operators

A closed operator `T : H →ₗ.[𝕜] K` between Hilbert spaces is *Fredholm* if the bounded operator
`(x, T x) ↦ T x` from its graph to `K` is a Fredholm operator in the sense of Mathlib. The index is
Mathlib's index of the linear map `T : T.domain → K`, that is, `dim ker - dim coker`.

## Main definitions

* `LinearPMap.IsFredholm T`, `LinearPMap.index T`

## Main results

* `ContinuousLinearMap.isFredholm_iff_isClosed_range`: a bounded operator between Hilbert spaces is
  Fredholm if and only if kernel and cokernel have finite dimension and the range is closed.
* `LinearPMap.isFredholm_iff`: the same for closed operators.
* `LinearPMap.isFredholm_toPMap_iff`, `LinearPMap.index_toPMap`: agreement with Mathlib for bounded
  operators.
* `LinearPMap.isClosed_range_iff_exists_gap`: the range is closed if and only if `‖T u‖ ≥ δ ‖u‖` for
  the vectors orthogonal to the kernel; `LinearPMap.gap_adjoint`: the adjoint has the same `δ`.
* `LinearPMap.IsFredholm.adjoint`, `LinearPMap.IsFredholm.index_adjoint`,
  `LinearPMap.IsFredholm.index_eq`, `IsSelfAdjoint.index_eq_zero`.
* `LinearPMap.isFredholm_iff_count`: `T` is Fredholm if and only if for some `E > 0` the numbers
  `T.count E` and `T†.count E` are finite.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-! ### Bounded operators -/

section bounded

variable [CompleteSpace H] [CompleteSpace K]

/-- A bounded operator between Hilbert spaces is Fredholm if and only if its kernel and its
cokernel have finite dimension and its range is closed. -/
theorem ContinuousLinearMap.isFredholm_iff_isClosed_range (A : H →L[𝕜] K) :
    A.IsFredholm ↔ FiniteDimensional 𝕜 A.ker ∧ IsClosed (A.range : Set K) ∧ A.range.CoFG := by
  refine ⟨fun h => ⟨h.finite_ker, h.isClosed_range, h.finite_coker⟩, fun ⟨h1, h2, h3⟩ => ?_⟩
  have : CompleteSpace A.range := h2.completeSpace_coe
  have h4 : Function.Surjective A.rangeRestrict := LinearMap.surjective_rangeRestrict _
  have h5 : A.rangeRestrict.ker = A.ker := LinearMap.ker_rangeRestrict _
  have h6 : A.rangeRestrict.IsFredholm := by
    refine (A.rangeRestrict.isQuotientMap h4).isFredholm ?_ ?_
    · rw [h5]
      exact Submodule.ClosedComplemented.of_finiteDimensional _
    · rw [h5]
      exact h1
  exact (Submodule.isFredholm_subtypeL h2).comp h6

/-- The codimension of a closed subspace is the dimension of its orthogonal complement. -/
theorem Submodule.finrank_quotient_eq_finrank_orthogonal {M : Submodule 𝕜 H}
    (hM : IsClosed (M : Set H)) : Module.finrank 𝕜 (H ⧸ M) = Module.finrank 𝕜 Mᗮ := by
  have : CompleteSpace M := hM.completeSpace_coe
  exact (M.quotientEquivOfIsCompl Mᗮ M.isCompl_orthogonal).finrank_eq

theorem Submodule.coFG_iff_finiteDimensional_orthogonal {M : Submodule 𝕜 H}
    (hM : IsClosed (M : Set H)) : M.CoFG ↔ FiniteDimensional 𝕜 Mᗮ := by
  have : CompleteSpace M := hM.completeSpace_coe
  exact Module.Finite.equiv_iff
    (M.quotientEquivOfIsCompl Mᗮ M.isCompl_orthogonal)

end bounded

namespace LinearPMap

variable {T : H →ₗ.[𝕜] K}

/-! ### Definition -/

/-- A closed operator is Fredholm if the bounded operator from its graph to `K` is. -/
structure IsFredholm (T : H →ₗ.[𝕜] K) : Prop where
  isClosed : T.IsClosed
  isFredholm_graphSnd : T.graphSnd.IsFredholm

/-- The index `dim ker T - dim coker T`. -/
noncomputable def index (T : H →ₗ.[𝕜] K) : ℤ := T.toFun.index

/-! ### Kernel and range of the bounded operator -/

theorem range_graphSnd_eq : T.graphSnd.range = T.toFun.range :=
  SetLike.coe_injective T.range_graphSnd

/-- The kernel of `T`, as a subspace of `H`, of the domain and of the graph. -/
theorem ker_eq_map : T.ker = T.toFun.ker.map T.domain.subtype := by
  ext x
  rw [mem_ker_iff]
  constructor
  · rintro ⟨y, rfl, hy⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, rfl, hy⟩

/-- The kernels of `T` in the domain and in `H` are isomorphic. -/
noncomputable def kerEquiv (T : H →ₗ.[𝕜] K) : T.toFun.ker ≃ₗ[𝕜] T.ker :=
  (Submodule.equivMapOfInjective _ T.domain.injective_subtype _).trans
    (LinearEquiv.ofEq _ _ ker_eq_map.symm)

/-- The kernel of `graphSnd` is isomorphic to the kernel of `T`. -/
noncomputable def kerGraphSndEquiv (T : H →ₗ.[𝕜] K) : T.graphSnd.ker ≃ₗ[𝕜] T.ker := by
  refine LinearEquiv.trans
    (LinearEquiv.ofSubmodules T.graphEquiv T.toFun.ker T.graphSnd.ker ?_).symm T.kerEquiv
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    obtain ⟨x, rfl⟩ := T.toGraph_surjective z
    exact ⟨x, hz, rfl⟩

theorem index_eq_finrank_sub : T.index =
    Module.finrank 𝕜 T.ker - Module.finrank 𝕜 (K ⧸ T.toFun.range) := by
  rw [index, LinearMap.index_eq_finrank_sub, T.kerEquiv.finrank_eq]

/-- The index of `T` is the index of the bounded operator on the graph. -/
theorem index_eq_index_graphSnd : T.index = T.graphSnd.index := by
  rw [index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, T.kerGraphSndEquiv.finrank_eq,
    range_graphSnd_eq]

section complete

variable [CompleteSpace H] [CompleteSpace K]

/-- A closed operator is Fredholm if and only if its kernel and the orthogonal complement of its
range have finite dimension and its range is closed. -/
theorem isFredholm_iff (hT : T.IsClosed) : T.IsFredholm ↔ FiniteDimensional 𝕜 T.ker ∧
    _root_.IsClosed (Set.range T) ∧ FiniteDimensional 𝕜 T.toFun.rangeᗮ := by
  have := completeSpace_graphL2 hT
  have h1 : T.IsFredholm ↔ T.graphSnd.IsFredholm := ⟨fun h => h.2, fun h => ⟨hT, h⟩⟩
  rw [h1, ContinuousLinearMap.isFredholm_iff_isClosed_range, range_graphSnd_eq,
    FiniteDimensional, Module.Finite.equiv_iff T.kerGraphSndEquiv]
  have h2 : (T.toFun.range : Set K) = Set.range T := rfl
  rw [h2]
  refine and_congr_right fun _ => and_congr_right fun h3 => ?_
  exact Submodule.coFG_iff_finiteDimensional_orthogonal (M := T.toFun.range) h3

namespace IsFredholm

theorem finiteDimensional_ker (hT : T.IsFredholm) : FiniteDimensional 𝕜 T.ker :=
  ((isFredholm_iff hT.isClosed).1 hT).1

theorem isClosed_range (hT : T.IsFredholm) : _root_.IsClosed (Set.range T) :=
  ((isFredholm_iff hT.isClosed).1 hT).2.1

theorem finiteDimensional_orthogonal_range (hT : T.IsFredholm) :
    FiniteDimensional 𝕜 T.toFun.rangeᗮ := ((isFredholm_iff hT.isClosed).1 hT).2.2

end IsFredholm

/-! ### Bounded operators as unbounded ones -/

omit [CompleteSpace H] [CompleteSpace K] in
theorem ker_toPMap (A : H →ₗ[𝕜] K) : (A.toPMap ⊤).ker = A.ker := by
  rw [LinearMap.toPMap_ker, top_inf_eq]

omit [CompleteSpace H] [CompleteSpace K] in
theorem range_toFun_toPMap (A : H →ₗ[𝕜] K) : (A.toPMap ⊤).toFun.range = A.range := by
  ext y
  exact ⟨fun ⟨x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨⟨x, trivial⟩, hx⟩⟩

/-- For bounded everywhere defined operators the notion agrees with Mathlib's. -/
theorem isFredholm_toPMap_iff (A : H →L[𝕜] K) :
    ((A : H →ₗ[𝕜] K).toPMap ⊤).IsFredholm ↔ A.IsFredholm := by
  rw [isFredholm_iff (isClosed_toPMap A), A.isFredholm_iff_isClosed_range, ker_toPMap]
  have h1 : Set.range ((A : H →ₗ[𝕜] K).toPMap ⊤) = (A.range : Set K) :=
    congrArg (fun M : Submodule 𝕜 K => (M : Set K)) (range_toFun_toPMap (A : H →ₗ[𝕜] K))
  rw [h1, range_toFun_toPMap]
  refine and_congr_right fun _ => and_congr_right fun h3 => ?_
  exact (Submodule.coFG_iff_finiteDimensional_orthogonal (M := A.range) h3).symm

omit [CompleteSpace H] [CompleteSpace K] in
theorem index_toPMap (A : H →ₗ[𝕜] K) : (A.toPMap ⊤).index = A.index := by
  rw [index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, ker_toPMap, range_toFun_toPMap]

/-! ### Closed range and gap -/

/-- The range of a closed operator is closed if and only if the operator is bounded below on the
orthogonal complement of its kernel. -/
theorem isClosed_range_iff_exists_gap (hT : T.IsClosed) : _root_.IsClosed (Set.range T) ↔
    ∃ δ > 0, ∀ u : T.domain, (u : H) ∈ T.kerᗮ → δ * ‖(u : H)‖ ≤ ‖T u‖ := by
  refine ⟨fun h => ?_, fun ⟨δ, hδ, h⟩ => isClosed_range_of_gap hT hδ h⟩
  have := completeSpace_graphL2 hT
  have h1 : _root_.IsClosed (T.graphSnd.range : Set K) := by
    rw [range_graphSnd_eq]
    exact h
  have : CompleteSpace T.graphSnd.range := h1.completeSpace_coe
  obtain ⟨C, hC, h2⟩ := T.graphSnd.rangeRestrict.exists_preimage_norm_le
    (LinearMap.surjective_rangeRestrict _)
  refine ⟨C⁻¹, inv_pos.2 hC, fun u hu => ?_⟩
  -- a preimage of `T u` with controlled norm
  obtain ⟨z, hz, hz'⟩ := h2 ⟨T u, ⟨T.toGraph u, rfl⟩⟩
  obtain ⟨x, rfl⟩ := T.toGraph_surjective z
  have h3 : T x = T u := congrArg Subtype.val hz
  have h4 : ((u - x : T.domain) : H) ∈ T.ker :=
    mem_ker_iff.2 ⟨u - x, rfl, by rw [map_sub, h3, sub_self]⟩
  have h5 : ‖(x : H)‖ ≤ C * ‖T u‖ := by
    refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) hz'
    rw [norm_sq_toGraph]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h6 : ‖(u : H)‖ ^ 2 ≤ ‖(u : H)‖ * ‖(x : H)‖ := by
    have h7 : ⟪(u : H), ((u - x : T.domain) : H)⟫_𝕜 = 0 := inner_eq_zero_symm.1 (hu _ h4)
    rw [Submodule.coe_sub, inner_sub_right, sub_eq_zero] at h7
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), h7]
    exact re_inner_le_norm _ _
  have h8 : ‖(u : H)‖ ≤ ‖(x : H)‖ := by
    rcases (norm_nonneg (u : H)).eq_or_lt with h | h
    · rw [← h]
      exact norm_nonneg _
    · rw [sq] at h6
      exact le_of_mul_le_mul_left h6 h
  rw [inv_mul_le_iff₀ hC]
  exact h8.trans h5

omit [CompleteSpace H] in
/-- A subspace is of finite dimension if every bounded sequence in it has a convergent
subsequence. -/
theorem _root_.Submodule.finiteDimensional_of_seq {M : Submodule 𝕜 H}
    (h : ∀ u : ℕ → H, (∀ n, u n ∈ M) → (∀ n, ‖u n‖ ≤ 1) →
      ∃ (w : H) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => u (φ n)) atTop (𝓝 w)) :
    FiniteDimensional 𝕜 M := by
  by_contra hinf
  obtain ⟨v, hv⟩ : ∃ v : ℕ → M, Orthonormal 𝕜 v := by
    let b := Module.Basis.ofVectorSpace 𝕜 M
    have : Infinite (Module.Basis.ofVectorSpaceIndex 𝕜 M) := by
      rw [← not_finite_iff_infinite]
      exact fun _ => hinf (Module.Finite.of_basis b)
    exact ⟨_, InnerProductSpace.gramSchmidtNormed_orthonormal
      (b.linearIndependent.comp _ (Infinite.natEmbedding _).injective)⟩
  obtain ⟨w, φ, hφ, hw⟩ := h (fun n => v n) (fun n => (v n).2) fun n => (hv.1 n).le
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hw.cauchySeq 1 one_pos
  have h1 := hN (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm, ← Submodule.coe_sub] at h1
  replace h1 : ‖v (φ (N + 1)) - v (φ N)‖ < 1 := h1
  have h2 : ‖v (φ (N + 1)) - v (φ N)‖ ^ 2 = 2 := by
    have h4 : φ (N + 1) ≠ φ N := (hφ (Nat.lt_succ_self N)).ne'
    rw [norm_sub_sq (𝕜 := 𝕜), hv.2 h4, hv.1, hv.1]
    norm_num
  nlinarith [norm_nonneg (v (φ (N + 1)) - v (φ N))]

/-- **A criterion by sequences**: if every bounded sequence `u n` with `T (u n) → 0` has a
convergent subsequence, then the kernel of `T` is of finite dimension and the range is closed. -/
theorem finiteDimensional_ker_and_isClosed_range_of_seq (hT : T.IsClosed)
    (h : ∀ u : ℕ → T.domain, (∀ n, ‖(u n : H)‖ ≤ 1) → Tendsto (fun n => T (u n)) atTop (𝓝 0) →
      ∃ (w : H) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => (u (φ n) : H)) atTop (𝓝 w)) :
    FiniteDimensional 𝕜 T.ker ∧ _root_.IsClosed (Set.range T) := by
  refine ⟨Submodule.finiteDimensional_of_seq fun u hu hb => ?_, ?_⟩
  · choose v hv hv0 using fun n => mem_ker_iff.1 (hu n)
    simp only [hv] at hb ⊢
    refine h v hb ?_
    simp only [hv0]
    exact tendsto_const_nhds
  · rw [isClosed_range_iff_exists_gap hT]
    by_contra! hc
    choose! u hu hu' using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    have hpos (n) : 0 < ‖(u n : H)‖ :=
      pos_of_mul_pos_right ((norm_nonneg _).trans_lt (hu' n)) Nat.one_div_pos_of_nat.le
    -- normalise
    set c : ℕ → 𝕜 := fun n => ((‖(u n : H)‖⁻¹ : ℝ) : 𝕜)
    have hc1 (n) : ‖c n‖ = ‖(u n : H)‖⁻¹ := by
      rw [RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
    have h1 (n) : ‖((c n • u n : T.domain) : H)‖ = 1 := by
      rw [Submodule.coe_smul, norm_smul, hc1, inv_mul_cancel₀ (hpos n).ne']
    have h2 : Tendsto (fun n => T (c n • u n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [map_smul, norm_smul, hc1, inv_mul_le_iff₀ (hpos n), mul_comm]
      exact (hu' n).le
    obtain ⟨w, φ, hφ, hw⟩ := h _ (fun n => (h1 n).le) h2
    have h3 : (w, (0 : K)) ∈ T.graph :=
      hT.mem_graph_of_tendsto hw (h2.comp hφ.tendsto_atTop)
    have h4 : w ∈ T.kerᗮ := (Submodule.isClosed_orthogonal _).mem_of_tendsto hw
      (Eventually.of_forall fun n => Submodule.smul_mem _ _ (hu _))
    have h5 : w = 0 := Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint T.ker) w
      (mem_ker_iff_mem_graph.2 h3) h4
    have h6 : ‖w‖ = 1 := tendsto_nhds_unique hw.norm (by simp only [h1]; exact tendsto_const_nhds)
    rw [h5, norm_zero] at h6
    exact zero_ne_one h6

/-- **The gap of the adjoint.** If `‖T u‖ ≥ δ ‖u‖` on the complement of the kernel, the same holds
for the adjoint with the same `δ`. -/
theorem gap_adjoint (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ u : T.domain, (u : H) ∈ T.kerᗮ → δ * ‖(u : H)‖ ≤ ‖T u‖) :
    ∀ y : T†.domain, (y : K) ∈ T†.kerᗮ → δ * ‖(y : K)‖ ≤ ‖T† y‖ := by
  intro y hy
  have hcl : _root_.IsClosed (T.toFun.range : Set K) := isClosed_range_of_gap hT hδ h
  have : CompleteSpace T.ker := (isClosed_ker hT).completeSpace_coe
  have h1 : (y : K) ∈ T.toFun.range := by
    rw [ker_adjoint hd, Submodule.orthogonal_orthogonal_eq_closure,
      hcl.submodule_topologicalClosure_eq] at hy
    exact hy
  obtain ⟨x, hx⟩ := h1
  obtain ⟨u, hu, hu'⟩ := T.exists_apply_eq_of_mem_ker_orthogonal x
  have h2 : T u = y := hu'.trans hx
  have h3 : ‖(y : K)‖ ^ 2 ≤ ‖T† y‖ * ‖(u : H)‖ := by
    have h4 : ⟪T† y, (u : H)⟫_𝕜 = ⟪(y : K), T u⟫_𝕜 := adjoint_isFormalAdjoint hd y u
    rw [h2] at h4
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← h4]
    exact re_inner_le_norm _ _
  have h5 := h u hu
  rw [h2] at h5
  rcases (norm_nonneg (y : K)).eq_or_lt with h6 | h6
  · rw [← h6, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h6
    calc δ * ‖(y : K)‖ * ‖(y : K)‖ = δ * ‖(y : K)‖ ^ 2 := by ring
      _ ≤ δ * (‖T† y‖ * ‖(u : H)‖) := by gcongr
      _ = ‖T† y‖ * (δ * ‖(u : H)‖) := by ring
      _ ≤ ‖T† y‖ * ‖(y : K)‖ := by gcongr

/-- **Closed range theorem**: the range of the adjoint is closed if the range of `T` is. -/
theorem isClosed_range_adjoint (hT : T.IsClosed) (hd : Dense (T.domain : Set H))
    (h : _root_.IsClosed (Set.range T)) : _root_.IsClosed (Set.range T†) := by
  obtain ⟨δ, hδ, h1⟩ := (isClosed_range_iff_exists_gap hT).1 h
  exact isClosed_range_of_gap (adjoint_isClosed hd) hδ (gap_adjoint hT hd hδ h1)

/-! ### Adjoint and index -/

namespace IsFredholm

theorem finiteDimensional_ker_adjoint (hT : T.IsFredholm) (hd : Dense (T.domain : Set H)) :
    FiniteDimensional 𝕜 T†.ker := by
  rw [ker_adjoint hd]
  exact hT.finiteDimensional_orthogonal_range

/-- The index is `dim ker T - dim ker T†`. -/
theorem index_eq (hT : T.IsFredholm) (hd : Dense (T.domain : Set H)) :
    T.index = Module.finrank 𝕜 T.ker - Module.finrank 𝕜 T†.ker := by
  rw [index_eq_finrank_sub, ker_adjoint hd,
    Submodule.finrank_quotient_eq_finrank_orthogonal (M := T.toFun.range) hT.isClosed_range]

/-- The adjoint of a Fredholm operator is Fredholm. -/
theorem adjoint (hT : T.IsFredholm) (hd : Dense (T.domain : Set H)) : T†.IsFredholm := by
  rw [isFredholm_iff (adjoint_isClosed hd)]
  refine ⟨hT.finiteDimensional_ker_adjoint hd,
    isClosed_range_adjoint hT.isClosed hd hT.isClosed_range, ?_⟩
  rw [← ker_adjoint (adjoint_dense hT.isClosed.isClosable hd), hT.isClosed.adjoint_adjoint hd]
  exact hT.finiteDimensional_ker

theorem index_adjoint (hT : T.IsFredholm) (hd : Dense (T.domain : Set H)) :
    T†.index = -T.index := by
  rw [(hT.adjoint hd).index_eq (adjoint_dense hT.isClosed.isClosable hd), hT.index_eq hd,
    hT.isClosed.adjoint_adjoint hd, neg_sub]

/-- A Fredholm operator has a gap above zero. -/
theorem exists_gap (hT : T.IsFredholm) :
    ∃ δ > 0, ∀ u : T.domain, (u : H) ∈ T.kerᗮ → δ * ‖(u : H)‖ ≤ ‖T u‖ :=
  (isClosed_range_iff_exists_gap hT.isClosed).1 hT.isClosed_range

end IsFredholm

omit [CompleteSpace K] in
/-- A self-adjoint Fredholm operator has index zero. -/
theorem _root_.IsSelfAdjoint.index_eq_zero {A : H →ₗ.[𝕜] H} (hA : IsSelfAdjoint A)
    (hF : A.IsFredholm) : A.index = 0 := by
  rw [hF.index_eq hA.dense_domain, isSelfAdjoint_def.1 hA, sub_self]

/-! ### The criterion by counting -/

omit [CompleteSpace H] [CompleteSpace K] in
theorem finiteDimensional_ker_of_count_lt_top {E : ℝ} (hE : 0 < E) (h : T.count E < ⊤) :
    FiniteDimensional 𝕜 T.ker := by
  have h1 : T.IsBelow E T.toFun.ker := by
    intro x hx hx0
    have h2 : T x = 0 := hx
    rw [h2, norm_zero, zero_pow two_ne_zero]
    exact mul_pos hE (pow_pos (norm_pos_iff.2 fun h0 => hx0 (Subtype.ext h0)) 2)
  have h2 := h1.rank_le_count.trans_lt h
  have h3 : FiniteDimensional 𝕜 T.toFun.ker := by
    rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
    exact Cardinal.toENat_lt_top.1 h2
  exact Module.Finite.equiv T.kerEquiv

/-- If `T.count E` is finite for some `E > 0`, the range of the closed operator `T` is closed. -/
theorem isClosed_range_of_count_lt_top (hT : T.IsClosed) {E : ℝ} (hE : 0 < E)
    (h : T.count E < ⊤) : _root_.IsClosed (Set.range T) := by
  have := completeSpace_graphL2 hT
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 h.ne
  obtain ⟨l, hl⟩ := exists_clm_of_count_le hN.ge
  set Z : Submodule 𝕜 T.graphL2 := l.ker with hZ
  have hZc : _root_.IsClosed (Z : Set T.graphL2) := l.isClosed_ker
  have : CompleteSpace Z := hZc.completeSpace_coe
  have hfin : FiniteDimensional 𝕜 Zᗮ := by
    refine FiniteDimensional.of_injective ((l : T.graphL2 →ₗ[𝕜] (Fin N → 𝕜)) ∘ₗ Zᗮ.subtype) ?_
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h1 : (z : T.graphL2) ∈ Z := hz
    exact Subtype.ext (inner_self_eq_zero.1 (z.2 z h1))
  -- the image of `Z` is closed
  have h1 : _root_.IsClosed (Z.map (T.graphSnd : T.graphL2 →ₗ[𝕜] K) : Set K) := by
    have h2 : AntilipschitzWith (√(E⁻¹ + 1)).toNNReal (T.graphSnd ∘L Z.subtypeL) := by
      refine ContinuousLinearMap.antilipschitz_of_bound _ fun z => ?_
      obtain ⟨u, hu⟩ := T.toGraph_surjective z
      have h3 := hl u (by rw [hu]; exact z.2)
      have h4 : ‖z‖ ^ 2 = ‖(u : H)‖ ^ 2 + ‖T u‖ ^ 2 := by
        rw [← norm_sq_toGraph, hu]
        rfl
      have h5 : (T.graphSnd ∘L Z.subtypeL) z = T u := by
        change T.graphSnd z = T u
        rw [← hu, graphSnd_toGraph]
      rw [h5, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine h4.trans_le ?_
      rw [add_mul, one_mul]
      gcongr
      rwa [← div_eq_inv_mul, le_div_iff₀' hE]
    have h3 := h2.isClosed_range (T.graphSnd ∘L Z.subtypeL).uniformContinuous
    have h4 : (Z.map (T.graphSnd : T.graphL2 →ₗ[𝕜] K) : Set K) =
        Set.range (T.graphSnd ∘L Z.subtypeL) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩
      · rintro ⟨z, rfl⟩
        exact ⟨z, z.2, rfl⟩
    rwa [h4]
  have h2 : T.toFun.range = Z.map (T.graphSnd : T.graphL2 →ₗ[𝕜] K) ⊔
      Zᗮ.map (T.graphSnd : T.graphL2 →ₗ[𝕜] K) := by
    rw [← Submodule.map_sup, Submodule.sup_orthogonal_of_hasOrthogonalProjection,
      Submodule.map_top]
    exact range_graphSnd_eq.symm
  have h3 : (Set.range T) = (T.toFun.range : Set K) := rfl
  rw [h3, h2]
  exact Submodule.isClosed_sup_finiteDimensional _ _ h1

/-- **Fredholm property by counting.** A closed, densely defined operator is Fredholm if and only
if, for some `E > 0`, there are finitely many eigenvalues of `T† T` and of `T T†` below `E`. -/
theorem isFredholm_iff_count (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) :
    T.IsFredholm ↔ ∃ E > 0, T.count E < ⊤ ∧ T†.count E < ⊤ := by
  constructor
  · intro h
    obtain ⟨δ, hδ, h1⟩ := h.exists_gap
    have := h.finiteDimensional_ker
    have := h.finiteDimensional_ker_adjoint hd
    refine ⟨δ ^ 2, by positivity, ?_, ?_⟩
    · rw [count_eq_rank_ker hδ.le (by positivity) le_rfl h1]
      exact ENat.natCast_lt_top _
    · rw [count_eq_rank_ker hδ.le (by positivity) le_rfl (gap_adjoint hT hd hδ h1)]
      exact ENat.natCast_lt_top _
  · rintro ⟨E, hE, h1, h2⟩
    rw [isFredholm_iff hT, ← ker_adjoint hd]
    exact ⟨finiteDimensional_ker_of_count_lt_top hE h1, isClosed_range_of_count_lt_top hT hE h1,
      finiteDimensional_ker_of_count_lt_top hE h2⟩

/-- If `T` and its adjoint have compact embedding, `T` is Fredholm. -/
theorem HasCompactEmbedding.isFredholm (hT : T.IsClosed) (hd : Dense (T.domain : Set H))
    (h : T.HasCompactEmbedding) (h' : T†.HasCompactEmbedding) : T.IsFredholm :=
  (isFredholm_iff_count hT hd).2 ⟨1, one_pos, h.count_lt_top 1, h'.count_lt_top 1⟩

end complete

end LinearPMap
