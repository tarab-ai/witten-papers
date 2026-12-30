/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.WeakSeq
import Geomlib.Operators.AdjointCompSelf

/-!
# Weak limits and closed operators

The graph of a closed operator is a closed subspace, hence weakly closed. So weak limits of vectors
`u n` in the domain, for which the images `T (u n)` stay bounded, lie in the domain.

## Main results

* `LinearPMap.IsClosed.mem_graph_of_weaklyTendsto`: the graph is weakly closed.
* `LinearPMap.IsClosed.exists_mem_domain_of_weaklyTendsto`: if `u n` converges weakly to `x` and
  `T (u n)` is bounded, then `x` is in the domain and `T (u n)` converges weakly to `T x`.
* `LinearPMap.mem_graph_of_hasCore_adjoint`: the same for operators `T n` which depend on `n`, if
  their adjoints converge on a core of the adjoint of the limit operator.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

variable {𝕜 H K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace H]

namespace LinearPMap

variable {T : H →ₗ.[𝕜] K} {x : H}

/-- The graph of a closed operator is weakly closed. -/
theorem IsClosed.mem_graph_of_weaklyTendsto [CompleteSpace K] (hT : T.IsClosed) {l : Filter ι}
    [l.NeBot] {u : ι → T.domain} {z : K}
    (h : ∀ y, Tendsto (fun n => ⟪y, (u n : H)⟫_𝕜) l (𝓝 ⟪y, x⟫_𝕜))
    (h' : ∀ y, Tendsto (fun n => ⟪y, T (u n)⟫_𝕜) l (𝓝 ⟪y, z⟫_𝕜)) : (x, z) ∈ T.graph := by
  have h1 : _root_.IsClosed (T.graphL2 : Set (WithLp 2 (H × K))) := isClosed_graphL2_iff.2 hT
  refine mem_graphL2_iff.1 (Submodule.mem_of_weaklyTendsto (𝕜 := 𝕜) (l := l)
    (x := fun n => (T.toGraph (u n) : WithLp 2 (H × K))) (x₀ := toLp 2 (x, z)) h1
    (fun n => (T.toGraph (u n)).2) fun w => ?_)
  simp only [prod_inner_apply]
  exact (h w.fst).add (h' w.snd)

/-- If `u n` converges weakly to `x` and `T (u n)` is bounded, then `x` lies in the domain of the
closed operator `T`, and `T (u n)` converges weakly to `T x`. -/
theorem IsClosed.exists_mem_domain_of_weaklyTendsto [CompleteSpace K] (hT : T.IsClosed)
    {u : ℕ → T.domain} {C : ℝ}
    (h : ∀ y, Tendsto (fun n => ⟪y, (u n : H)⟫_𝕜) atTop (𝓝 ⟪y, x⟫_𝕜))
    (hC : ∀ n, ‖T (u n)‖ ≤ C) :
    ∃ hx : x ∈ T.domain, ∀ y, Tendsto (fun n => ⟪y, T (u n)⟫_𝕜) atTop (𝓝 ⟪y, T ⟨x, hx⟩⟫_𝕜) := by
  -- every weak limit of a subsequence of `T (u n)` is the image of `x`
  have key (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) : ∃ (z : K) (φ : ℕ → ℕ),
      (x, z) ∈ T.graph ∧ ∀ y, Tendsto (fun n => ⟪y, T (u (ns (φ n)))⟫_𝕜) atTop (𝓝 ⟪y, z⟫_𝕜) := by
    obtain ⟨z, φ, hφ, -, hz⟩ :=
      exists_subseq_weaklyTendsto (𝕜 := 𝕜) (x := fun n => T (u (ns n))) fun n => hC _
    exact ⟨z, φ, hT.mem_graph_of_weaklyTendsto (u := fun n => u (ns (φ n)))
      (fun y => (h y).comp (hns.comp hφ.tendsto_atTop)) hz, hz⟩
  obtain ⟨z, φ, hz, -⟩ := key id tendsto_id
  have hx : x ∈ T.domain := mem_domain_of_mem_graph hz
  refine ⟨hx, fun y => tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨z', φ', hz', hw⟩ := key ns hns
  obtain rfl : z' = T ⟨x, hx⟩ := T.mem_graph_snd_inj' hz' (T.mem_graph ⟨x, hx⟩) rfl
  exact ⟨φ', hw y⟩

/-- Weak limits for a sequence of operators. Let the closed operator `T₀` have a core `S` of its
adjoint on which the adjoints of the operators `T n` converge. If `u n → x` weakly, with `u n` in
the domain of `T n`, and `T n (u n) → z` weakly, then `T₀ x = z`. -/
theorem mem_graph_of_hasCore_adjoint [CompleteSpace K] {T : ℕ → H →ₗ.[𝕜] K} {T₀ : H →ₗ.[𝕜] K}
    (hd : ∀ n, Dense ((T n).domain : Set H)) (hT₀ : T₀.IsClosed) (hd₀ : Dense (T₀.domain : Set H))
    {S : Submodule 𝕜 K} (hS : T₀†.HasCore S)
    (hlim : ∀ (y : K) (hy : y ∈ S), ∃ w : ℕ → H, (∀ᶠ n in atTop, (y, w n) ∈ (T n)†.graph) ∧
      Tendsto w atTop (𝓝 (T₀† ⟨y, hS.le_domain hy⟩)))
    {u : ∀ n, (T n).domain} {z : K}
    (h : ∀ y, Tendsto (fun n => ⟪y, (u n : H)⟫_𝕜) atTop (𝓝 ⟪y, x⟫_𝕜))
    (h' : ∀ y, Tendsto (fun n => ⟪y, T n (u n)⟫_𝕜) atTop (𝓝 ⟪y, z⟫_𝕜)) : (x, z) ∈ T₀.graph := by
  have hd₀' := adjoint_dense hT₀.isClosable hd₀
  obtain ⟨C, hC⟩ := exists_norm_le_of_weaklyTendsto h
  -- the relation `⟪T₀† y, x⟫ = ⟪y, z⟫` on the core
  have h1 (y : K) (hy : y ∈ S) : ⟪T₀† ⟨y, hS.le_domain hy⟩, x⟫_𝕜 = ⟪y, z⟫_𝕜 := by
    obtain ⟨w, hw, hw'⟩ := hlim y hy
    set w₀ := T₀† ⟨y, hS.le_domain hy⟩
    have h2 : Tendsto (fun n => ⟪w n - w₀, (u n : H)⟫_𝕜) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => ‖w n - w₀‖ * C) (fun n => ?_) ?_
      · exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))
      · simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hw').mul_const C
    have h3 : Tendsto (fun n => ⟪w n, (u n : H)⟫_𝕜) atTop (𝓝 ⟪w₀, x⟫_𝕜) := by
      have h4 := h2.add (h w₀)
      rw [zero_add] at h4
      refine h4.congr fun n => ?_
      rw [← inner_add_left, sub_add_cancel]
    refine tendsto_nhds_unique (h3.congr' ?_) (h' y)
    filter_upwards [hw] with n hn
    have h5 := (mem_graph_adjoint_iff (hd n)).1 hn (u n)
    rw [← inner_conj_symm, ← h5, inner_conj_symm]
  rw [← hT₀.adjoint_adjoint hd₀, mem_graph_adjoint_iff hd₀']
  intro y
  obtain ⟨v, hv, h2, h3⟩ :=
    (hasCore_iff_exists_seq (adjoint_isClosed hd₀) hS.le_domain).1 hS y
  refine tendsto_nhds_unique (h3.inner tendsto_const_nhds) ((h2.inner tendsto_const_nhds).congr
    fun n => (h1 _ (hv n)).symm)

/-- The special case used for zero vectors: limits of `u n`, with `u n` in the domain of `T n` and
`T n (u n) → 0`, lie in the kernel of `T₀`. -/
theorem mem_ker_of_hasCore_adjoint [CompleteSpace K] {T : ℕ → H →ₗ.[𝕜] K} {T₀ : H →ₗ.[𝕜] K}
    (hd : ∀ n, Dense ((T n).domain : Set H)) (hT₀ : T₀.IsClosed) (hd₀ : Dense (T₀.domain : Set H))
    {S : Submodule 𝕜 K} (hS : T₀†.HasCore S)
    (hlim : ∀ (y : K) (hy : y ∈ S), ∃ w : ℕ → H, (∀ᶠ n in atTop, (y, w n) ∈ (T n)†.graph) ∧
      Tendsto w atTop (𝓝 (T₀† ⟨y, hS.le_domain hy⟩)))
    {u : ∀ n, (T n).domain} (h : Tendsto (fun n => (u n : H)) atTop (𝓝 x))
    (h' : Tendsto (fun n => T n (u n)) atTop (𝓝 0)) : x ∈ T₀.ker := by
  obtain ⟨v, hv, hv'⟩ := (mem_graph_iff _).1
    (mem_graph_of_hasCore_adjoint hd hT₀ hd₀ hS hlim h.weaklyTendsto h'.weaklyTendsto)
  exact mem_ker_iff.2 ⟨v, hv.symm, hv'⟩

end LinearPMap
