/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The graph of a partially defined operator as a Hilbert space

Let `T : H →ₗ.[𝕜] K` be an operator between Hilbert spaces which is defined on a subspace. Its
graph carries the norm `(‖x‖ ^ 2 + ‖T x‖ ^ 2) ^ (1 / 2)`, as a subspace of `WithLp 2 (H × K)`.
Many properties of `T` are properties of the two coordinates of the graph, which are *bounded*
operators between fixed spaces.

## Main definitions

* `LinearPMap.graphL2 T`: the graph of `T` in the Hilbert space `WithLp 2 (H × K)`.
* `LinearPMap.graphProj T`: the orthogonal projection onto the closure of the graph.
* `LinearPMap.graphFst T`, `LinearPMap.graphSnd T`: the coordinates of the graph.

## Main results

* `Submodule.adjoint_adjoint`: the second adjoint of a linear relation is its closure.
* `LinearPMap.adjoint_adjoint`: `T†† = T.closure` for closable, densely defined `T`.
* `LinearPMap.adjoint_dense`: the adjoint of a closable operator is densely defined.
* `LinearPMap.hasCore_iff_exists_seq`: cores of a closed operator by sequences.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

namespace LinearPMap

variable (T : H →ₗ.[𝕜] K)

/-! ### The graph with the Hilbert norm -/

/-- The graph of `T`, as a subspace of the Hilbert space `WithLp 2 (H × K)`. -/
def graphL2 : Submodule 𝕜 (WithLp 2 (H × K)) :=
  T.graph.comap (WithLp.linearEquiv 2 𝕜 (H × K)).toLinearMap

variable {T}

theorem mem_graphL2_iff {z : WithLp 2 (H × K)} : z ∈ T.graphL2 ↔ (z.fst, z.snd) ∈ T.graph :=
  Iff.rfl

theorem mem_graphL2_iff_exists {z : WithLp 2 (H × K)} :
    z ∈ T.graphL2 ↔ ∃ x : T.domain, (x : H) = z.fst ∧ T x = z.snd := by
  rw [mem_graphL2_iff, mem_graph_iff]

variable (T)

/-- The point `(x, T x)` of the graph. -/
def toGraph : T.domain →ₗ[𝕜] T.graphL2 where
  toFun x := ⟨toLp 2 ((x : H), T x), T.mem_graph x⟩
  map_add' x y := by
    ext1
    exact congrArg (toLp 2) (Prod.ext rfl (T.map_add x y))
  map_smul' c x := by
    ext1
    exact congrArg (toLp 2) (Prod.ext rfl (T.map_smul c x))

@[simp]
theorem toGraph_fst (x : T.domain) : (T.toGraph x : WithLp 2 (H × K)).fst = x := rfl

@[simp]
theorem toGraph_snd (x : T.domain) : (T.toGraph x : WithLp 2 (H × K)).snd = T x := rfl

theorem toGraph_surjective : Function.Surjective T.toGraph := by
  rintro ⟨z, hz⟩
  obtain ⟨x, h1, h2⟩ := mem_graphL2_iff_exists.1 hz
  exact ⟨x, Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h1 h2))⟩

/-- The graph norm. -/
theorem norm_sq_toGraph (x : T.domain) : ‖T.toGraph x‖ ^ 2 = ‖(x : H)‖ ^ 2 + ‖T x‖ ^ 2 :=
  prod_norm_sq_eq_of_L2 _

theorem inner_toGraph (x y : T.domain) :
    ⟪T.toGraph x, T.toGraph y⟫_𝕜 = ⟪(x : H), y⟫_𝕜 + ⟪T x, T y⟫_𝕜 := rfl

variable {T}

theorem coe_graphL2 :
    (T.graphL2 : Set (WithLp 2 (H × K))) = ofLp ⁻¹' (T.graph : Set (H × K)) := rfl

/-- The graph is closed for the Hilbert norm if and only if `T` is a closed operator. -/
theorem isClosed_graphL2_iff :
    _root_.IsClosed (T.graphL2 : Set (WithLp 2 (H × K))) ↔ T.IsClosed :=
  (prodContinuousLinearEquiv 2 𝕜 H K).toHomeomorph.isClosed_preimage

theorem IsClosable.topologicalClosure_graphL2 (hT : T.IsClosable) :
    T.graphL2.topologicalClosure = T.closure.graphL2 := by
  apply SetLike.ext'
  rw [Submodule.topologicalClosure_coe, coe_graphL2, coe_graphL2,
    ← hT.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
  exact ((prodContinuousLinearEquiv 2 𝕜 H K).toHomeomorph.preimage_closure _).symm

theorem IsClosed.topologicalClosure_graphL2 (hT : T.IsClosed) :
    T.graphL2.topologicalClosure = T.graphL2 :=
  (isClosed_graphL2_iff.2 hT).submodule_topologicalClosure_eq

theorem completeSpace_graphL2 [CompleteSpace H] [CompleteSpace K] (hT : T.IsClosed) :
    CompleteSpace T.graphL2 :=
  (isClosed_graphL2_iff.2 hT).completeSpace_coe

/-! ### The projection onto the graph -/

section graphProj

variable [CompleteSpace H] [CompleteSpace K]

variable (T) in
/-- The orthogonal projection of `H ⊕ K` onto the closure of the graph of `T`. For a closed
operator this is the projection onto the graph, see `LinearPMap.range_graphProj`. -/
noncomputable def graphProj : WithLp 2 (H × K) →L[𝕜] WithLp 2 (H × K) :=
  T.graphL2.topologicalClosure.starProjection

theorem IsClosable.graphProj_closure (hT : T.IsClosable) : T.closure.graphProj = T.graphProj := by
  have h := hT.closure_isClosed.topologicalClosure_graphL2.trans
    hT.topologicalClosure_graphL2.symm
  simp only [graphProj, h]

theorem graphProj_eq_self_iff (hT : T.IsClosed) {z : WithLp 2 (H × K)} :
    T.graphProj z = z ↔ z ∈ T.graphL2 := by
  rw [graphProj, Submodule.starProjection_eq_self_iff, hT.topologicalClosure_graphL2]

theorem graphProj_mem (hT : T.IsClosed) (z : WithLp 2 (H × K)) : T.graphProj z ∈ T.graphL2 := by
  exact hT.topologicalClosure_graphL2.le (T.graphL2.topologicalClosure.starProjection_apply_mem z)

theorem range_graphProj (hT : T.IsClosed) :
    (T.graphProj : WithLp 2 (H × K) →ₗ[𝕜] WithLp 2 (H × K)).range = T.graphL2 := by
  ext z
  exact ⟨fun ⟨w, hw⟩ => hw ▸ graphProj_mem hT w, fun hz => ⟨z, (graphProj_eq_self_iff hT).2 hz⟩⟩

end graphProj

/-! ### The coordinates of the graph -/

variable (T)

/-- The first coordinate `(x, T x) ↦ x` of the graph. -/
noncomputable def graphFst : T.graphL2 →L[𝕜] H := (fstL 2 𝕜 H K).comp T.graphL2.subtypeL

/-- The second coordinate `(x, T x) ↦ T x` of the graph. -/
noncomputable def graphSnd : T.graphL2 →L[𝕜] K := (sndL 2 𝕜 H K).comp T.graphL2.subtypeL

@[simp]
theorem graphFst_toGraph (x : T.domain) : T.graphFst (T.toGraph x) = x := rfl

@[simp]
theorem graphSnd_toGraph (x : T.domain) : T.graphSnd (T.toGraph x) = T x := rfl

theorem graphFst_injective : Function.Injective T.graphFst := by
  intro z w hzw
  obtain ⟨x, rfl⟩ := T.toGraph_surjective z
  obtain ⟨y, rfl⟩ := T.toGraph_surjective w
  exact congrArg T.toGraph (Subtype.ext hzw)

theorem range_graphFst : Set.range T.graphFst = T.domain := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := T.toGraph_surjective z
    exact y.2
  · exact fun hx => ⟨T.toGraph ⟨x, hx⟩, rfl⟩

theorem range_graphSnd : Set.range T.graphSnd = Set.range T := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := T.toGraph_surjective z
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨T.toGraph x, rfl⟩

/-- The linear equivalence between the domain and the graph. -/
noncomputable def graphEquiv : T.domain ≃ₗ[𝕜] T.graphL2 :=
  LinearEquiv.ofBijective T.toGraph
    ⟨fun _ _ h => Subtype.ext (congrArg T.graphFst h), T.toGraph_surjective⟩

@[simp]
theorem graphEquiv_apply (x : T.domain) : T.graphEquiv x = T.toGraph x := rfl

theorem graphSnd_comp_graphEquiv :
    (T.graphSnd : T.graphL2 →ₗ[𝕜] K) ∘ₗ (T.graphEquiv : T.domain →ₗ[𝕜] T.graphL2) = T.toFun :=
  rfl

theorem norm_graphFst_le : ‖T.graphFst‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  obtain ⟨x, rfl⟩ := T.toGraph_surjective z
  rw [one_mul, graphFst_toGraph]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_toGraph]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-! ### Cores -/

variable {T}

/-- A subspace `S` of the domain of a closed operator is a core if and only if every point of
the graph is a limit of points of the graph over `S`. -/
theorem hasCore_iff_exists_seq (hT : T.IsClosed) {S : Submodule 𝕜 H} (hS : S ≤ T.domain) :
    T.HasCore S ↔ ∀ x : T.domain, ∃ u : ℕ → T.domain, (∀ n, (u n : H) ∈ S) ∧
      Tendsto (fun n => (u n : H)) atTop (𝓝 x) ∧ Tendsto (fun n => T (u n)) atTop (𝓝 (T x)) := by
  have hle : T.domRestrict S ≤ T := domRestrict_le
  have hcl : (T.domRestrict S).IsClosable := hT.isClosable.leIsClosable hle
  have key : T.HasCore S ↔ T.graph ≤ (T.domRestrict S).graph.topologicalClosure := by
    constructor
    · intro h
      rw [hcl.graph_closure_eq_closure_graph, h.closure_eq]
    · refine fun h => ⟨hS, eq_of_eq_graph (le_antisymm ?_ ?_)⟩
      · rw [← hcl.graph_closure_eq_closure_graph]
        exact Submodule.topologicalClosure_minimal _ (le_graph_of_le hle) hT
      · rwa [← hcl.graph_closure_eq_closure_graph]
  rw [key]
  constructor
  · intro h x
    have hx := h (T.mem_graph x)
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hx
    obtain ⟨z, hz, hlim⟩ := hx
    choose y hy1 hy2 using fun n => (mem_graph_iff _).1 (hz n)
    have hy (n) : (y n : H) ∈ S ∧ (y n : H) ∈ T.domain := (y n).2
    refine ⟨fun n => ⟨y n, (hy n).2⟩, fun n => (hy n).1, ?_, ?_⟩
    · have := (continuous_fst.tendsto _).comp hlim
      exact this.congr fun n => (hy1 n).symm
    · have := (continuous_snd.tendsto _).comp hlim
      refine this.congr fun n => ?_
      rw [Function.comp_apply, ← hy2 n]
      exact domRestrict_apply rfl
  · rintro h ⟨a, b⟩ hab
    obtain ⟨x, rfl, rfl⟩ := (mem_graph_iff _).1 hab
    obtain ⟨u, hu, h1, h2⟩ := h x
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit]
    refine ⟨fun n => ((u n : H), T (u n)), fun n => ?_, h1.prodMk_nhds h2⟩
    exact (mem_graph_iff _).2 ⟨⟨u n, hu n, (u n).2⟩, rfl, domRestrict_apply rfl⟩

/-- A closed operator which extends `S` extends the closure of `S`. -/
theorem closure_le {S T : H →ₗ.[𝕜] K} (h : S ≤ T) (hT : T.IsClosed) : S.closure ≤ T := by
  rw [← le_graph_iff, ← (hT.isClosable.leIsClosable h).graph_closure_eq_closure_graph]
  exact Submodule.topologicalClosure_minimal _ (le_graph_iff.2 h) hT

/-- A submodule of the domain of a closed operator which contains a core is a core. -/
theorem HasCore.mono (hT : T.IsClosed) {S S' : Submodule 𝕜 H} (hS : T.HasCore S) (h : S ≤ S')
    (h' : S' ≤ T.domain) : T.HasCore S' := by
  refine ⟨h', le_antisymm (closure_le domRestrict_le hT) ?_⟩
  have h1 : T.domRestrict S ≤ T.domRestrict S' := by
    refine ⟨fun x hx => ⟨h hx.1, hx.2⟩, fun x y hxy => ?_⟩
    have e1 : T.domRestrict S x = T ⟨(x : H), x.2.2⟩ := domRestrict_le.2 rfl
    have e2 : T.domRestrict S' y = T ⟨(x : H), x.2.2⟩ := domRestrict_le.2 hxy.symm
    rw [e1, e2]
  have h3 : T.domRestrict S' ≤ T := domRestrict_le
  have h2 := (hT.isClosable.leIsClosable h3).closure_mono h1
  rwa [hS.closure_eq] at h2

/-- The domain of a closable operator is a core of the closure, in terms of sequences. -/
theorem IsClosable.exists_seq (hT : T.IsClosable) (x : T.closure.domain) :
    ∃ u : ℕ → T.domain, Tendsto (fun n => (u n : H)) atTop (𝓝 x) ∧
      Tendsto (fun n => T (u n)) atTop (𝓝 (T.closure x)) := by
  obtain ⟨u, hu, h1, h2⟩ := (hasCore_iff_exists_seq hT.closure_isClosed T.le_closure.1).1
    T.closureHasCore x
  refine ⟨fun n => ⟨u n, hu n⟩, h1, h2.congr fun n => ?_⟩
  exact (T.le_closure.2 rfl).symm

/-- A closed operator contains the limits of its graph. -/
theorem IsClosed.mem_graph_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] (hT : T.IsClosed)
    {u : ι → T.domain} {x : H} {y : K} (h1 : Tendsto (fun n => (u n : H)) l (𝓝 x))
    (h2 : Tendsto (fun n => T (u n)) l (𝓝 y)) : (x, y) ∈ T.graph :=
  _root_.IsClosed.mem_of_tendsto hT (h1.prodMk_nhds h2)
    (Eventually.of_forall fun n => T.mem_graph (u n))

end LinearPMap

/-! ### The second adjoint -/

namespace Submodule

variable [CompleteSpace H] [CompleteSpace K]

/-- The second adjoint of a linear relation is its closure. -/
theorem adjoint_adjoint (g : Submodule 𝕜 (H × K)) : g.adjoint.adjoint = g.topologicalClosure := by
  set G : Submodule 𝕜 (WithLp 2 (H × K)) := g.comap (WithLp.linearEquiv 2 𝕜 (H × K)).toLinearMap
  have hG : (g.topologicalClosure : Set (H × K)) = toLp 2 ⁻¹' (Gᗮᗮ : Set (WithLp 2 (H × K))) := by
    rw [orthogonal_orthogonal_eq_closure, topologicalClosure_coe, topologicalClosure_coe]
    exact ((prodContinuousLinearEquiv 2 𝕜 H K).symm.toHomeomorph.preimage_closure (G : Set _)).symm
  have hadj (y : K) (x : H) : (y, x) ∈ g.adjoint ↔ toLp 2 (-x, y) ∈ Gᗮ := by
    rw [mem_adjoint_iff, mem_orthogonal]
    constructor
    · intro h z hz
      have := h z.fst z.snd hz
      rw [prod_inner_apply]
      simpa [inner_neg_right, sub_eq_add_neg, add_comm] using this
    · intro h a b hab
      have := h (toLp 2 (a, b)) hab
      rw [prod_inner_apply] at this
      simpa [inner_neg_right, sub_eq_add_neg, add_comm] using this
  apply SetLike.ext'
  rw [hG]
  ext ⟨x, y⟩
  rw [SetLike.mem_coe, mem_adjoint_iff, Set.mem_preimage, SetLike.mem_coe, mem_orthogonal]
  constructor
  · intro h z hz
    have hz' : (z.snd, -z.fst) ∈ g.adjoint := by
      rw [hadj, neg_neg]
      exact hz
    have := h _ _ hz'
    rw [prod_inner_apply]
    have h2 : -(⟪z.fst, x⟫_𝕜 + ⟪z.snd, y⟫_𝕜) = 0 := by
      rw [← this, inner_neg_left]; ring
    exact neg_eq_zero.1 h2
  · intro h a b hab
    have := h _ ((hadj a b).1 hab)
    rw [prod_inner_apply] at this
    have h2 : -(⟪b, x⟫_𝕜 - ⟪a, y⟫_𝕜) = 0 := by
      rw [← this]
      simp only [inner_neg_left]
      ring
    exact neg_eq_zero.1 h2

end Submodule

namespace LinearPMap

variable [CompleteSpace H] [CompleteSpace K] {T : H →ₗ.[𝕜] K}

/-- The adjoint of a closable, densely defined operator is densely defined. -/
theorem adjoint_dense (hT : T.IsClosable) (hd : Dense (T.domain : Set H)) :
    Dense (T†.domain : Set K) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro z hz
  have h1 : ((0 : H), z) ∈ T.graph.adjoint.adjoint := by
    rw [← adjoint_graph_eq_graph_adjoint hd, Submodule.mem_adjoint_iff]
    intro a b hab
    rw [inner_zero_right, zero_sub, neg_eq_zero]
    exact hz a (mem_domain_of_mem_graph hab)
  rw [Submodule.adjoint_adjoint, hT.graph_closure_eq_closure_graph] at h1
  exact graph_fst_eq_zero_snd _ h1 rfl

/-- The second adjoint of a closable, densely defined operator is its closure. -/
theorem adjoint_adjoint (hT : T.IsClosable) (hd : Dense (T.domain : Set H)) :
    T†† = T.closure := by
  apply eq_of_eq_graph
  rw [adjoint_graph_eq_graph_adjoint (adjoint_dense hT hd), adjoint_graph_eq_graph_adjoint hd,
    Submodule.adjoint_adjoint, hT.graph_closure_eq_closure_graph]

theorem IsClosed.adjoint_adjoint (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) :
    T†† = T := by
  rw [LinearPMap.adjoint_adjoint hT.isClosable hd]
  exact eq_of_eq_graph (by
    rw [← hT.isClosable.graph_closure_eq_closure_graph]
    exact _root_.IsClosed.submodule_topologicalClosure_eq hT)

omit [CompleteSpace K] in
theorem adjoint_mono {S : H →ₗ.[𝕜] K} (hd : Dense (S.domain : Set H)) (h : S ≤ T) : T† ≤ S† := by
  have hT : Dense (T.domain : Set H) := hd.mono h.1
  refine le_of_le_graph ?_
  rw [adjoint_graph_eq_graph_adjoint hd, adjoint_graph_eq_graph_adjoint hT]
  intro x hx
  rw [Submodule.mem_adjoint_iff] at hx ⊢
  exact fun a b hab => hx a b (le_graph_of_le h hab)

omit [CompleteSpace K] in
/-- An operator and its closure have the same adjoint. -/
theorem adjoint_closure (hd : Dense (T.domain : Set H)) : T.closure† = T† := by
  by_cases hT : T.IsClosable
  swap
  · rw [closure_def' hT]
  have hd' : Dense (T.closure.domain : Set H) := hd.mono T.le_closure.1
  refine le_antisymm (adjoint_mono hd T.le_closure) (IsFormalAdjoint.le_adjoint hd' ?_)
  intro x y
  obtain ⟨u, h1, h2⟩ := hT.exists_seq x
  refine tendsto_nhds_unique (h2.inner tendsto_const_nhds) ?_
  refine (h1.inner tendsto_const_nhds).congr fun n => ?_
  exact ((adjoint_isFormalAdjoint hd).symm (u n) y).symm

omit [CompleteSpace K] in
/-- The kernel of the adjoint is the orthogonal complement of the range. -/
theorem mem_ker_adjoint_iff (hd : Dense (T.domain : Set H)) {y : K} :
    y ∈ T†.ker ↔ ∀ x : T.domain, ⟪y, T x⟫_𝕜 = 0 := by
  rw [mem_ker_iff]
  constructor
  · rintro ⟨y, rfl, hy⟩ x
    rw [← adjoint_isFormalAdjoint hd y x, hy, inner_zero_left]
  · intro h
    have hy : y ∈ T†.domain := mem_adjoint_domain_of_exists y ⟨0, fun x => by simp [h x]⟩
    exact ⟨⟨y, hy⟩, rfl, adjoint_apply_eq hd _ fun x => by simp [h x]⟩

omit [CompleteSpace K] in
theorem ker_adjoint (hd : Dense (T.domain : Set H)) : T†.ker = T.toFun.rangeᗮ := by
  ext y
  rw [mem_ker_adjoint_iff hd, Submodule.mem_orthogonal']
  constructor
  · rintro h _ ⟨x, rfl⟩
    exact h x
  · exact fun h x => h _ ⟨x, rfl⟩

omit [CompleteSpace H] [CompleteSpace K] in
theorem mem_ker_iff_mem_graph {x : H} : x ∈ T.ker ↔ (x, (0 : K)) ∈ T.graph := by
  rw [mem_ker_iff, mem_graph_iff]
  exact exists_congr fun y => and_congr_left' eq_comm

omit [CompleteSpace H] [CompleteSpace K] in
theorem isClosed_ker (hT : T.IsClosed) : _root_.IsClosed (T.ker : Set H) := by
  have : (T.ker : Set H) = (fun x : H => (x, (0 : K))) ⁻¹' (T.graph : Set (H × K)) := by
    ext x
    rw [SetLike.mem_coe, mem_ker_iff, Set.mem_preimage, SetLike.mem_coe, mem_graph_iff]
    exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h1.symm, h2⟩, fun ⟨y, h1, h2⟩ => ⟨y, h1.symm, h2⟩⟩
  rw [this]
  exact _root_.IsClosed.preimage (by fun_prop) hT

/-! ### Bounded operators as examples -/

omit [CompleteSpace H] [CompleteSpace K] in
/-- An everywhere defined bounded operator is closed. -/
theorem isClosed_toPMap (A : H →L[𝕜] K) : ((A : H →ₗ[𝕜] K).toPMap ⊤).IsClosed := by
  have : (((A : H →ₗ[𝕜] K).toPMap ⊤).graph : Set (H × K)) = {p | A p.1 = p.2} := by
    ext ⟨x, y⟩
    simp [mem_graph_iff]
  rw [LinearPMap.IsClosed, this]
  exact isClosed_eq (by fun_prop) (by fun_prop)

/-- The projection onto the graph of the multiplication by `c` on `𝕜`. -/
example (c : 𝕜) : (((c • ContinuousLinearMap.id 𝕜 𝕜 : 𝕜 →L[𝕜] 𝕜) : 𝕜 →ₗ[𝕜] 𝕜).toPMap ⊤).graphProj
    (toLp 2 (1, 0)) = ((1 + ‖c‖ ^ 2 : ℝ) : 𝕜)⁻¹ • toLp 2 (1, c) := by
  set q : 𝕜 := ((1 + ‖c‖ ^ 2 : ℝ) : 𝕜)⁻¹ with hq
  have hq1 : (starRingEnd 𝕜) q = q := by rw [hq, map_inv₀, RCLike.conj_ofReal]
  have hq2 : q * (1 + (starRingEnd 𝕜) c * c) = 1 := by
    have h : ((1 + ‖c‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖c‖ ^ 2).ne'
    rw [RCLike.conj_mul, hq, inv_mul_eq_div, div_eq_one_iff_eq h]
    push_cast
    rfl
  rw [graphProj]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · refine Submodule.le_topologicalClosure _ (Submodule.smul_mem _ _ ?_)
    exact (mem_graph_iff _).2 ⟨⟨1, trivial⟩, rfl, by simp⟩
  · intro w hw
    rw [(isClosed_toPMap _).topologicalClosure_graphL2] at hw
    obtain ⟨x, h1, h2⟩ := mem_graphL2_iff_exists.1 hw
    have h3 : w.snd = c * w.fst := by rw [← h2, ← h1]; simp
    rw [prod_inner_apply]
    have key (t : 𝕜) : t * (starRingEnd 𝕜) (1 - q * 1) + c * t * (starRingEnd 𝕜) (0 - q * c)
        = 0 := by
      simp only [_root_.map_sub, map_mul, hq1, map_one, _root_.map_zero]
      linear_combination -t * hq2
    have h5 := key w.fst
    rw [← h3] at h5
    exact h5

end LinearPMap
