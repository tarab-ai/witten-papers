/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Graph
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The operator `T† T`, and essentially self-adjoint operators

## Main definitions

* `LinearPMap.adjointCompSelf T`: the operator `T† T`, on the vectors `x` of the domain of `T` for
  which `T x` lies in the domain of `T†`.
* `LinearPMap.resolventSq T`: the upper left corner of the projection onto the graph of `T`. For
  closed, densely defined `T` this is the bounded operator `(1 + T† T)⁻¹`.
* `LinearPMap.IsEssentiallySelfAdjoint T`: the closure of `T` is self-adjoint.

## Main results

* `ContinuousLinearMap.isSelfAdjoint_inverse`: the inverse of an injective, bounded self-adjoint
  operator is self-adjoint.
* `LinearPMap.isSelfAdjoint_adjointCompSelf`: von Neumann's theorem, `T† T` is self-adjoint for
  closed, densely defined `T`; its domain is a core of `T`
  (`LinearPMap.hasCore_domain_adjointCompSelf`).
* `LinearPMap.isEssentiallySelfAdjoint_iff_adjoint_symmetric`,
  `LinearPMap.isEssentiallySelfAdjoint_iff_dense_range`: two criteria.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

namespace LinearPMap

variable [CompleteSpace H] {T : H →ₗ.[𝕜] K}

/-! ### Two lemmas on graphs -/

theorem mem_graph_adjoint_iff (hd : Dense (T.domain : Set H)) {y : K} {z : H} :
    (y, z) ∈ T†.graph ↔ ∀ x : T.domain, ⟪T x, y⟫_𝕜 = ⟪(x : H), z⟫_𝕜 := by
  rw [adjoint_graph_eq_graph_adjoint hd, Submodule.mem_adjoint_iff]
  constructor
  · exact fun h x => sub_eq_zero.1 (h x (T x) (T.mem_graph x))
  · intro h a b hab
    obtain ⟨x, rfl, rfl⟩ := (mem_graph_iff _).1 hab
    exact sub_eq_zero.2 (h x)

omit [CompleteSpace H] in
theorem mem_graph_vadd_iff (B : H →ₗ[𝕜] K) {x : H} {y : K} :
    (x, y) ∈ (B +ᵥ T).graph ↔ (x, y - B x) ∈ T.graph := by
  simp only [mem_graph_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    refine ⟨⟨u, u.2⟩, hu, ?_⟩
    change B u + T ⟨u, u.2⟩ = y at h
    change (u : H) = x at hu
    rw [← h, ← hu, add_sub_cancel_left]
  · rintro ⟨u, rfl, h⟩
    refine ⟨⟨u, u.2⟩, rfl, ?_⟩
    change B u + T u = y
    rw [h, add_sub_cancel]

/-- The adjoint of a sum with a bounded operator. -/
theorem adjoint_vadd [CompleteSpace K] (B : H →L[𝕜] K) (hd : Dense (T.domain : Set H)) :
    ((B : H →ₗ[𝕜] K) +ᵥ T)† = (ContinuousLinearMap.adjoint B : K →ₗ[𝕜] H) +ᵥ T† := by
  have hd' : Dense (((B : H →ₗ[𝕜] K) +ᵥ T).domain : Set H) := hd
  apply eq_of_eq_graph
  ext ⟨y, z⟩
  rw [mem_graph_vadd_iff, mem_graph_adjoint_iff hd, mem_graph_adjoint_iff hd']
  refine forall_congr' fun x => ?_
  change ⟪B x + T x, y⟫_𝕜 = _ ↔ _
  rw [inner_add_left, inner_sub_right, eq_sub_iff_add_eq']
  change _ ↔ ⟪(x : H), ContinuousLinearMap.adjoint B y⟫_𝕜 + _ = _
  rw [ContinuousLinearMap.adjoint_inner_right]

/-- The sum of a self-adjoint operator and a bounded self-adjoint operator is self-adjoint. -/
theorem _root_.IsSelfAdjoint.vadd_clm {A : H →ₗ.[𝕜] H} (hA : IsSelfAdjoint A) {B : H →L[𝕜] H}
    (hB : IsSelfAdjoint B) : IsSelfAdjoint ((B : H →ₗ[𝕜] H) +ᵥ A) := by
  rw [isSelfAdjoint_def] at hA ⊢
  rw [adjoint_vadd B (isSelfAdjoint_def.2 hA).dense_domain, hA,
    ContinuousLinearMap.isSelfAdjoint_iff'.1 hB]

/-! ### Inverses of bounded self-adjoint operators -/

/-- The inverse of an injective bounded self-adjoint operator is self-adjoint. -/
theorem _root_.ContinuousLinearMap.isSelfAdjoint_inverse {B : H →L[𝕜] H} (hB : IsSelfAdjoint B)
    (hi : Function.Injective B) : IsSelfAdjoint ((B : H →ₗ[𝕜] H).toPMap ⊤).inverse := by
  set S := (B : H →ₗ[𝕜] H).toPMap ⊤ with hSdef
  have hsymm (x y : H) : ⟪B x, y⟫_𝕜 = ⟪x, B y⟫_𝕜 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.isSelfAdjoint_iff'.1 hB]
  have hker : S.ker = ⊥ := by
    rw [hSdef, LinearMap.toPMap_ker, top_inf_eq]
    exact LinearMap.ker_eq_bot.2 hi
  have hgraph (x y : H) : (x, y) ∈ S.inverse.graph ↔ B y = x := by
    rw [inverse_graph hker]
    simp [S, mem_graph_iff]
  have hd : Dense (S.inverse.domain : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro z hz
    apply hi
    rw [ContinuousLinearMap.map_zero, ← inner_self_eq_zero (𝕜 := 𝕜), ← hsymm]
    exact hz _ (mem_domain_of_mem_graph ((hgraph _ _).2 rfl))
  rw [isSelfAdjoint_def]
  apply eq_of_eq_graph
  ext ⟨y, z⟩
  rw [mem_graph_adjoint_iff hd, hgraph]
  constructor
  · intro h
    refine ext_inner_left 𝕜 fun w => ?_
    have hw : (B w, w) ∈ S.inverse.graph := (hgraph _ _).2 rfl
    obtain ⟨u, hu1, hu2⟩ := (mem_graph_iff _).1 hw
    have := h u
    simp only at hu1 hu2
    rw [hu1, hu2, hsymm] at this
    exact this.symm
  · rintro rfl x
    obtain ⟨u, hu⟩ : ∃ u, S.inverse x = u := ⟨_, rfl⟩
    have h1 : B u = x := (hgraph _ _).1 (hu ▸ S.inverse.mem_graph x)
    rw [hu, ← h1, hsymm]

/-! ### The operator `T† T` -/

variable (T) in
/-- The operator `T† T`, on its natural domain. -/
noncomputable def adjointCompSelf : H →ₗ.[𝕜] H :=
  (T†).comp (T.domRestrict (((T†).domain.comap T.toFun).map T.domain.subtype)) (by
    rintro ⟨x, hx⟩
    obtain ⟨⟨y, hy, rfl⟩, _⟩ := hx
    exact hy)

theorem mem_domain_adjointCompSelf_iff {x : H} :
    x ∈ T.adjointCompSelf.domain ↔ ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ ∈ T†.domain := by
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    exact ⟨h, hy⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨⟨x, hx⟩, h, rfl⟩, hx⟩

theorem domain_adjointCompSelf_le : T.adjointCompSelf.domain ≤ T.domain :=
  fun _ hx => (mem_domain_adjointCompSelf_iff.1 hx).1

theorem adjointCompSelf_apply (x : T.adjointCompSelf.domain) :
    T.adjointCompSelf x = T† ⟨T ⟨x, domain_adjointCompSelf_le x.2⟩,
      (mem_domain_adjointCompSelf_iff.1 x.2).2⟩ := rfl

/-- The graph of `T† T`: the pairs `(x, T† (T x))`. -/
theorem mem_graph_adjointCompSelf_iff_exists {x g : H} :
    (x, g) ∈ T.adjointCompSelf.graph ↔ ∃ y, (x, y) ∈ T.graph ∧ (y, g) ∈ T†.graph := by
  constructor
  · intro h
    obtain ⟨u, rfl, rfl⟩ := (mem_graph_iff _).1 h
    exact ⟨_, T.mem_graph ⟨u, domain_adjointCompSelf_le u.2⟩, (T†).mem_graph
      ⟨_, (mem_domain_adjointCompSelf_iff.1 u.2).2⟩⟩
  · rintro ⟨y, h1, h2⟩
    obtain ⟨u, rfl, rfl⟩ := (mem_graph_iff _).1 h1
    obtain ⟨v, hv, rfl⟩ := (mem_graph_iff _).1 h2
    have hv' : (v : K) = T u := hv
    refine (mem_graph_iff _).2 ⟨⟨u, mem_domain_adjointCompSelf_iff.2 ⟨u.2, hv' ▸ v.2⟩⟩, rfl, ?_⟩
    rw [adjointCompSelf_apply]
    exact congrArg _ (Subtype.ext hv'.symm)

/-- Weak characterisation of `T† T`. -/
theorem mem_graph_adjointCompSelf_iff (hd : Dense (T.domain : Set H)) {x g : H} :
    (x, g) ∈ T.adjointCompSelf.graph ↔
      ∃ hx : x ∈ T.domain, ∀ y : T.domain, ⟪T ⟨x, hx⟩, T y⟫_𝕜 = ⟪g, (y : H)⟫_𝕜 := by
  rw [mem_graph_iff]
  constructor
  · rintro ⟨u, rfl, rfl⟩
    refine ⟨domain_adjointCompSelf_le u.2, fun y => ?_⟩
    exact (adjoint_isFormalAdjoint hd ⟨T ⟨u, domain_adjointCompSelf_le u.2⟩,
      (mem_domain_adjointCompSelf_iff.1 u.2).2⟩ y).symm
  · rintro ⟨hx, h⟩
    have h1 : T ⟨x, hx⟩ ∈ T†.domain :=
      mem_adjoint_domain_of_exists _ ⟨g, fun y => (h y).symm⟩
    refine ⟨⟨x, mem_domain_adjointCompSelf_iff.2 ⟨hx, h1⟩⟩, rfl, ?_⟩
    rw [adjointCompSelf_apply]
    exact adjoint_apply_eq hd _ fun y => (h y).symm

theorem inner_adjointCompSelf (hd : Dense (T.domain : Set H)) (x : T.adjointCompSelf.domain)
    (y : T.domain) :
    ⟪T.adjointCompSelf x, (y : H)⟫_𝕜 = ⟪T ⟨x, domain_adjointCompSelf_le x.2⟩, T y⟫_𝕜 := by
  rw [adjointCompSelf_apply]
  exact adjoint_isFormalAdjoint hd _ y

theorem ker_adjointCompSelf (hd : Dense (T.domain : Set H)) : T.adjointCompSelf.ker = T.ker := by
  ext x
  rw [mem_ker_iff, mem_ker_iff]
  constructor
  · rintro ⟨u, rfl, hu⟩
    refine ⟨⟨u, domain_adjointCompSelf_le u.2⟩, rfl, ?_⟩
    rw [← inner_self_eq_zero (𝕜 := 𝕜), ← inner_adjointCompSelf hd u ⟨u, _⟩, hu, inner_zero_left]
  · rintro ⟨u, rfl, hu⟩
    have : ((u : H), (0 : H)) ∈ T.adjointCompSelf.graph :=
      (mem_graph_adjointCompSelf_iff hd).2 ⟨u.2, fun y => by
        rw [Subtype.coe_eta, hu, inner_zero_left, inner_zero_left]⟩
    obtain ⟨v, hv1, hv2⟩ := (mem_graph_iff _).1 this
    exact ⟨v, hv1.symm, hv2⟩

/-- For an everywhere defined bounded operator, `T† T` is the product of bounded operators. -/
theorem adjointCompSelf_toPMap [CompleteSpace K] (A : H →L[𝕜] K) :
    ((A : H →ₗ[𝕜] K).toPMap ⊤).adjointCompSelf =
      ((ContinuousLinearMap.adjoint A ∘L A : H →L[𝕜] H) : H →ₗ[𝕜] H).toPMap ⊤ := by
  have hd : Dense (((A : H →ₗ[𝕜] K).toPMap ⊤).domain : Set H) := dense_univ
  apply eq_of_eq_graph
  ext ⟨x, g⟩
  rw [mem_graph_adjointCompSelf_iff hd, mem_graph_iff]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨⟨x, trivial⟩, rfl, ext_inner_right 𝕜 fun y => ?_⟩
    rw [← h ⟨y, trivial⟩]
    exact ContinuousLinearMap.adjoint_inner_left A y (A x)
  · rintro ⟨⟨x, hx⟩, rfl, rfl⟩
    exact ⟨hx, fun y => (ContinuousLinearMap.adjoint_inner_left A (y : H) (A x)).symm⟩

section resolventSq

variable [CompleteSpace K]

variable (T) in
/-- The upper left corner of the projection onto the graph of `T`. It is `(1 + T† T)⁻¹` if `T` is
closed and densely defined, see `LinearPMap.mem_graph_adjointCompSelf_iff_resolventSq`. -/
noncomputable def resolventSq : H →L[𝕜] H :=
  fstL 2 𝕜 H K ∘L T.graphProj ∘L
    ((prodContinuousLinearEquiv 2 𝕜 H K).symm : H × K →L[𝕜] WithLp 2 (H × K)) ∘L
      ContinuousLinearMap.inl 𝕜 H K

theorem resolventSq_apply (f : H) : T.resolventSq f = (T.graphProj (toLp 2 (f, 0))).fst := rfl

theorem inner_graphProj (z w : WithLp 2 (H × K)) :
    ⟪T.graphProj z, w⟫_𝕜 = ⟪z, T.graphProj w⟫_𝕜 :=
  Submodule.inner_starProjection_left_eq_right _ _ _

/-- The vector `x = resolventSq T f` solves `x + T† T x = f` in the weak sense, and it is the only
solution. -/
theorem resolventSq_apply_eq_iff (hT : T.IsClosed) {f x : H} :
    T.resolventSq f = x ↔ ∃ hx : x ∈ T.domain, ∀ y : T.domain,
      ⟪x, (y : H)⟫_𝕜 + ⟪T ⟨x, hx⟩, T y⟫_𝕜 = ⟪f, (y : H)⟫_𝕜 := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := T.toGraph_surjective ⟨_, graphProj_mem hT (toLp 2 (f, 0))⟩
    have hu' : (T.toGraph u : WithLp 2 (H × K)) = T.graphProj (toLp 2 (f, 0)) :=
      congrArg Subtype.val hu
    have hux : (u : H) = x := by rw [← h, resolventSq_apply, ← hu', toGraph_fst]
    subst hux
    refine ⟨u.2, fun y => ?_⟩
    have h1 : ⟪T.graphProj (toLp 2 (f, 0)), (T.toGraph y : WithLp 2 (H × K))⟫_𝕜 =
        ⟪toLp 2 (f, (0 : K)), (T.toGraph y : WithLp 2 (H × K))⟫_𝕜 := by
      rw [inner_graphProj, (graphProj_eq_self_iff hT).2 (T.toGraph y).2]
    rw [← hu', prod_inner_apply, prod_inner_apply] at h1
    simpa using h1
  · rintro ⟨hx, h⟩
    have h1 : T.graphProj (toLp 2 (f, 0)) = T.toGraph ⟨x, hx⟩ := by
      rw [graphProj]
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (Submodule.le_topologicalClosure _ (T.toGraph ⟨x, hx⟩).2) fun w hw => ?_
      rw [hT.topologicalClosure_graphL2] at hw
      obtain ⟨y, hy⟩ := T.toGraph_surjective ⟨w, hw⟩
      obtain rfl : (T.toGraph y : WithLp 2 (H × K)) = w := congrArg Subtype.val hy
      rw [inner_sub_left, sub_eq_zero, prod_inner_apply, prod_inner_apply]
      simpa using (h y).symm
    rw [resolventSq_apply, h1, toGraph_fst]

theorem isSelfAdjoint_resolventSq : IsSelfAdjoint T.resolventSq := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  have h := inner_graphProj (T := T) (toLp 2 (f, 0)) (toLp 2 (g, 0))
  rw [prod_inner_apply, prod_inner_apply] at h
  simp only [inner_zero_left, inner_zero_right, add_zero] at h
  exact h

/-- `resolventSq T` is the inverse of `1 + T† T`. -/
theorem mem_graph_adjointCompSelf_iff_resolventSq (hT : T.IsClosed)
    (hd : Dense (T.domain : Set H)) {x g : H} :
    (x, g) ∈ T.adjointCompSelf.graph ↔ T.resolventSq (x + g) = x := by
  rw [mem_graph_adjointCompSelf_iff hd, resolventSq_apply_eq_iff hT]
  refine exists_congr fun hx => forall_congr' fun y => ?_
  rw [inner_add_left, add_right_inj]

theorem resolventSq_injective (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) :
    Function.Injective T.resolventSq := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h : ((0 : H), f) ∈ T.adjointCompSelf.graph := by
    rw [mem_graph_adjointCompSelf_iff_resolventSq hT hd, zero_add, hf]
  exact graph_fst_eq_zero_snd _ h rfl

/-- **Von Neumann's theorem**: `T† T` is self-adjoint if `T` is closed and densely defined. -/
theorem isSelfAdjoint_adjointCompSelf (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) :
    IsSelfAdjoint T.adjointCompSelf := by
  set S := (T.resolventSq : H →ₗ[𝕜] H).toPMap ⊤ with hSdef
  have hker : S.ker = ⊥ := by
    rw [hSdef, LinearMap.toPMap_ker, top_inf_eq]
    exact LinearMap.ker_eq_bot.2 (resolventSq_injective hT hd)
  have h1 : IsSelfAdjoint S.inverse :=
    ContinuousLinearMap.isSelfAdjoint_inverse isSelfAdjoint_resolventSq
      (resolventSq_injective hT hd)
  have h2 : T.adjointCompSelf =
      ((-ContinuousLinearMap.id 𝕜 H : H →L[𝕜] H) : H →ₗ[𝕜] H) +ᵥ S.inverse := by
    apply eq_of_eq_graph
    ext ⟨x, g⟩
    rw [mem_graph_vadd_iff, mem_graph_adjointCompSelf_iff_resolventSq hT hd, inverse_graph hker]
    simp [S, mem_graph_iff, add_comm]
  rw [h2]
  refine h1.vadd_clm ?_
  exact (IsSelfAdjoint.one (H →L[𝕜] H)).neg

/-- The domain of `T† T` is a core of `T`. -/
theorem hasCore_domain_adjointCompSelf (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) :
    T.HasCore T.adjointCompSelf.domain := by
  have := completeSpace_graphL2 hT
  set S : Submodule 𝕜 T.graphL2 := T.adjointCompSelf.domain.comap (T.graphFst : _ →ₗ[𝕜] H)
  have hS : S.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨y, rfl⟩ := T.toGraph_surjective z
    -- take `x = (1 + T† T)⁻¹ y`
    obtain ⟨hx, h⟩ := (resolventSq_apply_eq_iff hT (f := (y : H))).1 rfl
    have h1 : T.toGraph ⟨_, hx⟩ ∈ S := by
      have : (T.resolventSq y, (y : H) - T.resolventSq y) ∈ T.adjointCompSelf.graph := by
        rw [mem_graph_adjointCompSelf_iff_resolventSq hT hd, add_sub_cancel]
      exact mem_domain_of_mem_graph this
    have h2 := hz _ h1
    rw [inner_toGraph, h y, inner_self_eq_zero] at h2
    have : y = 0 := Subtype.ext h2
    rw [this, _root_.map_zero]
  rw [hasCore_iff_exists_seq hT domain_adjointCompSelf_le]
  intro x
  have hx : T.toGraph x ∈ S.topologicalClosure := hS ▸ Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hx
  obtain ⟨z, hz, hlim⟩ := hx
  choose u hu using fun n => T.toGraph_surjective (z n)
  refine ⟨u, fun n => ?_, ?_, ?_⟩
  · have := hz n
    rw [← hu n] at this
    exact this
  · refine ((T.graphFst.continuous.tendsto _).comp hlim).congr fun n => ?_
    rw [Function.comp_apply, ← hu n, graphFst_toGraph]
  · refine ((T.graphSnd.continuous.tendsto _).comp hlim).congr fun n => ?_
    rw [Function.comp_apply, ← hu n, graphSnd_toGraph]

end resolventSq

/-! ### Essentially self-adjoint operators -/

/-- An operator is essentially self-adjoint if its closure is self-adjoint. (If `T` is not
closable, Mathlib sets `T.closure = T`; as self-adjoint operators are closed, such a `T` is not
essentially self-adjoint.) -/
def IsEssentiallySelfAdjoint (A : H →ₗ.[𝕜] H) : Prop := IsSelfAdjoint A.closure

variable {A : H →ₗ.[𝕜] H}

theorem _root_.IsSelfAdjoint.closure_eq (hA : IsSelfAdjoint A) : A.closure = A :=
  eq_of_eq_graph (by
    rw [← hA.isClosed.isClosable.graph_closure_eq_closure_graph]
    exact _root_.IsClosed.submodule_topologicalClosure_eq hA.isClosed)

theorem _root_.IsSelfAdjoint.isEssentiallySelfAdjoint (hA : IsSelfAdjoint A) :
    A.IsEssentiallySelfAdjoint := by
  rwa [IsEssentiallySelfAdjoint, hA.closure_eq]

theorem IsEssentiallySelfAdjoint.isClosable (hA : A.IsEssentiallySelfAdjoint) : A.IsClosable :=
  (IsSelfAdjoint.isClosed hA).isClosable.leIsClosable A.le_closure

/-- The operator is symmetric. -/
theorem IsEssentiallySelfAdjoint.isFormalAdjoint (hA : A.IsEssentiallySelfAdjoint) :
    A.IsFormalAdjoint A := by
  intro x y
  have h := adjoint_isFormalAdjoint (IsSelfAdjoint.dense_domain hA)
  rw [isSelfAdjoint_def.1 hA] at h
  have hx := A.le_closure.2 (x := x) (y := ⟨x, A.le_closure.1 x.2⟩) rfl
  have hy := A.le_closure.2 (x := y) (y := ⟨y, A.le_closure.1 y.2⟩) rfl
  rw [hx, hy]
  exact h ⟨x, _⟩ ⟨y, _⟩

theorem isEssentiallySelfAdjoint_iff_adjoint_eq_closure (hd : Dense (A.domain : Set H)) :
    A.IsEssentiallySelfAdjoint ↔ A† = A.closure := by
  rw [IsEssentiallySelfAdjoint, isSelfAdjoint_def, adjoint_closure hd]

/-- A densely defined operator is essentially self-adjoint if and only if it is symmetric and its
adjoint is symmetric. -/
theorem isEssentiallySelfAdjoint_iff_adjoint_symmetric (hd : Dense (A.domain : Set H)) :
    A.IsEssentiallySelfAdjoint ↔ A.IsFormalAdjoint A ∧ A†.IsFormalAdjoint A† := by
  constructor
  · intro h
    refine ⟨h.isFormalAdjoint, ?_⟩
    rw [(isEssentiallySelfAdjoint_iff_adjoint_eq_closure hd).1 h]
    exact IsEssentiallySelfAdjoint.isFormalAdjoint (IsSelfAdjoint.isEssentiallySelfAdjoint h)
  · rintro ⟨h1, h2⟩
    have h3 : A ≤ A† := h1.le_adjoint hd
    have h4 : A.IsClosable := (adjoint_isClosed hd).isClosable.leIsClosable h3
    have h5 : Dense (A†.domain : Set H) := hd.mono h3.1
    rw [isEssentiallySelfAdjoint_iff_adjoint_eq_closure hd]
    refine le_antisymm ?_ ?_
    · rw [← adjoint_adjoint h4 hd]
      exact h2.le_adjoint h5
    · refine le_of_le_graph ?_
      rw [← h4.graph_closure_eq_closure_graph]
      exact Submodule.topologicalClosure_minimal _ (le_graph_of_le h3) (adjoint_isClosed hd)

/-- An essentially self-adjoint operator has only one self-adjoint extension. -/
theorem IsEssentiallySelfAdjoint.eq_closure (hA : A.IsEssentiallySelfAdjoint) {S : H →ₗ.[𝕜] H}
    (hS : IsSelfAdjoint S) (h : A ≤ S) : S = A.closure := by
  have h1 : A.closure ≤ S := by
    refine le_of_le_graph ?_
    rw [← hA.isClosable.graph_closure_eq_closure_graph]
    exact Submodule.topologicalClosure_minimal _ (le_graph_of_le h) hS.isClosed
  refine le_antisymm ?_ h1
  have h2 := adjoint_mono (IsSelfAdjoint.dense_domain hA) h1
  rwa [isSelfAdjoint_def.1 hS, isSelfAdjoint_def.1 hA] at h2

/-- The sum of an essentially self-adjoint operator and a bounded self-adjoint one. -/
theorem IsEssentiallySelfAdjoint.vadd_clm (hd : Dense (A.domain : Set H))
    (hA : A.IsEssentiallySelfAdjoint) {B : H →L[𝕜] H} (hB : IsSelfAdjoint B) :
    ((B : H →ₗ[𝕜] H) +ᵥ A).IsEssentiallySelfAdjoint := by
  have hd' : Dense (((B : H →ₗ[𝕜] H) +ᵥ A).domain : Set H) := hd
  obtain ⟨h1, h2⟩ := (isEssentiallySelfAdjoint_iff_adjoint_symmetric hd).1 hA
  have hsymm (x y : H) : ⟪B x, y⟫_𝕜 = ⟪x, B y⟫_𝕜 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.isSelfAdjoint_iff'.1 hB]
  rw [isEssentiallySelfAdjoint_iff_adjoint_symmetric hd', adjoint_vadd B hd,
    ContinuousLinearMap.isSelfAdjoint_iff'.1 hB]
  constructor
  · intro x y
    change ⟪B x + A x, _⟫_𝕜 = ⟪_, B y + A y⟫_𝕜
    rw [inner_add_left, inner_add_right, hsymm]
    exact congrArg _ (h1 x y)
  · intro x y
    change ⟪B x + A† x, _⟫_𝕜 = ⟪_, B y + A† y⟫_𝕜
    rw [inner_add_left, inner_add_right, hsymm]
    exact congrArg _ (h2 x y)

omit [CompleteSpace H] in
/-- **Sums of anticommuting operators.** If `A` and `B` are symmetric, both products `A (B x)` and
`B (A x)` are defined and `A (B x) + B (A x) = 0`, then the squares of the norms of `A x` and `B x`
add up. -/
theorem norm_sq_add_of_anticomm {B : H →ₗ.[𝕜] H} (hA : A.IsFormalAdjoint A)
    (hB : B.IsFormalAdjoint B) {x : H} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain)
    (hAB : B ⟨x, hxB⟩ ∈ A.domain) (hBA : A ⟨x, hxA⟩ ∈ B.domain)
    (h : A ⟨_, hAB⟩ + B ⟨_, hBA⟩ = 0) :
    ‖A ⟨x, hxA⟩ + B ⟨x, hxB⟩‖ ^ 2 = ‖A ⟨x, hxA⟩‖ ^ 2 + ‖B ⟨x, hxB⟩‖ ^ 2 := by
  have h1 : ⟪A ⟨x, hxA⟩, B ⟨x, hxB⟩⟫_𝕜 = ⟪x, A ⟨_, hAB⟩⟫_𝕜 := hA ⟨x, hxA⟩ ⟨_, hAB⟩
  have h2 : ⟪B ⟨x, hxB⟩, A ⟨x, hxA⟩⟫_𝕜 = ⟪x, B ⟨_, hBA⟩⟫_𝕜 := hB ⟨x, hxB⟩ ⟨_, hBA⟩
  have h3 : ⟪A ⟨x, hxA⟩, B ⟨x, hxB⟩⟫_𝕜 + ⟪B ⟨x, hxB⟩, A ⟨x, hxA⟩⟫_𝕜 = 0 := by
    rw [h1, h2, ← inner_add_right, h, inner_zero_right]
  have h4 : RCLike.re ⟪A ⟨x, hxA⟩, B ⟨x, hxB⟩⟫_𝕜 = 0 := by
    have := congrArg RCLike.re h3
    rw [_root_.map_add, ← inner_conj_symm (𝕜 := 𝕜) (B ⟨x, hxB⟩), RCLike.conj_re,
      _root_.map_zero] at this
    linarith
  rw [norm_add_sq (𝕜 := 𝕜), h4]
  ring

end LinearPMap

/-! ### The range criterion -/

section Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

namespace LinearPMap

/-- A symmetric, densely defined operator `A` on a complex Hilbert space is essentially
self-adjoint if the ranges of `A + i` and `A - i` are dense. -/
theorem isEssentiallySelfAdjoint_of_dense_range (hd : Dense (A.domain : Set H))
    (hA : A.IsFormalAdjoint A)
    (h1 : Dense (Set.range fun x : A.domain => A x + Complex.I • (x : H)))
    (h2 : Dense (Set.range fun x : A.domain => A x - Complex.I • (x : H))) :
    A.IsEssentiallySelfAdjoint := by
  have hle : A ≤ A† := hA.le_adjoint hd
  have hcl : A.IsClosable := (adjoint_isClosed hd).isClosable.leIsClosable hle
  have hle' : A.closure.graph ≤ A†.graph := by
    rw [← hcl.graph_closure_eq_closure_graph]
    exact Submodule.topologicalClosure_minimal _ (le_graph_of_le hle) (adjoint_isClosed hd)
  rw [isEssentiallySelfAdjoint_iff_adjoint_eq_closure hd]
  refine le_antisymm (le_of_le_graph ?_) (le_of_le_graph hle')
  rintro ⟨y, y'⟩ hy
  -- the norm of `A x - i x`
  have hnorm (x : A.domain) : ‖A x - Complex.I • (x : H)‖ ^ 2 = ‖A x‖ ^ 2 + ‖(x : H)‖ ^ 2 := by
    have h : (⟪A x, (x : H)⟫_ℂ).im = 0 := by
      rw [← Complex.conj_eq_iff_im, inner_conj_symm]
      exact (hA x x).symm
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_I, one_mul]
    simp [h]
  -- approximate `A† y - i y` by `A x - i x`
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (h2 (y' - Complex.I • y))
  choose x hx using hu
  have hcauchy : CauchySeq u := hlim.cauchySeq
  have hsub (n m : ℕ) : u n - u m = A (x n - x m) - Complex.I • ((x n - x m : A.domain) : H) := by
    rw [← hx n, ← hx m, A.map_sub, Submodule.coe_sub, smul_sub]
    beta_reduce
    abel
  have hc1 : CauchySeq fun n => (x n : H) := by
    rw [Metric.cauchySeq_iff'] at hcauchy ⊢
    refine fun ε hε => (hcauchy ε hε).imp fun N hN n hn => lt_of_le_of_lt ?_ (hN n hn)
    rw [dist_eq_norm, dist_eq_norm, hsub]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hnorm]
    exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc1
  have hb : Tendsto (fun n => A (x n)) atTop (𝓝 (y' - Complex.I • y + Complex.I • a)) := by
    refine (hlim.add (ha.const_smul Complex.I)).congr fun n => ?_
    rw [← hx n, sub_add_cancel]
  have hmem : (a, y' - Complex.I • y + Complex.I • a) ∈ A.closure.graph := by
    rw [← hcl.graph_closure_eq_closure_graph, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact mem_closure_of_tendsto (ha.prodMk_nhds hb) (Eventually.of_forall fun n => A.mem_graph _)
  -- the difference is orthogonal to the range of `A + i`
  have hdiff := A†.graph.sub_mem hy (hle' hmem)
  rw [Prod.mk_sub_mk, mem_graph_adjoint_iff hd] at hdiff
  have hzero : y - a = 0 := by
    refine h1.eq_zero_of_inner_right ℂ ?_
    rintro _ ⟨v, rfl⟩
    have h : y' - (y' - Complex.I • y + Complex.I • a) = Complex.I • (y - a) := by
      rw [smul_sub]
      abel
    beta_reduce
    rw [inner_add_left, hdiff v, h, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring
  obtain rfl : y = a := sub_eq_zero.1 hzero
  rwa [sub_add_cancel] at hmem

/-- The range of `A + c` is dense if `A` is essentially self-adjoint and `c` is not real. For the
range of `A - c` use the number `-c`. -/
theorem IsEssentiallySelfAdjoint.dense_range_add_smul (hd : Dense (A.domain : Set H))
    (hA : A.IsEssentiallySelfAdjoint) {c : ℂ} (hc : (starRingEnd ℂ) c ≠ c) :
    Dense (Set.range fun x : A.domain => A x + c • (x : H)) := by
  have h1 : (Set.range fun x : A.domain => A x + c • (x : H)) =
      (LinearMap.range (A.toFun + c • A.domain.subtype) : Set H) := rfl
  rw [h1, Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  -- `y` is an eigenvector of `A†` for the eigenvalue `- conj c`
  have h2 : (y, -(starRingEnd ℂ) c • y) ∈ A†.graph := by
    rw [mem_graph_adjoint_iff hd]
    intro x
    have h3 : ⟪A x + c • (x : H), y⟫_ℂ = 0 := hy _ ⟨x, rfl⟩
    rw [inner_add_left, inner_smul_left] at h3
    rw [inner_smul_right, neg_mul]
    exact eq_neg_of_add_eq_zero_left h3
  obtain ⟨u, rfl, hu⟩ := (mem_graph_iff _).1 h2
  have h4 := ((isEssentiallySelfAdjoint_iff_adjoint_symmetric hd).1 hA).2 u u
  rw [hu, inner_smul_left, inner_smul_right, _root_.map_neg, Complex.conj_conj, neg_mul, neg_mul,
    neg_inj] at h4
  by_contra h0
  exact hc (mul_right_cancel₀ (inner_self_ne_zero.2 h0) h4).symm

/-- **The basic criterion**: a symmetric, densely defined operator `A` on a complex Hilbert space is
essentially self-adjoint if and only if the ranges of `A + i` and `A - i` are dense. -/
theorem isEssentiallySelfAdjoint_iff_dense_range (hd : Dense (A.domain : Set H))
    (hA : A.IsFormalAdjoint A) : A.IsEssentiallySelfAdjoint ↔
      Dense (Set.range fun x : A.domain => A x + Complex.I • (x : H)) ∧
        Dense (Set.range fun x : A.domain => A x - Complex.I • (x : H)) := by
  refine ⟨fun h => ⟨h.dense_range_add_smul hd ?_, ?_⟩,
    fun h => isEssentiallySelfAdjoint_of_dense_range hd hA h.1 h.2⟩
  · rw [Complex.conj_I]
    exact neg_ne_self.2 Complex.I_ne_zero
  · have h1 := h.dense_range_add_smul hd (c := -Complex.I) (by
      rw [_root_.map_neg, Complex.conj_I, neg_neg]
      exact (neg_ne_self.2 Complex.I_ne_zero).symm)
    simpa only [neg_smul, ← sub_eq_add_neg] using h1

end LinearPMap

end Complex
