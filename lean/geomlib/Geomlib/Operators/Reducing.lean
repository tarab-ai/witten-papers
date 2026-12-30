/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.AdjointCompSelf

/-!
# Reducing subspaces, and invariants of a group of symmetries

Let `T : H →ₗ.[𝕜] K` and let `M ≤ H`, `N ≤ K` be closed subspaces. We say that `M`, `N` *reduce*
`T` if `T P_M x = P_N T x` for all `x` in the domain of `T` (and `P_M x` lies in the domain). For
`H = K`, `M = N` this is the usual notion of a reducing subspace. Two different spaces occur for
operators which are odd for a grading: they map even vectors to odd ones.

## Main definitions

* `LinearPMap.part T M N`: the operator from `M` to `N` whose graph is the graph of `T`
  intersected with `M × N`.
* `LinearPMap.Reduces T M N`: the projections onto `M` and `N` map the graph into itself.
* `LinearPMap.jointEigenspace U c`: the vectors `x` with `U i x = c i • x` for all `i`.

## Main results

* `LinearPMap.Reduces.adjoint_part`: the adjoint of the part of `T` is the part of the adjoint.
* `LinearPMap.Reduces.isSelfAdjoint_part`: parts of self-adjoint operators are self-adjoint.
* `LinearPMap.Reduces.hasCore_part`: a core which is invariant under the projection gives a core.
* `LinearPMap.Reduces.graphProj_part`: the projection onto the graph of the part.
* `LinearPMap.reduces_jointEigenspace`: the simultaneous eigenvectors of any family of unitary
  symmetries reduce the operator. In particular this holds for the invariants of any group
  (`LinearPMap.reduces_fixedPoints`); no topology on the group and no invariant measure is needed.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

namespace LinearPMap

variable (T : H →ₗ.[𝕜] K) (M : Submodule 𝕜 H) (N : Submodule 𝕜 K)

/-! ### The part of an operator -/

/-- The part of `T` in `M × N`: the operator from `M` to `N`, defined on the vectors `x ∈ M` of the
domain of `T` with `T x ∈ N`. -/
def part : M →ₗ.[𝕜] N where
  domain :=
    { carrier := {x | ∃ hx : (x : H) ∈ T.domain, T ⟨x, hx⟩ ∈ N}
      add_mem' := fun ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨T.domain.add_mem hx hy, by
        have := T.map_add ⟨_, hx⟩ ⟨_, hy⟩
        exact this ▸ N.add_mem hx' hy'⟩
      zero_mem' := ⟨T.domain.zero_mem, by
        have := T.map_zero
        exact this ▸ N.zero_mem⟩
      smul_mem' := fun c _ ⟨hx, hx'⟩ => ⟨T.domain.smul_mem c hx, by
        have := T.map_smul c ⟨_, hx⟩
        exact this ▸ N.smul_mem c hx'⟩ }
  toFun :=
    { toFun x := ⟨T ⟨(x : M), x.2.1⟩, x.2.2⟩
      map_add' x y := Subtype.ext (T.map_add ⟨(x : M), x.2.1⟩ ⟨(y : M), y.2.1⟩)
      map_smul' c x := Subtype.ext (T.map_smul c ⟨(x : M), x.2.1⟩) }

variable {T M N}

theorem mem_domain_part_iff {x : M} :
    x ∈ (T.part M N).domain ↔ ∃ hx : (x : H) ∈ T.domain, T ⟨x, hx⟩ ∈ N := Iff.rfl

theorem mem_domain_of_mem_domain_part {x : M} (hx : x ∈ (T.part M N).domain) :
    (x : H) ∈ T.domain := (mem_domain_part_iff.1 hx).1

theorem coe_part_apply (x : (T.part M N).domain) :
    (T.part M N x : K) = T ⟨x, mem_domain_of_mem_domain_part x.2⟩ := rfl

theorem mem_graph_part_iff {x : M} {y : N} :
    (x, y) ∈ (T.part M N).graph ↔ ((x : H), (y : K)) ∈ T.graph := by
  rw [mem_graph_iff, mem_graph_iff]
  constructor
  · rintro ⟨u, rfl, rfl⟩
    exact ⟨⟨u, mem_domain_of_mem_domain_part u.2⟩, rfl, rfl⟩
  · rintro ⟨u, hu, h⟩
    have hx : (x : H) ∈ T.domain := by
      have := u.2
      rwa [hu] at this
    obtain rfl : u = ⟨x, hx⟩ := Subtype.ext hu
    exact ⟨⟨x, mem_domain_part_iff.2 ⟨hx, h ▸ y.2⟩⟩, rfl, Subtype.ext h⟩

/-- The part of a closed operator is closed. -/
theorem IsClosed.part (hT : T.IsClosed) : (T.part M N).IsClosed := by
  have : ((T.part M N).graph : Set (M × N)) =
      (fun p : M × N => ((p.1 : H), (p.2 : K))) ⁻¹' (T.graph : Set (H × K)) := by
    ext ⟨x, y⟩
    exact mem_graph_part_iff
  rw [LinearPMap.IsClosed, this]
  exact _root_.IsClosed.preimage (by fun_prop) hT

theorem mem_ker_part_iff {x : M} : x ∈ (T.part M N).ker ↔ (x : H) ∈ T.ker := by
  have h (S : H →ₗ.[𝕜] K) (x : H) : x ∈ S.ker ↔ (x, (0 : K)) ∈ S.graph := by
    rw [mem_ker_iff, mem_graph_iff]
    exact exists_congr fun y => and_congr_left' eq_comm
  have h' (S : M →ₗ.[𝕜] N) (x : M) : x ∈ S.ker ↔ (x, (0 : N)) ∈ S.graph := by
    rw [mem_ker_iff, mem_graph_iff]
    exact exists_congr fun y => and_congr_left' eq_comm
  rw [h, h', mem_graph_part_iff, Submodule.coe_zero]

/-! ### Reducing subspaces -/

variable [M.HasOrthogonalProjection] [N.HasOrthogonalProjection]

variable (T M N) in
/-- The closed subspaces `M` and `N` reduce the operator `T : H →ₗ.[𝕜] K` if the pair of the
orthogonal projections onto them maps the graph of `T` into itself; that is, `T P_M x = P_N T x`
for `x` in the domain, see `LinearPMap.reduces_iff`. -/
def Reduces : Prop :=
  ∀ ⦃x : H⦄ ⦃y : K⦄, (x, y) ∈ T.graph → (M.starProjection x, N.starProjection y) ∈ T.graph

theorem reduces_iff : T.Reduces M N ↔ ∀ x : T.domain,
    ∃ hx : M.starProjection x ∈ T.domain, T ⟨_, hx⟩ = N.starProjection (T x) := by
  constructor
  · intro h x
    obtain ⟨u, hu, hu'⟩ := (mem_graph_iff _).1 (h (T.mem_graph x))
    simp only at hu hu'
    exact ⟨hu ▸ u.2, by rw [← hu']; exact congrArg T (Subtype.ext hu.symm)⟩
  · intro h x y hxy
    obtain ⟨u, rfl, rfl⟩ := (mem_graph_iff _).1 hxy
    obtain ⟨h1, h2⟩ := h u
    exact (mem_graph_iff _).2 ⟨⟨_, h1⟩, rfl, h2⟩

namespace Reduces

theorem mem_domain (h : T.Reduces M N) {x : H} (hx : x ∈ T.domain) :
    M.starProjection x ∈ T.domain := (reduces_iff.1 h ⟨x, hx⟩).1

theorem map_proj (h : T.Reduces M N) (x : T.domain) :
    T ⟨M.starProjection x, h.mem_domain x.2⟩ = N.starProjection (T x) := (reduces_iff.1 h x).2

/-- The orthogonal complements reduce `T` as well. -/
theorem orthogonal (h : T.Reduces M N) : T.Reduces Mᗮ Nᗮ := by
  intro x y hxy
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val]
  exact T.graph.sub_mem hxy (h hxy)

/-- A reduced operator maps `M` to `N`. -/
theorem apply_mem (h : T.Reduces M N) {x : T.domain} (hx : (x : H) ∈ M) : T x ∈ N := by
  have h1 := h (T.mem_graph x)
  rw [Submodule.starProjection_eq_self_iff.2 hx] at h1
  rw [← Submodule.starProjection_eq_self_iff]
  exact T.mem_graph_snd_inj h1 (T.mem_graph x) rfl

theorem mem_domain_part_iff (h : T.Reduces M N) {x : M} :
    x ∈ (T.part M N).domain ↔ (x : H) ∈ T.domain :=
  ⟨mem_domain_of_mem_domain_part, fun hx =>
    LinearPMap.mem_domain_part_iff.2 ⟨hx, h.apply_mem (x := ⟨x, hx⟩) x.2⟩⟩

/-- The square of the norm of `T x` splits. -/
theorem norm_sq_apply (h : T.Reduces M N) (x : T.domain) :
    ‖T x‖ ^ 2 = ‖T ⟨_, h.mem_domain x.2⟩‖ ^ 2 + ‖T ⟨_, h.orthogonal.mem_domain x.2⟩‖ ^ 2 := by
  rw [h.map_proj, h.orthogonal.map_proj]
  exact Submodule.norm_sq_eq_add_norm_sq_starProjection _ _

theorem dense_domain_part (h : T.Reduces M N) (hd : Dense (T.domain : Set H)) :
    Dense ((T.part M N).domain : Set M) := by
  have h1 : DenseRange M.orthogonalProjectionOnto :=
    Function.Surjective.denseRange fun x =>
      ⟨x, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x⟩
  refine (h1.dense_image M.orthogonalProjectionOnto.continuous hd).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h.mem_domain_part_iff.2 (h.mem_domain hx)

section adjoint

variable [CompleteSpace H] [CompleteSpace K]

omit [CompleteSpace K] in
/-- If `M`, `N` reduce `T`, then `N`, `M` reduce the adjoint. -/
theorem adjoint (h : T.Reduces M N) (hd : Dense (T.domain : Set H)) : T†.Reduces N M := by
  intro y z hyz
  rw [mem_graph_adjoint_iff hd] at hyz ⊢
  intro x
  rw [← Submodule.inner_starProjection_left_eq_right,
    ← Submodule.inner_starProjection_left_eq_right, ← h.map_proj]
  exact hyz ⟨_, h.mem_domain x.2⟩

variable [CompleteSpace M]

omit [CompleteSpace K] in
/-- The adjoint of the part of `T` is the part of the adjoint of `T`. -/
theorem adjoint_part (h : T.Reduces M N) (hd : Dense (T.domain : Set H)) :
    (T.part M N)† = T†.part N M := by
  apply eq_of_eq_graph
  ext ⟨y, z⟩
  rw [mem_graph_part_iff, mem_graph_adjoint_iff (h.dense_domain_part hd),
    mem_graph_adjoint_iff hd]
  constructor
  · intro h1 x
    have hx := h.mem_domain x.2
    have h2 := h1 ⟨⟨_, M.starProjection_apply_mem x⟩, h.mem_domain_part_iff.2 hx⟩
    rw [Submodule.coe_inner, Submodule.coe_inner, coe_part_apply] at h2
    simp only at h2
    rw [h.map_proj x, Submodule.inner_starProjection_left_eq_right,
      Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 y.2, Submodule.starProjection_eq_self_iff.2 z.2] at h2
    exact h2
  · intro h1 x
    exact h1 ⟨x, mem_domain_of_mem_domain_part x.2⟩

/-- The part of a self-adjoint operator in a reducing subspace is self-adjoint. -/
theorem isSelfAdjoint_part {A : H →ₗ.[𝕜] H} (h : A.Reduces M M) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (A.part M M) := by
  rw [isSelfAdjoint_def, h.adjoint_part hA.dense_domain, isSelfAdjoint_def.1 hA]

end adjoint

/-- If a core of `T` is invariant under the projection onto `M`, its intersection with `M` is a
core of the part of `T`. -/
theorem hasCore_part (h : T.Reduces M N) (hT : T.IsClosed) {S : Submodule 𝕜 H} (hS : T.HasCore S)
    (hSM : ∀ x ∈ S, M.starProjection x ∈ S) : (T.part M N).HasCore (S.comap M.subtype) := by
  have hle : S.comap M.subtype ≤ (T.part M N).domain := fun x hx =>
    h.mem_domain_part_iff.2 (hS.le_domain hx)
  rw [hasCore_iff_exists_seq hT.part hle]
  intro x
  obtain ⟨u, hu, h1, h2⟩ := (hasCore_iff_exists_seq hT hS.le_domain).1 hS
    ⟨x, mem_domain_of_mem_domain_part x.2⟩
  have hx : M.starProjection (x : H) = x := Submodule.starProjection_eq_self_iff.2 (x : M).2
  have hTx : N.starProjection (T ⟨x, mem_domain_of_mem_domain_part x.2⟩) =
      T ⟨x, mem_domain_of_mem_domain_part x.2⟩ :=
    Submodule.starProjection_eq_self_iff.2 (T.part M N x).2
  refine ⟨fun n => ⟨⟨_, M.starProjection_apply_mem (u n)⟩,
    h.mem_domain_part_iff.2 (h.mem_domain (u n).2)⟩, fun n => hSM _ (hu n), ?_, ?_⟩
  · rw [tendsto_subtype_rng]
    have := (M.starProjection.continuous.tendsto _).comp h1
    rwa [hx] at this
  · rw [tendsto_subtype_rng]
    have := (N.starProjection.continuous.tendsto _).comp h2
    rw [hTx] at this
    exact this.congr fun n => (h.map_proj (u n)).symm

end Reduces

/-! ### The projection onto the graph of the part -/

variable (M N) in
/-- The inclusion `M ⊕ N → H ⊕ K` of Hilbert spaces. -/
noncomputable def prodSubtypeL2 : WithLp 2 (M × N) →ₗᵢ[𝕜] WithLp 2 (H × K) where
  toFun z := toLp 2 ((z.fst : H), (z.snd : K))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [prod_norm_sq_eq_of_L2, prod_norm_sq_eq_of_L2]
    rfl

omit [M.HasOrthogonalProjection] [N.HasOrthogonalProjection] in
@[simp]
theorem prodSubtypeL2_apply (z : WithLp 2 (M × N)) :
    prodSubtypeL2 M N z = toLp 2 ((z.fst : H), (z.snd : K)) := rfl

/-- The projection onto the graph of the part of `T` is the restriction of the projection onto the
graph of `T`. -/
theorem Reduces.graphProj_part [CompleteSpace H] [CompleteSpace K] [CompleteSpace M]
    [CompleteSpace N] (h : T.Reduces M N) (hT : T.IsClosed) (z : WithLp 2 (M × N)) :
    prodSubtypeL2 M N ((T.part M N).graphProj z) = T.graphProj (prodSubtypeL2 M N z) := by
  symm
  rw [graphProj]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · exact Submodule.le_topologicalClosure _ (mem_graph_part_iff.1 (graphProj_mem hT.part z))
  · rw [hT.topologicalClosure_graphL2] at hw
    -- replace `w` by its projection
    have h1 := h (mem_graphL2_iff.1 hw)
    let w' : WithLp 2 (M × N) :=
      toLp 2 (M.orthogonalProjectionOnto w.fst, N.orthogonalProjectionOnto w.snd)
    have h2 : w' ∈ (T.part M N).graphL2 := mem_graph_part_iff.2 h1
    have h3 : ⟪z - (T.part M N).graphProj z, w'⟫_𝕜 = 0 := by
      rw [← (graphProj_eq_self_iff hT.part).2 h2, ← inner_graphProj, ContinuousLinearMap.map_sub,
        (graphProj_eq_self_iff hT.part).2 (graphProj_mem hT.part z), sub_self, inner_zero_left]
    rw [← LinearIsometry.map_sub, ← h3, prod_inner_apply, prod_inner_apply]
    congr 1
    · exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
        (z - (T.part M N).graphProj z).fst w.fst).symm
    · exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
        (z - (T.part M N).graphProj z).snd w.snd).symm

/-- For a closed operator, `M` and `N` reduce `T` if and only if the projection onto the graph
commutes with the projection onto `M × N`. -/
theorem reduces_iff_graphProj [CompleteSpace H] [CompleteSpace K] (hT : T.IsClosed) :
    T.Reduces M N ↔ ∀ z, T.graphProj (toLp 2 (M.starProjection z.fst, N.starProjection z.snd)) =
      toLp 2 (M.starProjection (T.graphProj z).fst, N.starProjection (T.graphProj z).snd) := by
  constructor
  · intro h z
    rw [graphProj]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
    · exact Submodule.le_topologicalClosure _ (h (graphProj_mem hT z))
    · rw [hT.topologicalClosure_graphL2] at hw
      set v : WithLp 2 (H × K) := toLp 2 (M.starProjection w.fst, N.starProjection w.snd)
      have h1 : v ∈ T.graphL2 := h hw
      have h2 : ⟪z - T.graphProj z, v⟫_𝕜 = 0 := by
        rw [← (graphProj_eq_self_iff hT).2 h1, ← inner_graphProj, ContinuousLinearMap.map_sub,
          (graphProj_eq_self_iff hT).2 (graphProj_mem hT z), sub_self, inner_zero_left]
      rw [← h2, prod_inner_apply, prod_inner_apply]
      congr 1
      · refine Eq.trans ?_ (Submodule.inner_starProjection_left_eq_right M _ _)
        simp [graphProj]
      · refine Eq.trans ?_ (Submodule.inner_starProjection_left_eq_right N _ _)
        simp [graphProj]
  · intro h x y hxy
    have h1 := h (toLp 2 (x, y))
    rw [(graphProj_eq_self_iff hT).2 hxy] at h1
    exact (graphProj_eq_self_iff hT).1 h1

/-! ### Bounded operators, and reduction in steps -/

/-- A bounded operator is reduced by `M`, `N` if and only if it intertwines the projections. -/
theorem reduces_toPMap_iff (A : H →ₗ[𝕜] K) : (A.toPMap ⊤).Reduces M N ↔
    ∀ x, A (M.starProjection x) = N.starProjection (A x) := by
  rw [reduces_iff]
  exact ⟨fun h x => (h ⟨x, trivial⟩).2, fun h x => ⟨trivial, h x⟩⟩

/-- The projection onto a subspace of a subspace. -/
theorem starProjection_map_subtype (M' : Submodule 𝕜 M)
    [M'.HasOrthogonalProjection] [(M'.map M.subtype).HasOrthogonalProjection] (x : H) :
    (M'.map M.subtype).starProjection x =
      (M'.starProjection (M.orthogonalProjectionOnto x) : M) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨_, M'.starProjection_apply_mem _, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  have h1 := M'.starProjection_inner_eq_zero (M.orthogonalProjectionOnto x) w hw
  rw [inner_sub_left, sub_eq_zero] at h1 ⊢
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at h1
  exact h1

/-- If two projections commute, the projection onto the intersection is their product. -/
theorem starProjection_inf_of_commute {M' : Submodule 𝕜 H}
    [M'.HasOrthogonalProjection] [(M ⊓ M').HasOrthogonalProjection]
    (h : ∀ x, M.starProjection (M'.starProjection x) = M'.starProjection (M.starProjection x))
    (x : H) : (M ⊓ M').starProjection x = M.starProjection (M'.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨M.starProjection_apply_mem _, h x ▸ M'.starProjection_apply_mem _⟩ fun w hw => ?_
  rw [inner_sub_left, sub_eq_zero, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 hw.1, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 hw.2]

/-- Reduction in steps: subspaces which reduce the part of `T` in `M × N` reduce `T`. -/
theorem Reduces.trans (h : T.Reduces M N) {M' : Submodule 𝕜 M} {N' : Submodule 𝕜 N}
    [M'.HasOrthogonalProjection] [N'.HasOrthogonalProjection]
    [(M'.map M.subtype).HasOrthogonalProjection] [(N'.map N.subtype).HasOrthogonalProjection]
    (h' : (T.part M N).Reduces M' N') : T.Reduces (M'.map M.subtype) (N'.map N.subtype) := by
  intro x y hxy
  rw [starProjection_map_subtype, starProjection_map_subtype]
  exact mem_graph_part_iff.1 (h' (mem_graph_part_iff.2 (h hxy)))

/-- Two reductions with commuting projections reduce by the intersections. -/
theorem Reduces.inf {M' : Submodule 𝕜 H} {N' : Submodule 𝕜 K} [M'.HasOrthogonalProjection]
    [N'.HasOrthogonalProjection] [(M ⊓ M').HasOrthogonalProjection]
    [(N ⊓ N').HasOrthogonalProjection] (h : T.Reduces M N) (h' : T.Reduces M' N')
    (hM : ∀ x, M.starProjection (M'.starProjection x) = M'.starProjection (M.starProjection x))
    (hN : ∀ y, N.starProjection (N'.starProjection y) = N'.starProjection (N.starProjection y)) :
    T.Reduces (M ⊓ M') (N ⊓ N') := by
  intro x y hxy
  rw [starProjection_inf_of_commute hM, starProjection_inf_of_commute hN]
  exact h (h' hxy)

/-! ### Simultaneous eigenvectors of symmetries -/

section symmetries

variable {ι : Type*}

/-- The vectors `x` with `U i x = c i • x` for all `i`. For `c = 1` these are the vectors which
are fixed by all `U i`. -/
def jointEigenspace (U : ι → H ≃ₗᵢ[𝕜] H) (c : ι → 𝕜) : Submodule 𝕜 H where
  carrier := {x | ∀ i, U i x = c i • x}
  add_mem' hx hy i := by rw [_root_.map_add, hx i, hy i, smul_add]
  zero_mem' i := by rw [_root_.map_zero, smul_zero]
  smul_mem' a x hx i := by rw [_root_.map_smul, hx i, smul_comm]

omit [M.HasOrthogonalProjection] in
theorem mem_jointEigenspace_iff {U : ι → H ≃ₗᵢ[𝕜] H} {c : ι → 𝕜} {x : H} :
    x ∈ jointEigenspace U c ↔ ∀ i, U i x = c i • x := Iff.rfl

theorem isClosed_jointEigenspace (U : ι → H ≃ₗᵢ[𝕜] H) (c : ι → 𝕜) :
    _root_.IsClosed (jointEigenspace U c : Set H) := by
  have : (jointEigenspace U c : Set H) = ⋂ i, {x | U i x = c i • x} := by
    ext x
    simp [mem_jointEigenspace_iff]
  rw [this]
  exact isClosed_iInter fun i => isClosed_eq (U i).continuous (by fun_prop)

instance [CompleteSpace H] (U : ι → H ≃ₗᵢ[𝕜] H) (c : ι → 𝕜) :
    CompleteSpace (jointEigenspace U c) := (isClosed_jointEigenspace U c).completeSpace_coe

variable [CompleteSpace H] [CompleteSpace K]

/-- **Symmetries reduce the operator.** Let `U i`, `W i` be unitary operators of `H`, `K` which map
the graph of the closed operator `T` onto itself, that is `T U i = W i T`. Then the spaces of
simultaneous eigenvectors reduce `T`. -/
theorem reduces_jointEigenspace (hT : T.IsClosed) (U : ι → H ≃ₗᵢ[𝕜] H) (W : ι → K ≃ₗᵢ[𝕜] K)
    (hUW : ∀ i x y, (U i x, W i y) ∈ T.graph ↔ (x, y) ∈ T.graph) (c : ι → 𝕜) :
    T.Reduces (jointEigenspace U c) (jointEigenspace W c) := by
  -- the projection onto the graph commutes with the symmetries
  have hcomm (i : ι) (z : WithLp 2 (H × K)) : T.graphProj (toLp 2 (U i z.fst, W i z.snd)) =
      toLp 2 (U i (T.graphProj z).fst, W i (T.graphProj z).snd) := by
    rw [graphProj]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
    · exact Submodule.le_topologicalClosure _ ((hUW i _ _).2 (graphProj_mem hT z))
    · rw [hT.topologicalClosure_graphL2] at hw
      set v : WithLp 2 (H × K) := toLp 2 ((U i).symm w.fst, (W i).symm w.snd) with hv
      have h1 : v ∈ T.graphL2 := by
        rw [mem_graphL2_iff, ← hUW i]
        change (U i ((U i).symm w.fst), W i ((W i).symm w.snd)) ∈ T.graph
        rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
        exact hw
      have h2 : ⟪z - T.graphProj z, v⟫_𝕜 = 0 := by
        rw [← (graphProj_eq_self_iff hT).2 h1, ← inner_graphProj, ContinuousLinearMap.map_sub,
          (graphProj_eq_self_iff hT).2 (graphProj_mem hT z), sub_self, inner_zero_left]
      rw [← h2, prod_inner_apply, prod_inner_apply]
      congr 1
      · refine Eq.trans ?_ ((U i).inner_map_map _ _)
        simp [hv, graphProj]
      · refine Eq.trans ?_ ((W i).inner_map_map _ _)
        simp [hv, graphProj]
  -- so it preserves the pairs of simultaneous eigenvectors
  have hpres (z : WithLp 2 (H × K)) (h1 : z.fst ∈ jointEigenspace U c)
      (h2 : z.snd ∈ jointEigenspace W c) : (T.graphProj z).fst ∈ jointEigenspace U c ∧
        (T.graphProj z).snd ∈ jointEigenspace W c := by
    have h3 (i : ι) : toLp 2 (U i z.fst, W i z.snd) = c i • z := by
      rw [h1 i, h2 i]
      rfl
    have h4 (i : ι) := hcomm i z
    simp only [h3, ContinuousLinearMap.map_smul] at h4
    exact ⟨fun i => (congrArg WithLp.fst (h4 i)).symm, fun i => (congrArg WithLp.snd (h4 i)).symm⟩
  intro x y hxy
  set P := (jointEigenspace U c).starProjection
  set Q := (jointEigenspace W c).starProjection
  set z : WithLp 2 (H × K) := toLp 2 (x, y)
  set q : WithLp 2 (H × K) := toLp 2 (P x, Q y)
  have hz : T.graphProj z = z := (graphProj_eq_self_iff hT).2 hxy
  have hq := hpres q (Submodule.starProjection_apply_mem _ _)
    (Submodule.starProjection_apply_mem _ _)
  have horth (w : WithLp 2 (H × K)) (h1 : w.fst ∈ jointEigenspace U c)
      (h2 : w.snd ∈ jointEigenspace W c) : ⟪z - T.graphProj q, w⟫_𝕜 = 0 := by
    obtain ⟨h3, h4⟩ := hpres w h1 h2
    have h5 : z - T.graphProj q = T.graphProj (z - q) := by
      rw [ContinuousLinearMap.map_sub, hz]
    rw [h5, inner_graphProj, prod_inner_apply]
    have h6 : ⟪x - P x, (T.graphProj w).fst⟫_𝕜 = 0 := Submodule.starProjection_inner_eq_zero _ _ h3
    have h7 : ⟪y - Q y, (T.graphProj w).snd⟫_𝕜 = 0 := Submodule.starProjection_inner_eq_zero _ _ h4
    exact (congrArg₂ (· + ·) h6 h7).trans (add_zero 0)
  have h1 : P x = (T.graphProj q).fst := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hq.1 fun w hw => ?_
    have := horth (toLp 2 (w, 0)) hw (Submodule.zero_mem _)
    rw [prod_inner_apply] at this
    simp only [inner_zero_right, add_zero] at this
    exact this
  have h2 : Q y = (T.graphProj q).snd := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hq.2 fun w hw => ?_
    have := horth (toLp 2 (0, w)) (Submodule.zero_mem _) hw
    rw [prod_inner_apply] at this
    simp only [inner_zero_right, zero_add] at this
    exact this
  rw [h1, h2]
  exact graphProj_mem hT q

/-- The simultaneous eigenvectors of a group of symmetries reduce the operator; `c = 1` gives the
invariants of the group. The group is arbitrary: it needs no topology and no invariant measure. -/
theorem reduces_fixedPoints {G : Type*} [Group G] (hT : T.IsClosed) (U : G →* (H ≃ₗᵢ[𝕜] H))
    (W : G →* (K ≃ₗᵢ[𝕜] K)) (hUW : ∀ g x y, (x, y) ∈ T.graph → (U g x, W g y) ∈ T.graph)
    (c : G → 𝕜) : T.Reduces (jointEigenspace U c) (jointEigenspace W c) := by
  refine reduces_jointEigenspace hT U W (fun g x y => ⟨fun h => ?_, hUW g x y⟩) c
  have h1 := hUW g⁻¹ _ _ h
  simpa [← LinearIsometryEquiv.coe_mul, ← Function.comp_apply (f := U _), ← _root_.map_mul]
    using h1

/-- For the family consisting of the symmetry `x ↦ -x` alone, the eigenvalue `-1` gives the whole
space and the eigenvalue `1` gives zero. -/
example : jointEigenspace (fun _ : Unit => LinearIsometryEquiv.neg 𝕜 (E := H)) (fun _ => -1) = ⊤ ∧
    jointEigenspace (fun _ : Unit => LinearIsometryEquiv.neg 𝕜 (E := H)) (fun _ => 1) = ⊥ := by
  constructor
  · ext x
    simp [mem_jointEigenspace_iff]
  · ext x
    simp [mem_jointEigenspace_iff, neg_eq_iff_add_eq_zero, ← two_smul 𝕜]

end symmetries

end LinearPMap
