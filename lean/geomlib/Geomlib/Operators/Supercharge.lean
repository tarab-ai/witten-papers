/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Diagonal
import Geomlib.Operators.Gap

/-!
# Supercharges and their index

A *grading* of a Hilbert space `H` is a self-adjoint operator `γ` with `γ ^ 2 = 1`; it splits `H`
into the even part `γ x = x` and the odd part `γ x = -x`. A *supercharge* is a self-adjoint operator
`Q`, in general unbounded, which anticommutes with `γ`. It maps even vectors to odd ones and odd
vectors to even ones. Its super-index is the index of the operator from the even to the odd part; if
`Q` is Fredholm it is the number of even zero vectors minus the number of odd zero vectors.

## Main results

* `LinearPMap.IsSupercharge.reduces`: the even and the odd part reduce `Q`;
  `LinearPMap.IsSupercharge.adjoint_evenToOdd`.
* `LinearPMap.IsSupercharge.superIndex_eq_finrank_sub`: the super-index by zero vectors.
* `LinearPMap.IsSupercharge.superIndex_eq_toNat_sub`: the super-index by counting eigenvalues below
  any bound `E > 0`.
* `LinearPMap.eventually_superIndex_eq`: **stability** of the super-index in the gap topology.
* `LinearPMap.IsSupercharge.superIndex_eq_add`: the super-index is additive for subspaces which
  reduce `Q` and are invariant under `γ`, for instance the sectors of a symmetry group.
* `LinearPMap.isSupercharge_offDiag`, `LinearPMap.superIndex_offDiag`: every closed densely defined
  operator `T : H → K` is the even-to-odd part of a supercharge on `H × K`.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

variable {𝕜 H K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-! ### Gradings -/

namespace ContinuousLinearMap

/-- The even part `{x | γ x = x}`. -/
def evenPart (γ : H →L[𝕜] H) : Submodule 𝕜 H where
  carrier := {x | γ x = x}
  add_mem' {x y} hx hy := (_root_.map_add γ x y).trans (congrArg₂ _ hx hy)
  zero_mem' := _root_.map_zero γ
  smul_mem' c x hx := (_root_.map_smul γ c x).trans (congrArg _ hx)

/-- The odd part `{x | γ x = -x}`. -/
def oddPart (γ : H →L[𝕜] H) : Submodule 𝕜 H where
  carrier := {x | γ x = -x}
  add_mem' {x y} hx hy :=
    (_root_.map_add γ x y).trans ((congrArg₂ _ hx hy).trans (neg_add x y).symm)
  zero_mem' := (_root_.map_zero γ).trans neg_zero.symm
  smul_mem' c x hx := (_root_.map_smul γ c x).trans ((congrArg _ hx).trans (smul_neg c x))

variable {γ : H →L[𝕜] H}

theorem mem_evenPart_iff {x : H} : x ∈ γ.evenPart ↔ γ x = x := Iff.rfl

theorem mem_oddPart_iff {x : H} : x ∈ γ.oddPart ↔ γ x = -x := Iff.rfl

theorem isClosed_evenPart : IsClosed (γ.evenPart : Set H) :=
  isClosed_eq γ.continuous continuous_id

theorem isClosed_oddPart : IsClosed (γ.oddPart : Set H) :=
  isClosed_eq γ.continuous continuous_neg

instance [CompleteSpace H] : CompleteSpace γ.evenPart := isClosed_evenPart.completeSpace_coe

instance [CompleteSpace H] : CompleteSpace γ.oddPart := isClosed_oddPart.completeSpace_coe

/-- A grading: a self-adjoint operator with `γ ^ 2 = 1`. -/
structure IsGrading (γ : H →L[𝕜] H) : Prop where
  isSymmetric : (γ : H →ₗ[𝕜] H).IsSymmetric
  apply_apply (x : H) : γ (γ x) = x

namespace IsGrading

variable (h : γ.IsGrading)
include h

theorem inner_apply_left (x y : H) : ⟪γ x, y⟫_𝕜 = ⟪x, γ y⟫_𝕜 := h.isSymmetric x y

theorem starProjection_evenPart [γ.evenPart.HasOrthogonalProjection] (x : H) :
    γ.evenPart.starProjection x = (2 : 𝕜)⁻¹ • (x + γ x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := γ.evenPart) ?_
    fun w hw => ?_
  · rw [mem_evenPart_iff, _root_.map_smul, _root_.map_add, h.apply_apply, add_comm]
  · have h1 : x - (2 : 𝕜)⁻¹ • (x + γ x) = (2 : 𝕜)⁻¹ • (x - γ x) := by
      nth_rewrite 1 [← inv_smul_smul₀ (two_ne_zero (α := 𝕜)) x]
      rw [← smul_sub, two_smul]
      congr 1
      abel
    rw [h1, inner_smul_left, inner_sub_left, h.inner_apply_left, mem_evenPart_iff.1 hw, sub_self,
      mul_zero]

theorem starProjection_oddPart [γ.oddPart.HasOrthogonalProjection] (x : H) :
    γ.oddPart.starProjection x = (2 : 𝕜)⁻¹ • (x - γ x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := γ.oddPart) ?_
    fun w hw => ?_
  · rw [mem_oddPart_iff, _root_.map_smul, _root_.map_sub, h.apply_apply, ← smul_neg, neg_sub]
  · have h1 : x - (2 : 𝕜)⁻¹ • (x - γ x) = (2 : 𝕜)⁻¹ • (x + γ x) := by
      nth_rewrite 1 [← inv_smul_smul₀ (two_ne_zero (α := 𝕜)) x]
      rw [← smul_sub, two_smul]
      congr 1
      abel
    rw [h1, inner_smul_left, inner_add_left, h.inner_apply_left, mem_oddPart_iff.1 hw,
      inner_neg_right, add_neg_cancel, mul_zero]

theorem orthogonal_evenPart : γ.evenPartᗮ = γ.oddPart := by
  ext x
  constructor
  · intro hx
    -- `x + γ x` is even, and orthogonal to all even vectors
    have h1 : x + γ x ∈ γ.evenPart := by
      rw [mem_evenPart_iff, _root_.map_add, h.apply_apply, add_comm]
    have h2 : ⟪x + γ x, x + γ x⟫_𝕜 = 0 := by
      have h3 := hx _ h1
      rw [inner_add_right, h3, zero_add, ← h.inner_apply_left, mem_evenPart_iff.1 h1, h3]
    exact eq_neg_of_add_eq_zero_right (inner_self_eq_zero.1 h2)
  · intro hx y hy
    have h1 := h.inner_apply_left y x
    rw [mem_evenPart_iff.1 hy, mem_oddPart_iff.1 hx, inner_neg_right] at h1
    exact self_eq_neg.1 h1

theorem orthogonal_oddPart : γ.oddPartᗮ = γ.evenPart := by
  ext x
  constructor
  · intro hx
    have h1 : x - γ x ∈ γ.oddPart := by
      rw [mem_oddPart_iff, _root_.map_sub, h.apply_apply, neg_sub]
    have h2 : ⟪x - γ x, x - γ x⟫_𝕜 = 0 := by
      have h3 := hx _ h1
      rw [inner_sub_right, h3, zero_sub, ← h.inner_apply_left, mem_oddPart_iff.1 h1,
        inner_neg_left, h3, neg_zero, neg_zero]
    exact (sub_eq_zero.1 (inner_self_eq_zero.1 h2)).symm
  · intro hx y hy
    have h1 := h.inner_apply_left y x
    rw [mem_oddPart_iff.1 hy, mem_evenPart_iff.1 hx, inner_neg_left] at h1
    exact self_eq_neg.1 h1.symm

/-- The orthogonal complement of an invariant subspace is invariant. -/
theorem mem_orthogonal {M : Submodule 𝕜 H} (hM : ∀ x ∈ M, γ x ∈ M) (x : H) (hx : x ∈ Mᗮ) :
    γ x ∈ Mᗮ := fun y hy => by
  rw [← h.inner_apply_left]
  exact hx _ (hM y hy)

/-- The restriction of a grading to an invariant subspace is a grading. -/
theorem restrict {M : Submodule 𝕜 H} (hM : ∀ x ∈ M, γ x ∈ M) : (γ.restrict hM).IsGrading where
  isSymmetric x y := h.inner_apply_left x y
  apply_apply x := Subtype.ext (h.apply_apply x)

end IsGrading

end ContinuousLinearMap

namespace LinearPMap

/-! ### Supercharges -/

/-- The part of `Q` that maps even vectors to odd ones. -/
def evenToOdd (γ : H →L[𝕜] H) (Q : H →ₗ.[𝕜] H) : γ.evenPart →ₗ.[𝕜] γ.oddPart :=
  Q.part γ.evenPart γ.oddPart

/-- The part of `Q` that maps odd vectors to even ones. -/
def oddToEven (γ : H →L[𝕜] H) (Q : H →ₗ.[𝕜] H) : γ.oddPart →ₗ.[𝕜] γ.evenPart :=
  Q.part γ.oddPart γ.evenPart

/-- The super-index of `Q` with respect to the grading `γ`: the index of its part from the even to
the odd vectors. -/
noncomputable def superIndex (γ : H →L[𝕜] H) (Q : H →ₗ.[𝕜] H) : ℤ := (evenToOdd γ Q).index

variable [CompleteSpace H]

/-- A supercharge for the grading `γ` is a self-adjoint operator which anticommutes with `γ`. -/
structure IsSupercharge (γ : H →L[𝕜] H) (Q : H →ₗ.[𝕜] H) : Prop where
  isGrading : γ.IsGrading
  isSelfAdjoint : IsSelfAdjoint Q
  mem_domain {x : H} : x ∈ Q.domain → γ x ∈ Q.domain
  apply_grading (x : Q.domain) : Q ⟨γ x, mem_domain x.2⟩ = -γ (Q x)

variable {γ : H →L[𝕜] H} {Q : H →ₗ.[𝕜] H}

namespace IsSupercharge

section basic

variable (h : IsSupercharge γ Q)
include h

theorem mem_graph {x y : H} (hxy : (x, y) ∈ Q.graph) : (γ x, -γ y) ∈ Q.graph := by
  obtain ⟨u, rfl, rfl⟩ := (mem_graph_iff _).1 hxy
  exact (mem_graph_iff _).2 ⟨_, rfl, h.apply_grading u⟩

/-- `Q` maps the even part of its domain to the odd part. -/
theorem reduces : Q.Reduces γ.evenPart γ.oddPart := by
  intro x y hxy
  rw [h.isGrading.starProjection_evenPart, h.isGrading.starProjection_oddPart]
  have := Q.graph.smul_mem (2 : 𝕜)⁻¹ (Q.graph.add_mem hxy (h.mem_graph hxy))
  rwa [Prod.mk_add_mk, Prod.smul_mk, ← sub_eq_add_neg] at this

/-- `Q` maps the odd part of its domain to the even part. -/
theorem reduces' : Q.Reduces γ.oddPart γ.evenPart := by
  intro x y hxy
  rw [h.isGrading.starProjection_evenPart, h.isGrading.starProjection_oddPart]
  have := Q.graph.smul_mem (2 : 𝕜)⁻¹ (Q.graph.sub_mem hxy (h.mem_graph hxy))
  rwa [Prod.mk_sub_mk, Prod.smul_mk, sub_neg_eq_add] at this

theorem isClosed : Q.IsClosed := IsSelfAdjoint.isClosed h.isSelfAdjoint

theorem dense_domain : Dense (Q.domain : Set H) := IsSelfAdjoint.dense_domain h.isSelfAdjoint

theorem isClosed_evenToOdd : (evenToOdd γ Q).IsClosed := h.isClosed.part

theorem dense_domain_evenToOdd : Dense ((evenToOdd γ Q).domain : Set γ.evenPart) :=
  h.reduces.dense_domain_part h.dense_domain

/-- The two off-diagonal parts of a supercharge are adjoint to each other. -/
theorem adjoint_evenToOdd : (evenToOdd γ Q)† = oddToEven γ Q := by
  rw [evenToOdd, h.reduces.adjoint_part h.dense_domain, isSelfAdjoint_def.1 h.isSelfAdjoint,
    oddToEven]

/-- The number of eigenvalues of `Q ^ 2` below `E` is the sum over the even and the odd part. -/
theorem count_eq_add (E : ℝ) :
    Q.count E = (evenToOdd γ Q).count E + (oddToEven γ Q).count E := by
  have h1 := h.reduces.count_eq_add (E := E)
  rwa [h.isGrading.orthogonal_evenPart, h.isGrading.orthogonal_oddPart] at h1

/-- A supercharge is Fredholm if and only if its part from the even to the odd vectors is. -/
theorem isFredholm_evenToOdd_iff : (evenToOdd γ Q).IsFredholm ↔ Q.IsFredholm := by
  rw [isFredholm_iff_count h.isClosed h.dense_domain,
    isFredholm_iff_count h.isClosed_evenToOdd h.dense_domain_evenToOdd, h.adjoint_evenToOdd,
    isSelfAdjoint_def.1 h.isSelfAdjoint]
  simp only [h.count_eq_add, ENat.add_lt_top, and_self]

/-- **The super-index by zero vectors**: the number of independent even zero vectors of a Fredholm
supercharge minus the number of odd ones. -/
theorem superIndex_eq_finrank_sub (hQ : Q.IsFredholm) : superIndex γ Q =
    Module.finrank 𝕜 (γ.evenPart ⊓ Q.ker : Submodule 𝕜 H) -
      Module.finrank 𝕜 (γ.oddPart ⊓ Q.ker : Submodule 𝕜 H) := by
  rw [superIndex, (h.isFredholm_evenToOdd_iff.2 hQ).index_eq h.dense_domain_evenToOdd,
    h.adjoint_evenToOdd, evenToOdd, oddToEven, finrank_ker_part, finrank_ker_part]

/-- The non-zero eigenvalues are paired: below every `E > 0` the numbers of even and of odd
eigenvectors of `Q ^ 2` differ only by the zero vectors. -/
theorem count_add_finrank (hQ : Q.IsFredholm) {E : ℝ} (hE : 0 < E) :
    (evenToOdd γ Q).count E + Module.finrank 𝕜 (γ.oddPart ⊓ Q.ker : Submodule 𝕜 H) =
      (oddToEven γ Q).count E + Module.finrank 𝕜 (γ.evenPart ⊓ Q.ker : Submodule 𝕜 H) := by
  have h1 := (h.isFredholm_evenToOdd_iff.2 hQ).count_add_finrank_ker_adjoint
    h.dense_domain_evenToOdd hE
  rwa [h.adjoint_evenToOdd, oddToEven, finrank_ker_part, evenToOdd, finrank_ker_part] at h1

/-- **The super-index by counting**: for every `E > 0` for which the numbers of even and odd
eigenvalues of `Q ^ 2` below `E` are finite, their difference is the super-index. -/
theorem superIndex_eq_count_sub_count (hQ : Q.IsFredholm) {E : ℝ} (hE : 0 < E) {n m : ℕ}
    (hn : (evenToOdd γ Q).count E = n) (hm : (oddToEven γ Q).count E = m) :
    superIndex γ Q = (n : ℤ) - m :=
  (h.isFredholm_evenToOdd_iff.2 hQ).index_eq_count_sub_count h.dense_domain_evenToOdd hE hn
    (by rw [h.adjoint_evenToOdd, hm])

/-- A supercharge with compact embedding is Fredholm. -/
theorem isFredholm (hc : Q.HasCompactEmbedding) : Q.IsFredholm :=
  hc.isFredholm h.isClosed h.dense_domain (by rwa [isSelfAdjoint_def.1 h.isSelfAdjoint])

/-- For a supercharge with compact embedding, the super-index is the difference of the numbers of
even and odd eigenvalues of `Q ^ 2` below `E`, for **every** `E > 0`. -/
theorem superIndex_eq_toNat_sub (hc : Q.HasCompactEmbedding) {E : ℝ} (hE : 0 < E) :
    superIndex γ Q =
      ((evenToOdd γ Q).count E).toNat - ((oddToEven γ Q).count E).toNat := by
  have h1 := hc.count_lt_top E
  rw [h.count_eq_add, ENat.add_lt_top] at h1
  exact h.superIndex_eq_count_sub_count (h.isFredholm hc) hE (ENat.natCast_toNat h1.1.ne).symm
    (ENat.natCast_toNat h1.2.ne).symm

end basic

/-! ### Sectors -/

section sectors

variable {M : Submodule 𝕜 H}

/-- If `M` reduces the supercharge `Q` and is invariant under the grading, the part of `Q` in `M` is
a supercharge. -/
theorem part [CompleteSpace M] (h : IsSupercharge γ Q) (hr : Q.Reduces M M)
    (hM : ∀ x ∈ M, γ x ∈ M) : IsSupercharge (γ.restrict hM) (Q.part M M) where
  isGrading := h.isGrading.restrict hM
  isSelfAdjoint := hr.isSelfAdjoint_part h.isSelfAdjoint
  mem_domain hx := hr.mem_domain_part_iff.2 (h.mem_domain (hr.mem_domain_part_iff.1 hx))
  apply_grading x := Subtype.ext
    (h.apply_grading ⟨(x : M), mem_domain_of_mem_domain_part x.2⟩)

omit [CompleteSpace H] in
private theorem finrank_restrict (S : Submodule 𝕜 H) {S' : Submodule 𝕜 M}
    (h : ∀ x : M, x ∈ S' ↔ (x : H) ∈ S) :
    Module.finrank 𝕜 S' = Module.finrank 𝕜 (M ⊓ S : Submodule 𝕜 H) := by
  have h1 : S' = S.comap M.subtype := Submodule.ext h
  rw [h1, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

omit [CompleteSpace H] in
/-- The projection onto an invariant subspace commutes with the grading. -/
theorem _root_.ContinuousLinearMap.IsGrading.starProjection_apply [M.HasOrthogonalProjection]
    (h : γ.IsGrading) (hM : ∀ x ∈ M, γ x ∈ M) (x : H) :
    M.starProjection (γ x) = γ (M.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (hM _ (M.starProjection_apply_mem x)) ?_
  rw [← _root_.map_sub]
  exact h.mem_orthogonal hM _ (Submodule.sub_starProjection_mem_orthogonal x)

/-- **The super-index is additive** for sectors: if `M` reduces the Fredholm supercharge `Q` and is
invariant under the grading, the super-index is the sum over `M` and `Mᗮ`. -/
theorem superIndex_eq_add [CompleteSpace M] (h : IsSupercharge γ Q) (hQ : Q.IsFredholm)
    (hr : Q.Reduces M M) (hM : ∀ x ∈ M, γ x ∈ M) :
    superIndex γ Q = superIndex (γ.restrict hM) (Q.part M M) +
      superIndex (γ.restrict (h.isGrading.mem_orthogonal hM)) (Q.part Mᗮ Mᗮ) := by
  obtain ⟨h1, h2⟩ := (hr.isFredholm_iff h.isClosed h.dense_domain).1 hQ
  have := hQ.finiteDimensional_ker
  have hk : ∀ x ∈ Q.ker, M.starProjection x ∈ Q.ker := fun x hx => by
    rw [mem_ker_iff_mem_graph] at hx ⊢
    simpa using hr hx
  have he : ∀ x ∈ γ.evenPart ⊓ Q.ker, M.starProjection x ∈ γ.evenPart ⊓ Q.ker := fun x hx =>
    ⟨((h.isGrading.starProjection_apply hM x).symm.trans (congrArg _ hx.1) :), hk x hx.2⟩
  have ho : ∀ x ∈ γ.oddPart ⊓ Q.ker, M.starProjection x ∈ γ.oddPart ⊓ Q.ker := fun x hx =>
    ⟨((h.isGrading.starProjection_apply hM x).symm.trans
      ((congrArg _ hx.1).trans (_root_.map_neg _ _)) :), hk x hx.2⟩
  have : FiniteDimensional 𝕜 (γ.evenPart ⊓ Q.ker : Submodule 𝕜 H) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have : FiniteDimensional 𝕜 (γ.oddPart ⊓ Q.ker : Submodule 𝕜 H) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have key {N : Submodule 𝕜 H} (hN : ∀ x ∈ N, γ x ∈ N) :
      Module.finrank 𝕜 ((γ.restrict hN).evenPart ⊓ (Q.part N N).ker : Submodule 𝕜 N) =
        Module.finrank 𝕜 (N ⊓ (γ.evenPart ⊓ Q.ker) : Submodule 𝕜 H) ∧
      Module.finrank 𝕜 ((γ.restrict hN).oddPart ⊓ (Q.part N N).ker : Submodule 𝕜 N) =
        Module.finrank 𝕜 (N ⊓ (γ.oddPart ⊓ Q.ker) : Submodule 𝕜 H) :=
    ⟨finrank_restrict _ fun _ => and_congr Subtype.ext_iff mem_ker_part_iff,
      finrank_restrict _ fun _ => and_congr Subtype.ext_iff mem_ker_part_iff⟩
  have hr' := hr.orthogonal
  rw [h.superIndex_eq_finrank_sub hQ, (h.part hr hM).superIndex_eq_finrank_sub h1,
    (h.part hr' (h.isGrading.mem_orthogonal hM)).superIndex_eq_finrank_sub h2, (key hM).1,
    (key hM).2, (key (h.isGrading.mem_orthogonal hM)).1,
    (key (h.isGrading.mem_orthogonal hM)).2, Submodule.finrank_eq_add_of_starProjection_mem he,
    Submodule.finrank_eq_add_of_starProjection_mem ho]
  push_cast
  ring

omit [CompleteSpace H] in
/-- Unitary symmetries `U i` which commute with the grading: their spaces of simultaneous
eigenvectors are invariant under the grading. If the `U i` also preserve the graph of `Q`, these
spaces reduce `Q` by `LinearPMap.reduces_jointEigenspace`. -/
theorem _root_.LinearPMap.grading_mem_jointEigenspace {U : ι → H ≃ₗᵢ[𝕜] H} {c : ι → 𝕜}
    (hU : ∀ i x, U i (γ x) = γ (U i x)) (x : H) (hx : x ∈ jointEigenspace U c) :
    γ x ∈ jointEigenspace U c := fun i => by
  rw [hU, mem_jointEigenspace_iff.1 hx i, _root_.map_smul]

end sectors

end IsSupercharge

/-! ### Stability -/

/-- **Stability of the super-index.** If supercharges `Q i` for the same grading converge in the gap
topology to a Fredholm supercharge `Q₀`, then `Q i` is eventually Fredholm, with the same
super-index. -/
theorem eventually_superIndex_eq {l : Filter ι} {Q : ι → H →ₗ.[𝕜] H} {Q₀ : H →ₗ.[𝕜] H}
    (h : ∀ i, IsSupercharge γ (Q i)) (h₀ : IsSupercharge γ Q₀) (hF : Q₀.IsFredholm)
    (hlim : Tendsto (fun i => (Q i).graphProj) l (𝓝 Q₀.graphProj)) :
    ∀ᶠ i in l, (Q i).IsFredholm ∧ superIndex γ (Q i) = superIndex γ Q₀ := by
  have h1 := tendsto_graphProj_part (fun i => (h i).reduces) h₀.reduces
    (fun i => (h i).isClosed) h₀.isClosed hlim
  have h2 := (h₀.isFredholm_evenToOdd_iff.2 hF).eventually_index_eq
    (fun i => (h i).isClosed_evenToOdd) h1
  exact h2.mono fun i hi => ⟨(h i).isFredholm_evenToOdd_iff.1 hi.1, hi.2⟩

/-- Stability in a sector: if `M` reduces all supercharges and is invariant under the grading, the
super-indices of the parts in `M` are eventually constant. For the spaces of simultaneous
eigenvectors of a symmetry group this is the stability of the equivariant index. -/
theorem eventually_superIndex_part_eq {M : Submodule 𝕜 H} [CompleteSpace M] {l : Filter ι}
    {Q : ι → H →ₗ.[𝕜] H} {Q₀ : H →ₗ.[𝕜] H} (h : ∀ i, IsSupercharge γ (Q i))
    (h₀ : IsSupercharge γ Q₀) (hF : Q₀.IsFredholm) (hr : ∀ i, (Q i).Reduces M M)
    (hr₀ : Q₀.Reduces M M) (hM : ∀ x ∈ M, γ x ∈ M)
    (hlim : Tendsto (fun i => (Q i).graphProj) l (𝓝 Q₀.graphProj)) :
    ∀ᶠ i in l, superIndex (γ.restrict hM) ((Q i).part M M) =
      superIndex (γ.restrict hM) (Q₀.part M M) :=
  (eventually_superIndex_eq (fun i => (h i).part (hr i) hM) (h₀.part hr₀ hM)
    ((hr₀.isFredholm_iff h₀.isClosed h₀.dense_domain).1 hF).1
    (tendsto_graphProj_part hr hr₀ (fun i => (h i).isClosed) h₀.isClosed hlim)).mono
    fun _ hi => hi.2

/-- The super-index of a continuous family of Fredholm supercharges over a connected space is
constant. -/
theorem superIndex_eq_of_preconnectedSpace {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {Q : X → H →ₗ.[𝕜] H} (h : ∀ x, IsSupercharge γ (Q x)) (hF : ∀ x, (Q x).IsFredholm)
    (hc : Continuous fun x => (Q x).graphProj) (x y : X) :
    superIndex γ (Q x) = superIndex γ (Q y) := by
  refine index_eq_of_preconnectedSpace (T := fun x => evenToOdd γ (Q x))
    (fun x => (h x).isFredholm_evenToOdd_iff.2 (hF x)) ?_ x y
  exact continuous_iff_continuousAt.2 fun x => tendsto_graphProj_part (fun i => (h i).reduces)
    (h x).reduces (fun i => (h i).isClosed) (h x).isClosed (hc.tendsto x)

/-! ### The supercharge of a closed operator -/

section offDiag

variable (𝕜 H K) in
/-- The grading `(x, y) ↦ (x, -y)` of the Hilbert sum of `H` and `K`. -/
noncomputable def prodGrading : WithLp 2 (H × K) →L[𝕜] WithLp 2 (H × K) :=
  ((prodContinuousLinearEquiv 2 𝕜 H K).symm : H × K →L[𝕜] WithLp 2 (H × K)) ∘L
    ((ContinuousLinearMap.id 𝕜 H).prodMap (-ContinuousLinearMap.id 𝕜 K)) ∘L
    (prodContinuousLinearEquiv 2 𝕜 H K : WithLp 2 (H × K) →L[𝕜] H × K)

omit [CompleteSpace H] in
theorem prodGrading_apply (z : WithLp 2 (H × K)) :
    prodGrading 𝕜 H K z = toLp 2 (z.fst, -z.snd) := rfl

omit [CompleteSpace H] in
theorem isGrading_prodGrading : (prodGrading 𝕜 H K).IsGrading where
  isSymmetric x y := by
    change ⟪prodGrading 𝕜 H K x, y⟫_𝕜 = ⟪x, prodGrading 𝕜 H K y⟫_𝕜
    rw [prodGrading_apply, prodGrading_apply, prod_inner_apply, prod_inner_apply]
    change ⟪x.fst, y.fst⟫_𝕜 + ⟪-x.snd, y.snd⟫_𝕜 = ⟪x.fst, y.fst⟫_𝕜 + ⟪x.snd, -y.snd⟫_𝕜
    rw [inner_neg_left, inner_neg_right]
  apply_apply x := by
    rw [prodGrading_apply, prodGrading_apply]
    change toLp 2 (x.fst, - -x.snd) = x
    rw [neg_neg]
    rfl

variable {T : H →ₗ.[𝕜] K}

/-- The operator `(x, y) ↦ (T† y, T x)` on the Hilbert sum of `H` and `K`. -/
noncomputable def offDiag (T : H →ₗ.[𝕜] K) :
    WithLp 2 (H × K) →ₗ.[𝕜] WithLp 2 (H × K) where
  domain := T.domain.comap (fstL 2 𝕜 H K).toLinearMap ⊓ T†.domain.comap (sndL 2 𝕜 H K).toLinearMap
  toFun :=
    { toFun := fun z => toLp 2 (T† ⟨z.1.snd, z.2.2⟩, T ⟨z.1.fst, z.2.1⟩)
      map_add' := fun z w => congrArg (toLp 2) (Prod.ext
        (map_add T† ⟨z.1.snd, z.2.2⟩ ⟨w.1.snd, w.2.2⟩)
        (map_add T ⟨z.1.fst, z.2.1⟩ ⟨w.1.fst, w.2.1⟩))
      map_smul' := fun c z => congrArg (toLp 2) (Prod.ext
        (map_smul T† c ⟨z.1.snd, z.2.2⟩) (map_smul T c ⟨z.1.fst, z.2.1⟩)) }

theorem mem_graph_offDiag_iff {z w : WithLp 2 (H × K)} : (z, w) ∈ (offDiag T).graph ↔
    (z.fst, w.snd) ∈ T.graph ∧ (z.snd, w.fst) ∈ T†.graph := by
  constructor
  · intro h
    obtain ⟨u, rfl, rfl⟩ := (mem_graph_iff _).1 h
    exact ⟨T.mem_graph ⟨u.1.fst, u.2.1⟩, T†.mem_graph ⟨u.1.snd, u.2.2⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨u, hu, hu'⟩ := (mem_graph_iff _).1 h1
    obtain ⟨v, hv, hv'⟩ := (mem_graph_iff _).1 h2
    simp only at hu hu' hv hv'
    have hz : z.fst ∈ T.domain := hu ▸ u.2
    have hz' : z.snd ∈ T†.domain := hv ▸ v.2
    have h3 : T ⟨z.fst, hz⟩ = w.snd := by
      rw [← hu']
      exact congrArg T (Subtype.ext hu.symm)
    have h4 : T† ⟨z.snd, hz'⟩ = w.fst := by
      rw [← hv']
      exact congrArg T† (Subtype.ext hv.symm)
    refine (mem_graph_iff _).2 ⟨⟨z, ⟨hz, hz'⟩⟩, rfl, ?_⟩
    change toLp 2 (T† ⟨z.snd, hz'⟩, T ⟨z.fst, hz⟩) = w
    rw [h3, h4]
    rfl

variable [CompleteSpace K]

theorem dense_domain_offDiag (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) :
    Dense ((offDiag T).domain : Set (WithLp 2 (H × K))) := by
  have h1 := hd.prod (adjoint_dense hT.isClosable hd)
  exact h1.preimage (prodContinuousLinearEquiv 2 𝕜 H K).toHomeomorph.isOpenMap

theorem isSelfAdjoint_offDiag (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) :
    IsSelfAdjoint (offDiag T) := by
  have hd' := adjoint_dense hT.isClosable hd
  rw [isSelfAdjoint_def]
  apply eq_of_eq_graph
  ext ⟨y, z⟩
  rw [mem_graph_adjoint_iff (dense_domain_offDiag hT hd), mem_graph_offDiag_iff]
  constructor
  · intro h
    constructor
    · rw [← hT.adjoint_adjoint hd, mem_graph_adjoint_iff hd']
      intro b
      have h1 := h ⟨toLp 2 (0, (b : K)), ⟨T.domain.zero_mem, b.2⟩⟩
      change ⟪toLp 2 (T† b, T 0), y⟫_𝕜 = ⟪toLp 2 ((0 : H), (b : K)), z⟫_𝕜 at h1
      rw [prod_inner_apply, prod_inner_apply, map_zero] at h1
      change ⟪T† b, y.fst⟫_𝕜 + ⟪0, y.snd⟫_𝕜 = ⟪0, z.fst⟫_𝕜 + ⟪(b : K), z.snd⟫_𝕜 at h1
      rwa [inner_zero_left, inner_zero_left, add_zero, zero_add] at h1
    · rw [mem_graph_adjoint_iff hd]
      intro a
      have h1 := h ⟨toLp 2 ((a : H), 0), ⟨a.2, T†.domain.zero_mem⟩⟩
      change ⟪toLp 2 (T† 0, T a), y⟫_𝕜 = ⟪toLp 2 ((a : H), (0 : K)), z⟫_𝕜 at h1
      rw [prod_inner_apply, prod_inner_apply, map_zero] at h1
      change ⟪0, y.fst⟫_𝕜 + ⟪T a, y.snd⟫_𝕜 = ⟪(a : H), z.fst⟫_𝕜 + ⟪0, z.snd⟫_𝕜 at h1
      rwa [inner_zero_left, inner_zero_left, add_zero, zero_add] at h1
  · rintro ⟨h1, h2⟩ x
    rw [← hT.adjoint_adjoint hd, mem_graph_adjoint_iff hd'] at h1
    rw [mem_graph_adjoint_iff hd] at h2
    have h3 := h1 ⟨x.1.snd, x.2.2⟩
    have h4 := h2 ⟨x.1.fst, x.2.1⟩
    rw [prod_inner_apply, prod_inner_apply]
    change ⟪T† ⟨x.1.snd, _⟩, y.fst⟫_𝕜 + ⟪T ⟨x.1.fst, _⟩, y.snd⟫_𝕜 =
      ⟪x.1.fst, z.fst⟫_𝕜 + ⟪x.1.snd, z.snd⟫_𝕜
    rw [h3, h4, add_comm]

/-- Every closed densely defined operator `T : H → K` gives a supercharge on the Hilbert sum of `H`
and `K`. -/
theorem isSupercharge_offDiag (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) :
    IsSupercharge (prodGrading 𝕜 H K) (offDiag T) where
  isGrading := isGrading_prodGrading
  isSelfAdjoint := isSelfAdjoint_offDiag hT hd
  mem_domain hx := ⟨hx.1, T†.domain.neg_mem hx.2⟩
  apply_grading x := by
    have h1 : T† (-⟨x.1.snd, x.2.2⟩) = -T† ⟨x.1.snd, x.2.2⟩ := map_neg _ _
    exact congrArg (toLp 2) (Prod.ext h1 (neg_neg _).symm)

omit [InnerProductSpace 𝕜 H] [CompleteSpace H] in
private theorem eq_zero_of_neg_eq [NormedSpace 𝕜 H] {v : H} (h : -v = v) : v = 0 := by
  have h1 : (2 : 𝕜) • v = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel v
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

omit [CompleteSpace H] [CompleteSpace K] in
theorem mem_evenPart_prodGrading_iff {z : WithLp 2 (H × K)} :
    z ∈ (prodGrading 𝕜 H K).evenPart ↔ z.snd = 0 := by
  rw [ContinuousLinearMap.mem_evenPart_iff, prodGrading_apply]
  constructor
  · intro h
    exact eq_zero_of_neg_eq (𝕜 := 𝕜) (congrArg (fun w : WithLp 2 (H × K) => w.snd) h)
  · intro h
    rw [h, neg_zero, ← h]
    rfl

omit [CompleteSpace H] [CompleteSpace K] in
theorem mem_oddPart_prodGrading_iff {z : WithLp 2 (H × K)} :
    z ∈ (prodGrading 𝕜 H K).oddPart ↔ z.fst = 0 := by
  rw [ContinuousLinearMap.mem_oddPart_iff, prodGrading_apply]
  constructor
  · intro h
    exact eq_zero_of_neg_eq (𝕜 := 𝕜) (congrArg (fun w : WithLp 2 (H × K) => w.fst) h).symm
  · intro h
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ rfl)
    change z.fst = -z.fst
    rw [h, neg_zero]

/-- The eigenvalues of the square of the supercharge on even vectors are those of `T† T`. -/
theorem count_evenToOdd_offDiag (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) (E : ℝ) :
    (evenToOdd (prodGrading 𝕜 H K) (offDiag T)).count E = T.count E := by
  have h := (isSupercharge_offDiag hT hd).reduces
  let J : T.domain ≃ₗ[𝕜] (evenToOdd (prodGrading 𝕜 H K) (offDiag T)).domain :=
    { toFun := fun a => ⟨⟨toLp 2 ((a : H), 0), mem_evenPart_prodGrading_iff.2 rfl⟩,
        h.mem_domain_part_iff.2 ⟨a.2, T†.domain.zero_mem⟩⟩
      map_add' := fun a b => Subtype.ext (Subtype.ext (congrArg (toLp 2)
        (Prod.ext rfl (add_zero 0).symm)))
      map_smul' := fun c a => Subtype.ext (Subtype.ext (congrArg (toLp 2)
        (Prod.ext rfl (smul_zero c).symm)))
      invFun := fun x => ⟨x.1.1.fst, (h.mem_domain_part_iff.1 x.2).1⟩
      left_inv := fun a => rfl
      right_inv := fun x => Subtype.ext (Subtype.ext (WithLp.ofLp_injective 2
        (Prod.ext rfl (mem_evenPart_prodGrading_iff.1 x.1.2).symm))) }
  refine (count_eq_of_linearEquiv J (fun u => ?_) (fun u => ?_) E).symm
  · change ‖toLp 2 ((u : H), (0 : K))‖ = _
    rw [prod_norm_eq_of_L2]
    change √(‖(u : H)‖ ^ 2 + ‖(0 : K)‖ ^ 2) = _
    rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
  · change ‖toLp 2 (T† 0, T u)‖ = _
    rw [map_zero, prod_norm_eq_of_L2]
    change √(‖(0 : H)‖ ^ 2 + ‖T u‖ ^ 2) = _
    rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)]

/-- The eigenvalues of the square of the supercharge on odd vectors are those of `T T†`. -/
theorem count_oddToEven_offDiag (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) (E : ℝ) :
    (oddToEven (prodGrading 𝕜 H K) (offDiag T)).count E = T†.count E := by
  have h := (isSupercharge_offDiag hT hd).reduces'
  let J : T†.domain ≃ₗ[𝕜] (oddToEven (prodGrading 𝕜 H K) (offDiag T)).domain :=
    { toFun := fun a => ⟨⟨toLp 2 (0, (a : K)), mem_oddPart_prodGrading_iff.2 rfl⟩,
        h.mem_domain_part_iff.2 ⟨T.domain.zero_mem, a.2⟩⟩
      map_add' := fun a b => Subtype.ext (Subtype.ext (congrArg (toLp 2)
        (Prod.ext (add_zero 0).symm rfl)))
      map_smul' := fun c a => Subtype.ext (Subtype.ext (congrArg (toLp 2)
        (Prod.ext (smul_zero c).symm rfl)))
      invFun := fun x => ⟨x.1.1.snd, (h.mem_domain_part_iff.1 x.2).2⟩
      left_inv := fun a => rfl
      right_inv := fun x => Subtype.ext (Subtype.ext (WithLp.ofLp_injective 2
        (Prod.ext (mem_oddPart_prodGrading_iff.1 x.1.2).symm rfl))) }
  refine (count_eq_of_linearEquiv J (fun u => ?_) (fun u => ?_) E).symm
  · change ‖toLp 2 ((0 : H), (u : K))‖ = _
    rw [prod_norm_eq_of_L2]
    change √(‖(0 : H)‖ ^ 2 + ‖(u : K)‖ ^ 2) = _
    rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)]
  · change ‖toLp 2 (T† u, T 0)‖ = _
    rw [map_zero, prod_norm_eq_of_L2]
    change √(‖T† u‖ ^ 2 + ‖(0 : K)‖ ^ 2) = _
    rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]

/-- The supercharge of `T` is Fredholm if and only if `T` is. -/
theorem isFredholm_offDiag_iff (hT : T.IsClosed) (hd : Dense (T.domain : Set H)) :
    (offDiag T).IsFredholm ↔ T.IsFredholm := by
  have h := isSupercharge_offDiag hT hd
  rw [← h.isFredholm_evenToOdd_iff,
    isFredholm_iff_count h.isClosed_evenToOdd h.dense_domain_evenToOdd, h.adjoint_evenToOdd,
    isFredholm_iff_count hT hd]
  simp only [count_evenToOdd_offDiag hT hd, count_oddToEven_offDiag hT hd]

/-- **The super-index of the supercharge of `T` is the index of `T`.** -/
theorem superIndex_offDiag (hT : T.IsFredholm) (hd : Dense (T.domain : Set H)) :
    superIndex (prodGrading 𝕜 H K) (offDiag T) = T.index := by
  have h := isSupercharge_offDiag hT.isClosed hd
  obtain ⟨E, hE, h1, h2⟩ := (isFredholm_iff_count hT.isClosed hd).1 hT
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h1.ne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h2.ne
  rw [hT.index_eq_count_sub_count hd hE hn.symm hm.symm]
  exact h.superIndex_eq_count_sub_count ((isFredholm_offDiag_iff hT.isClosed hd).2 hT) hE
    ((count_evenToOdd_offDiag hT.isClosed hd E).trans hn.symm)
    ((count_oddToEven_offDiag hT.isClosed hd E).trans hm.symm)

/-- Example: a supercharge with super-index one, from the annihilation operator. -/
example : let A := shiftOp (standardBasis 𝕜 ℕ) (fun n => ((n + 1 : ℝ) : 𝕜))
    IsSupercharge (prodGrading 𝕜 _ _) (offDiag A) ∧
      superIndex (prodGrading 𝕜 _ _) (offDiag A) = 1 := by
  have hw (n : ℕ) : ((n + 1 : ℝ) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.2 n.cast_add_one_pos.ne'
  have hw' : Tendsto (fun n : ℕ => ‖((n + 1 : ℝ) : 𝕜)‖) atTop atTop := by
    refine (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).congr fun n => ?_
    rw [RCLike.norm_ofReal, abs_of_pos n.cast_add_one_pos]
  exact ⟨isSupercharge_offDiag isClosed_shiftOp dense_domain_shiftOp,
    (superIndex_offDiag (isFredholm_shiftOp hw hw') dense_domain_shiftOp).trans
      (index_shiftOp hw hw')⟩

end offDiag

end LinearPMap
