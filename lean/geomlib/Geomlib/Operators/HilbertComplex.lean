/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Diagonal

/-!
# Two consecutive operators of a Hilbert complex

Let `A : H₀ → H₁` and `B : H₁ → H₂` be closed densely defined operators with `B A = 0`, that is, the
range of `A` lies in the kernel of `B`. The example to keep in mind is the exterior derivative on
square integrable forms in two consecutive degrees.

## Main results

* `LinearPMap.dense_domain_adjoint_inf_domain`: the intersection of the domains of `A†` and `B` is
  dense.
* `LinearPMap.laplaceRoot A B`: the operator `x ↦ (B x, A† x)`. It is closed and densely defined, so
  that `LinearPMap.hodgeLaplacian A B`, which is `B† B + A A†`, is self-adjoint; the kernel of both
  is `ker B ⊓ ker A†`, the space of *harmonic* vectors.
* `LinearPMap.mem_graph_hodgeLaplacian_iff`: `hodgeLaplacian A B` is `B† B + A A†` with the natural
  domain, by `LinearPMap.mem_graph_adjoint_laplaceRoot_iff`, the description of the adjoint of
  `laplaceRoot A B`.
* `LinearPMap.exists_harmonic_add_add`: the **weak Hodge decomposition** of `H₁` into the harmonic
  vectors, the closure of the range of `A` and the closure of the range of `B†`, which are
  pairwise orthogonal; `LinearPMap.exists_harmonic_add_apply_add_apply` if the ranges are closed.
* `LinearPMap.isClosed_range_of_isClosed_range_laplaceRoot` and its primed version: the ranges of
  `B` and of `A` are closed if the range of `laplaceRoot A B` is, for instance if this operator has
  compact embedding.
* `LinearPMap.harmonicEquiv`: the harmonic vectors represent the cohomology `ker B / range A`.

## References

* J. Brüning, M. Lesch, *Hilbert complexes*, J. Funct. Anal. 108 (1992), 88-132.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

variable {𝕜 H₀ H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace 𝕜 H₂]

namespace LinearPMap

variable {A : H₀ →ₗ.[𝕜] H₁} {B : H₁ →ₗ.[𝕜] H₂} [CompleteSpace H₀] [CompleteSpace H₁]

/-! ### The operator `x ↦ (B x, A† x)` -/

/-- The operator `x ↦ (B x, A† x)`. -/
noncomputable def laplaceRoot (A : H₀ →ₗ.[𝕜] H₁) (B : H₁ →ₗ.[𝕜] H₂) :
    H₁ →ₗ.[𝕜] WithLp 2 (H₂ × H₀) where
  domain := B.domain ⊓ A†.domain
  toFun :=
    { toFun := fun x => toLp 2 (B ⟨x, x.2.1⟩, A† ⟨x, x.2.2⟩)
      map_add' := fun x y => congrArg (toLp 2) (Prod.ext
        (map_add B ⟨x, x.2.1⟩ ⟨y, y.2.1⟩) (map_add A† ⟨x, x.2.2⟩ ⟨y, y.2.2⟩))
      map_smul' := fun c x => congrArg (toLp 2) (Prod.ext
        (map_smul B c ⟨x, x.2.1⟩) (map_smul A† c ⟨x, x.2.2⟩)) }

omit [CompleteSpace H₁] in
theorem laplaceRoot_apply (x : (laplaceRoot A B).domain) :
    laplaceRoot A B x = toLp 2 (B ⟨x, x.2.1⟩, A† ⟨x, x.2.2⟩) := rfl

omit [CompleteSpace H₁] in
theorem norm_sq_laplaceRoot (x : (laplaceRoot A B).domain) :
    ‖laplaceRoot A B x‖ ^ 2 = ‖B ⟨x, x.2.1⟩‖ ^ 2 + ‖A† ⟨x, x.2.2⟩‖ ^ 2 :=
  prod_norm_sq_eq_of_L2 _

omit [CompleteSpace H₁] in
theorem mem_graph_laplaceRoot_iff {x : H₁} {w : WithLp 2 (H₂ × H₀)} :
    (x, w) ∈ (laplaceRoot A B).graph ↔ (x, w.fst) ∈ B.graph ∧ (x, w.snd) ∈ A†.graph := by
  constructor
  · intro h
    obtain ⟨u, rfl, rfl⟩ := (mem_graph_iff _).1 h
    exact ⟨B.mem_graph ⟨u, u.2.1⟩, A†.mem_graph ⟨u, u.2.2⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨u, rfl, hu⟩ := (mem_graph_iff _).1 h1
    obtain ⟨v, hv, hv'⟩ := (mem_graph_iff _).1 h2
    simp only at hu hv hv'
    have h3 : (u : H₁) ∈ A†.domain := hv ▸ v.2
    have h4 : A† ⟨u, h3⟩ = w.snd := by
      rw [← hv']
      exact congrArg A† (Subtype.ext hv.symm)
    refine (mem_graph_iff _).2 ⟨⟨u, ⟨u.2, h3⟩⟩, rfl, ?_⟩
    rw [laplaceRoot_apply]
    change toLp 2 (B u, A† ⟨u, h3⟩) = w
    rw [hu, h4]
    rfl

omit [CompleteSpace H₁] in
/-- The kernel of `x ↦ (B x, A† x)` consists of the harmonic vectors. -/
theorem ker_laplaceRoot : (laplaceRoot A B).ker = B.ker ⊓ A†.ker := by
  ext x
  have h1 : x ∈ (laplaceRoot A B).ker ↔ (x, (0 : WithLp 2 (H₂ × H₀))) ∈ (laplaceRoot A B).graph :=
    mem_ker_iff_mem_graph
  rw [h1, mem_graph_laplaceRoot_iff, Submodule.mem_inf, mem_ker_iff_mem_graph,
    mem_ker_iff_mem_graph]
  rfl

omit [CompleteSpace H₁] in
theorem isClosed_laplaceRoot (hA : Dense (A.domain : Set H₀)) (hB : B.IsClosed) :
    (laplaceRoot A B).IsClosed := by
  have h1 : ((laplaceRoot A B).graph : Set (H₁ × WithLp 2 (H₂ × H₀))) =
      (fun p => (p.1, p.2.fst)) ⁻¹' (B.graph : Set (H₁ × H₂)) ∩
        (fun p => (p.1, p.2.snd)) ⁻¹' (A†.graph : Set (H₁ × H₀)) := by
    ext ⟨x, w⟩
    exact mem_graph_laplaceRoot_iff
  have h2 : A†.IsClosed := adjoint_isClosed hA
  rw [LinearPMap.IsClosed, h1]
  refine (_root_.IsClosed.preimage ?_ hB).inter (_root_.IsClosed.preimage ?_ h2)
  · exact continuous_fst.prodMk ((fstL 2 𝕜 H₂ H₀).continuous.comp continuous_snd)
  · exact continuous_fst.prodMk ((sndL 2 𝕜 H₂ H₀).continuous.comp continuous_snd)

/-! ### Density of the common domain -/

section complex

variable (hAB : ∀ x, A x ∈ B.ker)
include hAB

omit [CompleteSpace H₁] in
/-- Vectors orthogonal to the kernel of `B` lie in the kernel of `A†`. -/
theorem orthogonal_ker_le_ker_adjoint (hA : Dense (A.domain : Set H₀)) : B.kerᗮ ≤ A†.ker := by
  rw [ker_adjoint hA]
  refine Submodule.orthogonal_le ?_
  rintro _ ⟨x, rfl⟩
  exact hAB x

/-- The common domain of `B` and `A†` is dense. -/
theorem dense_domain_adjoint_inf_domain (hA : Dense (A.domain : Set H₀)) (hA' : A.IsClosable)
    (hB : Dense (B.domain : Set H₁)) (hB' : B.IsClosed) :
    Dense ((A†.domain ⊓ B.domain : Submodule 𝕜 H₁) : Set H₁) := by
  have : CompleteSpace B.ker := (isClosed_ker hB').completeSpace_coe
  set P := B.ker.starProjection with hP
  have hk := orthogonal_ker_le_ker_adjoint hAB hA
  have hkd : A†.ker ≤ A†.domain := ker_le_domain
  have hkd' : B.ker ≤ B.domain := ker_le_domain
  -- `P` maps the domain of `A†`, and `1 - P` maps the domain of `B`, to the common domain
  have h1 (x : H₁) (hx : x ∈ A†.domain) : P x ∈ A†.domain ⊓ B.domain := by
    refine ⟨?_, hkd' (B.ker.starProjection_apply_mem x)⟩
    rw [← sub_sub_cancel x (P x)]
    exact A†.domain.sub_mem hx (hkd (hk (Submodule.sub_starProjection_mem_orthogonal x)))
  have h2 (x : H₁) (hx : x ∈ B.domain) : x - P x ∈ A†.domain ⊓ B.domain :=
    ⟨hkd (hk (Submodule.sub_starProjection_mem_orthogonal x)),
      B.domain.sub_mem hx (hkd' (B.ker.starProjection_apply_mem x))⟩
  intro z
  rw [← Submodule.topologicalClosure_coe, SetLike.mem_coe, ← add_sub_cancel (P z) z]
  refine Submodule.add_mem _ ?_ ?_
  · exact map_mem_closure P.continuous (adjoint_dense hA' hA z) h1
  · exact map_mem_closure (f := fun x => x - P x) (by fun_prop) (hB z) h2

theorem dense_domain_laplaceRoot (hA : Dense (A.domain : Set H₀)) (hA' : A.IsClosable)
    (hB : Dense (B.domain : Set H₁)) (hB' : B.IsClosed) :
    Dense ((laplaceRoot A B).domain : Set H₁) := by
  have h1 := dense_domain_adjoint_inf_domain hAB hA hA' hB hB'
  rwa [inf_comm] at h1

end complex

/-! ### The Laplace operator -/

section laplacian

variable [CompleteSpace H₂]

/-- The Laplace operator `B† B + A A†` of the complex, in the form `R† R` with `R x = (B x, A† x)`.
Its domain consists of all `x` in the domain of `R` with `R x` in the domain of `R†`. -/
noncomputable def hodgeLaplacian (A : H₀ →ₗ.[𝕜] H₁) (B : H₁ →ₗ.[𝕜] H₂) : H₁ →ₗ.[𝕜] H₁ :=
  (laplaceRoot A B).adjointCompSelf

/-- **The Laplace operator of a Hilbert complex is self-adjoint.** -/
theorem isSelfAdjoint_hodgeLaplacian (hA : Dense (A.domain : Set H₀)) (hA' : A.IsClosable)
    (hB : Dense (B.domain : Set H₁)) (hB' : B.IsClosed) (hAB : ∀ x, A x ∈ B.ker) :
    IsSelfAdjoint (hodgeLaplacian A B) :=
  isSelfAdjoint_adjointCompSelf (isClosed_laplaceRoot hA hB')
    (dense_domain_laplaceRoot hAB hA hA' hB hB')

omit [CompleteSpace H₂] in
/-- The kernel of the Laplace operator consists of the harmonic vectors. -/
theorem ker_hodgeLaplacian (hA : Dense (A.domain : Set H₀)) (hA' : A.IsClosable)
    (hB : Dense (B.domain : Set H₁)) (hB' : B.IsClosed) (hAB : ∀ x, A x ∈ B.ker) :
    (hodgeLaplacian A B).ker = B.ker ⊓ A†.ker := by
  rw [hodgeLaplacian, ker_adjointCompSelf (dense_domain_laplaceRoot hAB hA hA' hB hB'),
    ker_laplaceRoot]

end laplacian

/-! ### The domain of the Laplace operator -/

section domain

omit [CompleteSpace H₀] in
private theorem mem_graph_adjoint_iff_forall_graph (hB : Dense (B.domain : Set H₁)) {y : H₂}
    {z : H₁} : (y, z) ∈ B†.graph ↔ ∀ x v, (x, v) ∈ B.graph → ⟪v, y⟫_𝕜 = ⟪x, z⟫_𝕜 := by
  rw [mem_graph_adjoint_iff hB]
  constructor
  · intro h x v hx
    obtain ⟨u, rfl, rfl⟩ := (mem_graph_iff _).1 hx
    exact h u
  · exact fun h x => h _ _ (B.mem_graph x)

/-- **The adjoint of `x ↦ (B x, A† x)`** is `(y, w) ↦ B† y + A w`, and its domain consists of all
`(y, w)` with `y` in the domain of `B†` and `w` in the domain of `A`. -/
theorem mem_graph_adjoint_laplaceRoot_iff (hA : Dense (A.domain : Set H₀)) (hA' : A.IsClosed)
    (hB : Dense (B.domain : Set H₁)) (hB' : B.IsClosed) (hAB : ∀ x, A x ∈ B.ker)
    {w : WithLp 2 (H₂ × H₀)} {z : H₁} : (w, z) ∈ (laplaceRoot A B)†.graph ↔
      ∃ z₁ z₂, (w.fst, z₁) ∈ B†.graph ∧ (w.snd, z₂) ∈ A.graph ∧ z = z₁ + z₂ := by
  have hD := dense_domain_laplaceRoot hAB hA hA'.isClosable hB hB'
  have hAd : Dense (A†.domain : Set H₁) := adjoint_dense hA'.isClosable hA
  have : CompleteSpace B.ker := (isClosed_ker hB').completeSpace_coe
  have hk := orthogonal_ker_le_ker_adjoint hAB hA
  have hw : ∀ z₂, (w.snd, z₂) ∈ A.graph ↔ ∀ x v, (x, v) ∈ A†.graph → ⟪v, w.snd⟫_𝕜 = ⟪x, z₂⟫_𝕜 :=
    fun z₂ => by rw [← mem_graph_adjoint_iff_forall_graph hAd, hA'.adjoint_adjoint hA]
  rw [mem_graph_adjoint_iff_forall_graph hD]
  constructor
  · intro h
    -- split `z` by the projection onto the kernel of `B`
    set P := B.ker.starProjection
    have hsymm : ∀ x y : H₁, ⟪P x, y⟫_𝕜 = ⟪x, P y⟫_𝕜 := fun x y =>
      Submodule.inner_starProjection_left_eq_right _ x y
    have h1 : ∀ x, (P x, (0 : H₂)) ∈ B.graph := fun x =>
      mem_ker_iff_mem_graph.1 (B.ker.starProjection_apply_mem x)
    have h2 : ∀ x, (x - P x, (0 : H₀)) ∈ A†.graph := fun x =>
      mem_ker_iff_mem_graph.1 (hk (Submodule.sub_starProjection_mem_orthogonal x))
    refine ⟨z - P z, P z, ?_, ?_, (sub_add_cancel z (P z)).symm⟩
    · refine (mem_graph_adjoint_iff_forall_graph hB).2 fun x v hx => ?_
      have h3 := h (x - P x) (toLp 2 (v, 0)) (mem_graph_laplaceRoot_iff.2
        ⟨by simpa using B.graph.sub_mem hx (h1 x), h2 x⟩)
      rw [prod_inner_apply, inner_sub_left, hsymm, ← inner_sub_right] at h3
      simpa using h3
    · refine (hw _).2 fun x v hx => ?_
      have h3 := h (P x) (toLp 2 (0, v)) (mem_graph_laplaceRoot_iff.2
        ⟨h1 x, by simpa using A†.graph.sub_mem hx (h2 x)⟩)
      rw [prod_inner_apply, hsymm] at h3
      simpa using h3
  · rintro ⟨z₁, z₂, h1, h2, rfl⟩ x v hx
    obtain ⟨h3, h4⟩ := mem_graph_laplaceRoot_iff.1 hx
    rw [prod_inner_apply, inner_add_right,
      ← (mem_graph_adjoint_iff_forall_graph hB).1 h1 _ _ h3, ← (hw _).1 h2 _ _ h4]
    rfl

/-- **The Laplace operator is `B† B + A A†` with its natural domain**: all `x` in the domains of `B`
and `A†` with `B x` in the domain of `B†` and `A† x` in the domain of `A`. -/
theorem mem_graph_hodgeLaplacian_iff (hA : Dense (A.domain : Set H₀)) (hA' : A.IsClosed)
    (hB : Dense (B.domain : Set H₁)) (hB' : B.IsClosed) (hAB : ∀ x, A x ∈ B.ker) {x z : H₁} :
    (x, z) ∈ (hodgeLaplacian A B).graph ↔ ∃ y w z₁ z₂, (x, y) ∈ B.graph ∧ (x, w) ∈ A†.graph ∧
      (y, z₁) ∈ B†.graph ∧ (w, z₂) ∈ A.graph ∧ z = z₁ + z₂ := by
  have h0 : (x, z) ∈ (hodgeLaplacian A B).graph ↔
      ∃ v, (x, v) ∈ (laplaceRoot A B).graph ∧ (v, z) ∈ (laplaceRoot A B)†.graph := by
    constructor
    · intro h
      obtain ⟨u, rfl, rfl⟩ := (mem_graph_iff _).1 h
      refine ⟨_, (laplaceRoot A B).mem_graph ⟨u, domain_adjointCompSelf_le u.2⟩, ?_⟩
      exact (laplaceRoot A B)†.mem_graph ⟨_, (mem_domain_adjointCompSelf_iff.1 u.2).2⟩
    · rintro ⟨v, h1, h2⟩
      obtain ⟨u, rfl, rfl⟩ := (mem_graph_iff _).1 h1
      obtain ⟨u', h3, rfl⟩ := (mem_graph_iff _).1 h2
      have h3' : (u' : WithLp 2 (H₂ × H₀)) = laplaceRoot A B u := h3
      have h4 : (u : H₁) ∈ (hodgeLaplacian A B).domain :=
        mem_domain_adjointCompSelf_iff.2 ⟨u.2, h3' ▸ u'.2⟩
      refine (mem_graph_iff _).2 ⟨⟨u, h4⟩, rfl, ?_⟩
      have h5 : (⟨laplaceRoot A B u, h3' ▸ u'.2⟩ : (laplaceRoot A B)†.domain) = u' :=
        Subtype.ext h3'.symm
      exact congrArg (laplaceRoot A B)† h5
  rw [h0]
  constructor
  · rintro ⟨v, h1, h2⟩
    obtain ⟨z₁, z₂, h3, h4, rfl⟩ := (mem_graph_adjoint_laplaceRoot_iff hA hA' hB hB' hAB).1 h2
    obtain ⟨h5, h6⟩ := mem_graph_laplaceRoot_iff.1 h1
    exact ⟨_, _, _, _, h5, h6, h3, h4, rfl⟩
  · rintro ⟨y, w, z₁, z₂, h5, h6, h3, h4, rfl⟩
    exact ⟨toLp 2 (y, w), mem_graph_laplaceRoot_iff.2 ⟨h5, h6⟩,
      (mem_graph_adjoint_laplaceRoot_iff hA hA' hB hB' hAB).2 ⟨z₁, z₂, h3, h4, rfl⟩⟩

end domain

/-! ### The weak Hodge decomposition -/

section decomposition

variable [CompleteSpace H₂]

omit [CompleteSpace H₀] in
/-- The kernel of a closed operator is the orthogonal complement of the range of its adjoint. -/
theorem ker_eq_orthogonal_range_adjoint (hB : Dense (B.domain : Set H₁)) (hB' : B.IsClosed) :
    B.ker = B†.toFun.rangeᗮ := by
  rw [← ker_adjoint (adjoint_dense hB'.isClosable hB), hB'.adjoint_adjoint hB]

omit [CompleteSpace H₀] in
/-- The range of `A` and the range of `B†` are orthogonal. -/
theorem isOrtho_range_range_adjoint (hB : Dense (B.domain : Set H₁)) (hB' : B.IsClosed)
    (hAB : ∀ x, A x ∈ B.ker) :
    A.toFun.range.topologicalClosure ⟂ B†.toFun.range.topologicalClosure := by
  have h1 : A.toFun.range.topologicalClosure ≤ B.ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_ker hB')
    rintro _ ⟨x, rfl⟩
    exact hAB x
  rw [Submodule.isOrtho_iff_le]
  refine h1.trans ?_
  rw [ker_eq_orthogonal_range_adjoint hB hB', Submodule.orthogonal_closure]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Harmonic vectors are orthogonal to the range of `A`. -/
theorem isOrtho_harmonic_range (hA : Dense (A.domain : Set H₀)) :
    B.ker ⊓ A†.ker ⟂ A.toFun.range.topologicalClosure := by
  rw [Submodule.isOrtho_iff_le, Submodule.orthogonal_closure, ← ker_adjoint hA]
  exact inf_le_right

/-- Harmonic vectors are orthogonal to the range of `B†`. -/
theorem isOrtho_harmonic_range_adjoint (hB : Dense (B.domain : Set H₁)) (hB' : B.IsClosed) :
    B.ker ⊓ A†.ker ⟂ B†.toFun.range.topologicalClosure := by
  rw [Submodule.isOrtho_iff_le, Submodule.orthogonal_closure,
    ← ker_eq_orthogonal_range_adjoint hB hB']
  exact inf_le_left

omit [CompleteSpace H₂] in
/-- The kernel of `B` is the sum of the harmonic vectors and the closure of the range of `A`. -/
theorem harmonic_sup_range (hA : Dense (A.domain : Set H₀)) (hB' : B.IsClosed)
    (hAB : ∀ x, A x ∈ B.ker) :
    (B.ker ⊓ A†.ker) ⊔ A.toFun.range.topologicalClosure = B.ker := by
  have h1 : A.toFun.range.topologicalClosure ≤ B.ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_ker hB')
    rintro _ ⟨x, rfl⟩
    exact hAB x
  refine le_antisymm (sup_le inf_le_left h1) fun z hz => ?_
  set R := A.toFun.range.topologicalClosure
  have : CompleteSpace R := A.toFun.range.isClosed_topologicalClosure.completeSpace_coe
  have h2 := R.starProjection_apply_mem z
  rw [← sub_add_cancel z (R.starProjection z)]
  refine Submodule.add_mem_sup ⟨B.ker.sub_mem hz (h1 h2), ?_⟩ h2
  rw [ker_adjoint hA, ← Submodule.orthogonal_closure]
  exact Submodule.sub_starProjection_mem_orthogonal z

/-- **The weak Hodge decomposition.** Every vector of `H₁` is the sum of a harmonic vector, a vector
in the closure of the range of `A` and a vector in the closure of the range of `B†`. The three
spaces are pairwise orthogonal: `LinearPMap.isOrtho_harmonic_range`,
`LinearPMap.isOrtho_harmonic_range_adjoint`, `LinearPMap.isOrtho_range_range_adjoint`. -/
theorem exists_harmonic_add_add (hA : Dense (A.domain : Set H₀))
    (hB : Dense (B.domain : Set H₁)) (hB' : B.IsClosed) (hAB : ∀ x, A x ∈ B.ker) (z : H₁) :
    ∃ h ∈ B.ker ⊓ A†.ker, ∃ a ∈ A.toFun.range.topologicalClosure,
      ∃ b ∈ B†.toFun.range.topologicalClosure, z = h + a + b := by
  have : CompleteSpace B.ker := (isClosed_ker hB').completeSpace_coe
  have h1 := (harmonic_sup_range hA hB' hAB).ge (B.ker.starProjection_apply_mem z)
  have h2 := Submodule.sub_starProjection_mem_orthogonal (K := B.ker) z
  have h3 : B.kerᗮ = B†.toFun.range.topologicalClosure := by
    rw [ker_eq_orthogonal_range_adjoint hB hB', Submodule.orthogonal_orthogonal_eq_closure]
  obtain ⟨h, hh, a, ha, hz⟩ := Submodule.mem_sup.1 h1
  exact ⟨h, hh, a, ha, _, h3.le h2, by rw [hz, add_sub_cancel]⟩

/-- **The Hodge decomposition** if the ranges of `A` and of `B` are closed: every vector is the sum
of a harmonic vector, a vector `A x` and a vector `B† y`. -/
theorem exists_harmonic_add_apply_add_apply (hA : Dense (A.domain : Set H₀))
    (hB : Dense (B.domain : Set H₁)) (hB' : B.IsClosed) (hAB : ∀ x, A x ∈ B.ker)
    (hrA : _root_.IsClosed (Set.range A)) (hrB : _root_.IsClosed (Set.range B)) (z : H₁) :
    ∃ h ∈ B.ker ⊓ A†.ker, ∃ (x : A.domain) (y : B†.domain), z = h + A x + B† y := by
  obtain ⟨h, hh, a, ha, b, hb, hz⟩ := exists_harmonic_add_add hA hB hB' hAB z
  have h1 : _root_.IsClosed (A.toFun.range : Set H₁) := hrA
  have h2 : _root_.IsClosed (B†.toFun.range : Set H₁) := isClosed_range_adjoint hB' hB hrB
  rw [h1.submodule_topologicalClosure_eq] at ha
  rw [h2.submodule_topologicalClosure_eq] at hb
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨h, hh, x, y, hz⟩

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private theorem norm_laplaceRoot_of_mem_ker {u : H₁} (h : u ∈ B.ker) (h' : u ∈ A†.domain) :
    ∃ hu : u ∈ (laplaceRoot A B).domain, ‖laplaceRoot A B ⟨u, hu⟩‖ = ‖A† ⟨u, h'⟩‖ := by
  obtain ⟨v, rfl, hv⟩ := mem_ker_iff.1 h
  refine ⟨⟨v.2, h'⟩, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩
  rw [norm_sq_laplaceRoot]
  change ‖B v‖ ^ 2 + _ = _
  rw [hv, norm_zero, zero_pow two_ne_zero, zero_add]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private theorem norm_laplaceRoot_of_mem_ker_adjoint {u : H₁} (h : u ∈ A†.ker)
    (h' : u ∈ B.domain) :
    ∃ hu : u ∈ (laplaceRoot A B).domain, ‖laplaceRoot A B ⟨u, hu⟩‖ = ‖B ⟨u, h'⟩‖ := by
  obtain ⟨v, rfl, hv⟩ := mem_ker_iff.1 h
  refine ⟨⟨h', v.2⟩, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩
  rw [norm_sq_laplaceRoot]
  change _ + ‖A† v‖ ^ 2 = _
  rw [hv, norm_zero, zero_pow two_ne_zero, add_zero]

/-- If the range of `x ↦ (B x, A† x)` is closed, the range of `B` is closed. -/
theorem isClosed_range_of_isClosed_range_laplaceRoot (hA : Dense (A.domain : Set H₀))
    (hB' : B.IsClosed) (hAB : ∀ x, A x ∈ B.ker)
    (h : _root_.IsClosed (Set.range (laplaceRoot A B))) : _root_.IsClosed (Set.range B) := by
  have hc : (laplaceRoot A B).IsClosed := isClosed_laplaceRoot hA hB'
  obtain ⟨δ, hδ, h1⟩ := (isClosed_range_iff_exists_gap hc).1 h
  refine (isClosed_range_iff_exists_gap hB').2 ⟨δ, hδ, fun u hu => ?_⟩
  obtain ⟨h2, h3⟩ := norm_laplaceRoot_of_mem_ker_adjoint
    (orthogonal_ker_le_ker_adjoint hAB hA hu) u.2
  have h4 : B.kerᗮ ≤ (laplaceRoot A B).kerᗮ :=
    Submodule.orthogonal_le (ker_laplaceRoot.trans_le inf_le_left)
  have h5 : δ * ‖(u : H₁)‖ ≤ ‖laplaceRoot A B ⟨u, h2⟩‖ := h1 ⟨u, h2⟩ (h4 hu)
  exact h5.trans_eq h3

/-- If the range of `x ↦ (B x, A† x)` is closed, the range of `A` is closed. -/
theorem isClosed_range_of_isClosed_range_laplaceRoot' (hA : Dense (A.domain : Set H₀))
    (hA' : A.IsClosed) (hB' : B.IsClosed) (hAB : ∀ x, A x ∈ B.ker)
    (h : _root_.IsClosed (Set.range (laplaceRoot A B))) : _root_.IsClosed (Set.range A) := by
  have hAd := adjoint_dense hA'.isClosable hA
  have hAc : A†.IsClosed := adjoint_isClosed hA
  have hc : (laplaceRoot A B).IsClosed := isClosed_laplaceRoot hA hB'
  obtain ⟨δ, hδ, h1⟩ := (isClosed_range_iff_exists_gap hc).1 h
  have h4 : A†.kerᗮ ≤ (laplaceRoot A B).kerᗮ :=
    Submodule.orthogonal_le (ker_laplaceRoot.trans_le inf_le_right)
  -- the orthogonal complement of the kernel of `A†` is the closure of the range of `A`
  have h5 : A†.kerᗮ ≤ B.ker := by
    rw [ker_adjoint hA, Submodule.orthogonal_orthogonal_eq_closure]
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_ker hB')
    rintro _ ⟨x, rfl⟩
    exact hAB x
  have h2 : _root_.IsClosed (Set.range A†) := by
    refine (isClosed_range_iff_exists_gap hAc).2 ⟨δ, hδ, fun u hu => ?_⟩
    obtain ⟨h2, h3⟩ := norm_laplaceRoot_of_mem_ker (h5 hu) u.2
    have h6 : δ * ‖(u : H₁)‖ ≤ ‖laplaceRoot A B ⟨u, h2⟩‖ := h1 ⟨u, h2⟩ (h4 hu)
    exact h6.trans_eq h3
  have h3 := isClosed_range_adjoint hAc hAd h2
  rwa [hA'.adjoint_adjoint hA] at h3

omit [CompleteSpace H₂] in
/-- **Harmonic vectors represent the cohomology**: if the range of `A` is closed, the space of
harmonic vectors is isomorphic to the quotient of the kernel of `B` by the range of `A`. -/
noncomputable def harmonicEquiv (hA : Dense (A.domain : Set H₀)) (hB' : B.IsClosed)
    (hAB : ∀ x, A x ∈ B.ker) (hrA : _root_.IsClosed (Set.range A)) :
    (B.ker ⊓ A†.ker : Submodule 𝕜 H₁) ≃ₗ[𝕜] B.ker ⧸ A.toFun.range.comap B.ker.subtype := by
  refine LinearEquiv.ofBijective
    ((A.toFun.range.comap B.ker.subtype).mkQ ∘ₗ Submodule.inclusion inf_le_left) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : (x : H₁) ∈ A.toFun.range :=
      (Submodule.Quotient.mk_eq_zero (A.toFun.range.comap B.ker.subtype)).1 hx
    have h2 := (Submodule.isOrtho_iff_inner_eq.1 (isOrtho_harmonic_range (B := B) hA)) x x.2 x
      (Submodule.le_topologicalClosure _ h1)
    exact Subtype.ext (inner_self_eq_zero.1 h2)
  · intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h1 : _root_.IsClosed (A.toFun.range : Set H₁) := hrA
    have h2 : (z : H₁) ∈ (B.ker ⊓ A†.ker) ⊔ A.toFun.range.topologicalClosure :=
      (harmonic_sup_range hA hB' hAB).ge z.2
    rw [h1.submodule_topologicalClosure_eq] at h2
    obtain ⟨h, hh, a, ha, hz⟩ := Submodule.mem_sup.1 h2
    refine ⟨⟨h, hh⟩, (Submodule.Quotient.eq _).2 ?_⟩
    change h - (z : H₁) ∈ A.toFun.range
    rw [← hz, sub_add_cancel_left]
    exact Submodule.neg_mem _ ha

end decomposition

/-- Example: `A e n = n • e n` for even `n`, `B e n = n • e n` for odd `n`, and zero otherwise. The
harmonic vectors are the multiples of `e 0`. -/
example : let e := standardBasis 𝕜 ℕ
    let A := diagOp e (fun n => if Even n then (n : 𝕜) else 0)
    let B := diagOp e (fun n => if Even n then 0 else (n : 𝕜))
    (∀ x, A x ∈ B.ker) ∧ (laplaceRoot A B).ker = 𝕜 ∙ e 0 := by
  intro e A B
  refine ⟨fun x => ?_, ?_⟩
  · rw [mem_ker_diagOp_iff]
    intro n
    by_cases hn : Even n
    · exact Or.inl (ite_eq_left hn)
    · right
      rw [inner_diagOp_apply, ite_eq_right hn, zero_mul]
  · ext x
    rw [ker_laplaceRoot, Submodule.mem_inf, mem_ker_diagOp_iff, adjoint_diagOp, mem_ker_diagOp_iff,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟪e 0, x⟫_𝕜, e.ext_inner fun n => ?_⟩
      rcases n with _ | n
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1, RCLike.ofReal_one,
          one_pow, mul_one]
      · rw [inner_smul_right, e.orthonormal.2 n.succ_ne_zero, mul_zero]
        by_cases hn : Even (n + 1)
        · refine ((h2 (n + 1)).resolve_left ?_).symm
          rw [ite_eq_left hn, map_eq_zero]
          exact Nat.cast_ne_zero.2 n.succ_ne_zero
        · refine ((h1 (n + 1)).resolve_left ?_).symm
          rw [ite_eq_right hn]
          exact Nat.cast_ne_zero.2 n.succ_ne_zero
    · rintro ⟨c, rfl⟩
      refine ⟨fun n => ?_, fun n => ?_⟩ <;> rcases n with _ | n
      · exact Or.inl (ite_eq_left Even.zero)
      · exact Or.inr (by rw [inner_smul_right, e.orthonormal.2 n.succ_ne_zero, mul_zero])
      · exact Or.inl (by simp)
      · exact Or.inr (by rw [inner_smul_right, e.orthonormal.2 n.succ_ne_zero, mul_zero])

end LinearPMap
