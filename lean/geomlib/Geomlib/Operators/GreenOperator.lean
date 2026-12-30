/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.Fredholm
import Geomlib.Operators.HilbertComplex
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The Green operator of a closed operator with closed range

Let `T : H → K` be a closed and densely defined operator with closed range. The inverse of `T`,
from the range of `T` to the orthogonal complement of the kernel, is bounded. Extended by zero to
the orthogonal complement of the range it is the *pseudoinverse* `S : K → H` of `T`. The *Green
operator* of `T† T` is `G = S S†`. It is bounded, positive and self-adjoint, it is zero on the
kernel of `T`, and `T† T G z = z - P z`, where `P` is the orthogonal projection onto the kernel of
`T`.

For two consecutive operators `A : H₀ → H₁` and `B : H₁ → H₂` of a Hilbert complex with closed
ranges this gives the Green operator of `B† B + A A†`. It commutes with the operators of the complex
and with their adjoints.

## Main results

* `LinearPMap.pseudoInverse`, with `LinearPMap.pseudoInverse_mem_graph`,
  `LinearPMap.pseudoInverse_eq_sub` and `LinearPMap.adjoint_pseudoInverse_mem_graph`.
* `LinearPMap.greenOperator`, with `LinearPMap.greenOperator_mem_graph`,
  `LinearPMap.greenOperator_eq_sub`, `LinearPMap.greenOperator_eq_zero_iff`,
  `LinearPMap.isSelfAdjoint_greenOperator` and `LinearPMap.isPositive_greenOperator`.
* `LinearPMap.greenOperator_eq_inv_smul`: `G x = c⁻¹ x` if `T† T x = c x` and `c ≠ 0`.
* `LinearPMap.exists_mem_graph_adjointCompSelf_iff`,
  `LinearPMap.exists_mem_graph_hodgeLaplacian_iff`: the Fredholm alternative.
* `LinearPMap.isClosed_range_laplaceRoot`: for a complex, the range of `x ↦ (B x, A† x)` is closed
  if the ranges of `A` and `B` are closed.
* `LinearPMap.hodgeGreenOperator`: the Green operator of `B† B + A A†`, with
  `LinearPMap.hodgeGreenOperator_mem_graph` and `LinearPMap.exists_mem_graph_hodgeLaplacian`.
* `LinearPMap.hodgeGreenOperator_mem_graph_of_mem_graph`: the Green operators in two consecutive
  degrees commute with the operator between them, and
  `LinearPMap.hodgeGreenOperator_mem_graph_adjoint_of_mem_graph` with its adjoint.
-/

open Filter Topology WithLp
open scoped LinearPMap InnerProductSpace

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace H] [CompleteSpace K]

namespace LinearPMap

variable {T : H →ₗ.[𝕜] K}

/-! ### The pseudoinverse -/

omit [CompleteSpace H] in
private theorem hasOrthogonalProjection_range (hr : _root_.IsClosed (Set.range T)) :
    T.toFun.range.HasOrthogonalProjection :=
  have : _root_.IsClosed (T.toFun.range : Set K) := hr
  have : CompleteSpace T.toFun.range := this.completeSpace_coe
  inferInstance

omit [CompleteSpace K] in
/-- The kernel of a closed operator has an orthogonal projection. -/
theorem IsClosed.hasOrthogonalProjection_ker (hT : T.IsClosed) : T.ker.HasOrthogonalProjection :=
  have : CompleteSpace T.ker := (isClosed_ker hT).completeSpace_coe
  inferInstance

omit [CompleteSpace H] [CompleteSpace K] in
/-- Two vectors orthogonal to the kernel with the same image are equal. -/
theorem eq_of_mem_graph_of_mem_orthogonal_ker {x x' : H} {y : K} (h : (x, y) ∈ T.graph)
    (h' : (x', y) ∈ T.graph) (hx : x ∈ T.kerᗮ) (hx' : x' ∈ T.kerᗮ) : x = x' := by
  have h1 : x - x' ∈ T.ker := mem_ker_iff_mem_graph.2 (by simpa using T.graph.sub_mem h h')
  exact sub_eq_zero.1 (Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint T.ker) _ h1
    (Submodule.sub_mem _ hx hx'))

omit [CompleteSpace K] in
private theorem exists_preimage (hT : T.IsClosed) [T.toFun.range.HasOrthogonalProjection] (y : K) :
    ∃ x ∈ T.kerᗮ, (x, T.toFun.range.starProjection y) ∈ T.graph := by
  have : CompleteSpace T.ker := (isClosed_ker hT).completeSpace_coe
  obtain ⟨x, hx⟩ := T.toFun.range.starProjection_apply_mem y
  obtain ⟨u, hu, hu'⟩ := T.exists_apply_eq_of_mem_ker_orthogonal x
  exact ⟨u, hu, (mem_graph_iff _).2 ⟨u, rfl, hu'.trans hx⟩⟩

/-- **The pseudoinverse** of a closed operator with closed range: the inverse of `T` from the range
to the orthogonal complement of the kernel, extended by zero to the complement of the range. -/
noncomputable def pseudoInverse (hT : T.IsClosed) (hr : _root_.IsClosed (Set.range T)) :
    K →L[𝕜] H :=
  have := hasOrthogonalProjection_range hr
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun y => (exists_preimage hT y).choose
      map_add' := fun y y' => by
        have h := (exists_preimage hT y).choose_spec
        have h' := (exists_preimage hT y').choose_spec
        have h1 := (exists_preimage hT (y + y')).choose_spec
        refine eq_of_mem_graph_of_mem_orthogonal_ker h1.2 ?_ h1.1 (Submodule.add_mem _ h.1 h'.1)
        have h2 : T.toFun.range.starProjection (y + y') = _ := _root_.map_add _ y y'
        rw [h2]
        exact T.graph.add_mem h.2 h'.2
      map_smul' := fun c y => by
        have h := (exists_preimage hT y).choose_spec
        have h1 := (exists_preimage hT (c • y)).choose_spec
        refine eq_of_mem_graph_of_mem_orthogonal_ker h1.2 ?_ h1.1 (Submodule.smul_mem _ _ h.1)
        have h2 : T.toFun.range.starProjection (c • y) = _ := _root_.map_smul _ c y
        rw [h2]
        exact T.graph.smul_mem c h.2 } <| by
    obtain ⟨δ, hδ, h⟩ := (isClosed_range_iff_exists_gap hT).1 hr
    refine ⟨δ⁻¹, fun y => ?_⟩
    obtain ⟨h1, h2⟩ := (exists_preimage hT y).choose_spec
    obtain ⟨u, hu, hu'⟩ := (mem_graph_iff _).1 h2
    dsimp only at hu hu'
    have h3 := h u (hu ▸ h1)
    rw [hu', hu] at h3
    rw [le_inv_mul_iff₀ hδ]
    exact h3.trans (Submodule.norm_starProjection_apply_le _ _)

variable (hT : T.IsClosed) (hr : _root_.IsClosed (Set.range T))

theorem pseudoInverse_mem_orthogonal_ker (y : K) : pseudoInverse hT hr y ∈ T.kerᗮ :=
  have := hasOrthogonalProjection_range hr
  (exists_preimage hT y).choose_spec.1

/-- `T S y` is the orthogonal projection of `y` to the range of `T`. -/
theorem pseudoInverse_mem_graph [T.toFun.range.HasOrthogonalProjection] (y : K) :
    (pseudoInverse hT hr y, T.toFun.range.starProjection y) ∈ T.graph :=
  (exists_preimage hT y).choose_spec.2

/-- `S T x` is the component of `x` orthogonal to the kernel of `T`. -/
theorem pseudoInverse_eq_sub [T.ker.HasOrthogonalProjection] {x : H} {y : K}
    (h : (x, y) ∈ T.graph) : pseudoInverse hT hr y = x - T.ker.starProjection x := by
  have := hasOrthogonalProjection_range hr
  refine eq_of_mem_graph_of_mem_orthogonal_ker (pseudoInverse_mem_graph hT hr y) ?_
    (pseudoInverse_mem_orthogonal_ker hT hr y) (T.ker.sub_starProjection_mem_orthogonal x)
  obtain ⟨u, rfl, rfl⟩ := (mem_graph_iff _).1 h
  have h1 : T u ∈ T.toFun.range := ⟨u, rfl⟩
  rw [Submodule.starProjection_eq_self_iff.2 h1]
  simpa using T.graph.sub_mem h (mem_ker_iff_mem_graph.1 (T.ker.starProjection_apply_mem u))

theorem pseudoInverse_eq_zero {y : K} (h : y ∈ T.toFun.rangeᗮ) : pseudoInverse hT hr y = 0 := by
  have := hasOrthogonalProjection_range hr
  have h1 := pseudoInverse_mem_graph hT hr y
  rw [(Submodule.starProjection_apply_eq_zero_iff _).2 h] at h1
  exact eq_of_mem_graph_of_mem_orthogonal_ker h1 (Submodule.zero_mem _)
    (pseudoInverse_mem_orthogonal_ker hT hr y) (Submodule.zero_mem _)

/-- A gap `δ` of `T` gives the bound `δ⁻¹` for the pseudoinverse. -/
theorem norm_pseudoInverse_le {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ u : T.domain, (u : H) ∈ T.kerᗮ → δ * ‖(u : H)‖ ≤ ‖T u‖) :
    ‖pseudoInverse hT hr‖ ≤ δ⁻¹ := by
  have := hasOrthogonalProjection_range hr
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hδ.le) fun y => ?_
  obtain ⟨u, hu, hu'⟩ := (mem_graph_iff _).1 (pseudoInverse_mem_graph hT hr y)
  dsimp only at hu hu'
  have h3 := h u (hu ▸ pseudoInverse_mem_orthogonal_ker hT hr y)
  rw [hu', hu] at h3
  rw [le_inv_mul_iff₀ hδ]
  exact h3.trans (Submodule.norm_starProjection_apply_le _ _)

/-- **The adjoint of the pseudoinverse** is the pseudoinverse of the adjoint: `T† S† z` is the
component of `z` orthogonal to the kernel of `T`. -/
theorem adjoint_pseudoInverse_mem_graph (hd : Dense (T.domain : Set H))
    [T.ker.HasOrthogonalProjection] (z : H) :
    (ContinuousLinearMap.adjoint (pseudoInverse hT hr) z, z - T.ker.starProjection z) ∈
      T†.graph := by
  refine (mem_graph_adjoint_iff hd).2 fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, pseudoInverse_eq_sub hT hr (T.mem_graph x),
    inner_sub_left, inner_sub_right, Submodule.inner_starProjection_left_eq_right]

theorem adjoint_pseudoInverse_mem_range (z : H) :
    ContinuousLinearMap.adjoint (pseudoInverse hT hr) z ∈ T.toFun.range := by
  have := hasOrthogonalProjection_range hr
  rw [← Submodule.orthogonal_orthogonal T.toFun.range]
  refine (Submodule.mem_orthogonal _ _).2 fun y hy => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, pseudoInverse_eq_zero hT hr hy, inner_zero_left]

/-! ### The Green operator -/

/-- **The Green operator** of `T† T`, for a closed operator `T` with closed range: the inverse of
`T† T` on the orthogonal complement of the kernel, extended by zero to the kernel. -/
noncomputable def greenOperator : H →L[𝕜] H :=
  pseudoInverse hT hr ∘L ContinuousLinearMap.adjoint (pseudoInverse hT hr)

theorem greenOperator_mem_orthogonal_ker (z : H) : greenOperator hT hr z ∈ T.kerᗮ :=
  pseudoInverse_mem_orthogonal_ker hT hr _

/-- **`T† T G z = z - P z`**, with the orthogonal projection `P` onto the kernel of `T`. -/
theorem greenOperator_mem_graph (hd : Dense (T.domain : Set H)) [T.ker.HasOrthogonalProjection]
    (z : H) : (greenOperator hT hr z, z - T.ker.starProjection z) ∈ T.adjointCompSelf.graph := by
  have := hasOrthogonalProjection_range hr
  have h1 := pseudoInverse_mem_graph hT hr (ContinuousLinearMap.adjoint (pseudoInverse hT hr) z)
  rw [Submodule.starProjection_eq_self_iff.2 (adjoint_pseudoInverse_mem_range hT hr z)] at h1
  obtain ⟨u, hu, hu'⟩ := (mem_graph_iff _).1 h1
  dsimp only at hu hu'
  refine (mem_graph_adjointCompSelf_iff hd).2 ⟨hu ▸ u.2, fun y => ?_⟩
  have h2 : T ⟨greenOperator hT hr z, hu ▸ u.2⟩ =
      ContinuousLinearMap.adjoint (pseudoInverse hT hr) z :=
    (congrArg T (Subtype.ext hu.symm)).trans hu'
  have h3 := (mem_graph_adjoint_iff hd).1 (adjoint_pseudoInverse_mem_graph hT hr hd z) y
  rw [h2, ← inner_conj_symm, h3, inner_conj_symm]

/-- **`G T† T x = x - P x`** for all `x` in the domain of `T† T`. -/
theorem greenOperator_eq_sub (hd : Dense (T.domain : Set H)) [T.ker.HasOrthogonalProjection]
    {x z : H} (h : (x, z) ∈ T.adjointCompSelf.graph) :
    greenOperator hT hr z = x - T.ker.starProjection x := by
  have hk := ker_adjointCompSelf hd
  have h1 : z ∈ T.kerᗮ := by
    refine (Submodule.mem_orthogonal' _ _).2 fun w hw => ?_
    obtain ⟨u, rfl, hu'⟩ := mem_ker_iff.1 hw
    obtain ⟨_, h2⟩ := (mem_graph_adjointCompSelf_iff hd).1 h
    rw [← h2 u, hu', inner_zero_right]
  have h2 := greenOperator_mem_graph hT hr hd z
  rw [(Submodule.starProjection_apply_eq_zero_iff _).2 h1, sub_zero] at h2
  have h3 : (x - T.ker.starProjection x, z) ∈ T.adjointCompSelf.graph := by
    have h4 : T.ker.starProjection x ∈ T.adjointCompSelf.ker :=
      hk.symm ▸ (T.ker.starProjection_apply_mem x :)
    simpa using T.adjointCompSelf.graph.sub_mem h (mem_ker_iff_mem_graph.1 h4)
  refine eq_of_mem_graph_of_mem_orthogonal_ker h2 h3 ?_ ?_
  · rw [hk]
    exact greenOperator_mem_orthogonal_ker hT hr z
  · rw [hk]
    exact T.ker.sub_starProjection_mem_orthogonal x

private theorem greenOperator_mem_graph_of_eq (hd : Dense (T.domain : Set H)) {N : Submodule 𝕜 H}
    [N.HasOrthogonalProjection] (hN : T.ker = N) (z : H) :
    (greenOperator hT hr z, z - N.starProjection z) ∈ T.adjointCompSelf.graph := by
  subst hN
  exact greenOperator_mem_graph hT hr hd z

private theorem greenOperator_eq_sub_of_eq (hd : Dense (T.domain : Set H)) {N : Submodule 𝕜 H}
    [N.HasOrthogonalProjection] (hN : T.ker = N) {x z : H}
    (h : (x, z) ∈ T.adjointCompSelf.graph) :
    greenOperator hT hr z = x - N.starProjection x := by
  subst hN
  exact greenOperator_eq_sub hT hr hd h

theorem greenOperator_eq_zero (hd : Dense (T.domain : Set H)) {z : H} (h : z ∈ T.ker) :
    greenOperator hT hr z = 0 := by
  have := hT.hasOrthogonalProjection_ker
  have h1 := greenOperator_mem_graph hT hr hd z
  rw [Submodule.starProjection_eq_self_iff.2 h, sub_self, ← mem_ker_iff_mem_graph,
    ker_adjointCompSelf hd] at h1
  exact Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint T.ker) _ h1
    (greenOperator_mem_orthogonal_ker hT hr z)

/-- **The Fredholm alternative** for `T† T`, where `T` has closed range: the equation `T† T x = z`
has a solution if and only if `z` is orthogonal to the kernel of `T`. The Green operator gives a
solution. -/
theorem exists_mem_graph_adjointCompSelf_iff (hT : T.IsClosed)
    (hr : _root_.IsClosed (Set.range T)) (hd : Dense (T.domain : Set H)) {z : H} :
    (∃ x, (x, z) ∈ T.adjointCompSelf.graph) ↔ z ∈ T.kerᗮ := by
  constructor
  · rintro ⟨x, hx⟩ y hy
    obtain ⟨hx', h⟩ := (mem_graph_adjointCompSelf_iff hd).1 hx
    obtain ⟨u, rfl, hu⟩ := mem_ker_iff.1 hy
    rw [← inner_conj_symm, ← h u, hu, inner_zero_right, _root_.map_zero]
  · intro hz
    have := hT.hasOrthogonalProjection_ker
    have h := greenOperator_mem_graph hT hr hd z
    rw [(Submodule.starProjection_apply_eq_zero_iff _).2 hz, sub_zero] at h
    exact ⟨_, h⟩

/-- The kernel of the Green operator is the kernel of `T`. -/
theorem greenOperator_eq_zero_iff (hd : Dense (T.domain : Set H)) {z : H} :
    greenOperator hT hr z = 0 ↔ z ∈ T.ker := by
  refine ⟨fun h => ?_, greenOperator_eq_zero hT hr hd⟩
  have := hT.hasOrthogonalProjection_ker
  have h1 := greenOperator_mem_graph hT hr hd z
  rw [h] at h1
  have h2 := T.adjointCompSelf.mem_graph_snd_inj h1 (Submodule.zero_mem _) rfl
  rw [sub_eq_zero.1 h2]
  exact T.ker.starProjection_apply_mem z

/-- An eigenvector `x` of `T† T` with an eigenvalue `c ≠ 0` is an eigenvector of the Green operator
with the eigenvalue `c⁻¹`. -/
theorem greenOperator_eq_inv_smul (hd : Dense (T.domain : Set H)) {x : H} {c : 𝕜} (hc : c ≠ 0)
    (h : (x, c • x) ∈ T.adjointCompSelf.graph) : greenOperator hT hr x = c⁻¹ • x := by
  have := hT.hasOrthogonalProjection_ker
  have h1 : c • x ∈ T.kerᗮ := (exists_mem_graph_adjointCompSelf_iff hT hr hd).1 ⟨x, h⟩
  have h2 : x ∈ T.kerᗮ := by simpa [hc] using T.kerᗮ.smul_mem c⁻¹ h1
  have h3 := greenOperator_eq_sub hT hr hd h
  rw [(Submodule.starProjection_apply_eq_zero_iff _).2 h2, sub_zero, _root_.map_smul] at h3
  exact (eq_inv_smul_iff₀ hc).2 h3

/-- The Green operator is self-adjoint. -/
theorem isSelfAdjoint_greenOperator : IsSelfAdjoint (greenOperator hT hr) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', greenOperator, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- The Green operator is positive. -/
theorem isPositive_greenOperator : (greenOperator hT hr).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint _

/-- `⟪G z, z⟫ = ‖S† z‖²`, where `S` is the pseudoinverse. -/
theorem inner_greenOperator (z : H) : ⟪greenOperator hT hr z, z⟫_𝕜 =
    ((‖ContinuousLinearMap.adjoint (pseudoInverse hT hr) z‖ ^ 2 : ℝ) : 𝕜) := by
  rw [greenOperator, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- A gap `δ` of `T` gives the bound `δ⁻²` for the Green operator. -/
theorem norm_greenOperator_le {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ u : T.domain, (u : H) ∈ T.kerᗮ → δ * ‖(u : H)‖ ≤ ‖T u‖) :
    ‖greenOperator hT hr‖ ≤ (δ ^ 2)⁻¹ := by
  have h1 := norm_pseudoInverse_le hT hr hδ h
  calc _ ≤ ‖pseudoInverse hT hr‖ * ‖ContinuousLinearMap.adjoint (pseudoInverse hT hr)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ δ⁻¹ * δ⁻¹ := by
        rw [LinearIsometryEquiv.norm_map]
        gcongr
    _ = _ := by rw [sq, mul_inv]

private theorem exists_mem_graph_adjointCompSelf_iff_of_eq (hT : T.IsClosed)
    (hr : _root_.IsClosed (Set.range T)) (hd : Dense (T.domain : Set H)) {N : Submodule 𝕜 H}
    (hN : T.ker = N) {z : H} : (∃ x, (x, z) ∈ T.adjointCompSelf.graph) ↔ z ∈ Nᗮ := by
  subst hN
  exact exists_mem_graph_adjointCompSelf_iff hT hr hd

/-! ### Hilbert complexes -/

section complex

variable {H₀ H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace 𝕜 H₂] [NormedAddCommGroup H₃] [InnerProductSpace 𝕜 H₃] [CompleteSpace H₀]
  [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]
  {A : H₀ →ₗ.[𝕜] H₁} {B : H₁ →ₗ.[𝕜] H₂} {C : H₂ →ₗ.[𝕜] H₃}

/-- If the ranges of `A` and `B` are closed, the range of `x ↦ (B x, A† x)` is closed. -/
theorem isClosed_range_laplaceRoot (hA : Dense (A.domain : Set H₀)) (hA' : A.IsClosed)
    (hB' : B.IsClosed) (hAB : ∀ x, A x ∈ B.ker) (hrA : _root_.IsClosed (Set.range A))
    (hrB : _root_.IsClosed (Set.range B)) : _root_.IsClosed (Set.range (laplaceRoot A B)) := by
  have := hB'.hasOrthogonalProjection_ker
  obtain ⟨a, ha, h1⟩ := (isClosed_range_iff_exists_gap hA').1 hrA
  obtain ⟨b, hb, h2⟩ := (isClosed_range_iff_exists_gap hB').1 hrB
  have h1' := gap_adjoint hA' hA ha h1
  refine isClosed_range_of_gap (isClosed_laplaceRoot hA hB') (lt_min ha hb) fun u hu => ?_
  rw [ker_laplaceRoot] at hu
  -- the components of `u` in the kernel of `B` and in its complement
  set p := B.ker.starProjection (u : H₁)
  have hp : p ∈ B.ker := B.ker.starProjection_apply_mem _
  have hq : (u : H₁) - p ∈ B.kerᗮ := B.ker.sub_starProjection_mem_orthogonal _
  have hle := orthogonal_ker_le_ker_adjoint hAB hA
  have hpA : (p, A† ⟨u, u.2.2⟩) ∈ A†.graph := by
    simpa using A†.graph.sub_mem (A†.mem_graph ⟨u, u.2.2⟩) (mem_ker_iff_mem_graph.1 (hle hq))
  have hqB : ((u : H₁) - p, B ⟨u, u.2.1⟩) ∈ B.graph := by
    simpa using B.graph.sub_mem (B.mem_graph ⟨u, u.2.1⟩) (mem_ker_iff_mem_graph.1 hp)
  have hp' : p ∈ A†.kerᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun w hw => ?_
    rw [← Submodule.inner_starProjection_left_eq_right]
    refine (Submodule.mem_orthogonal _ _).1 hu _ ⟨B.ker.starProjection_apply_mem w, ?_⟩
    have h3 := Submodule.sub_mem _ hw (hle (B.ker.sub_starProjection_mem_orthogonal w))
    rwa [sub_sub_cancel] at h3
  obtain ⟨p', hp1, hp2⟩ := (mem_graph_iff _).1 hpA
  obtain ⟨q', hq1, hq2⟩ := (mem_graph_iff _).1 hqB
  dsimp only at hp1 hp2 hq1 hq2
  have h3 := h1' p' (hp1 ▸ hp')
  have h4 := h2 q' (hq1 ▸ hq)
  rw [hp1, hp2] at h3
  rw [hq1, hq2] at h4
  have h5 : ‖(u : H₁)‖ ^ 2 = ‖p‖ ^ 2 + ‖(u : H₁) - p‖ ^ 2 := by
    have h6 : ⟪p, (u : H₁) - p⟫_𝕜 = 0 := (Submodule.mem_orthogonal _ _).1 hq p hp
    have h7 := norm_add_sq (𝕜 := 𝕜) p ((u : H₁) - p)
    rwa [h6, add_sub_cancel, RCLike.zero_re, mul_zero, add_zero] at h7
  have hm : 0 ≤ min a b := (lt_min ha hb).le
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_laplaceRoot, mul_pow, h5, mul_add, ← mul_pow, ← mul_pow, add_comm]
  refine add_le_add ?_ ?_
  · refine pow_le_pow_left₀ (by positivity) (le_trans ?_ h4) 2
    gcongr
    exact min_le_right a b
  · refine pow_le_pow_left₀ (by positivity) (le_trans ?_ h3) 2
    gcongr
    exact min_le_left a b

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- The harmonic vectors are a closed subspace. -/
theorem isClosed_harmonic (hA : Dense (A.domain : Set H₀)) (hB' : B.IsClosed) :
    _root_.IsClosed ((B.ker ⊓ A†.ker : Submodule 𝕜 H₁) : Set H₁) :=
  (isClosed_ker hB').inter (isClosed_ker (adjoint_isClosed hA))

/-- **The Green operator of a Hilbert complex**: the inverse of `B† B + A A†` on the orthogonal
complement of the harmonic vectors, extended by zero to the harmonic vectors. -/
noncomputable def hodgeGreenOperator (hA : Dense (A.domain : Set H₀)) (hB' : B.IsClosed)
    (hr : _root_.IsClosed (Set.range (laplaceRoot A B))) : H₁ →L[𝕜] H₁ :=
  greenOperator (T := laplaceRoot A B) (isClosed_laplaceRoot hA hB') hr

variable (hA : Dense (A.domain : Set H₀)) (hA' : A.IsClosed) (hB : Dense (B.domain : Set H₁))
  (hB' : B.IsClosed) (hC : Dense (C.domain : Set H₂)) (hC' : C.IsClosed)
  (hAB : ∀ x, A x ∈ B.ker) (hBC : ∀ x, B x ∈ C.ker)
  (hr : _root_.IsClosed (Set.range (laplaceRoot A B)))
  (hr' : _root_.IsClosed (Set.range (laplaceRoot B C)))

theorem isSelfAdjoint_hodgeGreenOperator : IsSelfAdjoint (hodgeGreenOperator hA hB' hr) :=
  isSelfAdjoint_greenOperator _ _

theorem hodgeGreenOperator_mem_orthogonal (z : H₁) :
    hodgeGreenOperator hA hB' hr z ∈ (B.ker ⊓ A†.ker)ᗮ :=
  ker_laplaceRoot (A := A) (B := B) ▸ greenOperator_mem_orthogonal_ker _ hr z

/-- The Green operator of a Hilbert complex is positive. -/
theorem isPositive_hodgeGreenOperator : (hodgeGreenOperator hA hB' hr).IsPositive :=
  isPositive_greenOperator _ _

/-- The Green operator is zero on the harmonic vectors. -/
theorem hodgeGreenOperator_eq_zero (hA' : A.IsClosed) (hB : Dense (B.domain : Set H₁))
    (hAB : ∀ x, A x ∈ B.ker) {z : H₁} (h : z ∈ B.ker ⊓ A†.ker) :
    hodgeGreenOperator hA hB' hr z = 0 :=
  greenOperator_eq_zero (T := laplaceRoot A B) _ hr
    (dense_domain_laplaceRoot hAB hA hA'.isClosable hB hB') (ker_laplaceRoot (A := A) (B := B) ▸ h)

include hA' hB hAB

/-- The kernel of the Green operator is the space of harmonic vectors. -/
theorem hodgeGreenOperator_eq_zero_iff {z : H₁} :
    hodgeGreenOperator hA hB' hr z = 0 ↔ z ∈ B.ker ⊓ A†.ker :=
  (greenOperator_eq_zero_iff (T := laplaceRoot A B) _ hr
    (dense_domain_laplaceRoot hAB hA hA'.isClosable hB hB')).trans
      (ker_laplaceRoot (A := A) (B := B) ▸ Iff.rfl)

/-- An eigenvector `x` of `B† B + A A†` with an eigenvalue `c ≠ 0` is an eigenvector of the Green
operator with the eigenvalue `c⁻¹`. -/
theorem hodgeGreenOperator_eq_inv_smul {x : H₁} {c : 𝕜} (hc : c ≠ 0)
    (h : (x, c • x) ∈ (hodgeLaplacian A B).graph) :
    hodgeGreenOperator hA hB' hr x = c⁻¹ • x :=
  greenOperator_eq_inv_smul (T := laplaceRoot A B) (isClosed_laplaceRoot hA hB') hr
    (dense_domain_laplaceRoot hAB hA hA'.isClosable hB hB') hc h

/-- **`(B† B + A A†) G z = z - P z`**, with the orthogonal projection `P` onto the harmonic
vectors. -/
theorem hodgeGreenOperator_mem_graph [(B.ker ⊓ A†.ker).HasOrthogonalProjection] (z : H₁) :
    (hodgeGreenOperator hA hB' hr z, z - (B.ker ⊓ A†.ker).starProjection z) ∈
      (hodgeLaplacian A B).graph :=
  greenOperator_mem_graph_of_eq (T := laplaceRoot A B) (isClosed_laplaceRoot hA hB') hr
    (dense_domain_laplaceRoot hAB hA hA'.isClosable hB hB') ker_laplaceRoot z

/-- **`G (B† B + A A†) x = x - P x`** for `x` in the domain of `B† B + A A†`. -/
theorem hodgeGreenOperator_eq_sub [(B.ker ⊓ A†.ker).HasOrthogonalProjection] {x z : H₁}
    (h : (x, z) ∈ (hodgeLaplacian A B).graph) :
    hodgeGreenOperator hA hB' hr z = x - (B.ker ⊓ A†.ker).starProjection x :=
  greenOperator_eq_sub_of_eq (T := laplaceRoot A B) (isClosed_laplaceRoot hA hB') hr
    (dense_domain_laplaceRoot hAB hA hA'.isClosable hB hB') ker_laplaceRoot h

include hA hB' in
/-- **The Fredholm alternative** for a Hilbert complex with closed ranges: the equation
`(B† B + A A†) x = z` has a solution if and only if `z` is orthogonal to the harmonic vectors. -/
theorem exists_mem_graph_hodgeLaplacian_iff
    (hr : _root_.IsClosed (Set.range (laplaceRoot A B))) {z : H₁} :
    (∃ x, (x, z) ∈ (hodgeLaplacian A B).graph) ↔ z ∈ (B.ker ⊓ A†.ker)ᗮ :=
  exists_mem_graph_adjointCompSelf_iff_of_eq (T := laplaceRoot A B) (isClosed_laplaceRoot hA hB')
    hr (dense_domain_laplaceRoot hAB hA hA'.isClosable hB hB') ker_laplaceRoot

omit hA' hAB in
omit [CompleteSpace H₂] in
include hB' in
/-- At the beginning of a complex, where the operator before `B` is zero, the Laplace operator is
`B† B`. -/
theorem hodgeLaplacian_zero_left : hodgeLaplacian
    (((0 : H₀ →L[𝕜] H₁) : H₀ →ₗ[𝕜] H₁).toPMap ⊤) B = B.adjointCompSelf := by
  refine eq_of_eq_graph (Submodule.ext fun ⟨x, z⟩ => ?_)
  rw [mem_graph_hodgeLaplacian_iff dense_univ (isClosed_toPMap 0) hB hB'
    fun _ => Submodule.zero_mem _, mem_graph_adjointCompSelf_iff hB]
  constructor
  · rintro ⟨y, w, z₁, z₂, h1, -, h2, h3, rfl⟩
    obtain ⟨u, rfl, rfl⟩ := (mem_graph_iff _).1 h1
    obtain ⟨w, -, rfl⟩ := (mem_graph_iff _).1 h3
    refine ⟨u.2, fun v => ?_⟩
    have h4 := (mem_graph_adjoint_iff hB).1 h2 v
    have h5 : z₁ + (((0 : H₀ →L[𝕜] H₁) : H₀ →ₗ[𝕜] H₁).toPMap ⊤) w = z₁ := add_zero z₁
    rw [h5, ← inner_conj_symm, ← inner_conj_symm z₁]
    exact congrArg _ h4
  · rintro ⟨hx, h⟩
    refine ⟨B ⟨x, hx⟩, 0, z, 0, B.mem_graph ⟨x, hx⟩, ?_, (mem_graph_adjoint_iff hB).2 fun v => ?_,
      Submodule.zero_mem _, (add_zero z).symm⟩
    · refine (mem_graph_adjoint_iff dense_univ).2 fun v => ?_
      rw [inner_zero_right]
      exact inner_zero_left x
    · rw [← inner_conj_symm, h v, inner_conj_symm]

include hC hBC

omit [CompleteSpace H₃] in
include hA hB' hC' in
/-- The Laplace operators commute with `B`: if `(B† B + A A†) w = u - p` with `B p = 0` and
`B u = v`, then `y = B w` satisfies `(C† C + B B†) y = v`, and `y` is orthogonal to the harmonic
vectors. -/
theorem exists_mem_graph_hodgeLaplacian {u w p : H₁} {v : H₂} (h : (u, v) ∈ B.graph)
    (hp : p ∈ B.ker) (hw : (w, u - p) ∈ (hodgeLaplacian A B).graph) :
    ∃ y ∈ (C.ker ⊓ B†.ker)ᗮ, (w, y) ∈ B.graph ∧ (y, v) ∈ (hodgeLaplacian B C).graph := by
  obtain ⟨y, a, z₁, z₂, h1, h2, h3, h4, h5⟩ :=
    (mem_graph_hodgeLaplacian_iff hA hA' hB hB' hAB).1 hw
  -- `B z₁ = v`
  have h6 : (z₁, v) ∈ B.graph := by
    have h7 : (z₂, (0 : H₂)) ∈ B.graph := by
      obtain ⟨x, -, hx⟩ := (mem_graph_iff _).1 h4
      dsimp only at hx
      exact mem_ker_iff_mem_graph.1 (hx ▸ hAB x)
    have h9 := B.graph.sub_mem (B.graph.sub_mem h (mem_ker_iff_mem_graph.1 hp)) h7
    simp only [Prod.mk_sub_mk, sub_zero] at h9
    rwa [h5, add_sub_cancel_right] at h9
  obtain ⟨x, -, hx⟩ := (mem_graph_iff _).1 h1
  dsimp only at hx
  have hy : (y, (0 : H₃)) ∈ C.graph := mem_ker_iff_mem_graph.1 (hx ▸ hBC x)
  refine ⟨y, (Submodule.mem_orthogonal _ _).2 fun w hw => ?_, h1,
    (mem_graph_hodgeLaplacian_iff hB hB' hC hC' hBC).2
      ⟨0, z₁, 0, v, hy, h3, Submodule.zero_mem _, h6, (zero_add v).symm⟩⟩
  rw [← hx]
  exact (mem_ker_adjoint_iff hB).1 hw.2 x

/-- **The Green operators commute with the operators of the complex**: if `B u = v` then
`B G u = G v`. -/
theorem hodgeGreenOperator_mem_graph_of_mem_graph {u : H₁} {v : H₂} (h : (u, v) ∈ B.graph) :
    (hodgeGreenOperator hA hB' hr u, hodgeGreenOperator hB hC' hr' v) ∈ B.graph := by
  have := (isClosed_harmonic hA hB').completeSpace_coe
  have := (isClosed_harmonic hB hC').completeSpace_coe
  obtain ⟨y, hy, h1, h2⟩ := exists_mem_graph_hodgeLaplacian hA hA' hB hB' hC hC' hAB hBC h
    ((B.ker ⊓ A†.ker).starProjection_apply_mem u).1
    (hodgeGreenOperator_mem_graph hA hA' hB hB' hAB hr u)
  rwa [hodgeGreenOperator_eq_sub hB hB' hC hC' hBC hr' h2,
    (Submodule.starProjection_apply_eq_zero_iff _).2 hy, sub_zero]

/-- The Green operators commute with the adjoints of the operators of the complex: if `B† v = u`
then `B† G v = G u`. -/
theorem hodgeGreenOperator_mem_graph_adjoint_of_mem_graph {u : H₁} {v : H₂}
    (h : (v, u) ∈ B†.graph) :
    (hodgeGreenOperator hB hC' hr' v, hodgeGreenOperator hA hB' hr u) ∈ B†.graph := by
  refine (mem_graph_adjoint_iff hB).2 fun x => ?_
  have h1 : ∀ a b, ⟪hodgeGreenOperator hB hC' hr' a, b⟫_𝕜 =
      ⟪a, hodgeGreenOperator hB hC' hr' b⟫_𝕜 :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_hodgeGreenOperator hB hC' hr'))
  have h2 : ∀ a b, ⟪hodgeGreenOperator hA hB' hr a, b⟫_𝕜 = ⟪a, hodgeGreenOperator hA hB' hr b⟫_𝕜 :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_hodgeGreenOperator hA hB' hr))
  obtain ⟨w, hw, hw'⟩ := (mem_graph_iff _).1 (hodgeGreenOperator_mem_graph_of_mem_graph hA hA' hB
    hB' hC hC' hAB hBC hr hr' (B.mem_graph x))
  dsimp only at hw hw'
  rw [← h1, ← h2, ← hw, ← hw']
  exact (mem_graph_adjoint_iff hB).1 h w

end complex

/-! ### An example -/

/-- Example: for the operator `T e n = n • e n` the Green operator of `T† T` maps `e n` to
`(1 / n ^ 2) • e n` for `n ≠ 0`, and `e 0` to zero. -/
example (e : HilbertBasis ℕ 𝕜 H) : ∃ hr : _root_.IsClosed (Set.range (diagOp e fun n => (n : 𝕜))),
    greenOperator isClosed_diagOp hr (e 0) = 0 ∧
      ∀ n : ℕ, n ≠ 0 → greenOperator isClosed_diagOp hr (e n) = ((n : 𝕜) ^ 2)⁻¹ • e n := by
  have h1 : (diagOp e fun n => (n : 𝕜)).IsFredholm :=
    isFredholm_diagOp_iff.2 ⟨1, one_pos, (Set.finite_singleton 0).subset fun n hn => by
      have h : ((n : ℝ)) < 1 := by simpa using hn
      have h' : n < 1 := by exact_mod_cast h
      exact Nat.lt_one_iff.1 h'⟩
  refine ⟨h1.isClosed_range, greenOperator_eq_zero _ _ dense_domain_diagOp ?_, fun n hn => ?_⟩
  · refine mem_ker_diagOp_iff.2 fun i => ?_
    rcases i with _ | i
    · exact Or.inl Nat.cast_zero
    · exact Or.inr (e.orthonormal.2 i.succ_ne_zero)
  · have := (isClosed_diagOp (b := e) (a := fun n => (n : 𝕜))).hasOrthogonalProjection_ker
    have hn' : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hn
    have h2 : (((n : 𝕜) ^ 2)⁻¹ • e n, e n) ∈
        (diagOp e fun n => (n : 𝕜)).adjointCompSelf.graph := by
      rw [adjointCompSelf_diagOp, mem_graph_diagOp_iff]
      intro i
      rcases eq_or_ne i n with rfl | hi
      · rw [inner_smul_right, RCLike.norm_natCast]
        push_cast
        field_simp
      · rw [inner_smul_right, e.orthonormal.2 hi, mul_zero, mul_zero]
    rw [greenOperator_eq_sub _ _ dense_domain_diagOp h2,
      (Submodule.starProjection_apply_eq_zero_iff _).2, sub_zero]
    refine (Submodule.mem_orthogonal _ _).2 fun x hx => ?_
    rw [inner_smul_right, ← inner_conj_symm, (mem_ker_diagOp_iff.1 hx n).resolve_left hn',
      _root_.map_zero, mul_zero]

end LinearPMap
