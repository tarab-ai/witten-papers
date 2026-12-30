/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.AdjointCompSelf

/-!
# Change of the inner product in a Hilbert complex

Let `H₀ → H₁ → H₂` be a part of a Hilbert complex, with the operators `A` and `B`, and let the inner
products be replaced by `⟪T₀ ·, ·⟫` and `⟪T₁ ·, ·⟫`, with bounded operators `T₀`, `T₁` near `1`. The
operators `A` and `B` stay the same, but the adjoint of `A` changes, and the domain of the new
adjoint has in general little to do with the old one. So a vector `u` which is good for the new
adjoint must be changed: `u'' = T₁ u + (1 + A A†)⁻¹ (1 - T₁) u` is near `u`, is good for the old
adjoint, and `u - u''` is in the range of `A`, so that `B u'' = B u`.

For the `L²` forms on a manifold this compares the codifferentials of two metrics which are near to
each other, without a condition on the derivatives of the metrics.

## Main definitions

* `LinearPMap.adjointFor A T₀ T₁`: the adjoint for the new inner products, as a linear relation.
* `LinearPMap.metricChange A T`: the bounded operator `u ↦ u''`.

## Main results

* `LinearPMap.mem_adjointFor_iff`: the characterisation of the adjoint.
* `LinearPMap.metricChange_spec`: the three properties of `u''`, with the constants.
* `LinearPMap.metricChange_comm`: it commutes with unitary operators.
-/

open scoped LinearPMap InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {H₀ H₁ H₂ : Type*}
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

namespace LinearPMap

omit [CompleteSpace H₁] in
/-- The adjoint of `A` for the inner products `⟪T₀ ·, ·⟫` and `⟪T₁ ·, ·⟫`, as a relation:
`(u, v)` with `T₁ u` in the domain of `A†` and `A† (T₁ u) = T₀ v`, that is `v = T₀⁻¹ A† T₁ u`. -/
noncomputable def adjointFor (A : H₀ →ₗ.[𝕜] H₁) (T₀ : H₀ →L[𝕜] H₀) (T₁ : H₁ →L[𝕜] H₁) :
    Submodule 𝕜 (H₁ × H₀) :=
  A†.graph.comap ((T₁ : H₁ →ₗ[𝕜] H₁).prodMap (T₀ : H₀ →ₗ[𝕜] H₀))

omit [CompleteSpace H₁] in
/-- It is the adjoint for the new inner products. -/
theorem mem_adjointFor_iff {A : H₀ →ₗ.[𝕜] H₁} (hA : Dense (A.domain : Set H₀))
    {T₀ : H₀ →L[𝕜] H₀} {T₁ : H₁ →L[𝕜] H₁} {u : H₁} {v : H₀} :
    (u, v) ∈ A.adjointFor T₀ T₁ ↔ ∀ x : A.domain, ⟪T₁ u, A x⟫_𝕜 = ⟪T₀ v, (x : H₀)⟫_𝕜 := by
  change (T₁ u, T₀ v) ∈ A†.graph ↔ _
  rw [mem_graph_adjoint_iff hA]
  refine forall_congr' fun x => ?_
  rw [← inner_conj_symm (T₁ u), ← inner_conj_symm (T₀ v)]
  exact (starRingEnd 𝕜).injective.eq_iff.symm

omit [CompleteSpace H₁] in
/-- For the old inner products it is the old adjoint. -/
theorem adjointFor_id (A : H₀ →ₗ.[𝕜] H₁) : A.adjointFor (.id 𝕜 H₀) (.id 𝕜 H₁) = A†.graph := rfl

/-- The vector `x' = (1 + A A†)⁻¹ x` is in the domain of `A†`, and `x - x' = A (A† x')`; the vectors
`A† x'` and `x - x'` are not longer than `x`. -/
theorem exists_resolventSq_adjoint {A : H₀ →ₗ.[𝕜] H₁} (hA : Dense (A.domain : Set H₀))
    (hA' : A.IsClosed) (x : H₁) : ∃ z, (A†.resolventSq x, z) ∈ A†.graph ∧
      (z, x - A†.resolventSq x) ∈ A.graph ∧ ‖z‖ ≤ ‖x‖ ∧ ‖x - A†.resolventSq x‖ ≤ ‖x‖ := by
  obtain ⟨hx, h⟩ := (resolventSq_apply_eq_iff (adjoint_isClosed hA) (f := x)).1 rfl
  set w := A†.resolventSq x
  refine ⟨A† ⟨w, hx⟩, mem_graph _ ⟨w, hx⟩, ?_, ?_⟩
  · have h1 : (A† ⟨w, hx⟩, x - w) ∈ A††.graph := by
      rw [mem_graph_adjoint_iff (adjoint_dense hA'.isClosable hA)]
      intro y
      have h2 := congrArg (starRingEnd 𝕜) (h y)
      rw [_root_.map_add, inner_conj_symm, inner_conj_symm, inner_conj_symm] at h2
      rw [inner_sub_right, ← h2, add_sub_cancel_left]
    rwa [hA'.adjoint_adjoint hA] at h1
  · have h1 := congrArg RCLike.re (h ⟨w, hx⟩)
    rw [_root_.map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h1
    have h2 := (RCLike.re_le_norm _).trans (norm_inner_le_norm (𝕜 := 𝕜) x w)
    have h3 := norm_sub_sq (𝕜 := 𝕜) x w
    refine ⟨abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2,
      abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2⟩
    · nlinarith [sq_nonneg (‖x‖ - ‖w‖), sq_nonneg ‖w‖, sq_nonneg ‖x‖]
    · nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖A† ⟨w, hx⟩‖]

/-- The equations of `LinearPMap.exists_resolventSq_adjoint` determine `x'`. -/
theorem resolventSq_adjoint_eq {A : H₀ →ₗ.[𝕜] H₁} (hA : Dense (A.domain : Set H₀)) {x w : H₁}
    {z : H₀} (h : (w, z) ∈ A†.graph) (h' : (z, x - w) ∈ A.graph) : A†.resolventSq x = w := by
  obtain ⟨v, rfl, rfl⟩ := (mem_graph_iff _).1 h
  obtain ⟨y, hy, hy'⟩ := (mem_graph_iff _).1 h'
  refine (resolventSq_apply_eq_iff (adjoint_isClosed hA)).2 ⟨v.2, fun t => ?_⟩
  have h1 := (mem_graph_adjoint_iff hA).1 (mem_graph _ t) y
  rw [hy, hy', inner_sub_left] at h1
  rw [Subtype.coe_eta, ← h1, add_sub_cancel]

/-- The operator `u ↦ T u + (1 + A A†)⁻¹ (1 - T) u`, see `LinearPMap.metricChange_spec`. -/
noncomputable def metricChange (A : H₀ →ₗ.[𝕜] H₁) (T : H₁ →L[𝕜] H₁) : H₁ →L[𝕜] H₁ :=
  T + A†.resolventSq ∘L (ContinuousLinearMap.id 𝕜 H₁ - T)

theorem metricChange_apply (A : H₀ →ₗ.[𝕜] H₁) (T : H₁ →L[𝕜] H₁) (u : H₁) :
    A.metricChange T u = T u + A†.resolventSq (u - T u) := rfl

/-- **Change of the metric in a Hilbert complex** `H₀ → H₁ → H₂` with the operators `A`, `B`. Let
the bounded operators `T₀`, `T₁` differ from `1` by at most `ε ≤ 1 / 2`; they need not be
self-adjoint. For `u` in the domain of the adjoint `A'` for the inner products `⟪T₀ ·, ·⟫`,
`⟪T₁ ·, ·⟫` the vector
`u'' = A.metricChange T₁ u` is in the domain of the adjoint `A†` for the old inner products, with
`‖A† u''‖ ≤ 2 ‖A' u‖ + ε ‖u‖`. For every `u` one has `‖u - u''‖ ≤ ε ‖u‖`, and `B u'' = B u` if
`u` is in the domain of `B`. -/
theorem metricChange_spec {A : H₀ →ₗ.[𝕜] H₁} {B : H₁ →ₗ.[𝕜] H₂} (hA : Dense (A.domain : Set H₀))
    (hA' : A.IsClosed) (hAB : ∀ x, A x ∈ B.ker) {T₀ : H₀ →L[𝕜] H₀}
    {T₁ : H₁ →L[𝕜] H₁} {ε : ℝ} (hε : ε ≤ 1 / 2) (h₀ : ‖T₀ - ContinuousLinearMap.id 𝕜 H₀‖ ≤ ε)
    (h₁ : ‖T₁ - ContinuousLinearMap.id 𝕜 H₁‖ ≤ ε) (u : H₁) :
    ‖u - A.metricChange T₁ u‖ ≤ ε * ‖u‖ ∧
    (∀ w, (u, w) ∈ B.graph → (A.metricChange T₁ u, w) ∈ B.graph) ∧
    ∀ v, (u, v) ∈ A.adjointFor T₀ T₁ → ∃ v', (A.metricChange T₁ u, v') ∈ A†.graph ∧
      ‖v'‖ ≤ 2 * ‖v‖ + ε * ‖u‖ := by
  have hT : ‖u - T₁ u‖ ≤ ε * ‖u‖ := by
    rw [← norm_neg, neg_sub]
    exact (ContinuousLinearMap.le_opNorm (T₁ - ContinuousLinearMap.id 𝕜 H₁) u).trans
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  obtain ⟨z, h1, h2, h3, h4⟩ := exists_resolventSq_adjoint hA hA' (u - T₁ u)
  have h5 : u - A.metricChange T₁ u = u - T₁ u - A†.resolventSq (u - T₁ u) := by
    rw [metricChange_apply, sub_add_eq_sub_sub]
  refine ⟨h5 ▸ h4.trans hT, fun w hw => ?_, fun v hv => ⟨T₀ v + z, ?_, ?_⟩⟩
  · have h6 : (u - A.metricChange T₁ u, (0 : H₂)) ∈ B.graph := by
      obtain ⟨y, -, hy⟩ := (mem_graph_iff _).1 h2
      have h6 := hAB y
      rwa [hy, ← h5, mem_ker_iff_mem_graph] at h6
    simpa using sub_mem hw h6
  · exact A†.graph.add_mem hv h1
  · have h6 : ‖T₀ v - v‖ ≤ ε * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm (T₀ - ContinuousLinearMap.id 𝕜 H₀) v).trans
        (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))
    have h7 := norm_add_le (T₀ v - v) v
    rw [sub_add_cancel] at h7
    have h8 := norm_add_le (T₀ v) z
    nlinarith [norm_nonneg v]

/-- `u ↦ u''` commutes with the unitary operators which commute with `A` and with `T`. -/
theorem metricChange_comm {A : H₀ →ₗ.[𝕜] H₁} (hA : Dense (A.domain : Set H₀)) (hA' : A.IsClosed)
    {T : H₁ →L[𝕜] H₁} (U₀ : H₀ ≃ₗᵢ[𝕜] H₀) (U₁ : H₁ ≃ₗᵢ[𝕜] H₁)
    (hU : ∀ x y, (x, y) ∈ A.graph ↔ (U₀ x, U₁ y) ∈ A.graph) (hT : ∀ u, T (U₁ u) = U₁ (T u))
    (u : H₁) : A.metricChange T (U₁ u) = U₁ (A.metricChange T u) := by
  obtain ⟨z, h1, h2, -, -⟩ := exists_resolventSq_adjoint hA hA' (u - T u)
  rw [metricChange_apply, metricChange_apply, _root_.map_add, hT, ← _root_.map_sub]
  congr 1
  refine resolventSq_adjoint_eq (z := U₀ z) hA ?_ ?_
  · rw [mem_graph_adjoint_iff hA] at h1 ⊢
    intro x
    obtain ⟨x', hx, hx'⟩ := (mem_graph_iff _).1
      ((hU (U₀.symm x) (U₁.symm (A x))).2 (by simp))
    have h3 := h1 x'
    rw [hx, hx', U₀.symm.inner_map_eq_flip, U₁.symm.inner_map_eq_flip] at h3
    exact h3
  · rw [← _root_.map_sub]
    exact (hU _ _).1 h2

/-! ### Example -/

/-- On a line, with `A` the multiplication by `a` and `T = 1 + ε`, one has
`u - u'' = - ε (1 - 1 / (1 + a ^ 2)) u`. So the constant `ε` in `‖u - u''‖ ≤ ε ‖u‖` is optimal: the
quotient tends to `|ε|` for `a → ∞`. -/
theorem metricChange_line (a ε u : ℝ) :
    ((a • LinearMap.id : ℝ →ₗ[ℝ] ℝ).toPMap ⊤).metricChange
      ((1 + ε) • ContinuousLinearMap.id ℝ ℝ) u = u + ε * (1 - 1 / (1 + a ^ 2)) * u := by
  have h0 : (1 + a ^ 2) ≠ 0 := by positivity
  have hA : Dense (((a • LinearMap.id : ℝ →ₗ[ℝ] ℝ).toPMap ⊤).domain : Set ℝ) := dense_univ
  have h1 : ((a • LinearMap.id : ℝ →ₗ[ℝ] ℝ).toPMap ⊤)†.resolventSq (u - (1 + ε) * u) =
      -(ε * u) / (1 + a ^ 2) := by
    refine resolventSq_adjoint_eq (z := a * (-(ε * u) / (1 + a ^ 2))) hA ?_ ?_
    · rw [mem_graph_adjoint_iff hA]
      intro x
      change ⟪a * (x : ℝ), _⟫_ℝ = _
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    · refine (mem_graph_iff _).2 ⟨⟨_, trivial⟩, rfl, ?_⟩
      have h2 : a * (a * (-(ε * u) / (1 + a ^ 2))) =
          u - (1 + ε) * u - -(ε * u) / (1 + a ^ 2) := by
        field_simp
        ring
      exact h2
  rw [metricChange_apply]
  change (1 + ε) * u + _ = _
  rw [show (((1 + ε) • ContinuousLinearMap.id ℝ ℝ) u : ℝ) = (1 + ε) * u from rfl, h1]
  field_simp
  ring

/-- For `A` the multiplication by `a` and `T = 1 + ε` on a Hilbert space `H`, the operator
`u ↦ u''` commutes with all unitary operators `U` of `H`, for example with the rotations. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (a ε : 𝕜)
    (U : H ≃ₗᵢ[𝕜] H) (u : H) :
    ((a • LinearMap.id : H →ₗ[𝕜] H).toPMap ⊤).metricChange
        ((1 + ε) • ContinuousLinearMap.id 𝕜 H) (U u) =
      U (((a • LinearMap.id : H →ₗ[𝕜] H).toPMap ⊤).metricChange
        ((1 + ε) • ContinuousLinearMap.id 𝕜 H) u) := by
  have hg (x y : H) : (x, y) ∈ ((a • LinearMap.id : H →ₗ[𝕜] H).toPMap ⊤).graph ↔ a • x = y :=
    (mem_graph_iff _).trans ⟨by rintro ⟨z, rfl, h⟩; exact h, fun h => ⟨⟨x, trivial⟩, rfl, h⟩⟩
  refine metricChange_comm (dense_univ : Dense ((⊤ : Submodule 𝕜 H) : Set H)) ?_ U U
    (fun x y => ?_) (fun v => (_root_.map_smul U _ _).symm) u
  · have h1 : _root_.IsClosed {p : H × H | a • p.1 = p.2} := isClosed_eq (by fun_prop) (by fun_prop)
    rwa [show {p : H × H | a • p.1 = p.2} = ((a • LinearMap.id : H →ₗ[𝕜] H).toPMap ⊤).graph from
      Set.ext fun p => (hg p.1 p.2).symm] at h1
  · rw [hg, hg, ← _root_.map_smul, U.injective.eq_iff]

end LinearPMap
