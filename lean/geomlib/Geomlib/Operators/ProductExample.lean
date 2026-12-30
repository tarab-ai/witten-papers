/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.EffectiveOperator
import Geomlib.Operators.HarmonicExample

/-!
# Example: the harmonic oscillator in the plane

Let `e₁`, `e₂` be orthonormal vectors of a Hilbert space `F`. We apply the results on effective
operators to `D u = (∂₁ u + x u) e₁ + (∂₂ u + y u) e₂` on `L²(ℝ × ℝ)`. The ground states in the
second variable are the multiples of the function `exp (-y² / 2)`, and the effective operator in the
first variable is `d/dx + x`. So the kernel of `D` has the dimension `1`.

## Main statements

* `FirstOrder.finrank_ker_planeOscillator`.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace FirstOrder

/-- The operator `u ↦ (u' + x u) e` on the line. -/
noncomputable def oscillatorTo (𝕜 : Type*) {F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (e : F) : FirstOrder 𝕜 ℝ 𝕜 F :=
  (oscillator 𝕜 1).postcomp (ContinuousLinearMap.toSpanSingleton 𝕜 e)

variable {e e₁ e₂ : F}

theorem symbolAt_oscillatorTo (ξ : ℝ →L[ℝ] ℝ) (a : 𝕜) :
    (oscillatorTo 𝕜 e).symbolAt ξ a = (oscillator 𝕜 1).symbolAt ξ a • e := rfl

theorem oscillatorTo_potential (x : ℝ) (a : 𝕜) :
    (oscillatorTo 𝕜 e).potential x a = (oscillator 𝕜 1).potential x a • e := rfl

theorem oscillatorTo_apply (φ : ℝ → 𝕜) (x : ℝ) :
    (oscillatorTo 𝕜 e).apply φ x = (oscillator 𝕜 1).apply φ x • e := by
  rw [apply_apply, apply_apply, add_smul]
  rfl

theorem isLocallyBounded_oscillatorTo : (oscillatorTo 𝕜 e).IsLocallyBounded volume :=
  (isLocallyBounded_oscillator (𝕜 := 𝕜) 1).of_potential_eq
    (ContinuousLinearMap.compL 𝕜 𝕜 𝕜 F (ContinuousLinearMap.toSpanSingleton 𝕜 e)) fun _ => rfl

theorem intertwines_oscillatorTo : (oscillator 𝕜 1).Intertwines (oscillatorTo 𝕜 e)
    (ContinuousLinearMap.id 𝕜 𝕜) (ContinuousLinearMap.toSpanSingleton 𝕜 e) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem oscillatorTo_intertwines (he : ‖e‖ = 1) : (oscillatorTo 𝕜 e).Intertwines (oscillator 𝕜 1)
    (ContinuousLinearMap.id 𝕜 𝕜) (innerSL 𝕜 e) := by
  have h1 (a : 𝕜) : innerSL 𝕜 e (a • e) = a := by
    rw [map_smul, innerSL_apply_apply, inner_self_eq_norm_sq_to_K, he]
    simp
  exact ⟨fun _ _ => (h1 _).symm, fun _ _ => (h1 _).symm⟩

theorem isOrthogonal_oscillatorTo (h : ⟪e₁, e₂⟫_𝕜 = 0) :
    IsOrthogonal ((oscillatorTo 𝕜 e₁).liftFst ℝ) ((oscillatorTo 𝕜 e₂).liftSnd ℝ)
      ((volume : Measure ℝ).prod volume) := by
  refine IsOrthogonal.of_inner_eq_zero isLocallyBounded_oscillatorTo.liftFst
    isLocallyBounded_oscillatorTo.liftSnd fun φ hφ p => ?_
  rw [liftFst_apply (hφ.of_le (by simp)), liftSnd_apply (hφ.of_le (by simp)), oscillatorTo_apply,
    oscillatorTo_apply, inner_smul_left, inner_smul_right, h, mul_zero, mul_zero]

variable [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [CompleteSpace F]

private theorem id_compLpL (u : Lp 𝕜 2 (volume : Measure ℝ)) :
    (ContinuousLinearMap.id 𝕜 𝕜).compLpL 2 volume u = u :=
  Lp.ext ((ContinuousLinearMap.id 𝕜 𝕜).coeFn_compLpL u)

theorem ker_oscillatorTo (he : ‖e‖ = 1) : ((oscillatorTo 𝕜 e).closedOp volume).ker =
    ((oscillator 𝕜 1).closedOp volume).ker := by
  refine le_antisymm (fun u hu => ?_) fun u hu => ?_
  · rw [← id_compLpL u]
    exact (oscillatorTo_intertwines he).compLpL_mem_ker isLocallyBounded_oscillatorTo
      (isLocallyBounded_oscillator 1) hu
  · rw [← id_compLpL u]
    exact intertwines_oscillatorTo.compLpL_mem_ker (isLocallyBounded_oscillator 1)
      isLocallyBounded_oscillatorTo hu

theorem sqrt_two_mul_norm_le_oscillatorTo (he : ‖e‖ = 1)
    (v : ((oscillatorTo 𝕜 e).closedOp volume).domain)
    (hv : (v : Lp 𝕜 2 (volume : Measure ℝ)) ∈ ((oscillatorTo 𝕜 e).closedOp volume).kerᗮ) :
    √2 * ‖(v : Lp 𝕜 2 (volume : Measure ℝ))‖ ≤ ‖(oscillatorTo 𝕜 e).closedOp volume v‖ := by
  have h1 := (oscillatorTo_intertwines he).mem_graph_closedOp (μ := volume)
    isLocallyBounded_oscillatorTo (isLocallyBounded_oscillator 1) (LinearPMap.mem_graph _ v)
  rw [id_compLpL] at h1
  obtain ⟨z, h2, h3⟩ := (LinearPMap.mem_graph_iff _).1 h1
  have h4 := sqrt_two_mul_norm_le_oscillator z (by rw [h2, ← ker_oscillatorTo he]; exact hv)
  rw [h2, h3] at h4
  exact h4.trans (Lp.norm_compLpL_innerSL_le he _)

/-- The adjoint of `u ↦ (u' + x u) e₂` vanishes on `g ⊗ e₁`. -/
theorem tensorRight_mem_ker (h : ⟪e₁, e₂⟫_𝕜 = 0) {g : Lp 𝕜 2 (volume : Measure ℝ)}
    (hg : g ∈ ((oscillator 𝕜 1).closedOp volume).ker) :
    Lp.tensorRight 𝕜 volume e₁ g ∈ ((oscillatorTo 𝕜 e₂).formalAdjoint.closedOp volume).ker := by
  have h1 (L : 𝕜 →L[𝕜] 𝕜) (a : 𝕜) :
      (ContinuousLinearMap.toSpanSingleton 𝕜 e₂ ∘L L).adjoint (a • e₁) = 0 := by
    refine ext_inner_right 𝕜 fun c => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, inner_smul_left]
    change _ * ⟪e₁, L c • e₂⟫_𝕜 = 0
    rw [inner_smul_right, h, mul_zero, mul_zero]
  have h2 : (oscillator 𝕜 1).Intertwines (oscillatorTo 𝕜 e₂).formalAdjoint
      (ContinuousLinearMap.toSpanSingleton 𝕜 e₁) 0 := by
    refine ⟨fun ξ v => ?_, fun x v => ?_⟩
    · rw [symbolAt_formalAdjoint, neg_apply]
      exact neg_eq_zero.2 (h1 ((oscillator 𝕜 1).symbolAt ξ) v)
    · exact h1 ((oscillator 𝕜 1).potential x) v
  exact h2.compLpL_mem_ker (isLocallyBounded_oscillator 1)
    isLocallyBounded_oscillatorTo.formalAdjoint hg

private theorem inner_smul_unit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {v : H}
    (hv : ‖v‖ = 1) (a : 𝕜) :
    innerSL 𝕜 v (ContinuousLinearMap.toSpanSingleton 𝕜 v a) = a := by
  change ⟪v, a • v⟫_𝕜 = a
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
  simp

/-- **The oscillator in the plane**: the kernel of `u ↦ (∂₁ u + x u) e₁ + (∂₂ u + y u) e₂` in
`L²(ℝ × ℝ)` has the dimension `1`. -/
theorem finrank_ker_planeOscillator (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : ⟪e₁, e₂⟫_𝕜 = 0) :
    Module.finrank 𝕜 (((oscillatorTo 𝕜 e₁).liftFst ℝ + (oscillatorTo 𝕜 e₂).liftSnd ℝ).closedOp
      ((volume : Measure ℝ).prod volume)).ker = 1 := by
  -- a unit vector `g` in the kernel of the oscillator
  obtain ⟨g, hg, hgk⟩ : ∃ g : Lp 𝕜 2 (volume : Measure ℝ), ‖g‖ = 1 ∧
      ((oscillatorTo 𝕜 e₂).closedOp volume).ker = 𝕜 ∙ g := by
    rw [ker_oscillatorTo h₂]
    obtain ⟨g₀, h3, h4⟩ := finrank_eq_one_iff'.1 (finrank_ker_oscillator (𝕜 := 𝕜))
    have h5 : ((‖(g₀ : Lp 𝕜 2 (volume : Measure ℝ))‖ : ℝ) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h6 => h3 (Subtype.ext h6))
    refine ⟨((‖(g₀ : Lp 𝕜 2 (volume : Measure ℝ))‖ : ℝ) : 𝕜)⁻¹ • g₀.1, ?_, ?_⟩
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 fun h6 => h3 (Subtype.ext h6))]
    · rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero h5))]
      refine le_antisymm (fun u hu => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 g₀.2)
      obtain ⟨c, hc⟩ := h4 ⟨u, hu⟩
      exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
  set S : Lp 𝕜 2 (volume : Measure ℝ) →L[𝕜] Lp F 2 volume := Lp.tensorRight 𝕜 volume e₁
  set M : Submodule 𝕜 (Lp 𝕜 2 (volume : Measure ℝ)) := 𝕜 ∙ g
  set N : Submodule 𝕜 (Lp F 2 (volume : Measure ℝ)) := 𝕜 ∙ S g
  have hSg : ‖S g‖ = 1 := by rw [Lp.norm_tensorRight, hg, h₁, one_mul]
  have : CompleteSpace M := FiniteDimensional.completeSpace 𝕜 M
  have : CompleteSpace N := FiniteDimensional.completeSpace 𝕜 N
  have hN : N ≤ ((oscillatorTo 𝕜 e₂).formalAdjoint.closedOp volume).ker := by
    rw [Submodule.span_singleton_le_iff_mem]
    refine tensorRight_mem_ker h ?_
    rw [← ker_oscillatorTo h₂, hgk]
    exact Submodule.mem_span_singleton_self g
  -- the symbols and potentials in `L²`
  have s1 (ξ : ℝ →L[ℝ] ℝ) : ((oscillatorTo 𝕜 e₁).mapL2 volume).symbolAt ξ =
      ((1 * ξ 1 : ℝ) : 𝕜) • S := by
    have h3 : (oscillatorTo 𝕜 e₁).symbolAt ξ =
        ((1 * ξ 1 : ℝ) : 𝕜) • ContinuousLinearMap.toSpanSingleton 𝕜 e₁ := by
      refine ContinuousLinearMap.ext fun a => ?_
      rw [symbolAt_oscillatorTo, symbolAt_oscillator]
      exact mul_smul (((1 * ξ 1 : ℝ) : 𝕜)) a e₁
    rw [symbolAt_mapL2, h3, ContinuousLinearMap.smul_compLpL]
    rfl
  have s2 (x : ℝ) : ((oscillatorTo 𝕜 e₁).mapL2 volume).potential x = (x : 𝕜) • S := by
    have h3 : (oscillatorTo 𝕜 e₁).potential x =
        (x : 𝕜) • ContinuousLinearMap.toSpanSingleton 𝕜 e₁ :=
      ContinuousLinearMap.ext fun a => mul_smul (x : 𝕜) a e₁
    rw [mapL2_potential, h3, ContinuousLinearMap.smul_compLpL]
    rfl
  have s3 {c : 𝕜} : ∀ v ∈ M, (c • S) v ∈ N := fun v hv => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [smul_apply, map_smul]
    exact N.smul_mem _ (N.smul_mem _ (Submodule.mem_span_singleton_self _))
  let S' : Lp 𝕜 2 (volume : Measure ℝ) →ₗᵢ[𝕜] Lp F 2 volume :=
    ⟨S.toLinearMap, fun f => by
      change ‖S f‖ = ‖f‖
      rw [Lp.norm_tensorRight, h₁, mul_one]⟩
  have s4 {c : 𝕜} : ∀ v ∈ Mᗮ, (c • S) v ∈ Nᗮ := fun v hv => by
    refine (Submodule.mem_orthogonal_singleton_iff_inner_right).2 ?_
    have h3 : ⟪S g, S v⟫_𝕜 = ⟪g, v⟫_𝕜 := S'.inner_map_map g v
    rw [smul_apply, inner_smul_right, h3,
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv, mul_zero]
  have hr : ((oscillatorTo 𝕜 e₁).mapL2 volume).ReducedBy M N :=
    ⟨fun ξ => s1 ξ ▸ s3, fun ξ => s1 ξ ▸ s4, fun x => s2 x ▸ s3, fun x => s2 x ▸ s4⟩
  rw [finrank_ker_closedOp_add_eq isLocallyBounded_oscillatorTo isLocallyBounded_oscillatorTo
    (isOrthogonal_oscillatorTo h) hgk.symm hN hr (Real.sqrt_pos.2 two_pos)
      (hgk ▸ sqrt_two_mul_norm_le_oscillatorTo h₂)]
  -- the effective operator is the oscillator in the first variable
  let g' : M := ⟨g, Submodule.mem_span_singleton_self g⟩
  let n' : N := ⟨S g, Submodule.mem_span_singleton_self _⟩
  have i1 : (oscillator 𝕜 1).Intertwines (((oscillatorTo 𝕜 e₁).mapL2 volume).compress M N)
      (ContinuousLinearMap.toSpanSingleton 𝕜 g') (ContinuousLinearMap.toSpanSingleton 𝕜 n') := by
    refine ⟨fun ξ a => Subtype.ext ?_, fun x a => Subtype.ext ?_⟩
    · rw [symbolAt_compress, symbolAt_oscillator, s1]
      refine (Submodule.starProjection_eq_self_iff.2 (s3 _ (Submodule.coe_mem _))).trans ?_
      change ((1 * ξ 1 : ℝ) : 𝕜) • S (a • g) = (((1 * ξ 1 : ℝ) : 𝕜) * a) • S g
      rw [map_smul, mul_smul]
    · rw [compress_potential, s2]
      refine (Submodule.starProjection_eq_self_iff.2 (s3 _ (Submodule.coe_mem _))).trans ?_
      change (x : 𝕜) • S (a • g) = ((x : 𝕜) * a) • S g
      rw [map_smul, mul_smul]
  have i3 (v : M) : ContinuousLinearMap.toSpanSingleton 𝕜 g' (innerSL 𝕜 g' v) = v := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 v.2
    obtain rfl : ContinuousLinearMap.toSpanSingleton 𝕜 g' a = v := Subtype.ext ha
    rw [inner_smul_unit (v := g') hg]
  rw [← i1.finrank_ker_eq (i1.symm i3 (inner_smul_unit (v := n') hSg)) i3
    (inner_smul_unit (v := g') hg) (isLocallyBounded_oscillator 1)
    ((isLocallyBounded_oscillatorTo.mapL2 volume).compress M N)]
  exact finrank_ker_oscillator

end FirstOrder
