/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.DiracType

/-!
# The gradient as an operator of first order

For an orthonormal basis `b` of `E` the gradient `u ↦ (∂ᵢ u)ᵢ` is an operator of first order with
values in the Hilbert space `PiLp 2 (fun _ : ι => F)`. It is of Dirac type with the constant `1`,
and the domain of its closure in `L²` is the Sobolev space `H¹`, in the sense of functions
(`MemH1`). So the results on closed operators and the results on Sobolev functions speak about the
same objects.

## Main statements

* `FirstOrder.isDiracType_grad`.
* `FirstOrder.mem_graph_closedOp_grad_iff`, `FirstOrder.mem_domain_closedOp_grad_iff`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace
open ContinuousLinearMap (adjoint)

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [Fintype ι] (b : OrthonormalBasis ι ℝ E)

namespace FirstOrder

variable (𝕜 F) in
/-- The gradient `u ↦ (∂ᵢ u)ᵢ` with respect to an orthonormal basis. -/
noncomputable def grad : FirstOrder 𝕜 E F (PiLp 2 fun _ : ι => F) where
  symbol := ((PiLp.continuousLinearEquiv 2 𝕜 fun _ : ι => F).symm : (ι → F) →L[𝕜] _) ∘L
    ContinuousLinearMap.pi fun i => evalAt 𝕜 E F (b i)
  potential _ := 0

@[simp]
theorem grad_symbol_apply (T : E →L[ℝ] F) (i : ι) : (grad 𝕜 F b).symbol T i = T (b i) := rfl

@[simp]
theorem grad_potential (x : E) : (grad 𝕜 F b).potential x = 0 := rfl

theorem norm_sq_grad_symbol (T : E →L[ℝ] F) :
    ‖(grad 𝕜 F b).symbol T‖ ^ 2 = ∑ i, ‖T (b i)‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _

/-- The operator norm of the derivative is at most the norm of the gradient. -/
theorem norm_le_norm_grad_symbol (T : E →L[ℝ] F) : ‖T‖ ≤ ‖(grad 𝕜 F b).symbol T‖ :=
  le_of_sq_le_sq ((norm_sq_le_sum_norm_sq b T).trans_eq (norm_sq_grad_symbol b T).symm)
    (norm_nonneg _)

theorem isLocallyBounded_grad [MeasurableSpace E] (μ : Measure E) :
    (grad 𝕜 F b).IsLocallyBounded μ :=
  ⟨aestronglyMeasurable_const, fun _ _ => ⟨0, fun _ _ => by simp⟩⟩

variable [CompleteSpace F]

theorem isDiracType_grad : (grad 𝕜 F b).IsDiracType 1 := by
  have h1 (v w : E) (a c : F) : ⟪(grad 𝕜 F b).symbolVec v a, (grad 𝕜 F b).symbolVec w c⟫_𝕜 =
      ((⟪v, w⟫_ℝ : ℝ) : 𝕜) * ⟪a, c⟫_𝕜 := by
    have h2 (v : E) (a : F) (i : ι) :
        (grad 𝕜 F b).symbolVec v a i = ((⟪v, b i⟫_ℝ : ℝ) : 𝕜) • a :=
      RCLike.real_smul_eq_coe_smul (K := 𝕜) _ a
    rw [PiLp.inner_apply, ← b.sum_inner_mul_inner v w, RCLike.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2, h2, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, real_inner_comm w,
      RCLike.ofReal_mul, mul_assoc]
  refine ⟨one_pos, fun v w => ContinuousLinearMap.ext fun c => ext_inner_left 𝕜 fun a => ?_⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.id_apply, inner_smul_right, h1]
  rw [real_inner_comm v w, mul_one, ← add_mul, ← RCLike.ofReal_add, two_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **The gradient in `L²` and the space `H¹`.** The closed operator `grad` maps `u` to `w` if and
only if `u` has a weak derivative `u'` in `L²` and `w` is the class of `(u' bᵢ)ᵢ`. -/
theorem mem_graph_closedOp_grad_iff {u : Lp F 2 μ} {w : Lp (PiLp 2 fun _ : ι => F) 2 μ} :
    (u, w) ∈ ((grad 𝕜 F b).closedOp μ).graph ↔
      ∃ u', MemH1 u u' μ ∧ w =ᵐ[μ] fun x => (grad 𝕜 F b).symbol (u' x) := by
  have hD := isLocallyBounded_grad (𝕜 := 𝕜) (F := F) b μ
  have h0 (u : E → F) (u' : E → E →L[ℝ] F) :
      (grad 𝕜 F b).applyWith u u' = fun x => (grad 𝕜 F b).symbol (u' x) := by
    funext x
    simp [applyWith]
  constructor
  · intro h
    obtain ⟨u', h1, h2, -⟩ :=
      (isDiracType_grad (𝕜 := 𝕜) (F := F) b).isElliptic.exists_hasWeakFDeriv hD h
    rw [h0] at h2
    refine ⟨u', ⟨h1, Lp.memLp u, (Lp.memLp w).of_le ?_ ?_⟩, h2⟩
    · exact (locallyIntegrableOn_univ.1 h1.locallyIntegrableOn_deriv).aestronglyMeasurable
    · exact h2.mono fun x hx => hx ▸ norm_le_norm_grad_symbol b (u' x)
  · rintro ⟨u', h1, h2⟩
    refine mem_graph_closedOp_of_hasWeakFDeriv hD h1.hasWeakFDeriv (EventuallyEq.refl _ _) ?_
    rwa [h0]

theorem mem_domain_closedOp_grad_iff {u : Lp F 2 μ} :
    u ∈ ((grad 𝕜 F b).closedOp μ).domain ↔ ∃ u', MemH1 u u' μ := by
  constructor
  · intro hu
    obtain ⟨u', h1, -⟩ := (mem_graph_closedOp_grad_iff b).1
      (((grad 𝕜 F b).closedOp μ).mem_graph ⟨u, hu⟩)
    exact ⟨u', h1⟩
  · rintro ⟨u', h1⟩
    have h2 : MemLp (fun x => (grad 𝕜 F b).symbol (u' x)) 2 μ :=
      (grad 𝕜 F b).symbol.comp_memLp' h1.memLp_deriv
    exact LinearPMap.mem_domain_of_mem_graph
      ((mem_graph_closedOp_grad_iff b).2 ⟨u', h1, h2.coeFn_toLp⟩)

end FirstOrder
