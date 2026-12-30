/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.AdjointCompSelf
import Geomlib.Operators.FirstOrder
import Geomlib.Operators.MultiplicationLp
import Geomlib.Operators.WeakLimit

/-!
# Operators of first order in `L²`: weak and strong extension

Let `D` be a differential operator of first order with constant symbol and a potential which is
bounded on compact sets, on a finite-dimensional real vector space `E` with a Haar measure `μ`. The
operator `D.testOp μ` acts in `L²` on smooth functions with compact support.

* The *strong* extension `D.closedOp μ` is the closure of `D.testOp μ`.
* The *weak* extension `D.maxOp μ` is the adjoint of `D.formalAdjoint.testOp μ`: a pair `(u, w)`
  belongs to its graph if `∫ ⟪w, ψ⟫ = ∫ ⟪u, D.formalAdjoint ψ⟫` for all test functions `ψ`.

## Main statements

* `FirstOrder.closedOp_eq_maxOp`: the two extensions agree. No condition on the growth of the
  potential is needed, and `D` need not be elliptic.
* `FirstOrder.mem_graph_closedOp_iff`, `FirstOrder.mem_graph_closedOp_of_hasWeakFDeriv`: a function
  with a weak derivative belongs to the domain if `u` and `D u` are square integrable.
* `FirstOrder.adjoint_closedOp`: the adjoint is the operator of the formal adjoint.
* `FirstOrder.isEssentiallySelfAdjoint_testOp`: a formally self-adjoint operator is essentially
  self-adjoint on test functions.

## References

* K. O. Friedrichs, *The identity of weak and strong extensions of differential operators*, Trans.
  Amer. Math. Soc. 55 (1944), 132–151.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace
open ContinuousLinearMap (adjoint)

variable {𝕜 E F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [MeasurableSpace E]

namespace FirstOrder

/-! ### The operator on test functions -/

section testOp

variable (D : FirstOrder 𝕜 E F F') (μ : Measure E)

/-- The pairs of classes `(φ, D φ)` in `L²`, for smooth functions `φ` with compact support. -/
def testGraph : Submodule 𝕜 (Lp F 2 μ × Lp F' 2 μ) where
  carrier := {p | ∃ φ : E → F, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ p.1 =ᵐ[μ] φ ∧
    p.2 =ᵐ[μ] D.apply φ}
  add_mem' := by
    rintro p q ⟨φ, hφ, hφc, h1, h2⟩ ⟨ψ, hψ, hψc, h3, h4⟩
    refine ⟨φ + ψ, hφ.add hψ, hφc.add hψc, (Lp.coeFn_add _ _).trans (h1.add h3),
      (Lp.coeFn_add _ _).trans ((h2.add h4).trans ?_)⟩
    rw [D.apply_add (hφ.differentiable (by simp)) (hψ.differentiable (by simp))]
  zero_mem' := ⟨0, contDiff_const, HasCompactSupport.zero, Lp.coeFn_zero _ _ _, by
    rw [apply_zero]
    exact Lp.coeFn_zero _ _ _⟩
  smul_mem' := by
    rintro c p ⟨φ, hφ, hφc, h1, h2⟩
    refine ⟨c • φ, hφ.const_smul c, hφc.smul_left (f := fun _ => c),
      (Lp.coeFn_smul _ _).trans (h1.const_smul c),
      (Lp.coeFn_smul _ _).trans ((h2.const_smul c).trans ?_)⟩
    rw [D.apply_smul (hφ.differentiable (by simp))]

/-- The operator `D` in `L²` on smooth functions with compact support. -/
noncomputable def testOp : Lp F 2 μ →ₗ.[𝕜] Lp F' 2 μ := (D.testGraph μ).toLinearPMap

/-- **The strong extension**: the closure of `D` on smooth functions with compact support. By
`FirstOrder.closedOp_eq_maxOp` it is also the weak extension. -/
noncomputable def closedOp : Lp F 2 μ →ₗ.[𝕜] Lp F' 2 μ := (D.testOp μ).closure

variable {D μ}

theorem mem_testGraph_iff {p : Lp F 2 μ × Lp F' 2 μ} : p ∈ D.testGraph μ ↔
    ∃ φ : E → F, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ p.1 =ᵐ[μ] φ ∧ p.2 =ᵐ[μ] D.apply φ :=
  Iff.rfl

/-- The class of a test function determines the function. -/
theorem graph_testOp [μ.IsOpenPosMeasure] :
    (D.testOp μ).graph = D.testGraph μ := by
  refine Submodule.toLinearPMap_graph_eq _ ?_
  rintro ⟨u, w⟩ ⟨φ, hφ, -, h1, h2⟩ (rfl : u = 0)
  have h3 : φ = 0 := (hφ.continuous.ae_eq_iff_eq μ continuous_const).1
    (h1.symm.trans (Lp.coeFn_zero _ _ _))
  rw [h3, apply_zero] at h2
  exact Lp.ext (h2.trans (Lp.coeFn_zero _ _ _).symm)

theorem mem_graph_testOp_iff [μ.IsOpenPosMeasure] {u : Lp F 2 μ} {w : Lp F' 2 μ} :
    (u, w) ∈ (D.testOp μ).graph ↔
      ∃ φ : E → F, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ u =ᵐ[μ] φ ∧ w =ᵐ[μ] D.apply φ := by
  rw [graph_testOp]
  rfl

/-- Smooth functions with compact support are dense in `L²`. -/
theorem IsLocallyBounded.dense_domain_testOp [BorelSpace E] [FiniteDimensional ℝ E]
    [CompleteSpace F] [μ.IsAddHaarMeasure] (hD : D.IsLocallyBounded μ) :
    Dense ((D.testOp μ).domain : Set (Lp F 2 μ)) := by
  have := FiniteDimensional.proper_real E
  refine Metric.dense_iff.2 fun u r hr => ?_
  obtain ⟨φ, hφ, hφc, h⟩ := (Lp.memLp u).exists_contDiff_hasCompactSupport_eLpNorm_sub_le
    one_le_two ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.2 (half_pos hr)).ne'
  have h1 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφc
  have h2 := hD.memLp_apply (hφ.of_le (by simp)) hφc 2
  refine ⟨h1.toLp φ, ?_, Submodule.mem_map.2 ⟨(h1.toLp φ, h2.toLp _),
    ⟨φ, hφ, hφc, h1.coeFn_toLp, h2.coeFn_toLp⟩, rfl⟩⟩
  rw [mem_ball, Lp.dist_def]
  refine ENNReal.toReal_lt_of_lt_ofReal (lt_of_eq_of_lt (eLpNorm_congr_ae ?_)
    (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 (half_lt_self hr))))
  filter_upwards [h1.coeFn_toLp] with x hx
  simp [hx]

end testOp

/-! ### The weak extension -/

section maxOp

variable [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional ℝ E] [CompleteSpace F]
  [CompleteSpace F'] (D : FirstOrder 𝕜 E F F') (μ : Measure E)

/-- **The weak extension**: the adjoint of the formal adjoint on test functions. -/
noncomputable def maxOp : Lp F 2 μ →ₗ.[𝕜] Lp F' 2 μ := (D.formalAdjoint.testOp μ).adjoint

variable {D μ} [BorelSpace E] [μ.IsAddHaarMeasure]

/-- The graph of the weak extension: `D u = w` in the sense of distributions. -/
theorem mem_graph_maxOp_iff (hD : D.IsLocallyBounded μ) {u : Lp F 2 μ} {w : Lp F' 2 μ} :
    (u, w) ∈ (D.maxOp μ).graph ↔ ∀ ψ : E → F', ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, ⟪ψ x, w x⟫_𝕜 ∂μ = ∫ x, ⟪D.formalAdjoint.apply ψ x, u x⟫_𝕜 ∂μ := by
  rw [maxOp, LinearPMap.adjoint_graph_eq_graph_adjoint hD.formalAdjoint.dense_domain_testOp,
    Submodule.mem_adjoint_iff]
  constructor
  · intro h ψ hψ hψc
    have h1 : MemLp ψ 2 μ := hψ.continuous.memLp_of_hasCompactSupport hψc
    have h2 := hD.formalAdjoint.memLp_apply (hψ.of_le (by simp)) hψc 2
    have h3 := h (h1.toLp ψ) (h2.toLp _)
      (mem_graph_testOp_iff.2 ⟨ψ, hψ, hψc, h1.coeFn_toLp, h2.coeFn_toLp⟩)
    rw [sub_eq_zero, L2.inner_def, L2.inner_def] at h3
    rw [← integral_congr_ae (h1.coeFn_toLp.mono fun x hx => congrArg (⟪·, w x⟫_𝕜) hx),
      ← integral_congr_ae (h2.coeFn_toLp.mono fun x hx => congrArg (⟪·, u x⟫_𝕜) hx)]
    exact h3.symm
  · intro h a b hab
    obtain ⟨ψ, hψ, hψc, h1, h2⟩ := mem_graph_testOp_iff.1 hab
    rw [sub_eq_zero, L2.inner_def, L2.inner_def,
      integral_congr_ae (h1.mono fun x hx => congrArg (⟪·, w x⟫_𝕜) hx),
      integral_congr_ae (h2.mono fun x hx => congrArg (⟪·, u x⟫_𝕜) hx)]
    exact (h ψ hψ hψc).symm

theorem isClosed_maxOp (hD : D.IsLocallyBounded μ) : (D.maxOp μ).IsClosed :=
  LinearPMap.adjoint_isClosed hD.formalAdjoint.dense_domain_testOp

/-- A function `u` with weak derivative `u'` belongs to the domain of the weak extension if `u` and
`D u` are square integrable. -/
theorem mem_graph_maxOp_of_hasWeakFDeriv (hD : D.IsLocallyBounded μ) {u : Lp F 2 μ}
    {w : Lp F' 2 μ} {v : E → F} {v' : E → E →L[ℝ] F} (h : HasWeakFDeriv univ v v' μ)
    (hu : u =ᵐ[μ] v) (hw : w =ᵐ[μ] D.applyWith v v') : (u, w) ∈ (D.maxOp μ).graph := by
  refine (mem_graph_maxOp_iff hD).2 fun ψ hψ hψc => ?_
  rw [integral_congr_ae (hw.mono fun x hx => congrArg (⟪ψ x, ·⟫_𝕜) hx),
    integral_congr_ae (hu.mono fun x hx => congrArg (⟪D.formalAdjoint.apply ψ x, ·⟫_𝕜) hx)]
  exact integral_inner_applyWith_right hD h (hψ.of_le (by simp)) hψc (subset_univ _)

theorem testOp_le_maxOp (hD : D.IsLocallyBounded μ) : D.testOp μ ≤ D.maxOp μ := by
  rw [← LinearPMap.le_graph_iff]
  rintro ⟨u, w⟩ h
  obtain ⟨φ, hφ, -, h1, h2⟩ := mem_graph_testOp_iff.1 h
  exact mem_graph_maxOp_of_hasWeakFDeriv hD (HasWeakFDeriv.of_contDiff (hφ.of_le (by simp))) h1 h2

theorem isClosable_testOp (hD : D.IsLocallyBounded μ) : (D.testOp μ).IsClosable :=
  (isClosed_maxOp hD).isClosable.leIsClosable (testOp_le_maxOp hD)

theorem isClosed_closedOp (hD : D.IsLocallyBounded μ) : (D.closedOp μ).IsClosed :=
  (isClosable_testOp hD).closure_isClosed

/-- **Cut-off** for the weak extension: if `D u = w`, then `D (χ u) = χ w + σ(dχ) u`. -/
theorem smul_mem_graph_maxOp (hD : D.IsLocallyBounded μ) {u u₁ : Lp F 2 μ} {w w₁ : Lp F' 2 μ}
    (h : (u, w) ∈ (D.maxOp μ).graph) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hu : u₁ =ᵐ[μ] fun x => χ x • u x)
    (hw : w₁ =ᵐ[μ] fun x => χ x • w x + D.symbolAt (fderiv ℝ χ x) (u x)) :
    (u₁, w₁) ∈ (D.maxOp μ).graph := by

  rw [mem_graph_maxOp_iff hD] at h ⊢
  intro ψ hψ hψc
  have h1 := h (fun x => χ x • ψ x) (hχ.smul hψ) hψc.smul_left
  have hψ2 : MemLp ψ 2 μ := hψ.continuous.memLp_of_hasCompactSupport hψc
  have hχψ : MemLp (fun x => χ x • ψ x) 2 μ :=
    (hχ.continuous.smul hψ.continuous).memLp_of_hasCompactSupport hψc.smul_left
  have hsψ : MemLp (fun x => D.formalAdjoint.symbolAt (fderiv ℝ χ x) (ψ x)) 2 μ :=
    ((hχ.continuous_fderiv (by simp)).symbolAt _ hψ.continuous).memLp_of_hasCompactSupport
      (hψc.mono fun x hx h0 => hx (by simp [h0]))
  have i1 := MemLp.integrable_inner 𝕜 hχψ (Lp.memLp w)
  have i2 : Integrable (fun x => ⟪D.formalAdjoint.apply (fun x => χ x • ψ x) x, u x⟫_𝕜) μ :=
    MemLp.integrable_inner 𝕜 (hD.formalAdjoint.memLp_apply ((hχ.smul hψ).of_le (by simp))
      hψc.smul_left 2) (Lp.memLp u)
  have i3 := MemLp.integrable_inner 𝕜 hsψ (Lp.memLp u)
  have e1 : (fun x => ⟪ψ x, w₁ x⟫_𝕜) =ᵐ[μ] fun x => ⟪χ x • ψ x, w x⟫_𝕜 -
      ⟪D.formalAdjoint.symbolAt (fderiv ℝ χ x) (ψ x), u x⟫_𝕜 := by
    filter_upwards [hw] with x hx
    rw [hx, inner_add_right, symbolAt_formalAdjoint, neg_apply, inner_neg_left, sub_neg_eq_add,
      ContinuousLinearMap.adjoint_inner_left, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  have e2 : (fun x => ⟪D.formalAdjoint.apply ψ x, u₁ x⟫_𝕜) =ᵐ[μ] fun x =>
      ⟪D.formalAdjoint.apply (fun x => χ x • ψ x) x, u x⟫_𝕜 -
        ⟪D.formalAdjoint.symbolAt (fderiv ℝ χ x) (ψ x), u x⟫_𝕜 := by
    filter_upwards [hu] with x hx
    rw [hx, D.formalAdjoint.apply_fun_smul (hχ.differentiable (by simp) x)
      (hψ.differentiable (by simp) x), inner_add_left, add_sub_cancel_right,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
      inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  rw [integral_congr_ae e1, integral_congr_ae e2, integral_sub i1 i3, integral_sub i2 i3, h1]

/-- If `D u = w` in the sense of distributions, then the symbol of the derivative of a mollification
of `u` is the mollification of `w - V u`. Here it is used that the symbol is constant. -/
theorem symbol_fderiv_mollify (hD : D.IsLocallyBounded μ) {u : E → F} {w : E → F'}
    (hu : LocallyIntegrable u μ) (hw : LocallyIntegrable w μ)
    (h : ∀ ψ : E → F', ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, ⟪ψ x, w x⟫_𝕜 ∂μ = ∫ x, ⟪D.formalAdjoint.apply ψ x, u x⟫_𝕜 ∂μ)
    (β : ContDiffBump (0 : E)) (x : E) :
    D.symbol (fderiv ℝ (β.mollify μ u) x) =
      β.mollify μ (fun y => w y - D.potential y (u y)) x := by
  have hu' := hu.locallyIntegrableOn univ
  have hw' := hw.locallyIntegrableOn univ
  have hV := hD.locallyIntegrableOn_potential isOpen_univ hu'
  have hβ : ContDiff ℝ ∞ (β.normed μ) := β.contDiff_normed
  -- the function `η y = β (x - y)`
  set η : E → ℝ := fun y => β.normed μ (x - y) with hηdef
  have hη : ContDiff ℝ ∞ η := hβ.comp (contDiff_const.sub contDiff_id)
  have hηc : HasCompactSupport η := by
    refine (isCompact_closedBall x β.rOut).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun y hy => ?_) isClosed_closedBall)
    have h1 : x - y ∈ Function.support (β.normed μ) := hy
    rw [β.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at h1
    exact h1.le
  have hdη (y : E) : fderiv ℝ (β.normed μ) (x - y) = -fderiv ℝ η y := by
    rw [hηdef, fderiv_comp_const_sub (hβ.differentiable (by simp)), neg_neg]
  have hdη' : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
  have hdc : HasCompactSupport (fderiv ℝ η) := hηc.fderiv ℝ
  -- the derivative of the mollification as an integral
  have i1 : Integrable (fun y => (fderiv ℝ η y).smulRight (u y)) μ :=
    hu'.integrable_bilin (StrongDual.smulRightL ℝ E F) hdη' hdc (subset_univ _)
  have e1 : D.symbol (fderiv ℝ (β.mollify μ u) x) =
      -∫ y, D.symbolAt (fderiv ℝ η y) (u y) ∂μ := by
    have h1 : fderiv ℝ (β.mollify μ u) x = -∫ y, (fderiv ℝ η y).smulRight (u y) ∂μ := by
      ext v
      rw [β.fderiv_mollify_apply hu, neg_apply, ContinuousLinearMap.integral_apply i1,
        ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hdη, neg_apply, neg_smul, ContinuousLinearMap.smulRight_apply]
    rw [h1, map_neg, ← D.symbol.integral_comp_comm i1]
    rfl
  have i2 : Integrable (fun y => D.symbolAt (fderiv ℝ η y) (u y)) μ := D.symbol.integrable_comp i1
  have i3 : Integrable (fun y => η y • (w y - D.potential y (u y))) μ :=
    (hw'.sub hV).integrable_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hη.continuous hηc
      (subset_univ _)
  refine ext_inner_left 𝕜 fun e => ?_
  have hψ : ContDiff ℝ ∞ fun y => η y • e := hη.smul contDiff_const
  have hψc : HasCompactSupport fun y => η y • e := hηc.smul_right
  have i4 : Integrable (fun y => ⟪η y • e, w y⟫_𝕜) μ :=
    hw'.integrable_bilin (innerBilin 𝕜 F') hψ.continuous hψc (subset_univ _)
  have i5 : Integrable (fun y => ⟪η y • e, D.potential y (u y)⟫_𝕜) μ :=
    hV.integrable_bilin (innerBilin 𝕜 F') hψ.continuous hψc (subset_univ _)
  have i6 : Integrable (fun y => ⟪D.formalAdjoint.symbolAt (fderiv ℝ η y) e, u y⟫_𝕜) μ :=
    hu'.integrable_bilin (innerBilin 𝕜 F) (hdη'.symbolAt _ continuous_const)
      (hdc.mono fun y hy h0 => hy (by simp [h0])) (subset_univ _)
  have e2 (y : E) : ⟪D.formalAdjoint.apply (fun y => η y • e) y, u y⟫_𝕜 =
      ⟪η y • e, D.potential y (u y)⟫_𝕜 + ⟪D.formalAdjoint.symbolAt (fderiv ℝ η y) e, u y⟫_𝕜 := by
    have h0 : D.formalAdjoint.apply (fun _ => e) y = adjoint (D.potential y) e := by
      simp [apply_apply]
    rw [D.formalAdjoint.apply_fun_smul (hη.differentiable (by simp) y)
      (differentiableAt_const e), inner_add_left, h0, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_left, inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left]
  have h1 := h _ hψ hψc
  simp only [e2] at h1
  rw [integral_add i5 i6] at h1
  rw [e1, inner_neg_right, ← integral_inner i2, ← integral_neg, β.mollify_apply',
    ← integral_inner i3]
  have e3 (y : E) : -⟪e, D.symbolAt (fderiv ℝ η y) (u y)⟫_𝕜 =
      ⟪D.formalAdjoint.symbolAt (fderiv ℝ η y) e, u y⟫_𝕜 := by
    rw [symbolAt_formalAdjoint, neg_apply, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  have e4 (y : E) : ⟪e, η y • (w y - D.potential y (u y))⟫_𝕜 =
      ⟪η y • e, w y⟫_𝕜 - ⟪η y • e, D.potential y (u y)⟫_𝕜 := by
    rw [← inner_sub_right, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  simp only [e3, e4]
  rw [integral_sub i4 i5, h1, add_sub_cancel_left]

/-- Friedrichs' lemma: if `D u = w` in the sense of distributions, `u` and `w` are square integrable
and `u` has compact support, then the mollifications of `u` converge to `u` in the graph norm.
Moreover the part of order one converges. -/
theorem exists_seq_tendsto_apply_of_hasCompactSupport (hD : D.IsLocallyBounded μ) {u : E → F}
    {w : E → F'} (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) (huc : HasCompactSupport u)
    (h : ∀ ψ : E → F', ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, ⟪ψ x, w x⟫_𝕜 ∂μ = ∫ x, ⟪D.formalAdjoint.apply ψ x, u x⟫_𝕜 ∂μ) :
    ∃ φ : ℕ → E → F, (∀ k, ContDiff ℝ ∞ (φ k)) ∧ (∀ k, HasCompactSupport (φ k)) ∧
      Tendsto (fun k => eLpNorm (φ k - u) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (D.apply (φ k) - w) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm ((fun x => D.symbol (fderiv ℝ (φ k) x)) -
        fun x => w x - D.potential x (u x)) 2 μ) atTop (𝓝 0) := by
  have := FiniteDimensional.proper_real E
  have hul := hu.locallyIntegrable one_le_two
  obtain ⟨β, hβ1, -, hβ⟩ := ContDiffBump.exists_seq (V := E) one_pos
  set K := cthickening 1 (tsupport u)
  have hK : IsCompact K := huc.isCompact.cthickening
  obtain ⟨C, hC⟩ := hD.exists_bound K hK
  have h0 (k : ℕ) (x : E) (hx : x ∉ K) : ((β k).mollify μ u - u) x = 0 := by
    have h1 : x ∉ tsupport ((β k).mollify μ u) := fun h1 =>
      hx (cthickening_mono (hβ1 k) _ ((β k).tsupport_mollify_subset u h1))
    have h2 : x ∉ tsupport u := fun h2 => hx (self_subset_cthickening _ h2)
    rw [Pi.sub_apply, image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
      sub_zero]
  have hVu : MemLp (fun x => D.potential x (u x)) 2 μ :=
    hD.memLp_potential huc.isCompact hu fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hg : MemLp (fun x => w x - D.potential x (u x)) 2 μ := hw.sub hVu
  have l1 := ContDiffBump.tendsto_eLpNorm_mollify_sub hβ one_le_two ENNReal.ofNat_ne_top hu
  have l2 := ContDiffBump.tendsto_eLpNorm_mollify_sub hβ one_le_two ENNReal.ofNat_ne_top hg
  have hm (k : ℕ) : MemLp ((β k).mollify μ u - u) 2 μ :=
    ((β k).memLp_mollify one_le_two ENNReal.ofNat_ne_top hu).sub hu
  refine ⟨fun k => (β k).mollify μ u, fun k => (β k).contDiff_mollify hul,
    fun k => (β k).hasCompactSupport_mollify huc, l1, ?_, l2.congr fun k => ?_⟩
  swap
  · congr 2
    exact (funext fun x => symbol_fderiv_mollify hD hul (hw.locallyIntegrable one_le_two) h (β k)
      x).symm
  have h3 (k : ℕ) : D.apply ((β k).mollify μ u) - w =
      ((β k).mollify μ (fun x => w x - D.potential x (u x)) - fun x => w x - D.potential x (u x)) +
        fun x => D.potential x (((β k).mollify μ u - u) x) := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, apply_apply, map_sub, symbol_fderiv_mollify hD hul
      (hw.locallyIntegrable one_le_two) h]
    abel
  have l3 := l2.add (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) l1
    (Or.inr ENNReal.ofReal_ne_top))
  rw [mul_zero, add_zero] at l3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l3 (fun _ => zero_le)
    fun k => ?_
  dsimp only
  rw [h3 k]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl
    (hD.eLpNorm_potential_le hC (hm k).aestronglyMeasurable (h0 k) 2))

/-- **The weak and the strong extension agree** (K. O. Friedrichs). -/
theorem closedOp_eq_maxOp (hD : D.IsLocallyBounded μ) : D.closedOp μ = D.maxOp μ := by
  have := FiniteDimensional.proper_real E
  have hcl := isClosable_testOp hD
  refine le_antisymm ?_ ?_
  · exact LinearPMap.closure_le (testOp_le_maxOp hD) (isClosed_maxOp hD)
  rw [← LinearPMap.le_graph_iff]
  rintro ⟨u, w⟩ huw
  have hclosed : IsClosed ((D.closedOp μ).graph : Set (Lp F 2 μ × Lp F' 2 μ)) :=
    isClosed_closedOp hD
  -- elements with compact support
  have key {u : Lp F 2 μ} {w : Lp F' 2 μ} (h : (u, w) ∈ (D.maxOp μ).graph) {v : E → F}
      (huv : u =ᵐ[μ] v) (hv : HasCompactSupport v) : (u, w) ∈ (D.closedOp μ).graph := by
    have hv2 : MemLp v 2 μ := (memLp_congr_ae huv).1 (Lp.memLp u)
    obtain ⟨φ, hφ, hφc, l1, l2, -⟩ := exists_seq_tendsto_apply_of_hasCompactSupport hD hv2
      (Lp.memLp w) hv fun ψ hψ hψc => ((mem_graph_maxOp_iff hD).1 h ψ hψ hψc).trans
        (integral_congr_ae (huv.mono fun x hx => congrArg (⟪D.formalAdjoint.apply ψ x, ·⟫_𝕜) hx))
    have h1 (k : ℕ) : MemLp (φ k) 2 μ := (hφ k).continuous.memLp_of_hasCompactSupport (hφc k)
    have h2 (k : ℕ) := hD.memLp_apply ((hφ k).of_le (by simp)) (hφc k) 2
    have h3 : Tendsto (fun k => (h1 k).toLp (φ k)) atTop (𝓝 u) :=
      (Lp.tendsto_toLp_iff h1).2 <| l1.congr fun k =>
        eLpNorm_congr_ae (huv.mono fun x hx => by simp [hx])
    have h4 : Tendsto (fun k => (h2 k).toLp _) atTop (𝓝 w) := (Lp.tendsto_toLp_iff h2).2 l2
    refine hclosed.mem_of_tendsto (h3.prodMk_nhds h4) (Eventually.of_forall fun k => ?_)
    refine LinearPMap.le_graph_iff.2 (D.testOp μ).le_closure ?_
    exact mem_graph_testOp_iff.2 ⟨φ k, hφ k, hφc k, (h1 k).coeFn_toLp, (h2 k).coeFn_toLp⟩
  -- cut-off functions
  obtain ⟨χ, C, hχ, hχc, hχ1, hχe, -, hχd⟩ := exists_cutoff_seq E
  have hχb (k : ℕ) (x : E) : ‖χ k x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχ1 k x).1]
    exact (hχ1 k x).2
  have hχm (k : ℕ) : AEStronglyMeasurable (χ k) μ := (hχ k).continuous.aestronglyMeasurable
  have hχl := tendsto_cutoff hχe
  have m1 (k : ℕ) := (Lp.memLp u).smul_of_norm_le_one (hχm k) (hχb k)
  have m2 (k : ℕ) := (Lp.memLp w).smul_of_norm_le_one (hχm k) (hχb k)
  have t1 := (Lp.memLp u).tendsto_eLpNorm_smul_sub two_ne_zero ENNReal.ofNat_ne_top hχm hχb hχl
  have t2 := (Lp.memLp w).tendsto_eLpNorm_smul_sub two_ne_zero ENNReal.ofNat_ne_top hχm hχb hχl
  have hb (k : ℕ) (x : E) : ‖D.symbolAt (fderiv ℝ (χ k) x) (u x)‖ ≤
      ‖D.symbol‖ * (C / (k + 1)) * ‖u x‖ :=
    (D.norm_symbolAt_apply_le _ _).trans (by gcongr; exact hχd k x)
  have hm (k : ℕ) : AEStronglyMeasurable (fun x => D.symbolAt (fderiv ℝ (χ k) x) (u x)) μ :=
    ((hχ k).continuous_fderiv (by simp)).aestronglyMeasurable.symbolAt D (Lp.aestronglyMeasurable u)
  have m3 (k : ℕ) : MemLp (fun x => D.symbolAt (fderiv ℝ (χ k) x) (u x)) 2 μ :=
    (Lp.memLp u).of_le_mul (hm k) (Eventually.of_forall (hb k))
  have t3 : Tendsto (fun k => eLpNorm (fun x => D.symbolAt (fderiv ℝ (χ k) x) (u x)) 2 μ) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ‖D.symbol‖ * (C / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).const_mul
        ‖D.symbol‖
      simpa only [mul_one_div, mul_zero] using h0
    have h2 := ENNReal.Tendsto.mul_const (b := eLpNorm u 2 μ) (ENNReal.tendsto_ofReal h1)
      (Or.inr (Lp.eLpNorm_ne_top u))
    rw [ENNReal.ofReal_zero, zero_mul] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun k => eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm k) (Eventually.of_forall (hb k)) 2
  have m4 (k : ℕ) := (m2 k).add (m3 k)
  have h3 : Tendsto (fun k => (m1 k).toLp _) atTop (𝓝 u) := (Lp.tendsto_toLp_iff m1).2 t1
  have h4 : Tendsto (fun k => (m4 k).toLp _) atTop (𝓝 w) := by
    rw [Lp.tendsto_toLp_iff]
    have h5 := t2.add t3
    rw [add_zero] at h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le)
      fun k => ?_
    have h6 : (fun x => χ k x • w x) + (fun x => D.symbolAt (fderiv ℝ (χ k) x) (u x)) - w =
        ((fun x => χ k x • w x) - w) + fun x => D.symbolAt (fderiv ℝ (χ k) x) (u x) := by abel
    dsimp only
    rw [h6]
    exact eLpNorm_add_le one_le_two
  refine hclosed.mem_of_tendsto (h3.prodMk_nhds h4) (Eventually.of_forall fun k => ?_)
  exact key (smul_mem_graph_maxOp hD huw (hχ k) (m1 k).coeFn_toLp (m4 k).coeFn_toLp)
    (m1 k).coeFn_toLp (hχc k).smul_right

/-! ### Consequences -/

/-- The graph of the closed operator: `D u = w` in the sense of distributions. -/
theorem mem_graph_closedOp_iff (hD : D.IsLocallyBounded μ) {u : Lp F 2 μ} {w : Lp F' 2 μ} :
    (u, w) ∈ (D.closedOp μ).graph ↔ ∀ ψ : E → F', ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, ⟪ψ x, w x⟫_𝕜 ∂μ = ∫ x, ⟪D.formalAdjoint.apply ψ x, u x⟫_𝕜 ∂μ := by
  rw [closedOp_eq_maxOp hD, mem_graph_maxOp_iff hD]

/-- A function `v` with weak derivative `v'` belongs to the domain of the closed operator if `v` and
`D v` are square integrable, for example a Lipschitz function with compact support. -/
theorem mem_graph_closedOp_of_hasWeakFDeriv (hD : D.IsLocallyBounded μ) {u : Lp F 2 μ}
    {w : Lp F' 2 μ} {v : E → F} {v' : E → E →L[ℝ] F} (h : HasWeakFDeriv univ v v' μ)
    (hu : u =ᵐ[μ] v) (hw : w =ᵐ[μ] D.applyWith v v') : (u, w) ∈ (D.closedOp μ).graph := by
  rw [closedOp_eq_maxOp hD]
  exact mem_graph_maxOp_of_hasWeakFDeriv hD h hu hw

/-- The kernel of the closed operator is complete, as a closed subspace. -/
theorem IsLocallyBounded.completeSpace_ker (hD : D.IsLocallyBounded μ) :
    CompleteSpace (D.closedOp μ).ker :=
  (LinearPMap.isClosed_ker (T := D.closedOp μ) (isClosed_closedOp hD)).completeSpace_coe

omit [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [CompleteSpace F'] in
theorem dense_domain_closedOp (hD : D.IsLocallyBounded μ) :
    Dense ((D.closedOp μ).domain : Set (Lp F 2 μ)) :=
  hD.dense_domain_testOp.mono (D.testOp μ).le_closure.1

/-- Every element of the domain is a limit of test functions in the graph norm. -/
theorem exists_testFunction_seq_of_mem_graph (hD : D.IsLocallyBounded μ) {u : Lp F 2 μ}
    {w : Lp F' 2 μ} (h : (u, w) ∈ (D.closedOp μ).graph) :
    ∃ φ : ℕ → E → F, (∀ k, ContDiff ℝ ∞ (φ k)) ∧ (∀ k, HasCompactSupport (φ k)) ∧
      Tendsto (fun k => eLpNorm (φ k - (u : E → F)) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (D.apply (φ k) - (w : E → F')) 2 μ) atTop (𝓝 0) := by
  have h0 : (u, w) ∈ closure ((D.testOp μ).graph : Set (Lp F 2 μ × Lp F' 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe,
      (isClosable_testOp hD).graph_closure_eq_closure_graph]
    exact h
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.1 h0
  have hp' (k : ℕ) : p k ∈ D.testGraph μ := by
    rw [← graph_testOp]
    exact hp k
  choose φ hφ hφc h1 h2 using hp'
  have l1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (hlim.fst_nhds)
  have l2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (hlim.snd_nhds)
  exact ⟨φ, hφ, hφc, l1.congr fun k => eLpNorm_congr_ae ((h1 k).sub (ae_eq_refl _)),
    l2.congr fun k => eLpNorm_congr_ae ((h2 k).sub (ae_eq_refl _))⟩

/-- **Induction** for the elements of the domain: a closed condition on `(u, D u)` which holds for
smooth functions with compact support holds on the whole domain. -/
theorem closedOp_induction (hD : D.IsLocallyBounded μ) {P : Lp F 2 μ → Lp F' 2 μ → Prop}
    (hP : IsClosed {p : Lp F 2 μ × Lp F' 2 μ | P p.1 p.2})
    (h : ∀ (u : Lp F 2 μ) (w : Lp F' 2 μ) (φ : E → F), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      u =ᵐ[μ] φ → w =ᵐ[μ] D.apply φ → P u w) {u : Lp F 2 μ} {w : Lp F' 2 μ}
    (huw : (u, w) ∈ (D.closedOp μ).graph) : P u w := by
  have h0 : (u, w) ∈ closure ((D.testOp μ).graph : Set (Lp F 2 μ × Lp F' 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe,
      (isClosable_testOp hD).graph_closure_eq_closure_graph]
    exact huw
  refine closure_minimal ?_ hP h0
  rintro ⟨v, z⟩ hvz
  obtain ⟨φ, hφ, hφc, h1, h2⟩ := mem_graph_testOp_iff.1 hvz
  exact h v z φ hφ hφc h1 h2

/-- **The adjoint** of the closed operator is the closed operator of the formal adjoint. -/
theorem adjoint_closedOp (hD : D.IsLocallyBounded μ) :
    (D.closedOp μ).adjoint = D.formalAdjoint.closedOp μ := by
  have h1 : (D.closedOp μ).adjoint = (D.testOp μ).adjoint :=
    LinearPMap.adjoint_closure hD.dense_domain_testOp
  have h2 : D.formalAdjoint.maxOp μ = (D.testOp μ).adjoint := by
    rw [maxOp, formalAdjoint_formalAdjoint]
  exact h1.trans (h2.symm.trans (closedOp_eq_maxOp hD.formalAdjoint).symm)

/-- The relation between the closed operators of `D` and of its formal adjoint, in terms of the
graphs. -/
theorem inner_eq_inner_of_mem_graph (hD : D.IsLocallyBounded μ) {u z : Lp F 2 μ} {w η : Lp F' 2 μ}
    (h : (u, w) ∈ (D.closedOp μ).graph) (hη : (η, z) ∈ (D.formalAdjoint.closedOp μ).graph) :
    ⟪w, η⟫_𝕜 = ⟪u, z⟫_𝕜 := by
  have hd : Dense ((D.closedOp μ).domain : Set (Lp F 2 μ)) := dense_domain_closedOp hD
  have h1 : (η, z) ∈ (D.closedOp μ).adjoint.graph := by
    rw [adjoint_closedOp hD]
    exact hη
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd, Submodule.mem_adjoint_iff] at h1
  exact sub_eq_zero.1 (h1 u w h)

/-- Test functions are a core, and so is every space between them and the domain, for example the
space of Lipschitz functions with compact support. -/
theorem hasCore_closedOp (hD : D.IsLocallyBounded μ) {S : Submodule 𝕜 (Lp F 2 μ)}
    (h : (D.testOp μ).domain ≤ S) (h' : S ≤ (D.closedOp μ).domain) : (D.closedOp μ).HasCore S := by
  have h1 : (D.closedOp μ).HasCore (D.testOp μ).domain :=
    LinearPMap.closureHasCore (D.testOp μ)
  have h2 := isClosed_closedOp hD
  exact LinearPMap.HasCore.mono (T := D.closedOp μ) h2 h1 h h'

/-- A formally self-adjoint operator with constant symbol, and a potential which is bounded on
compact sets, is essentially self-adjoint on smooth functions with compact support. There is no
condition on the growth of the potential. -/
theorem isEssentiallySelfAdjoint_testOp {D : FirstOrder 𝕜 E F F} (hD : D.IsLocallyBounded μ)
    (h : D.formalAdjoint = D) : (D.testOp μ).IsEssentiallySelfAdjoint := by
  rw [LinearPMap.IsEssentiallySelfAdjoint, LinearPMap.isSelfAdjoint_def]
  exact (adjoint_closedOp hD).trans (congrArg (closedOp · μ) h)

theorem isSelfAdjoint_closedOp {D : FirstOrder 𝕜 E F F} (hD : D.IsLocallyBounded μ)
    (h : D.formalAdjoint = D) : IsSelfAdjoint (D.closedOp μ) :=
  isEssentiallySelfAdjoint_testOp hD h

omit [BorelSpace E] [MeasurableSpace E] in
/-- An operator is formally self-adjoint if its symbol at every covector is skew-adjoint and its
potential is self-adjoint at every point. -/
theorem formalAdjoint_eq_self_iff {D : FirstOrder 𝕜 E F F} : D.formalAdjoint = D ↔
    (∀ ξ, adjoint (D.symbolAt ξ) = -D.symbolAt ξ) ∧
      ∀ x, adjoint (D.potential x) = D.potential x := by
  refine ⟨fun h => ⟨fun ξ => ?_, fun x => ?_⟩, fun h => ext_symbolAt (fun ξ => ?_) ?_⟩
  · conv_rhs => rw [← h, symbolAt_formalAdjoint, neg_neg]
  · conv_rhs => rw [← h, formalAdjoint_potential]
  · rw [symbolAt_formalAdjoint, h.1 ξ, neg_neg]
  · exact funext fun x => h.2 x

/-! ### Limits of operators -/

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [CompleteSpace F]
  [CompleteSpace F'] in
/-- If the symbols converge, and the potentials converge uniformly on compact sets, then the values
on a fixed function of class `C¹` with compact support converge in `L²`. -/
theorem tendsto_eLpNorm_apply_sub {ι : Type*} {l : Filter ι} {D : ι → FirstOrder 𝕜 E F F'}
    {D₀ : FirstOrder 𝕜 E F F'} (hD : ∀ k, (D k).IsLocallyBounded μ) (hD₀ : D₀.IsLocallyBounded μ)
    (hs : Tendsto (fun k => (D k).symbol) l (𝓝 D₀.symbol))
    (hV : ∀ K, IsCompact K → TendstoUniformlyOn (fun k => (D k).potential) D₀.potential l K)
    {φ : E → F} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun k => eLpNorm ((D k).apply φ - D₀.apply φ) 2 μ) l (𝓝 0) := by
  have h1 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφc
  have h2 : MemLp (fderiv ℝ φ) 2 μ :=
    (hφ.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hφc.fderiv ℝ)
  set A := eLpNorm φ 2 μ + eLpNorm (fderiv ℝ φ) 2 μ
  have hA : A ≠ ⊤ := ENNReal.add_ne_top.2 ⟨h1.eLpNorm_ne_top, h2.eLpNorm_ne_top⟩
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in l,
      eLpNorm ((D k).apply φ - D₀.apply φ) 2 μ ≤ ENNReal.ofReal ε * A := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hs ε hε,
      Metric.tendstoUniformlyOn_iff.1 (hV _ hφc.isCompact) ε hε] with k hk1 hk2
    have hm : AEStronglyMeasurable ((D k).apply φ - D₀.apply φ) μ :=
      ((hD k).memLp_apply hφ hφc 2).aestronglyMeasurable.sub
        (hD₀.memLp_apply hφ hφc 2).aestronglyMeasurable
    have hb (x : E) : ‖((D k).apply φ - D₀.apply φ) x‖ ≤ ε * ‖‖φ x‖ + ‖fderiv ℝ φ x‖‖ := by
      have e1 : ((D k).apply φ - D₀.apply φ) x = ((D k).potential x - D₀.potential x) (φ x) +
          ((D k).symbol - D₀.symbol) (fderiv ℝ φ x) := by
        simp only [Pi.sub_apply, apply_apply, sub_apply]
        abel
      rw [e1, Real.norm_of_nonneg (by positivity), mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · by_cases hx : x ∈ tsupport φ
        · refine ContinuousLinearMap.le_of_opNorm_le _ ?_ _
          rw [← dist_eq_norm, dist_comm]
          exact (hk2 x hx).le
        · simp [image_eq_zero_of_notMem_tsupport hx]
      · refine ContinuousLinearMap.le_of_opNorm_le _ ?_ _
        rw [← dist_eq_norm]
        exact hk1.le
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (Eventually.of_forall hb) 2).trans ?_
    gcongr
    exact (eLpNorm_add_le (f := fun x => ‖φ x‖) (g := fun x => ‖fderiv ℝ φ x‖)
      one_le_two).trans_eq (by
        rw [eLpNorm_norm _ h1.aestronglyMeasurable, eLpNorm_norm _ h2.aestronglyMeasurable])
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδt : δ = ⊤
  · exact Eventually.of_forall fun k => hδt ▸ le_top
  have hA1 : A + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hA, ENNReal.one_ne_top⟩
  have h3 : 0 < (δ / (A + 1)).toReal := by
    refine ENNReal.toReal_pos (ENNReal.div_pos hδ.ne' hA1).ne' ?_
    exact ENNReal.div_ne_top hδt (by simp)
  filter_upwards [key _ h3] with k hk
  refine hk.trans ?_
  rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top hδt (by simp))]
  calc δ / (A + 1) * A ≤ δ / (A + 1) * (A + 1) := by gcongr; exact le_self_add
    _ = δ := ENNReal.div_mul_cancel (by simp) hA1

omit [BorelSpace E] [MeasurableSpace E] in
/-- The symbol of the formal adjoint depends continuously on the operator. -/
theorem tendsto_symbol_formalAdjoint {ι : Type*} {l : Filter ι} {D : ι → FirstOrder 𝕜 E F F'}
    {D₀ : FirstOrder 𝕜 E F F'} (hs : Tendsto (fun k => (D k).symbol) l (𝓝 D₀.symbol)) :
    Tendsto (fun k => (D k).formalAdjoint.symbol) l (𝓝 D₀.formalAdjoint.symbol) := by
  have h1 (ξ : E →L[ℝ] ℝ) : Tendsto (fun k => (D k).symbolAt ξ) l (𝓝 (D₀.symbolAt ξ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hs ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (by simpa using hs.mul_const ‖ξ‖)
    exact norm_symbolAt_le ⟨(D k).symbol - D₀.symbol, 0⟩ ξ
  refine Tendsto.neg (tendsto_finsetSum _ fun i _ => ?_)
  exact (((ContinuousLinearMap.compL 𝕜 (E →L[ℝ] F') F' F).flip _).continuous.tendsto _).comp
    ((adjoint.continuous.tendsto _).comp (h1 _))

/-- **Weak limits for a sequence of operators.** Let the symbols of `D k` converge to the symbol of
`D₀`, and the potentials uniformly on compact sets. If `u k` converges weakly to `u₀` and
`D k (u k)` to `w`, then `u₀` is in the domain of `D₀` and `D₀ u₀ = w`. -/
theorem mem_graph_closedOp_of_weaklyTendsto {D : ℕ → FirstOrder 𝕜 E F F'}
    {D₀ : FirstOrder 𝕜 E F F'} (hD : ∀ k, (D k).IsLocallyBounded μ) (hD₀ : D₀.IsLocallyBounded μ)
    (hs : Tendsto (fun k => (D k).symbol) atTop (𝓝 D₀.symbol))
    (hV : ∀ K, IsCompact K → TendstoUniformlyOn (fun k => (D k).potential) D₀.potential atTop K)
    {u : ∀ k, ((D k).closedOp μ).domain} {u₀ : Lp F 2 μ} {w : Lp F' 2 μ}
    (h : ∀ y, Tendsto (fun k => ⟪y, (u k : Lp F 2 μ)⟫_𝕜) atTop (𝓝 ⟪y, u₀⟫_𝕜))
    (h' : ∀ y, Tendsto (fun k => ⟪y, (D k).closedOp μ (u k)⟫_𝕜) atTop (𝓝 ⟪y, w⟫_𝕜)) :
    (u₀, w) ∈ (D₀.closedOp μ).graph := by
  have hcore : ((D₀.closedOp μ).adjoint).HasCore (D₀.formalAdjoint.testOp μ).domain := by
    rw [adjoint_closedOp hD₀]
    exact LinearPMap.closureHasCore _
  have hd (k : ℕ) := dense_domain_closedOp (hD k)
  refine LinearPMap.mem_graph_of_hasCore_adjoint hd (isClosed_closedOp hD₀)
    (dense_domain_closedOp hD₀) hcore (fun y hy => ?_) h h'
  obtain ⟨ψ, hψ, hψc, h1, h2⟩ := mem_graph_testOp_iff.1
    ((D₀.formalAdjoint.testOp μ).mem_graph ⟨y, hy⟩)
  have h3 (k : ℕ) := (hD k).formalAdjoint.memLp_apply (hψ.of_le (by simp)) hψc 2
  refine ⟨fun k => (h3 k).toLp _, Eventually.of_forall fun k => ?_, ?_⟩
  · rw [adjoint_closedOp (hD k)]
    refine LinearPMap.le_graph_iff.2 (LinearPMap.le_closure _) ?_
    exact mem_graph_testOp_iff.2 ⟨ψ, hψ, hψc, h1, (h3 k).coeFn_toLp⟩
  · rw [Lp.tendsto_toLp_iff]
    have h4 : (D₀.closedOp μ).adjoint ⟨y, hcore.le_domain hy⟩ =
        D₀.formalAdjoint.testOp μ ⟨y, hy⟩ := by
      have h5 : (y, D₀.formalAdjoint.testOp μ ⟨y, hy⟩) ∈ ((D₀.closedOp μ).adjoint).graph := by
        rw [adjoint_closedOp hD₀]
        exact LinearPMap.le_graph_iff.2 (LinearPMap.le_closure _) (LinearPMap.mem_graph _ ⟨y, hy⟩)
      exact LinearPMap.mem_graph_snd_inj _ (LinearPMap.mem_graph _ ⟨y, hcore.le_domain hy⟩) h5 rfl
    rw [h4]
    have h6 := tendsto_eLpNorm_apply_sub (fun k => (hD k).formalAdjoint) hD₀.formalAdjoint
      (tendsto_symbol_formalAdjoint hs) (fun K hK => ?_) (hψ.of_le (by simp)) hψc
    · exact h6.congr fun k => eLpNorm_congr_ae ((ae_eq_refl _).sub h2.symm)
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hV K hK) ε hε] with k hk x hx
      have h7 := hk x hx
      rwa [← (adjoint (𝕜 := 𝕜) (E := F) (F := F')).dist_map] at h7

end maxOp

end FirstOrder

/-! ### Examples -/

/-- The operator `-i d/dx` on complex functions on the line. -/
noncomputable def momentumOp : FirstOrder ℂ ℝ ℂ ℂ where
  symbol := (-Complex.I) • FirstOrder.evalAt ℂ ℝ ℂ 1
  potential _ := 0

theorem momentumOp_apply (u : ℝ → ℂ) (x : ℝ) : momentumOp.apply u x = -Complex.I * deriv u x := by
  rw [FirstOrder.apply_apply, ← fderiv_apply_one_eq_deriv]
  exact add_zero _

/-- `-i d/dx` is essentially self-adjoint on smooth functions with compact support. -/
example : (momentumOp.testOp volume).IsEssentiallySelfAdjoint := by
  refine FirstOrder.isEssentiallySelfAdjoint_testOp
    (FirstOrder.IsLocallyBounded.of_continuous _ continuous_const)
    (FirstOrder.formalAdjoint_eq_self_iff.2 ⟨fun ξ => ?_, fun x => map_zero _⟩)
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => ?_).symm
  have h (v : ℂ) : momentumOp.symbolAt ξ v = -Complex.I * (ξ 1 * v) := by
    change -Complex.I • (ξ 1 • v) = _
    simp
  rw [neg_apply, h, h]
  simp only [RCLike.inner_apply, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring
