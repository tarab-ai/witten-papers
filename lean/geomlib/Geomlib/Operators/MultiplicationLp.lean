/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.L2Integral
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Multiplication operators on `L^p`

Let `A` be an essentially bounded field of continuous linear maps `A x : F →L[𝕜] F'`. The operator
`multLp A hA : Lp F p μ →L[𝕜] Lp F' p μ` maps `u` to `x ↦ A x (u x)`. It is used for cut-off
functions, bounded potentials, and matrices acting on the values.

## Main statements

* `MeasureTheory.norm_multLp_apply_le`: the norm is at most the bound of `A`.
* `MeasureTheory.multLp_comp`: composition.
* `MeasureTheory.adjoint_multLp`: on `L²` the adjoint is the operator of the pointwise adjoints.
* `MeasureTheory.smulLp`: multiplication by an essentially bounded real function.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Adjoints of an essentially bounded field of linear maps form such a field. -/
theorem MemLp.adjoint {𝕜 F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
    {A : α → F →L[𝕜] F'} {p : ℝ≥0∞} (hA : MemLp A p μ) :
    MemLp (fun x => ContinuousLinearMap.adjoint (A x)) p μ :=
  hA.mono (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable
    hA.aestronglyMeasurable) (Eventually.of_forall fun x =>
      (ContinuousLinearMap.adjoint.norm_map (A x)).le)

section mult

variable {𝕜 F F' F'' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedAddCommGroup F'']
  [NormedSpace 𝕜 F''] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The operator `u ↦ (x ↦ A x (u x))` on `L^p` for an essentially bounded field `A` of linear
maps. -/
noncomputable def multLp (A : α → F →L[𝕜] F') (hA : MemLp A ∞ μ) : Lp F p μ →L[𝕜] Lp F' p μ :=
  (ContinuousLinearMap.id 𝕜 (F →L[𝕜] F')).holderL μ ∞ p p (hA.toLp A)

variable {A : α → F →L[𝕜] F'} (hA : MemLp A ∞ μ)

theorem coeFn_multLp (u : Lp F p μ) : multLp A hA u =ᵐ[μ] fun x => A x (u x) := by
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := p)
    (ContinuousLinearMap.id 𝕜 (F →L[𝕜] F')) (hA.toLp A) u, hA.coeFn_toLp] with x h1 h2
  rw [← h2]
  exact h1

omit [Fact (1 ≤ p)] in
include hA in
theorem memLp_mult {u : α → F} (hu : MemLp u p μ) : MemLp (fun x => A x (u x)) p μ :=
  (ContinuousLinearMap.id 𝕜 (F →L[𝕜] F')).memLp_of_bilin p hA hu

theorem multLp_toLp {u : α → F} (hu : MemLp u p μ) :
    multLp A hA (hu.toLp u) = (memLp_mult hA hu).toLp fun x => A x (u x) := by
  refine Lp.ext ((coeFn_multLp hA _).trans ?_)
  filter_upwards [hu.coeFn_toLp, (memLp_mult hA hu).coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- The norm of a multiplication operator. -/
theorem norm_multLp_apply_le {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) (u : Lp F p μ) :
    ‖multLp A hA u‖ ≤ C * ‖u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_multLp hA u, hC] with x h1 h2
  rw [h1]
  exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

omit [Fact (1 ≤ p)] in
include hA in
/-- Pointwise composition of a field of linear maps in `L^p` with a bounded one. -/
theorem memLp_clm_comp {B : α → F' →L[𝕜] F''} (hB : MemLp B p μ) :
    MemLp (fun x => B x ∘L A x) p μ :=
  (ContinuousLinearMap.compL 𝕜 F F' F'').memLp_of_bilin p hB hA

/-- Composition of multiplication operators. -/
theorem multLp_comp {B : α → F' →L[𝕜] F''} (hB : MemLp B ∞ μ) (u : Lp F p μ) :
    multLp B hB (multLp A hA u) = multLp (fun x => B x ∘L A x) (memLp_clm_comp hA hB) u := by
  refine Lp.ext ((coeFn_multLp hB _).trans ?_)
  filter_upwards [coeFn_multLp hA u, coeFn_multLp (memLp_clm_comp hA hB) u] with x h1 h2
  rw [h1, h2]
  rfl

end mult

section smul

variable (𝕜 : Type*) {F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {χ : α → ℝ}
  (hχ : MemLp χ ∞ μ)

include hχ in
omit [Fact (1 ≤ p)] in
private theorem memLp_smul_id : MemLp (fun x => χ x • ContinuousLinearMap.id 𝕜 F) ∞ μ :=
  hχ.of_le_mul (c := 1) (hχ.aestronglyMeasurable.smul aestronglyMeasurable_const)
    (Eventually.of_forall fun x => by
      rw [norm_smul, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)

/-- Multiplication by an essentially bounded real function, for example a cut-off function. -/
noncomputable def smulLp (χ : α → ℝ) (hχ : MemLp χ ∞ μ) : Lp F p μ →L[𝕜] Lp F p μ :=
  multLp _ (memLp_smul_id 𝕜 hχ)

theorem coeFn_smulLp (u : Lp F p μ) : smulLp 𝕜 χ hχ u =ᵐ[μ] fun x => χ x • u x :=
  coeFn_multLp _ u

theorem norm_smulLp_apply_le {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖χ x‖ ≤ C) (u : Lp F p μ) :
    ‖smulLp 𝕜 χ hχ u‖ ≤ C * ‖u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_smulLp 𝕜 hχ u, hC] with x h1 h2
  rw [h1, norm_smul]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

end smul

section adjoint

variable {𝕜 F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F] [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
  {A : α → F →L[𝕜] F'} (hA : MemLp A ∞ μ)

theorem inner_multLp_left (u : Lp F 2 μ) (v : Lp F' 2 μ) :
    inner 𝕜 (multLp A hA u) v = inner 𝕜 u (multLp _ hA.adjoint v) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_multLp hA u, coeFn_multLp hA.adjoint v] with x h1 h2
  rw [h1, h2, ContinuousLinearMap.adjoint_inner_right]

/-- The adjoint of a multiplication operator on `L²`. -/
theorem adjoint_multLp : ContinuousLinearMap.adjoint (multLp A hA : Lp F 2 μ →L[𝕜] Lp F' 2 μ) =
    multLp _ hA.adjoint := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 (fun v u => ?_) |>.symm
  rw [← inner_conj_symm, ← inner_multLp_left hA, inner_conj_symm]

end adjoint

end MeasureTheory
