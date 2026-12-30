/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.Harmonic
import Geomlib.Manifold.L2.Examples
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Examples for the theorems on complete manifolds

The line is complete, so the theorems apply to forms without compact support.

* `mem_graph_extDerivMin_gaussian`: the function `exp (-x²)`, which is nowhere zero, is in the
  domain of the minimal exterior derivative on `L²`. On the interval `(0, 1)`, which is not
  complete, the function `x` is not in this domain (`notMem_domain_extDerivMin_id`).
* `integral_formInner_eq_of_euclidean`: Gaffney's theorem on a Euclidean space.
* `ae_eq_zero_of_harmonic_of_euclidean`: a harmonic function in `L²` on a Euclidean space is zero.
* `integral_deriv_mul_eq_neg`: integration by parts on the line without a condition at infinity,
  as a case of Gaffney's theorem.
-/

open MeasureTheory Set Filter Bundle
open scoped Manifold Topology ENNReal

/-- **Gaffney's theorem on a Euclidean space `V`**: `∫ ⟨dω, θ⟩ = ∫ ⟨ω, δθ⟩` for all forms `ω` and
`θ` in `L²` with `dω` and `δθ` in `L²`. The space is complete; the forms need not have compact
support. -/
theorem integral_formInner_eq_of_euclidean {V F : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}
    {ω ξ : V → V [⋀^Fin n]→L[ℝ] F} {η θ : V → V [⋀^Fin (n + 1)]→L[ℝ] F}
    (hd : MHasWeakExtDeriv 𝓘(ℝ, V) univ ω η) (hδ : MHasWeakCodiff 𝓘(ℝ, V) univ volume θ ξ)
    (hω : MemLpForm 𝓘(ℝ, V) ω 2 volume) (hη : MemLpForm 𝓘(ℝ, V) η 2 volume)
    (hθ : MemLpForm 𝓘(ℝ, V) θ 2 volume) (hξ : MemLpForm 𝓘(ℝ, V) ξ 2 volume) :
    ∫ x, formInner ℝ (η x) (θ x) = ∫ x, formInner ℝ (ω x) (ξ x) := by
  have := FiniteDimensional.completeSpace ℝ V
  have h := hd.integral_formInner_eq ℝ (isLocallyHaarOn_univ_of_isAddHaar volume) hδ hω hη hθ hξ
  have h1 := integral_congr_ae (μ := volume) (Eventually.of_forall
    (formInner_tangentSpace (𝕜 := ℝ) η θ))
  have h2 := integral_congr_ae (μ := volume) (Eventually.of_forall
    (formInner_tangentSpace (𝕜 := ℝ) ω ξ))
  exact h1.symm.trans (h.trans h2)

/-- **A harmonic function in `L²` on a Euclidean space `V ≠ 0` is zero.** The function `u` has the
weak derivative `u'`, locally in `L²`, and `δ (du) = 0` in the weak sense. -/
theorem ae_eq_zero_of_harmonic_of_euclidean {V F : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V]
    [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {u : V → F}
    {u' : V → V →L[ℝ] F} (hd : MHasWeakFDeriv 𝓘(ℝ, V) univ u u') (hu : MemLp u 2 volume)
    (hu' : LocMemLpFormOn 𝓘(ℝ, V) (moneForm 𝓘(ℝ, V) u') 2 volume univ)
    (hδ : MHasWeakCodiff 𝓘(ℝ, V) univ volume (moneForm 𝓘(ℝ, V) u') fun _ => 0) :
    ∀ᵐ x, u x = 0 := by
  have := FiniteDimensional.completeSpace ℝ V
  have := NormedSpace.noncompactSpace ℝ V
  exact hd.ae_eq_zero_of_harmonic hasSmallCutoffs_of_completeSpace
    (isLocallyHaarOn_univ_of_isAddHaar volume) (measure_univ_of_isAddLeftInvariant _) hu hu' hδ

namespace FormExamples

/-- The function `u` as a form of degree `0` on the line: `du = u' dx`. -/
theorem mhasWeakExtDeriv_const_comp {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ (fun x => const ℝ (u x)) fun x => deriv u x • dt := by
  refine (mhasWeakExtDeriv_iff volume).2 ?_
  refine ((weak_const 1 isOpen_univ).lipschitz_smul
    hu.locallyLipschitz.locallyLipschitzOn).congr (fun x _ => ?_) fun x _ => ?_
  · exact (smul_const (u x) 1).trans (by rw [mul_one])
  · dsimp only
    rw [smul_zero, add_zero, oneWedge_const, mul_one, fderiv_apply_one_eq_deriv]

variable {p : ℝ≥0∞} {μ : Measure ℝ} {u : ℝ → ℝ}

theorem memLpForm_const_comp (hu : MemLp u p μ) :
    MemLpForm 𝓘(ℝ, ℝ) (fun x => const ℝ (u x)) p μ := by
  let i := (FormFibre.equivL ℝ ℝ 0).symm
  have h : (fun x => i (const ℝ (u x))) = fun x => u x • i (const ℝ 1) := funext fun x => by
    rw [← map_smul, smul_const, mul_one]
  refine memLpForm_iff_memLp.2 ?_
  change MemLp (fun x => i (const ℝ (u x))) p μ
  rw [h]
  exact (ContinuousLinearMap.toSpanSingleton ℝ (i (const ℝ 1))).comp_memLp' hu

theorem memLpForm_smul_dt (hu : MemLp u p μ) : MemLpForm 𝓘(ℝ, ℝ) (fun x => u x • dt) p μ := by
  let i := (FormFibre.equivL ℝ ℝ 1).symm
  have h : (fun x => i (u x • dt)) = fun x => u x • i dt := funext fun x => map_smul i (u x) dt
  refine memLpForm_iff_memLp.2 ?_
  change MemLp (fun x => i (u x • dt)) p μ
  rw [h]
  exact (ContinuousLinearMap.toSpanSingleton ℝ (i dt)).comp_memLp' hu

/-- **Integration by parts on the line** for functions of class `C^1` that are in `L²` together with
their derivatives. This is Gaffney's theorem for `u` and `w dx`; no condition at infinity is needed
and the functions need not have compact support. -/
theorem integral_deriv_mul_eq_neg {w : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w)
    (hu2 : MemLp u 2) (hu2' : MemLp (deriv u) 2) (hw2 : MemLp w 2) (hw2' : MemLp (deriv w) 2) :
    ∫ x, deriv u x * w x = -∫ x, u x * deriv w x := by
  have h := integral_formInner_eq_of_euclidean (mhasWeakExtDeriv_const_comp hu)
    (weakCodiff_smul_dt hw) (memLpForm_const_comp hu2) (memLpForm_smul_dt hu2')
    (memLpForm_smul_dt hw2) (memLpForm_const_comp hw2'.neg)
  simp only [formInner_smul_dt, formInner_const, mul_neg, integral_neg] at h
  exact h

/-! ### The function `exp (-x²)` -/

/-- The function `exp (-x²)`. -/
noncomputable def gaussian (x : ℝ) : ℝ := Real.exp (-x ^ 2)

theorem contDiff_gaussian : ContDiff ℝ 1 gaussian := (contDiff_id.pow 2).neg.exp

theorem deriv_gaussian (x : ℝ) : deriv gaussian x = -2 * x * gaussian x := by
  have h : HasDerivAt gaussian (Real.exp (-x ^ 2) * -(2 * x ^ 1 * 1)) x :=
    (((hasDerivAt_id x).pow 2).neg).exp
  rw [h.deriv, gaussian]
  ring

theorem gaussian_sq (x : ℝ) : gaussian x ^ 2 = Real.exp (-2 * x ^ 2) := by
  rw [gaussian, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem memLp_gaussian : MemLp gaussian 2 := by
  refine (memLp_two_iff_integrable_sq contDiff_gaussian.continuous.aestronglyMeasurable).2 ?_
  simp only [gaussian_sq]
  exact integrable_exp_neg_mul_sq two_pos

theorem memLp_deriv_gaussian : MemLp (deriv gaussian) 2 := by
  refine (memLp_two_iff_integrable_sq
    (contDiff_gaussian.continuous_deriv le_rfl).aestronglyMeasurable).2 ?_
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 2) two_pos (s := 2) (by norm_num)).const_mul 4
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [deriv_gaussian, mul_pow, gaussian_sq, Real.rpow_two]
  ring

/-- The support of `exp (-x²)` is the whole line. -/
theorem not_hasCompactSupport_gaussian : ¬ HasCompactSupport gaussian := by
  have h : tsupport gaussian = univ := by
    refine eq_univ_of_forall fun x => subset_tsupport _ ?_
    exact (Real.exp_pos _).ne'
  rw [HasCompactSupport, h]
  exact noncompact_univ ℝ

/-- **The function `exp (-x²)` is in the domain of the minimal exterior derivative** on `L²` of the
line, although it does not have compact support: it is a limit of smooth functions `φ` with compact
support for which `dφ` converges to its derivative. This uses that the line is complete. -/
theorem mem_graph_extDerivMin_gaussian :
    ((memLpForm_const_comp memLp_gaussian).toLp, (memLpForm_smul_dt memLp_deriv_gaussian).toLp) ∈
      (LpForm.extDerivMin 𝓘(ℝ, ℝ) ℝ 0 2 volume univ ℝ).graph := by
  have hμ : IsLocallyHaarOn 𝓘(ℝ, ℝ) univ (volume : Measure ℝ) :=
    isLocallyHaarOn_univ_of_isAddHaar volume
  have h := LpForm.extDerivMin_eq_extDeriv (𝕜 := ℝ) (F := ℝ) (n := 0) (p := 2) hμ
    ENNReal.ofNat_ne_top
  rw [h]
  exact LpForm.toLp_mem_graph_extDeriv hμ (mhasWeakExtDeriv_const_comp contDiff_gaussian) _ _

end FormExamples
