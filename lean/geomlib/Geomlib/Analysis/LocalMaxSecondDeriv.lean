/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The second derivative at a local maximum

At a local maximum of a real function `u` on a normed space the second derivative
`fderiv ℝ (fderiv ℝ u) x` is a bilinear form without positive values on the diagonal
(`IsLocalMax.fderiv_fderiv_apply_nonpos`). Mathlib has the sufficient condition in one variable
(`isLocalMin_of_deriv_deriv_pos`); here is the necessary condition, for functions on a normed
space of any dimension.

The hypotheses are weak: `u` is differentiable near `x`, and `fderiv ℝ u` is differentiable at `x`.
Both hold if `u` is `C²` at `x` (`ContDiffAt.eventually_differentiableAt`,
`ContDiffAt.differentiableAt_fderiv`).
-/

open Filter Set
open scoped Topology

section OneVariable

/-- In one variable: if `g` has a local maximum at `t`, `g'` is the derivative of `g` near `t` and
`c` is the derivative of `g'` at `t`, then `c ≤ 0`. -/
theorem IsLocalMax.nonpos_of_hasDerivAt_of_hasDerivAt {g g' : ℝ → ℝ} {t c : ℝ}
    (h : IsLocalMax g t) (h₁ : ∀ᶠ s in 𝓝 t, HasDerivAt g (g' s) s) (h₂ : HasDerivAt g' c t) :
    c ≤ 0 := by
  have hg : deriv g =ᶠ[𝓝 t] g' := h₁.mono fun s hs => hs.deriv
  have hd : deriv (deriv g) t = c := by rw [hg.deriv_eq, h₂.deriv]
  by_contra! hc
  have hmin : IsLocalMin g t := isLocalMin_of_deriv_deriv_pos (by rw [hd]; exact hc)
    h.deriv_eq_zero h₁.self_of_nhds.continuousAt
  have hconst : g =ᶠ[𝓝 t] fun _ => g t := by
    filter_upwards [h, hmin] with s hs hs' using le_antisymm hs hs'
  have h0 : deriv (deriv g) t = 0 := by
    rw [hconst.deriv.deriv_eq]; simp
  exact hc.ne' (hd ▸ h0)

/-- In one variable: the second derivative at a local minimum is not negative. -/
theorem IsLocalMin.nonneg_of_hasDerivAt_of_hasDerivAt {g g' : ℝ → ℝ} {t c : ℝ}
    (h : IsLocalMin g t) (h₁ : ∀ᶠ s in 𝓝 t, HasDerivAt g (g' s) s) (h₂ : HasDerivAt g' c t) :
    0 ≤ c := by
  have := h.neg.nonpos_of_hasDerivAt_of_hasDerivAt (h₁.mono fun s hs => hs.neg) h₂.neg
  linarith

end OneVariable

section NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {u : E → ℝ} {x : E}

/-- A function that is `C²` at `x` is differentiable near `x`. -/
theorem ContDiffAt.eventually_differentiableAt {f : E → F} (h : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (h.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)

/-- The derivative of a function that is `C²` at `x` is differentiable at `x`. -/
theorem ContDiffAt.differentiableAt_fderiv {f : E → F} (h : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

/-- The derivatives of `t ↦ u (x + t • v)`. -/
private theorem hasDerivAt_add_smul (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => x + t • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

/-- **Second derivative test, necessary condition.** At a local maximum the second derivative is
not positive in any direction. -/
theorem IsLocalMax.fderiv_fderiv_apply_nonpos (h : IsLocalMax u x)
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y) (hd' : DifferentiableAt ℝ (fderiv ℝ u) x) (v : E) :
    fderiv ℝ (fderiv ℝ u) x v v ≤ 0 := by
  have hx : x + (0 : ℝ) • v = x := by simp
  have hc : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (hasDerivAt_add_smul x v 0).continuousAt.tendsto
  have hmax : IsLocalMax (fun t : ℝ => u (x + t • v)) 0 := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), u (x + t • v) ≤ u x := hc.eventually h
    simpa [IsLocalMax, IsMaxFilter] using this
  refine hmax.nonpos_of_hasDerivAt_of_hasDerivAt (g' := fun t => fderiv ℝ u (x + t • v) v) ?_ ?_
  · filter_upwards [hc.eventually hd] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_add_smul x v t)
  · have h2 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) (x + (0 : ℝ) • v) := by
      rw [hx]; exact hd'.hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h2.comp_hasDerivAt (0 : ℝ) (hasDerivAt_add_smul x v 0))

/-- At a local minimum the second derivative is not negative in any direction. -/
theorem IsLocalMin.fderiv_fderiv_apply_nonneg (h : IsLocalMin u x)
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y) (hd' : DifferentiableAt ℝ (fderiv ℝ u) x) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ u) x v v := by
  have h1 : fderiv ℝ (fun y => -u y) = fun y => -fderiv ℝ u y := funext fun y => fderiv_fun_neg
  have := h.neg.fderiv_fderiv_apply_nonpos (hd.mono fun y hy => hy.fun_neg)
    (by rw [h1]; exact hd'.fun_neg) v
  rw [h1, fderiv_fun_neg] at this
  simpa using this

/-- The second derivative is symmetric, under the hypotheses of the second derivative test. -/
theorem fderiv_fderiv_symm {f : E → F} (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hd' : DifferentiableAt ℝ (fderiv ℝ f) x) (v w : E) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  second_derivative_symmetric_of_eventually (hd.mono fun _ hy => hy.hasFDerivAt) hd'.hasFDerivAt v w

end NormedSpace

section Example

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The function `x ↦ -‖x‖ ^ 2` has a maximum at `0`, and its second derivative there is
`(v, w) ↦ -2 * ⟪v, w⟫`: the hypotheses can hold, and the value need not be zero. -/
example : IsLocalMax (fun x : E => -‖x‖ ^ 2) 0 ∧
    ∀ v w : E, fderiv ℝ (fderiv ℝ fun x : E => -‖x‖ ^ 2) 0 v w = -2 * inner ℝ v w := by
  refine ⟨Eventually.of_forall fun x => by simp, fun v w => ?_⟩
  have h1 : fderiv ℝ (fun x : E => -‖x‖ ^ 2) = fun x => -((2 : ℝ) • innerSL ℝ x) := by
    funext x
    rw [fderiv_fun_neg, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv, two_smul, two_smul]
  have h2 : HasFDerivAt (fun x : E => -((2 : ℝ) • innerSL ℝ x)) (-((2 : ℝ) • innerSL ℝ)) 0 :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.const_smul (2 : ℝ)).neg
  rw [h1, h2.fderiv]
  change -((2 : ℝ) • inner ℝ v w) = -2 * inner ℝ v w
  simp

end Example
