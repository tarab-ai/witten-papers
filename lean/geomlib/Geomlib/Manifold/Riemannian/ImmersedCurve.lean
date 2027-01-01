/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.RestrictedHessian

/-!
# Curves whose second derivative is normal

`F : M → V` is an isometric immersion in a Euclidean space, and `γ` is a curve in `M` such that the
second derivative of `F ∘ γ` at `t` is normal to `M`. At this time `γ` behaves as a geodesic.

## Main statements

* `IsIsometricImmersion.hessAt_eq_of_curve`: `Hess f (γ', γ') = (f ∘ γ)''`.
* `IsIsometricImmersion.secondFundamentalAt_velocity`: `II(γ', γ') = (F ∘ γ)''`.
-/

open Set Filter Module Bundle Manifold CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

section curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle fun x : M => TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M => TangentSpace I x]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : M → V}

/-- `(f ∘ γ)'' (t) = Hess f (γ' t, γ' t)` if the second derivative of `F ∘ γ` at `t` is normal. -/
theorem IsIsometricImmersion.hessAt_eq_of_curve (hF : IsIsometricImmersion I F) {γ : ℝ → M} {t : ℝ}
    (hγ : ∀ᶠ r in 𝓝 t, MDifferentiableAt 𝓘(ℝ, ℝ) I γ r) {c' : ℝ → V}
    (hc : ∀ᶠ r in 𝓝 t, HasDerivAt (fun r => F (γ r)) (c' r) r) {a : V} (ha : HasDerivAt c' a t)
    (hn : ∀ w : TangentSpace I (γ t), (inner ℝ a (d% F (γ t) w) : ℝ) = 0) {f : M → ℝ}
    (hf : CMDiffAt ∞ f (γ t)) {f' : ℝ → ℝ} {b : ℝ}
    (hf' : ∀ᶠ r in 𝓝 t, HasDerivAt (fun r => f (γ r)) (f' r) r) (hb : HasDerivAt f' b t) :
    hessAt I f (γ t) (velocity I γ t) (velocity I γ t) = b := by
  have hFd : ∀ y, MDiffAt F y := fun y => (hF.contMDiff y).mdifferentiableAt (by simp)
  have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hγ.self_of_nhds
  have h1 : ∀ᶠ r in 𝓝 t, c' r = d% F (γ r) (velocity I γ r) := by
    filter_upwards [hγ, hc] with r h1 h2
    have h3 : HasFDerivAt (fun r => F (γ r))
        ((d% F (γ r)).comp (mfderiv 𝓘(ℝ, ℝ) I γ r) : ℝ →L[ℝ] V) r :=
      ((hFd (γ r)).hasMFDerivAt.comp r h1.hasMFDerivAt).hasFDerivAt
    exact h2.unique h3.hasDerivAt
  set G : M → V := fun y => d% F y (gradAt I f y) with hG
  have hgrad : CMDiffAt ∞ (T% (gradAt I f)) (γ t) := contMDiffAt_gradAt hf
  have h2 : HasDerivAt (fun r => G (γ r)) (d% G (γ t) (velocity I γ t)) t := by
    have h3 : HasFDerivAt (fun r => G (γ r))
        ((d% G (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ t) : ℝ →L[ℝ] V) t :=
      ((hF.mdiffAt_mvfderiv hgrad).hasMFDerivAt.comp t hγt.hasMFDerivAt).hasFDerivAt
    exact h3.hasDerivAt
  have h3 : ∀ᶠ r in 𝓝 t, (inner ℝ (c' r) (G (γ r)) : ℝ) = f' r := by
    have h4 : ∀ᶠ r in 𝓝 t, MDiffAt f (γ r) := by
      have h : CMDiffAt 1 f (γ t) := hf.of_le (by exact_mod_cast le_top)
      exact hγt.continuousAt.eventually (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h).mono
        fun _ hy => hy.mdifferentiableAt one_ne_zero)
    filter_upwards [h1, h4, hγ, hf'] with r h5 h6 h7 h8
    rw [h5, hF.inner_eq, real_inner_comm, inner_gradAt]
    exact (hasDerivAt_comp_velocity h6 h7).unique h8
  have h4 := ha.inner ℝ h2
  have h5 := h4.unique (hb.congr_of_eventuallyEq h3)
  rw [hn, add_zero, h1.self_of_nhds, real_inner_comm, hF.inner_mvfderiv_mvfderiv hgrad] at h5
  exact h5

/-- **The second derivative of a curve, if it is normal, is the value of the second fundamental
form.** -/
theorem IsIsometricImmersion.secondFundamentalAt_velocity (hF : IsIsometricImmersion I F)
    {γ : ℝ → M} {t : ℝ} (hγ : ∀ᶠ r in 𝓝 t, MDifferentiableAt 𝓘(ℝ, ℝ) I γ r) {c' : ℝ → V}
    (hc : ∀ᶠ r in 𝓝 t, HasDerivAt (fun r => F (γ r)) (c' r) r) {a : V} (ha : HasDerivAt c' a t)
    (hn : ∀ w : TangentSpace I (γ t), (inner ℝ a (d% F (γ t) w) : ℝ) = 0) :
    secondFundamentalAt I F (γ t) (velocity I γ t) (velocity I γ t) = a := by
  refine ext_inner_left ℝ fun e => ?_
  have h1 := hF.hessAt_comp (x := γ t) (φ := fun v => inner ℝ e v)
    (contDiff_const.inner ℝ contDiff_id).contDiffAt (velocity I γ t) (velocity I γ t)
  have h2 := hF.hessAt_eq_of_curve hγ hc ha hn (f := fun y => inner ℝ e (F y))
    ((contDiff_const.inner ℝ contDiff_id).contMDiff.contMDiffAt.comp _ (hF.contMDiff _))
    (f' := fun r => inner ℝ e (c' r)) (b := inner ℝ e a)
    (hc.mono fun r hr => by simpa using (hasDerivAt_const r e).inner ℝ hr)
    (by simpa using (hasDerivAt_const t e).inner ℝ ha)
  have h3 : fderiv ℝ (fun v : V => inner ℝ e v) = fun _ => innerSL ℝ e := by
    ext v w
    exact congrArg (fun L => L w) (innerSL ℝ e).hasFDerivAt.fderiv
  rw [h2, h3] at h1
  simpa using h1.symm

end curve
