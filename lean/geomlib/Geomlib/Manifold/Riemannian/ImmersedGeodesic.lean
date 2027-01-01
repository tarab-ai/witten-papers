/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Gauss
import Geomlib.Manifold.Riemannian.Geodesic

/-!
# Geodesics of a submanifold of a Euclidean space

Context (true and complete): pure mathematics, Riemannian geometry.

* `IsIsometricImmersion.isGeodesic`: a smooth curve in a submanifold of a Euclidean space is a
  geodesic, if its second derivative is normal to the submanifold.
-/

open Set Filter Module Bundle CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle fun x : M => TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M => TangentSpace I x]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : M → V}

/-- **A curve whose second derivative is normal to the submanifold is a geodesic.** Here `c'` and
`c''` are the derivatives of the curve `t ↦ F(γ t)` in the Euclidean space. -/
theorem IsIsometricImmersion.isGeodesic (hF : IsIsometricImmersion I F) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {c' c'' : ℝ → V}
    (hc : ∀ t, HasDerivAt (fun t => F (γ t)) (c' t) t) (hc' : ∀ t, HasDerivAt c' (c'' t) t)
    (hn : ∀ t, ∀ w : TangentSpace I (γ t), (inner ℝ (c'' t) (d% F (γ t) w) : ℝ) = 0) :
    IsGeodesic I γ := by
  have hγd : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := fun t => hγ.mdifferentiableAt (by simp)
  have hv : ∀ {G : M → V} {t : ℝ}, MDiffAt G (γ t) →
      HasDerivAt (fun r => G (γ r)) (d% G (γ t) (velocity I γ t)) t := fun {G t} hG => by
    have h : HasFDerivAt (fun r => G (γ r))
        ((d% G (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ t) : ℝ →L[ℝ] V) t :=
      (hG.hasMFDerivAt.comp t (hγd t).hasMFDerivAt).hasFDerivAt
    exact h.hasDerivAt
  have h1 : ∀ t, c' t = d% F (γ t) (velocity I γ t) := fun t =>
    (hc t).unique (hv ((hF.contMDiff (γ t)).mdifferentiableAt (by simp)))
  refine ⟨hγ, fun X hX t _ => HasDerivAt.hasDerivWithinAt ?_⟩
  have h2 := (hc' t).inner ℝ (hv (hF.mdiffAt_mvfderiv (hX (γ t))))
  have h3 : (fun r => (inner ℝ (velocity I γ r) (X (γ r)) : ℝ)) =
      fun r => inner ℝ (c' r) (d% F (γ r) (X (γ r))) := funext fun r => by
    rw [h1, hF.inner_eq]
  rw [h3]
  refine h2.congr_deriv ?_
  rw [hn, add_zero, hF.mvfderiv_eq (hX (γ t)), inner_add_right, h1, hF.inner_eq,
    real_inner_comm (secondFundamentalAt I F _ _ _), hF.inner_secondFundamentalAt, add_zero]

end
