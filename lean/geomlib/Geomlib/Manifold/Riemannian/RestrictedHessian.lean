/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Gauss
import Geomlib.Manifold.Riemannian.Geodesic
import Geomlib.Manifold.Riemannian.Hypersurface

/-!
# The Hessian of a restricted function, and a criterion for minimal hypersurfaces

`F : M → V` is an isometric immersion into a Euclidean space `V`.

## Main statements

* `IsIsometricImmersion.hessAt_comp`: the Hessian of `φ ∘ F` is
  `D²φ (dF u, dF v) + Dφ (II(u, v))`.
* `IsIsometricImmersion.hessAt_eq_zero_of_curve`: if `F ∘ γ` has a normal second derivative at `t`
  and `f` is constant along `γ`, then `Hess f (γ', γ') = 0` at `γ t`.
* `isMinimal_of_hessAt_eq_zero`: a hypersurface is minimal if the Hessians of its local equations
  vanish on the tangent vectors `(u, u)` of the hypersurface.
-/

open Set Filter Module Bundle CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The chain rule -/

/-- The derivative of `φ ∘ F` for a function `F` with values in a vector space. -/
theorem mvfderiv_comp_vectorSpace {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] {φ : W → W'} {F : M → W} {x : M}
    (hφ : DifferentiableAt ℝ φ (F x)) (hF : MDiffAt F x) (u : TangentSpace I x) :
    d% (fun y => φ (F y)) x u = fderiv ℝ φ (F x) (d% F x u) := by
  have h : HasMFDerivAt I 𝓘(ℝ, W') (fun y => φ (F y)) x
      ((fderiv ℝ φ (F x)).comp (d% F x) : TangentSpace I x →L[ℝ] W') :=
    hφ.hasFDerivAt.hasMFDerivAt.comp x hF.hasMFDerivAt
  exact congrArg (fun L => L u) h.mfderiv

/-- The derivative of `y ↦ L (A y) (B y)` for a function `L` with values in the linear maps. -/
theorem mvfderiv_clm_apply_vectorSpace {L : V → V →L[ℝ] ℝ} {A B : M → V} {x : M}
    (hL : DifferentiableAt ℝ L (A x)) (hA : MDiffAt A x) (hB : MDiffAt B x)
    (u : TangentSpace I x) : d% (fun y => L (A y) (B y)) x u =
      fderiv ℝ L (A x) (d% A x u) (B x) + L (A x) (d% B x u) := by
  have hAB : HasMFDerivAt I 𝓘(ℝ, V × V) (fun y => (A y, B y)) x
      ((d% A x).prod (d% B x) : TangentSpace I x →L[ℝ] V × V) :=
    ⟨hA.hasMFDerivAt.1.prodMk hB.hasMFDerivAt.1, by
      simpa using! hA.hasMFDerivAt.2.prodMk hB.hasMFDerivAt.2⟩
  have h1 : HasFDerivAt (fun p : V × V => L p.1 p.2)
      ((L (A x)).comp (ContinuousLinearMap.snd ℝ V V) +
        ((fderiv ℝ L (A x)).comp (ContinuousLinearMap.fst ℝ V V)).flip (B x)) (A x, B x) :=
    HasFDerivAt.clm_apply (x := (A x, B x))
      (hL.hasFDerivAt.comp (A x, B x) (hasFDerivAt_fst (p := (A x, B x)))) hasFDerivAt_snd
  have h2 := congrArg (fun T => T u) (h1.hasMFDerivAt.comp x hAB).mfderiv
  refine Eq.trans h2 ?_
  exact add_comm _ _

/-! ### The Hessian of a restricted function -/

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] [FiniteDimensional ℝ E]

namespace IsIsometricImmersion

variable {F : M → V} {x : M}

/-- **The Hessian of `φ ∘ F`** is `D²φ (dF u, dF v) + Dφ (II(u, v))`. -/
theorem hessAt_comp (hF : IsIsometricImmersion I F) {φ : V → ℝ} (hφ : ContDiffAt ℝ ∞ φ (F x))
    (u v : TangentSpace I x) : hessAt I (fun y => φ (F y)) x u v =
      fderiv ℝ (fderiv ℝ φ) (F x) (d% F x u) (d% F x v) +
        fderiv ℝ φ (F x) (secondFundamentalAt I F x u v) := by
  obtain ⟨Y, hY, rfl⟩ : ∃ Y : Π x : M, TangentSpace I x, CMDiffAt ∞ (T% Y) x ∧ Y x = v :=
    ⟨_, FiberBundle.contMDiffAt_extend I E v, FiberBundle.extend_apply_self E v⟩
  have hφF : CMDiffAt ∞ (fun y => φ (F y)) x := hφ.contMDiffAt.comp x (hF.contMDiff x)
  have hFd : ∀ y, MDiffAt F y := fun y => (hF.contMDiff y).mdifferentiableAt (by simp)
  have h1 : (fun y => d% (fun y => φ (F y)) y (Y y)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ φ (F y) (d% F y (Y y)) := by
    have h2 : ∀ᶠ z in 𝓝 (F x), DifferentiableAt ℝ φ z := by
      have h3 : ContDiffAt ℝ 1 φ (F x) := hφ.of_le (by exact_mod_cast le_top)
      exact (h3.eventually (by simp)).mono fun z hz => hz.differentiableAt one_ne_zero
    filter_upwards [(hF.contMDiff x).continuousAt.eventually h2] with y hy
    exact mvfderiv_comp_vectorSpace hy (hFd y) _
  have h4 : DifferentiableAt ℝ (fderiv ℝ φ) (F x) :=
    (hφ.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  rw [hessAt_apply hφF hY, mvfderiv_congr_of_eventuallyEq h1,
    mvfderiv_clm_apply_vectorSpace h4 (hFd x) (hF.mdiffAt_mvfderiv hY),
    hF.mvfderiv_eq hY, map_add,
    mvfderiv_comp_vectorSpace (hφ.differentiableAt (by simp)) (hFd x)]
  ring

/-- **The Hessian along a curve.** Let `c = F ∘ γ` have the first derivative `c'` near `t` and the
second derivative `a` at `t`, with `a` normal to `M`. If `f` is locally constant along `γ` at `t`,
then `Hess f (γ', γ') = 0` at `γ t`. -/
theorem hessAt_eq_zero_of_curve (hF : IsIsometricImmersion I F) {γ : ℝ → M} {t : ℝ}
    (hγ : ∀ᶠ r in 𝓝 t, MDifferentiableAt 𝓘(ℝ, ℝ) I γ r) {c' : ℝ → V}
    (hc : ∀ᶠ r in 𝓝 t, HasDerivAt (fun r => F (γ r)) (c' r) r) {a : V} (ha : HasDerivAt c' a t)
    (hn : ∀ w : TangentSpace I (γ t), (inner ℝ a (d% F (γ t) w) : ℝ) = 0) {f : M → ℝ}
    (hf : CMDiffAt ∞ f (γ t)) (h0 : ∀ᶠ r in 𝓝 t, f (γ r) = f (γ t)) :
    hessAt I f (γ t) (velocity I γ t) (velocity I γ t) = 0 := by
  have hFd : ∀ y, MDiffAt F y := fun y => (hF.contMDiff y).mdifferentiableAt (by simp)
  have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hγ.self_of_nhds
  -- the velocity in `V`
  have h1 : ∀ᶠ r in 𝓝 t, c' r = d% F (γ r) (velocity I γ r) := by
    filter_upwards [hγ, hc] with r h1 h2
    have h3 : HasFDerivAt (fun r => F (γ r))
        ((d% F (γ r)).comp (mfderiv 𝓘(ℝ, ℝ) I γ r) : ℝ →L[ℝ] V) r :=
      ((hFd (γ r)).hasMFDerivAt.comp r h1.hasMFDerivAt).hasFDerivAt
    exact h2.unique h3.hasDerivAt
  -- the gradient in `V`
  set G : M → V := fun y => d% F y (gradAt I f y) with hG
  have hgrad : CMDiffAt ∞ (T% (gradAt I f)) (γ t) := contMDiffAt_gradAt hf
  have h2 : HasDerivAt (fun r => G (γ r)) (d% G (γ t) (velocity I γ t)) t := by
    have h3 : HasFDerivAt (fun r => G (γ r))
        ((d% G (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ t) : ℝ →L[ℝ] V) t :=
      ((hF.mdiffAt_mvfderiv hgrad).hasMFDerivAt.comp t hγt.hasMFDerivAt).hasFDerivAt
    exact h3.hasDerivAt
  -- `⟪c', G ∘ γ⟫` is the derivative of `f ∘ γ`
  have h3 : ∀ᶠ r in 𝓝 t, (inner ℝ (c' r) (G (γ r)) : ℝ) = 0 := by
    have h4 : ∀ᶠ r in 𝓝 t, MDiffAt f (γ r) := by
      have h : CMDiffAt 1 f (γ t) := hf.of_le (by exact_mod_cast le_top)
      exact hγt.continuousAt.eventually (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h).mono
        fun _ hy => hy.mdifferentiableAt one_ne_zero)
    filter_upwards [h1, h4, hγ, h0.eventually_nhds] with r h5 h6 h7 h8
    rw [h5, hF.inner_eq, real_inner_comm, inner_gradAt]
    exact (hasDerivAt_comp_velocity h6 h7).unique
      ((hasDerivAt_const r (f (γ t))).congr_of_eventuallyEq h8)
  have h4 := ha.inner ℝ h2
  have h5 := h4.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h3)
  rw [hn, add_zero, h1.self_of_nhds, real_inner_comm, hF.inner_mvfderiv_mvfderiv hgrad] at h5
  exact h5

end IsIsometricImmersion

/-! ### Minimal hypersurfaces -/

/-- If a bilinear form `B` vanishes on `(u, u)` for all `u` orthogonal to `g`, then
`|g|² tr B = B (g, g)`. -/
theorem OrthonormalBasis.norm_sq_mul_sum_eq {W ι : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [Fintype ι] (b : OrthonormalBasis ι ℝ W) (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) {g : W}
    (h : ∀ u, inner ℝ g u = (0 : ℝ) → B u u = 0) : ‖g‖ ^ 2 * ∑ i, B (b i) (b i) = B g g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hg' : ‖g‖ ^ 2 ≠ 0 := by positivity
  set a : ι → ℝ := fun i => inner ℝ g (b i) / ‖g‖ ^ 2 with ha
  have h1 : ∀ i, B (b i) (b i) = a i * (B (b i) g + B g (b i)) - a i ^ 2 * B g g := by
    intro i
    have h2 := h (b i - a i • g) (by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ha]
      field_simp
      ring)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h2
    linear_combination h2
  have h2 : ∑ i, a i • b i = (‖g‖ ^ 2)⁻¹ • g := by
    refine Eq.trans ?_ (congrArg (fun w => (‖g‖ ^ 2)⁻¹ • w) (b.sum_repr g))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, b.repr_apply_apply, real_inner_comm, ← div_eq_inv_mul]
  have h3 : ∑ i, a i ^ 2 = (‖g‖ ^ 2)⁻¹ := by
    have h4 : ∑ i, inner ℝ g (b i) ^ 2 = ‖g‖ ^ 2 := by
      simpa [real_inner_comm] using b.sum_sq_norm_inner_right g
    simp only [ha, div_pow, ← Finset.sum_div, h4]
    field_simp
  have h4 : ∑ i, a i * B (b i) g = (‖g‖ ^ 2)⁻¹ * B g g := by
    have := congrArg (fun w => B w g) h2
    simpa [map_sum, LinearMap.sum_apply] using this
  have h5 : ∑ i, a i * B g (b i) = (‖g‖ ^ 2)⁻¹ * B g g := by
    have := congrArg (fun w => B g w) h2
    simpa [map_sum] using this
  simp only [h1, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib, h4, h5,
    ← Finset.sum_mul, h3]
  field_simp
  ring

/-- **A criterion for minimality**: the Hessians of the local equations of `S` vanish on the pairs
`(u, u)` of tangent vectors of `S`. -/
theorem isMinimal_of_hessAt_eq_zero {S : Set M} (h : ∀ U f, IsLocalEquation I S U f →
    ∀ x ∈ S ∩ U, ∀ u : TangentSpace I x, d% f x u = 0 → hessAt I f x u u = 0) :
    IsMinimal I S := by
  intro U f hf x hx
  refine (stdOrthonormalBasis ℝ (TangentSpace I x)).norm_sq_mul_sum_eq
    (LinearMap.mk₂ ℝ (hessAt I f x) ?_ ?_ ?_ ?_) (g := gradAt I f x) fun u hu => ?_
  · intro u v w
    rw [hessAt, map_add, inner_add_left]
    rfl
  · intro c u w
    rw [hessAt, map_smul, real_inner_smul_left]
    rfl
  · intro u v w
    exact inner_add_right _ _ _
  · intro c u w
    exact real_inner_smul_right _ _ _
  · exact h U f hf x hx u (by rwa [inner_gradAt] at hu)

end
