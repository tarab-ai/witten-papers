/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.CurvatureIdentities
import Geomlib.Manifold.Riemannian.Rescale

/-!
# Local isometries of Riemannian manifolds

`q : N → M` is smooth, and its derivatives are linear isometries of the tangent spaces. Then the
Levi-Civita connection, the curvature, the gradient, the Hessian and the Laplacian of `M` are those
of `N`.

## Definitions

* `IsLocalRiemannianIsometry I J q`.
* `IsLocalRiemannianIsometry.tangentEquiv`: the derivative as a linear isometry.

## Main statements

* `IsLocalRiemannianIsometry.mfderiv_leviCivitaConnection`: `dq (∇_u q^*Y) = ∇_{dq u} Y`.
* `IsLocalRiemannianIsometry.curvatureAt_eq`: `R(dq u, dq v) dq w = dq (R(u, v) w)`.
* `IsLocalRiemannianIsometry.ricciAt_eq`: `Ric(dq v, dq w) = Ric(v, w)`.
* `IsLocalRiemannianIsometry.mfderiv_gradAt`, `hessAt_eq`: the gradient and the Hessian.
  The Laplacian is in `Geomlib/Manifold/Riemannian/FlatChart.lean`.
-/

open Set Filter Module Bundle CovariantDerivative VectorField
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]

variable (I J) in
/-- `q` is smooth, and its derivative at every point is a linear isometry of the tangent spaces. -/
structure IsLocalRiemannianIsometry (q : N → M) : Prop where
  contMDiff : ContMDiff I J ∞ q
  isInvertible : ∀ x, (mfderiv I J q x).IsInvertible
  inner_eq : ∀ (x : N) (u v : TangentSpace I x),
    (inner ℝ (mfderiv I J q x u) (mfderiv I J q x v) : ℝ) = inner ℝ u v

private theorem two_le_infty : (2 : ℕ∞ω) ≤ ∞ := by
  exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

omit [RiemannianBundle (fun x : N => TangentSpace I x)] in
private theorem isManifold_minSmoothness : IsManifold I (minSmoothness ℝ 2) N := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact IsManifold.of_le two_le_infty

namespace IsLocalRiemannianIsometry

variable {q : N → M}

omit [IsManifold I ∞ N] [IsManifold J ∞ M] in
theorem norm_mfderiv (hq : IsLocalRiemannianIsometry I J q) (x : N) (u : TangentSpace I x) :
    ‖mfderiv I J q x u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner u, hq.inner_eq]

omit [IsManifold I ∞ N] [IsManifold J ∞ M] in
theorem mdifferentiableAt (hq : IsLocalRiemannianIsometry I J q) (x : N) :
    MDifferentiableAt I J q x :=
  (hq.contMDiff x).mdifferentiableAt (by simp)

omit [IsManifold I ∞ N] [IsManifold J ∞ M] in
theorem surjective_mfderiv (hq : IsLocalRiemannianIsometry I J q) (x : N) :
    Function.Surjective (mfderiv I J q x) := by
  obtain ⟨L, hL⟩ := hq.isInvertible x
  rw [← hL]
  exact L.surjective

/-- The derivative of a local isometry as a linear isometry of the tangent spaces. -/
def tangentEquiv (hq : IsLocalRiemannianIsometry I J q) (x : N) :
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace J (q x) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (mfderiv I J q x).toLinearMap, norm_map' := hq.norm_mfderiv x }
    (hq.surjective_mfderiv x)

omit [IsManifold I ∞ N] [IsManifold J ∞ M] in
theorem tangentEquiv_apply (hq : IsLocalRiemannianIsometry I J q) (x : N) (u : TangentSpace I x) :
    hq.tangentEquiv x u = mfderiv I J q x u := rfl

/-! ### Functions -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

omit [IsManifold I ∞ N] [IsManifold J ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem mvfderiv_comp (hq : IsLocalRiemannianIsometry I J q) {f : M → ℝ} {x : N}
    (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f (q x)) (u : TangentSpace I x) :
    mvfderiv I (f ∘ q) x u = mvfderiv J f (q x) (mfderiv I J q x u) :=
  congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L u) (mfderiv_comp x hf (hq.mdifferentiableAt x))

/-- The gradient of `f ∘ q` is mapped to the gradient of `f`. -/
theorem mfderiv_gradAt (hq : IsLocalRiemannianIsometry I J q) {f : M → ℝ} {x : N}
    (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f (q x)) :
    mfderiv I J q x (gradAt I (f ∘ q) x) = gradAt J f (q x) := by
  refine ext_inner_right ℝ fun w => ?_
  obtain ⟨w, rfl⟩ := hq.surjective_mfderiv x w
  rw [hq.inner_eq, inner_gradAt, inner_gradAt, hq.mvfderiv_comp hf]

/-! ### The Levi-Civita connection -/

/-- The vector field on `N` that corresponds to the vector field `Y` on `M`. -/
def pull (_ : IsLocalRiemannianIsometry I J q) (Y : Π y : M, TangentSpace J y) (x : N) :
    TangentSpace I x := mpullback I J q Y x

omit [IsManifold I ∞ N] [IsManifold J ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem mfderiv_pull (hq : IsLocalRiemannianIsometry I J q) (Y : Π y : M, TangentSpace J y)
    (x : N) : mfderiv I J q x (hq.pull Y x) = Y (q x) := by
  obtain ⟨L, hL⟩ := hq.isInvertible x
  rw [pull, mpullback_apply, ← hL, ContinuousLinearMap.inverse_equiv]
  exact L.apply_symm_apply _

omit [IsManifold I ∞ N] [IsManifold J ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem injective_mfderiv (hq : IsLocalRiemannianIsometry I J q) (x : N) :
    Function.Injective (mfderiv I J q x) := (hq.tangentEquiv x).injective

omit [IsManifold I ∞ N] [IsManifold J ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem eq_pull (hq : IsLocalRiemannianIsometry I J q) {Y : Π y : M, TangentSpace J y} {x : N}
    {u : TangentSpace I x} (h : mfderiv I J q x u = Y (q x)) : u = hq.pull Y x :=
  hq.injective_mfderiv x (h.trans (hq.mfderiv_pull Y x).symm)

omit [FiniteDimensional ℝ E'] in
theorem contMDiffAt_pull [CompleteSpace E'] (hq : IsLocalRiemannianIsometry I J q)
    {Y : Π y : M, TangentSpace J y}
    {x : N} (hY : CMDiffAt ∞ (T% Y) (q x)) : CMDiffAt ∞ (T% (hq.pull Y)) x :=
  hY.mpullback_vectorField_preimage (hq.contMDiff x) (hq.isInvertible x) le_rfl

omit [FiniteDimensional ℝ E'] in
theorem mdiffAt_pull [CompleteSpace E'] (hq : IsLocalRiemannianIsometry I J q)
    {Y : Π y : M, TangentSpace J y}
    {x : N} (hY : MDiffAt (T% Y) (q x)) : MDiffAt (T% (hq.pull Y)) x :=
  hY.mpullback_vectorField (hq.contMDiff x) (hq.isInvertible x) two_le_infty

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun x : M => TangentSpace J x)]

/-- **The Levi-Civita connection is preserved**: `dq (∇_u q^*Y) = ∇_{dq u} Y`. -/
theorem mfderiv_leviCivitaConnection (hq : IsLocalRiemannianIsometry I J q)
    {Y : Π y : M, TangentSpace J y} {x : N} (hY : MDiffAt (T% Y) (q x)) (u : TangentSpace I x) :
    mfderiv I J q x (leviCivitaConnection I N (hq.pull Y) x u) =
      leviCivitaConnection J M Y (q x) (mfderiv I J q x u) := by
  have := isManifold_minSmoothness (I := I) (N := N)
  have := isManifold_minSmoothness (I := J) (N := M)
  refine ext_inner_right ℝ fun w => ?_
  obtain ⟨w, rfl⟩ := hq.surjective_mfderiv x w
  rw [hq.inner_eq]
  -- extend the two vectors to vector fields on `M`
  set X : Π y : M, TangentSpace J y := FiberBundle.extend E' (mfderiv I J q x u)
  set Z : Π y : M, TangentSpace J y := FiberBundle.extend E' (mfderiv I J q x w)
  have hX : MDiffAt (T% X) (q x) := mdiffAt_vectorField (FiberBundle.contMDiffAt_extend J E' _)
  have hZ : MDiffAt (T% Z) (q x) := mdiffAt_vectorField (FiberBundle.contMDiffAt_extend J E' _)
  have hXx : X (q x) = mfderiv I J q x u := FiberBundle.extend_apply_self ..
  have hZx : Z (q x) = mfderiv I J q x w := FiberBundle.extend_apply_self ..
  have hu : u = hq.pull X x := hq.eq_pull hXx.symm
  have hw : w = hq.pull Z x := hq.eq_pull hZx.symm
  have hd : ∀ {V W : Π y : M, TangentSpace J y}, MDiffAt (T% V) (q x) →
      MDiffAt (T% W) (q x) → ∀ U : Π y : M, TangentSpace J y,
      d% (fun y => (inner ℝ (hq.pull V y) (hq.pull W y) : ℝ)) x (hq.pull U x) =
        d% (fun y => (inner ℝ (V y) (W y) : ℝ)) (q x) (U (q x)) := fun {V W} hV hW U => by
    have h1 : (fun y => (inner ℝ (hq.pull V y) (hq.pull W y) : ℝ)) =
        (fun y => (inner ℝ (V y) (W y) : ℝ)) ∘ q := funext fun y => by
      rw [Function.comp_apply, ← hq.inner_eq, hq.mfderiv_pull, hq.mfderiv_pull]
    have h2 : MDiffAt (fun y => (inner ℝ (V y) (W y) : ℝ)) (q x) :=
      MDifferentiableAt.inner_bundle hV hW
    rw [h1, hq.mvfderiv_comp h2, hq.mfderiv_pull]
  have hb : ∀ {V W : Π y : M, TangentSpace J y}, MDiffAt (T% V) (q x) →
      MDiffAt (T% W) (q x) → ∀ U : Π y : M, TangentSpace J y,
      (inner ℝ (hq.pull U x) (mlieBracket I (hq.pull V) (hq.pull W) x) : ℝ) =
        inner ℝ (U (q x)) (mlieBracket J V W (q x)) := fun {V W} hV hW U => by
    have h1 : mlieBracket I (hq.pull V) (hq.pull W) x = hq.pull (mlieBracket J V W) x :=
      (mpullback_mlieBracket hV hW
        (hq.contMDiff x) (by simp)).symm
    rw [h1, ← hq.inner_eq, hq.mfderiv_pull, hq.mfderiv_pull]
  rw [← hXx, ← hZx, leviCivitaConnection_apply_inner J hX
    hY hZ]
  conv_lhs => rw [hu, hw]
  rw [leviCivitaConnection_apply_inner I (hq.mdiffAt_pull hX)
    (hq.mdiffAt_pull hY) (hq.mdiffAt_pull hZ),
    hd hY hZ, hd hZ hX, hd hX hY]
  simp only [hb hX hZ, hb hY hX, hb hZ hY]

/-- The same for the vector fields themselves. -/
theorem leviCivitaConnection_pull (hq : IsLocalRiemannianIsometry I J q)
    {X Y : Π y : M, TangentSpace J y} {x : N} (hY : MDiffAt (T% Y) (q x)) :
    leviCivitaConnection I N (hq.pull Y) x (hq.pull X x) =
      hq.pull (fun y => leviCivitaConnection J M Y y (X y)) x := by
  refine hq.eq_pull ?_
  rw [hq.mfderiv_leviCivitaConnection hY, hq.mfderiv_pull]

/-- **The curvature is preserved.** -/
theorem curvatureAt_eq (hq : IsLocalRiemannianIsometry I J q) (x : N) (u v w : TangentSpace I x) :
    curvatureAt J (q x) (mfderiv I J q x u) (mfderiv I J q x v) (mfderiv I J q x w) =
      mfderiv I J q x (curvatureAt I x u v w) := by
  set X : Π y : M, TangentSpace J y := FiberBundle.extend E' (mfderiv I J q x u)
  set Y : Π y : M, TangentSpace J y := FiberBundle.extend E' (mfderiv I J q x v)
  set Z : Π y : M, TangentSpace J y := FiberBundle.extend E' (mfderiv I J q x w)
  have hX : CMDiffAt ∞ (T% X) (q x) := FiberBundle.contMDiffAt_extend J E' _
  have hY : CMDiffAt ∞ (T% Y) (q x) := FiberBundle.contMDiffAt_extend J E' _
  have hZ : CMDiffAt ∞ (T% Z) (q x) := FiberBundle.contMDiffAt_extend J E' _
  have hXx : X (q x) = mfderiv I J q x u := FiberBundle.extend_apply_self ..
  have hYx : Y (q x) = mfderiv I J q x v := FiberBundle.extend_apply_self ..
  have hZx : Z (q x) = mfderiv I J q x w := FiberBundle.extend_apply_self ..
  rw [curvatureField_eq_curvatureAt' hX hY hZ hXx hYx hZx, curvatureField_eq_curvatureAt'
    (hq.contMDiffAt_pull hX) (hq.contMDiffAt_pull hY) (hq.contMDiffAt_pull hZ)
    (hq.eq_pull hXx.symm).symm (hq.eq_pull hYx.symm).symm (hq.eq_pull hZx.symm).symm]
  have := isManifold_minSmoothness (I := I) (N := N)
  have := isManifold_minSmoothness (I := J) (N := M)
  have hZ' : ∀ᶠ y in 𝓝 x, MDiffAt (T% Z) (q y) :=
    (hq.contMDiff x).continuousAt.eventually hZ.eventually_mdifferentiableAt_tangent
  have hc : ∀ {V W : Π y : M, TangentSpace J y}, CMDiffAt ∞ (T% V) (q x) →
      mfderiv I J q x (leviCivitaConnection I N (fun y => leviCivitaConnection I N (hq.pull Z) y
        (hq.pull V y)) x (hq.pull W x)) = leviCivitaConnection J M (fun y =>
          leviCivitaConnection J M Z y (V y)) (q x) (W (q x)) := fun {V W} hV => by
    have h1 := contMDiffAt_leviCivitaConnection hV hZ
    rw [leviCivitaConnection_congr (contMDiffAt_leviCivitaConnection (hq.contMDiffAt_pull hV)
      (hq.contMDiffAt_pull hZ)) (hq.contMDiffAt_pull h1) (hZ'.mono fun y hy =>
        hq.leviCivitaConnection_pull hy),
      hq.mfderiv_leviCivitaConnection (mdiffAt_vectorField h1), hq.mfderiv_pull]
  have h2 : mlieBracket I (hq.pull X) (hq.pull Y) x = hq.pull (mlieBracket J X Y) x :=
    (mpullback_mlieBracket (mdiffAt_vectorField hX) (mdiffAt_vectorField hY)
      (hq.contMDiff x) (by simp)).symm
  rw [curvatureField, curvatureField, map_sub, map_sub, hc hY, hc hX, h2,
    hq.mfderiv_leviCivitaConnection (mdiffAt_vectorField hZ), hq.mfderiv_pull]

/-- **The Ricci tensor is preserved.** -/
theorem ricciAt_eq (hq : IsLocalRiemannianIsometry I J q) (x : N) (v w : TangentSpace I x) :
    ricciAt J (q x) (mfderiv I J q x v) (mfderiv I J q x w) = ricciAt I x v w := by
  have h : curvatureEnd J (q x) (mfderiv I J q x v) (mfderiv I J q x w) =
      (hq.tangentEquiv x).toLinearEquiv.conj (curvatureEnd I x v w) := LinearMap.ext fun u => by
    obtain ⟨u, rfl⟩ := (hq.tangentEquiv x).surjective u
    refine (hq.curvatureAt_eq x u v w).trans ?_
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_symm_toLinearEquiv,
      LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [ricciAt_eq_trace, ricciAt_eq_trace, h, LinearMap.trace_conj']

theorem ricciNonneg_iff (hq : IsLocalRiemannianIsometry I J q) (hs : Function.Surjective q) :
    RicciNonneg J M ↔ RicciNonneg I N := by
  refine ⟨fun h x v => (hq.ricciAt_eq x v v).symm ▸ h _ _, fun h y v => ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨v, rfl⟩ := hq.surjective_mfderiv x v
  exact (hq.ricciAt_eq x v v) ▸ h x v

theorem ricciFlat_iff (hq : IsLocalRiemannianIsometry I J q) (hs : Function.Surjective q) :
    RicciFlat J M ↔ RicciFlat I N := by
  refine ⟨fun h x v w => (hq.ricciAt_eq x v w).symm.trans (h _ _ _), fun h y v w => ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨v, rfl⟩ := hq.surjective_mfderiv x v
  obtain ⟨w, rfl⟩ := hq.surjective_mfderiv x w
  exact (hq.ricciAt_eq x v w).trans (h x v w)

theorem sectionalNonneg_iff (hq : IsLocalRiemannianIsometry I J q)
    (hs : Function.Surjective q) : SectionalNonneg J M ↔ SectionalNonneg I N := by
  have h1 : ∀ (x : N) (u v : TangentSpace I x), (inner ℝ (curvatureAt J (q x)
      (mfderiv I J q x u) (mfderiv I J q x v) (mfderiv I J q x v)) (mfderiv I J q x u) : ℝ) =
        inner ℝ (curvatureAt I x u v v) u := fun x u v => by
    rw [hq.curvatureAt_eq, hq.inner_eq]
  refine ⟨fun h x u v => h1 x u v ▸ h _ _ _, fun h y u v => ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨u, rfl⟩ := hq.surjective_mfderiv x u
  obtain ⟨v, rfl⟩ := hq.surjective_mfderiv x v
  exact (h1 x u v).symm ▸ h x u v

/-! ### The Hessian and the Laplacian -/

/-- The Hessian is preserved. -/
theorem hessAt_eq (hq : IsLocalRiemannianIsometry I J q) {f : M → ℝ}
    {x : N} (hf : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ f (q x)) (u v : TangentSpace I x) :
    hessAt J f (q x) (mfderiv I J q x u) (mfderiv I J q x v) = hessAt I (f ∘ q) x u v := by
  have h0 : ∀ᶠ y in 𝓝 x, MDifferentiableAt J 𝓘(ℝ, ℝ) f (q y) := by
    have : IsManifold J 1 M := IsManifold.of_le (n := ∞) (by simp)
    have h4 := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hf.of_le (m := 1) (by simp))
    exact (hq.contMDiff x).continuousAt.eventually
      (h4.mono fun y hy => hy.mdifferentiableAt one_ne_zero)
  have h1 : ∀ᶠ y in 𝓝 x, gradAt I (f ∘ q) y = hq.pull (gradAt J f) y := h0.mono fun y hy =>
    hq.eq_pull (hq.mfderiv_gradAt hy)
  have h2 : CMDiffAt ∞ (T% (gradAt J f)) (q x) := contMDiffAt_gradAt hf
  have h3 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (f ∘ q) x := hf.comp x (hq.contMDiff x)
  rw [hessAt, hessAt,
    leviCivitaConnection_congr (contMDiffAt_gradAt h3) (hq.contMDiffAt_pull h2) h1,
    ← hq.mfderiv_leviCivitaConnection (mdiffAt_vectorField h2), hq.inner_eq]

end IsLocalRiemannianIsometry

end
