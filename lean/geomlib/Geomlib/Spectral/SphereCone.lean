/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.ConeHolonomy
import Geomlib.Manifold.Riemannian.LocalIsometry
import Geomlib.Spectral.RoundSphere

/-!
# The cone over the round sphere and over its quotients

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

The cone over the unit sphere of `V` is `V` without `0`, and its parallel fields are the constant
vectors `v`: at the point `x` of the sphere `v = ⟪v, x⟫ x + X`, where `X = v - ⟪v, x⟫ x` is the
gradient of the function `x ↦ ⟪v, x⟫`. If a local isometry `q` of the sphere is invariant under a
linear isometry `φ` of `V`, then `φ` is a parallel transport of the cone over the image of `q`.

## Main definitions

* `UnitSphere.tangentPart n x v`: the tangent vector `v - ⟪v, x⟫ x` at `x`.
* `UnitSphere.coneFrame n x`: the linear isometry `v ↦ (⟪v, x⟫, v - ⟪v, x⟫ x)` of `V` and the
  tangent space of the cone at `x`.

## Main statements

* `IsConeParallelOn.comp_localIsometry`: a local isometry maps parallel fields of the cone to
  parallel fields.
* `UnitSphere.isConeParallelOn`: constant vectors are parallel fields of the cone over the sphere.
* `UnitSphere.exists_mem_coneHolonomy`: a linear isometry `φ` with `q ∘ φ = q` is an element of the
  holonomy group of the cone over the image of `q`.
-/

open Set Filter Module Bundle Manifold CovariantDerivative Metric
open scoped Manifold Topology ContDiff

noncomputable section

/-! ### Local isometries -/

section push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N => TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun x : M => TangentSpace J x)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] [RiemannianBundle fun x : N => TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : N => TangentSpace I x] [FiniteDimensional ℝ E']
  [IsManifold J ∞ M] [RiemannianBundle fun x : M => TangentSpace J x]
  [IsContMDiffRiemannianBundle J ∞ E' fun x : M => TangentSpace J x] in
/-- The velocity of the image of a curve under a map of manifolds. -/
theorem velocity_map {q : N → M} {c : ℝ → N} {t : ℝ} (hq : MDifferentiableAt I J q (c t))
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c t) :
    velocity J (fun r => q (c r)) t = mfderiv I J q (c t) (velocity I c t) :=
  congrArg (fun L : ℝ →L[ℝ] E' => L 1) (mfderiv_comp t hq hc)

/-- **A local isometry maps parallel fields of the cone to parallel fields of the cone.** -/
theorem IsConeParallelOn.comp_localIsometry {q : N → M} (hq : IsLocalRiemannianIsometry I J q)
    {c : ℝ → N} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {f : ℝ → ℝ} {X : ∀ t, TangentSpace I (c t)}
    {s : Set ℝ} (h : IsConeParallelOn I c f X s) :
    IsConeParallelOn J (fun t => q (c t)) f (fun t => mfderiv I J q (c t) (X t)) s := by
  have hv : ∀ t, velocity J (fun r => q (c r)) t = mfderiv I J q (c t) (velocity I c t) :=
    fun t => velocity_map (hq.mdifferentiableAt _) (hc.mdifferentiableAt (by simp))
  refine ⟨fun t ht => ?_, fun Y hY t ht => ?_⟩
  · rw [hv, hq.inner_eq]
    exact h.1 t ht
  · have h1 := h.2 (hq.pull Y) (fun x => hq.contMDiffAt_pull (hY (q x))) t ht
    have h2 : ∀ (x : N) (u : TangentSpace I x),
        (inner ℝ (mfderiv I J q x u) (Y (q x)) : ℝ) = inner ℝ u (hq.pull Y x) := fun x u => by
      rw [← hq.inner_eq, hq.mfderiv_pull]
    simp only [h2, hv]
    rw [← hq.mfderiv_leviCivitaConnection (mdiffAt_vectorField (hY (q (c t)))), hq.inner_eq]
    exact h1

end push

/-! ### The sphere -/

namespace UnitSphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (n : ℕ)
  [Fact (finrank ℝ V = n + 1)]

/-- The tangent part `v - ⟪v, x⟫ x` of a vector `v` at the point `x` of the sphere: the gradient of
the function `x ↦ ⟪v, x⟫`. -/
def tangentPart (v : V) (x : UnitSphere V) : TangentSpace (𝓡 n) x :=
  gradAt (𝓡 n) (fun y : UnitSphere V => (inner ℝ v (coe y) : ℝ)) x

variable {n}

/-- The derivative of the inclusion of the sphere is injective. -/
theorem injective_mvfderiv_coe (x : UnitSphere V) :
    Function.Injective (mvfderiv (𝓡 n) (coe : UnitSphere V → V) x) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  rw [← norm_eq_zero, ← norm_mvfderiv_coe, hu, norm_zero]

/-- The function `x ↦ ⟪v, x⟫` on the sphere is smooth. -/
theorem contMDiff_inner_coe (v : V) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y : UnitSphere V => (inner ℝ v (coe y) : ℝ) :=
  (innerSL ℝ v).contDiff.contMDiff.comp contMDiff_coe

/-- The derivative of `x ↦ ⟪v, x⟫` on the sphere. -/
theorem mvfderiv_const_inner_coe (v : V) (x : UnitSphere V) (u : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y : UnitSphere V => (inner ℝ v (coe y) : ℝ)) x u =
      inner ℝ v (mvfderiv (𝓡 n) coe x u) := by
  have h := mvfderiv_comp_vectorSpace (F := (coe : UnitSphere V → V)) (φ := innerSL ℝ v)
    (innerSL ℝ v).differentiableAt (mdiffAt_coe x) u
  rw [(innerSL ℝ v).fderiv] at h
  exact h

/-- The scalar product of a tangent vector with the tangential part of `v`. -/
theorem inner_tangentPart (v : V) (x : UnitSphere V) (u : TangentSpace (𝓡 n) x) :
    (inner ℝ (tangentPart n v x) u : ℝ) = inner ℝ v (mvfderiv (𝓡 n) coe x u) :=
  (inner_gradAt _ x u).trans (mvfderiv_const_inner_coe v x u)

/-- The tangent part, as a vector of `V`. -/
theorem mvfderiv_coe_tangentPart (v : V) (x : UnitSphere V) :
    mvfderiv (𝓡 n) coe x (tangentPart n v x) = v - (inner ℝ v x.1 : ℝ) • x.1 := by
  obtain ⟨u, hu⟩ := exists_mvfderiv_coe_eq (n := n) x (a := v - (inner ℝ v x.1 : ℝ) • x.1) (by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_coe,
      real_inner_comm x.1 v]
    ring)
  rw [← hu]
  congr 1
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_tangentPart, ← isIsometricImmersion_coe.inner_eq x u w]
  have h1 : mvfderiv (𝓡 n) (coe : UnitSphere V → V) x u = v - (inner ℝ v x.1 : ℝ) • x.1 := hu
  rw [h1, inner_sub_left, real_inner_smul_left, real_inner_comm, real_inner_comm _ x.1,
    inner_mvfderiv_coe, mul_zero, sub_zero]

variable (n) in
/-- **The frame of the cone at `x`**: the vector `v` has the radial part `⟪v, x⟫` and the tangent
part `v - ⟪v, x⟫ x`. -/
def coneFrame (x : UnitSphere V) : V ≃ₗᵢ[ℝ] ConeTangent (𝓡 n) x :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun v => WithLp.toLp 2 ((inner ℝ v x.1 : ℝ), tangentPart n v x)
      map_add' := fun v w => by
        rw [← WithLp.toLp_add, Prod.mk_add_mk, inner_add_left]
        congr 2
        refine injective_mvfderiv_coe x ?_
        rw [map_add, mvfderiv_coe_tangentPart, mvfderiv_coe_tangentPart, mvfderiv_coe_tangentPart,
          inner_add_left, add_smul]
        abel
      map_smul' := fun r v => by
        rw [RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk, real_inner_smul_left, smul_eq_mul]
        congr 2
        refine injective_mvfderiv_coe x ?_
        rw [map_smul, mvfderiv_coe_tangentPart, mvfderiv_coe_tangentPart, real_inner_smul_left,
          smul_sub, smul_smul]
      norm_map' := fun v => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(inner ℝ v x.1 : ℝ)‖ ^ 2 + ‖tangentPart n v x‖ ^ 2 = ‖v‖ ^ 2
        rw [← norm_mvfderiv_coe, mvfderiv_coe_tangentPart, norm_sub_sq_real, norm_smul, norm_coe,
          inner_smul_right, Real.norm_eq_abs, mul_one, sq_abs]
        ring }
    fun w => by
      obtain ⟨⟨r, u⟩, rfl⟩ := (WithLp.equiv 2 (ℝ × TangentSpace (𝓡 n) x)).symm.surjective w
      refine ⟨r • x.1 + mvfderiv (𝓡 n) coe x u, ?_⟩
      have h1 : (inner ℝ (r • x.1 + mvfderiv (𝓡 n) coe x u) x.1 : ℝ) = r := by
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_coe,
          inner_mvfderiv_coe]
        ring
      have h2 : tangentPart n (r • x.1 + mvfderiv (𝓡 n) coe x u) x = u := by
        refine injective_mvfderiv_coe x ?_
        rw [mvfderiv_coe_tangentPart, h1, add_sub_cancel_left]
      change WithLp.toLp 2 ((inner ℝ (r • x.1 + mvfderiv (𝓡 n) coe x u) x.1 : ℝ),
        tangentPart n (r • x.1 + mvfderiv (𝓡 n) coe x u) x) = WithLp.toLp 2 (r, u)
      rw [h1, h2]

/-- The components of `v` in the tangent space of the cone. -/
theorem coneFrame_apply (x : UnitSphere V) (v : V) :
    coneFrame n x v = WithLp.toLp 2 ((inner ℝ v x.1 : ℝ), tangentPart n v x) := rfl

/-- `∇_u (v - ⟪v, x⟫ x) = - ⟪v, x⟫ u` on the sphere. -/
theorem inner_leviCivitaConnection_tangentPart (v : V) (x : UnitSphere V)
    (u w : TangentSpace (𝓡 n) x) :
    (inner ℝ (leviCivitaConnection (𝓡 n) (UnitSphere V) (tangentPart n v) x u) w : ℝ) =
      -(inner ℝ v x.1 : ℝ) * inner ℝ u w := by
  have h := isIsometricImmersion_coe.hessAt_comp (I := 𝓡 n) (x := x) (φ := innerSL ℝ v)
    (innerSL ℝ v).contDiff.contDiffAt u w
  have h1 : fderiv ℝ (fun y => innerSL ℝ v y) = fun _ => innerSL ℝ v :=
    funext fun y => (innerSL ℝ v).fderiv
  refine Eq.trans h ?_
  rw [h1, fderiv_fun_const, secondFundamentalAt_coe]
  simp only [_root_.zero_apply, zero_add, map_smul, innerSL_apply_apply, smul_eq_mul]
  ring

/-- **A constant vector is a parallel field of the cone over the sphere**, along every smooth
curve of the sphere. -/
theorem isConeParallelOn {c : ℝ → UnitSphere V} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ c) (v : V)
    (s : Set ℝ) : IsConeParallelOn (𝓡 n) c (fun t => inner ℝ v (c t).1)
      (fun t => tangentPart n v (c t)) s := by
  have hc1 : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) c t := fun t => hc.mdifferentiableAt (by simp)
  have hs : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, tangentPart n v x⟩ : TangentBundle (𝓡 n) (UnitSphere V)) := fun x =>
    contMDiffAt_gradAt (contMDiff_inner_coe v x)
  refine ⟨fun t _ => ?_, fun Y hY t _ => ?_⟩
  · have h1 := hasDerivAt_comp_velocity (I := 𝓡 n)
      (mdiffAt_function (contMDiff_inner_coe (n := n) v (c t))) (hc1 t)
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    rw [real_inner_comm, inner_tangentPart, mvfderiv_const_inner_coe]
  · have h1 := hasDerivAt_comp_velocity (I := 𝓡 n) (f := fun y =>
      (inner ℝ (tangentPart n v y) (Y y) : ℝ))
      (mdiffAt_function (contMDiffAt_inner_tangent (hs (c t)) (hY (c t)))) (hc1 t)
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    rw [mvfderiv_inner_tangent (mdiffAt_vectorField (hs (c t))) (mdiffAt_vectorField (hY (c t))),
      inner_leviCivitaConnection_tangentPart]
    ring

/-! ### Linear isometries -/

/-- A linear isometry gives a smooth map of the sphere. -/
theorem contMDiff_map (φ : V ≃ₗᵢ[ℝ] V) : ContMDiff (𝓡 n) (𝓡 n) ∞ (map φ) := by
  have h : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ fun x : UnitSphere V => φ (coe x) :=
    φ.contDiff.contMDiff.comp contMDiff_coe
  exact h.codRestrict_sphere (n := n) fun x => (map φ x).2

/-- The derivative of the map of the sphere that belongs to `φ` is `φ`. -/
theorem mvfderiv_coe_mfderiv_map (φ : V ≃ₗᵢ[ℝ] V) (x : UnitSphere V) (u : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) coe (map φ x) (mfderiv (𝓡 n) (𝓡 n) (map φ) x u) =
      φ (mvfderiv (𝓡 n) coe x u) := by
  have h1 := mfderiv_comp x (mdiffAt_coe (n := n) (map φ x))
    ((contMDiff_map (n := n) φ x).mdifferentiableAt (by simp))
  have h2 := mvfderiv_comp_vectorSpace (F := (coe : UnitSphere V → V))
    (φ := (φ : V → V)) φ.differentiableAt (mdiffAt_coe x) u
  have h3 : fderiv ℝ (φ : V → V) (coe x) = (φ.toContinuousLinearEquiv : V →L[ℝ] V) :=
    φ.toContinuousLinearEquiv.fderiv
  rw [h3] at h2
  exact (congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] V => L u) h1).symm.trans h2

/-- A linear isometry maps the tangent part of `v` to the tangent part of `φ v`. -/
theorem mfderiv_map_tangentPart (φ : V ≃ₗᵢ[ℝ] V) (v : V) (x : UnitSphere V) :
    mfderiv (𝓡 n) (𝓡 n) (map φ) x (tangentPart n v x) = tangentPart n (φ v) (map φ x) := by
  refine injective_mvfderiv_coe _ ?_
  rw [mvfderiv_coe_mfderiv_map, mvfderiv_coe_tangentPart, mvfderiv_coe_tangentPart, coe_map,
    φ.inner_map_map, map_sub, map_smul]

/-- **Two points of the sphere are joined by a smooth curve.** -/
theorem exists_contMDiff_curve (hn : 0 < n) (x y : UnitSphere V) :
    ∃ c : ℝ → UnitSphere V, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ c ∧ c 0 = x ∧ c 1 = y := by
  obtain ⟨e, he, hxe, hy⟩ := exists_greatCircle_eq hn x y
  refine ⟨fun t => greatCircle x e he hxe (t * InnerProductGeometry.angle x.1 y.1),
    (contMDiff_greatCircle n).comp (contDiff_id.mul contDiff_const).contMDiff, ?_, ?_⟩
  · simp only [zero_mul]
    exact greatCircle_zero
  · simpa only [one_mul] using hy

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun x : M => TangentSpace J x)]

/-- The frame of the cone over the image of a local isometry of the sphere. -/
def _root_.IsLocalRiemannianIsometry.coneFrame {q : UnitSphere V → M}
    (hq : IsLocalRiemannianIsometry (𝓡 n) J q) (x : UnitSphere V) :
    V ≃ₗᵢ[ℝ] ConeTangent J (q x) :=
  (UnitSphere.coneFrame n x).trans
    (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ ℝ) (hq.tangentEquiv x))

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ M]
  [IsContMDiffRiemannianBundle J ∞ E' fun x : M => TangentSpace J x] in
/-- The frame at `q x` is the image of the frame at `x`. -/
theorem _root_.IsLocalRiemannianIsometry.coneFrame_apply {q : UnitSphere V → M}
    (hq : IsLocalRiemannianIsometry (𝓡 n) J q) (x : UnitSphere V) (v : V) :
    hq.coneFrame x v =
      WithLp.toLp 2 ((inner ℝ v x.1 : ℝ), mfderiv (𝓡 n) J q x (tangentPart n v x)) := rfl

/-- **A linear isometry `φ` with `q ∘ φ = q` is a parallel transport of the cone over the image of
the local isometry `q`.** -/
theorem exists_mem_coneHolonomy (hn : 0 < n) {q : UnitSphere V → M}
    (hq : IsLocalRiemannianIsometry (𝓡 n) J q) {φ : V ≃ₗᵢ[ℝ] V} (hφ : ∀ x, q (map φ x) = q x)
    (x : UnitSphere V) :
    ∃ A ∈ coneHolonomy J (q x), ∀ v, A (hq.coneFrame x v) = hq.coneFrame x (φ v) := by
  set e := hq.coneFrame x
  obtain ⟨y, rfl⟩ : ∃ y, map φ y = x := (map φ).surjective x
  obtain ⟨c, hc, h0, h1⟩ := exists_contMDiff_curve hn (map φ y) y
  let A : ConeTangent J (q (map φ y)) →L[ℝ] ConeTangent J (q (map φ y)) :=
    ((e.symm.trans φ).trans e).toContinuousLinearEquiv
  have hA : ∀ v, A (e v) = e (φ v) := fun v => congrArg (fun w => e (φ w)) (e.symm_apply_apply v)
  -- a change of the base point
  have key : ∀ {a b : UnitSphere V} (h : a = b) (h' : q a = q b) (v : V),
      (h' ▸ mfderiv (𝓡 n) J q a (tangentPart n v a) : TangentSpace J (q b)) =
        mfderiv (𝓡 n) J q b (tangentPart n v b) := by
    rintro a b rfl _ v
    rfl
  have key' : ∀ {a : UnitSphere V} (h : a = y) (h' : q a = q (map φ y)) (v : V),
      (h' ▸ mfderiv (𝓡 n) J q a (tangentPart n v a) : TangentSpace J (q (map φ y))) =
        mfderiv (𝓡 n) J q (map φ y) (tangentPart n (φ v) (map φ y)) := by
    rintro a rfl h' v
    have h2 : q ∘ map φ = q := funext hφ
    have h3 := mfderiv_comp a (hq.mdifferentiableAt (map φ a))
      ((contMDiff_map (n := n) φ a).mdifferentiableAt (by simp))
    rw [h2] at h3
    have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] E' => L (tangentPart n v a)) h3
    rw [← mfderiv_map_tangentPart]
    refine Eq.trans ?_ h4
    have h5 : ∀ {p r : M} (h : p = r) (w : TangentSpace J p),
        (show E' from (h ▸ w : TangentSpace J r)) = (show E' from w) := by
      rintro p r rfl w
      rfl
    exact h5 h' _
  refine ⟨A, ⟨fun t => q (c t), hq.contMDiff.comp hc, congrArg q h0,
    (congrArg q h1).trans (hφ y).symm, fun w => ?_⟩, hA⟩
  obtain ⟨v, rfl⟩ := e.surjective w
  refine ⟨_, _, (isConeParallelOn hc v (Icc 0 1)).comp_localIsometry hq hc, ?_, ?_⟩
  · rw [key h0, h0]
    rfl
  · rw [hA, key' h1, h1]
    have h2 : (inner ℝ v y.1 : ℝ) = inner ℝ (φ v) (map φ y).1 := by
      rw [coe_map, φ.inner_map_map]
    rw [h2]
    rfl

end UnitSphere

end
