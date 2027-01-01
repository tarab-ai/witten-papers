/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Gauss
import Geomlib.Manifold.Riemannian.LocalIsometry
import Geomlib.Manifold.Riemannian.NearlyKaehler

/-!
# Orthonormal frames in which the Levi-Civita connection has constant coefficients

`𝔤` is a Euclidean space and `Θ x : 𝔤 → T_x M` a linear isometry for every point `x` of a Riemannian
manifold `M`, such that the vector fields `Θ U : x ↦ Θ x U` are smooth. The frame is called
invariant if there is a bilinear map `Λ` of `𝔤` with `∇_{Θ U} (Θ V) = Θ (Λ U V)` at all points. The
left-invariant vector fields of a Lie group with a left-invariant metric are an example. Then the
curvature, and the covariant derivative of tensors with constant components, are polynomials in `Λ`.

## Main definitions

* `IsInvariantFrame I Θ Λ`.

## Main statements

* `IsInvariantFrame.inner_skew`: `Λ U` is skew.
* `IsInvariantFrame.mlieBracket_eq`: `[Θ U, Θ V] = Θ (Λ U V - Λ V U)`.
* `IsInvariantFrame.curvatureAt_eq`: **the curvature**,
  `R(U, V) W = Λ U (Λ V W) - Λ V (Λ U W) - Λ (Λ U V - Λ V U) W`.
* `IsInvariantFrame.ricciAt_eq`: the Ricci tensor as a trace over an orthonormal basis of `𝔤`.
* `IsInvariantFrame.hasNearlyKaehler`: **the criterion for a nearly Kähler structure**: a complex
  structure `J` of `𝔤` with `Λ U (J U) = J (Λ U U)` for all `U`, and not `Λ U ∘ J = J ∘ Λ U` for
  all `U`.
* `IsInvariantFrame.pull`: the same frame for other charts of the same manifold.
* `IsIsometricImmersion.exists_isInvariantFrame`: how to find such a frame if `M` is immersed in a
  Euclidean space.
-/

open Set Filter Module Bundle CovariantDerivative VectorField
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]

variable (I) in
/-- **An invariant frame**: linear isometries `Θ x : 𝔤 → T_x M` such that the vector fields `Θ U`
are smooth and the Levi-Civita connection has the constant coefficients `Λ`:
`∇_{Θ U} (Θ V) = Θ (Λ U V)`. -/
structure IsInvariantFrame (Θ : ∀ x : M, 𝔤 ≃ₗᵢ[ℝ] TangentSpace I x) (Λ : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤) :
    Prop where
  contMDiff : ∀ U, ContMDiff I I.tangent ∞ fun x => (⟨x, Θ x U⟩ : TangentBundle I M)
  leviCivitaConnection_eq : ∀ x U V,
    leviCivitaConnection I M (fun y => Θ y V) x (Θ x U) = Θ x (Λ U V)

namespace IsInvariantFrame

variable {Θ : ∀ x : M, 𝔤 ≃ₗᵢ[ℝ] TangentSpace I x} {Λ : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤}

/-- The connection in the direction of any tangent vector. -/
theorem leviCivitaConnection_apply (h : IsInvariantFrame I Θ Λ) (x : M) (u : TangentSpace I x)
    (V : 𝔤) : leviCivitaConnection I M (fun y => Θ y V) x u = Θ x (Λ ((Θ x).symm u) V) := by
  rw [← h.leviCivitaConnection_eq, LinearIsometryEquiv.apply_symm_apply]

/-- `Λ U` is skew, as the metric is parallel. -/
theorem inner_skew (h : IsInvariantFrame I Θ Λ) [Nonempty M] (U V W : 𝔤) :
    (inner ℝ (Λ U V) W : ℝ) = -inner ℝ V (Λ U W) := by
  have x : M := Classical.arbitrary M
  have h1 := mvfderiv_inner_tangent (mdiffAt_vectorField (h.contMDiff V x))
    (mdiffAt_vectorField (h.contMDiff W x)) (Θ x U)
  have h2 : (fun y => (inner ℝ (Θ y V) (Θ y W) : ℝ)) = fun _ => inner ℝ V W :=
    funext fun y => (Θ y).inner_map_map V W
  rw [h2, mvfderiv_const, h.leviCivitaConnection_eq, h.leviCivitaConnection_eq,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map] at h1
  have h3 : (0 : ℝ) = inner ℝ (Λ U V) W + inner ℝ V (Λ U W) := h1
  linarith

/-- The Lie bracket of the vector fields of the frame. -/
theorem mlieBracket_eq (h : IsInvariantFrame I Θ Λ) (x : M) (U V : 𝔤) :
    mlieBracket I (fun y => Θ y U) (fun y => Θ y V) x = Θ x (Λ U V - Λ V U) := by
  rw [← leviCivitaConnection_sub_swap (mdiffAt_vectorField (h.contMDiff U x))
    (mdiffAt_vectorField (h.contMDiff V x)), h.leviCivitaConnection_eq, h.leviCivitaConnection_eq,
    map_sub]

/-! ### The curvature -/

/-- **The curvature of an invariant frame.** -/
theorem curvatureAt_eq (h : IsInvariantFrame I Θ Λ) (x : M) (U V W : 𝔤) :
    curvatureAt I x (Θ x U) (Θ x V) (Θ x W) =
      Θ x (Λ U (Λ V W) - Λ V (Λ U W) - Λ (Λ U V - Λ V U) W) := by
  rw [← curvatureField_eq_curvatureAt (h.contMDiff U) (h.contMDiff V) (h.contMDiff W),
    curvatureField,
    h.mlieBracket_eq, h.leviCivitaConnection_eq]
  have h1 : ∀ A : 𝔤, (fun y => leviCivitaConnection I M (fun y => Θ y W) y (Θ y A)) =
      fun y => Θ y (Λ A W) := fun A => funext fun y => h.leviCivitaConnection_eq y A W
  rw [h1, h1, h.leviCivitaConnection_eq, h.leviCivitaConnection_eq, map_sub (Θ x), map_sub (Θ x)]

/-- **The Ricci tensor of an invariant frame**, for an orthonormal basis of `𝔤`. -/
theorem ricciAt_eq (h : IsInvariantFrame I Θ Λ) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ 𝔤) (x : M) (V W : 𝔤) : ricciAt I x (Θ x V) (Θ x W) =
      ∑ i, inner ℝ (Λ (b i) (Λ V W) - Λ V (Λ (b i) W) - Λ (Λ (b i) V - Λ V (b i)) W) (b i) := by
  rw [ricciAt_eq_trace, LinearMap.trace_eq_sum_inner _ (b.map (Θ x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [OrthonormalBasis.map_apply, real_inner_comm]
  refine (congrArg (fun a => inner ℝ a (Θ x (b i))) (h.curvatureAt_eq x (b i) V W)).trans ?_
  exact (Θ x).inner_map_map _ _

/-! ### Change of the charts -/

/-- **The frame for other charts of the same manifold.** If the identity of `M` is a local isometry
from the charts with the model `J` to the charts with the model `I`, then there is a frame with the
same coefficients for the model `J`. -/
theorem pull (h : IsInvariantFrame I Θ Λ) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ E' (fun x : N => TangentSpace J x)] {q : N → M}
    (hq : IsLocalRiemannianIsometry J I q) :
    IsInvariantFrame J (fun x => (Θ (q x)).trans (hq.tangentEquiv x).symm) Λ := by
  have h1 : ∀ x U, ((Θ (q x)).trans (hq.tangentEquiv x).symm) U = hq.pull (fun y => Θ y U) x := by
    intro x U
    refine hq.eq_pull (Y := fun y => Θ y U) ?_
    exact (hq.tangentEquiv x).apply_symm_apply (Θ (q x) U)
  refine ⟨fun U x => ?_, fun x U V => ?_⟩
  · simp only [h1]
    exact hq.contMDiffAt_pull (h.contMDiff U (q x))
  · simp only [h1]
    rw [hq.leviCivitaConnection_pull (mdiffAt_vectorField (h.contMDiff V (q x)))]
    simp only [h.leviCivitaConnection_eq]

/-! ### Nearly Kähler structures -/

section nearlyKaehler

variable {n : ℕ} {Z : Type*} [MetricSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Z]
  [IsManifold (𝓡 n) ∞ Z] [RiemannianBundle fun x : Z => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : Z => TangentSpace (𝓡 n) x] [FiniteDimensional ℝ 𝔤]
  {Θ : ∀ x : Z, 𝔤 ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) x}

/-- The endomorphism of the tangent spaces that has the constant matrix `J` in the frame. -/
def frameEnd (Θ : ∀ x : Z, 𝔤 ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) x) (J : 𝔤 →ₗ[ℝ] 𝔤) (x : Z) :
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x :=
  LinearMap.toContinuousLinearMap
    ((Θ x).toLinearEquiv.toLinearMap ∘ₗ J ∘ₗ (Θ x).symm.toLinearEquiv.toLinearMap)

omit [IsManifold (𝓡 n) ∞ Z] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : Z => TangentSpace (𝓡 n) x] [FiniteDimensional ℝ 𝔤] in
/-- The definition of `frameEnd` at a tangent vector. -/
theorem frameEnd_apply (J : 𝔤 →ₗ[ℝ] 𝔤) (x : Z) (u : TangentSpace (𝓡 n) x) :
    frameEnd Θ J x u = Θ x (J ((Θ x).symm u)) := rfl

omit [IsManifold (𝓡 n) ∞ Z] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : Z => TangentSpace (𝓡 n) x] [FiniteDimensional ℝ 𝔤] in
/-- `frameEnd Θ J` maps the frame vector of `U` to the frame vector of `J U`. -/
theorem frameEnd_frame (J : 𝔤 →ₗ[ℝ] 𝔤) (x : Z) (U : 𝔤) :
    frameEnd Θ J x (Θ x U) = Θ x (J U) := by
  rw [frameEnd_apply, LinearIsometryEquiv.symm_apply_apply]

/-- An endomorphism with constant coefficients maps smooth vector fields to smooth ones. -/
theorem contMDiffAt_frameEnd (h : IsInvariantFrame (𝓡 n) Θ Λ) (J : 𝔤 →ₗ[ℝ] 𝔤)
    {X : ∀ x : Z, TangentSpace (𝓡 n) x} {x : Z}
    (hX : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) Z)) x) :
    ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, frameEnd Θ J x (X x)⟩ : TangentBundle (𝓡 n) Z)) x := by
  let b := stdOrthonormalBasis ℝ 𝔤
  have h1 : ∀ y, frameEnd Θ J y (X y) =
      ∑ i, (inner ℝ (Θ y (b i)) (X y) : ℝ) • Θ y (J (b i)) := fun y => by
    obtain ⟨U, hU⟩ := (Θ y).surjective (X y)
    rw [← hU, frameEnd_frame]
    simp only [LinearIsometryEquiv.inner_map_map]
    conv_lhs => rw [← b.sum_repr U]
    simp only [map_sum, map_smul, b.repr_apply_apply]
  simp only [h1]
  exact ContMDiffAt.sum_section fun i _ =>
    (contMDiffAt_inner_tangent (h.contMDiff (b i) x) hX).smul_section (h.contMDiff (J (b i)) x)

/-- The two-form of an endomorphism with constant coefficients is a smooth tensor. -/
theorem isSmoothTensor_twoForm (h : IsInvariantFrame (𝓡 n) Θ Λ) (J : 𝔤 →ₗ[ℝ] 𝔤) :
    IsSmoothTensor (twoForm n Z (frameEnd Θ J)) := by
  refine ⟨fun x a i u v => ?_, fun x a i c u => ?_, fun A hA x =>
    contMDiffAt_inner_tangent (h.contMDiffAt_frameEnd J (hA 0 x)) (hA 1 x)⟩
  · fin_cases i <;> simp [twoForm, inner_add_left, inner_add_right]
  · fin_cases i <;> simp [twoForm, real_inner_smul_left, real_inner_smul_right]

/-- **The covariant derivative of the two-form** `ω(u, v) = ⟪J u, v⟫`:
`∇ω (U, V, W) = ⟪Λ U (J V) - J (Λ U V), W⟫`. -/
theorem nablaAt_twoForm (h : IsInvariantFrame (𝓡 n) Θ Λ) (J : 𝔤 →ₗ[ℝ] 𝔤) (x : Z) (U V W : 𝔤) :
    nablaAt (𝓡 n) (twoForm n Z (frameEnd Θ J)) x ![Θ x U, Θ x V, Θ x W] =
      inner ℝ (Λ U (J V) - J (Λ U V)) W := by
  have : Nonempty Z := ⟨x⟩
  let A : Fin 2 → ∀ y : Z, TangentSpace (𝓡 n) y := ![fun y => Θ y V, fun y => Θ y W]
  have hA : ∀ i, ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun y => (⟨y, A i y⟩ : TangentBundle (𝓡 n) Z)) x := fun i => by
    fin_cases i
    · exact h.contMDiff V x
    · exact h.contMDiff W x
  rw [(h.isSmoothTensor_twoForm J).nablaAt_apply hA (fun i => by fin_cases i <;> rfl),
    Fin.sum_univ_two]
  have h1 : (fun y => twoForm n Z (frameEnd Θ J) y fun i => A i y) =
      fun _ => (inner ℝ (J V) W : ℝ) := funext fun y => by
    change inner ℝ (frameEnd Θ J y (Θ y V)) (Θ y W) = _
    rw [frameEnd_frame, LinearIsometryEquiv.inner_map_map]
  have h2 : twoForm n Z (frameEnd Θ J) x (Function.update (fun j => A j x) 0
      (leviCivitaConnection (𝓡 n) Z (A 0) x (Θ x U))) = inner ℝ (J (Λ U V)) W := by
    change inner ℝ (frameEnd Θ J x (leviCivitaConnection (𝓡 n) Z (fun y => Θ y V) x (Θ x U)))
      (Θ x W) = _
    rw [h.leviCivitaConnection_eq, frameEnd_frame, LinearIsometryEquiv.inner_map_map]
  have h3 : twoForm n Z (frameEnd Θ J) x (Function.update (fun j => A j x) 1
      (leviCivitaConnection (𝓡 n) Z (A 1) x (Θ x U))) = inner ℝ (J V) (Λ U W) := by
    change inner ℝ (frameEnd Θ J x (Θ x V))
      (leviCivitaConnection (𝓡 n) Z (fun y => Θ y W) x (Θ x U)) = _
    rw [h.leviCivitaConnection_eq, frameEnd_frame, LinearIsometryEquiv.inner_map_map]
  rw [h1, mvfderiv_const]
  change (0 : ℝ) - (twoForm n Z (frameEnd Θ J) x (Function.update (fun j => A j x) 0
      (leviCivitaConnection (𝓡 n) Z (A 0) x (Θ x U))) +
    twoForm n Z (frameEnd Θ J) x (Function.update (fun j => A j x) 1
      (leviCivitaConnection (𝓡 n) Z (A 1) x (Θ x U)))) = _
  rw [h2, h3, inner_sub_left, h.inner_skew U (J V) W]
  ring

/-- **A nearly Kähler structure with constant coefficients.** -/
theorem hasNearlyKaehler (h : IsInvariantFrame (𝓡 n) Θ Λ) [Nonempty Z] (J : 𝔤 →ₗ[ℝ] 𝔤)
    (h1 : ∀ U, J (J U) = -U) (h2 : ∀ U, ‖J U‖ = ‖U‖) (h3 : ∀ U, Λ U (J U) = J (Λ U U))
    (h4 : ∃ U V, Λ U (J V) ≠ J (Λ U V)) : HasNearlyKaehler n Z := by
  refine ⟨frameEnd Θ J, fun x u => ?_, fun x u => ?_, fun X hX x => h.contMDiffAt_frameEnd J (hX x),
    fun x u v => ?_, ?_⟩
  · obtain ⟨U, rfl⟩ := (Θ x).surjective u
    rw [frameEnd_frame, frameEnd_frame, h1, map_neg]
  · obtain ⟨U, rfl⟩ := (Θ x).surjective u
    rw [frameEnd_frame, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, h2]
  · obtain ⟨U, rfl⟩ := (Θ x).surjective u
    obtain ⟨V, rfl⟩ := (Θ x).surjective v
    rw [h.nablaAt_twoForm, h3, sub_self, inner_zero_left]
  · obtain ⟨U, V, hUV⟩ := h4
    have x : Z := Classical.arbitrary Z
    refine ⟨x, ![Θ x U, Θ x V, Θ x (Λ U (J V) - J (Λ U V))], ?_⟩
    rw [h.nablaAt_twoForm]
    exact fun h5 => hUV (sub_eq_zero.1 (inner_self_eq_zero.1 h5))

end nearlyKaehler

end IsInvariantFrame

/-! ### Frames from an immersion -/

/-- **An invariant frame from an immersion** `F` of `M` in a Euclidean space `V`. The images
`L x U = dF (Θ x U)` of the vector fields are given; `hconn` says that the derivative of `L V` in
the direction `Θ U` is `L (Λ U V)`, up to a normal vector. -/
theorem IsIsometricImmersion.exists_isInvariantFrame {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F : M → V} (hF : IsIsometricImmersion I F) [FiniteDimensional ℝ 𝔤]
    (hd : finrank ℝ 𝔤 = finrank ℝ E) {L : M → 𝔤 → V} {Λ : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤}
    (hadd : ∀ x U W, L x (U + W) = L x U + L x W) (hsmul : ∀ x (c : ℝ) U, L x (c • U) = c • L x U)
    (hsmooth : ∀ U, ContMDiff I 𝓘(ℝ, V) ∞ fun x => L x U)
    (hrange : ∀ x U, ∃ u : TangentSpace I x, d% F x u = L x U)
    (hinner : ∀ x U W, (inner ℝ (L x U) (L x W) : ℝ) = inner ℝ U W)
    (hconn : ∀ x (u : TangentSpace I x) U W T, d% F x u = L x U →
      (inner ℝ (d% (fun y => L y W) x u) (L x T) : ℝ) = inner ℝ (Λ U W) T) :
    ∃ Θ : ∀ x : M, 𝔤 ≃ₗᵢ[ℝ] TangentSpace I x, IsInvariantFrame I Θ Λ ∧
      ∀ x U, d% F x (Θ x U) = L x U := by
  choose θ hθ using hrange
  have hinj : ∀ (x : M) (u v : TangentSpace I x), d% F x u = d% F x v → u = v := fun x u v h =>
    ext_inner_right ℝ fun w => by rw [← hF.inner_eq, h, hF.inner_eq]
  let θₗ : ∀ x : M, 𝔤 →ₗᵢ[ℝ] TangentSpace I x := fun x =>
    { toFun := θ x
      map_add' := fun U W => hinj x _ _ (by rw [map_add, hθ, hθ, hθ, hadd])
      map_smul' := fun c U => hinj x _ _ (by rw [RingHom.id_apply, map_smul, hθ, hθ, hsmul])
      norm_map' := fun U => by
        change ‖θ x U‖ = ‖U‖
        rw [@norm_eq_sqrt_real_inner _ _ _, @norm_eq_sqrt_real_inner 𝔤 _ _, ← hF.inner_eq, hθ,
          hinner] }
  have hd' : ∀ x : M, finrank ℝ 𝔤 = finrank ℝ (TangentSpace I x) := fun x => hd
  let Θ : ∀ x : M, 𝔤 ≃ₗᵢ[ℝ] TangentSpace I x := fun x => (θₗ x).toLinearIsometryEquiv (hd' x)
  have hΘ : ∀ x U, d% F x (Θ x U) = L x U := fun x U => hθ x U
  have hs : ∀ U, ContMDiff I I.tangent ∞ fun x => (⟨x, Θ x U⟩ : TangentBundle I M) := fun U x => by
    refine contMDiffAt_of_forall_inner fun Z hZ => ?_
    have h1 : (fun y => (inner ℝ (Θ y U) (Z y) : ℝ)) = fun y => inner ℝ (L y U) (d% F y (Z y)) :=
      funext fun y => by rw [← hF.inner_eq, hΘ]
    rw [h1]
    exact (contDiff_inner (𝕜 := ℝ) (E := V)).contMDiff.contMDiffAt.comp x
      ((hsmooth U x).prodMk_space ((hF.contMDiff x).mvfderiv hZ le_rfl))
  refine ⟨Θ, ⟨hs, fun x U W => ?_⟩, hΘ⟩
  refine ext_inner_right ℝ fun w => ?_
  obtain ⟨T, rfl⟩ := (Θ x).surjective w
  rw [← hF.inner_mvfderiv_mvfderiv (hs W x), LinearIsometryEquiv.inner_map_map]
  simp only [hΘ]
  exact hconn x _ U W T (hΘ x U)

end
