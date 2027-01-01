/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.LipschitzMap
import Geomlib.Manifold.Riemannian.ClosedExamples
import Geomlib.Manifold.Riemannian.FiniteQuotient

/-!
# Ellipsoids

`V` is a Euclidean space of dimension `n + 1` and `A : V → V` an invertible linear map. The type
`Ellipsoid n A` has the points of the unit sphere of `V`, with the metric that is induced by the
immersion `x ↦ A x`, and with its Riemannian distance. So it is the ellipsoid `A (Sⁿ)`.

## Main statements

* `Ellipsoid.secondFundamentalAt_eq`: the second fundamental form.
* `Ellipsoid.sectionalNonneg`: the sectional curvatures are `≥ 0`.
* `Ellipsoid.isometry_map`: a linear isometry `T` of `V` with `|A T x| = |A x|` gives an isometry.
* `Ellipsoid.lipschitzWith_toFun`: the chord is at most the distance.
* `Ellipsoid.isClosedSectionalNonneg_quotient`: the quotient by `x ↦ -x` is a closed manifold with
  sectional curvature `≥ 0`.
-/

open Set Filter Module Bundle Manifold Metric
open scoped Manifold Topology ContDiff NNReal ENNReal

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- A map to the unit sphere is smooth at a point if it is smooth as a map to the space. -/
theorem ContMDiffAt.codRestrict_sphere {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [Fact (finrank ℝ V = n + 1)] {m : WithTop ℕ∞} {f : M → sphere (0 : V) 1} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, V) m (fun y => (f y : V)) x) : ContMDiffAt I (𝓡 n) m f x := by
  refine contMDiffAt_iff_target.2
    ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 hf.continuousAt, ?_⟩
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere (-(f x)))).repr
  have h1 : (f x : V) ∈ {y : V | innerSL ℝ ((-(f x) : sphere (0 : V) 1) : V) y ≠ (1 : ℝ)} := by
    have : (inner ℝ (f x : V) (f x : V) : ℝ) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    simp only [mem_ofPred_eq, coe_neg_sphere, innerSL_apply_apply, inner_neg_left, this]
    norm_num
  have h2 : ContDiffAt ℝ m (stereoToFun ((-(f x) : sphere (0 : V) 1) : V)) (f x : V) :=
    contDiffOn_stereoToFun.contDiffAt ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds h1)
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, V)) (f := fun y => (f y : V)) x
    (U.contDiff.contDiffAt.comp (f x : V) h2).contMDiffAt hf

/-- The points of the unit sphere of `V`, for the metric that the map `A` induces. -/
def Ellipsoid (_n : ℕ) (_A : V ≃L[ℝ] V) : Type _ := sphere (0 : V) 1

namespace Ellipsoid

variable {A : V ≃L[ℝ] V}

/-- The point of the unit sphere. -/
def coe (x : Ellipsoid n A) : V := (show sphere (0 : V) 1 from x : V)

/-- The immersion `x ↦ A x`. -/
def toFun (x : Ellipsoid n A) : V := A x.coe

/-- The point of the ellipsoid that is given by a unit vector. -/
def mk (n : ℕ) (A : V ≃L[ℝ] V) (x : V) (hx : ‖x‖ = 1) : Ellipsoid n A :=
  (⟨x, mem_sphere_zero_iff_norm.2 hx⟩ : sphere (0 : V) 1)

@[simp] theorem coe_mk {x : V} (hx : ‖x‖ = 1) : (mk n A x hx).coe = x := rfl

@[simp] theorem norm_coe (x : Ellipsoid n A) : ‖x.coe‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (show sphere (0 : V) 1 from x).2

@[ext] theorem ext {x y : Ellipsoid n A} (h : x.coe = y.coe) : x = y := Subtype.ext h

instance : TopologicalSpace (Ellipsoid n A) := inferInstanceAs (TopologicalSpace (sphere (0 : V) 1))
instance : T3Space (Ellipsoid n A) := inferInstanceAs (T3Space (sphere (0 : V) 1))

theorem continuous_coe : Continuous (coe : Ellipsoid n A → V) := continuous_subtypeVal

variable [Fact (finrank ℝ V = n + 1)]

instance : CompactSpace (Ellipsoid n A) :=
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  inferInstanceAs (CompactSpace (sphere (0 : V) 1))

instance [NeZero n] : ConnectedSpace (Ellipsoid n A) := connectedSpace_sphere V (NeZero.pos n)

instance : ChartedSpace (EuclideanSpace ℝ (Fin n)) (Ellipsoid n A) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin n)) (sphere (0 : V) 1))

instance : IsManifold (𝓡 n) ∞ (Ellipsoid n A) :=
  inferInstanceAs (IsManifold (𝓡 n) ∞ (sphere (0 : V) 1))

theorem contMDiff_coe : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ (coe : Ellipsoid n A → V) :=
  contMDiff_coe_sphere

theorem contMDiff_toFun : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ (toFun : Ellipsoid n A → V) :=
  A.contDiff.contMDiff.comp contMDiff_coe

/-- The differential of the inclusion of the sphere. -/
def dcoe (x : Ellipsoid n A) : TangentSpace (𝓡 n) x →L[ℝ] V := mfderiv (𝓡 n) 𝓘(ℝ, V) coe x

theorem mfderiv_toFun (x : Ellipsoid n A) (u : TangentSpace (𝓡 n) x) :
    (mfderiv (𝓡 n) 𝓘(ℝ, V) toFun x u : V) = A (x.dcoe u) := by
  have h1 : HasMFDerivAt (𝓡 n) 𝓘(ℝ, V) (toFun : Ellipsoid n A → V) x
      ((A : V →L[ℝ] V).comp (mfderiv (𝓡 n) 𝓘(ℝ, V) (coe : Ellipsoid n A → V) x)) :=
    (A.hasFDerivAt (x := x.coe)).hasMFDerivAt.comp x
      ((contMDiff_coe x).mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] V => L u) h1.mfderiv

theorem injective_dcoe (x : Ellipsoid n A) : Function.Injective x.dcoe :=
  MetricExamples.injective_mfderiv_coe_sphere (V := V) (n := n) x

theorem injective_mfderiv_toFun (x : Ellipsoid n A) :
    Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, V) toFun x) := fun u v h =>
  x.injective_dcoe (A.injective (by rw [← mfderiv_toFun, ← mfderiv_toFun]; exact h))

/-- The metric of the ellipsoid. -/
def metric (n : ℕ) (A : V ≃L[ℝ] V) [Fact (finrank ℝ V = n + 1)] :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : Ellipsoid n A → Type _) :=
  .ofImmersion toFun contMDiff_toFun injective_mfderiv_toFun

instance : RiemannianBundle (fun x : Ellipsoid n A => TangentSpace (𝓡 n) x) :=
  ⟨(metric n A).toRiemannianMetric⟩

instance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : Ellipsoid n A => TangentSpace (𝓡 n) x) := (metric n A).isContinuousRiemannianBundle

instance : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : Ellipsoid n A => TangentSpace (𝓡 n) x) := inferInstance

instance [NeZero n] : MetricSpace (Ellipsoid n A) := .ofRiemannianMetric (𝓡 n) (Ellipsoid n A)

instance [NeZero n] : IsRiemannianManifold (𝓡 n) (Ellipsoid n A) := ⟨fun _ _ => rfl⟩

theorem inner_eq (x : Ellipsoid n A) (u v : TangentSpace (𝓡 n) x) :
    (inner ℝ u v : ℝ) = inner ℝ (A (x.dcoe u)) (A (x.dcoe v)) := by
  rw [← mfderiv_toFun, ← mfderiv_toFun]
  rfl

theorem norm_eq (x : Ellipsoid n A) (u : TangentSpace (𝓡 n) x) : ‖u‖ = ‖A (x.dcoe u)‖ := by
  rw [@norm_eq_sqrt_real_inner _ _ _, inner_eq, @norm_eq_sqrt_real_inner V _ _]

theorem isIsometricImmersion_toFun :
    IsIsometricImmersion (𝓡 n) (toFun : Ellipsoid n A → V) where
  contMDiff := contMDiff_toFun
  inner_eq _ _ _ := rfl

/-! ### The curvature -/

/-- The tangent space of the sphere. -/
theorem inner_coe_dcoe (x : Ellipsoid n A) (u : TangentSpace (𝓡 n) x) :
    (inner ℝ x.coe (x.dcoe u) : ℝ) = 0 := by
  have h : x.dcoe u ∈ (ℝ ∙ x.coe)ᗮ := by
    have := range_mvfderiv_subtypeVal (n := n) (show sphere (0 : V) 1 from x)
    exact (SetLike.ext_iff.1 this _).1 ⟨u, rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h

theorem exists_dcoe_eq (x : Ellipsoid n A) {a : V} (ha : (inner ℝ x.coe a : ℝ) = 0) :
    ∃ u : TangentSpace (𝓡 n) x, x.dcoe u = a := by
  have h : a ∈ (ℝ ∙ x.coe)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 ha
  have := range_mvfderiv_subtypeVal (n := n) (show sphere (0 : V) 1 from x)
  exact (SetLike.ext_iff.1 this _).2 h

/-- **The second fundamental form of the ellipsoid.** Here `B` is the inverse of the transpose of
`A`, so `B x` is a normal vector at the point `A x`. -/
theorem secondFundamentalAt_eq {B : V →L[ℝ] V} (hB : ∀ x y, (inner ℝ (B x) (A y) : ℝ) = inner ℝ x y)
    (x : Ellipsoid n A) (u v : TangentSpace (𝓡 n) x) :
    secondFundamentalAt (𝓡 n) toFun x u v =
      (-(inner ℝ (x.dcoe u) (x.dcoe v) : ℝ) / ‖B x.coe‖ ^ 2) • B x.coe := by
  have hF := isIsometricImmersion_toFun (n := n) (A := A)
  have hd : ∀ (y : Ellipsoid n A) (w : TangentSpace (𝓡 n) y),
      (mvfderiv (𝓡 n) (toFun : Ellipsoid n A → V) y w : V) = A (y.dcoe w) :=
    fun y w => mfderiv_toFun y w
  have hB0 : B x.coe ≠ 0 := fun h => by
    have h1 := hB x.coe x.coe
    rw [h, inner_zero_left, real_inner_self_eq_norm_sq, norm_coe] at h1
    norm_num at h1
  have hB1 : ‖B x.coe‖ ^ 2 ≠ 0 := by positivity
  -- the normal component
  have h1 : (inner ℝ (B x.coe) (secondFundamentalAt (𝓡 n) toFun x u v) : ℝ) =
      -inner ℝ (x.dcoe u) (x.dcoe v) := by
    have hY := FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n) (EuclideanSpace ℝ (Fin n)) v
    have hBd : HasMFDerivAt (𝓡 n) 𝓘(ℝ, V) (fun y : Ellipsoid n A => B y.coe) x (B.comp x.dcoe) :=
      (B.hasFDerivAt (x := x.coe)).hasMFDerivAt.comp x
        ((contMDiff_coe x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := mvfderiv_inner_vectorSpace hBd.mdifferentiableAt (hF.mdiffAt_mvfderiv hY) u
    have h3 : (fun y : Ellipsoid n A => (inner ℝ (B y.coe)
        (mvfderiv (𝓡 n) (toFun : Ellipsoid n A → V) y
          (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v y)) :
          ℝ)) = fun _ => 0 := funext fun y => by rw [hd, hB, inner_coe_dcoe]
    have h4 : (mvfderiv (𝓡 n) (fun y : Ellipsoid n A => B y.coe) x u : V) = B (x.dcoe u) :=
      congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] V => L u) hBd.mfderiv
    rw [h3, mvfderiv_const, FiberBundle.extend_apply_self, h4, hd, hB] at h2
    simp only [_root_.zero_apply] at h2
    rw [secondFundamentalAt, inner_sub_right, hd, hB, inner_coe_dcoe]
    linarith
  -- the tangential component
  set c := -(inner ℝ (x.dcoe u) (x.dcoe v) : ℝ) / ‖B x.coe‖ ^ 2 with hc
  set S := secondFundamentalAt (𝓡 n) toFun x u v with hS
  have h5 : (inner ℝ (B x.coe) (S - c • B x.coe) : ℝ) = 0 := by
    rw [inner_sub_right, h1, inner_smul_right, real_inner_self_eq_norm_sq, hc,
      div_mul_cancel₀ _ hB1, sub_self]
  obtain ⟨w, hw⟩ := x.exists_dcoe_eq (a := A.symm (S - c • B x.coe)) (by
    rw [← hB, A.apply_symm_apply, h5])
  have h6 : S - c • B x.coe = mvfderiv (𝓡 n) (toFun : Ellipsoid n A → V) x w := by
    rw [hd, hw, A.apply_symm_apply]
  have h7 : (inner ℝ (S - c • B x.coe) (S - c • B x.coe) : ℝ) = 0 := by
    conv_lhs => rw [h6, ← h6, inner_sub_left, hS, h6]
    rw [hF.inner_secondFundamentalAt, inner_smul_left, hd, hB, inner_coe_dcoe]
    simp
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h7)

/-- **The sectional curvatures of an ellipsoid are `≥ 0`.** -/
theorem sectionalNonneg : SectionalNonneg (𝓡 n) (Ellipsoid n A) := by
  intro x u v
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hB : ∀ x y, (inner ℝ ((A.symm : V →L[ℝ] V).adjoint x) (A y) : ℝ) = inner ℝ x y :=
    fun x y => by rw [ContinuousLinearMap.adjoint_inner_left]; simp
  rw [isIsometricImmersion_toFun.inner_curvatureAt]
  simp only [secondFundamentalAt_eq hB, inner_smul_left, inner_smul_right, conj_trivial]
  have h1 := real_inner_mul_inner_self_le (x.dcoe u) (x.dcoe v)
  have h2 : (inner ℝ (x.dcoe v) (x.dcoe u) : ℝ) = inner ℝ (x.dcoe u) (x.dcoe v) :=
    real_inner_comm _ _
  rw [h2]
  set r := ‖(A.symm : V →L[ℝ] V).adjoint x.coe‖ ^ 2
  have h3 := real_inner_self_nonneg (x := (A.symm : V →L[ℝ] V).adjoint x.coe)
  have h4 : 0 ≤ ((inner ℝ (x.dcoe u) (x.dcoe u) : ℝ) * inner ℝ (x.dcoe v) (x.dcoe v) -
      inner ℝ (x.dcoe u) (x.dcoe v) * inner ℝ (x.dcoe u) (x.dcoe v)) / r ^ 2 *
        inner ℝ ((A.symm : V →L[ℝ] V).adjoint x.coe) ((A.symm : V →L[ℝ] V).adjoint x.coe) :=
    mul_nonneg (div_nonneg (sub_nonneg.2 h1) (sq_nonneg _)) h3
  refine h4.trans_eq ?_
  ring

/-! ### Isometries -/

variable [NeZero n]

/-- The chord is at most the distance. -/
theorem lipschitzWith_toFun : LipschitzWith 1 (toFun : Ellipsoid n A → V) :=
  lipschitzWith_one_of_norm_mfderiv_eq (I := 𝓡 n) (J := 𝓘(ℝ, V))
    (contMDiff_toFun.of_le (by simp)) fun x v => rfl

omit [NeZero n] [Fact (finrank ℝ V = n + 1)] in
/-- The map of the ellipsoid that a linear isometry of `V` gives. -/
def map (T : V ≃ₗᵢ[ℝ] V) (x : Ellipsoid n A) : Ellipsoid n A := mk n A (T x.coe) (by simp)

omit [NeZero n] [Fact (finrank ℝ V = n + 1)] in
@[simp] theorem coe_map (T : V ≃ₗᵢ[ℝ] V) (x : Ellipsoid n A) : (x.map T).coe = T x.coe := rfl

omit [NeZero n] in
theorem contMDiff_map (T : V ≃ₗᵢ[ℝ] V) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (map T : Ellipsoid n A → Ellipsoid n A) := fun x =>
  ContMDiffAt.codRestrict_sphere (f := fun y : Ellipsoid n A => (map T y : sphere (0 : V) 1))
    (T.contDiff.contMDiff.comp contMDiff_coe x)

omit [NeZero n] in
theorem dcoe_mfderiv_map (T : V ≃ₗᵢ[ℝ] V) (x : Ellipsoid n A) (u : TangentSpace (𝓡 n) x) :
    (x.map T).dcoe (mfderiv (𝓡 n) (𝓡 n) (map T) x u) = T (x.dcoe u) := by
  have h1 : HasMFDerivAt (𝓡 n) 𝓘(ℝ, V) (fun y : Ellipsoid n A => (y.map T).coe) x
      ((T.toContinuousLinearEquiv : V →L[ℝ] V).comp x.dcoe) :=
    (T.toContinuousLinearEquiv.hasFDerivAt (x := x.coe)).hasMFDerivAt.comp x
      ((contMDiff_coe x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 n) 𝓘(ℝ, V) (fun y : Ellipsoid n A => (y.map T).coe) x
      ((x.map T).dcoe.comp (mfderiv (𝓡 n) (𝓡 n) (map T) x)) :=
    ((contMDiff_coe (x.map T)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      ((contMDiff_map T x).mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] V => L u)
    (hasMFDerivAt_unique h2 h1)

omit [NeZero n] in
/-- If `T` preserves the scalar product `⟪A x, A y⟫`, the map of the ellipsoid preserves the
metric. -/
theorem inner_mfderiv_map (T : V ≃ₗᵢ[ℝ] V)
    (hT : ∀ x y, (inner ℝ (A (T x)) (A (T y)) : ℝ) = inner ℝ (A x) (A y)) (x : Ellipsoid n A)
    (u v : TangentSpace (𝓡 n) x) : (inner ℝ (mfderiv (𝓡 n) (𝓡 n) (map T) x u)
      (mfderiv (𝓡 n) (𝓡 n) (map T) x v) : ℝ) = inner ℝ u v := by
  rw [inner_eq (x.map T), inner_eq x, dcoe_mfderiv_map, dcoe_mfderiv_map, hT]

/-- **Isometries of the ellipsoid.** -/
theorem isometry_map (T : V ≃ₗᵢ[ℝ] V)
    (hT : ∀ x y, (inner ℝ (A (T x)) (A (T y)) : ℝ) = inner ℝ (A x) (A y)) :
    Isometry (map T : Ellipsoid n A → Ellipsoid n A) := by
  have h1 : ∀ T : V ≃ₗᵢ[ℝ] V, (∀ x y, (inner ℝ (A (T x)) (A (T y)) : ℝ) = inner ℝ (A x) (A y)) →
      LipschitzWith 1 (map T : Ellipsoid n A → Ellipsoid n A) := fun T hT =>
    lipschitzWith_one_of_norm_mfderiv_eq (I := 𝓡 n) (J := 𝓡 n)
      ((contMDiff_map T).of_le (by simp)) fun x v => by
        rw [@norm_eq_sqrt_real_inner _ _ _, @norm_eq_sqrt_real_inner _ _ _, inner_mfderiv_map T hT]
  have h2 : ∀ x y, (inner ℝ (A (T.symm x)) (A (T.symm y)) : ℝ) = inner ℝ (A x) (A y) :=
    fun x y => by rw [← hT, T.apply_symm_apply, T.apply_symm_apply]
  have h3 : ∀ x : Ellipsoid n A, (x.map T).map T.symm = x := fun x => ext (by simp)
  intro x y
  refine le_antisymm (by simpa using h1 T hT x y) ?_
  simpa [h3] using h1 T.symm h2 (x.map T) (y.map T)

/-! ### The quotient by the antipodal map -/

section antipodal

omit [Fact (finrank ℝ V = n + 1)] [NeZero n]

/-- The map `x ↦ ± x`. -/
def signMap (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (g : ℤˣ) : V ≃ₗᵢ[ℝ] V :=
  if g = 1 then LinearIsometryEquiv.refl ℝ V else LinearIsometryEquiv.neg ℝ

theorem signMap_apply (g : ℤˣ) (x : V) : signMap V g x = (g : ℤ) • x := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [signMap]

theorem inner_signMap (g : ℤˣ) (x y : V) :
    (inner ℝ (A (signMap V g x)) (A (signMap V g y)) : ℝ) = inner ℝ (A x) (A y) := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [signMap]

/-- The group `{1, -1}` acts on the ellipsoid. -/
instance : MulAction ℤˣ (Ellipsoid n A) where
  smul g := map (signMap V g)
  one_smul x := ext (by
    change signMap V 1 x.coe = x.coe
    simp [signMap])
  mul_smul g h x := ext (by
    change signMap V (g * h) x.coe = signMap V g (signMap V h x.coe)
    rw [signMap_apply, signMap_apply, signMap_apply, Units.val_mul, mul_smul])

@[simp] theorem coe_smul (g : ℤˣ) (x : Ellipsoid n A) : (g • x).coe = (g : ℤ) • x.coe :=
  signMap_apply g x.coe

theorem smul_ne {g : ℤˣ} (hg : g ≠ 1) (x : Ellipsoid n A) : g • x ≠ x := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact absurd rfl hg
  · intro h
    have h1 := congrArg coe h
    rw [coe_smul, Units.val_neg, Units.val_one, neg_smul, one_smul] at h1
    have h2 : x.coe = 0 := by
      have h4 : (2 : ℝ) • x.coe = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1]
        exact neg_add_cancel _
      exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
    have h3 := x.norm_coe
    rw [h2, norm_zero] at h3
    exact zero_ne_one h3

end antipodal

instance : IsIsometricSMul ℤˣ (Ellipsoid n A) :=
  ⟨fun g => isometry_map (signMap V g) (inner_signMap g)⟩

/-- **The quotient of an ellipsoid by the antipodal map** is a closed manifold with sectional
curvatures `≥ 0`. -/
theorem isClosedSectionalNonneg_quotient :
    IsClosedSectionalNonneg n (MetricQuotient ℤˣ (Ellipsoid n A)) :=
  MetricQuotient.isClosedSectionalNonneg (I := 𝓡 n) finrank_euclideanSpace_fin
    (fun _ hg x => smul_ne hg x) (fun g => contMDiff_map (signMap V g))
    (fun g => inner_mfderiv_map (signMap V g) (inner_signMap g)) sectionalNonneg

end Ellipsoid
