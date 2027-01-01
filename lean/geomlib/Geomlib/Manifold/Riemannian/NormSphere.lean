/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.ConvexHypersurface
import Geomlib.Manifold.Riemannian.Ellipsoid
import Mathlib.Analysis.Convex.Continuous

/-!
# The unit sphere of a smooth norm

`V` is a Euclidean space of dimension `n + 1`, and `N` is a second norm on `V` that is smooth
outside of `0`. The type `NormSphere n N` has the points of the Euclidean unit sphere, with the
metric that is induced by the immersion `x ↦ x / N x`, and with its Riemannian distance. So it is
the convex hypersurface `{N = 1}`.

## Main definitions

* `SmoothNorm V`: a norm on `V` that is smooth outside of `0`.
* `SmoothNorm.ofInjective`, `SmoothNorm.add`: the norms `x ↦ |T x|` for injective linear maps `T`,
  and the sum of two norms.
* `NormSphere n N`.

## Main statements

* `NormSphere.sectionalNonneg`: the sectional curvatures are `≥ 0`.
* `NormSphere.lipschitzWith_toFun`, `NormSphere.eventually_edist_le`: the chord is at most the
  distance, and they agree to first order.
* `NormSphere.isClosedSectionalNonneg_quotient`: the quotient by `x ↦ -x` is a closed manifold with
  sectional curvature `≥ 0`.
-/

open Set Filter Module Bundle Manifold Metric
open scoped Manifold Topology ContDiff NNReal ENNReal

noncomputable section

/-- Sectional curvatures `≥ 0` give `Ric ≥ 0`. -/
theorem SectionalNonneg.ricciNonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]
    (h : SectionalNonneg I M) : RicciNonneg I M :=
  fun x v => Finset.sum_nonneg fun _ _ => h x _ v

/-- A closed manifold with sectional curvatures `≥ 0` is a closed manifold with `Ric ≥ 0`. -/
theorem IsClosedSectionalNonneg.isClosedRicciNonneg {n : ℕ} {M : Type*} [MetricSpace M]
    (h : IsClosedSectionalNonneg n M) : IsClosedRicciNonneg n M := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, h⟩ := h
  exact ⟨i1, i2, i3, i4, i5, i6, i7, h.ricciNonneg⟩

/-! ### Smooth norms -/

/-- A norm on the Euclidean space `V` that is smooth outside of `0`. -/
structure SmoothNorm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The norm, as a seminorm. -/
  toSeminorm : Seminorm ℝ V
  pos : ∀ x, x ≠ 0 → 0 < toSeminorm x
  contDiffAt : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ toSeminorm x

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

namespace SmoothNorm

instance : CoeFun (SmoothNorm V) fun _ => V → ℝ := ⟨fun N => N.toSeminorm⟩

variable (N : SmoothNorm V)

theorem map_zero : N 0 = 0 := _root_.map_zero N.toSeminorm

theorem map_neg (x : V) : N (-x) = N x := map_neg_eq_map N.toSeminorm x

theorem nonneg (x : V) : 0 ≤ N x := apply_nonneg N.toSeminorm x

theorem map_smul (r : ℝ) (x : V) : N (r • x) = |r| * N x := by
  rw [map_smul_eq_mul, Real.norm_eq_abs]

theorem convexOn : ConvexOn ℝ univ N := N.toSeminorm.convexOn

theorem continuous [FiniteDimensional ℝ V] : Continuous N :=
  continuousOn_univ.1 (N.convexOn.continuousOn isOpen_univ)

theorem ne_zero {x : V} (hx : N x ≠ 0) : x ≠ 0 := fun h => hx (by rw [h, N.map_zero])

/-- The derivative of `N` at `x` in the direction `x`. -/
theorem fderiv_apply_self {x : V} (hx : x ≠ 0) : fderiv ℝ N x x = N x := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add x
  have h2 : HasDerivAt (fun t : ℝ => N (x + t • x)) (fderiv ℝ N x x) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (by simpa using ((N.contDiffAt x hx).differentiableAt (by simp)).hasFDerivAt) h1
  have h3 : HasDerivAt (fun t : ℝ => (1 + t) * N x) (N x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (N x)
  refine h2.unique (h3.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
  rw [show x + t • x = (1 + t) • x by rw [add_smul, one_smul], N.map_smul,
    abs_of_pos (by linarith)]

/-- The norm `x ↦ |T x|` for an injective linear map `T`. -/
def ofInjective {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : V →L[ℝ] W)
    (hT : Function.Injective T) : SmoothNorm V where
  toSeminorm := (normSeminorm ℝ W).comp (T : V →ₗ[ℝ] W)
  pos _ hx := norm_pos_iff.2 fun h => hx (hT (h.trans (_root_.map_zero T).symm))
  contDiffAt x hx := (contDiffAt_norm ℝ fun h => hx (hT (h.trans (_root_.map_zero T).symm))).comp x
    T.contDiff.contDiffAt

@[simp] theorem ofInjective_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : V →L[ℝ] W) (hT : Function.Injective T) (x : V) : ofInjective T hT x = ‖T x‖ := rfl

/-- The sum of two smooth norms. -/
def add (N N' : SmoothNorm V) : SmoothNorm V where
  toSeminorm := N.toSeminorm + N'.toSeminorm
  pos x hx := add_pos (N.pos x hx) (N'.pos x hx)
  contDiffAt x hx := (N.contDiffAt x hx).add (N'.contDiffAt x hx)

@[simp] theorem add_apply (N N' : SmoothNorm V) (x : V) : N.add N' x = N x + N' x := rfl

end SmoothNorm

/-! ### The sphere -/

/-- The points of the unit sphere of `V`, for the metric of the hypersurface `{N = 1}`. -/
def NormSphere (_n : ℕ) (_N : SmoothNorm V) : Type _ := sphere (0 : V) 1

namespace NormSphere

variable {N : SmoothNorm V}

/-- The point of the Euclidean unit sphere. -/
def coe (x : NormSphere n N) : V := (show sphere (0 : V) 1 from x : V)

/-- The immersion `x ↦ x / N x`. -/
def toFun (x : NormSphere n N) : V := (N x.coe)⁻¹ • x.coe

/-- The point that is given by a Euclidean unit vector. -/
def mk (n : ℕ) (N : SmoothNorm V) (x : V) (hx : ‖x‖ = 1) : NormSphere n N :=
  (⟨x, mem_sphere_zero_iff_norm.2 hx⟩ : sphere (0 : V) 1)

@[simp] theorem coe_mk {x : V} (hx : ‖x‖ = 1) : (mk n N x hx).coe = x := rfl

@[simp] theorem norm_coe (x : NormSphere n N) : ‖x.coe‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (show sphere (0 : V) 1 from x).2

theorem coe_ne_zero (x : NormSphere n N) : x.coe ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_coe]; exact one_ne_zero)

theorem map_coe_pos (x : NormSphere n N) : 0 < N x.coe := N.pos _ x.coe_ne_zero

@[ext] theorem ext {x y : NormSphere n N} (h : x.coe = y.coe) : x = y := Subtype.ext h

/-- The image of the immersion is in the hypersurface `{N = 1}`. -/
@[simp] theorem map_toFun (x : NormSphere n N) : N x.toFun = 1 := by
  rw [toFun, N.map_smul, abs_of_pos (inv_pos.2 x.map_coe_pos), inv_mul_cancel₀ x.map_coe_pos.ne']

theorem toFun_ne_zero (x : NormSphere n N) : x.toFun ≠ 0 :=
  N.ne_zero (by rw [map_toFun]; exact one_ne_zero)

open scoped Classical in
/-- The point of the sphere in the direction `y`, and the point `p` for `y = 0`. -/
def ofDirection (p : NormSphere n N) (y : V) : NormSphere n N :=
  if h : y = 0 then p else mk n N (‖y‖⁻¹ • y) (norm_smul_inv_norm h)

theorem coe_ofDirection (p : NormSphere n N) {y : V} (hy : y ≠ 0) :
    (ofDirection p y).coe = ‖y‖⁻¹ • y := by
  rw [ofDirection, dite_eq_right hy, coe_mk]

/-- The radial projection to the hypersurface. -/
theorem toFun_ofDirection (p : NormSphere n N) {y : V} (hy : y ≠ 0) :
    (ofDirection p y).toFun = (N y)⁻¹ • y := by
  have h1 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h2 := N.pos y hy
  rw [toFun, coe_ofDirection p hy, N.map_smul, abs_of_pos (inv_pos.2 h1), smul_smul]
  congr 1
  field_simp

@[simp] theorem ofDirection_toFun (p x : NormSphere n N) : ofDirection p x.toFun = x := by
  refine ext ?_
  rw [coe_ofDirection p x.toFun_ne_zero, toFun, norm_smul, norm_coe, mul_one, norm_inv,
    Real.norm_of_nonneg x.map_coe_pos.le, inv_inv, smul_smul, mul_inv_cancel₀ x.map_coe_pos.ne',
    one_smul]

/-- Every point with `N y = 1` is in the image of the immersion. -/
theorem exists_toFun_eq (p : NormSphere n N) {y : V} (hy : N y = 1) :
    ∃ x : NormSphere n N, x.toFun = y :=
  ⟨ofDirection p y, by
    rw [toFun_ofDirection p (N.ne_zero (by rw [hy]; exact one_ne_zero)), hy, inv_one, one_smul]⟩

theorem injective_toFun : Function.Injective (toFun : NormSphere n N → V) := fun x y h => by
  rw [← ofDirection_toFun x x, h, ofDirection_toFun]

instance : TopologicalSpace (NormSphere n N) :=
  inferInstanceAs (TopologicalSpace (sphere (0 : V) 1))
instance : T3Space (NormSphere n N) := inferInstanceAs (T3Space (sphere (0 : V) 1))

theorem continuous_coe : Continuous (coe : NormSphere n N → V) := continuous_subtypeVal

variable [Fact (finrank ℝ V = n + 1)]

instance : CompactSpace (NormSphere n N) :=
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  inferInstanceAs (CompactSpace (sphere (0 : V) 1))

instance [NeZero n] : ConnectedSpace (NormSphere n N) := connectedSpace_sphere V (NeZero.pos n)

instance : ChartedSpace (EuclideanSpace ℝ (Fin n)) (NormSphere n N) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin n)) (sphere (0 : V) 1))

instance : IsManifold (𝓡 n) ∞ (NormSphere n N) :=
  inferInstanceAs (IsManifold (𝓡 n) ∞ (sphere (0 : V) 1))

theorem contMDiff_coe : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ (coe : NormSphere n N → V) :=
  contMDiff_coe_sphere

/-- The map `y ↦ y / N y` is smooth outside of `0`. -/
theorem contDiffAt_radial (N : SmoothNorm V) {y : V} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (N y)⁻¹ • y) y :=
  ((N.contDiffAt y hy).inv (N.pos y hy).ne').smul contDiffAt_id

theorem contMDiff_toFun : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ (toFun : NormSphere n N → V) := fun x =>
  (contDiffAt_radial N x.coe_ne_zero).contMDiffAt.comp x (contMDiff_coe x)

theorem contMDiffAt_ofDirection (p : NormSphere n N) {y : V} (hy : y ≠ 0) :
    ContMDiffAt 𝓘(ℝ, V) (𝓡 n) ∞ (ofDirection p) y := by
  refine ContMDiffAt.codRestrict_sphere (V := V)
    (f := fun y : V => (ofDirection p y : sphere (0 : V) 1)) ?_
  have h1 : ContDiffAt ℝ ∞ (fun y : V => ‖y‖⁻¹ • y) y :=
    ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id
  refine h1.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hy] with z hz
  exact coe_ofDirection p hz

/-- The derivative of the immersion: `dF u = u / N - (dN u / N²) x`. -/
theorem mfderiv_toFun (x : NormSphere n N) (u : TangentSpace (𝓡 n) x) :
    (mfderiv (𝓡 n) 𝓘(ℝ, V) toFun x u : V) =
      fderiv ℝ (fun y => (N y)⁻¹ • y) x.coe (mfderiv (𝓡 n) 𝓘(ℝ, V) coe x u) := by
  have h1 : HasMFDerivAt (𝓡 n) 𝓘(ℝ, V) (toFun : NormSphere n N → V) x
      ((fderiv ℝ (fun y => (N y)⁻¹ • y) x.coe).comp
        (mfderiv (𝓡 n) 𝓘(ℝ, V) (coe : NormSphere n N → V) x)) :=
    ((contDiffAt_radial N x.coe_ne_zero).differentiableAt
      (by simp)).hasFDerivAt.hasMFDerivAt.comp x
        ((contMDiff_coe x).mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] V => L u) h1.mfderiv

theorem injective_mfderiv_toFun (x : NormSphere n N) :
    Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, V) toFun x) := by
  -- the radial projection `ofDirection` is a left inverse
  have h1 : HasMFDerivAt (𝓡 n) (𝓡 n) (fun y : NormSphere n N => ofDirection x y.toFun) x
      ((mfderiv 𝓘(ℝ, V) (𝓡 n) (ofDirection x) x.toFun).comp
        (mfderiv (𝓡 n) 𝓘(ℝ, V) toFun x)) :=
    ((contMDiffAt_ofDirection x x.toFun_ne_zero).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      ((contMDiff_toFun x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : (fun y : NormSphere n N => ofDirection x y.toFun) = id :=
    funext fun y => ofDirection_toFun x y
  rw [h2] at h1
  have h3 := hasMFDerivAt_unique h1 (hasMFDerivAt_id x)
  refine Function.LeftInverse.injective
    (g := (mfderiv 𝓘(ℝ, V) (𝓡 n) (ofDirection x) x.toFun)) fun u => ?_
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u) h3

/-- The metric of the hypersurface `{N = 1}`. -/
def metric (n : ℕ) (N : SmoothNorm V) [Fact (finrank ℝ V = n + 1)] :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : NormSphere n N → Type _) :=
  .ofImmersion toFun contMDiff_toFun injective_mfderiv_toFun

instance : RiemannianBundle (fun x : NormSphere n N => TangentSpace (𝓡 n) x) :=
  ⟨(metric n N).toRiemannianMetric⟩

instance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : NormSphere n N => TangentSpace (𝓡 n) x) := (metric n N).isContinuousRiemannianBundle

instance : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : NormSphere n N => TangentSpace (𝓡 n) x) := inferInstance

instance [NeZero n] : MetricSpace (NormSphere n N) := .ofRiemannianMetric (𝓡 n) (NormSphere n N)

instance [NeZero n] : IsRiemannianManifold (𝓡 n) (NormSphere n N) := ⟨fun _ _ => rfl⟩

theorem isIsometricImmersion_toFun :
    IsIsometricImmersion (𝓡 n) (toFun : NormSphere n N → V) where
  contMDiff := contMDiff_toFun
  inner_eq _ _ _ := rfl

/-- **The sectional curvatures of the unit sphere of a smooth norm are `≥ 0`.** -/
theorem sectionalNonneg : SectionalNonneg (𝓡 n) (NormSphere n N) := by
  have h1 : finrank ℝ V = n + 1 := Fact.out
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ h1
  refine isIsometricImmersion_toFun.sectionalNonneg_of_convexOn (by simpa using h1) N.convexOn
    map_toFun (fun x => N.contDiffAt _ x.toFun_ne_zero) fun x h => ?_
  have h2 := N.fderiv_apply_self x.toFun_ne_zero
  rw [h, map_toFun] at h2
  exact zero_ne_one h2

/-! ### The distance -/

variable [NeZero n]

/-- The chord is at most the distance. -/
theorem lipschitzWith_toFun : LipschitzWith 1 (toFun : NormSphere n N → V) :=
  lipschitzWith_one_of_norm_mfderiv_eq (I := 𝓡 n) (J := 𝓘(ℝ, V))
    (contMDiff_toFun.of_le (by simp)) fun _ _ => rfl

/-- **The chord and the distance agree to first order.** -/
theorem eventually_edist_le (p : NormSphere n N) {K : ℝ≥0} (hK : 1 < K) :
    ∀ᶠ q in 𝓝 p, edist p q ≤ K * edist p.toFun q.toFun :=
  isIsometricImmersion_toFun.eventually_edist_le
    ((contMDiffAt_ofDirection p p.toFun_ne_zero).of_le (by simp)) (ofDirection_toFun p) hK

omit [NeZero n] in
/-- The immersion is an embedding. -/
theorem isInducing_toFun : Topology.IsInducing (toFun : NormSphere n N → V) := by
  refine (Topology.IsClosedEmbedding.isInducing ?_)
  exact (contMDiff_toFun (n := n) (N := N)).continuous.isClosedEmbedding injective_toFun

/-! ### The quotient by the antipodal map -/

omit [Fact (finrank ℝ V = n + 1)] [NeZero n] in
/-- The group `{1, -1}` acts on the hypersurface. -/
instance : MulAction ℤˣ (NormSphere n N) where
  smul g x := mk n N ((g : ℤ) • x.coe) (by
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp)
  one_smul x := ext (one_smul ℤ x.coe)
  mul_smul g h x := ext (by
    change ((g * h : ℤˣ) : ℤ) • x.coe = (g : ℤ) • (h : ℤ) • x.coe
    rw [Units.val_mul, mul_smul])

omit [Fact (finrank ℝ V = n + 1)] [NeZero n] in
@[simp] theorem coe_smul (g : ℤˣ) (x : NormSphere n N) : (g • x).coe = (g : ℤ) • x.coe := rfl

omit [Fact (finrank ℝ V = n + 1)] [NeZero n] in
@[simp] theorem toFun_smul (g : ℤˣ) (x : NormSphere n N) : (g • x).toFun = (g : ℤ) • x.toFun := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [toFun, N.map_neg]

omit [Fact (finrank ℝ V = n + 1)] [NeZero n] in
theorem smul_ne {g : ℤˣ} (hg : g ≠ 1) (x : NormSphere n N) : g • x ≠ x := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact absurd rfl hg
  · intro h
    have h1 := congrArg coe h
    rw [coe_smul, Units.val_neg, Units.val_one, neg_smul, one_smul] at h1
    have h2 : (2 : ℝ) • x.coe = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    exact x.coe_ne_zero ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

omit [NeZero n] in
theorem contMDiff_smul (g : ℤˣ) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ fun x : NormSphere n N => g • x := fun x =>
  ContMDiffAt.codRestrict_sphere (f := fun y : NormSphere n N => (g • y : sphere (0 : V) 1))
    (((contDiff_const_smul ((g : ℤ) : ℝ)).contMDiff.comp contMDiff_coe x).congr_of_eventuallyEq
      (.of_forall fun y => by
        change (g : ℤ) • y.coe = ((g : ℤ) : ℝ) • y.coe
        rw [Int.cast_smul_eq_zsmul]))

omit [NeZero n] in
/-- The action preserves the metric. -/
theorem inner_mfderiv_smul (g : ℤˣ) (x : NormSphere n N) (u v : TangentSpace (𝓡 n) x) :
    (inner ℝ (mfderiv (𝓡 n) (𝓡 n) (fun x : NormSphere n N => g • x) x u)
      (mfderiv (𝓡 n) (𝓡 n) (fun x : NormSphere n N => g • x) x v) : ℝ) = inner ℝ u v := by
  have hF := isIsometricImmersion_toFun (n := n) (N := N)
  let L : V →L[ℝ] V := ((g : ℤ) : ℝ) • ContinuousLinearMap.id ℝ V
  have h1 : ∀ u : TangentSpace (𝓡 n) x, mfderiv (𝓡 n) 𝓘(ℝ, V) toFun (g • x)
      (mfderiv (𝓡 n) (𝓡 n) (fun x : NormSphere n N => g • x) x u) =
        ((g : ℤ) : ℝ) • (mfderiv (𝓡 n) 𝓘(ℝ, V) toFun x u : V) := by
    intro u
    have h2 : HasMFDerivAt (𝓡 n) 𝓘(ℝ, V) (fun y : NormSphere n N => (g • y).toFun) x
        ((mfderiv (𝓡 n) 𝓘(ℝ, V) toFun (g • x)).comp
          (mfderiv (𝓡 n) (𝓡 n) (fun x : NormSphere n N => g • x) x)) :=
      ((contMDiff_toFun (g • x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
        ((contMDiff_smul g x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasMFDerivAt (𝓡 n) 𝓘(ℝ, V) (fun y : NormSphere n N => ((g : ℤ) : ℝ) • y.toFun) x
        (L.comp (mfderiv (𝓡 n) 𝓘(ℝ, V) toFun x)) :=
      (L.hasFDerivAt (x := x.toFun)).hasMFDerivAt.comp x
        ((contMDiff_toFun x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 : (fun y : NormSphere n N => (g • y).toFun) = fun y => ((g : ℤ) : ℝ) • y.toFun :=
      funext fun y => by rw [toFun_smul, Int.cast_smul_eq_zsmul]
    rw [h4] at h2
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] V => L u) (hasMFDerivAt_unique h2 h3)
  rw [← hF.inner_eq, ← hF.inner_eq]
  refine (congrArg₂ (fun a b : V => (inner ℝ a b : ℝ)) (h1 u) (h1 v)).trans ?_
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_smul]
    rfl
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
    exact inner_neg_neg (E := V) _ _

instance : IsIsometricSMul ℤˣ (NormSphere n N) := by
  have h1 : ∀ g : ℤˣ, LipschitzWith 1 fun x : NormSphere n N => g • x := fun g =>
    lipschitzWith_one_of_norm_mfderiv_eq (I := 𝓡 n) (J := 𝓡 n)
      ((contMDiff_smul g).of_le (by simp)) fun x v => by
        rw [@norm_eq_sqrt_real_inner _ _ _, @norm_eq_sqrt_real_inner _ _ _, inner_mfderiv_smul]
  refine ⟨fun g x y => le_antisymm (by simpa using h1 g x y) ?_⟩
  have h2 := h1 g⁻¹ (g • x) (g • y)
  simp only [inv_smul_smul, ENNReal.coe_one, one_mul] at h2
  exact h2

/-- **The quotient of the unit sphere of a smooth norm by the antipodal map** is a closed manifold
with sectional curvatures `≥ 0`. -/
theorem isClosedSectionalNonneg_quotient :
    IsClosedSectionalNonneg n (MetricQuotient ℤˣ (NormSphere n N)) :=
  MetricQuotient.isClosedSectionalNonneg (I := 𝓡 n) finrank_euclideanSpace_fin
    (fun _ hg x => smul_ne hg x) contMDiff_smul inner_mfderiv_smul sectionalNonneg

end NormSphere
