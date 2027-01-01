/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.LipschitzMap
import Geomlib.Manifold.Riemannian.ClosedExamples
import Geomlib.Manifold.Riemannian.RestrictedHessian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Round spheres

The unit sphere of a Euclidean space `V` of dimension `n + 1`, with the distance along great circles
`d(x, y) = ∠(x, y)`, is a closed Riemannian manifold of dimension `n` with `Ric = n - 1`. The space
`V` is arbitrary, so that the unit sphere of the quaternions is an example.

## Main definitions

* `UnitSphere V`: the unit sphere with the distance along great circles; `RoundSphere n` is `Sⁿ` in
  `ℝⁿ⁺¹`.
* `UnitSphere.map`: the isometry of the spheres that comes from a linear isometry.
* `UnitSphere.greatCircle`, `UnitSphere.greatSphere`.

## Main statements

* `Manifold.edist_le_riemannianEDist`: a function whose derivative has norm at most `1` is a lower
  bound for the Riemannian distance.
* `UnitSphere.isRiemannianManifold`: the distance along great circles is the Riemannian distance.
* `UnitSphere.isClosedRicciNonneg`: the sphere is a closed manifold with `Ric ≥ 0`.
* `UnitSphere.laplaceAt_comp_inner`: the Laplacian of the functions `h ⟪x, y⟫` of `x`.
* `UnitSphere.isHypersurface_greatSphere`, `UnitSphere.isMinimal_greatSphere`: great spheres are
  minimal hypersurfaces.
-/

open Set Filter Module Bundle Manifold MeasureTheory Metric InnerProductGeometry
open scoped Manifold Topology ContDiff NNReal ENNReal MetricExamples

noncomputable section

/-! ### Angle and chord -/

section chord

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y : V}

theorem InnerProductGeometry.norm_sub_eq_two_mul_sin (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ = 2 * Real.sin (angle x y / 2) := by
  have h1 := inner_eq_cos_angle_of_norm_eq_one hx hy
  have h2 := norm_sub_sq_real x y
  rw [hx, hy, h1] at h2
  have h3 : 0 ≤ Real.sin (angle x y / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [angle_nonneg x y])
      (by linarith [angle_le_pi x y, Real.pi_pos])
  have h4 : Real.cos (angle x y) = 1 - 2 * Real.sin (angle x y / 2) ^ 2 := by
    have h5 := Real.cos_two_mul (angle x y / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h5
    linarith [Real.sin_sq_add_cos_sq (angle x y / 2)]
  rw [← abs_of_nonneg (norm_nonneg (x - y)), ← abs_of_nonneg (mul_nonneg zero_le_two h3)]
  exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 (by rw [h2, h4]; ring)

/-- The chord is at most the arc. -/
theorem InnerProductGeometry.norm_sub_le_angle (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ≤ angle x y := by
  rw [norm_sub_eq_two_mul_sin hx hy]
  linarith [Real.sin_le (x := angle x y / 2) (by linarith [angle_nonneg x y])]

/-- The arc is at most `π / 2` times the chord. -/
theorem InnerProductGeometry.angle_le_mul_norm_sub (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y ≤ Real.pi / 2 * ‖x - y‖ := by
  rw [norm_sub_eq_two_mul_sin hx hy]
  have h1 := Real.mul_le_sin (x := angle x y / 2) (by linarith [angle_nonneg x y])
    (by linarith [angle_le_pi x y])
  have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  rw [← mul_assoc, mul_div_cancel₀ _ Real.pi_pos.ne'] at h2
  linarith

end chord

/-! ### A lower bound for the Riemannian distance -/

/-- A function whose derivative has norm at most `1` is a lower bound for the Riemannian
distance. -/
theorem Manifold.edist_le_riemannianEDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [RegularSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (h : ∀ (x : M) (v : TangentSpace I x), ‖mvfderiv I f x v‖ ≤ ‖v‖) (x y : M) :
    edist (f x) (f y) ≤ riemannianEDist I x y := by
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  have h1 : LipschitzWith 1 f := lipschitzWith_of_norm_mfderiv_le (I := I) (J := 𝓘(ℝ, ℝ)) hf
    one_ne_zero fun x v => by
      rw [NNReal.coe_one, one_mul]
      exact norm_tangentSpace_vectorSpace.trans_le (h x v)
  have h2 := h1 x y
  rwa [ENNReal.coe_one, one_mul] at h2

/-! ### The metric -/

/-- The unit sphere of a Euclidean space `V` with the distance along great circles,
`d(x, y) = ∠(x, y)`. The manifold structure is that of `Metric.sphere (0 : V) 1`. -/
def UnitSphere (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Type _ :=
  Metric.sphere (0 : V) 1

/-- The unit sphere `Sⁿ` of `ℝⁿ⁺¹` with the distance along great circles, `d(x, y) = ∠(x, y)`. -/
abbrev RoundSphere (n : ℕ) : Type := UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))

namespace UnitSphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_coe (x : UnitSphere V) : ‖x.1‖ = 1 := by simpa using x.2

theorem coe_ne_zero (x : UnitSphere V) : x.1 ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_coe])

/-- The angle as a metric; the topology is that of the angle. -/
@[reducible] def metricAux : MetricSpace (UnitSphere V) where
  dist x y := angle x.1 y.1
  dist_self x := angle_self x.coe_ne_zero
  dist_comm x y := angle_comm _ _
  dist_triangle x y z := angle_le_angle_add_angle _ _ _
  eq_of_dist_eq_zero {x y} h := Subtype.ext
    (eq_of_angle_eq_zero_of_norm_eq h (by rw [norm_coe, norm_coe]))

/-- The uniform structure, and so the topology, is by definition that of the sphere as a subset of
`V`. -/
instance : MetricSpace (UnitSphere V) :=
  letI : UniformSpace (UnitSphere V) := inferInstanceAs (UniformSpace (Metric.sphere (0 : V) 1))
  metricAux.replaceUniformity <| by
    refine (Metric.uniformity_basis_dist (α := Metric.sphere (0 : V) 1)).ext
      (@Metric.uniformity_basis_dist (UnitSphere V) metricAux.toPseudoMetricSpace) ?_ ?_
    · intro ε hε
      refine ⟨ε, hε, fun p hp => ?_⟩
      exact ((dist_eq_norm p.1.1 p.2.1).trans_le
        (norm_sub_le_angle (norm_coe p.1) (norm_coe p.2))).trans_lt hp
    · intro ε hε
      refine ⟨ε / (Real.pi / 2), by positivity, fun p hp => ?_⟩
      have h : ‖(p.1.1 : V) - p.2.1‖ < ε / (Real.pi / 2) :=
        (dist_eq_norm p.1.1 p.2.1).symm.trans_lt hp
      exact (angle_le_mul_norm_sub (norm_coe p.1) (norm_coe p.2)).trans_lt
        ((lt_div_iff₀' (by positivity)).1 h)

theorem dist_eq_angle (x y : UnitSphere V) : dist x y = angle x.1 y.1 := rfl

theorem cos_dist (x y : UnitSphere V) : Real.cos (dist x y) = inner ℝ x.1 y.1 :=
  (inner_eq_cos_angle_of_norm_eq_one x.norm_coe y.norm_coe).symm

instance : MeasurableSpace (UnitSphere V) := borel _

instance : BorelSpace (UnitSphere V) := ⟨rfl⟩

theorem continuous_coe : Continuous fun x : UnitSphere V => x.1 :=
  (continuous_subtypeVal : Continuous fun x : Metric.sphere (0 : V) 1 => (x : V))

theorem lipschitzWith_coe : LipschitzWith 1 fun x : UnitSphere V => x.1 :=
  LipschitzWith.of_dist_le' (K := 1) fun x y => by
    rw [one_mul, dist_eq_norm]
    exact norm_sub_le_angle x.norm_coe y.norm_coe

instance [FiniteDimensional ℝ V] : CompactSpace (UnitSphere V) :=
  have := FiniteDimensional.proper ℝ V
  inferInstanceAs (CompactSpace (Metric.sphere (0 : V) 1))

/-- A linear isometry `V → W` maps the unit sphere of `V` to that of `W`. -/
def map {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (φ : V ≃ₗᵢ[ℝ] W) :
    UnitSphere V ≃ᵢ UnitSphere W where
  toFun x := ⟨φ x.1, by rw [mem_sphere_zero_iff_norm, φ.norm_map, norm_coe]⟩
  invFun x := ⟨φ.symm x.1, by rw [mem_sphere_zero_iff_norm, φ.symm.norm_map, norm_coe]⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (φ.apply_symm_apply x.1)
  isometry_toFun := Isometry.of_dist_eq fun x y => φ.toLinearIsometry.angle_map x.1 y.1

theorem coe_map {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (φ : V ≃ₗᵢ[ℝ] W)
    (x : UnitSphere V) : (map φ x).1 = φ x.1 := rfl

/-- Isometries of the sphere preserve the inner product of points. -/
theorem inner_map_map {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (g : UnitSphere V ≃ᵢ UnitSphere W) (x y : UnitSphere V) :
    (inner ℝ (g x).1 (g y).1 : ℝ) = inner ℝ x.1 y.1 := by
  rw [← cos_dist, g.dist_eq, cos_dist]

/-! ### The Riemannian structure -/

variable {n : ℕ} [Fact (finrank ℝ V = n + 1)]

instance : ChartedSpace (EuclideanSpace ℝ (Fin n)) (UnitSphere V) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin n)) (Metric.sphere (0 : V) 1))

instance {k : ℕ∞ω} : IsManifold (𝓡 n) k (UnitSphere V) :=
  inferInstanceAs (IsManifold (𝓡 n) k (Metric.sphere (0 : V) 1))

instance : RiemannianBundle fun x : UnitSphere V => TangentSpace (𝓡 n) x :=
  inferInstanceAs (RiemannianBundle fun x : Metric.sphere (0 : V) 1 => TangentSpace (𝓡 n) x)

instance : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : UnitSphere V => TangentSpace (𝓡 n) x :=
  inferInstanceAs (IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : Metric.sphere (0 : V) 1 => TangentSpace (𝓡 n) x)

instance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    fun x : UnitSphere V => TangentSpace (𝓡 n) x :=
  inferInstanceAs (IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    fun x : Metric.sphere (0 : V) 1 => TangentSpace (𝓡 n) x)

/-- The inclusion of the unit sphere in `V`. -/
def coe (x : UnitSphere V) : V := x.1

theorem isIsometricImmersion_coe : IsIsometricImmersion (𝓡 n) (coe : UnitSphere V → V) :=
  isIsometricImmersion_sphere (V := V)

theorem secondFundamentalAt_coe (x : UnitSphere V) (u v : TangentSpace (𝓡 n) x) :
    secondFundamentalAt (𝓡 n) (coe : UnitSphere V → V) x u v = -(inner ℝ u v : ℝ) • x.1 :=
  secondFundamentalAt_sphere (V := V) x u v

theorem ricciAt_eq (x : UnitSphere V) (v w : TangentSpace (𝓡 n) x) :
    ricciAt (𝓡 n) x v w = (n - 1) * inner ℝ v w :=
  ricciAt_sphere (V := V) x v w

theorem contMDiff_coe : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ (coe : UnitSphere V → V) :=
  isIsometricImmersion_coe.contMDiff

theorem mdiffAt_coe (x : UnitSphere V) : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V) coe x :=
  (contMDiff_coe x).mdifferentiableAt (by simp)

/-- The tangent space at `x` is the orthogonal complement of `x`. -/
theorem range_mvfderiv_coe (x : UnitSphere V) :
    (mvfderiv (𝓡 n) coe x).range = (ℝ ∙ x.1)ᗮ :=
  range_mvfderiv_subtypeVal (E := V) (n := n) x

theorem inner_mvfderiv_coe (x : UnitSphere V) (u : TangentSpace (𝓡 n) x) :
    (inner ℝ (mvfderiv (𝓡 n) coe x u) x.1 : ℝ) = 0 := by
  have h : mvfderiv (𝓡 n) coe x u ∈ (ℝ ∙ x.1)ᗮ := by
    rw [← range_mvfderiv_coe (n := n) x]
    exact ⟨u, rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 h

theorem exists_mvfderiv_coe_eq (x : UnitSphere V) {a : V} (ha : (inner ℝ x.1 a : ℝ) = 0) :
    ∃ u : TangentSpace (𝓡 n) x, mvfderiv (𝓡 n) coe x u = a := by
  have h : a ∈ (ℝ ∙ x.1)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 ha
  rw [← range_mvfderiv_coe (n := n) x] at h
  exact h

theorem norm_mvfderiv_coe (x : UnitSphere V) (u : TangentSpace (𝓡 n) x) :
    ‖mvfderiv (𝓡 n) coe x u‖ = ‖u‖ := by
  have h := isIsometricImmersion_coe.inner_eq x u u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The derivative of `x ↦ ⟪x, e⟫` on the sphere. -/
theorem sq_inner_mvfderiv_coe_le (x : UnitSphere V) (u : TangentSpace (𝓡 n) x) {e : V}
    (he : ‖e‖ = 1) : (inner ℝ (mvfderiv (𝓡 n) coe x u) e : ℝ) ^ 2 ≤
      ‖u‖ ^ 2 * (1 - inner ℝ x.1 e ^ 2) := by
  have h1 : (inner ℝ (mvfderiv (𝓡 n) coe x u) e : ℝ) =
      inner ℝ (mvfderiv (𝓡 n) coe x u) (e - (inner ℝ x.1 e : ℝ) • x.1) := by
    rw [inner_sub_right, inner_smul_right, inner_mvfderiv_coe, mul_zero, sub_zero]
  have h2 : ‖e - (inner ℝ x.1 e : ℝ) • x.1‖ ^ 2 = 1 - inner ℝ x.1 e ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, he, norm_coe, real_inner_comm, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [h1, ← h2, ← norm_mvfderiv_coe x u, ← mul_pow]
  exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)

/-- The angle is a lower bound for the Riemannian distance. -/
theorem ofReal_angle_le_riemannianEDist (x y : UnitSphere V) :
    ENNReal.ofReal (angle x.1 y.1) ≤ riemannianEDist (𝓡 n) x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [angle_self x.coe_ne_zero]
  have hne : x.1 - y.1 ≠ 0 := sub_ne_zero.2 fun h => hxy (Subtype.ext h)
  set θ := angle x.1 y.1 with hθ
  set e : V := ‖x.1 - y.1‖⁻¹ • (x.1 - y.1) with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  have h0 : 0 ≤ θ / 2 := by linarith [angle_nonneg x.1 y.1]
  have h1 : θ / 2 ≤ Real.pi / 2 := by linarith [angle_le_pi x.1 y.1]
  have hs : ‖x.1 - y.1‖ = 2 * Real.sin (θ / 2) := norm_sub_eq_two_mul_sin x.norm_coe y.norm_coe
  have hs0 : 0 < Real.sin (θ / 2) := by
    have := norm_pos_iff.2 hne
    rw [hs] at this
    linarith
  have hin : 1 - (inner ℝ x.1 y.1 : ℝ) = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := norm_sub_sq_real x.1 y.1
    rw [norm_coe, norm_coe, hs] at h2
    linarith
  have hx : (inner ℝ x.1 e : ℝ) = Real.sin (θ / 2) := by
    rw [he, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, norm_coe, one_pow, hin,
      hs]
    field_simp
  have hy : (inner ℝ y.1 e : ℝ) = -Real.sin (θ / 2) := by
    have h2 : (inner ℝ x.1 y.1 : ℝ) - 1 = -(2 * Real.sin (θ / 2) ^ 2) := by linarith
    rw [he, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, norm_coe, one_pow,
      real_inner_comm, h2, hs]
    field_simp
  -- the functions `arcsin (c ⟪·, e⟫)`
  have key : ∀ c ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * Real.arcsin (c * Real.sin (θ / 2))) ≤
      riemannianEDist (𝓡 n) x y := by
    intro c hc
    have hlt : ∀ z : UnitSphere V, |c * (inner ℝ z.1 e : ℝ)| < 1 := by
      intro z
      rw [abs_mul, abs_of_pos hc.1]
      have h2 := abs_real_inner_le_norm z.1 e
      rw [norm_coe, he1, one_mul] at h2
      exact (mul_le_of_le_one_right hc.1.le h2).trans_lt hc.2
    have hφ : ∀ z : UnitSphere V, ContDiffAt ℝ 1 (fun v : V => Real.arcsin (c * inner ℝ v e))
        z.1 := by
      intro z
      have h2 := abs_lt.1 (hlt z)
      have h3 : ContDiffAt ℝ 1 (fun v : V => c * (inner ℝ v e : ℝ)) z.1 :=
        contDiffAt_const.mul (contDiffAt_id.inner ℝ contDiffAt_const)
      exact ContDiffAt.comp (g := Real.arcsin) z.1 (Real.contDiffAt_arcsin h2.1.ne' h2.2.ne) h3
    have hd : ∀ (z : UnitSphere V) (w : V), fderiv ℝ (fun v : V => Real.arcsin (c * inner ℝ v e))
        z.1 w = 1 / √(1 - (c * inner ℝ z.1 e) ^ 2) * (c * inner ℝ w e) := by
      intro z w
      have h2 := abs_lt.1 (hlt z)
      have h3 : HasFDerivAt (fun v : V => c * (inner ℝ v e : ℝ)) (c • innerSL ℝ e) z.1 := by
        have h4 := ((innerSL ℝ e).hasFDerivAt (x := z.1)).const_mul c
        refine h4.congr_of_eventuallyEq (.of_forall fun v => ?_)
        simp [real_inner_comm]
      have h5 := (Real.hasDerivAt_arcsin h2.1.ne' h2.2.ne).comp_hasFDerivAt z.1 h3
      refine (congrArg (fun L => L w) h5.fderiv).trans ?_
      simp [real_inner_comm]
    have h2 := edist_le_riemannianEDist (I := 𝓡 n) (M := UnitSphere V)
      (f := fun z => Real.arcsin (c * inner ℝ (coe z) e))
      (fun z => (hφ z).contMDiffAt.comp z ((contMDiff_coe z).of_le (by exact_mod_cast le_top)))
      (fun z v => ?_) x y
    · refine le_trans (le_of_eq ?_) h2
      change _ = edist (Real.arcsin (c * inner ℝ x.1 e)) (Real.arcsin (c * inner ℝ y.1 e))
      rw [hx, hy, mul_neg, Real.arcsin_neg, edist_dist, Real.dist_eq, sub_neg_eq_add, ← two_mul,
        abs_of_nonneg]
      exact mul_nonneg zero_le_two (Real.arcsin_nonneg.2 (mul_pos hc.1 hs0).le)
    · have h3 : mvfderiv (𝓡 n)
          (fun z : UnitSphere V => Real.arcsin (c * inner ℝ (coe z) e)) z v = _ :=
        mvfderiv_comp_vectorSpace (F := (coe : UnitSphere V → V))
          ((hφ z).differentiableAt one_ne_zero) (mdiffAt_coe z) v
      have h4 := (hd z (mvfderiv (𝓡 n) coe z v))
      have h5 := (sq_lt_one_iff_abs_lt_one _).2 (hlt z)
      have h6 := sq_inner_mvfderiv_coe_le z v he1
      set s : ℝ := inner ℝ z.1 e
      set t : ℝ := inner ℝ (mvfderiv (𝓡 n) coe z v) e
      rw [h3]
      refine (congrArg norm h4).trans_le ?_
      have h7 : 0 < √(1 - (c * s) ^ 2) := Real.sqrt_pos.2 (by linarith)
      rw [one_div_mul_eq_div, norm_div, Real.norm_of_nonneg h7.le, div_le_iff₀ h7]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      have h8 : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
      calc c ^ 2 * t ^ 2 ≤ c ^ 2 * (‖v‖ ^ 2 * (1 - s ^ 2)) := by gcongr
        _ ≤ ‖v‖ ^ 2 * (1 - (c * s) ^ 2) := by nlinarith [sq_nonneg ‖v‖]
  have hlim : Tendsto (fun c : ℝ => ENNReal.ofReal (2 * Real.arcsin (c * Real.sin (θ / 2))))
      (𝓝[<] 1) (𝓝 (ENNReal.ofReal θ)) := by
    have h2 : Continuous fun c : ℝ => ENNReal.ofReal (2 * Real.arcsin (c * Real.sin (θ / 2))) := by
      have := Real.continuous_arcsin
      exact ENNReal.continuous_ofReal.comp (by fun_prop)
    have h3 := h2.tendsto 1
    rw [one_mul, Real.arcsin_sin (by linarith) h1, mul_div_cancel₀ _ two_ne_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc using key c hc)

/-! ### Great circles -/

/-- The great circle `t ↦ cos t x + sin t e` for a unit vector `e` orthogonal to `x`. -/
def greatCircle (x : UnitSphere V) (e : V) (he : ‖e‖ = 1) (hxe : (inner ℝ x.1 e : ℝ) = 0)
    (t : ℝ) : UnitSphere V :=
  ⟨Real.cos t • x.1 + Real.sin t • e, by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real,
      norm_smul, norm_smul, inner_smul_left, inner_smul_right, hxe, norm_coe, he, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp⟩

variable {x : UnitSphere V} {e : V} {he : ‖e‖ = 1} {hxe : (inner ℝ x.1 e : ℝ) = 0}

theorem coe_greatCircle (t : ℝ) :
    coe (greatCircle x e he hxe t) = Real.cos t • x.1 + Real.sin t • e := rfl

theorem greatCircle_zero : greatCircle x e he hxe 0 = x :=
  Subtype.ext (by simp [greatCircle])

theorem hasDerivAt_coe_greatCircle (t : ℝ) : HasDerivAt (fun t => coe (greatCircle x e he hxe t))
    (-Real.sin t • x.1 + Real.cos t • e) t :=
  ((Real.hasDerivAt_cos t).smul_const x.1).add ((Real.hasDerivAt_sin t).smul_const e)

variable (n) in
theorem contMDiff_greatCircle : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (greatCircle x e he hxe) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ fun t : ℝ => Real.cos t • x.1 + Real.sin t • e :=
    ((Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)).contMDiff
  exact h.codRestrict_sphere (n := n) fun t => (greatCircle x e he hxe t).2

/-- The velocity of a great circle. -/
theorem mvfderiv_coe_velocity_greatCircle (t : ℝ) :
    mvfderiv (𝓡 n) coe (greatCircle x e he hxe t) (velocity (𝓡 n) (greatCircle x e he hxe) t) =
      -Real.sin t • x.1 + Real.cos t • e := by
  have h1 := (contMDiff_greatCircle n (x := x) (he := he) (hxe := hxe) t).mdifferentiableAt
    (by simp)
  have h2 : HasFDerivAt (fun r => coe (greatCircle x e he hxe r))
      ((mvfderiv (𝓡 n) coe (greatCircle x e he hxe t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (greatCircle x e he hxe) t) : ℝ →L[ℝ] V) t :=
    ((mdiffAt_coe (greatCircle x e he hxe t)).hasMFDerivAt.comp t h1.hasMFDerivAt).hasFDerivAt
  exact h2.hasDerivAt.unique (hasDerivAt_coe_greatCircle t)

theorem norm_velocity_greatCircle (t : ℝ) :
    ‖velocity (𝓡 n) (greatCircle x e he hxe) t‖ = 1 := by
  rw [← norm_mvfderiv_coe, mvfderiv_coe_velocity_greatCircle, ← sq_eq_sq₀ (norm_nonneg _)
    zero_le_one, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hxe,
    norm_coe, he, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp

theorem exists_orthogonal (hn : 0 < n) (x : UnitSphere V) :
    ∃ e : V, ‖e‖ = 1 ∧ (inner ℝ x.1 e : ℝ) = 0 := by
  have hV : finrank ℝ V = n + 1 := Fact.out
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ hV
  have h1 : finrank ℝ (ℝ ∙ x.1)ᗮ = n := Submodule.finrank_orthogonal_span_singleton x.coe_ne_zero
  have : Nontrivial (ℝ ∙ x.1)ᗮ := nontrivial_of_finrank_pos (R := ℝ) (h1 ▸ hn)
  obtain ⟨e, he⟩ := exists_norm_eq (ℝ ∙ x.1)ᗮ zero_le_one
  exact ⟨e, he, Submodule.mem_orthogonal_singleton_iff_inner_right.1 e.2⟩

/-- Any two points are joined by a great circle whose length is their angle. -/
theorem exists_greatCircle_eq (hn : 0 < n) (x y : UnitSphere V) :
    ∃ (e : V) (he : ‖e‖ = 1) (hxe : (inner ℝ x.1 e : ℝ) = 0),
      greatCircle x e he hxe (angle x.1 y.1) = y := by
  have hc := inner_eq_cos_angle_of_norm_eq_one x.norm_coe y.norm_coe
  set θ := angle x.1 y.1
  have h1 : ‖y.1 - Real.cos θ • x.1‖ = Real.sin θ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (sin_angle_nonneg _ _), norm_sub_sq_real, norm_smul,
      inner_smul_right, real_inner_comm, hc, norm_coe, norm_coe, mul_one, Real.norm_eq_abs, sq_abs,
      Real.sin_sq]
    ring
  rcases eq_or_ne (Real.sin θ) 0 with h0 | h0
  · obtain ⟨e, he, hxe⟩ := exists_orthogonal hn x
    refine ⟨e, he, hxe, Subtype.ext ?_⟩
    rw [h0, norm_eq_zero, sub_eq_zero] at h1
    change Real.cos θ • x.1 + Real.sin θ • e = y.1
    rw [h0, zero_smul, add_zero, h1]
  · refine ⟨(Real.sin θ)⁻¹ • (y.1 - Real.cos θ • x.1), ?_, ?_, Subtype.ext ?_⟩
    · rw [norm_smul, h1, Real.norm_of_nonneg (inv_nonneg.2 (sin_angle_nonneg _ _)),
        inv_mul_cancel₀ h0]
    · rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_coe,
        hc]
      ring
    · change Real.cos θ • x.1 + Real.sin θ • (Real.sin θ)⁻¹ • (y.1 - Real.cos θ • x.1) = y.1
      rw [smul_inv_smul₀ h0]
      abel

/-- **The distance along great circles is the Riemannian distance** of the metric induced from
`V`. -/
theorem isRiemannianManifold (hn : 0 < n) : IsRiemannianManifold (𝓡 n) (UnitSphere V) where
  out x y := by
    rw [edist_dist, dist_eq_angle]
    refine le_antisymm (ofReal_angle_le_riemannianEDist x y) ?_
    obtain ⟨e, he, hxe, hy⟩ := exists_greatCircle_eq hn x y
    refine (riemannianEDist_le_pathELength (γ := greatCircle x e he hxe) (a := 0)
      ((contMDiff_greatCircle n).of_le (by exact_mod_cast le_top)).contMDiffOn greatCircle_zero hy
      (angle_nonneg _ _)).trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    have h1 : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (greatCircle x e he hxe) t 1‖ₑ = 1 := fun t => by
      rw [← ofReal_norm]
      exact (congrArg ENNReal.ofReal (norm_velocity_greatCircle t)).trans ENNReal.ofReal_one
    simp [h1]

theorem connectedSpace (hn : 0 < n) : ConnectedSpace (UnitSphere V) :=
  connectedSpace_sphere V hn

variable (V) in
/-- **The unit sphere is a closed manifold with `Ric ≥ 0`**: `Ric = n - 1`. -/
theorem isClosedRicciNonneg (hn : 0 < n) : IsClosedRicciNonneg n (UnitSphere V) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  exact ⟨inferInstance, connectedSpace hn, inferInstance, inferInstance, inferInstance,
    inferInstance, isRiemannianManifold hn, ricciNonneg_sphere V hn⟩

/-! ### The Laplacian of functions of `⟪x, y⟫` -/

omit [Fact (finrank ℝ V = n + 1)] in
theorem inner_coe_eq_one_iff {x y : UnitSphere V} : (inner ℝ x.1 y.1 : ℝ) = 1 ↔ x = y :=
  (inner_eq_one_iff_of_norm_eq_one x.norm_coe y.norm_coe).trans Subtype.ext_iff.symm

/-- The Hessian of the restriction of `φ : V → ℝ` to the sphere. -/
theorem hessAt_comp_coe {φ : V → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : UnitSphere V)
    (u v : TangentSpace (𝓡 n) x) : hessAt (𝓡 n) (fun y : UnitSphere V => φ (coe y)) x u v =
      fderiv ℝ (fderiv ℝ φ) (coe x) (mvfderiv (𝓡 n) coe x u) (mvfderiv (𝓡 n) coe x v) -
        inner ℝ u v * fderiv ℝ φ (coe x) (coe x) := by
  have h := (isIsometricImmersion_coe (V := V)).hessAt_comp (x := x) hφ.contDiffAt u v
  rw [secondFundamentalAt_coe, map_smul, smul_eq_mul, neg_mul, ← sub_eq_add_neg] at h
  exact h

/-- The sum of the squares `⟪dι(eᵢ), y⟫²` for an orthonormal basis of the tangent space at `x` is
`|y|² - ⟪x, y⟫²`. -/
theorem sum_sq_inner_mvfderiv_coe (x : UnitSphere V) (y : V) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) x)) :
    ∑ i, (inner ℝ (mvfderiv (𝓡 n) coe x (b i)) y : ℝ) ^ 2 = ‖y‖ ^ 2 - inner ℝ x.1 y ^ 2 := by
  have hx : ‖x.1‖ = 1 := x.norm_coe
  obtain ⟨w, hw⟩ := exists_mvfderiv_coe_eq (n := n) x (a := y - (inner ℝ x.1 y : ℝ) • x.1) (by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]
    ring)
  have h1 : ∀ i, (inner ℝ (mvfderiv (𝓡 n) coe x (b i)) y : ℝ) = inner ℝ (b i) w := by
    intro i
    rw [← isIsometricImmersion_coe.inner_eq x (b i) w]
    rw [hw, inner_sub_right, inner_smul_right]
    have h2 := inner_mvfderiv_coe x (b i)
    change _ = inner ℝ (mvfderiv (𝓡 n) coe x (b i)) y - _ *
      inner ℝ (mvfderiv (𝓡 n) coe x (b i)) x.1
    rw [h2, mul_zero, sub_zero]
  have h2 : ∑ i, (inner ℝ (b i) w : ℝ) ^ 2 = ‖w‖ ^ 2 := by simpa using b.sum_sq_norm_inner_right w
  simp only [h1, h2]
  rw [← norm_mvfderiv_coe, hw, norm_sub_sq_real, norm_smul, inner_smul_right, hx, mul_one,
    real_inner_comm, Real.norm_eq_abs, sq_abs]
  ring

/-- **The Laplacian of `x ↦ h ⟪x, y⟫`** on the unit sphere, for a unit vector `y`, is
`(1 - t²) h'' - n t h'` with `t = ⟪x, y⟫`. -/
theorem laplaceAt_comp_inner {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (x : UnitSphere V) {y : V}
    (hy : ‖y‖ = 1) : laplaceAt (𝓡 n) (fun x : UnitSphere V => h (inner ℝ x.1 y)) x =
      (1 - inner ℝ x.1 y ^ 2) * deriv (deriv h) (inner ℝ x.1 y) -
        n * inner ℝ x.1 y * deriv h (inner ℝ x.1 y) := by
  have hφ : ContDiff ℝ ∞ fun v : V => h (inner ℝ v y) :=
    hh.comp (contDiff_id.inner ℝ contDiff_const)
  have hh1 : ∀ t, HasDerivAt h (deriv h t) t := fun t =>
    (hh.differentiable (by simp) t).hasDerivAt
  have hh2 : ∀ t, HasDerivAt (deriv h) (deriv (deriv h) t) t := fun t =>
    ((contDiff_infty_iff_deriv.1 hh).2.differentiable (by simp) t).hasDerivAt
  have hin : ∀ v : V, HasFDerivAt (fun v : V => (inner ℝ v y : ℝ)) (innerSL ℝ y) v := fun v =>
    ((innerSL ℝ y).hasFDerivAt (x := v)).congr_of_eventuallyEq
      (.of_forall fun v => real_inner_comm _ _)
  have h1 : fderiv ℝ (fun v : V => h (inner ℝ v y)) =
      fun v => deriv h (inner ℝ v y) • innerSL ℝ y :=
    funext fun v => ((hh1 _).comp_hasFDerivAt v (hin v)).fderiv
  have h2 : ∀ v a b : V, fderiv ℝ (fderiv ℝ fun v : V => h (inner ℝ v y)) v a b =
      deriv (deriv h) (inner ℝ v y) * (inner ℝ a y * inner ℝ b y) := by
    intro v a b
    have h3 : HasFDerivAt (fun v : V => deriv h (inner ℝ v y) • innerSL ℝ y) _ v :=
      ((hh2 _).comp_hasFDerivAt v (hin v)).smul_const (innerSL ℝ y)
    rw [h1, h3.fderiv]
    simp [real_inner_comm, mul_assoc]
  have h3 : ∀ u : TangentSpace (𝓡 n) x,
      hessAt (𝓡 n) (fun x : UnitSphere V => h (inner ℝ x.1 y)) x u u =
        deriv (deriv h) (inner ℝ x.1 y) * inner ℝ (mvfderiv (𝓡 n) coe x u) y ^ 2 -
          ‖u‖ ^ 2 * (deriv h (inner ℝ x.1 y) * inner ℝ x.1 y) := by
    intro u
    refine (hessAt_comp_coe hφ x u u).trans ?_
    rw [h2, h1, real_inner_self_eq_norm_sq, sq (inner ℝ _ y : ℝ)]
    simp [real_inner_comm, coe]
  rw [laplaceAt]
  simp only [h3, OrthonormalBasis.norm_eq_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_sq_inner_mvfderiv_coe, hy]
  have h4 : finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
  simp [h4]
  ring

/-! ### Great spheres -/

/-- The great sphere orthogonal to `e`. -/
def greatSphere (e : V) : Set (UnitSphere V) := {x | (inner ℝ x.1 e : ℝ) = 0}

omit [Fact (finrank ℝ V = n + 1)] in
theorem mem_greatSphere {e : V} {x : UnitSphere V} :
    x ∈ greatSphere e ↔ (inner ℝ x.1 e : ℝ) = 0 := Iff.rfl

theorem mvfderiv_inner_coe (x : UnitSphere V) (e : V) (u : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun x : UnitSphere V => (inner ℝ x.1 e : ℝ)) x u =
      inner ℝ (mvfderiv (𝓡 n) coe x u) e := by
  refine (mvfderiv_inner_vectorSpace (mdiffAt_coe x)
    (mdifferentiableAt_const (c := e)) u).trans ?_
  rw [mvfderiv_const]
  simp

/-- The function `⟪x, e⟫` is an equation of the great sphere orthogonal to `e`, where the point `x`
is not a multiple of `e`. -/
theorem isLocalEquation_greatSphere {e : V} (he : ‖e‖ = 1) :
    IsLocalEquation (𝓡 n) (greatSphere e) {x : UnitSphere V | (inner ℝ x.1 e : ℝ) ^ 2 < 1}
      fun x => inner ℝ x.1 e where
  isOpen := isOpen_lt ((continuous_coe.inner continuous_const).pow 2) continuous_const
  contMDiffOn := by
    have h : ContDiff ℝ ∞ fun v : V => (inner ℝ v e : ℝ) := contDiff_id.inner ℝ contDiff_const
    exact (h.contMDiff.comp contMDiff_coe).contMDiffOn
  eq_zero _ _ := Iff.rfl
  mfderiv_ne x hx h0 := by
    obtain ⟨w, hw⟩ := exists_mvfderiv_coe_eq (n := n) x (a := e - (inner ℝ x.1 e : ℝ) • x.1) (by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_coe]
      ring)
    have h1 := mvfderiv_inner_coe x e w
    have h2 : mvfderiv (𝓡 n) (fun x : UnitSphere V => (inner ℝ x.1 e : ℝ)) x w = 0 :=
      congrArg (fun L => L w) h0
    rw [h2, hw, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he] at h1
    have h3 : (inner ℝ x.1 e : ℝ) ^ 2 < 1 := hx
    simp only [conj_trivial] at h1
    nlinarith

theorem isHypersurface_greatSphere {e : V} (he : ‖e‖ = 1) :
    IsHypersurface (𝓡 n) (greatSphere e : Set (UnitSphere V)) :=
  ⟨isClosed_eq (continuous_coe.inner continuous_const) continuous_const, fun x hx =>
    ⟨_, _, by simp [mem_greatSphere.1 hx], isLocalEquation_greatSphere he⟩⟩

/-- **A great sphere is minimal.** -/
theorem isMinimal_greatSphere (e : V) :
    IsMinimal (𝓡 n) (greatSphere e : Set (UnitSphere V)) := by
  refine isMinimal_of_hessAt_eq_zero fun U f hf x hx u hu => ?_
  have hfx : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x :=
    (hf.contMDiffOn x hx.2).contMDiffAt (hf.isOpen.mem_nhds hx.2)
  -- unit vectors: the great circle in the direction `w` lies in the great sphere
  have h1 : ∀ w : TangentSpace (𝓡 n) x, ‖w‖ = 1 → (inner ℝ (mvfderiv (𝓡 n) coe x w) e : ℝ) = 0 →
      mvfderiv (𝓡 n) f x w = 0 ∧ hessAt (𝓡 n) f x w w = 0 := by
    intro w hw hwe
    have ha : ‖mvfderiv (𝓡 n) coe x w‖ = 1 := by rw [norm_mvfderiv_coe, hw]
    have hxa : (inner ℝ x.1 (mvfderiv (𝓡 n) coe x w) : ℝ) = 0 :=
      (real_inner_comm _ _).trans (inner_mvfderiv_coe x w)
    set γ := greatCircle x _ ha hxa with hγ
    have hγ0 : γ 0 = x := greatCircle_zero
    have hγs := contMDiff_greatCircle n (x := x) (he := ha) (hxe := hxa)
    have h0 : ∀ᶠ r in 𝓝 (0 : ℝ), f (γ r) = 0 := by
      have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ U :=
        hγs.continuous.continuousAt.eventually (hf.isOpen.mem_nhds (by
          rw [← hγ, hγ0]
          exact hx.2))
      filter_upwards [h2] with r hr
      refine (hf.eq_zero _ hr).1 ?_
      change (inner ℝ (Real.cos r • x.1 + Real.sin r • _) e : ℝ) = 0
      rw [inner_add_left, inner_smul_left, inner_smul_left, hwe, mem_greatSphere.1 hx.1]
      simp
    have hv : ∀ x' : UnitSphere V, ∀ h : x' = x, ∀ v : TangentSpace (𝓡 n) x',
        (mvfderiv (𝓡 n) coe x' v : V) = mvfderiv (𝓡 n) coe x w →
        mvfderiv (𝓡 n) f x' v = mvfderiv (𝓡 n) f x w ∧
          hessAt (𝓡 n) f x' v v = hessAt (𝓡 n) f x w w := by
      rintro _ rfl v h
      rw [injective_mvfderiv_subtypeVal_sphere (E := V) (n := n) _ h]
      exact ⟨rfl, rfl⟩
    have h3 := hv (γ 0) hγ0 (velocity (𝓡 n) γ 0) (by
      rw [mvfderiv_coe_velocity_greatCircle]
      simp)
    have hfγ : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (γ 0) := by rwa [hγ0]
    rw [← h3.1, ← h3.2]
    constructor
    · exact (hasDerivAt_comp_velocity (hfγ.mdifferentiableAt (by simp))
        ((hγs 0).mdifferentiableAt (by simp))).unique
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h0)
    · refine isIsometricImmersion_coe.hessAt_eq_zero_of_curve
        (.of_forall fun r => (hγs r).mdifferentiableAt (by simp))
        (.of_forall fun r => hasDerivAt_coe_greatCircle r) (a := -x.1) ?_ (fun w' => ?_) hfγ ?_
      · have h4 : HasDerivAt (fun r => -Real.sin r • x.1 + Real.cos r • mvfderiv (𝓡 n) coe x w)
            _ 0 := ((Real.hasDerivAt_sin 0).neg.smul_const x.1).add
              ((Real.hasDerivAt_cos 0).smul_const (mvfderiv (𝓡 n) coe x w))
        simpa using h4
      · have h4 := inner_mvfderiv_coe (γ 0) w'
        rw [real_inner_comm, inner_neg_right, neg_eq_zero]
        exact (congrArg (fun z : V => (inner ℝ (mvfderiv (𝓡 n) coe (γ 0) w') z : ℝ))
          (congrArg coe hγ0)).symm.trans h4
      · rw [h0.self_of_nhds]
        exact h0
  -- the tangent vectors of the great sphere
  have h2 : ∀ w : TangentSpace (𝓡 n) x, (inner ℝ (mvfderiv (𝓡 n) coe x w) e : ℝ) = 0 →
      mvfderiv (𝓡 n) f x w = 0 ∧ hessAt (𝓡 n) f x w w = 0 := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [hessAt]
    have h3 := h1 (‖w‖⁻¹ • w) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]) (by
      rw [map_smul, inner_smul_left, hw, mul_zero])
    have h4 : ‖w‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hw0)
    rw [map_smul, hessAt, map_smul, inner_smul_left, inner_smul_right] at h3
    simpa [h4, hessAt] using h3
  refine (h2 u ?_).2
  by_contra hne
  refine hf.mfderiv_ne x hx.2 (ContinuousLinearMap.ext fun v => ?_)
  have h3 := (h2 (v - ((inner ℝ (mvfderiv (𝓡 n) coe x v) e : ℝ) /
    inner ℝ (mvfderiv (𝓡 n) coe x u) e) • u) (by
      rw [map_sub, map_smul, inner_sub_left, inner_smul_left]
      simp [div_mul_cancel₀ _ hne])).1
  rw [map_sub, map_smul, hu, smul_zero, sub_zero] at h3
  exact h3

theorem nonempty_greatSphere (hn : 0 < n) (e : UnitSphere V) :
    (greatSphere e.1 : Set (UnitSphere V)).Nonempty := by
  obtain ⟨a, ha, h⟩ := exists_orthogonal hn e
  exact ⟨⟨a, by simpa using ha⟩, (real_inner_comm _ _).trans h⟩

end UnitSphere

/-- Example: the equator of the sphere `S²` is a minimal hypersurface, and it is not empty. -/
example : letI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    ∃ S : Set (RoundSphere 2), IsHypersurface (𝓡 2) S ∧ IsMinimal (𝓡 2) S ∧ S.Nonempty := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let e : RoundSphere 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact ⟨UnitSphere.greatSphere e.1, UnitSphere.isHypersurface_greatSphere e.norm_coe,
    UnitSphere.isMinimal_greatSphere e.1, UnitSphere.nonempty_greatSphere two_pos e⟩
