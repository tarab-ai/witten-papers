/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.GeodesicUnique
import Geomlib.Manifold.Riemannian.HopfRinow
import Geomlib.Manifold.Riemannian.ImmersedGeodesic
import Geomlib.Spectral.RoundSphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The geodesics and the exponential map of the unit sphere

Context (true and complete): pure mathematics, Riemannian geometry.

The tangent space at `x` is mapped to the orthogonal complement of `x` by the derivative `dι` of the
inclusion of the sphere in the vector space.

## Main statements

* `UnitSphere.isGeodesic_greatCircle`: great circles are geodesics.
* `UnitSphere.coe_exp`: `exp_x w = cos |w| x + (sin |w| / |w|) dι w`.
* `UnitSphere.injOn_exp`: the exponential map is injective on the ball of radius `π`.
* `UnitSphere.exp_ne_neg`, `UnitSphere.exists_exp_eq`: the image of this ball is the sphere without
  the point `-x`.
-/

open Set Filter Module Bundle Manifold Metric InnerProductGeometry
open scoped Manifold Topology ContDiff

noncomputable section

namespace UnitSphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1)] {x : UnitSphere V}

/-- **Great circles are geodesics.** -/
theorem isGeodesic_greatCircle {a : V} {ha : ‖a‖ = 1} {hxa : (inner ℝ x.1 a : ℝ) = 0} :
    IsGeodesic (𝓡 n) (greatCircle x a ha hxa) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  refine isIsometricImmersion_coe.isGeodesic (contMDiff_greatCircle n)
    (c'' := fun t => -(greatCircle x a ha hxa t).1) hasDerivAt_coe_greatCircle (fun t => ?_)
    fun t w => ?_
  · have h1 := ((Real.hasDerivAt_sin t).neg.smul_const x.1).add
      ((Real.hasDerivAt_cos t).smul_const a)
    refine h1.congr_deriv ?_
    change _ = -(Real.cos t • x.1 + Real.sin t • a)
    module
  · rw [inner_neg_left, real_inner_comm]
    exact neg_eq_zero.2 (inner_mvfderiv_coe _ w)

/-- **The exponential map of the unit sphere.** -/
theorem coe_exp {e : TangentSpace (𝓡 n) x → UnitSphere V} (he : IsExpAt (𝓡 n) x e)
    (w : TangentSpace (𝓡 n) x) :
    coe (e w) = Real.cos ‖w‖ • x.1 + Real.sinc ‖w‖ • mvfderiv (𝓡 n) coe x w := by
  rcases eq_or_ne w 0 with rfl | h0
  · rw [he.map_zero, norm_zero, Real.cos_zero, one_smul, map_zero, smul_zero, add_zero]
    rfl
  have h1 : 0 < ‖w‖ := norm_pos_iff.2 h0
  obtain ⟨t, v, ht, hv, rfl⟩ : ∃ (t : ℝ) (v : TangentSpace (𝓡 n) x), 0 < t ∧ ‖v‖ = 1 ∧ w = t • v :=
    ⟨‖w‖, ‖w‖⁻¹ • w, h1, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne'],
      by rw [smul_smul, mul_inv_cancel₀ h1.ne', one_smul]⟩
  have ha : ‖mvfderiv (𝓡 n) coe x v‖ = 1 := (norm_mvfderiv_coe x v).trans hv
  have hxa : (inner ℝ x.1 (mvfderiv (𝓡 n) coe x v) : ℝ) = 0 :=
    (real_inner_comm _ _).trans (inner_mvfderiv_coe x v)
  have h2 : ∀ x' : UnitSphere V, x' = x → ∀ u : TangentSpace (𝓡 n) x',
      (mvfderiv (𝓡 n) coe x' u : V) = mvfderiv (𝓡 n) coe x v →
        (show EuclideanSpace ℝ (Fin n) from u) = (show EuclideanSpace ℝ (Fin n) from v) := by
    rintro _ rfl u h
    exact injective_mvfderiv_subtypeVal_sphere (E := V) (n := n) _ h
  have h3 : greatCircle x _ ha hxa = fun t : ℝ => e (t • v) := by
    refine isGeodesic_greatCircle.eq_of_velocity_eq (he.isGeodesic v) ?_ ?_
    · rw [greatCircle_zero, zero_smul, he.map_zero]
    · refine Eq.trans ?_ (he.velocity_zero v).symm
      refine h2 _ greatCircle_zero _ ?_
      rw [mvfderiv_coe_velocity_greatCircle]
      simp
  rw [← congrFun h3 t, coe_greatCircle, norm_smul, hv, mul_one, Real.norm_of_nonneg ht.le, map_smul,
    smul_smul, Real.sinc_of_ne_zero ht.ne', div_mul_cancel₀ _ ht.ne']

theorem inner_exp {e : TangentSpace (𝓡 n) x → UnitSphere V} (he : IsExpAt (𝓡 n) x e)
    (w : TangentSpace (𝓡 n) x) : (inner ℝ x.1 (e w).1 : ℝ) = Real.cos ‖w‖ := by
  have h1 : (inner ℝ x.1 (mvfderiv (𝓡 n) coe x w) : ℝ) = 0 :=
    (real_inner_comm _ _).trans (inner_mvfderiv_coe x w)
  have h2 := congrArg (fun a : V => (inner ℝ x.1 a : ℝ)) (coe_exp he w)
  refine h2.trans ?_
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, mul_zero, add_zero,
    real_inner_self_eq_norm_sq, norm_coe, one_pow, mul_one]

/-- **The exponential map of the sphere is injective on the ball of radius `π`.** -/
theorem injOn_exp {e : TangentSpace (𝓡 n) x → UnitSphere V} (he : IsExpAt (𝓡 n) x e) :
    InjOn e (ball 0 Real.pi) := by
  intro w hw w' hw' h
  rw [mem_ball_zero_iff] at hw hw'
  have h1 : ‖w‖ = ‖w'‖ := Real.injOn_cos ⟨norm_nonneg _, hw.le⟩ ⟨norm_nonneg _, hw'.le⟩ (by
    rw [← inner_exp he, ← inner_exp he, h])
  have h2 := (coe_exp he w).symm.trans ((congrArg coe h).trans (coe_exp he w'))
  rw [h1, add_right_inj] at h2
  have h3 : Real.sinc ‖w'‖ ≠ 0 := (Real.sinc_pos (by rwa [abs_norm])).ne'
  exact injective_mvfderiv_subtypeVal_sphere (E := V) (n := n) x (smul_right_injective V h3 h2)

/-- The antipodal point. -/
instance : Neg (UnitSphere V) := ⟨fun x => ⟨-x.1, by
  rw [mem_sphere_zero_iff_norm, norm_neg, norm_coe]⟩⟩

omit [Fact (finrank ℝ V = n + 1)] in
theorem coe_neg (x : UnitSphere V) : (-x).1 = -x.1 := rfl

/-- The ball of radius `π` does not contain the antipodal point. -/
theorem exp_ne_neg {e : TangentSpace (𝓡 n) x → UnitSphere V} (he : IsExpAt (𝓡 n) x e)
    {w : TangentSpace (𝓡 n) x} (hw : ‖w‖ < Real.pi) : e w ≠ -x := fun h => by
  have h1 := inner_exp he w
  rw [h, coe_neg, inner_neg_right, real_inner_self_eq_norm_sq, norm_coe, one_pow, ← Real.cos_pi]
    at h1
  exact hw.ne' (Real.injOn_cos ⟨Real.pi_pos.le, le_rfl⟩ ⟨norm_nonneg _, hw.le⟩ h1)

/-- All points but the antipodal point are in the image of the ball of radius `π`. -/
theorem exists_exp_eq (hn : 0 < n) {e : TangentSpace (𝓡 n) x → UnitSphere V}
    (he : IsExpAt (𝓡 n) x e) {y : UnitSphere V} (hy : y ≠ -x) :
    ∃ w : TangentSpace (𝓡 n) x, ‖w‖ < Real.pi ∧ e w = y := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ (Fact.out : _ = n + 1)
  have := isRiemannianManifold (V := V) hn
  obtain ⟨w, rfl, hw⟩ := he.exists_norm_eq_dist y
  refine ⟨w, lt_of_le_of_ne (hw.trans_le (angle_le_pi _ _)) fun h => hy (Subtype.ext ?_), rfl⟩
  have h1 := (inner_eq_neg_one_iff_of_norm_eq_one (𝕜 := ℝ) x.norm_coe (e w).norm_coe).1 (by
    rw [inner_exp he, h, Real.cos_pi])
  rw [coe_neg, h1, neg_neg]

end UnitSphere

end
