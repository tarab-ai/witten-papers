/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.AntipodalBall
import Geomlib.Spectral.ThinDisc

/-!
# The limit of the quotients of thin ellipsoids

`ThinEllipsoid.Disc n h0` is the quotient of the ellipsoid `{(x, ε t) : |x|² + t² = 1}` in `ℝⁿ × ℝ`
by the antipodal map. For `ε → 0` these spaces converge, in the sense of Gromov and Hausdorff, to
the flat unit ball of `ℝⁿ` with antipodal points of the boundary identified.

## Main statements

* `Manifold.exists_dist_add_dist_lt`: a short path between two points at which a continuous function
  has different signs passes through a zero of the function.
* `ThinEllipsoid.flatten`: the map `±(x, ε t) ↦ x`, for `t ≥ 0`.
* `ThinEllipsoid.isApproxIsometry_flatten`: it is an approximation with the error `4 ε`.
-/

open Set Filter Module Metric MeasureTheory MetricMeasure
open scoped Manifold Topology NNReal ENNReal

noncomputable section

open Bundle Manifold in
/-- On a Riemannian manifold a short path between two points at which a continuous function has
different signs passes through a zero of the function. -/
theorem Manifold.exists_dist_add_dist_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [PseudoMetricSpace M]
    [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    {g : M → ℝ} (hg : Continuous g) {x y : M} (hx : 0 ≤ g x) (hy : g y ≤ 0) {η : ℝ} (hη : 0 < η) :
    ∃ z, g z = 0 ∧ dist x z + dist z y < dist x y + η := by
  have h1 : riemannianEDist I x y < ENNReal.ofReal (dist x y + η) := by
    rw [← IsRiemannianManifold.out (I := I) x y, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  obtain ⟨γ, h0, h1', hγ, hl⟩ := exists_lt_of_riemannianEDist_lt h1
  obtain ⟨t, ht, hz⟩ : (0 : ℝ) ∈ (fun t => g (γ t)) '' Icc 0 1 :=
    intermediate_value_Icc' zero_le_one (hg.comp_continuousOn hγ.continuousOn)
      ⟨by simpa [h1'] using hy, by simpa [h0] using hx⟩
  have h3 : edist x (γ t) ≤ pathELength I γ 0 t := by
    rw [IsRiemannianManifold.out (I := I) x]
    exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) h0 rfl ht.1
  have h4 : edist (γ t) y ≤ pathELength I γ t 1 := by
    rw [IsRiemannianManifold.out (I := I) (γ t)]
    exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_left ht.1)) rfl h1' ht.2
  rw [← pathELength_add ht.1 ht.2] at hl
  have h5 := (add_le_add h3 h4).trans_lt hl
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h5
  exact ⟨γ t, hz, h5⟩

namespace ThinEllipsoid

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

local notation "𝕍" n:max => WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)

variable {n : ℕ} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)

/-- The first component of a unit vector is in the closed unit ball. -/
theorem norm_fst_le {z : 𝕍 n} (hz : ‖z‖ = 1) : ‖z.fst‖ ≤ 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 z
  rw [hz, Real.norm_eq_abs, sq_abs] at h
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith [sq_nonneg z.snd])

/-- The points of the equator are the points `(z, 0)` with `|z| = 1`. -/
theorem norm_fst_eq_one {z : 𝕍 n} (hz : ‖z‖ = 1) (h : z.snd = 0) : ‖z.fst‖ = 1 := by
  have h2 := WithLp.prod_norm_sq_eq_of_L2 z
  rw [hz, h, norm_zero] at h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)

variable [NeZero n]

/-- The point `x` for `(x, ε t)` with `t ≥ 0`, and `-x` for `t < 0`. -/
def flattenFun (z : Thin n h0) : AntipodalBall n :=
  AntipodalBall.ofPoint (if 0 ≤ z.coe.snd then z.coe.fst else -z.coe.fst)

/-- The value on the closed upper half. -/
theorem flattenFun_of_nonneg {z : Thin n h0} (hz : 0 ≤ z.coe.snd) :
    flattenFun h0 z = AntipodalBall.ofPoint z.coe.fst := by
  rw [flattenFun, ite_eq_left hz]

/-- Antipodal points have the same image. -/
theorem flattenFun_smul (g : ℤˣ) (z : Thin n h0) : flattenFun h0 (g • z) = flattenFun h0 z := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul]
  have h2 : ((-1 : ℤˣ) • z).coe = -z.coe := by simp
  have h3 : ((-1 : ℤˣ) • z).coe.snd = -z.coe.snd := by rw [h2]; rfl
  have h4 : ((-1 : ℤˣ) • z).coe.fst = -z.coe.fst := by rw [h2]; rfl
  rw [flattenFun, flattenFun, h3, h4]
  rcases lt_trichotomy z.coe.snd 0 with h | h | h
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]
  · rw [ite_eq_left (by linarith), ite_eq_left (by linarith),
      AntipodalBall.ofPoint_neg (norm_fst_eq_one z.norm_coe h)]
  · rw [ite_eq_right (by linarith), ite_eq_left (by linarith), neg_neg]

/-- **The map to the flat ball**: `±(x, ε t) ↦ x`, for `t ≥ 0`. -/
def flatten : Disc n h0 → AntipodalBall n :=
  Quotient.lift (flattenFun h0) fun a b h => by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 h
    exact flattenFun_smul h0 g b

/-- The value of the map at a class. -/
theorem flatten_mk (z : Thin n h0) : flatten h0 (.mk ℤˣ z) = flattenFun h0 z := rfl

omit [NeZero n] in
/-- Every point of the quotient is the class of a point of the closed upper half. -/
theorem exists_nonneg_mk_eq (q : Disc n h0) :
    ∃ z : Thin n h0, 0 ≤ z.coe.snd ∧ MetricQuotient.mk ℤˣ z = q := by
  obtain ⟨z, rfl⟩ := MetricQuotient.mk_surjective q
  rcases le_total 0 z.coe.snd with h | h
  · exact ⟨z, h, rfl⟩
  · refine ⟨(-1 : ℤˣ) • z, ?_, MetricQuotient.mk_smul _ _⟩
    simpa using h

/-- The projection of the ellipsoid to `ℝⁿ` does not increase distances. -/
theorem norm_fst_sub_le_dist (z z' : Thin n h0) : ‖z.coe.fst - z'.coe.fst‖ ≤ dist z z' := by
  have h2 := Ellipsoid.lipschitzWith_toFun.dist_le_mul z z'
  rw [NNReal.coe_one, one_mul, dist_eq_norm] at h2
  refine le_trans ?_ h2
  have h3 : z.toFun - z'.toFun = stretch n h0 (z.coe - z'.coe) := (map_sub _ _ _).symm
  rw [h3]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_stretch_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The map does not increase distances. -/
theorem dist_flatten_le (q q' : Disc n h0) : dist (flatten h0 q) (flatten h0 q') ≤ dist q q' := by
  obtain ⟨z, hz, rfl⟩ := exists_nonneg_mk_eq h0 q
  obtain ⟨z', hz', rfl⟩ := exists_nonneg_mk_eq h0 q'
  rw [flatten_mk, flatten_mk, flattenFun_of_nonneg h0 hz, flattenFun_of_nonneg h0 hz',
    AntipodalBall.dist_ofPoint (norm_fst_le z.norm_coe) (norm_fst_le z'.norm_coe)]
  obtain ⟨g, hg⟩ := MetricQuotient.exists_dist_mk_eq (G := ℤˣ) z z'
  rw [hg]
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul]
    exact (min_le_left _ _).trans (norm_fst_sub_le_dist h0 z z')
  -- a path from the upper to the lower half meets the equator
  refine (min_le_right _ _).trans (le_of_forall_pos_le_add fun η hη => ?_)
  have hsnd : Continuous fun z : Thin n h0 => z.coe.snd :=
    (WithLp.sndL 2 ℝ (𝔼 n) ℝ).continuous.comp Ellipsoid.continuous_coe
  have h2 : ((-1 : ℤˣ) • z').coe = -z'.coe := by simp
  obtain ⟨w, hw, h3⟩ := Manifold.exists_dist_add_dist_lt (𝓡 n) hsnd hz
    (y := (-1 : ℤˣ) • z') (by rw [h2]; exact neg_nonpos.2 hz') hη
  have h4 := AntipodalBall.jump_le z.coe.fst z'.coe.fst (norm_fst_eq_one w.norm_coe hw)
  have h5 := norm_fst_sub_le_dist h0 z w
  have h6 := norm_fst_sub_le_dist h0 w ((-1 : ℤˣ) • z')
  have h7 : ((-1 : ℤˣ) • z').coe.fst = -z'.coe.fst := by rw [h2]; rfl
  rw [h7, sub_neg_eq_add] at h6
  linarith

omit [NeZero n] in
include h1 in
/-- A point of the closed upper half is the image under `proj` of a point near its projection to the
ball. -/
theorem exists_proj_eq {z : Thin n h0} (hz : 0 ≤ z.coe.snd) :
    ∃ y : 𝔼 n, proj h0 h1 y = .mk ℤˣ z ∧ ‖y - z.coe.fst‖ ≤ ε := by
  by_cases hx : z.coe.fst = 0
  · refine ⟨0, congrArg _ (Ellipsoid.ext ?_), by simp [hx, h0.le]⟩
    have h2 := WithLp.prod_norm_sq_eq_of_L2 z.coe
    rw [z.norm_coe, hx, norm_zero, Real.norm_eq_abs, sq_abs] at h2
    have h3 : z.coe.snd = 1 := by nlinarith
    rw [coe_expMap]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · exact (smul_zero _).trans hx.symm
    · refine Eq.trans ?_ h3.symm
      simp [point, Ellipse.angle_zero h0 h1]
  · refine ⟨logMap ε z.coe, congrArg _ (Ellipsoid.ext (x := expMap h0 h1 (logMap ε z.coe))
      (point_logMap h0 h1 z.norm_coe hx)), ?_⟩
    have hr : 0 < ‖z.coe.fst‖ := norm_pos_iff.2 hx
    have hr1 := norm_fst_le z.norm_coe
    have h2 : Real.arccos z.coe.snd ∈ Icc 0 (Real.pi / 2) :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 hz⟩
    have h3 := Ellipse.arc_le h0 h2
    have h4 := Ellipse.sin_le_arc (ε := ε) h2.1
    rw [← norm_fst_eq z.norm_coe] at h3 h4
    rw [abs_of_nonneg hr.le] at h4
    have h5 : logMap ε z.coe - z.coe.fst =
        ((Ellipse.arc ε (Real.arccos z.coe.snd) - ‖z.coe.fst‖) / ‖z.coe.fst‖) • z.coe.fst := by
      rw [logMap, sub_div, div_self hr.ne', sub_smul, one_smul]
    rw [h5, norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 h4) hr.le),
      div_mul_cancel₀ _ hr.ne']
    nlinarith

include h0 in
/-- The quarter of the meridian has a length between `1` and `1 + ε`. -/
theorem radius_mem : radius ε ∈ Icc 1 (1 + ε) := by
  have h2 : Real.pi / 2 ∈ Icc 0 (Real.pi / 2) := ⟨by positivity, le_rfl⟩
  have h3 := Ellipse.arc_le h0 h2
  have h4 := Ellipse.sin_le_arc (ε := ε) h2.1
  rw [Real.sin_pi_div_two] at h3 h4
  rw [abs_one] at h4
  rw [mul_one] at h3
  exact ⟨h4, h3⟩

omit [NeZero n] in
/-- Antipodal points of the sphere of radius `radius ε` have the same image. -/
theorem proj_neg_of_norm_eq {y : 𝔼 n} (hy : ‖y‖ = radius ε) :
    proj h0 h1 (-y) = proj h0 h1 y := by
  refine MetricQuotient.mk_eq_mk.2 ⟨-1, Ellipsoid.ext ?_⟩
  rw [Ellipsoid.coe_smul, coe_expMap, coe_expMap]
  have h2 : Real.cos (Ellipse.angle ε ‖y‖) = 0 := by
    rw [hy, radius, Ellipse.angle_arc h0 h1, Real.cos_pi_div_two]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp [point]
  · simp [point, h2]

include h1 in
/-- Up to `4 ε` the map does not decrease distances. -/
theorem dist_le_dist_flatten (q q' : Disc n h0) :
    dist q q' ≤ dist (flatten h0 q) (flatten h0 q') + 4 * ε := by
  obtain ⟨z, hz, rfl⟩ := exists_nonneg_mk_eq h0 q
  obtain ⟨z', hz', rfl⟩ := exists_nonneg_mk_eq h0 q'
  rw [flatten_mk, flatten_mk, flattenFun_of_nonneg h0 hz, flattenFun_of_nonneg h0 hz',
    AntipodalBall.dist_ofPoint (norm_fst_le z.norm_coe) (norm_fst_le z'.norm_coe)]
  obtain ⟨y, hy, h2⟩ := exists_proj_eq h0 h1 hz
  obtain ⟨y', hy', h3⟩ := exists_proj_eq h0 h1 hz'
  rw [← hy, ← hy']
  have hL : ∀ a b : 𝔼 n, dist (proj h0 h1 a : Disc n h0) (proj h0 h1 b) ≤ ‖a - b‖ := fun a b => by
    simpa [dist_eq_norm] using (lipschitzWith_proj h0 h1).dist_le_mul a b
  set p := z.coe.fst
  set p' := z'.coe.fst
  rw [← sub_le_iff_le_add]
  refine le_min ?_ ?_
  · have h4 : ‖y - y'‖ ≤ ‖y - p‖ + ‖p - p'‖ + ‖y' - p'‖ := by
      rw [show y - y' = (y - p) + (p - p') - (y' - p') by abel]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith [hL y y']
  · obtain ⟨w, hw, h4⟩ := AntipodalBall.exists_jump_eq p p'
    rw [h4]
    obtain ⟨hR, hR'⟩ := radius_mem (ε := ε) h0
    set R := radius ε
    have hRw : ‖R • w‖ = R := by rw [norm_smul, hw, mul_one, Real.norm_of_nonneg (by linarith)]
    have h5 : ‖R • w - w‖ ≤ ε := by
      rw [show R • w - w = (R - 1) • w by rw [sub_smul, one_smul], norm_smul, hw, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have h6 := dist_triangle (proj h0 h1 y : Disc n h0) (proj h0 h1 (R • w)) (proj h0 h1 y')
    have h7 := hL y (R • w)
    have h8 := hL (-(R • w)) y'
    rw [proj_neg_of_norm_eq h0 h1 hRw] at h8
    have h9 : ‖y - R • w‖ ≤ ‖y - p‖ + ‖p - w‖ + ‖R • w - w‖ := by
      rw [show y - R • w = (y - p) + (p - w) - (R • w - w) by abel]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h10 : ‖-(R • w) - y'‖ ≤ ‖R • w - w‖ + ‖w + p'‖ + ‖y' - p'‖ := by
      rw [← norm_neg, show -(-(R • w) - y') = (R • w - w) + (w + p') + (y' - p') by abel]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith

/-- The map is onto. -/
theorem surjective_flatten : Function.Surjective (flatten h0 : Disc n h0 → AntipodalBall n) := by
  intro p
  obtain ⟨x, hx, rfl⟩ := AntipodalBall.exists_mk_eq p
  have h2 : 0 ≤ 1 - ‖x‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hx)
  have h3 : ‖(WithLp.toLp 2 (x, √(1 - ‖x‖ ^ 2)) : 𝕍 n)‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.sq_sqrt h2]
  refine ⟨.mk ℤˣ (Ellipsoid.mk n (stretch n h0) _ h3), ?_⟩
  rw [flatten_mk, flattenFun_of_nonneg h0 (z := Ellipsoid.mk n (stretch n h0) _ h3)
    (Real.sqrt_nonneg (1 - ‖x‖ ^ 2)), ← AntipodalBall.ofPoint_eq hx]
  rfl

include h1 in
/-- **The limit of the quotients of thin ellipsoids** is the flat unit ball with antipodal points of
the boundary identified: the map `±(x, ε t) ↦ x` is an approximation with the error `4 ε`. -/
theorem isApproxIsometry_flatten :
    IsApproxIsometry (4 * ε) (flatten h0 : Disc n h0 → AntipodalBall n) where
  abs_dist_sub_le q q' := by
    rw [abs_le]
    constructor <;> linarith [dist_flatten_le h0 q q', dist_le_dist_flatten h0 h1 q q']
  exists_dist_le p := by
    obtain ⟨q, rfl⟩ := surjective_flatten h0 p
    exact ⟨q, by rw [dist_self]; positivity⟩

end ThinEllipsoid
