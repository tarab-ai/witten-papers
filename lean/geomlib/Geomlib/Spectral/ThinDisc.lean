/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.ThinEllipsoid
import Geomlib.Spectral.RadialBall

/-!
# The quotient of a thin ellipsoid by the antipodal map

`Disc n h0` is the thin ellipsoid of revolution modulo `x ↦ -x`. For `ε → 0` it is near a round ball
in `ℝⁿ`: `proj`, the exponential map at the pole, maps the closed ball of radius `radius ε` onto it.

## Main statements

* `ThinEllipsoid.surjOn_proj`, `ThinEllipsoid.injOn_proj`, `ThinEllipsoid.lipschitzWith_proj`.
* `ThinEllipsoid.vol_le_map_proj`, `ThinEllipsoid.map_proj_le`: the volume lies between the image of
  the volume of the ball and `(1 + 2 ε)ⁿ` times it.
* `ThinEllipsoid.dist_proj_eq`: the distance from `proj y` to the pole depends only on `|y|`.
* `ThinEllipsoid.lipschitzWith_foldMap`, `ThinEllipsoid.foldMap_proj`: the function `|y₀|` on the
  ball is a Lipschitz function on the quotient, with the constant `1 + 2 ε`.
-/

open Set Filter Module Metric MeasureTheory MetricMeasure
open scoped Manifold Topology NNReal ENNReal

noncomputable section

namespace ThinEllipsoid

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

local notation "𝕍" n:max => WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)

variable {n : ℕ} {ε : ℝ}

/-- The quotient of the thin ellipsoid by the antipodal map. -/
abbrev Disc (n : ℕ) (h0 : 0 < ε) : Type := MetricQuotient ℤˣ (Thin n h0)

/-- The map from the Euclidean space to the quotient. -/
def proj (h0 : 0 < ε) (h1 : ε ≤ 1) (y : 𝔼 n) : Disc n h0 := .mk ℤˣ (expMap h0 h1 y)

/-- The distance from the pole to the equator. -/
def radius (ε : ℝ) : ℝ := Ellipse.arc ε (Real.pi / 2)

theorem radius_pos (h0 : 0 < ε) (h1 : ε ≤ 1) : 0 < radius ε :=
  Ellipse.arc_pos h0 h1 (by positivity)

/-! ### The inverse map -/

/-- The inverse of `point ε`, away from the poles. -/
def logMap (ε : ℝ) (z : 𝕍 n) : 𝔼 n := (Ellipse.arc ε (Real.arccos z.snd) / ‖z.fst‖) • z.fst

theorem norm_fst_eq {z : 𝕍 n} (hz : ‖z‖ = 1) : ‖z.fst‖ = Real.sin (Real.arccos z.snd) := by
  have h := WithLp.prod_norm_sq_eq_of_L2 z
  rw [hz, Real.norm_eq_abs, sq_abs] at h
  rw [Real.sin_arccos, eq_comm, Real.sqrt_eq_iff_eq_sq (by nlinarith [sq_nonneg ‖z.fst‖])
    (norm_nonneg _)]
  linarith

theorem abs_snd_le {z : 𝕍 n} (hz : ‖z‖ = 1) : |z.snd| ≤ 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 z
  rw [hz, Real.norm_eq_abs, sq_abs] at h
  exact (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg ‖z.fst‖])

theorem norm_logMap (h0 : 0 < ε) (h1 : ε ≤ 1) {z : 𝕍 n} (hx : z.fst ≠ 0) :
    ‖logMap ε z‖ = Ellipse.arc ε (Real.arccos z.snd) := by
  have h2 : 0 ≤ Ellipse.arc ε (Real.arccos z.snd) := by
    simpa using (Ellipse.strictMono_arc h0 h1).monotone (Real.arccos_nonneg z.snd)
  rw [logMap, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx),
    Real.norm_of_nonneg h2]

theorem point_logMap (h0 : 0 < ε) (h1 : ε ≤ 1) {z : 𝕍 n} (hz : ‖z‖ = 1) (hx : z.fst ≠ 0) :
    point ε (logMap ε z) = z := by
  have h2 := abs_le.1 (abs_snd_le hz)
  have h3 : ‖z.fst‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h4 : Ellipse.arc ε (Real.arccos z.snd) ≠ 0 := by
    intro h5
    have h6 : Real.arccos z.snd = 0 := by
      rw [← Ellipse.angle_arc h0 h1 (Real.arccos z.snd), h5, Ellipse.angle_zero h0 h1]
    rw [norm_fst_eq hz, h6, Real.sin_zero] at h3
    exact h3 rfl
  rw [point, norm_logMap h0 h1 hx, Ellipse.angle_arc h0 h1, Real.cos_arccos h2.1 h2.2,
    ← norm_fst_eq hz, logMap, smul_smul]
  rw [show ‖z.fst‖ / Ellipse.arc ε (Real.arccos z.snd) *
    (Ellipse.arc ε (Real.arccos z.snd) / ‖z.fst‖) = 1 by field_simp, one_smul]
  rfl

theorem cos_angle_nonneg (h0 : 0 < ε) (h1 : ε ≤ 1) {y : 𝔼 n} (hy : ‖y‖ ≤ radius ε) :
    0 ≤ Real.cos (Ellipse.angle ε ‖y‖) := by
  have h2 := Ellipse.angle_mem_Icc h0 h1 ⟨norm_nonneg y, hy⟩
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [h2.1, Real.pi_pos], h2.2⟩

theorem cos_angle_pos (h0 : 0 < ε) (h1 : ε ≤ 1) {y : 𝔼 n} (hy : ‖y‖ < radius ε) :
    0 < Real.cos (Ellipse.angle ε ‖y‖) := by
  have h2 := (Ellipse.angle_mem_Icc h0 h1 ⟨norm_nonneg y, hy.le⟩).1
  have h3 := Ellipse.strictMono_angle h0 h1 hy
  rw [radius, Ellipse.angle_arc h0 h1] at h3
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h3⟩

/-- `logMap` is the inverse of `point`, up to the equator. -/
theorem logMap_point (h0 : 0 < ε) (h1 : ε ≤ 1) {y : 𝔼 n} (hy : ‖y‖ ≤ radius ε) :
    logMap ε (point ε y) = y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [logMap, point]
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have h2 := Ellipse.angle_mem_Icc h0 h1 ⟨hr.le, hy⟩
  have h3 : 0 < Ellipse.angle ε ‖y‖ := by
    simpa [Ellipse.angle_zero h0 h1] using Ellipse.strictMono_angle h0 h1 hr
  have h4 : 0 < Real.sin (Ellipse.angle ε ‖y‖) :=
    Real.sin_pos_of_pos_of_lt_pi h3 (by linarith [h2.2, Real.pi_pos])
  simp only [logMap, point, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, norm_div, norm_norm]
  rw [Real.arccos_cos h2.1 (by linarith [h2.2, Real.pi_pos]), Ellipse.arc_angle h0 h1,
    div_mul_cancel₀ _ hr.ne', Real.norm_of_nonneg h4.le, smul_smul,
    show ‖y‖ / Real.sin (Ellipse.angle ε ‖y‖) * (Real.sin (Ellipse.angle ε ‖y‖) / ‖y‖) = 1 by
      field_simp, one_smul]

/-! ### The projection -/

variable (h0 : 0 < ε) (h1 : ε ≤ 1)

theorem surjOn_proj : SurjOn (proj h0 h1 : 𝔼 n → Disc n h0) (closedBall 0 (radius ε)) univ := by
  intro q _
  obtain ⟨z, hz0, rfl⟩ : ∃ z : Thin n h0, 0 ≤ z.coe.snd ∧ MetricQuotient.mk ℤˣ z = q := by
    obtain ⟨z, rfl⟩ := MetricQuotient.mk_surjective q
    rcases le_total 0 z.coe.snd with h | h
    · exact ⟨z, h, rfl⟩
    · refine ⟨(-1 : ℤˣ) • z, ?_, MetricQuotient.mk_smul _ _⟩
      simpa using h
  have hz := z.norm_coe
  by_cases hx : z.coe.fst = 0
  · refine ⟨0, mem_closedBall_self (radius_pos h0 h1).le, congrArg _ (Ellipsoid.ext ?_)⟩
    have h2 := WithLp.prod_norm_sq_eq_of_L2 z.coe
    rw [hz, hx, norm_zero, Real.norm_eq_abs, sq_abs] at h2
    have h3 : z.coe.snd = 1 := by nlinarith
    rw [coe_expMap]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · exact (smul_zero _).trans hx.symm
    · refine Eq.trans ?_ h3.symm
      simp [point, Ellipse.angle_zero h0 h1]
  · refine ⟨logMap ε z.coe, ?_, congrArg _
      (Ellipsoid.ext (x := expMap h0 h1 (logMap ε z.coe)) (point_logMap h0 h1 hz hx))⟩
    rw [mem_closedBall_zero_iff, norm_logMap h0 h1 hx]
    exact (Ellipse.strictMono_arc h0 h1).monotone (Real.arccos_le_pi_div_two.2 hz0)

theorem injOn_proj : InjOn (proj h0 h1 : 𝔼 n → Disc n h0) (ball 0 (radius ε)) := by
  intro y hy y' hy' h
  rw [mem_ball_zero_iff] at hy hy'
  obtain ⟨g, hg⟩ := MetricQuotient.mk_eq_mk.1 h
  have h2 : (g : ℤ) • point ε y' = point ε y := by
    rw [← coe_expMap h0 h1, ← coe_expMap h0 h1, ← hg, Ellipsoid.coe_smul]
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [Units.val_one, one_smul] at h2
    rw [← logMap_point h0 h1 hy.le, ← h2, logMap_point h0 h1 hy'.le]
  · exfalso
    have h3 := congrArg WithLp.snd h2
    have h4 := cos_angle_pos h0 h1 hy
    have h5 := cos_angle_pos h0 h1 hy'
    simp [point] at h3
    linarith

variable [NeZero n]

theorem lipschitzWith_proj : LipschitzWith 1 (proj h0 h1 : 𝔼 n → Disc n h0) := by
  have h := (MetricQuotient.lipschitzWith_mk ℤˣ (Thin n h0)).comp (lipschitzWith_expMap h0 h1)
  rwa [one_mul] at h

/-- The factor `1 + 2 ε`. -/
def factor (ε : ℝ) : ℝ≥0 := (1 + 2 * ε).toNNReal

omit [NeZero n] in
include h0 in
theorem coe_factor : (factor ε : ℝ) = 1 + 2 * ε := Real.coe_toNNReal _ (by positivity)

include h0 in
theorem factor_ne_zero : factor ε ≠ 0 := fun h => by
  have := congrArg NNReal.toReal h
  rw [coe_factor h0] at this
  have h2 : (0 : ℝ) < 1 + 2 * ε := by positivity
  exact h2.ne' this

/-- The projection does not decrease small distances, up to the factor `1 + 2 ε`. -/
theorem exists_nhds_edist_le {y₀ : 𝔼 n} (hy : y₀ ≠ 0) (hy' : ‖y₀‖ ≤ radius ε) :
    ∃ U ∈ 𝓝 y₀, ∀ a ∈ U, ∀ b ∈ U,
      edist a b ≤ factor ε * edist (proj h0 h1 a : Disc n h0) (proj h0 h1 b) := by
  obtain ⟨r, hr, h2⟩ := MetricQuotient.exists_isometry_ball (G := ℤˣ)
    (x := (expMap h0 h1 y₀ : Thin n h0)) fun g hg => Ellipsoid.smul_ne hg _
  obtain ⟨U, hU, h3⟩ := (eventually_prod_self_iff (r := fun a b => dist a b ≤
    (1 + 2 * ε) * dist (expMap h0 h1 a : Thin n h0) (expMap h0 h1 b))).1
      (eventually_dist_le h0 h1 hy hy')
  refine ⟨U ∩ expMap h0 h1 ⁻¹' ball (expMap h0 h1 y₀) r, inter_mem hU
    ((continuous_expMap h0 h1).continuousAt (ball_mem_nhds _ hr)), fun a ha b hb => ?_⟩
  have h4 := h3 a ha.1 b hb.1
  rw [← h2 _ ha.2 _ hb.2] at h4
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    coe_factor h0]
  exact ENNReal.ofReal_le_ofReal h4

/-- **The distance from the pole** depends only on `|y|`. -/
theorem dist_proj_eq {y y' : 𝔼 n} (h : ‖y‖ = ‖y'‖) :
    dist (proj h0 h1 y : Disc n h0) (proj h0 h1 0) = dist (proj h0 h1 y') (proj h0 h1 0) := by
  -- a reflection
  set R := (ℝ ∙ (y - y'))ᗮ.reflection
  have hR : R y = y' := Submodule.reflection_sub h
  set T : 𝕍 n ≃ₗᵢ[ℝ] 𝕍 n := LinearIsometryEquiv.withLpProdCongr 2 R (LinearIsometryEquiv.refl ℝ ℝ)
  have hT : ∀ x, T x = WithLp.toLp 2 (R x.fst, x.snd) := fun x => rfl
  have h2 : ∀ x y, (inner ℝ (stretch n h0 (T x)) (stretch n h0 (T y)) : ℝ) =
      inner ℝ (stretch n h0 x) (stretch n h0 y) := fun x y => by
    rw [inner_stretch, inner_stretch, hT, hT]
    simp
  have h3 : (expMap h0 h1 y : Thin n h0).map T = expMap h0 h1 y' := by
    refine Ellipsoid.ext ?_
    rw [Ellipsoid.coe_map, coe_expMap, coe_expMap, hT, point, point, ← h, ← hR]
    simp
  have h4 : ∀ g : ℤˣ, (g • expMap h0 h1 0 : Thin n h0).map T = g • expMap h0 h1 0 := fun g => by
    refine Ellipsoid.ext ?_
    rw [Ellipsoid.coe_map, Ellipsoid.coe_smul, coe_expMap, map_zsmul, hT, point]
    simp
  refine iInf_congr fun g => ?_
  have h5 := (Ellipsoid.isometry_map (n := n) T h2).dist_eq (expMap h0 h1 y) (g • expMap h0 h1 0)
  rw [h3, h4 g] at h5
  exact h5.symm

/-! ### The volume -/

theorem vol_le_map_proj : vol n (Disc n h0) ≤
    (volume.restrict (closedBall 0 (radius ε))).map (proj h0 h1) :=
  vol_le_map_of_surjOn (lipschitzWith_proj h0 h1) (surjOn_proj h0 h1)

include h1 in
theorem isFiniteMeasure_vol : IsFiniteMeasure (vol n (Disc n h0)) :=
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : 𝔼 n) (radius ε))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have := Measure.isFiniteMeasure_map (volume.restrict (closedBall (0 : 𝔼 n) (radius ε)))
    (proj h0 h1)
  isFiniteMeasure_of_le _ (vol_le_map_proj h0 h1)

theorem map_proj_le : (volume.restrict (closedBall 0 (radius ε))).map (proj h0 h1) ≤
    (factor ε : ℝ≥0∞) ^ n • vol n (Disc n h0) :=
  have := isFiniteMeasure_vol (n := n) h0 h1
  map_le_smul_vol (NeZero.pos n) (lipschitzWith_proj h0 h1).continuous (injOn_proj h0 h1)
    (factor_ne_zero h0) fun _ hy hy0 => exists_nhds_edist_le h0 h1 hy0
      (mem_ball_zero_iff.1 hy).le

/-! ### The first coordinate as a function on the quotient -/

/-- The function on the ellipsoid that corresponds to the function `|y₀|` on the ball. -/
def foldFun (z : Thin n h0) : ℝ :=
  Ellipse.arc ε (Real.arccos |z.coe.snd|) / ‖z.coe.fst‖ * |z.coe.fst 0|

theorem foldFun_smul (g : ℤˣ) (z : Thin n h0) : foldFun h0 (g • z) = foldFun h0 z := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [foldFun]

theorem foldFun_of_nonneg {z : Thin n h0} (hz : 0 ≤ z.coe.snd) (h1 : ε ≤ 1) :
    foldFun h0 z = |logMap ε z.coe 0| := by
  have h2 : 0 ≤ Ellipse.arc ε (Real.arccos z.coe.snd) := by
    simpa using (Ellipse.strictMono_arc h0 h1).monotone (Real.arccos_nonneg z.coe.snd)
  rw [foldFun, abs_of_nonneg hz, logMap, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_div,
    abs_of_nonneg h2, abs_norm]

theorem foldFun_expMap {y : 𝔼 n} (hy : ‖y‖ ≤ radius ε) : foldFun h0 (expMap h0 h1 y) = |y 0| := by
  rw [foldFun_of_nonneg h0 _ h1, coe_expMap, logMap_point h0 h1 hy]
  exact cos_angle_nonneg h0 h1 hy

include h1 in
/-- Near a point of the closed upper half, away from the pole, for the points of the upper half. -/
private theorem eventually_abs_logMap {z₀ : Thin n h0} (h2 : 0 ≤ z₀.coe.snd)
    (hx : z₀.coe.fst ≠ 0) : ∀ᶠ z in 𝓝 z₀, |(|logMap ε z.coe 0| - |logMap ε z₀.coe 0|)| ≤
      (1 + 2 * ε) * dist z z₀ := by
  have hle : ‖logMap ε z₀.coe‖ ≤ radius ε := by
    rw [norm_logMap h0 h1 hx]
    exact (Ellipse.strictMono_arc h0 h1).monotone (Real.arccos_le_pi_div_two.2 h2)
  have hexp : ∀ {z : Thin n h0}, z.coe.fst ≠ 0 → expMap h0 h1 (logMap ε z.coe) = z := fun hz =>
    Ellipsoid.ext (x := expMap h0 h1 _) (point_logMap h0 h1 (Ellipsoid.norm_coe _) hz)
  have h0' : logMap ε z₀.coe ≠ 0 := by
    intro h
    have h3 := hexp hx
    rw [h] at h3
    refine hx ?_
    rw [← h3]
    exact smul_zero _
  obtain ⟨U, hU, h3⟩ := (eventually_prod_self_iff (r := fun a b => dist a b ≤
    (1 + 2 * ε) * dist (expMap h0 h1 a : Thin n h0) (expMap h0 h1 b))).1
      (eventually_dist_le h0 h1 h0' hle)
  have hfst : Continuous fun z : Thin n h0 => z.coe.fst :=
    (WithLp.fstL 2 ℝ (𝔼 n) ℝ).continuous.comp Ellipsoid.continuous_coe
  have hsnd : Continuous fun z : Thin n h0 => z.coe.snd :=
    (WithLp.sndL 2 ℝ (𝔼 n) ℝ).continuous.comp Ellipsoid.continuous_coe
  have hc : ContinuousAt (fun z : Thin n h0 => logMap ε z.coe) z₀ := by
    have h4 : Continuous fun z : Thin n h0 => Ellipse.arc ε (Real.arccos z.coe.snd) :=
      (Ellipse.continuous_arc ε).comp (Real.continuous_arccos.comp hsnd)
    have h5 : ContinuousAt (fun z : Thin n h0 =>
        Ellipse.arc ε (Real.arccos z.coe.snd) / ‖z.coe.fst‖) z₀ :=
      h4.continuousAt.div hfst.norm.continuousAt (norm_ne_zero_iff.2 hx)
    exact h5.smul hfst.continuousAt
  filter_upwards [hc hU, (isOpen_ne.preimage hfst).mem_nhds hx] with z hz hz1
  have h5 := h3 _ hz _ (mem_of_mem_nhds hU)
  rw [hexp hz1, hexp hx] at h5
  refine le_trans ?_ h5
  rw [dist_eq_norm]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  exact PiLp.norm_apply_le (logMap ε z.coe - logMap ε z₀.coe) 0

include h1 in
private theorem eventually_foldFun_of_nonneg {z₀ : Thin n h0} (h2 : 0 ≤ z₀.coe.snd)
    (hx : z₀.coe.fst ≠ 0) : ∀ᶠ z in 𝓝 z₀, |foldFun h0 z - foldFun h0 z₀| ≤
      (1 + 2 * ε) * dist z z₀ := by
  have hsnd : Continuous fun z : Thin n h0 => z.coe.snd :=
    (WithLp.sndL 2 ℝ (𝔼 n) ℝ).continuous.comp Ellipsoid.continuous_coe
  have h3 := eventually_abs_logMap h0 h1 h2 hx
  rcases h2.eq_or_lt with h4 | h4
  swap
  · filter_upwards [h3, (isOpen_lt continuous_const hsnd).mem_nhds
      (show z₀ ∈ {z : Thin n h0 | 0 < z.coe.snd} from h4)] with z hz hz1
    rwa [foldFun_of_nonneg h0 (le_of_lt hz1) h1, foldFun_of_nonneg h0 h2 h1]
  · have h5 : 0 ≤ ((-1 : ℤˣ) • z₀).coe.snd := by simp [← h4]
    have h6 : ((-1 : ℤˣ) • z₀).coe.fst ≠ 0 := by simpa using hx
    have h7 : ContinuousAt (fun z : Thin n h0 => (-1 : ℤˣ) • z) z₀ :=
      (isometry_smul (Thin n h0) (-1 : ℤˣ)).continuous.continuousAt
    filter_upwards [h3, h7 (eventually_abs_logMap h0 h1 h5 h6)] with z hz hz1
    rcases le_total 0 z.coe.snd with h8 | h8
    · rwa [foldFun_of_nonneg h0 h8 h1, foldFun_of_nonneg h0 h2 h1]
    · have h9 : 0 ≤ ((-1 : ℤˣ) • z).coe.snd := by simpa using h8
      rw [← foldFun_smul h0 (-1) z, ← foldFun_smul h0 (-1) z₀, foldFun_of_nonneg h0 h9 h1,
        foldFun_of_nonneg h0 h5 h1, ← dist_smul (-1 : ℤˣ) z z₀]
      exact hz1

include h1 in
/-- The function `foldFun` is Lipschitz with the constant `1 + 2 ε`. -/
theorem lipschitzWith_foldFun : LipschitzWith (factor ε) (foldFun h0 : Thin n h0 → ℝ) := by
  refine lipschitzWith_of_forall_eventually_edist_le (𝓡 n) (factor_ne_zero h0) fun z₀ => ?_
  suffices ∀ᶠ z in 𝓝 z₀, |foldFun h0 z - foldFun h0 z₀| ≤ (1 + 2 * ε) * dist z z₀ by
    filter_upwards [this] with z hz
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      coe_factor h0, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal hz
  by_cases hx : z₀.coe.fst = 0
  · -- a pole
    refine .of_forall fun z => ?_
    have h2 : foldFun h0 z₀ = 0 := by simp [foldFun, hx]
    have hz := z.norm_coe
    have h3 := abs_snd_le hz
    have h4 : ‖z.coe.fst‖ = Real.sin (Real.arccos |z.coe.snd|) := by
      rw [norm_fst_eq hz, Real.sin_arccos, Real.sin_arccos, sq_abs]
    have h5 : Real.arccos |z.coe.snd| ∈ Icc 0 (Real.pi / 2) :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 (abs_nonneg _)⟩
    have h6 : 0 ≤ Ellipse.arc ε (Real.arccos |z.coe.snd|) := by
      simpa using (Ellipse.strictMono_arc h0 h1).monotone h5.1
    have h7 : |foldFun h0 z| ≤ Ellipse.arc ε (Real.arccos |z.coe.snd|) := by
      rw [foldFun, abs_mul, abs_div, abs_of_nonneg h6, abs_norm, abs_abs]
      have h8 : |z.coe.fst 0| ≤ ‖z.coe.fst‖ := PiLp.norm_apply_le z.coe.fst 0
      rw [div_mul_eq_mul_div]
      exact div_le_of_le_mul₀ (norm_nonneg _) h6 (mul_le_mul_of_nonneg_left h8 h6)
    have h9 : ‖z.coe.fst‖ ≤ dist z z₀ := by
      have h10 := Ellipsoid.lipschitzWith_toFun.dist_le_mul z z₀
      rw [NNReal.coe_one, one_mul, dist_eq_norm] at h10
      refine le_trans ?_ h10
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [WithLp.prod_norm_sq_eq_of_L2 (z.toFun - z₀.toFun)]
      have h11 : (z.toFun - z₀.toFun).fst = z.coe.fst := by
        change z.coe.fst - z₀.coe.fst = z.coe.fst
        rw [hx, sub_zero]
      rw [h11]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [h2, sub_zero]
    calc |foldFun h0 z| ≤ (1 + ε) * ‖z.coe.fst‖ := h7.trans (h4 ▸ Ellipse.arc_le h0 h5)
      _ ≤ (1 + 2 * ε) * dist z z₀ := by gcongr; linarith
  rcases le_total 0 z₀.coe.snd with h2 | h2
  · exact eventually_foldFun_of_nonneg h0 h1 h2 hx
  · have h5 : 0 ≤ ((-1 : ℤˣ) • z₀).coe.snd := by simpa using h2
    have h6 : ((-1 : ℤˣ) • z₀).coe.fst ≠ 0 := by simpa using hx
    have h7 : ContinuousAt (fun z : Thin n h0 => (-1 : ℤˣ) • z) z₀ :=
      (isometry_smul (Thin n h0) (-1 : ℤˣ)).continuous.continuousAt
    filter_upwards [h7 (eventually_foldFun_of_nonneg h0 h1 h5 h6)] with z hz
    have h8 : |foldFun h0 ((-1 : ℤˣ) • z) - foldFun h0 ((-1 : ℤˣ) • z₀)| ≤
      (1 + 2 * ε) * dist ((-1 : ℤˣ) • z) ((-1 : ℤˣ) • z₀) := hz
    rwa [foldFun_smul, foldFun_smul, dist_smul] at h8

/-- The function on the quotient that corresponds to the function `|y₀|` on the ball. -/
def foldMap : Disc n h0 → ℝ :=
  Quotient.lift (foldFun h0) fun a b h => by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 h
    exact foldFun_smul h0 g b

theorem foldMap_mk (z : Thin n h0) : foldMap h0 (.mk ℤˣ z) = foldFun h0 z := rfl

theorem foldMap_proj {y : 𝔼 n} (hy : ‖y‖ ≤ radius ε) : foldMap h0 (proj h0 h1 y) = |y 0| :=
  foldFun_expMap h0 h1 hy

include h1 in
theorem lipschitzWith_foldMap : LipschitzWith (factor ε) (foldMap h0 : Disc n h0 → ℝ) :=
  MetricQuotient.lipschitzWith_lift (lipschitzWith_foldFun h0 h1) (foldMap_mk h0)

end ThinEllipsoid
