/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.EllipseArc
import Geomlib.Manifold.Riemannian.Ellipsoid
import Geomlib.Manifold.Riemannian.FiniteQuotient
import Geomlib.Manifold.Riemannian.LocalLipschitz
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Thin ellipsoids of revolution

`Thin n h0` is the ellipsoid `{(x, ε t) : |x|² + t² = 1}` in `ℝⁿ × ℝ`, for `0 < ε`. The map `expMap`
sends `y ∈ ℝⁿ` to the point that one reaches from the pole `(0, ε)` after the length `|y|` on the
meridian in the direction `y`.

## Main statements

* `ThinEllipsoid.lipschitzWith_expMap`: `expMap` does not increase distances, for `ε ≤ 1`.
* `ThinEllipsoid.eventually_dist_le`: near a point `y₀ ≠ 0` with `|y₀|` at most a quarter of the
  meridian it decreases them at most by the factor `1 + 2 ε`.
* `ThinEllipsoid.norm_mfderiv_expMap`, `ThinEllipsoid.le_norm_stretch_fderiv`: the derivative.
-/

open Set Filter Module Bundle Manifold Metric
open scoped Manifold Topology ContDiff NNReal ENNReal

noncomputable section

namespace ThinEllipsoid

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

local notation "𝕍" n:max => WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)

variable {n : ℕ} {ε : ℝ}

instance : Fact (finrank ℝ (𝕍 n) = n + 1) :=
  ⟨by rw [(WithLp.linearEquiv 2 ℝ (𝔼 n × ℝ)).finrank_eq]; simp⟩

/-- The map `(x, t) ↦ (x, ε t)`. -/
def stretch (n : ℕ) (h0 : 0 < ε) : 𝕍 n ≃L[ℝ] 𝕍 n :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (𝔼 n) ℝ).trans
    (((ContinuousLinearEquiv.refl ℝ (𝔼 n)).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 ε h0.ne'))).trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ (𝔼 n) ℝ).symm)

theorem stretch_apply (h0 : 0 < ε) (x : 𝕍 n) :
    stretch n h0 x = WithLp.toLp 2 (x.fst, ε * x.snd) := rfl

theorem inner_stretch (h0 : 0 < ε) (x y : 𝕍 n) :
    (inner ℝ (stretch n h0 x) (stretch n h0 y) : ℝ) =
      inner ℝ x.fst y.fst + ε ^ 2 * (x.snd * y.snd) := by
  rw [stretch_apply, stretch_apply, WithLp.prod_inner_apply]
  simp
  ring

theorem norm_stretch_sq (h0 : 0 < ε) (x : 𝕍 n) :
    ‖stretch n h0 x‖ ^ 2 = ‖x.fst‖ ^ 2 + (ε * x.snd) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_stretch, real_inner_self_eq_norm_sq]
  ring

/-! ### The map from the Euclidean space -/

/-- The point of the unit sphere at the direction `y`; its distance from the pole, on the
ellipsoid, is `|y|`. -/
def point (ε : ℝ) (y : 𝔼 n) : 𝕍 n :=
  WithLp.toLp 2 ((Real.sin (Ellipse.angle ε ‖y‖) / ‖y‖) • y, Real.cos (Ellipse.angle ε ‖y‖))

theorem abs_sin_angle_div_le (h0 : 0 < ε) (h1 : ε ≤ 1) (y : 𝔼 n) :
    |Real.sin (Ellipse.angle ε ‖y‖) / ‖y‖| ≤ 1 := by
  rw [abs_div, abs_norm]
  exact div_le_one_of_le₀ (Ellipse.abs_sin_angle_le h0 h1 (norm_nonneg y)) (norm_nonneg y)

theorem norm_point (h0 : 0 < ε) (h1 : ε ≤ 1) (y : 𝔼 n) : ‖point ε y‖ = 1 := by
  have h : ‖point ε y‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, point]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [Ellipse.angle_zero h0 h1]
    · have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        div_pow]
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hy'), Real.sin_sq_add_cos_sq]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem hasStrictFDerivAt_norm {y : 𝔼 n} (hy : y ≠ 0) :
    HasStrictFDerivAt (fun z : 𝔼 n => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have h1 := (hasStrictFDerivAt_norm_sq y).sqrt (by simpa using hy)
  have h2 : (fun z : 𝔼 n => √(‖z‖ ^ 2)) = fun z => ‖z‖ := funext fun z => by simp
  rw [h2] at h1
  refine h1.congr_fderiv ?_
  ext z
  simp
  field_simp

/-- The derivative of `point ε`. -/
theorem exists_hasStrictFDerivAt_point (h0 : 0 < ε) (h1 : ε ≤ 1) {y : 𝔼 n} (hy : y ≠ 0) :
    ∃ D : 𝔼 n →L[ℝ] 𝕍 n, HasStrictFDerivAt (point ε) D y ∧
      ∀ w, ‖stretch n h0 (D w)‖ ^ 2 = (inner ℝ y w / ‖y‖) ^ 2 +
        (Real.sin (Ellipse.angle ε ‖y‖) / ‖y‖) ^ 2 * (‖w‖ ^ 2 - (inner ℝ y w / ‖y‖) ^ 2) := by
  have hr : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have h2 := hasStrictFDerivAt_norm hy
  set r := ‖y‖ with hrdef
  set φ := Ellipse.angle ε r with hφ
  set v := Ellipse.speed ε φ with hv
  have hv0 : v ≠ 0 := (Ellipse.speed_pos h0 h1 _).ne'
  have ha := Ellipse.hasStrictDerivAt_angle h0 h1 r
  rw [← hφ, ← hv] at ha
  have h3 : HasStrictDerivAt (fun s => Real.sin (Ellipse.angle ε s) / s)
      ((Real.cos φ * v⁻¹ * r - Real.sin φ * 1) / r ^ 2) r := ha.sin.div (hasStrictDerivAt_id r) hr
  have h4 : HasStrictDerivAt (fun s => Real.cos (Ellipse.angle ε s)) (-Real.sin φ * v⁻¹) r := ha.cos
  have h5 := (h3.comp_hasStrictFDerivAt y h2).smul (hasStrictFDerivAt_id y)
  have h6 := h4.comp_hasStrictFDerivAt y h2
  refine ⟨_, (WithLp.prodContinuousLinearEquiv 2 ℝ (𝔼 n) ℝ).symm.hasStrictFDerivAt.comp y
    (h5.prodMk h6), fun w => ?_⟩
  set α : ℝ := inner ℝ y w / r with hα
  have h7 : (inner ℝ y w : ℝ) = α * r := (div_mul_cancel₀ _ hr).symm
  set b' := (Real.cos φ * v⁻¹ * r - Real.sin φ * 1) / r ^ 2 with hb'
  have h8 : b' * r + Real.sin φ / r = Real.cos φ * v⁻¹ := by
    rw [hb']
    field_simp
    ring
  have h9 : v⁻¹ ^ 2 * (Real.cos φ ^ 2 + (ε * Real.sin φ) ^ 2) = 1 := by
    rw [← Ellipse.speed_sq, ← hv, ← mul_pow, inv_mul_cancel₀ hv0, one_pow]
  have h10 : ‖(b' * α) • y + (Real.sin φ / r) • w‖ ^ 2 = α ^ 2 * (Real.cos φ * v⁻¹) ^ 2 +
      (Real.sin φ / r) ^ 2 * (‖w‖ ^ 2 - α ^ 2) := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, h7, norm_smul, norm_smul, mul_pow,
      mul_pow, ← h8, ← hrdef, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, conj_trivial]
    ring
  have h11 : ∀ x : 𝔼 n × ℝ, ‖stretch n h0 (WithLp.toLp 2 x)‖ ^ 2 = ‖x.1‖ ^ 2 + (ε * x.2) ^ 2 :=
    fun x => norm_stretch_sq h0 _
  refine (h11 _).trans ?_
  have h12 : ‖(b' * α) • y + (Real.sin φ / r) • w‖ ^ 2 + (ε * (-Real.sin φ * v⁻¹ * α)) ^ 2 =
      α ^ 2 + (Real.sin φ / r) ^ 2 * (‖w‖ ^ 2 - α ^ 2) := by
    rw [h10]
    linear_combination α ^ 2 * h9
  rw [← h12]
  refine congrArg₂ (fun (a : 𝔼 n) (b : ℝ) => ‖a‖ ^ 2 + (ε * b) ^ 2) ?_ ?_
  · simp [hα, hrdef, hφ, inv_mul_eq_div, add_comm]
  · simp [hα, inv_mul_eq_div]

/-- The radial part of a vector is at most the vector. -/
theorem sq_inner_div_le {y : 𝔼 n} (hy : y ≠ 0) (w : 𝔼 n) :
    (inner ℝ y w / ‖y‖ : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [div_pow, div_le_iff₀ (by positivity), ← mul_pow, ← sq_abs]
  gcongr
  rw [mul_comm]
  exact abs_real_inner_le_norm y w

theorem contDiffAt_point (h0 : 0 < ε) (h1 : ε ≤ 1) {y : 𝔼 n} (hy : y ≠ 0) :
    ContDiffAt ℝ 1 (point ε) y := by
  have h2 : ContDiffAt ℝ 1 (fun z : 𝔼 n => ‖z‖) y := contDiffAt_norm ℝ hy
  have h3 := (Ellipse.contDiff_angle h0 h1).contDiffAt.comp y h2
  have h4 := ((h3.sin.div h2 (norm_ne_zero_iff.2 hy)).smul contDiffAt_id).prodMk h3.cos
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (𝔼 n) ℝ).symm.contDiff.contDiffAt.comp y h4

theorem continuous_point (h0 : 0 < ε) (h1 : ε ≤ 1) : Continuous (point ε : 𝔼 n → 𝕍 n) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  swap
  · exact (contDiffAt_point h0 h1 hy).continuousAt
  have h2 : ContinuousAt (fun y : 𝔼 n => (Real.sin (Ellipse.angle ε ‖y‖) / ‖y‖) • y) 0 := by
    refine squeeze_zero_norm (a := fun y : 𝔼 n => ‖y‖) (fun y => ?_) ?_ |>.trans (by simp)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg y) (abs_sin_angle_div_le h0 h1 y)
    · exact continuous_norm.tendsto' 0 0 norm_zero
  have h3 : ContinuousAt (fun y : 𝔼 n => Real.cos (Ellipse.angle ε ‖y‖)) 0 := by
    have := Ellipse.continuous_angle h0 h1
    fun_prop
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (𝔼 n) ℝ).symm.continuous.continuousAt.comp
    (h2.prodMk h3)

/-- The thin ellipsoid: the points `(x, t)` of the unit sphere, with the metric that is induced by
the map `(x, t) ↦ (x, ε t)`. -/
abbrev Thin (n : ℕ) (h0 : 0 < ε) : Type := Ellipsoid n (stretch n h0)

/-- The map from the Euclidean space to the ellipsoid. -/
def expMap (h0 : 0 < ε) (h1 : ε ≤ 1) (y : 𝔼 n) : Thin n h0 :=
  .mk n _ (point ε y) (norm_point h0 h1 y)

@[simp] theorem coe_expMap (h0 : 0 < ε) (h1 : ε ≤ 1) (y : 𝔼 n) :
    (expMap h0 h1 y).coe = point ε y := rfl

theorem continuous_expMap (h0 : 0 < ε) (h1 : ε ≤ 1) :
    Continuous (expMap h0 h1 : 𝔼 n → Thin n h0) :=
  continuous_induced_rng.2 (continuous_point h0 h1)

theorem contMDiffAt_expMap (h0 : 0 < ε) (h1 : ε ≤ 1) {y : 𝔼 n} (hy : y ≠ 0) :
    ContMDiffAt 𝓘(ℝ, 𝔼 n) (𝓡 n) 1 (expMap h0 h1 : 𝔼 n → Thin n h0) y :=
  ContMDiffAt.codRestrict_sphere (V := 𝕍 n)
    (f := fun y : 𝔼 n => (expMap h0 h1 y : sphere (0 : 𝕍 n) 1))
    (contDiffAt_point h0 h1 hy).contMDiffAt

/-- The derivative of the map `expMap`, for the metric of the ellipsoid. -/
theorem norm_mfderiv_expMap (h0 : 0 < ε) (h1 : ε ≤ 1) {y : 𝔼 n} (hy : y ≠ 0) (w : 𝔼 n) :
    ‖mfderiv 𝓘(ℝ, 𝔼 n) (𝓡 n) (expMap h0 h1 : 𝔼 n → Thin n h0) y w‖ =
      ‖stretch n h0 (fderiv ℝ (point ε) y w)‖ := by
  have h2 := (contDiffAt_point h0 h1 hy).differentiableAt one_ne_zero
  have h3 : HasMFDerivAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝕍 n) (fun y : 𝔼 n => (expMap h0 h1 y).coe) y
      ((expMap h0 h1 y).dcoe.comp (mfderiv 𝓘(ℝ, 𝔼 n) (𝓡 n) (expMap h0 h1) y)) :=
    ((Ellipsoid.contMDiff_coe (expMap h0 h1 y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      ((contMDiffAt_expMap h0 h1 hy).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h4 : (expMap h0 h1 y).dcoe (mfderiv 𝓘(ℝ, 𝔼 n) (𝓡 n) (expMap h0 h1) y w) =
      fderiv ℝ (point ε) y w :=
    congrArg (fun L : 𝔼 n →L[ℝ] 𝕍 n => L w) (hasMFDerivAt_unique h3 h2.hasFDerivAt.hasMFDerivAt)
  rw [Ellipsoid.norm_eq, h4]

/-- The derivative of `point ε` does not increase the norms of the ellipsoid. -/
theorem norm_stretch_fderiv_le (h0 : 0 < ε) (h1 : ε ≤ 1) {y : 𝔼 n} (hy : y ≠ 0) (w : 𝔼 n) :
    ‖stretch n h0 (fderiv ℝ (point ε) y w)‖ ≤ ‖w‖ := by
  obtain ⟨D, hD, h2⟩ := exists_hasStrictFDerivAt_point h0 h1 hy
  rw [hD.hasFDerivAt.fderiv]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h3 : (Real.sin (Ellipse.angle ε ‖y‖) / ‖y‖) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_sin_angle_div_le h0 h1 y)
  have h4 := sq_inner_div_le hy w
  rw [h2]
  nlinarith

/-- Up to the factor `1 + ε` it does not decrease them, up to the equator. -/
theorem le_norm_stretch_fderiv (h0 : 0 < ε) (h1 : ε ≤ 1) {y : 𝔼 n} (hy : y ≠ 0)
    (hy' : ‖y‖ ≤ Ellipse.arc ε (Real.pi / 2)) (w : 𝔼 n) :
    ‖w‖ ≤ (1 + ε) * ‖stretch n h0 (fderiv ℝ (point ε) y w)‖ := by
  obtain ⟨D, hD, h2⟩ := exists_hasStrictFDerivAt_point h0 h1 hy
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [hD.hasFDerivAt.fderiv]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have h3 : 1 ≤ (1 + ε) * (Real.sin (Ellipse.angle ε ‖y‖) / ‖y‖) := by
    rw [← mul_div_assoc, one_le_div hr]
    exact Ellipse.le_sin_angle h0 h1 ⟨hr.le, hy'⟩
  have h5 : 1 ≤ (1 + ε) ^ 2 * (Real.sin (Ellipse.angle ε ‖y‖) / ‖y‖) ^ 2 := by
    rw [← mul_pow]
    exact one_le_pow₀ h3
  have h6 : 1 ≤ (1 + ε) ^ 2 := one_le_pow₀ (by linarith)
  have h4 := sq_inner_div_le hy w
  rw [mul_pow, h2]
  nlinarith [sq_nonneg (inner ℝ y w / ‖y‖ : ℝ)]

/-! ### The distances -/

variable [NeZero n]

/-- `expMap` does not increase the distance of two points if the segment between them does not
contain `0`. -/
private theorem edist_expMap_le_of_notMem (h0 : 0 < ε) (h1 : ε ≤ 1) {y z : 𝔼 n}
    (h : (0 : 𝔼 n) ∉ segment ℝ y z) :
    edist (expMap h0 h1 y : Thin n h0) (expMap h0 h1 z) ≤ edist y z := by
  set γ : ℝ → 𝔼 n := fun t => AffineMap.lineMap y z t with hγ
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 := fun t ht h2 => h (by
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, h2⟩)
  have hγd : ∀ t, HasDerivAt γ (z - y) t := fun t => by
    simpa using AffineMap.hasDerivAt_lineMap (a := y) (b := z) (x := t)
  have hγc : ContDiff ℝ 1 γ := by
    have : γ = fun t => t • (z - y) + y := funext fun t => AffineMap.lineMap_apply_module' y z t
    rw [this]
    fun_prop
  rw [IsRiemannianManifold.out (I := 𝓡 n)]
  refine (riemannianEDist_le_pathELength (γ := fun t => expMap h0 h1 (γ t)) (a := 0) (b := 1)
    (fun t ht => ((contMDiffAt_expMap h0 h1 (hne t ht)).comp t
      hγc.contMDiff.contMDiffAt).contMDiffWithinAt) (by simp [hγ]) (by simp [hγ])
        zero_le_one).trans ?_
  calc pathELength (𝓡 n) (fun t => (expMap h0 h1 (γ t) : Thin n h0)) 0 1
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, edist y z := by
        refine MeasureTheory.setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun t => (expMap h0 h1 (γ t) : Thin n h0)) t
            ((mfderiv 𝓘(ℝ, 𝔼 n) (𝓡 n) (expMap h0 h1 : 𝔼 n → Thin n h0) (γ t)).comp
              (ContinuousLinearMap.toSpanSingleton ℝ (z - y))) :=
          ((contMDiffAt_expMap h0 h1 (hne t ht)).mdifferentiableAt
            one_ne_zero).hasMFDerivAt.comp t (hγd t).hasFDerivAt.hasMFDerivAt
        have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => (expMap h0 h1 (γ t) : Thin n h0)) t 1 =
            mfderiv 𝓘(ℝ, 𝔼 n) (𝓡 n) (expMap h0 h1 : 𝔼 n → Thin n h0) (γ t) (z - y) := by
          refine (congrArg (fun L : ℝ →L[ℝ] 𝔼 n => L 1) h2.mfderiv).trans ?_
          exact congrArg (mfderiv 𝓘(ℝ, 𝔼 n) (𝓡 n) (expMap h0 h1 : 𝔼 n → Thin n h0) (γ t))
            (one_smul ℝ (z - y))
        rw [h3, edist_comm y, eDist_eq_eNorm_sub, ← ofReal_norm, ← ofReal_norm,
          norm_mfderiv_expMap h0 h1 (hne t ht)]
        exact ENNReal.ofReal_le_ofReal (norm_stretch_fderiv_le h0 h1 (hne t ht) _)
    _ = edist y z := by simp

private theorem edist_expMap_zero_le (h0 : 0 < ε) (h1 : ε ≤ 1) (y : 𝔼 n) :
    edist (expMap h0 h1 y : Thin n h0) (expMap h0 h1 0) ≤ edist y 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have h2 : Continuous fun t : ℝ => t • y := by fun_prop
  have h3 : Tendsto (fun t : ℝ => edist (expMap h0 h1 y : Thin n h0) (expMap h0 h1 (t • y)))
      (𝓝[>] 0) (𝓝 (edist (expMap h0 h1 y : Thin n h0) (expMap h0 h1 0))) := by
    refine tendsto_const_nhds.edist
      (((continuous_expMap h0 h1).comp h2).tendsto' 0 _ ?_ |>.mono_left
      nhdsWithin_le_nhds)
    simp
  have h4 : Tendsto (fun t : ℝ => edist y (t • y)) (𝓝[>] 0) (𝓝 (edist y 0)) :=
    tendsto_const_nhds.edist ((h2.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
  refine le_of_tendsto_of_tendsto h3 h4 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine edist_expMap_le_of_notMem h0 h1 fun h => ?_
  obtain ⟨a, b, ha, hb, hab, h5⟩ := h
  rw [smul_smul, ← add_smul] at h5
  have h6 : 0 < a + b * t := by
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      rw [hab, zero_add, one_mul]
      exact ht
    · have : 0 ≤ b * t := mul_nonneg hb (le_of_lt ht)
      linarith
  exact (smul_eq_zero.1 h5).elim h6.ne' hy

/-- **`expMap` does not increase distances.** -/
theorem lipschitzWith_expMap (h0 : 0 < ε) (h1 : ε ≤ 1) :
    LipschitzWith 1 (expMap h0 h1 : 𝔼 n → Thin n h0) := by
  intro y z
  rw [ENNReal.coe_one, one_mul]
  by_cases h : (0 : 𝔼 n) ∈ segment ℝ y z
  swap
  · exact edist_expMap_le_of_notMem h0 h1 h
  calc edist (expMap h0 h1 y : Thin n h0) (expMap h0 h1 z)
      ≤ edist (expMap h0 h1 y : Thin n h0) (expMap h0 h1 0) +
          edist (expMap h0 h1 0 : Thin n h0) (expMap h0 h1 z) := edist_triangle _ _ _
    _ ≤ edist y 0 + edist z 0 := by
        gcongr
        · exact edist_expMap_zero_le h0 h1 y
        · rw [edist_comm]
          exact edist_expMap_zero_le h0 h1 z
    _ = edist y z := by
        rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
          dist_comm z 0, dist_add_dist_of_mem_segment h]

omit [NeZero n] in
theorem toFun_expMap (h0 : 0 < ε) (h1 : ε ≤ 1) (y : 𝔼 n) :
    (expMap h0 h1 y : Thin n h0).toFun = stretch n h0 (point ε y) := rfl

/-- **Up to the factor `1 + 2 ε`, `expMap` does not decrease small distances**, up to the
equator. -/
theorem eventually_dist_le (h0 : 0 < ε) (h1 : ε ≤ 1) {y₀ : 𝔼 n} (hy : y₀ ≠ 0)
    (hy' : ‖y₀‖ ≤ Ellipse.arc ε (Real.pi / 2)) :
    ∀ᶠ p in 𝓝 y₀ ×ˢ 𝓝 y₀, dist p.1 p.2 ≤
      (1 + 2 * ε) * dist (expMap h0 h1 p.1 : Thin n h0) (expMap h0 h1 p.2) := by
  have h2 := (stretch n h0).hasStrictFDerivAt.comp y₀
    ((contDiffAt_point h0 h1 hy).hasStrictFDerivAt_fderiv one_ne_zero)
  have hc : 0 < ε / ((1 + 2 * ε) * (1 + ε)) := by positivity
  have h3 := h2.isLittleO.bound hc
  rw [nhds_prod_eq] at h3
  filter_upwards [h3] with ⟨a, b⟩ h4
  have h5 := le_norm_stretch_fderiv h0 h1 hy hy' (a - b)
  have h6 : ‖stretch n h0 (point ε a) - stretch n h0 (point ε b)‖ ≤
      dist (expMap h0 h1 a : Thin n h0) (expMap h0 h1 b) := by
    rw [← dist_eq_norm, ← toFun_expMap h0 h1, ← toFun_expMap h0 h1]
    simpa using Ellipsoid.lipschitzWith_toFun.dist_le_mul (expMap h0 h1 a : Thin n h0)
      (expMap h0 h1 b)
  set d := dist (expMap h0 h1 a : Thin n h0) (expMap h0 h1 b)
  set D := stretch n h0 (fderiv ℝ (point ε) y₀ (a - b)) with hD
  have h7 : ‖stretch n h0 (point ε a) - stretch n h0 (point ε b) - D‖ ≤
      ε / ((1 + 2 * ε) * (1 + ε)) * ‖a - b‖ := h4
  have h8 : ‖D‖ ≤ d + ε / ((1 + 2 * ε) * (1 + ε)) * ‖a - b‖ := by
    have := norm_sub_norm_le D (stretch n h0 (point ε a) - stretch n h0 (point ε b))
    rw [norm_sub_rev D] at this
    linarith
  rw [dist_eq_norm]
  have h9 : (1 + 2 * ε) * ((1 + ε) * (ε / ((1 + 2 * ε) * (1 + ε)) * ‖a - b‖)) = ε * ‖a - b‖ := by
    field_simp
  have h10 : (1 + 2 * ε) * ‖a - b‖ ≤ (1 + 2 * ε) * ((1 + ε) * d) + ε * ‖a - b‖ := by
    rw [← h9, ← mul_add, ← mul_add]
    gcongr
    exact h5.trans (by gcongr)
  have h11 : (1 + ε) * ‖a - b‖ ≤ (1 + ε) * ((1 + 2 * ε) * d) := by linarith
  exact le_of_mul_le_mul_left h11 (by linarith)

end ThinEllipsoid
