/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.MeasureTheory.MomentsOnInterval
import Geomlib.Manifold.Riemannian.HopfRinow
import Geomlib.Spectral.Smooth
import Geomlib.Spectral.SphereFreeQuotient

/-!
# Functions with `Hess f = - f g`, and the volume of the sphere

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

On the unit sphere the functions `f(x) = ⟪x, e⟫` with `|e| = 1` have `Hess f = - f g` and
`f² + |∇f|² = 1`. A closed manifold of dimension `n ≥ 1` with such a function, and with distances
at most `π`, has the volume of the sphere. (By the theorem of Obata it is isometric to the sphere;
this is not used and not proved here.)

The proof: `f = cos d(p, ·)` for a point `p`. By Green's formula the moments `μⱼ = ∫ fʲ` have
`(j + 1 + n) μ_{j+2} = (j + 1) μⱼ`, `μ₁ = 0`, so they are those of the sphere up to a factor, and
then the volumes of the balls round `p` are those of the sphere up to the same factor. For small
radii the quotient tends to `1`.

## Main definitions

* `IsSphereFunction n f`: `Hess f = - f g` and `f² + |∇f|² = 1`.

## Main statements

* `IsSphereFunction.exists_eq_cos_dist`: `f = cos d(p, ·)`.
* `IsSphereFunction.integral_pow_add_two`: the recursion of the moments.
* `IsSphereFunction.vol_eq`: two closed manifolds with such functions and with distances at most `π`
  have the same volume.
* `IsSphereFunction.vol_real_univ`: this volume is that of the unit sphere.
-/

open Set Filter Metric Module Bundle Manifold MeasureTheory MetricMeasure CovariantDerivative
open scoped Topology Manifold ContDiff

noncomputable section

section

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] {f : M → ℝ}

variable (n) in
/-- **A function like `⟪x, e⟫` on the unit sphere**: `Hess f = - f g` and `f² + |∇f|² = 1`. -/
structure IsSphereFunction (f : M → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f
  hess : ∀ (x : M) (u v : TangentSpace (𝓡 n) x), hessAt (𝓡 n) f x u v = -f x * inner ℝ u v
  sq_add_sq : ∀ x : M, f x ^ 2 + ‖gradAt (𝓡 n) f x‖ ^ 2 = 1

namespace IsSphereFunction

/-- The values lie in `[-1, 1]`. -/
theorem mem_Icc (hf : IsSphereFunction n f) (x : M) : f x ∈ Icc (-1 : ℝ) 1 := by
  have h1 := hf.sq_add_sq x
  have h2 := sq_nonneg (‖gradAt (𝓡 n) f x‖)
  constructor <;> nlinarith

/-- The function is an eigenfunction: `Δf = - n f`. -/
theorem laplaceAt_eq (hf : IsSphereFunction n f) (x : M) : laplaceAt (𝓡 n) f x = -(n * f x) := by
  have h4 : finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
  simp [laplaceAt, hf.hess, h4]

/-- Along a geodesic from a critical point `p` the function is `f(p) cos t`. -/
theorem apply_exp (hf : IsSphereFunction n f) {p : M} (hp : gradAt (𝓡 n) f p = 0)
    {e : TangentSpace (𝓡 n) p → M} (he : IsExpAt (𝓡 n) p e) {v : TangentSpace (𝓡 n) p}
    (hv : ‖v‖ = 1) (t : ℝ) : f (e (t • v)) = f p * Real.cos t := by
  set γ : ℝ → M := fun t => e (t • v) with hγ
  have hg : IsGeodesic (𝓡 n) γ := he.isGeodesic v
  have hs : ∀ t, ‖velocity (𝓡 n) γ t‖ = 1 := fun t => (he.norm_velocity v t).trans hv
  let h (t : ℝ) : ℝ := inner ℝ (velocity (𝓡 n) γ t) (gradAt (𝓡 n) f (γ t))
  have h1 : ∀ t, HasDerivAt (fun t => f (γ t)) (h t) t := fun t => by
    refine (hasDerivAt_comp_velocity (mdiffAt_function (hf.contMDiff (γ t)))
      (hg.1.mdifferentiableAt (by simp))).congr_deriv ?_
    rw [← inner_gradAt, real_inner_comm]
  have h2 : ∀ t, HasDerivAt h (-f (γ t)) t := fun t => by
    refine ((hg.2 _ (hf.contMDiff.gradAt) t (mem_univ t)).hasDerivAt univ_mem).congr_deriv ?_
    rw [real_inner_comm]
    refine (hf.hess (γ t) _ _).trans ?_
    rw [real_inner_self_eq_norm_sq, hs, one_pow, mul_one]
  have h0 : γ 0 = p := by simp [hγ, he.map_zero]
  have hh0 : h 0 = 0 := by
    have h3 : gradAt (𝓡 n) f (γ 0) = 0 := by rw [h0, hp]
    simp only [h, h3, inner_zero_right]
  have hA : ∀ t, HasDerivAt (fun t => f (γ t) * Real.cos t - h t * Real.sin t) 0 t := fun t =>
    (((h1 t).mul (Real.hasDerivAt_cos t)).sub ((h2 t).mul (Real.hasDerivAt_sin t))).congr_deriv
      (by ring)
  have hB : ∀ t, HasDerivAt (fun t => f (γ t) * Real.sin t + h t * Real.cos t) 0 t := fun t =>
    (((h1 t).mul (Real.hasDerivAt_sin t)).add ((h2 t).mul (Real.hasDerivAt_cos t))).congr_deriv
      (by ring)
  have hA' := is_const_of_deriv_eq_zero (fun t => (hA t).differentiableAt) (fun t => (hA t).deriv)
    t 0
  have hB' := is_const_of_deriv_eq_zero (fun t => (hB t).differentiableAt) (fun t => (hB t).deriv)
    t 0
  simp only [hh0, h0, Real.cos_zero, Real.sin_zero] at hA' hB'
  have h5 := Real.sin_sq_add_cos_sq t
  linear_combination Real.cos t * hA' + Real.sin t * hB' - f (γ t) * h5

variable [IsRiemannianManifold (𝓡 n) M] [CompactSpace M]

/-- From a critical point `p` the function is `f(p) cos d(p, ·)`. -/
theorem eq_mul_cos_dist (hf : IsSphereFunction n f) {p : M} (hp : gradAt (𝓡 n) f p = 0) (y : M) :
    f y = f p * Real.cos (dist p y) := by
  obtain ⟨e, he⟩ := exists_isExpAt (n := n) p
  obtain ⟨w, rfl, hw⟩ := he.exists_norm_eq_dist y
  rcases eq_or_ne w 0 with rfl | h0
  · simp [he.map_zero]
  · have h1 := hf.apply_exp hp he (v := ‖w‖⁻¹ • w) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]) ‖w‖
    rwa [smul_inv_smul₀ (norm_ne_zero_iff.2 h0), hw] at h1

variable [MeasurableSpace M] [BorelSpace M]

/-- **Green's formula for the powers of `f`**: `(j + 1 + n) ∫ f^{j+2} = (j + 1) ∫ fʲ`. -/
theorem integral_pow_add_two (hf : IsSphereFunction n f) (j : ℕ) :
    (j + 1 + n) * ∫ x, f x ^ (j + 2) ∂vol n M = (j + 1) * ∫ x, f x ^ j ∂vol n M := by
  have hfin := isFiniteMeasure_vol n M
  have hi : ∀ k : ℕ, Integrable (fun x => f x ^ k) (vol n M) := fun k =>
    (integrable_const (1 : ℝ)).mono' (hf.contMDiff.continuous.pow k).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (abs_le.2 (hf.mem_Icc x)))
  have hp : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => f x ^ (j + 1) := hf.contMDiff.pow (j + 1)
  obtain ⟨K, hK⟩ := ContMDiff.exists_lipschitzWith (𝓡 n) hp
  have h1 := integral_inner_gradAt_eigenfunction hK hf.contMDiff (a := n) fun x => by
    rw [hf.laplaceAt_eq, neg_neg]
  have h2 : ∀ x, (inner ℝ (gradAt (𝓡 n) (fun x => f x ^ (j + 1)) x) (gradAt (𝓡 n) f x) : ℝ) =
      (j + 1) * f x ^ j - (j + 1) * f x ^ (j + 2) := fun x => by
    rw [inner_gradAt, mvfderiv_comp_vectorSpace (φ := fun r : ℝ => r ^ (j + 1)) (by fun_prop)
      (mdiffAt_function (hf.contMDiff x)), ← inner_gradAt, real_inner_self_eq_norm_sq,
      eq_sub_iff_add_eq'.2 (hf.sq_add_sq x)]
    simp
    ring
  simp only [h2, ← pow_succ] at h1
  rw [integral_sub ((hi j).const_mul _) ((hi (j + 2)).const_mul _), integral_const_mul,
    integral_const_mul] at h1
  linear_combination -h1

/-- The mean value of `f` is `0`. -/
theorem integral_eq_zero (hf : IsSphereFunction n f) (hn : 0 < n) : ∫ x, f x ∂vol n M = 0 := by
  have h1 := integral_laplaceAt hf.contMDiff
  simp only [hf.laplaceAt_eq, integral_neg, integral_const_mul, neg_eq_zero, mul_eq_zero,
    Nat.cast_eq_zero, hn.ne', false_or] at h1
  exact h1

/-- **The function `f` is `cos d(p, ·)`** for a point `p`. -/
theorem exists_eq_cos_dist (hf : IsSphereFunction n f) (hn : 0 < n) [Nonempty M] :
    ∃ p, ∀ y, f y = Real.cos (dist p y) := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := M))
    hf.contMDiff.continuous.continuousOn
  have h1 : gradAt (𝓡 n) f p = 0 := by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradAt, IsLocalExtr.mvfderiv_eq_zero (Or.inr (hp.isLocalMax univ_mem)),
      inner_zero_left]
    rfl
  have h2 : f p = 1 ∨ f p = -1 := by
    have h3 := hf.sq_add_sq p
    rw [h1, norm_zero] at h3
    exact sq_eq_one_iff.1 (by linarith)
  rcases h2 with h2 | h2
  · exact ⟨p, fun y => by rw [hf.eq_mul_cos_dist h1 y, h2, one_mul]⟩
  · -- otherwise `f = -1`, but its mean value is `0`
    exfalso
    have h3 : ∀ y, f y = -1 := fun y =>
      le_antisymm (h2 ▸ hp (mem_univ y)) (hf.mem_Icc y).1
    have h4 := hf.integral_eq_zero hn
    have h5 := isFiniteMeasure_vol n M
    have h6 := isOpenPosMeasure_vol n M
    simp only [h3, integral_const, smul_eq_mul, mul_neg, mul_one, neg_eq_zero] at h4
    exact (measureReal_univ_pos (μ := vol n M)).ne' h4

omit [IsRiemannianManifold (𝓡 n) M] [CompactSpace M] in
/-- The image of the volume under `f`. -/
private theorem measureReal_closedBall (hf : IsSphereFunction n f)
    (hπ : ∀ x y : M, dist x y ≤ Real.pi) {p : M} (hp : ∀ y, f y = Real.cos (dist p y)) {r : ℝ}
    (hr : r ∈ Icc 0 Real.pi) :
    (vol n M).real (closedBall p r) = ((vol n M).map f).real (Ici (Real.cos r)) := by
  rw [map_measureReal_apply hf.contMDiff.continuous.measurable measurableSet_Ici]
  congr 1
  ext y
  rw [mem_closedBall, mem_preimage, mem_Ici, hp, dist_comm,
    Real.strictAntiOn_cos.le_iff_ge hr ⟨dist_nonneg, hπ p y⟩]

end IsSphereFunction

end

section compare

variable {n : ℕ} {M N : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [MetricSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [RiemannianBundle fun x : N => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : N => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {f : M → ℝ} {g : N → ℝ}

namespace IsSphereFunction

/-- The moments of two such functions are proportional. -/
private theorem integral_pow_mul (hf : IsSphereFunction n f) (hg : IsSphereFunction n g)
    (hn : 0 < n) (j : ℕ) : (vol n N).real univ * ∫ x, f x ^ j ∂vol n M =
      (vol n M).real univ * ∫ x, g x ^ j ∂vol n N := by
  induction j using Nat.twoStepInduction with
  | zero => simp [mul_comm]
  | one => simp [hf.integral_eq_zero hn, hg.integral_eq_zero hn]
  | more j ih _ =>
    have h1 := hf.integral_pow_add_two j
    have h2 := hg.integral_pow_add_two j
    have h3 : (j + 1 + n : ℝ) ≠ 0 := by positivity
    refine mul_left_cancel₀ h3 ?_
    linear_combination (vol n N).real univ * h1 - (vol n M).real univ * h2 + (j + 1 : ℝ) * ih

/-- **Two closed manifolds with functions like `⟪x, e⟫`** and with distances at most `π` have the
same volume. -/
theorem vol_eq [Nonempty M] [Nonempty N] (hf : IsSphereFunction n f) (hg : IsSphereFunction n g)
    (hn : 0 < n) (hM : ∀ x y : M, dist x y ≤ Real.pi) (hN : ∀ x y : N, dist x y ≤ Real.pi) :
    (vol n M).real univ = (vol n N).real univ := by
  have h1 := isFiniteMeasure_vol n M
  have h2 := isFiniteMeasure_vol n N
  have hfm := hf.contMDiff.continuous.measurable
  have hgm := hg.contMDiff.continuous.measurable
  -- the images of the volumes on `[-1, 1]` are proportional
  let μ : Measure ℝ := vol n N univ • (vol n M).map f
  let ν : Measure ℝ := vol n M univ • (vol n N).map g
  have hμf : IsFiniteMeasure μ := Measure.smul_finite _ (measure_ne_top _ _)
  have hνf : IsFiniteMeasure ν := Measure.smul_finite _ (measure_ne_top _ _)
  have hμν : μ = ν := by
    refine Measure.ext_of_forall_integral_pow_eq (a := -1) (b := 1) ?_ ?_ fun j => ?_
    · exact Measure.ae_smul_measure ((ae_map_iff hfm.aemeasurable measurableSet_Icc).2
        (Eventually.of_forall hf.mem_Icc)) _
    · exact Measure.ae_smul_measure ((ae_map_iff hgm.aemeasurable measurableSet_Icc).2
        (Eventually.of_forall hg.mem_Icc)) _
    · rw [integral_smul_measure, integral_smul_measure,
        integral_map hfm.aemeasurable (by fun_prop), integral_map hgm.aemeasurable (by fun_prop)]
      exact integral_pow_mul hf hg hn j
  obtain ⟨p, hp⟩ := hf.exists_eq_cos_dist hn
  obtain ⟨q, hq⟩ := hg.exists_eq_cos_dist hn
  -- the quotients of volumes of balls are proportional, and tend to `1`
  have h3 : ∀ r ∈ Icc 0 Real.pi, (vol n N).real univ * (vol n M).real (closedBall p r) =
      (vol n M).real univ * (vol n N).real (closedBall q r) := fun r hr => by
    rw [hf.measureReal_closedBall hM hp hr, hg.measureReal_closedBall hN hq hr]
    have h4 := congrArg (fun κ : Measure ℝ => κ.real (Ici (Real.cos r))) hμν
    simpa [μ, ν, measureReal_ennreal_smul_apply, Measure.real] using h4
  have h4 := (hasDensityAt_vol n p).const_mul ((vol n N).real univ)
  have h5 := (hasDensityAt_vol n q).const_mul ((vol n M).real univ)
  have h6 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (vol n N).real univ *
      ((vol n M).real (closedBall p r) / (omega n * r ^ n)) = (vol n M).real univ *
        ((vol n N).real (closedBall q r) / (omega n * r ^ n)) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with r hr
    rw [← mul_div_assoc, h3 r ⟨hr.1.le, hr.2.le⟩, mul_div_assoc]
  have h7 := tendsto_nhds_unique (h4.congr' h6) h5
  rw [mul_one, mul_one] at h7
  exact h7.symm

end IsSphereFunction

end compare

/-! ### The unit sphere -/

namespace UnitSphere

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = n + 1)]

/-- The functions `⟪x, e⟫` on the unit sphere. -/
theorem isSphereFunction_inner {e : V} (he : ‖e‖ = 1) :
    IsSphereFunction n fun x : UnitSphere V => (inner ℝ x.1 e : ℝ) := by
  have hφ : ContDiff ℝ ∞ fun v : V => (inner ℝ v e : ℝ) := contDiff_id.inner ℝ contDiff_const
  have h1 : fderiv ℝ (fun v : V => (inner ℝ v e : ℝ)) = fun _ => innerSL ℝ e :=
    funext fun v => (((innerSL ℝ e).hasFDerivAt (x := v)).congr_of_eventuallyEq
      (.of_forall fun v => real_inner_comm _ _)).fderiv
  refine ⟨hφ.contMDiff.comp contMDiff_coe, fun x u v => ?_, fun x => ?_⟩
  · refine (hessAt_comp_coe hφ x u v).trans ?_
    rw [h1]
    simp [real_inner_comm, coe, mul_comm]
  · have h2 := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)).sum_sq_norm_inner_right
      (gradAt (𝓡 n) (fun x : UnitSphere V => (inner ℝ x.1 e : ℝ)) x)
    have h3 := sum_sq_inner_mvfderiv_coe x e (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x))
    simp only [← mvfderiv_inner_coe, ← inner_gradAt, he, one_pow] at h3
    have h4 := Finset.sum_congr (M := ℝ) rfl fun i (_ : i ∈ Finset.univ) =>
      show ‖(inner ℝ (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x) i)
        (gradAt (𝓡 n) (fun x : UnitSphere V => (inner ℝ x.1 e : ℝ)) x) : ℝ)‖ ^ 2 = _ from by
          rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    exact eq_sub_iff_add_eq'.1 (h2.symm.trans (h4.trans h3))

end UnitSphere

section volume

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] {f : M → ℝ}

/-- **A closed manifold with a function like `⟪x, e⟫`** and with distances at most `π` has the
volume of the unit sphere. -/
theorem IsSphereFunction.vol_real_univ (hf : IsSphereFunction n f) (hn : 0 < n)
    (hM : ∀ x y : M, dist x y ≤ Real.pi) : (vol n M).real univ = (n + 1) * omega (n + 1) := by
  have h1 := UnitSphere.connectedSpace (V := EuclideanSpace ℝ (Fin (n + 1))) hn
  have h2 := UnitSphere.isRiemannianManifold (V := EuclideanSpace ℝ (Fin (n + 1))) hn
  have h3 := UnitSphere.isSphereFunction_inner (n := n)
    (e := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) (by simp)
  rw [hf.vol_eq h3 hn hM fun x y => InnerProductGeometry.angle_le_pi _ _]
  exact RoundSphere.vol_univ hn

end volume

end
