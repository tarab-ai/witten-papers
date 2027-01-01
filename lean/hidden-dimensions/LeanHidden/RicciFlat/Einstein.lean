/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Geodesics
import Geomlib.Manifold.Riemannian.ConstantCurvature
import Geomlib.Manifold.Riemannian.Einstein
import Geomlib.Manifold.Riemannian.GradientMean
import Geomlib.Manifold.Riemannian.SphereComparison
import LeanHidden.RicciFlat.DefectMean
import LeanHidden.RicciFlat.EinsteinNumbers

/-!
# Proposition 7.3: the volume of Einstein 6-manifolds with `Ric = 5`

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Proposition 7.3, first sentence: a closed
6-manifold with `Ric = 5`, not of constant curvature, has at most the volume
`(1 - 1.1·10⁻⁷) vol(S⁶)`.

Let `W` be the trace-free part of the curvature tensor and `K` the maximum of `|W|`, attained at
`p`. Then `K ≥ 10 / g₆`, because the integral of `Δ|R|²` is `0`. In the variable `s = tan t` the
equation of Riccati, compared with the unit sphere, is the equation for the comparison with the
Euclidean space, so the estimate of Lemma 6.10 gives a deficit of more than `1.2·10⁻⁷` for the
volume density at the distance `arctan (0.32 / √K)` from `p`; the inequality of Bishop and Gromov
gives the volume.

Nothing is quoted.

## Main statements

* `integral_defect_le_einstein`: the lower bound for the deficit of the volume density.
* `vol_sphere_six`: `vol(S⁶) = 7 ω₇`.
* `proposition_7_3`: **Proposition 7.3**, first sentence.
* `sSup_volume_ratio_le`: the second sentence of Proposition 7.3 for every class of closed Einstein
  6-manifolds with `Ric = 5`, not of constant curvature. The paper takes the class of the nearly
  Kähler manifolds, scaled to `Ric = 5`: this is `thetaNK_le` in `LeanHidden.G2.Links`.
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure Module CurvatureAlgebra
open scoped ENNReal NNReal Topology Manifold ContDiff RealInnerProductSpace

noncomputable section

universe w

namespace RicciFlat

/-! ### The normalized measure on the directions -/

/-- The normalized measure of the unit sphere. -/
private def dirMeasure : Measure (sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin 6))).toSphere univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin 6))).toSphere

private instance : IsProbabilityMeasure dirMeasure := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 6)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin 6))).toSphere :=
    ⟨Measure.toSphere_ne_zero _⟩
  exact isProbabilityMeasureSMul

private theorem integrable_dirMeasure {f : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 → ℝ}
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin 6))).toSphere) :
    Integrable f dirMeasure := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 6)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  refine hf.smul_measure (ENNReal.inv_ne_top.2 ?_)
  rw [Ne, Measure.measure_univ_eq_zero]
  exact Measure.toSphere_ne_zero _

private theorem measurable_comp_arctan {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] {G : Ω × ℝ → ℝ} (hG : Continuous G) :
    Measurable (Function.uncurry fun (v : Ω) (u : ℝ) =>
      (1 + u ^ 2)⁻¹ * G (v, Real.arctan u)) := by
  have h1 : Continuous fun z : Ω × ℝ => (z.1, Real.arctan z.2) :=
    continuous_fst.prodMk (Real.continuous_arctan.comp continuous_snd)
  have h2 : Measurable fun z : Ω × ℝ => (1 + z.2 ^ 2)⁻¹ := by fun_prop
  exact h2.mul (hG.comp h1).measurable

variable {M : Type w} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) M]
  [IsManifold (𝓡 6) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 6) x]
  [IsContMDiffRiemannianBundle (𝓡 6) ∞ (EuclideanSpace ℝ (Fin 6))
    fun x : M => TangentSpace (𝓡 6) x]

/-! ### The trace-free part of the curvature -/

private theorem finrank_six : finrank ℝ (EuclideanSpace ℝ (Fin 6)) = 6 := finrank_euclideanSpace_fin

section curvature

variable (hRic : ∀ (x : M) (u v : TangentSpace (𝓡 6) x), ricciAt (𝓡 6) x u v = 5 * inner ℝ u v)

include hRic

private theorem ricci_six (x : M) (u v : TangentSpace (𝓡 6) x) :
    ricciAt (𝓡 6) x u v = (((6 : ℕ) : ℝ) - 1) * 1 * inner ℝ u v := by
  rw [hRic]
  norm_num

private theorem ricci_five (x : M) (u v : TangentSpace (𝓡 6) x) :
    ricciAt (𝓡 6) x u v = ((5 : ℕ) : ℝ) * 1 * inner ℝ u v := by
  rw [hRic]
  norm_num

private theorem ricci_ge (x : M) (v : TangentSpace (𝓡 6) x) :
    (((6 : ℕ) : ℝ) - 1) * ‖v‖ ^ 2 ≤ ricciAt (𝓡 6) x v v := by
  rw [hRic, real_inner_self_eq_norm_sq]
  norm_num

private theorem ricciNonneg : RicciNonneg (𝓡 6) M := fun x v => by
  rw [hRic]
  exact mul_nonneg (by norm_num) real_inner_self_nonneg

private theorem tensorInner_riemannAt (x : M) :
    tensorInner (𝓡 6) x (riemannAt (𝓡 6) x) (riemannAt (𝓡 6) x) =
      traceFreeNormSq (𝓡 6) 1 x + 60 := by
  have h := traceFreeNormSq_eq (I := 𝓡 6) (M := M) finrank_six (ricci_six hRic x)
  rw [riemannNorm, Real.sq_sqrt (tensorInner_self_nonneg _)] at h
  norm_num at h
  linarith

omit hRic in
private theorem traceFreeNormSq_nonneg (x : M) : 0 ≤ traceFreeNormSq (𝓡 6) 1 x :=
  tensorInner_self_nonneg _

/-- `-⟪ΔR, R⟫ ≤ g₆ |W|³ - 10 |W|²`. -/
private theorem neg_tensorInner_roughLaplacianAt_le (x : M) :
    -tensorInner (𝓡 6) x (roughLaplacianAt (𝓡 6) (riemannAt (𝓡 6)) x) (riemannAt (𝓡 6) x) ≤
      g₆ * √(traceFreeNormSq (𝓡 6) 1 x) ^ 3 - 10 * traceFreeNormSq (𝓡 6) 1 x := by
  let b := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 6) x)).reindex
    (finCongr (show finrank ℝ (TangentSpace (𝓡 6) x) = 6 from finrank_six))
  have h1 := tensorInner_roughLaplacianAt_riemannAt_of_einstein (I := 𝓡 6) (M := M) b finrank_six
    (ricci_six hRic)
  have h2 := (isWeylArray_weylArray b (ricci_six hRic x)).cubic_le_six
  rw [normSq_weylArray_eq] at h1 h2
  rw [h1, g₆]
  norm_num at h2 ⊢
  linarith

/-- The maximum `K` of `|W|` is at least `10 / g₆`, if it is not `0`. -/
private theorem ten_le [CompactSpace M] [IsRiemannianManifold (𝓡 6) M] [MeasurableSpace M]
    [BorelSpace M] {p : M} (hp : 0 < traceFreeNormSq (𝓡 6) 1 p)
    (hmax : ∀ x : M, traceFreeNormSq (𝓡 6) 1 x ≤ traceFreeNormSq (𝓡 6) 1 p) :
    10 ≤ g₆ * √(traceFreeNormSq (𝓡 6) 1 p) := by
  by_contra! hlt
  have hs : ContMDiff (𝓡 6) 𝓘(ℝ, ℝ) ∞ fun x : M =>
      tensorInner (𝓡 6) x (riemannAt (𝓡 6) x) (riemannAt (𝓡 6) x) :=
    contMDiffAt_tensorInner isSmoothTensor_riemannAt isSmoothTensor_riemannAt
  set f := laplaceAt (𝓡 6) fun x : M =>
    tensorInner (𝓡 6) x (riemannAt (𝓡 6) x) (riemannAt (𝓡 6) x) with hf
  have hfc : Continuous f := continuous_laplaceAt hs
  have hle : ∀ x, 2 * (10 - g₆ * √(traceFreeNormSq (𝓡 6) 1 p)) * traceFreeNormSq (𝓡 6) 1 x ≤
      f x := fun x => by
    rw [hf, laplaceAt_tensorInner isSmoothTensor_riemannAt]
    have h1 := neg_tensorInner_roughLaplacianAt_le hRic x
    have h2 : 0 ≤ tensorInner (𝓡 6) x (nablaAt (𝓡 6) (riemannAt (𝓡 6)) x)
      (nablaAt (𝓡 6) (riemannAt (𝓡 6)) x) := tensorInner_self_nonneg _
    have h3 := traceFreeNormSq_nonneg x
    have h4 : √(traceFreeNormSq (𝓡 6) 1 x) ^ 3 =
        √(traceFreeNormSq (𝓡 6) 1 x) * traceFreeNormSq (𝓡 6) 1 x := by
      rw [pow_succ', Real.sq_sqrt h3]
    have h5 : g₆ * √(traceFreeNormSq (𝓡 6) 1 x) ^ 3 ≤
        g₆ * √(traceFreeNormSq (𝓡 6) 1 p) * traceFreeNormSq (𝓡 6) 1 x := by
      rw [h4, ← mul_assoc]
      have := g₆_pos
      have := hmax x
      gcongr
    linarith
  have hf0 : 0 ≤ f := fun x => (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 hlt.le))
    (traceFreeNormSq_nonneg x)).trans (hle x)
  have hfp : f p ≠ 0 := ((mul_pos (mul_pos two_pos (sub_pos.2 hlt)) hp).trans_le (hle p)).ne'
  have := IsRiemannianManifold.secondCountableTopology (𝓡 6) M
  have := isOpenPosMeasure_vol 6 M
  have := isFiniteMeasure_vol 6 M
  have h6 := hfc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := vol 6 M)
    (HasCompactSupport.of_compactSpace f) hf0 hfp
  exact h6.ne' (integral_laplaceAt hs)

end curvature

/-! ### The mean over the directions -/

section mean

variable {p : M} {e : TangentSpace (𝓡 6) p → M}
  {ι : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] TangentSpace (𝓡 6) p}

private theorem rayMean_eq_integral (f : M → ℝ) (t : ℝ) : rayMean e ι f t =
    ∫ v, (segmentDomain e).indicator (fun w => f (e w) * jacobianAt (𝓡 6) e w) (t • ι v)
      ∂dirMeasure := rfl

private theorem arctan_mem {s : ℝ} (hs : 0 < s) : Real.arctan s ∈ Ioo 0 Real.pi :=
  ⟨Real.arctan_pos.2 hs, by linarith [Real.arctan_lt_pi_div_two s, Real.pi_pos]⟩

/-- The quotient of the volume density at the distance `r` by that of the unit sphere, extended by
`0`. -/
private def densityAt (e : TangentSpace (𝓡 6) p → M)
    (ι : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] TangentSpace (𝓡 6) p) (r : ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) : ℝ :=
  (segmentDomain e).indicator (jacobianAt (𝓡 6) e) (r • ι v) * (r / Real.sin r) ^ (6 - 1)

variable [MeasurableSpace M] [BorelSpace M]

private theorem measurable_densityAt (he : IsExpAt (𝓡 6) p e) (hc : HasCutLocus e) (r : ℝ) :
    Measurable (densityAt e ι r) := by
  have h := hc.measurable_indicator_sphere ι he (continuous_const (y := (1 : ℝ))) r
  simp only [one_mul] at h
  exact h.mul_const _

private theorem densityAt_nonneg {r : ℝ} (hr : r ∈ Ioo 0 Real.pi)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) : 0 ≤ densityAt e ι r v :=
  mul_nonneg (indicator_nonneg (fun _ _ => jacobianAt_nonneg e _) _)
    (pow_nonneg (div_pos hr.1 (Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2)).le _)

variable (hRic : ∀ (x : M) (u v : TangentSpace (𝓡 6) x), ricciAt (𝓡 6) x u v = 5 * inner ℝ u v)
  [IsRiemannianManifold (𝓡 6) M]

include hRic

private theorem densityAt_le_one (he : IsExpAt (𝓡 6) p e) (hc : HasCutLocus e) (hR : HasRiccati e)
    {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) (v : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) :
    densityAt e ι r v ≤ 1 :=
  hc.indicator_jacobianAt_mul_le_one (ricci_ge hRic) (by norm_num) he hR (by simp) hr

private theorem one_sub_rayMean_eq (he : IsExpAt (𝓡 6) p e) (hc : HasCutLocus e)
    (hR : HasRiccati e) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    1 - rayMean e ι (fun _ => 1) r * (r / Real.sin r) ^ (6 - 1) =
      ∫ v, (1 - densityAt e ι r v) ∂dirMeasure := by
  have hxi : Integrable (densityAt e ι r) dirMeasure :=
    Integrable.of_bound (C := 1) (measurable_densityAt he hc r).aestronglyMeasurable
      (.of_forall fun v => by
        rw [Real.norm_of_nonneg (densityAt_nonneg hr v)]
        exact densityAt_le_one hRic he hc hR hr v)
  rw [integral_sub (integrable_const _) hxi, integral_const, probReal_univ, one_smul,
    rayMean_eq_integral]
  simp only [one_mul, densityAt]
  rw [integral_mul_const]

variable [CompleteSpace M]

/-- The mean of `|∇R|²` over the directions with `x ≥ 1 - ζ`. -/
private theorem lintegral_nablaRiemannNorm_le (he : IsExpAt (𝓡 6) p e) (hc : HasCutLocus e)
    (hR : HasRiccati e) {r ζ q : ℝ} (hζ1 : 0 < 1 - ζ) (hq : 1 + r ^ 2 ≤ q) {u : ℝ}
    (hu : u ∈ Ioo 0 r) :
    ∫⁻ v in {v : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 | 1 - ζ ≤ densityAt e ι (Real.arctan r) v},
      ENNReal.ofReal (((1 + u ^ 2)⁻¹ * nablaRiemannNorm (𝓡 6) (e (Real.arctan u • ι v))) ^ 2)
        ∂dirMeasure ≤ ENNReal.ofReal (q ^ 3 * ((1 + u ^ 2)⁻¹ * √(rayMean e ι
          (fun x : M => nablaRiemannNorm (𝓡 6) x ^ 2) (Real.arctan u))) ^ 2 / (1 - ζ)) := by
  have hr : 0 < r := hu.1.trans hu.2
  have hu' := arctan_mem hu.1
  have hRic0 := ricciNonneg hRic
  have h2c : Continuous fun x : M => nablaRiemannNorm (𝓡 6) x ^ 2 :=
    continuous_norm_nablaRiemann.pow 2
  obtain ⟨C, -, hC⟩ := exists_forall_abs_le_of_dist_le 6 p h2c (Real.arctan u)
  let F : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 → ℝ := fun v => (segmentDomain e).indicator
    (fun w => nablaRiemannNorm (𝓡 6) (e w) ^ 2 * jacobianAt (𝓡 6) e w) (Real.arctan u • ι v)
  have hF0 : ∀ v, 0 ≤ F v := fun v => indicator_nonneg
    (fun _ _ => mul_nonneg (sq_nonneg _) (jacobianAt_nonneg e _)) _
  have hFi : Integrable F dirMeasure :=
    integrable_dirMeasure (hc.integrable_indicator_sphere ι he hR hRic0 h2c hu'.1 hC)
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  have hk : 0 ≤ q ^ 3 * ((1 + u ^ 2)⁻¹) ^ 2 / (1 - ζ) := by positivity
  have e1 : q ^ 3 * ((1 + u ^ 2)⁻¹ * √(rayMean e ι
      (fun x : M => nablaRiemannNorm (𝓡 6) x ^ 2) (Real.arctan u))) ^ 2 / (1 - ζ) =
        ∫ v, q ^ 3 * ((1 + u ^ 2)⁻¹) ^ 2 / (1 - ζ) * F v ∂dirMeasure := by
    rw [mul_pow, Real.sq_sqrt (rayMean_nonneg ι (fun _ => sq_nonneg _) _), rayMean_eq_integral,
      integral_const_mul]
    ring
  rw [e1, ofReal_integral_eq_lintegral_ofReal (hFi.const_mul _)
    (.of_forall fun v => mul_nonneg hk (hF0 v))]
  refine (setLIntegral_mono' (measurableSet_le measurable_const (measurable_densityAt he hc _))
    fun v hv => ENNReal.ofReal_le_ofReal ?_).trans (setLIntegral_le_lintegral _ _)
  have h1 : 1 - ζ ≤ densityAt e ι (Real.arctan u) v := le_trans hv
    (hc.antitoneOn_jacobianAt_sphere (ricci_ge hRic) (by norm_num) he hR (v := ι v) (by simp) hu'
      (arctan_mem hr) (Real.arctan_strictMono.monotone hu.2.le))
  have hd : Real.arctan u • ι v ∈ segmentDomain e := by
    by_contra hd
    rw [densityAt, indicator_of_notMem hd, zero_mul] at h1
    exact hζ1.not_ge h1
  rw [densityAt, indicator_of_mem hd] at h1
  rw [show F v = _ from indicator_of_mem hd _, div_mul_eq_mul_div, le_div_iff₀ hζ1]
  have h2 : (Real.arctan u / Real.sin (Real.arctan u)) ^ (6 - 1) ≤ q ^ 3 :=
    arctan_div_sin_pow_le hu.1 (by nlinarith [hu.1, hu.2])
  have h3 : 1 - ζ ≤ q ^ 3 * jacobianAt (𝓡 6) e (Real.arctan u • ι v) := by
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (jacobianAt_nonneg e _)
  calc _ ≤ ((1 + u ^ 2)⁻¹ * nablaRiemannNorm (𝓡 6) (e (Real.arctan u • ι v))) ^ 2 *
        (q ^ 3 * jacobianAt (𝓡 6) e (Real.arctan u • ι v)) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = _ := by ring

private theorem intervalIntegrable_sqrt_rayMean (he : IsExpAt (𝓡 6) p e) (hc : HasCutLocus e)
    (hR : HasRiccati e) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun u => √(rayMean e ι (fun x : M => nablaRiemannNorm (𝓡 6) x ^ 2) u))
      volume 0 r := by
  have h1 : IntervalIntegrable (rayMean e ι fun x : M => nablaRiemannNorm (𝓡 6) x ^ 2)
      volume 0 r := hc.intervalIntegrable_rayMean ι he (by norm_num) hR (ricciNonneg hRic)
    (continuous_norm_nablaRiemann.pow 2) hr
  refine (intervalIntegrable_const (c := (1 : ℝ)).add h1).mono_fun
    (Real.continuous_sqrt.comp_aestronglyMeasurable h1.def'.aestronglyMeasurable)
    (.of_forall fun u => ?_)
  have h2 : 0 ≤ rayMean e ι (fun x : M => nablaRiemannNorm (𝓡 6) x ^ 2) u :=
    rayMean_nonneg ι (fun _ => sq_nonneg _) u
  beta_reduce
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (add_nonneg zero_le_one h2), Real.sqrt_le_left (by positivity)]
  nlinarith

omit [CompleteSpace M] in
private theorem nablaJacobi_le (x : M) (w : TangentSpace (𝓡 6) x)
    (c : OrthonormalBasis (Fin 6) ℝ (TangentSpace (𝓡 6) x)) (hw : ‖w‖ = 1) :
    ∑ i, ∑ j, nablaJacobiAt (𝓡 6) x w (c i) (c j) ^ 2 ≤
      √(15 / 112) ^ 2 * nablaRiemannNorm (𝓡 6) x ^ 2 := by
  have h := sum_nablaJacobiAt_sq_le_of_einstein (I := 𝓡 6) c (m := 5) finrank_six (by norm_num)
    (ricci_five hRic) hw
  rw [Real.sq_sqrt (by norm_num)]
  norm_num at h ⊢
  linarith

/-- The bound for the means of `|∇R|²` round a maximum of `|W|²`. -/
private theorem integral_sqrt_rayMean_le (he : IsExpAt (𝓡 6) p e) (hc : HasCutLocus e)
    (hR : HasRiccati e) (hmax : ∀ x : M, traceFreeNormSq (𝓡 6) 1 x ≤ traceFreeNormSq (𝓡 6) 1 p)
    {t : ℝ} (ht : 0 < t) :
    ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) *
      √(rayMean e ι (fun x : M => nablaRiemannNorm (𝓡 6) x ^ 2) u) ≤
        3 / 4 * t ^ 4 * √(g₆ * √(traceFreeNormSq (𝓡 6) 1 p) ^ 3) := by
  have h1 := hc.integral_cube_sub_mul_sqrt_rayMean_nabla_le ι he (by norm_num) hR
    (ricciNonneg hRic) isSmoothTensor_riemannAt
    (G := g₆ * √(traceFreeNormSq (𝓡 6) 1 p) ^ 3) (fun x => by
      rw [tensorInner_riemannAt hRic, tensorInner_riemannAt hRic]
      linarith [hmax x]) (mul_nonneg g₆_pos.le (pow_nonneg (Real.sqrt_nonneg _) 3)) (fun x => by
      have h2 := neg_tensorInner_roughLaplacianAt_le hRic x
      have h3 := traceFreeNormSq_nonneg x
      have h4 : g₆ * √(traceFreeNormSq (𝓡 6) 1 x) ^ 3 ≤
          g₆ * √(traceFreeNormSq (𝓡 6) 1 p) ^ 3 := by
        have := g₆_pos
        have := hmax x
        gcongr
      linarith) ht
  have h5 : ∀ x : M, tensorInner (𝓡 6) x (nablaAt (𝓡 6) (riemannAt (𝓡 6)) x)
      (nablaAt (𝓡 6) (riemannAt (𝓡 6)) x) = nablaRiemannNorm (𝓡 6) x ^ 2 := fun x =>
    (Real.sq_sqrt (tensorInner_self_nonneg _)).symm
  simp only [h5] at h1
  exact h1

omit hRic [MeasurableSpace M] [BorelSpace M] in
private theorem measurable_gradient (he : IsExpAt (𝓡 6) p e) :
    Measurable (Function.uncurry fun (v : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1)
      (u : ℝ) => (1 + u ^ 2)⁻¹ * nablaRiemannNorm (𝓡 6) (e (Real.arctan u • ι v))) := by
  have h1 : Continuous fun z : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 × ℝ =>
      nablaRiemannNorm (𝓡 6) (e (z.2 • ι z.1)) :=
    continuous_norm_nablaRiemann.comp (he.continuous_polarMap ι)
  exact measurable_comp_arctan h1

omit hRic [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold (𝓡 6) M] [CompleteSpace M] in
private theorem measurable_rho (q : ℝ) :
    Measurable fun v : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 =>
      (q ^ 2)⁻¹ * √(traceFreeJacobiSq (𝓡 6) 1 p (ι v)) := by
  have h : Measurable fun v : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 =>
      √(traceFreeJacobiSq (𝓡 6) 1 p (ι v)) := by
    simp only [traceFreeJacobiSq_map]
    generalize weylArray ((EuclideanSpace.basisFun (Fin 6) ℝ).map ι) 1 = R
    refine (Real.continuous_sqrt.comp ?_).measurable
    fun_prop
  exact h.const_mul _

omit [IsRiemannianManifold (𝓡 6) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] in
private theorem integral_rho (q : ℝ) :
    ∫ v, ((q ^ 2)⁻¹ * √(traceFreeJacobiSq (𝓡 6) 1 p (ι v))) ^ 2 ∂dirMeasure =
      ((q ^ 2)⁻¹) ^ 2 * (traceFreeNormSq (𝓡 6) 1 p / 32) := by
  simp only [mul_pow, Real.sq_sqrt (traceFreeJacobiSq_nonneg _ _)]
  rw [integral_const_mul]
  congr 1
  refine (average_traceFreeJacobiSq (ricci_six hRic p) ι).trans ?_
  norm_num
  ring

omit [IsRiemannianManifold (𝓡 6) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] in
private theorem rho_sq_le (q : ℝ) (v : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1) :
    ((q ^ 2)⁻¹ * √(traceFreeJacobiSq (𝓡 6) 1 p (ι v))) ^ 2 ≤
      ((q ^ 2)⁻¹) ^ 2 * (3 / 16 * traceFreeNormSq (𝓡 6) 1 p) := by
  rw [mul_pow, Real.sq_sqrt (traceFreeJacobiSq_nonneg _ _)]
  have h1 := traceFreeJacobiSq_le (I := 𝓡 6) (m := 5) finrank_six (by norm_num)
    (ricci_five hRic p) (v := ι v) (by simp)
  norm_num at h1
  gcongr
  linarith

omit [CompleteSpace M] in
private theorem ray_le (he : IsExpAt (𝓡 6) p e) (hc : HasCutLocus e) (hR : HasRiccati e)
    {r ζ q : ℝ} (hr : 0 < r) (hζ1 : 0 < 1 - ζ) (hq : 1 + r ^ 2 < q)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1)
    (hxv : 1 - ζ ≤ densityAt e ι (Real.arctan r) v) :
    ∫⁻ t in Ioo 0 r, ENNReal.ofReal (t * (1 - t / r)) *
      (ENNReal.ofReal (t / 3 * ((q ^ 2)⁻¹ * √(traceFreeJacobiSq (𝓡 6) 1 p (ι v)))) -
        (ENNReal.ofReal (√(15 / 112) / (3 * t ^ 2)) * (∫⁻ u in Ioc 0 t,
            ENNReal.ofReal ((t ^ 3 - u ^ 3) *
              ((1 + u ^ 2)⁻¹ * nablaRiemannNorm (𝓡 6) (e (Real.arctan u • ι v))))) +
          ENNReal.ofReal (-Real.log (densityAt e ι (Real.arctan r) v) /
            (t * (1 - t / r))))) ^ (2 : ℝ) ≤
      ENNReal.ofReal (-Real.log (densityAt e ι (Real.arctan r) v)) := by
  have hd : Real.arctan r • ι v ∈ segmentDomain e := by
    by_contra hd
    rw [densityAt, indicator_of_notMem hd, zero_mul] at hxv
    exact hζ1.not_ge hxv
  exact hc.lintegral_sq_le_neg_log_sphere (by norm_num) (fun x u v => by
    rw [hRic]; norm_num) he hR (by simp) (Real.sqrt_nonneg _) (nablaJacobi_le hRic) hr hq hd
    (by rw [densityAt, indicator_of_mem hd])

/-- **The deficit of the volume density**, in the variable `s = tan t`, round a maximum `K²` of
`|W|²`. -/
theorem integral_defect_le_einstein (he : IsExpAt (𝓡 6) p e) (hc : HasCutLocus e)
    (hR : HasRiccati e) (hmax : ∀ x : M, traceFreeNormSq (𝓡 6) 1 x ≤ traceFreeNormSq (𝓡 6) 1 p)
    {r ζ q D : ℝ} (hr : 0 < r) (hζ : ζ ∈ Ioo (0 : ℝ) 1) (hq : 1 + r ^ 2 < q)
    (hD : D = 1 - rayMean e ι (fun _ => 1) (Real.arctan r) *
      (Real.arctan r / Real.sin (Real.arctan r)) ^ (6 - 1)) :
    ∫ t in (0 : ℝ)..r, t * (1 - t / r) * (max (t * (1 / 3 * √(((q ^ 2)⁻¹) ^ 2 *
          (traceFreeNormSq (𝓡 6) 1 p / 32) -
            ((q ^ 2)⁻¹) ^ 2 * (3 / 16 * traceFreeNormSq (𝓡 6) 1 p) * D / ζ)) -
        √(15 / 112) / 4 * √(q ^ 9 * (g₆ * √(traceFreeNormSq (𝓡 6) 1 p) ^ 3) / (1 - ζ)) * t ^ 2 -
          √(-Real.log (1 - ζ) * D / (1 - ζ)) / (t * (1 - t / r))) 0) ^ 2 ≤ D / (1 - ζ) := by
  have hζ1 : 0 < 1 - ζ := sub_pos.2 hζ.2
  have hq0 : 0 < q := lt_trans (by positivity) hq
  have hr' := arctan_mem hr
  set K := √(traceFreeNormSq (𝓡 6) 1 p) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hG0 : 0 ≤ g₆ * K ^ 3 := mul_nonneg g₆_pos.le (pow_nonneg hK0 3)
  let F : ℝ → ℝ := fun t => √(rayMean e ι (fun x : M => nablaRiemannNorm (𝓡 6) x ^ 2) t)
  let g : ℝ → ℝ := fun u => q ^ 3 * ((1 + u ^ 2)⁻¹ * F (Real.arctan u)) ^ 2
  have hF0 : ∀ t, 0 ≤ F t := fun t => Real.sqrt_nonneg _
  have hg : ∀ u, √(g u) = √(q ^ 3) * ((1 + u ^ 2)⁻¹ * F (Real.arctan u)) := fun u => by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg (by positivity) (hF0 _))]
  have hsub : ∀ s ∈ Ioc 0 r, _ := fun s hs => integral_comp_arctan_le (F := F) (q := q) hF0 hs.1
    (by nlinarith [hs.1, hs.2]) (Real.sqrt_nonneg _)
    (intervalIntegrable_sqrt_rayMean hRic he hc hR (arctan_mem hs.1).1)
    (integral_sqrt_rayMean_le hRic he hc hR hmax (arctan_mem hs.1).1)
  refine integral_sq_le_of_riccati_mean (P := dirMeasure) (g := g) hr hζ
    (Real.sqrt_nonneg (15 / 112))
    (measurable_densityAt (ι := ι) he hc _) (densityAt_nonneg hr')
    (densityAt_le_one hRic he hc hR hr') (hD.trans (one_sub_rayMean_eq hRic he hc hR hr'))
    (measurable_rho q)
    (fun v => mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (integral_rho hRic q)
    (rho_sq_le hRic q) (measurable_gradient he)
    (fun v u => mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (fun u => by positivity)
    (fun u hu => lintegral_nablaRiemannNorm_le hRic he hc hR hζ1 hq.le hu) ?_ (fun t ht => ?_)
    (ray_le hRic he hc hR hr hζ1 hq)
  · simp only [hg]
    exact (hsub r ⟨hr, le_rfl⟩).1.const_mul _
  · have h1 := (hsub t ⟨ht.1, ht.2.le⟩).2
    have h2 : √(q ^ 9 * (g₆ * K ^ 3)) = √(q ^ 3) * (q ^ 3 * √(g₆ * K ^ 3)) := by
      rw [show q ^ 9 * (g₆ * K ^ 3) = q ^ 3 * ((q ^ 3) ^ 2 * (g₆ * K ^ 3)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have h3 : ∀ u, (t ^ 3 - u ^ 3) * √(g u) =
        √(q ^ 3) * ((t ^ 3 - u ^ 3) * ((1 + u ^ 2)⁻¹ * F (Real.arctan u))) := fun u => by
      rw [hg]
      ring
    simp only [h3]
    rw [intervalIntegral.integral_const_mul, h2]
    refine (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (q ^ 3))).trans_eq ?_
    ring

end mean

/-! ### Proposition 7.3 -/

/-- The volume of the unit sphere is the same for the distance of the vector space and for the
distance along great circles. -/
theorem vol_sphere_six : (vol 6 (sphere (0 : EuclideanSpace ℝ (Fin 7)) 1)).real univ =
    7 * omega 7 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 7)) = 6 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 := UnitSphere.vol_real_univ (EuclideanSpace ℝ (Fin 7)) (n := 6) (by norm_num)
  have h2 := UnitSphere.euclideanHausdorffMeasure_image_coe (V := EuclideanSpace ℝ (Fin 7)) 6 univ
  have h3 := (isometry_subtypeVal (s := sphere (0 : EuclideanSpace ℝ (Fin 7)) 1))
    |>.euclideanHausdorffMeasure_image (d := 6) univ
  have h4 : vol 6 (sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) univ =
      vol 6 (UnitSphere (EuclideanSpace ℝ (Fin 7))) univ := h3.symm.trans h2
  rw [Measure.real, h4]
  refine h1.trans ?_
  norm_num

private theorem omega_six : omega 6 = Real.pi ^ 3 / 6 := by
  have h := omega_two_mul 3
  norm_num [Nat.factorial] at h
  exact h

private theorem integral_sin_pow_five :
    ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (6 - 1) = 16 / 15 := by
  have h := integral_sin_pow_odd (n := 2)
  norm_num [Finset.prod_range_succ] at h ⊢
  exact h

/-- The part of the volume of the sphere beyond the distance `r ≤ 1 / 5`. -/
private theorem le_integral_sin_pow {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 0.2) :
    1.04 ≤ ∫ t in r..Real.pi, Real.sin t ^ (6 - 1) := by
  have hc : Continuous fun t => Real.sin t ^ (6 - 1) := by fun_prop
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 r (μ := volume)) (hc.intervalIntegrable r Real.pi)
  rw [integral_sin_pow_five] at h1
  have h2 : ∫ t in (0 : ℝ)..r, Real.sin t ^ (6 - 1) ≤ ∫ t in (0 : ℝ)..r, (0.1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hr0.le (hc.intervalIntegrable _ _)
      intervalIntegrable_const fun t ht => ?_
    have h3 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1
      (by linarith [ht.2, Real.two_le_pi])
    have h4 : Real.sin t ≤ 0.2 := (Real.sin_le ht.1).trans (ht.2.trans hr)
    calc Real.sin t ^ (6 - 1) ≤ 0.2 ^ (6 - 1) := by gcongr
      _ ≤ 0.1 := by norm_num
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith

/-- The deficit at the distance `arctan (0.32 / √K)`. -/
private theorem deficit_gt {K D : ℝ} (hK : 0 < K) (h : D ≤ 1.2e-7 → 0 ≤ D ∧
    ∫ t in (0 : ℝ)..0.32 / √K, t * (1 - t / (0.32 / √K)) * (max (t * (1 / 3 *
        √(((1.034 ^ 2)⁻¹) ^ 2 * (K ^ 2 / 32) - ((1.034 ^ 2)⁻¹) ^ 2 * (3 / 16 * K ^ 2) * D / 5e-4)) -
      √(15 / 112) / 4 * √(1.034 ^ 9 * (g₆ * K ^ 3) / (1 - 5e-4)) * t ^ 2 -
        √(-Real.log (1 - 5e-4) * D / (1 - 5e-4)) / (t * (1 - t / (0.32 / √K)))) 0) ^ 2 ≤
          D / (1 - 5e-4)) : 1.2e-7 < D := by
  by_contra! hD
  obtain ⟨hD0, h⟩ := h hD
  have hs : 0 < √K := Real.sqrt_pos.2 hK
  have e1 : √(((1.034 ^ 2)⁻¹) ^ 2 * (K ^ 2 / 32) -
      ((1.034 ^ 2)⁻¹) ^ 2 * (3 / 16 * K ^ 2) * D / 5e-4) =
        (1.034 ^ 2)⁻¹ * √(1 / 32 - 3 / 16 * D / 5e-4) * K := by
    rw [show ((1.034 ^ 2)⁻¹) ^ 2 * (K ^ 2 / 32) -
      ((1.034 ^ 2)⁻¹) ^ 2 * (3 / 16 * K ^ 2) * D / 5e-4 =
        ((1.034 ^ 2)⁻¹ * K) ^ 2 * (1 / 32 - 3 / 16 * D / 5e-4) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  have e2 : √(15 / 112) / 4 * √(1.034 ^ 9 * (g₆ * K ^ 3) / (1 - 5e-4)) =
      1 / 4 * √(15 / 112) * √(1.034 ^ 9 * g₆ / (1 - 5e-4)) * (K * √K) := by
    rw [show 1.034 ^ 9 * (g₆ * K ^ 3) / (1 - 5e-4) =
      K ^ 2 * (K * (1.034 ^ 9 * g₆ / (1 - 5e-4))) by ring,
      Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK.le, Real.sqrt_mul hK.le]
    ring
  rw [e1, e2, integral_defect_eq hK, div_mul_cancel₀ _ hs.ne'] at h
  have h1 := certificate_einstein hD0 hD
  have h2 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 1 - 5e-4 by norm_num)
  rw [mul_div_cancel₀ _ (by norm_num)] at h2
  linarith

/-- **Proposition 7.3, first sentence.** A closed 6-manifold with `Ric = 5 g`, whose sectional
curvatures are not all `1`, has at most the volume `1 - 1.1·10⁻⁷` of the unit sphere. The second
sentence, `Θ_NK ≤ 1 - 1.1·10⁻⁷`, is `thetaNK_le` in `LeanHidden.G2.Links`. -/
theorem proposition_7_3 {M : Type w} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (hM : IsClosedEinstein 6 5 M)
    (hround : ¬ IsClosedConstantCurvature 6 M) :
    (vol 6 M).real univ ≤ (1 - 1.1e-7) *
      (vol 6 (sphere (0 : EuclideanSpace ℝ (Fin 7)) 1)).real univ := by
  obtain ⟨_, _, _, _, _, _, _, hRic⟩ := hM
  -- a maximum of `|W|`
  have hcont : Continuous fun x : M => traceFreeNormSq (𝓡 6) 1 x := by
    have h1 : Continuous fun x : M =>
        tensorInner (𝓡 6) x (riemannAt (𝓡 6) x) (riemannAt (𝓡 6) x) :=
      ContMDiff.continuous (I := 𝓡 6) (I' := 𝓘(ℝ, ℝ)) (n := ∞)
        (contMDiffAt_tensorInner isSmoothTensor_riemannAt isSmoothTensor_riemannAt)
    simp only [tensorInner_riemannAt hRic] at h1
    exact (h1.sub (continuous_const (y := (60 : ℝ)))).congr fun x => add_sub_cancel_right _ _
  obtain ⟨p, hp⟩ :=
    hcont.exists_forall_ge_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpos : 0 < traceFreeNormSq (𝓡 6) 1 p := by
    by_contra! h0
    refine hround ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, fun x u v => ?_⟩
    have h1 := riemannAt_eq_of_traceFreeNormSq (I := 𝓡 6) (m := 5) finrank_six (by norm_num)
      (ricci_five hRic x) (le_antisymm ((hp x).trans h0) (traceFreeNormSq_nonneg x)) u v
    rw [h1, one_mul]
  have hK10 := ten_le hRic hpos hp
  set K := √(traceFreeNormSq (𝓡 6) 1 p) with hK
  have hK0 : 0 < K := Real.sqrt_pos.2 hpos
  have hK2 : traceFreeNormSq (𝓡 6) 1 p = K ^ 2 := (Real.sq_sqrt hpos.le).symm
  have hK3 : 3.08 ≤ K := by nlinarith [g₆_lt, g₆_pos]
  have hs : 0 < √K := Real.sqrt_pos.2 hK0
  -- polar coordinates
  obtain ⟨e, he, hc, hR⟩ := geodesicPolarCoordinates 6 M p
  let ι : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] TangentSpace (𝓡 6) p :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 6))).equiv
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 6) p)) (Equiv.refl _)
  set r : ℝ := 0.32 / √K with hr
  have hr0 : 0 < r := by positivity
  have hr2 : r ^ 2 = 0.1024 / K := by
    rw [hr, div_pow, Real.sq_sqrt hK0.le]
    norm_num
  have hr2' : r ^ 2 < 0.034 := by
    rw [hr2, div_lt_iff₀ hK0]
    linarith
  have hr1 : r ≤ 0.2 := by nlinarith
  have hr' := arctan_mem hr0
  set D := 1 - rayMean e ι (fun _ => 1) (Real.arctan r) *
    (Real.arctan r / Real.sin (Real.arctan r)) ^ (6 - 1) with hD
  have hD0 : 0 ≤ D := sub_nonneg.2
    (hc.rayMean_mul_le_one (ricci_ge hRic) (by norm_num) ι he hR hr')
  have hDgt : 1.2e-7 < D := deficit_gt hK0 fun _ => ⟨hD0, by
    have h := integral_defect_le_einstein hRic he hc hR hp (ζ := 5e-4) (q := 1.034) hr0
      (by norm_num) (by linarith) hD
    rwa [← hK, hK2] at h⟩
  -- the volume
  have hvol := hc.vol_univ_le (ricci_ge hRic) (by norm_num) ι he hR (by norm_num) hr'
    (D := 1.2e-7) (by linarith)
  have har : Real.arctan r ≤ 0.2 := by
    have h3 := Real.lt_tan hr'.1 (Real.arctan_lt_pi_div_two r)
    rw [Real.tan_arctan] at h3
    linarith
  have h5 := le_integral_sin_pow hr'.1 har
  rw [integral_sin_pow_five, omega_six] at hvol
  rw [vol_sphere_six, omega_seven]
  refine hvol.trans ?_
  have h6 : 0 < Real.pi ^ 3 := by positivity
  have h7 := mul_le_mul_of_nonneg_left h5 h6.le
  push_cast
  linarith

/-- The supremum of the quotients `vol(Z) / vol(S⁶)` over a class `C` of closed 6-manifolds with
`Ric = 5`, not of constant curvature, is at most `1 - 1.1·10⁻⁷`. For the class of the nearly Kähler
manifolds this is the second sentence of Proposition 7.3. -/
theorem sSup_volume_ratio_le (C : ∀ (M : Type w) [MetricSpace M], Prop)
    (hC : ∀ (M : Type w) [MetricSpace M], C M →
      IsClosedEinstein 6 5 M ∧ ¬ IsClosedConstantCurvature 6 M) :
    sSup {d : ℝ | ∃ (M : Type w) (_ : MetricSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M),
      C M ∧ (vol 6 M).real univ / (vol 6 (sphere (0 : EuclideanSpace ℝ (Fin 7)) 1)).real univ = d}
        ≤ 1 - 1.1e-7 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨M, _, _, _, hM, rfl⟩
  have h1 : 0 < (vol 6 (sphere (0 : EuclideanSpace ℝ (Fin 7)) 1)).real univ := by
    rw [vol_sphere_six]
    exact mul_pos (by norm_num) (omega_pos 7)
  rw [div_le_iff₀ h1]
  exact proposition_7_3 (hC M hM).1 (hC M hM).2

end RicciFlat
