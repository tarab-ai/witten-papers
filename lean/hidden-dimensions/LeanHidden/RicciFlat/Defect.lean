import LeanHidden.Geodesics
import Geomlib.Analysis.RiccatiLower
import LeanHidden.RicciFlat.DefectMean
import LeanHidden.RicciFlat.Gradient

/-!
# Lemma 6.10: the deficit of the volume round a maximum of `|Rm|`

Context: pure mathematics (spectral geometry). Section 6 of the paper "One limit for the hidden
dimensions": closed Ricci-flat 7-manifolds.

* `lintegral_sq_le_neg_log`: the equation of Riccati along one geodesic inside the cut locus.
* `lemma_6_10_of_le`: Lemma 6.10 with a free constant `g'`; the hypothesis is the inequality of
  Lemma 6.9 with `g'` in place of `g₀`.
* `lemma_6_10`: **Lemma 6.10**.
-/

open MeasureTheory Set Filter Metric Bundle Manifold
open scoped ENNReal NNReal Topology Manifold ContDiff RealInnerProductSpace

noncomputable section

universe w

namespace RicciFlat

variable {M : Type w} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 7)) M]
  [IsManifold (𝓡 7) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 7) x]
  [IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
    fun x : M => TangentSpace (𝓡 7) x]

theorem continuous_nablaRiemannNorm : Continuous fun x : M => nablaRiemannNorm (𝓡 7) x :=
  Real.continuous_sqrt.comp (ContMDiff.continuous (I := 𝓡 7) (I' := 𝓘(ℝ, ℝ)) (n := ∞)
    (contMDiffAt_tensorInner isSmoothTensor_riemannAt.nablaAt isSmoothTensor_riemannAt.nablaAt))

private theorem bilinNormSq_nonneg {x : M} (b : TangentSpace (𝓡 7) x → TangentSpace (𝓡 7) x → ℝ) :
    0 ≤ bilinNormSq b := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `|R_v|²` does not depend on the name of the point. -/
private theorem bilinNormSq_congr_point {x y : M} (h : x = y) (v : TangentSpace (𝓡 7) x)
    (w : TangentSpace (𝓡 7) y) (hv : (show EuclideanSpace ℝ (Fin 7) from v) =
      (show EuclideanSpace ℝ (Fin 7) from w)) :
    bilinNormSq (jacobiAt (𝓡 7) x v) = bilinNormSq (jacobiAt (𝓡 7) y w) := by
  subst h
  have h1 : v = w := hv
  rw [h1]

section ray

variable {p : M} {e : TangentSpace (𝓡 7) p → M} {v : TangentSpace (𝓡 7) p} {T : ℝ}
  {P : Fin 7 → ∀ t : ℝ, TangentSpace (𝓡 7) (e (t • v))} {S : ℝ → Matrix (Fin 7) (Fin 7) ℝ}

/-- The Jacobi operator along the geodesic `t ↦ e(t v)`, in the frame `P`. -/
private def rayJacobi (e : TangentSpace (𝓡 7) p → M) (v : TangentSpace (𝓡 7) p)
    (P : Fin 7 → ∀ t : ℝ, TangentSpace (𝓡 7) (e (t • v))) (u : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  .of fun i j => jacobiAt (𝓡 7) (e (u • v)) (velocity (𝓡 7) (fun t : ℝ => e (t • v)) u) (P i u)
    (P j u)

/-- The Jacobi operator along a geodesic, paired with a matrix of norm at most `1`, changes at most
by the integral of `√(3/20) |∇Rm|`. -/
private theorem le_sum_mul_rayJacobi (hRic : RicciFlat (𝓡 7) M) (he : IsExpAt (𝓡 7) p e)
    (hv : ‖v‖ = 1) (h : IsRiccati (𝓡 7) e v T P S) {A : Matrix (Fin 7) (Fin 7) ℝ}
    (hA : ∑ i, ∑ j, A i j ^ 2 ≤ 1) {u : ℝ} (hu : u ∈ Ioo 0 T) :
    ∑ i, ∑ j, A i j * rayJacobi e v P 0 i j -
        √(3 / 20) * ∫ w in (0 : ℝ)..u, nablaRiemannNorm (𝓡 7) (e (w • v)) ≤
      ∑ i, ∑ j, A i j * rayJacobi e v P u i j := by
  have hT : 0 < T := hu.1.trans hu.2
  have hcont : Continuous fun u : ℝ => nablaRiemannNorm (𝓡 7) (e (u • v)) :=
    continuous_nablaRiemannNorm.comp (he.isGeodesic v).1.continuous
  let d : ℝ → Fin 7 → Fin 7 → ℝ := fun u i j => nablaJacobiAt (𝓡 7) (e (u • v))
    (velocity (𝓡 7) (fun t : ℝ => e (t • v)) u) (P i u) (P j u)
  have hd : ∀ u ∈ Ico 0 T, HasDerivWithinAt (fun u => ∑ i, ∑ j, A i j * rayJacobi e v P u i j)
      (∑ i, ∑ j, A i j * d u i j) (Ico 0 T) u := fun u hu =>
    HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
      ((he.isGeodesic v).hasDerivWithinAt_jacobiAt (h.parallel i) (h.parallel j) hu).const_mul _
  have hd2 : ∀ u ∈ Ico 0 T, -(√(3 / 20) * nablaRiemannNorm (𝓡 7) (e (u • v))) ≤
      ∑ i, ∑ j, A i j * d u i j := fun u hu => by
    have h1 := bilinNormSq_nablaJacobiAt_le hRic (x := e (u • v))
      (v := velocity (𝓡 7) (fun t : ℝ => e (t • v)) u) (by rw [he.norm_velocity, hv])
    rw [bilinNormSq_nablaJacobiAt _ (h.basis hu)] at h1
    simp only [h.basis_apply] at h1
    have h2 : (∑ i, ∑ j, A i j * d u i j) ^ 2 ≤
        (√(3 / 20) * nablaRiemannNorm (𝓡 7) (e (u • v))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      refine le_trans ?_ h1
      simp only [← Finset.sum_product'] at hA ⊢
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hA
    exact (abs_le.1 (abs_le_of_sq_le_sq h2 (mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)))).1
  let f : ℝ → ℝ := fun u => ∑ i, ∑ j, A i j * rayJacobi e v P u i j +
    √(3 / 20) * ∫ w in (0 : ℝ)..u, nablaRiemannNorm (𝓡 7) (e (w • v))
  have hf : ∀ u ∈ Ico 0 T, HasDerivWithinAt f (∑ i, ∑ j, A i j * d u i j +
      √(3 / 20) * nablaRiemannNorm (𝓡 7) (e (u • v))) (Ico 0 T) u := fun u hu =>
    (hd u hu).add (((hcont.integral_hasStrictDerivAt 0 u).hasDerivAt.const_mul _).hasDerivWithinAt)
  have hmono : MonotoneOn f (Ico 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 T)
      (fun u hu => (hf u hu).continuousWithinAt) (fun u hu => ?_) fun u hu => ?_
    · exact ((hf u (interior_subset hu)).mono interior_subset).differentiableWithinAt
    · have h1 := (hf u (interior_subset hu)).hasDerivAt (mem_interior_iff_mem_nhds.1 hu)
      rw [h1.deriv]
      linarith [hd2 u (interior_subset hu)]
  have h3 := hmono ⟨le_rfl, hT⟩ ⟨hu.1.le, hu.2⟩ hu.1.le
  simp only [f, intervalIntegral.integral_same, mul_zero, add_zero] at h3
  linarith

/-- **The equation of Riccati along one geodesic** inside the cut locus: `-log J` is at least the
integral of the square of the lower bound for the shape operator. -/
theorem lintegral_sq_le_neg_log [IsRiemannianManifold (𝓡 7) M] [MeasurableSpace M] [BorelSpace M]
    (hRic : RicciFlat (𝓡 7) M) (he : IsExpAt (𝓡 7) p e) (hc : HasCutLocus e) (hR : HasRiccati e)
    (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) (hd : r • v ∈ segmentDomain e) :
    ∫⁻ t in Ioo 0 r, ENNReal.ofReal (t * (1 - t / r)) *
      (ENNReal.ofReal (t / 3 * √(bilinNormSq (jacobiAt (𝓡 7) p v))) -
        (ENNReal.ofReal (√(3 / 20) / (3 * t ^ 2)) * (∫⁻ u in Ioc 0 t,
            ENNReal.ofReal ((t ^ 3 - u ^ 3) * nablaRiemannNorm (𝓡 7) (e (u • v)))) +
          ENNReal.ofReal (-Real.log (jacobianAt (𝓡 7) e (r • v)) / (t * (1 - t / r))))) ^
            (2 : ℝ) ≤ ENNReal.ofReal (-Real.log (jacobianAt (𝓡 7) e (r • v))) := by
  obtain ⟨T, hrT, -, P, S, h⟩ := hc.exists_isRiccati he hR hv hr hd
  have hT : 0 < T := hr.trans hrT
  have hcont : Continuous fun u : ℝ => nablaRiemannNorm (𝓡 7) (e (u • v)) :=
    continuous_nablaRiemannNorm.comp (he.isGeodesic v).1.continuous
  set k := √(bilinNormSq (jacobiAt (𝓡 7) p v)) with hk
  have hk2 : ∑ i, ∑ j, rayJacobi e v P 0 i j ^ 2 = k ^ 2 := by
    rw [hk, Real.sq_sqrt (bilinNormSq_nonneg _), ← bilinNormSq_congr_point
      (show e ((0 : ℝ) • v) = p by rw [zero_smul, he.map_zero])
      (velocity (𝓡 7) (fun t : ℝ => e (t • v)) 0) v (he.velocity_zero v),
      bilinNormSq_jacobiAt _ (h.basis ⟨le_rfl, hT⟩)]
    simp only [h.basis_apply]
    rfl
  let A : Matrix (Fin 7) (Fin 7) ℝ := .of fun i j => k⁻¹ * rayJacobi e v P 0 i j
  have hA : ∑ i, ∑ j, A i j ^ 2 ≤ 1 := by
    simp only [A, Matrix.of_apply, mul_pow, ← Finset.mul_sum, hk2]
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      inv_mul_le_one
  have hAk : ∑ i, ∑ j, A i j * rayJacobi e v P 0 i j = k := by
    have h1 : ∀ i j, A i j * rayJacobi e v P 0 i j = k⁻¹ * rayJacobi e v P 0 i j ^ 2 :=
      fun i j => by simp only [A, Matrix.of_apply]; ring
    simp only [h1, ← Finset.mul_sum, hk2]
    rcases eq_or_ne k 0 with h2 | h2
    · simp [h2]
    · field_simp
  refine lintegral_sq_le_of_riccati (Q := rayJacobi e v P) h.isSymm h.hasDerivAt h.tendsto
    (fun t ht => ?_) ⟨hr, hrT⟩ hA hcont (fun _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (fun u hu => ?_) ?_
  · exact (h.sum_jacobiAt ⟨ht.1.le, ht.2⟩).trans (hRic _ _ _)
  · have h1 := le_sum_mul_rayJacobi hRic he hv h hA hu
    rwa [hAk] at h1
  · rw [h.jacobian r ⟨hr, hrT⟩, Real.log_exp]

end ray

/-- The change of variables `τ = t √K`. -/
private theorem defectBound_eq {g' ζ D r K : ℝ} (hK : 0 < K) :
    defectBound g' ζ D (r * √K) = (1 - ζ) * ∫ t in (0 : ℝ)..r, t * (1 - t / r) *
      (max (t * (1 / 3 * √(K ^ 2 / 42 - K ^ 2 / 5 * D / ζ)) -
        √(3 / 20) / 4 * √(g' * K ^ 3 / (1 - ζ)) * t ^ 2 -
          √(-Real.log (1 - ζ) * D / (1 - ζ)) / (t * (1 - t / r))) 0) ^ 2 := by
  have hs : 0 < √K := Real.sqrt_pos.2 hK
  have hss : √K * √K = K := Real.mul_self_sqrt hK.le
  have hsub := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := r) (f :=
    defectIntegrand (1 / 3 * √(1 / 42 - D / (5 * ζ))) (1 / 4 * √(3 / 20) * √(g' / (1 - ζ)))
      (√(-Real.log (1 - ζ) * D / (1 - ζ))) (r * √K)) √K
  rw [zero_mul] at hsub
  rw [defectBound, ← hsub, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e1 : √(K ^ 2 / 42 - K ^ 2 / 5 * D / ζ) = K * √(1 / 42 - D / (5 * ζ)) := by
    rw [show K ^ 2 / 42 - K ^ 2 / 5 * D / ζ = K ^ 2 * (1 / 42 - D / (5 * ζ)) by
      rw [← div_div]; ring, Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK.le]
  have e2 : √(g' * K ^ 3 / (1 - ζ)) = √(g' / (1 - ζ)) * (K * √K) := by
    rw [show g' * K ^ 3 / (1 - ζ) = K ^ 2 * (K * (g' / (1 - ζ))) by ring,
      Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK.le, Real.sqrt_mul hK.le]
    ring
  have e3 : t * √K / (r * √K) = t / r := mul_div_mul_right _ _ hs.ne'
  simp only [defectIntegrand, e1, e2, e3]
  set C := √(-Real.log (1 - ζ) * D / (1 - ζ))
  have e4 : ∀ y : ℝ, C / (y * √K) = (√K)⁻¹ * (C / y) := fun y => by
    rw [mul_comm y, ← div_div, div_eq_inv_mul C, mul_div_assoc]
  have e5 : t * (1 / 3 * (K * √(1 / 42 - D / (5 * ζ)))) -
      √(3 / 20) / 4 * (√(g' / (1 - ζ)) * (K * √K)) * t ^ 2 - C / (t * (1 - t / r)) =
      √K * (1 / 3 * √(1 / 42 - D / (5 * ζ)) * (t * √K) -
        1 / 4 * √(3 / 20) * √(g' / (1 - ζ)) * (t * √K) ^ 2 - C / (t * √K * (1 - t / r))) := by
    rw [show t * √K * (1 - t / r) = t * (1 - t / r) * √K by ring, e4]
    have h1 : √K * (√K)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    linear_combination (-(t * (1 / 3 * √(1 / 42 - D / (5 * ζ)))) + √K * t ^ 2 * (1 / 4 *
      √(3 / 20) * √(g' / (1 - ζ)))) * hss + C / (t * (1 - t / r)) * h1
  rw [e5, ← mul_zero √K, ← mul_max_of_nonneg _ _ hs.le, mul_zero]
  ring

/-! ### The mean over the directions -/

/-- The normalized measure of the unit sphere. -/
private def dirMeasure : Measure (sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin 7))).toSphere univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin 7))).toSphere

private instance : IsProbabilityMeasure dirMeasure := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 7)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin 7))).toSphere :=
    ⟨Measure.toSphere_ne_zero _⟩
  exact isProbabilityMeasureSMul

private theorem integrable_dirMeasure {f : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 → ℝ}
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin 7))).toSphere) :
    Integrable f dirMeasure := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 7)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  refine hf.smul_measure (ENNReal.inv_ne_top.2 ?_)
  rw [Ne, Measure.measure_univ_eq_zero]
  exact Measure.toSphere_ne_zero _

variable {p : M} {e : TangentSpace (𝓡 7) p → M}
  {ι : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) p}

private theorem polarMean_eq_integral (f : M → ℝ) (t : ℝ) : polarMean e ι f t =
    ∫ v, (segmentDomain e).indicator (fun w => f (e w) * jacobianAt (𝓡 7) e w) (t • ι v)
      ∂dirMeasure := rfl

variable [IsRiemannianManifold (𝓡 7) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]

/-- The mean of `|∇Rm|²` over the directions with `x ≥ 1 - ζ`. -/
private theorem lintegral_nablaRiemannNorm_le (hRic : RicciFlat (𝓡 7) M) (he : IsExpAt (𝓡 7) p e)
    (hc : HasCutLocus e) (hR : HasRiccati e) {r ζ : ℝ} (hζ1 : 0 < 1 - ζ) {u : ℝ}
    (hu : u ∈ Ioo 0 r) :
    ∫⁻ v in {v : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 |
        1 - ζ ≤ (segmentDomain e).indicator (jacobianAt (𝓡 7) e) (r • ι v)},
      ENNReal.ofReal (nablaRiemannNorm (𝓡 7) (e (u • ι v)) ^ 2) ∂dirMeasure ≤
        ENNReal.ofReal (polarMean e ι (fun x : M => nablaRiemannNorm (𝓡 7) x ^ 2) u / (1 - ζ)) := by
  have hRic0 := ricciNonneg_of_ricciFlat hRic
  have h2c : Continuous fun x : M => nablaRiemannNorm (𝓡 7) x ^ 2 :=
    continuous_nablaRiemannNorm.pow 2
  obtain ⟨C, -, hC⟩ := exists_forall_abs_le_of_dist_le 7 p h2c u
  let F : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 → ℝ := fun v => (segmentDomain e).indicator
    (fun w => nablaRiemannNorm (𝓡 7) (e w) ^ 2 * jacobianAt (𝓡 7) e w) (u • ι v)
  have hF0 : ∀ v, 0 ≤ F v := fun v => indicator_nonneg
    (fun _ _ => mul_nonneg (sq_nonneg _) (jacobianAt_nonneg e _)) _
  have hFi : Integrable F dirMeasure :=
    integrable_dirMeasure (hc.integrable_indicator_sphere ι he hR hRic0 h2c hu.1 hC)
  have hm : MeasurableSet {v : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 |
      1 - ζ ≤ (segmentDomain e).indicator (jacobianAt (𝓡 7) e) (r • ι v)} := by
    refine measurableSet_le measurable_const ?_
    simpa only [one_mul] using hc.measurable_indicator_sphere ι he
      (continuous_const (y := (1 : ℝ))) r
  rw [polarMean_eq_integral, ← integral_div, ofReal_integral_eq_lintegral_ofReal
    (hFi.div_const _) (.of_forall fun v => div_nonneg (hF0 v) hζ1.le)]
  refine (setLIntegral_mono' hm fun v hv => ENNReal.ofReal_le_ofReal ?_).trans
    (setLIntegral_le_lintegral _ _)
  have h1 := hv.trans (hc.antitoneOn_jacobianAt he hR hRic0 (v := ι v) (by simp) hu.1
    (hu.1.trans hu.2) hu.2.le)
  beta_reduce at h1
  have hd : u • ι v ∈ segmentDomain e := by
    by_contra hd
    rw [indicator_of_notMem hd] at h1
    exact hζ1.not_ge h1
  rw [indicator_of_mem hd] at h1
  rw [show F v = _ from indicator_of_mem hd _, le_div_iff₀ hζ1]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

private theorem intervalIntegrable_sqrt_polarMean (hRic : RicciFlat (𝓡 7) M)
    (he : IsExpAt (𝓡 7) p e) (hc : HasCutLocus e) (hR : HasRiccati e) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun u => √(polarMean e ι (fun x : M => nablaRiemannNorm (𝓡 7) x ^ 2) u))
      volume 0 r := by
  have h1 : IntervalIntegrable (polarMean e ι fun x : M => nablaRiemannNorm (𝓡 7) x ^ 2)
      volume 0 r := hc.intervalIntegrable_rayMean ι he (by norm_num) hR
    (ricciNonneg_of_ricciFlat hRic) (continuous_nablaRiemannNorm.pow 2) hr
  refine (intervalIntegrable_const (c := (1 : ℝ)).add h1).mono_fun
    (Real.continuous_sqrt.comp_aestronglyMeasurable h1.def'.aestronglyMeasurable)
    (.of_forall fun u => ?_)
  have h2 : 0 ≤ polarMean e ι (fun x : M => nablaRiemannNorm (𝓡 7) x ^ 2) u :=
    rayMean_nonneg ι (fun _ => sq_nonneg _) u
  beta_reduce
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (add_nonneg zero_le_one h2), Real.sqrt_le_left (by positivity)]
  nlinarith

/-- The quotient of the volume densities at the distance `r`, extended by `0`. -/
private def densityAt (e : TangentSpace (𝓡 7) p → M)
    (ι : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) p) (r : ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) : ℝ :=
  (segmentDomain e).indicator (jacobianAt (𝓡 7) e) (r • ι v)

omit [CompleteSpace M] [IsRiemannianManifold (𝓡 7) M] in
private theorem measurable_densityAt (he : IsExpAt (𝓡 7) p e) (hc : HasCutLocus e) (r : ℝ) :
    Measurable (densityAt e ι r) := by
  have h := hc.measurable_indicator_sphere ι he (continuous_const (y := (1 : ℝ))) r
  simp only [one_mul] at h
  exact h

omit [IsManifold (𝓡 7) ∞ M] [IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
    fun x : M => TangentSpace (𝓡 7) x] [IsRiemannianManifold (𝓡 7) M] [MeasurableSpace M]
  [BorelSpace M] [CompleteSpace M] in
private theorem densityAt_nonneg (r : ℝ) (v : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :
    0 ≤ densityAt e ι r v := indicator_nonneg (fun _ _ => jacobianAt_nonneg e _) _

omit [CompleteSpace M] in
private theorem densityAt_le_one (hRic : RicciFlat (𝓡 7) M) (he : IsExpAt (𝓡 7) p e)
    (hc : HasCutLocus e) (hR : HasRiccati e) {r : ℝ} (hr : 0 < r)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) : densityAt e ι r v ≤ 1 :=
  hc.indicator_jacobianAt_le_one he hR (ricciNonneg_of_ricciFlat hRic) (by simp) hr

omit [CompleteSpace M] in
private theorem one_sub_polarMean_eq (hRic : RicciFlat (𝓡 7) M) (he : IsExpAt (𝓡 7) p e)
    (hc : HasCutLocus e) (hR : HasRiccati e) {r : ℝ} (hr : 0 < r) :
    1 - polarMean e ι (fun _ => 1) r = ∫ v, (1 - densityAt e ι r v) ∂dirMeasure := by
  have hxi : Integrable (densityAt e ι r) dirMeasure :=
    Integrable.of_bound (C := 1) (measurable_densityAt he hc r).aestronglyMeasurable
      (.of_forall fun v => by
        rw [Real.norm_of_nonneg (densityAt_nonneg r v)]
        exact densityAt_le_one hRic he hc hR hr v)
  rw [integral_sub (integrable_const _) hxi, integral_const, probReal_univ, one_smul,
    polarMean_eq_integral]
  simp only [one_mul, densityAt]

omit [IsRiemannianManifold (𝓡 7) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] in
private theorem measurable_sqrt_bilinNormSq :
    Measurable fun v : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
      √(bilinNormSq (jacobiAt (𝓡 7) p (ι v))) := by
  simp only [bilinNormSq_jacobiAt_map]
  refine (Real.continuous_sqrt.comp ?_).measurable
  fun_prop

omit [IsRiemannianManifold (𝓡 7) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] in
private theorem integral_bilinNormSq (hRic : RicciFlat (𝓡 7) M) :
    ∫ v, √(bilinNormSq (jacobiAt (𝓡 7) p (ι v))) ^ 2 ∂dirMeasure =
      riemannNorm (𝓡 7) p ^ 2 / 42 := by
  simp only [Real.sq_sqrt (bilinNormSq_nonneg _)]
  exact average_bilinNormSq_jacobiAt hRic p ι

/-- **Lemma 6.10 with a free constant** `g'`. The hypothesis `hG` is the inequality of Lemma 6.9
with `g'` in place of `g₀`. -/
theorem lemma_6_10_of_le (hRic : RicciFlat (𝓡 7) M) (hK : 0 < riemannNorm (𝓡 7) p)
    (he : IsExpAt (𝓡 7) p e) (hc : HasCutLocus e) (hR : HasRiccati e) {r ζ g' : ℝ}
    (hr : 0 < r) (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    (hG : ∀ t ∈ Ioo 0 r, ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) *
      √(polarMean e ι (fun x : M => nablaRiemannNorm (𝓡 7) x ^ 2) u) ≤
        3 / 4 * t ^ 4 * √(g' * riemannNorm (𝓡 7) p ^ 3)) :
    defectBound g' ζ (1 - polarMean e ι (fun _ => 1) r) (r * √(riemannNorm (𝓡 7) p)) ≤
      1 - polarMean e ι (fun _ => 1) r := by
  have hζ1 : 0 < 1 - ζ := sub_pos.2 hζ.2
  have hh : Measurable (Function.uncurry fun (v : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1)
      (u : ℝ) => nablaRiemannNorm (𝓡 7) (e (u • ι v))) :=
    (continuous_nablaRiemannNorm.comp (he.continuous_polarMap ι)).measurable
  have key := integral_sq_le_of_riccati_mean hr hζ (Real.sqrt_nonneg (3 / 20))
    (measurable_densityAt (ι := ι) he hc r) (densityAt_nonneg r)
    (densityAt_le_one hRic he hc hR hr) (one_sub_polarMean_eq hRic he hc hR hr)
    (measurable_sqrt_bilinNormSq (ι := ι)) (fun _ => Real.sqrt_nonneg _)
    (integral_bilinNormSq hRic)
    (c := riemannNorm (𝓡 7) p ^ 2 / 5) (fun v => (Real.sq_sqrt (bilinNormSq_nonneg _)).trans_le
      (bilinNormSq_jacobiAt_le hRic (by simp)))
    hh (fun _ _ => Real.sqrt_nonneg _) (rayMean_nonneg ι fun _ => sq_nonneg _)
    (fun u hu => lintegral_nablaRiemannNorm_le hRic he hc hR hζ1 hu)
    (intervalIntegrable_sqrt_polarMean hRic he hc hR hr) hG (fun v hxv => ?_)
  · rw [defectBound_eq hK]
    exact (mul_le_mul_of_nonneg_left key hζ1.le).trans_eq (mul_div_cancel₀ _ hζ1.ne')
  · have hd : r • ι v ∈ segmentDomain e := by
      by_contra hd
      rw [densityAt, indicator_of_notMem hd] at hxv
      exact hζ1.not_ge hxv
    rw [show densityAt e ι r v = jacobianAt (𝓡 7) e (r • ι v) from indicator_of_mem hd _]
    exact lintegral_sq_le_neg_log hRic he hc hR (by simp) hr hd

/-- **Lemma 6.10.** `Φ = defectBound g₀`. -/
theorem lemma_6_10 [ConnectedSpace M]
    (hRic : RicciFlat (𝓡 7) M) {p₀ : M} (hK : 0 < riemannNorm (𝓡 7) p₀)
    (hmax : ∀ x : M, riemannNorm (𝓡 7) x ≤ riemannNorm (𝓡 7) p₀)
    {e : TangentSpace (𝓡 7) p₀ → M} (he : IsExpAt (𝓡 7) p₀ e)
    (ι : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) p₀) {r ζ : ℝ} (hr : 0 < r)
    (hζ : ζ ∈ Ioo (0 : ℝ) 1) (_hD : 1 - polarMean e ι (fun _ => 1) r < 5 * ζ / 42) :
    defectBound g₀ ζ (1 - polarMean e ι (fun _ => 1) r) (r * √(riemannNorm (𝓡 7) p₀)) ≤
      1 - polarMean e ι (fun _ => 1) r := by
  have hc := he.hasCutLocus
  have hR := he.hasRiccati
  exact lemma_6_10_of_le hRic hK he hc hR hr hζ fun t ht =>
    lemma_6_9 hRic hK hmax he ι ht.1

end RicciFlat
