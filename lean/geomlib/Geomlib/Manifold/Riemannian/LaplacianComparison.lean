/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Comparison
import Geomlib.Spectral.Gradient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The comparison of the Laplacian of the distance

On a closed manifold with `Ric ≥ 0` the distance `d` to a point `p` satisfies `Δd ≤ (n - 1) / d` in
the sense of distributions: `-∫ (n - 1) / d · u ≤ ∫ ⟪∇u, ∇d⟫` for the Lipschitz functions `u ≥ 0`.
In polar coordinates this is an inequality on each ray from `p`, because the volume density does not
increase there. The exponential map `e` at `p` with the properties `HasCutLocus e` and
`HasRiccati e` is an argument.

## Main statements

* `neg_integral_mul_le_integral_deriv`: the inequality on one ray.
* `HasCutLocus.integrable_div_dist_mul`: `(n - 1) / d · u` is integrable for `n ≥ 2`.
* `HasCutLocus.neg_integral_le_dirichlet`: the comparison of the Laplacian.
-/

open Set Filter Module Bundle MeasureTheory Metric MetricMeasure
open scoped Manifold Topology ContDiff ENNReal NNReal

noncomputable section

/-- **The inequality on one ray**: `F ≥ 0` is Lipschitz, and the density `j ≥ 0` does not
increase. -/
theorem neg_integral_mul_le_integral_deriv {F j : ℝ → ℝ} {c : ℝ} {m : ℕ} (hc : 0 < c)
    (hm : 1 ≤ m) (hF : ∃ K, LipschitzWith K F) (hF0 : ∀ t, 0 ≤ F t)
    (hj : AntitoneOn j (Ioo 0 c)) (hj0 : ∀ t ∈ Ioo 0 c, 0 ≤ j t ∧ j t ≤ 1) :
    -∫ t in Ioo 0 c, m * t ^ (m - 1) * j t * F t ≤ ∫ t in Ioo 0 c, t ^ m * j t * deriv F t := by
  obtain ⟨K, hF⟩ := hF
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => t ^ m) t = m * t ^ (m - 1) := fun t => by simp
  have hjm : AEStronglyMeasurable j (volume.restrict (Ioo 0 c)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hj).aestronglyMeasurable
  have hjb : ∀ᵐ t ∂volume.restrict (Ioo 0 c), ‖j t‖ ≤ 1 :=
    (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht => by
      rw [Real.norm_of_nonneg (hj0 t ht).1]
      exact (hj0 t ht).2)
  have hac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval F a b := fun a b =>
    LipschitzOnWith.absolutelyContinuousOnInterval (K := K) hF.lipschitzOnWith
  have hdF : ∀ a b : ℝ, IntervalIntegrable (deriv F) volume a b := fun a b =>
    (hac a b).intervalIntegrable_deriv
  -- the two terms of the derivative of `t ^ m F(t)`
  have h1 : ∀ a b : ℝ, IntervalIntegrable (fun t => m * t ^ (m - 1) * F t) volume a b := fun a b =>
    (Continuous.mul (by fun_prop) hF.continuous).intervalIntegrable a b
  have h2 : ∀ a b : ℝ, IntervalIntegrable (fun t => t ^ m * deriv F t) volume a b := fun a b =>
    (hdF a b).continuousOn_mul (by fun_prop)
  have h3 : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume 0 c →
      IntegrableOn (fun t => f t * j t) (Ioo 0 c) := fun {f} hf => by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le] at hf
    exact Integrable.mul_bdd (c := 1) hf hjm hjb
  have h4 := h3 (h1 0 c)
  have h5 := h3 (h2 0 c)
  have key := intervalIntegral_mul_antitoneOn_nonpos
    (g := fun t => -(m * t ^ (m - 1) * F t + t ^ m * deriv F t)) (θ := j) hc.le
    ((h1 0 c).add (h2 0 c)).neg (fun t ht => ?_) hj (fun t ht => (hj0 t ht).1) ?_
  · have h6 : ∀ t, -(m * t ^ (m - 1) * F t + t ^ m * deriv F t) * j t =
        -(m * t ^ (m - 1) * F t * j t) - t ^ m * deriv F t * j t := fun t => by ring
    simp only [h6] at key
    have h7 : IntegrableOn (fun t => -(m * t ^ (m - 1) * F t * j t)) (Ioo 0 c) := h4.neg
    rw [intervalIntegral.integral_of_le hc.le, integral_Ioc_eq_integral_Ioo,
      integral_sub h7 h5, integral_neg, sub_nonpos] at key
    refine Eq.trans_le ?_ (key.trans_eq ?_)
    · exact congrArg Neg.neg (integral_congr_ae (.of_forall fun t => by ring))
    · exact integral_congr_ae (.of_forall fun t => by ring)
  · have h6 := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub (a := 0) (b := t)
      (f := fun t : ℝ => t ^ m)
      ((contDiff_id.pow m).contDiffOn.absolutelyContinuousOnInterval) (hac 0 t)
    simp only [hd] at h6
    rw [intervalIntegral.integral_neg, h6, zero_pow (by omega), zero_mul, sub_zero]
    exact neg_nonpos.2 (mul_nonneg (pow_nonneg ht.1 m) (hF0 t))
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le]
    refine (h4.add h5).neg.congr (.of_forall fun t => ?_)
    simp only [Pi.neg_apply, Pi.add_apply]
    ring

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M]
  {p : M} {e : TangentSpace (𝓡 n) p → M}

/-- The geodesic with the initial velocity `v`, `|v| = 1`, is Lipschitz with the constant `1`. -/
theorem IsExpAt.lipschitzWith_ray (he : IsExpAt (𝓡 n) p e) {v : TangentSpace (𝓡 n) p}
    (hv : ‖v‖ = 1) : LipschitzWith 1 fun t : ℝ => e (t • v) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [NNReal.coe_one, one_mul]
  rcases le_total s t with h | h
  · have h1 := he.dist_le v h
    rwa [hv, mul_one, ← abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm] at h1
  · have h1 := he.dist_le v h
    rwa [hv, mul_one, ← abs_of_nonneg (sub_nonneg.2 h), dist_comm] at h1

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p)

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M]
  [BorelSpace M] [CompactSpace M] in
private theorem norm_map_sphere' (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ‖ι v‖ = 1 := by
  simp

omit [MeasurableSpace M] [BorelSpace M] in
/-- On a compact manifold no geodesic is minimal beyond the diameter. -/
private theorem indicator_eq_zero_of_diam_lt (he : IsExpAt (𝓡 n) p e) {v : TangentSpace (𝓡 n) p}
    (hv : ‖v‖ = 1) {t : ℝ} (ht : diam (univ : Set M) < t) :
    (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (t • v) = 0 := by
  refine indicator_of_notMem (fun h => ?_) _
  have h1 := he.dist_eq h
  rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (diam_nonneg.trans ht.le)] at h1
  have h2 := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ p) (mem_univ (e (t • v)))
  linarith

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The function `(n - 1) / d · u` in polar coordinates. -/
private theorem polarDensity_mul_div_dist (he : IsExpAt (𝓡 n) p e) (hn : 2 ≤ n) (u : M → ℝ)
    {z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ} (hz : 0 < z.2) :
    polarDensity e ι z * ((n - 1) / dist (polarMap e ι z) p * u (polarMap e ι z)) =
      (n - 1 : ℕ) * z.2 ^ (n - 1 - 1) *
        (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (z.2 • ι z.1) * u (e (z.2 • ι z.1)) := by
  rw [polarDensity, polarMap]
  by_cases h : z.2 • ι z.1 ∈ segmentDomain e
  · rw [dist_comm, he.dist_eq h, norm_smul, norm_map_sphere', mul_one, Real.norm_of_nonneg hz.le]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have h1 : k + 2 - 1 = k + 1 := by omega
    rw [h1, Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp
    ring
  · rw [indicator_of_notMem h]
    ring

variable (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e) (hn : 2 ≤ n) (hR : HasRiccati e)
  (hRic : RicciNonneg (𝓡 n) M)

include hc he hn hR hRic in
/-- **`(n - 1) / d · u` is integrable** for a continuous function `u` and `n ≥ 2`. -/
theorem HasCutLocus.integrable_div_dist_mul {u : M → ℝ} (hu : Continuous u) :
    Integrable (fun x => (n - 1) / dist x p * u x) (vol n M) := by
  let ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).equiv
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)) (Equiv.refl _)
  have hf : Measurable fun x => (n - 1) / dist x p * u x := by
    have h1 : Measurable fun x : M => dist x p := (continuous_id.dist continuous_const).measurable
    exact (h1.const_div _).mul hu.measurable
  rw [hc.integrable_polar_iff he (by omega) ι hf.aestronglyMeasurable]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  set D : ℝ := diam (univ : Set M) + 1 with hD
  have hD0 : 0 < D := add_pos_of_nonneg_of_pos diam_nonneg one_pos
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hm : Measurable fun z => polarDensity e ι z * ((n - 1) / dist (polarMap e ι z) p *
      u (polarMap e ι z)) :=
    (hc.measurable_polarDensity he ι).mul (hf.comp (he.continuous_polarMap ι).measurable)
  have h0 : ∀ᵐ z ∂σ.prod (volume.restrict (Ioi (0 : ℝ))), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have h1 : σ.prod (volume.restrict (Ioo (0 : ℝ) D)) =
      (σ.prod (volume.restrict (Ioi (0 : ℝ)))).restrict (univ ×ˢ Ioo 0 D) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 Ioo_subset_Ioi_self]
  refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := univ ×ˢ Ioo 0 D) ?_ ?_
  · rw [IntegrableOn, ← h1]
    refine Integrable.of_bound hm.aestronglyMeasurable ((n - 1 : ℕ) * D ^ (n - 1 - 1) * |C|) ?_
    have h2 : ∀ᵐ z ∂σ.prod (volume.restrict (Ioo (0 : ℝ) D)), z.2 ∈ Ioo 0 D :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h2] with z hz
    have hv := norm_map_sphere' ι z.1
    have h3 := hc.indicator_jacobianAt_le_one he hR hRic hv hz.1
    have h4 : 0 ≤ (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (z.2 • ι z.1) :=
      indicator_nonneg (fun _ _ => jacobianAt_nonneg e _) _
    have hz0 := hz.1.le
    rw [polarDensity_mul_div_dist ι he hn u hz.1, norm_mul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (n - 1 : ℕ) * D ^ (n - 1 - 1) * 1 * |C| := by
          gcongr
          · exact hz.2.le
          · exact (hC _ (mem_univ _)).trans (le_abs_self C)
      _ = _ := by rw [mul_one]
  · filter_upwards [h0] with z hz hz'
    have h2 : D ≤ z.2 := by
      by_contra h
      exact hz' ⟨mem_univ _, hz, not_le.1 h⟩
    rw [polarDensity_mul_div_dist ι he hn u hz, indicator_eq_zero_of_diam_lt he
      (norm_map_sphere' ι z.1) (by linarith), mul_zero, zero_mul]

include hc he hn hR hRic in
/-- **The comparison of the Laplacian**: `Δd ≤ (n - 1) / d` in the sense of distributions, for the
distance `d` to `p` on a closed manifold with `Ric ≥ 0`. -/
theorem HasCutLocus.neg_integral_le_dirichlet {u : M → ℝ} (hu : ∃ K, LipschitzWith K u)
    (h0 : ∀ x, 0 ≤ u x) :
    -∫ x, (n - 1) / dist x p * u x ∂vol n M ≤ dirichlet (vol n M) u fun x => dist x p := by
  obtain ⟨K, hu⟩ := hu
  have hn0 : 0 < n := by omega
  let ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).equiv
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)) (Equiv.refl _)
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hd : LipschitzWith 1 fun x : M => dist x p := LipschitzWith.dist_left p
  set D : ℝ := diam (univ : Set M) + 1 with hD
  have hD0 : 0 < D := add_pos_of_nonneg_of_pos diam_nonneg one_pos
  have hpos : ∀ᵐ z ∂σ.prod (volume.restrict (Ioi (0 : ℝ))), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  -- the functions on the rays
  let F : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℝ := fun v t => u (e (t • ι v))
  let q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℝ := fun v t =>
    (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (t • ι v)
  let A : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ := fun z =>
    (n - 1 : ℕ) * z.2 ^ (n - 1 - 1) * q z.1 z.2 * F z.1 z.2
  let B : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ := fun z =>
    z.2 ^ (n - 1) * q z.1 z.2 * deriv (F z.1) z.2
  -- the left side in polar coordinates
  have hi1 := hc.integrable_div_dist_mul he hn hR hRic hu.continuous
  have hA : (fun z => polarDensity e ι z * ((n - 1) / dist (polarMap e ι z) p *
      u (polarMap e ι z))) =ᵐ[σ.prod (volume.restrict (Ioi (0 : ℝ)))] A := by
    filter_upwards [hpos] with z hz using polarDensity_mul_div_dist ι he hn u hz
  have hAi : Integrable A (σ.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    ((hc.integrable_polar_iff he hn0 ι hi1.aestronglyMeasurable).1 hi1).congr hA
  -- the right side in polar coordinates
  have hi2 := hu.integrable_inner_gradAt (n := n) hd
  have hae : ∀ᵐ z ∂σ.prod (volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (polarDensity e ι z) ≠ 0 →
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) u (polarMap e ι z) ∧
        MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun x => dist x p) (polarMap e ι z) := by
    have h1 := (hu.ae_mdifferentiableAt_vol (n := n)).and (hd.ae_mdifferentiableAt_vol (n := n))
    rw [← hc.map_polarMeasure he hn0 ι] at h1
    exact (ae_withDensity_iff (hc.measurable_polarDensity he ι).ennreal_ofReal).1
      (ae_of_ae_map (he.continuous_polarMap ι).measurable.aemeasurable h1)
  have hB : (fun z => polarDensity e ι z * inner ℝ (gradAt (𝓡 n) u (polarMap e ι z))
      (gradAt (𝓡 n) (fun x => dist x p) (polarMap e ι z))) =ᵐ[
        σ.prod (volume.restrict (Ioi (0 : ℝ)))] B := by
    filter_upwards [hpos, hae] with z hz h1
    by_cases h2 : z.2 • ι z.1 ∈ segmentDomain e
    · have h3 : 0 < polarDensity e ι z := by
        rw [polarDensity, indicator_of_mem h2]
        exact mul_pos (pow_pos hz _) (hc.jacobian_pos _ h2)
      obtain ⟨h4, h5⟩ := h1 (ENNReal.ofReal_pos.2 h3).ne'
      have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => e (t • ι z.1)) z.2 :=
        (he.isGeodesic (ι z.1)).1.mdifferentiableAt (by simp)
      have h6 := hc.mvfderiv_dist he (norm_map_sphere' ι z.1) hz h2 h5
        (gradAt (𝓡 n) u (e (z.2 • ι z.1)))
      have h7 := (hasDerivAt_comp_velocity (γ := fun t : ℝ => e (t • ι z.1)) (t := z.2) h4 hγ).deriv
      have h8 : (inner ℝ (gradAt (𝓡 n) u (polarMap e ι z))
          (gradAt (𝓡 n) (fun x => dist x p) (polarMap e ι z)) : ℝ) = deriv (F z.1) z.2 := by
        rw [real_inner_comm, inner_gradAt]
        refine h6.trans ?_
        rw [real_inner_comm, inner_gradAt]
        exact h7.symm
      rw [h8]
      rfl
    · have h3 : q z.1 z.2 = 0 := indicator_of_notMem h2 _
      have h4 : polarDensity e ι z = 0 := by rw [polarDensity, indicator_of_notMem h2, mul_zero]
      simp only [B, h3, h4, mul_zero, zero_mul]
  have hBi : Integrable B (σ.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    ((hc.integrable_polar_iff he hn0 ι hi2.aestronglyMeasurable).1 hi2).congr hB
  rw [dirichlet_eq_integral_inner_gradAt (n := n) hu hd, hc.integral_polar he hn0 ι hi1,
    hc.integral_polar he hn0 ι hi2, integral_congr_ae hA, integral_congr_ae hB,
    integral_prod _ hAi, integral_prod _ hBi, ← integral_neg]
  refine integral_mono hAi.integral_prod_left.neg hBi.integral_prod_left fun v => ?_
  -- one ray
  have hv := norm_map_sphere' ι v
  have hq0 : ∀ t ∈ Ioi (0 : ℝ) \ Ioo 0 D, q v t = 0 := fun t ht => by
    refine indicator_eq_zero_of_diam_lt he hv ?_
    have h1 : D ≤ t := by
      by_contra h
      exact ht.2 ⟨ht.1, not_le.1 h⟩
    linarith
  have h1 := neg_integral_mul_le_integral_deriv (F := F v) (j := q v) (m := n - 1) hD0 (by omega)
    ⟨_, hu.comp (he.lipschitzWith_ray hv)⟩ (fun t => h0 _)
    ((hc.antitoneOn_jacobianAt he hR hRic hv).mono Ioo_subset_Ioi_self) fun t ht =>
      ⟨indicator_nonneg (fun _ _ => jacobianAt_nonneg e _) _,
        hc.indicator_jacobianAt_le_one he hR hRic hv ht.1⟩
  have h2 : ∫ t in Ioi (0 : ℝ), A (v, t) = ∫ t in Ioo 0 D, A (v, t) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
      fun t ht => by simp only [A, hq0 t ht, mul_zero, zero_mul]
  have h3 : ∫ t in Ioi (0 : ℝ), B (v, t) = ∫ t in Ioo 0 D, B (v, t) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
      fun t ht => by simp only [B, hq0 t ht, mul_zero, zero_mul]
  beta_reduce
  rw [h2, h3]
  exact h1

end
