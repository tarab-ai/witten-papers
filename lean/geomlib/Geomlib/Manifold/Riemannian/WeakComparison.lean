/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.AntitoneParts
import Geomlib.Manifold.Riemannian.BishopGromov
import Geomlib.Manifold.Riemannian.GradientMean
import Geomlib.Spectral.Gradient

/-!
# The maximum principle with the Green function in a ball

Let `M` be a complete manifold with `Ric ≥ 0`, and let `d_o` be the distance to a point `o`. The
function `d_o²` is not smooth at the cut locus of `o`, but its Laplacian is at most `2n` in the weak
sense: this is partial integration along the geodesics from `o`. So `u - a d_o²` can be used in
place of a smooth function `u` in the comparison theorem with the Green function, and its maximum
can be taken over a ball that is not the whole manifold.

## Main statements

* `HasCutLocus.integral_inner_gradAt_dist`: the integral of `w(d_p) ⟪∇f, ∇d_p⟫` in polar
  coordinates.
* `HasCutLocus.neg_integral_dist_mul_inner_gradAt_le`: `Δ d_p² ≤ 2n` in the weak sense.
* `HasCutLocus.integral_truncGreen_mul_laplaceAt_le`: `∫ G_s Δu ≤ 2na ∫ G_s`, if `u - a d_o²`
  attains its maximum in the ball of radius `s` round `p` at `p`.
* `HasCutLocus.integral_cube_sub_mul_sqrt_rayMean_nabla_le_of_ball`: a bound for the means of
  `|∇T|²` over the distance spheres round such a maximum for `u = |T|²`.
-/

open Set Filter Module Bundle MeasureTheory Metric MetricMeasure CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M]
  [MeasurableSpace M] [BorelSpace M]
  {p : M} {e : TangentSpace (𝓡 n) p → M}
  (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p)

/-- A property of almost all points, in polar coordinates inside the cut locus. -/
theorem HasCutLocus.ae_polar (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e) (hn : 0 < n)
    {q : M → Prop} (hq : ∀ᵐ x ∂vol n M, q x) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
      (volume.restrict (Ioi (0 : ℝ))), z.2 • ι z.1 ∈ segmentDomain e → q (e (z.2 • ι z.1)) := by
  rw [← hc.map_polarMeasure he hn ι] at hq
  have h1 := (ae_withDensity_iff (hc.measurable_polarDensity he ι).ennreal_ofReal).1
    (ae_of_ae_map (he.continuous_polarMap ι).measurable.aemeasurable hq)
  have h0 : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
      (volume.restrict (Ioi (0 : ℝ))), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [h0, h1] with z hz h2 hd
  refine h2 (ENNReal.ofReal_pos.2 ?_).ne'
  rw [polarDensity, indicator_of_mem hd]
  exact mul_pos (pow_pos hz _) (hc.jacobian_pos _ hd)

/-- A property of almost all real numbers holds for the distances of almost all points. -/
theorem HasCutLocus.ae_dist (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e) (hn : 0 < n)
    {q : ℝ → Prop} (hq : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), q t) :
    ∀ᵐ x ∂vol n M, q (dist x p) := by
  let ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).equiv
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)) (Equiv.refl _)
  -- a measurable set of measure zero that contains the exceptions
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hq)
  have h1 : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
      (volume.restrict (Ioi (0 : ℝ))), 0 < z.2 ∧ z.2 ∉ N :=
    Measure.quasiMeasurePreserving_snd.ae (p := fun t : ℝ => 0 < t ∧ t ∉ N)
      ((ae_restrict_mem measurableSet_Ioi).and (measure_eq_zero_iff_ae_notMem.1 hN0))
  have hd : Measurable fun x : M => dist x p := (continuous_id.dist continuous_const).measurable
  have h2 : ∀ᵐ x ∂vol n M, dist x p ∉ N := by
    rw [← hc.map_polarMeasure he hn ι]
    refine (ae_map_iff (he.continuous_polarMap ι).measurable.aemeasurable (hd hNm).compl).2
      ((ae_withDensity_iff (hc.measurable_polarDensity he ι).ennreal_ofReal).2 ?_)
    filter_upwards [h1] with z hz hz0
    have hdom : z.2 • ι z.1 ∈ segmentDomain e := by
      by_contra h
      rw [polarDensity, indicator_of_notMem h, mul_zero, ENNReal.ofReal_zero] at hz0
      exact hz0 rfl
    have h3 : dist (polarMap e ι z) p = z.2 := by
      rw [dist_comm, polarMap, he.dist_eq hdom, norm_smul, ι.norm_map,
        norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hz.1.le]
    exact fun h => hz.2 (h3 ▸ h)
  exact h2.mono fun x hx => by_contra fun h => hx (hN h)

/-- The gradient of a function of the distance, almost everywhere. -/
theorem HasCutLocus.ae_gradAt_comp_dist (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hn : 0 < n) {ψ w : ℝ → ℝ} (hψ : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt ψ (w t) t) :
    ∀ᵐ x ∂vol n M, gradAt (𝓡 n) (fun y => ψ (dist y p)) x =
      w (dist x p) • gradAt (𝓡 n) (fun y => dist y p) x := by
  filter_upwards [hc.ae_dist he hn hψ, (LipschitzWith.dist_left p).ae_mdifferentiableAt_vol
    (n := n)] with x h1 h2
  rw [gradAt_comp (u := fun y => dist y p) h1.differentiableAt h2, h1.deriv]

/-- **The derivative along the geodesics from `p`, integrated**: for a weight `w` the integral of
`w(d_p) ⟪∇f, ∇d_p⟫` in polar coordinates. -/
theorem HasCutLocus.integral_inner_gradAt_dist (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hn : 0 < n) {f : M → ℝ} {w : ℝ → ℝ}
    (hf : ∀ᵐ x ∂vol n M, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hi : Integrable (fun x => w (dist x p) *
      ⟪gradAt (𝓡 n) f x, gradAt (𝓡 n) (fun y => dist y p) x⟫) (vol n M)) :
    Integrable (fun z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ =>
        z.2 ^ (n - 1) * w z.2 * deriv (fun t => f (e (t • ι z.1))) z.2 *
          (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (z.2 • ι z.1))
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod (volume.restrict (Ioi 0))) ∧
      ∫ x, w (dist x p) * ⟪gradAt (𝓡 n) f x, gradAt (𝓡 n) (fun y => dist y p) x⟫ ∂vol n M =
        ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (∫ t in Ioi (0 : ℝ),
          t ^ (n - 1) * w t * deriv (fun t => f (e (t • ι v))) t *
            (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (t • ι v))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have h0 : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
      (volume.restrict (Ioi (0 : ℝ))), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have hae : (fun z => polarDensity e ι z * (w (dist (polarMap e ι z) p) *
      ⟪gradAt (𝓡 n) f (polarMap e ι z), gradAt (𝓡 n) (fun y => dist y p) (polarMap e ι z)⟫)) =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod (volume.restrict (Ioi 0))]
      fun z => z.2 ^ (n - 1) * w z.2 * deriv (fun t => f (e (t • ι z.1))) z.2 *
          (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (z.2 • ι z.1) := by
    filter_upwards [h0, hc.ae_polar ι he hn hf, hc.ae_polar ι he hn
      ((LipschitzWith.dist_left p).ae_mdifferentiableAt_vol (n := n))] with z hz h1 h2
    by_cases hd : z.2 • ι z.1 ∈ segmentDomain e
    · have hv : ‖ι z.1‖ = 1 := by simp
      have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => e (t • ι z.1)) z.2 :=
        (he.isGeodesic (ι z.1)).1.mdifferentiableAt (by simp)
      have h3 : dist (e (z.2 • ι z.1)) p = z.2 := by
        rw [dist_comm, he.dist_eq hd, norm_smul, hv, mul_one, Real.norm_of_nonneg hz.le]
      have h4 : ⟪gradAt (𝓡 n) f (e (z.2 • ι z.1)),
          gradAt (𝓡 n) (fun y => dist y p) (e (z.2 • ι z.1))⟫ =
            deriv (fun t => f (e (t • ι z.1))) z.2 := by
        rw [real_inner_comm, inner_gradAt, hc.mvfderiv_dist he hv hz hd (h2 hd), real_inner_comm,
          inner_gradAt]
        exact (hasDerivAt_comp_velocity (γ := fun t : ℝ => e (t • ι z.1)) (t := z.2) (h1 hd)
          hγ).deriv.symm
      rw [polarDensity, polarMap, h3, h4]
      ring
    · rw [polarDensity, indicator_of_notMem hd]
      ring
  have h1 := ((hc.integrable_polar_iff he hn ι hi.aestronglyMeasurable).1 hi).congr hae
  refine ⟨h1, ?_⟩
  rw [hc.integral_polar he hn ι hi, integral_congr_ae hae, integral_prod _ h1]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The function `f` along a geodesic from `p` is Lipschitz, if `f` is Lipschitz. -/
theorem LipschitzWith.comp_isExpAt {K : ℝ≥0} {f : M → ℝ} (hf : LipschitzWith K f)
    (he : IsExpAt (𝓡 n) p e) {v : TangentSpace (𝓡 n) p} (hv : ‖v‖ = 1) :
    LipschitzWith K fun t : ℝ => f (e (t • v)) := by
  have h1 : LipschitzWith 1 fun t : ℝ => e (t • v) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total a b with h | h
    · have := he.dist_le v h
      rwa [hv, mul_one, ← abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm] at this
    · have := he.dist_le v h
      rwa [hv, mul_one, ← abs_of_nonneg (sub_nonneg.2 h), dist_comm] at this
  simpa only [mul_one, Function.comp_def] using hf.comp h1

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M]
  [BorelSpace M] in
/-- The gradient of a function vanishes at a minimum. -/
private theorem gradAt_eq_zero_of_nonneg {φ : M → ℝ} (h0 : ∀ x, 0 ≤ φ x) {x : M} (hx : φ x = 0) :
    gradAt (𝓡 n) φ x = 0 := by
  have h1 : IsLocalExtr φ x := .inl (.of_forall fun y => hx.trans_le (h0 y))
  rw [← norm_eq_zero, norm_gradAt, h1.mvfderiv_eq_zero (I := 𝓡 n), norm_zero]

/-- **The Laplacian of the square of the distance is at most `2n` in the weak sense**, on a complete
manifold with `Ric ≥ 0`: `∫ ⟪∇φ, ∇d_p²⟫ ≥ -2n ∫ φ` for all Lipschitz functions `φ ≥ 0` with compact
support. -/
theorem HasCutLocus.neg_integral_dist_mul_inner_gradAt_le [CompleteSpace M] (hc : HasCutLocus e)
    (he : IsExpAt (𝓡 n) p e) (hn : 0 < n) (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M)
    {K : ℝ≥0} {φ : M → ℝ} (hφ : LipschitzWith K φ) (h0 : ∀ x, 0 ≤ φ x) (hs : HasCompactSupport φ) :
    Integrable (fun x => 2 * dist x p * ⟪gradAt (𝓡 n) φ x, gradAt (𝓡 n) (fun y => dist y p) x⟫)
        (vol n M) ∧
      -∫ x, 2 * dist x p * ⟪gradAt (𝓡 n) φ x, gradAt (𝓡 n) (fun y => dist y p) x⟫ ∂vol n M ≤
        2 * n * ∫ x, φ x ∂vol n M := by
  let ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).equiv
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)) (Equiv.refl _)
  -- a ball that contains the support
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 < b ∧ ∀ x, b ≤ dist x p → φ x = 0 := by
    obtain ⟨b, hb⟩ := hs.isCompact.isBounded.subset_ball p
    refine ⟨max b 1, one_pos.trans_le (le_max_right _ _), fun x hx => ?_⟩
    by_contra h
    exact ((mem_ball.1 (hb (subset_tsupport φ h))).trans_le (le_max_left _ _)).not_ge hx
  have hgi : Integrable (fun x => 2 * dist x p *
      ⟪gradAt (𝓡 n) φ x, gradAt (𝓡 n) (fun y => dist y p) x⟫) (vol n M) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := closedBall p b)
      fun x hx => ?_).1 ?_
    · by_contra h
      rw [mem_closedBall, not_le] at h
      exact hx (by
        beta_reduce
        rw [gradAt_eq_zero_of_nonneg h0 (hb x h.le), inner_zero_left, mul_zero])
    · refine Measure.integrableOn_of_bounded (M := 2 * b * (K * 1)) (vol_closedBall_ne_top p b)
        (((continuous_id.dist continuous_const).const_mul 2).aestronglyMeasurable.mul
          (hφ.aestronglyMeasurable_inner_gradAt (LipschitzWith.dist_left p))) ?_
      refine (ae_restrict_iff' measurableSet_closedBall).2 (.of_forall fun x hx => ?_)
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul (mul_le_mul_of_nonneg_left hx zero_le_two)
        ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) (by positivity)
      exact mul_le_mul (hφ.norm_gradAt_le n x)
        (by simpa using (LipschitzWith.dist_left p).norm_gradAt_le n x) (norm_nonneg _) K.2
  refine ⟨hgi, ?_⟩
  have hφi : Integrable φ (vol n M) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := closedBall p b)
      fun x hx => ?_).1 ?_
    · by_contra h
      rw [mem_closedBall, not_le] at h
      exact hx (hb x h.le)
    · obtain ⟨C, -, hC⟩ := exists_forall_abs_le_of_dist_le n p hφ.continuous b
      exact Measure.integrableOn_of_bounded (M := C) (vol_closedBall_ne_top p b)
        hφ.continuous.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_closedBall).2 (.of_forall fun x hx => hC x hx))
  obtain ⟨h1, h2⟩ := hc.integral_inner_gradAt_dist ι he hn (w := fun t => 2 * t)
    (hφ.ae_mdifferentiableAt_vol (n := n)) hgi
  have h3 := (hc.integrable_polar_iff he hn ι hφ.continuous.aestronglyMeasurable).1 hφi
  rw [h2, hc.integral_polar he hn ι hφi, integral_prod _ h3, ← integral_neg, ← integral_const_mul]
  refine integral_mono h1.integral_prod_left.neg (h3.integral_prod_left.const_mul _) fun v => ?_
  -- one geodesic
  have hv : ‖ι v‖ = 1 := by simp
  set F : ℝ → ℝ := fun t => φ (e (t • ι v)) with hF
  set q : ℝ → ℝ := fun t => (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (t • ι v) with hq
  have hFL : LipschitzWith K F := hφ.comp_isExpAt he hv
  have hout : ∀ t, b < t → q t ≠ 0 → F t = 0 := fun t ht hqt => by
    have hd : t • ι v ∈ segmentDomain e := by
      by_contra h
      exact hqt (indicator_of_notMem h _)
    refine hb _ ?_
    rw [dist_comm, he.dist_eq hd, norm_smul, hv, mul_one, Real.norm_of_nonneg (hb0.trans ht).le]
    exact ht.le
  have hcut : ∀ {A : ℝ → ℝ}, (∀ t, b < t → A t = 0) →
      ∫ t in Ioi (0 : ℝ), A t = ∫ t in (0 : ℝ)..b, A t := fun {A} hA => by
    rw [intervalIntegral.integral_of_le hb0.le]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun t ht => hA t ?_)
    exact not_le.1 fun h => ht.2 ⟨ht.1, h⟩
  have key := (hFL.lipschitzOnWith.absolutelyContinuousOnInterval (a := 0)
    (b := b)).neg_integral_mul_deriv_mul_antitoneOn_le (W := fun t => 2 * t ^ n) (θ := q) hb0.le
      (fun t _ => h0 _) (by fun_prop) (fun t ht => by have := ht.1; positivity)
      (by simp [hn.ne']) ((hc.antitoneOn_jacobianAt he hR hRic hv).mono Ioo_subset_Ioi_self)
      (fun t _ => indicator_nonneg (fun _ _ => jacobianAt_nonneg e _) _)
      (fun t ht => hc.indicator_jacobianAt_le_one he hR hRic hv ht.1)
  beta_reduce
  rw [hcut fun t ht => ?_, hcut fun t ht => ?_, ← intervalIntegral.integral_const_mul]
  · refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
    · congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [hF, hq, Nat.add_sub_cancel]
      ring
    · refine intervalIntegral.integral_congr fun t _ => ?_
      have h4 : deriv (fun t : ℝ => 2 * t ^ n) t = 2 * (n * t ^ (n - 1)) := by
        rw [deriv_const_mul _ (differentiableAt_pow n), deriv_pow_field]
      simp only [h4, hF, hq, polarDensity, polarMap]
      ring
  · by_cases hqt : q t = 0
    · rw [polarDensity, show (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (t • ι v) = 0
        from hqt, mul_zero, zero_mul]
    · rw [show φ (polarMap e ι (v, t)) = 0 from hout t ht hqt, mul_zero]
  · by_cases hqt : q t = 0
    · rw [show (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (t • ι v) = 0 from hqt, mul_zero]
    · have h4 : IsLocalMin F t := .of_forall fun u => (hout t ht hqt).trans_le (h0 _)
      rw [show deriv (fun t => φ (e (t • ι v))) t = 0 from h4.deriv_eq_zero, mul_zero, zero_mul]

/-! ### The maximum of a function in a ball -/

/-- `∫ ⟪∇G, ∇f⟫ ≤ ∫ f(e(ε v)) dv` for the Green function `G`, cut off at the distance `ε`, if
`f ≥ 0` on the ball of radius `s`. -/
private theorem integral_inner_gradAt_truncGreen_le [CompleteSpace M] (hc : HasCutLocus e)
    (he : IsExpAt (𝓡 n) p e) (hn : 3 ≤ n) (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M)
    {f : M → ℝ} {s ε : ℝ} (hε : 0 < ε) (hεs : ε < s) (hfc : Continuous f)
    (hf : ∀ᵐ x ∂vol n M, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hac : ∀ v, ‖v‖ = 1 → AbsolutelyContinuousOnInterval (fun t => f (e (t • v))) ε s)
    (h0 : ∀ x, dist x p ≤ s → 0 ≤ f x)
    (hi : Integrable (fun x => ⟪gradAt (𝓡 n) f x,
      gradAt (𝓡 n) (fun y => truncGreen n s (max (dist y p) ε)) x⟫) (vol n M)) :
    ∫ x, ⟪gradAt (𝓡 n) f x, gradAt (𝓡 n) (fun y => truncGreen n s (max (dist y p) ε)) x⟫
        ∂vol n M ≤ ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (e (ε • ι v))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hn0 : 0 < n := by omega
  have hs := hε.trans hεs
  let w : ℝ → ℝ := (Ioo ε s).indicator fun t => -(t ^ (n - 1))⁻¹
  have hψ : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt (fun t => truncGreen n s (max t ε)) (w t) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Measure.ae_ne volume ε), ae_restrict_of_ae (Measure.ae_ne volume s)]
      with t h1 h2 h3 using hasDerivAt_truncGreen_max hn hs h1 h2 h3
  have hae : (fun x => ⟪gradAt (𝓡 n) f x,
      gradAt (𝓡 n) (fun y => truncGreen n s (max (dist y p) ε)) x⟫) =ᵐ[vol n M]
      fun x => w (dist x p) * ⟪gradAt (𝓡 n) f x, gradAt (𝓡 n) (fun y => dist y p) x⟫ := by
    filter_upwards [hc.ae_gradAt_comp_dist he hn0 hψ] with x hx
    rw [hx, real_inner_smul_right]
  obtain ⟨h1, h2⟩ := hc.integral_inner_gradAt_dist ι he hn0 hf (hi.congr hae)
  have hsm : Continuous fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => ε • ι v := by
    have h2 : Continuous fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        ε • (v : EuclideanSpace ℝ (Fin n)) := by fun_prop
    simpa only [Function.comp_def, map_smul] using ι.continuous.comp h2
  rw [integral_congr_ae hae, h2]
  refine integral_mono h1.integral_prod_left ?_ fun v => ?_
  · exact ((hfc.comp he.contMDiff.continuous).comp hsm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · have hv : ‖ι v‖ = 1 := by simp
    set q : ℝ → ℝ := fun t => (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (t • ι v) with hq
    have key := (hac _ hv).neg_integral_deriv_mul_antitoneOn_le (θ := q) hεs.le
      (fun t ht => h0 _ ?_) ((hc.antitoneOn_jacobianAt he hR hRic hv).mono
        fun t ht => hε.trans ht.1)
      (fun t _ => indicator_nonneg (fun _ _ => jacobianAt_nonneg e _) _)
      (fun t ht => hc.indicator_jacobianAt_le_one he hR hRic hv (hε.trans ht.1))
    · refine le_trans (le_of_eq ?_) key
      have h3 : EqOn (fun t => t ^ (n - 1) * w t * deriv (fun t => f (e (t • ι v))) t *
          (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (t • ι v))
          ((Ioo ε s).indicator fun t => -(deriv (fun t => f (e (t • ι v))) t * q t)) (Ioi 0) := by
        intro t ht
        have ht0 : (t : ℝ) ^ (n - 1) ≠ 0 := (pow_pos ht _).ne'
        by_cases h4 : t ∈ Ioo ε s
        · simp only [w, indicator_of_mem h4, hq]
          field_simp
        · simp only [w, indicator_of_notMem h4]
          ring
      have h4 : Ioi (0 : ℝ) ∩ Ioo ε s = Ioo ε s := inter_eq_right.2 fun t ht => hε.trans ht.1
      beta_reduce
      rw [setIntegral_congr_fun measurableSet_Ioi h3, setIntegral_indicator measurableSet_Ioo, h4,
        integral_neg, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hεs.le]
    · have h3 := he.dist_le_norm (t • ι v)
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (hε.le.trans ht.1), dist_comm] at h3
      exact h3.trans ht.2

variable {o : M} {e' : TangentSpace (𝓡 n) o → M}

/-- The estimate with the Green function that is cut off at the distance `ε`. -/
private theorem integral_truncGreen_max_mul_laplaceAt_le [CompleteSpace M] (hc : HasCutLocus e)
    (he : IsExpAt (𝓡 n) p e) (hR : HasRiccati e) (hc' : HasCutLocus e')
    (he' : IsExpAt (𝓡 n) o e') (hR' : HasRiccati e') (hn : 3 ≤ n) (hRic : RicciNonneg (𝓡 n) M)
    {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) {a c s ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    (hεs : ε < s) (hmax : ∀ x, dist x p ≤ s → u x ≤ a * dist x o ^ 2 + c) :
    (∫ x, truncGreen n s (max (dist x p) ε) * laplaceAt (𝓡 n) u x ∂vol n M) -
        2 * n * a * ∫ x, truncGreen n s (max (dist x p) ε) ∂vol n M ≤
      ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (a * dist (e (ε • ι v)) o ^ 2 + c - u (e (ε • ι v)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hs := hε.trans hεs
  obtain ⟨K, hK⟩ := exists_lipschitzWith_truncGreen_max hn s hε
  set φ : M → ℝ := fun x => truncGreen n s (max (dist x p) ε) with hφdef
  have hφ : LipschitzWith (K * 1) φ := hK.comp (LipschitzWith.dist_left p)
  have hφs : HasCompactSupport φ := hasCompactSupport_truncGreen_max_dist hs
  have hdo : LipschitzWith 1 fun y : M => dist y o := LipschitzWith.dist_left o
  let f : M → ℝ := (fun y => a * dist y o ^ 2 + c) - u
  -- the two parts of the gradient
  obtain ⟨hi1, h1⟩ := hc'.neg_integral_dist_mul_inner_gradAt_le he' (by omega) hR' hRic hφ
    (fun x => truncGreen_nonneg (by omega) _ _) hφs
  have hi2 : Integrable (fun x => ⟪gradAt (𝓡 n) φ x, gradAt (𝓡 n) u x⟫) (vol n M) := by
    have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
    rw [vol_eq_riemannianVolume]
    simp only [inner_gradAt]
    exact integrable_mvfderiv_apply (hφ.mlocallyLipschitzOn_univ n) hφs
      ((isContDiffMetric_of_isContMDiffRiemannianBundle (by simp)).contMDiff_gradAt hu (by simp))
  have h2 : ∫ x, φ x * laplaceAt (𝓡 n) u x ∂vol n M =
      -∫ x, ⟪gradAt (𝓡 n) φ x, gradAt (𝓡 n) u x⟫ ∂vol n M := by
    simp only [inner_gradAt]
    exact integral_mul_laplaceAt hu ⟨_, hφ⟩ hφs
  have hud : ∀ x, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) u x := fun x => (hu x).mdifferentiableAt (by simp)
  have hA : ∀ t : ℝ, HasDerivAt (fun t => a * t ^ 2 + c) (2 * a * t) t := fun t =>
    (((hasDerivAt_pow 2 t).const_mul a).add_const c).congr_deriv (by simp; ring)
  have hdA : ∀ x, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => dist y o) x →
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => a * dist y o ^ 2 + c) x := fun x hx =>
    MDifferentiableAt.comp (g := fun t : ℝ => a * t ^ 2 + c) x
      (hA _).differentiableAt.mdifferentiableAt hx
  have hae : (fun x => a * (2 * dist x o * ⟪gradAt (𝓡 n) φ x, gradAt (𝓡 n) (fun y => dist y o) x⟫) -
      ⟪gradAt (𝓡 n) φ x, gradAt (𝓡 n) u x⟫) =ᵐ[vol n M]
      fun x => ⟪gradAt (𝓡 n) f x, gradAt (𝓡 n) φ x⟫ := by
    filter_upwards [hdo.ae_mdifferentiableAt_vol (n := n)] with x hx
    rw [gradAt_sub (hdA x hx) (hud x), gradAt_comp (a := fun t => a * t ^ 2 + c)
      (u := fun y => dist y o) (hA _).differentiableAt hx, (hA _).deriv,
      inner_sub_left, real_inner_smul_left, real_inner_comm (gradAt (𝓡 n) φ x),
      real_inner_comm (gradAt (𝓡 n) φ x) (gradAt (𝓡 n) u x)]
    ring
  have hi3 := ((hi1.const_mul a).sub hi2).congr hae
  have h3 := integral_inner_gradAt_truncGreen_le ι hc he hn hR hRic hε hεs (f := f)
    (((continuous_id.dist continuous_const).pow 2 |>.const_mul a |>.add_const c).sub hu.continuous)
    ((hdo.ae_mdifferentiableAt_vol (n := n)).mono fun x hx => (hdA x hx).sub (hud x))
    (fun v hv => ?_) (fun x hx => sub_nonneg.2 (hmax x hx)) hi3
  · rw [← integral_congr_ae hae, integral_sub (hi1.const_mul a) hi2, integral_const_mul] at h3
    refine le_trans ?_ h3
    rw [h2]
    have := mul_le_mul_of_nonneg_left h1 ha
    linarith
  · have h4 : AbsolutelyContinuousOnInterval (fun t => dist (e (t • v)) o) ε s :=
      (hdo.comp_isExpAt he hv).lipschitzOnWith.absolutelyContinuousOnInterval
    have h5 : ContDiff ℝ 1 fun t : ℝ => c - u (e (t • v)) :=
      contDiff_const.sub (((hu.comp (he.isGeodesic v).1).contDiff).of_le (by simp))
    obtain ⟨L, hL⟩ := h5.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_uIcc ε s)
      isCompact_uIcc
    refine (((h4.fun_mul h4).const_mul a).add hL.absolutelyContinuousOnInterval).congr
      fun t _ => ?_
    simp only [f, Pi.add_apply, Pi.sub_apply]
    ring

/-- **The maximum principle with the Green function**: on a complete manifold with `Ric ≥ 0` let
`u - a d_o²` attain its maximum in the ball of radius `s` round `p` at `p`. Then
`∫ G_s Δu ≤ 2na ∫ G_s` for the Green function `G_s = (d_p^{2-n} - s^{2-n})₊ / (n - 2)`. The function
`d_o²` is not smooth at the cut locus of `o`. -/
theorem HasCutLocus.integral_truncGreen_mul_laplaceAt_le [CompleteSpace M] (hc : HasCutLocus e)
    (he : IsExpAt (𝓡 n) p e) (hR : HasRiccati e) (hc' : HasCutLocus e')
    (he' : IsExpAt (𝓡 n) o e') (hR' : HasRiccati e') (hn : 3 ≤ n) (hRic : RicciNonneg (𝓡 n) M)
    {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (hmax : ∀ x, dist x p ≤ s → u x - a * dist x o ^ 2 ≤ u p - a * dist p o ^ 2) :
    ∫ x, truncGreen n s (dist x p) * laplaceAt (𝓡 n) u x ∂vol n M ≤
      2 * n * a * ∫ x, truncGreen n s (dist x p) ∂vol n M := by
  let ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).equiv
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)) (Equiv.refl _)
  have hn2 : 2 ≤ n := by omega
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < s := by
    filter_upwards [Ioo_mem_nhdsGT hs] with ε hε using hε
  have hne : ∀ᵐ x ∂vol n M, 0 < dist x p := by
    have := nullSingletonClass_vol (show 0 < n by omega) M
    have h : ∀ᵐ x ∂vol n M, x ≠ p := by simp [ae_iff]
    filter_upwards [h] with x hx using dist_pos.2 hx
  -- the limit `ε → 0` of an integral with a continuous factor
  have h1 : ∀ {g : M → ℝ}, Continuous g → Tendsto (fun ε : ℝ => ∫ x,
      truncGreen n s (max (dist x p) ε) * g x ∂vol n M) (𝓝[>] 0)
      (𝓝 (∫ x, truncGreen n s (dist x p) * g x ∂vol n M)) := fun {g} hg => by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖truncGreen n s (dist x p) * g x‖) ?_ ?_
      (hc.integrable_truncGreen_mul he hn hR hRic hg hs).norm ?_
    · refine .of_forall fun ε => ?_
      have h2 : Measurable fun x : M => truncGreen n s (max (dist x p) ε) :=
        (measurable_truncGreen n s).comp
          ((continuous_id.dist continuous_const).max continuous_const).measurable
      exact h2.aestronglyMeasurable.mul hg.aestronglyMeasurable
    · filter_upwards [hev] with ε hε
      filter_upwards [hne] with x hx
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (truncGreen_nonneg hn2 _ _),
        Real.norm_of_nonneg (truncGreen_nonneg hn2 _ _)]
      gcongr
      exact truncGreen_anti hn2 hx (le_max_left _ _)
    · filter_upwards [hne] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx] with ε hε
      rw [max_eq_left hε.2.le]
  set c := u p - a * dist p o ^ 2 with hcdef
  have h2 : Tendsto (fun ε : ℝ => ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (a * dist (e (ε • ι v)) o ^ 2 + c - u (e (ε • ι v)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Continuous fun z : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        a * dist (e (z.1 • ι z.2)) o ^ 2 + c - u (e (z.1 • ι z.2)) := by
      have h4 : Continuous fun z : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
          z.1 • (z.2 : EuclideanSpace ℝ (Fin n)) := by fun_prop
      have h5 := he.contMDiff.continuous.comp (ι.continuous.comp h4)
      simp only [Function.comp_def, map_smul] at h5
      exact (((h5.dist continuous_const).pow 2).const_mul a |>.add_const c).sub
        (hu.continuous.comp h5)
    have h4 := (continuous_parametric_integral_of_continuous (X := ℝ)
      (f := fun ε (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =>
        a * dist (e (ε • ι v)) o ^ 2 + c - u (e (ε • ι v))) h3
      (isCompact_univ (X := sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)).tendsto 0
    have h5 : a * dist p o ^ 2 + c - u p = 0 := by
      rw [hcdef]
      ring
    simp only [Measure.restrict_univ, zero_smul, he.map_zero, h5, integral_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have h3 := (h1 (continuous_const (y := (1 : ℝ)))).const_mul (2 * n * a)
  simp only [mul_one] at h3
  have h4 := le_of_tendsto_of_tendsto ((h1 (continuous_laplaceAt hu)).sub h3) h2 ?_
  · exact sub_nonpos.1 h4
  · filter_upwards [hev] with ε hε
    refine integral_truncGreen_max_mul_laplaceAt_le ι hc he hR hc' he' hR' hn hRic hu ha hε.1
      hε.2 fun x hx => ?_
    linarith [hmax x hx]

/-- **The mean of `|∇T|²` round a maximum of `|T|² - a d_o²` in a ball**, if `-⟪ΔT, T⟫ ≤ G` there.
The bound is that of `HasCutLocus.integral_cube_sub_mul_sqrt_rayMean_nabla_le` with `G + n a` in
place of `G`. -/
theorem HasCutLocus.integral_cube_sub_mul_sqrt_rayMean_nabla_le_of_ball [CompleteSpace M]
    (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e) (hR : HasRiccati e) (hc' : HasCutLocus e')
    (he' : IsExpAt (𝓡 n) o e') (hR' : HasRiccati e') (hn : 3 ≤ n) (hRic : RicciNonneg (𝓡 n) M)
    {k : ℕ} {T : ∀ x : M, (Fin k → TangentSpace (𝓡 n) x) → ℝ} (hT : IsSmoothTensor T) {a G t : ℝ}
    (ha : 0 ≤ a) (hG0 : 0 ≤ G) (ht : 0 < t)
    (hmax : ∀ x, dist x p ≤ t → tensorInner (𝓡 n) x (T x) (T x) - a * dist x o ^ 2 ≤
      tensorInner (𝓡 n) p (T p) (T p) - a * dist p o ^ 2)
    (hG : ∀ x, dist x p ≤ t → -tensorInner (𝓡 n) x (roughLaplacianAt (𝓡 n) T x) (T x) ≤ G) :
    ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) * √(rayMean e ι (fun x =>
      tensorInner (𝓡 n) x (nablaAt (𝓡 n) T x) (nablaAt (𝓡 n) T x)) u) ≤
        3 / 4 * t ^ 4 * √(G + n * a) := by
  have hn2 : 2 ≤ n := by omega
  have hω : 0 < (n : ℝ) * omega n := mul_pos (by exact_mod_cast (by omega : 0 < n)) (omega_pos n)
  have hC : 0 ≤ G + n * a := by positivity
  set h : M → ℝ := fun x => tensorInner (𝓡 n) x (nablaAt (𝓡 n) T x) (nablaAt (𝓡 n) T x) with hh
  have hhc : Continuous h := ContMDiff.continuous (contMDiffAt_tensorInner hT.nablaAt hT.nablaAt)
  have hh0 : ∀ x, 0 ≤ h x := fun x => tensorInner_self_nonneg _
  have hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => tensorInner (𝓡 n) x (T x) (T x) :=
    contMDiffAt_tensorInner hT hT
  refine integral_cube_sub_mul_sqrt_le hn ht (rayMean_nonneg ι hh0)
    (hc.intervalIntegrable_rayMean ι he hn hR hRic hhc ht) fun s hs => ?_
  have h1 := hc.integral_truncGreen_mul_laplaceAt_le he hR hc' he' hR' hn hRic hu ha hs.1
    fun x hx => hmax x (hx.trans hs.2)
  have hi1 := hc.integrable_truncGreen_mul he hn hR hRic (continuous_laplaceAt hu) hs.1
  have hi2 := hc.integrable_truncGreen_mul he hn hR hRic hhc hs.1
  have hi3 := hc.integrable_truncGreen_mul he hn hR hRic (continuous_const (y := (1 : ℝ))) hs.1
  obtain ⟨h3, h4⟩ :=
    hc.integral_truncGreen_mul ι he hn hR hRic (continuous_const (y := (1 : ℝ))) hs.1
  obtain ⟨-, h5⟩ := hc.integral_truncGreen_mul ι he hn hR hRic hhc hs.1
  have h2 : ∫ x, truncGreen n s (dist x p) * h x ∂vol n M ≤
      (G + n * a) * ∫ x, truncGreen n s (dist x p) * 1 ∂vol n M := by
    have h6 : ∫ x, truncGreen n s (dist x p) * h x ∂vol n M ≤
        1 / 2 * (∫ x, truncGreen n s (dist x p) * laplaceAt (𝓡 n)
          (fun x => tensorInner (𝓡 n) x (T x) (T x)) x ∂vol n M) +
            G * ∫ x, truncGreen n s (dist x p) * 1 ∂vol n M := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hi1.const_mul _) (hi3.const_mul _)]
      refine integral_mono hi2 ((hi1.const_mul _).add (hi3.const_mul _)) fun x => ?_
      beta_reduce
      rcases le_total (dist x p) s with hx | hx
      · have h7 := hG x (hx.trans hs.2)
        have h8 := truncGreen_nonneg hn2 s (dist x p)
        rw [laplaceAt_tensorInner hT]
        have h9 := mul_le_mul_of_nonneg_left h7 h8
        simp only [hh]
        linarith
      · rw [truncGreen_of_le hs.1 hx]
        simp
    simp only [mul_one] at h6 ⊢
    linarith
  have h7 : ∫ t in (0 : ℝ)..s, (t - t ^ (n - 1) / s ^ (n - 2)) / (n - 2) *
      rayMean e ι (fun _ => (1 : ℝ)) t ≤ s ^ 2 / (2 * n) := by
    rw [← integral_sub_pow_div_pow_div hn hs.1]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hs.1.le h3 ?_ fun t ht => ?_
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · have h8 : 0 ≤ (t - t ^ (n - 1) / s ^ (n - 2)) / (n - 2) := by
        rw [← pow_mul_truncGreen hn ⟨ht.1, ht.2.le⟩]
        exact mul_nonneg (pow_nonneg ht.1.le _) (truncGreen_nonneg hn2 _ _)
      exact mul_le_of_le_one_right h8 (hc.rayMean_one_le_one ι he hR hRic ht.1)
  rw [h4, h5, mul_left_comm] at h2
  calc _ ≤ _ := le_of_mul_le_mul_left h2 hω
    _ ≤ (G + n * a) * (s ^ 2 / (2 * n)) := mul_le_mul_of_nonneg_left h7 hC
    _ = _ := by ring
