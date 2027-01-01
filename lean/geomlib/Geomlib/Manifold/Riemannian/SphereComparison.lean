/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.RiccatiLower
import Geomlib.Analysis.RiccatiSphere
import Geomlib.Manifold.Riemannian.Comparison
import Geomlib.Manifold.Riemannian.EinsteinCurvature

/-!
# Comparison with the unit sphere, for manifolds with `Ric ≥ n - 1`

Let `e` be the exponential map at `p`, with the cut locus and the equation of Riccati as in
`Geomlib.Manifold.Riemannian.PolarCoordinates`. The volume density of the unit sphere in polar
coordinates is `(sin t / t) ^ (n - 1)`, with respect to the volume of the tangent space.

## Main definitions

* `rayCurvature e v P`, `rayDirection e v P`: the Jacobi operator and the direction of the geodesic
  `t ↦ e(t v)` in a parallel frame `P`.
* `rayTraceFree e v P`: the Jacobi operator minus that of the unit sphere.

## Main statements

* `HasCutLocus.antitoneOn_jacobianAt_sphere`, `HasCutLocus.antitoneOn_rayMean_sphere`: **the
  inequality of Bishop and Gromov** for `Ric ≥ n - 1`, along one ray and for the means.
* `HasCutLocus.notMem_segmentDomain`: the rays leave the segment domain at the distance `π`.
* `HasCutLocus.vol_univ_le`: the volume of the manifold, if the volume density has a deficit `D` at
  the distance `r`.
* `HasCutLocus.lintegral_sq_le_neg_log_sphere`: for `Ric = n - 1`, the lower bound for the deficit
  along one ray by the trace-free part of the curvature at `p` and the integral of `|∇R|`.
-/

open Set Filter Module Bundle MeasureTheory Metric MetricMeasure CovariantDerivative Matrix
open scoped Manifold Topology ContDiff ENNReal NNReal

noncomputable section

section ray

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]
  {p : M} {e : TangentSpace (𝓡 n) p → M} {v : TangentSpace (𝓡 n) p} {T : ℝ}
  {P : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (e (t • v))} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}

/-- The Jacobi operator along the geodesic `t ↦ e(t v)`, in the frame `P`. -/
def rayCurvature (e : TangentSpace (𝓡 n) p → M) (v : TangentSpace (𝓡 n) p)
    (P : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (e (t • v))) (u : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  .of fun i j => jacobiAt (𝓡 n) (e (u • v)) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) u) (P i u)
    (P j u)

/-- The direction of the geodesic `t ↦ e(t v)` in the frame `P`. -/
def rayDirection (e : TangentSpace (𝓡 n) p → M) (v : TangentSpace (𝓡 n) p)
    (P : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (e (t • v))) (i : Fin n) : ℝ :=
  inner ℝ (velocity (𝓡 n) (fun t : ℝ => e (t • v)) 0) (P i 0)

/-- The direction of the geodesic is constant in a parallel frame. -/
theorem IsRiccati.inner_velocity (h : IsRiccati (𝓡 n) e v T P S) (he : IsExpAt (𝓡 n) p e) {t : ℝ}
    (ht : t ∈ Ico 0 T) (i : Fin n) :
    inner ℝ (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) (P i t) = rayDirection e v P i := by
  have hγ := he.isGeodesic v
  have hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun r => (inner ℝ
      (velocity (𝓡 n) (fun t : ℝ => e (t • v)) r) (P i r) : ℝ)) 0 (Ico 0 T) s := fun s hs =>
    (hγ.2.mono (subset_univ _)).hasDerivWithinAt_inner (h.parallel i)
      (hγ.1.mdifferentiableAt (by simp)) hs
  exact (convex_Ico 0 T).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hd s hs).differentiableWithinAt)
    (fun s hs => by
      have hT : 0 < T := hs.1.trans_lt hs.2
      rw [(hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ico 0 T s hs)]
      simp)
    ht ⟨le_rfl, ht.1.trans_lt ht.2⟩

theorem IsRiccati.sum_rayDirection_sq (h : IsRiccati (𝓡 n) e v T P S) (he : IsExpAt (𝓡 n) p e)
    (hv : ‖v‖ = 1) (hT : 0 < T) : ∑ i, rayDirection e v P i ^ 2 = 1 := by
  have h1 := (h.basis ⟨le_rfl, hT⟩).sum_sq_inner_right (velocity (𝓡 n) (fun t : ℝ => e (t • v)) 0)
  rw [he.norm_velocity, hv, one_pow] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.basis_apply, real_inner_comm]
  rfl

theorem IsRiccati.velocity_eq_sum (h : IsRiccati (𝓡 n) e v T P S) (he : IsExpAt (𝓡 n) p e) {t : ℝ}
    (ht : t ∈ Ico 0 T) : velocity (𝓡 n) (fun t : ℝ => e (t • v)) t =
      ∑ i, rayDirection e v P i • P i t := by
  conv_lhs => rw [← (h.basis ht).sum_repr (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h.basis ht).repr_apply_apply, h.basis_apply, real_inner_comm, h.inner_velocity he ht]

/-- The curvature term vanishes in the direction of the geodesic. -/
theorem IsRiccati.rayCurvature_mulVec (h : IsRiccati (𝓡 n) e v T P S) (he : IsExpAt (𝓡 n) p e)
    {t : ℝ} (ht : t ∈ Ico 0 T) : rayCurvature e v P t *ᵥ rayDirection e v P = 0 := by
  funext i
  have h1 : ∑ j, rayCurvature e v P t i j * rayDirection e v P j =
      jacobiAtₗ (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) (P i t)
        (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) := by
    conv_rhs => rw [h.velocity_eq_sum he ht]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, ← h.velocity_eq_sum he ht, jacobiAtₗ_apply, mul_comm]
    rfl
  refine h1.trans ?_
  have h2 := riemannAt_swap_right (I := 𝓡 n) (e (t • v))
    (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) (P i t)
    (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t)
  rw [jacobiAtₗ_apply, jacobiAt, Pi.zero_apply]
  linarith

theorem IsRiccati.trace_rayCurvature (h : IsRiccati (𝓡 n) e v T P S) {t : ℝ} (ht : t ∈ Ico 0 T) :
    (rayCurvature e v P t).trace = ricciAt (𝓡 n) (e (t • v))
      (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) :=
  h.sum_jacobiAt ht

theorem IsRiccati.continuousOn_apply (h : IsRiccati (𝓡 n) e v T P S) (i j : Fin n) :
    ContinuousOn (fun t => S t i j) (Ioo 0 T) := fun t ht =>
  (h.hasDerivAt t ht i j).continuousAt.continuousWithinAt

/-- The quotient of the volume densities as an exponential. -/
theorem IsRiccati.exp_logSphereRatio (h : IsRiccati (𝓡 n) e v T P S) (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (hπ : t < Real.pi) : Real.exp (logSphereRatio S t) =
      jacobianAt (𝓡 n) e (t • v) * (t / Real.sin t) ^ (n - 1) := by
  have h1 : 0 < t / Real.sin t := div_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 hπ)
  rw [logSphereRatio, Real.exp_add, h.jacobian t ht, Fintype.card_fin,
    show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one],
    ← Real.log_pow, Real.exp_log (pow_pos h1 _)]

variable (hRic : ∀ (x : M) (v : TangentSpace (𝓡 n) x),
  (n - 1 : ℝ) * ‖v‖ ^ 2 ≤ ricciAt (𝓡 n) x v v)

include hRic

/-- **The comparison of the mean curvature** for `Ric ≥ n - 1`. -/
theorem IsRiccati.trace_sphereDefect_nonpos (h : IsRiccati (𝓡 n) e v T P S)
    (he : IsExpAt (𝓡 n) p e) (hv : ‖v‖ = 1) {t : ℝ} (ht : t ∈ Ioo 0 T) (hπ : t < Real.pi) :
    (sphereDefect S (rayDirection e v P) t).trace ≤ 0 := by
  refine _root_.trace_sphereDefect_nonpos (R := rayCurvature e v P) h.isSymm h.hasDerivAt h.tendsto
    (fun t ht => h.rayCurvature_mulVec he ⟨ht.1.le, ht.2⟩)
    (h.sum_rayDirection_sq he hv (ht.1.trans ht.2)) (fun t ht => ?_) ht hπ
  have h1 := hRic (e (t • v)) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t)
  rw [he.norm_velocity, hv, one_pow, mul_one] at h1
  rwa [h.trace_rayCurvature ⟨ht.1.le, ht.2⟩, Fintype.card_fin]

theorem IsRiccati.antitoneOn_logSphereRatio (h : IsRiccati (𝓡 n) e v T P S)
    (he : IsExpAt (𝓡 n) p e) (hv : ‖v‖ = 1) (hT : 0 < T) :
    AntitoneOn (logSphereRatio S) (Ioo 0 (min T Real.pi)) := by
  have hd : ∀ t ∈ Ioo 0 (min T Real.pi), HasDerivAt (logSphereRatio S)
      (sphereDefect S (rayDirection e v P) t).trace t := fun t ht =>
    hasDerivAt_logSphereRatio h.continuousOn_apply h.tendsto (h.sum_rayDirection_sq he hv hT)
      ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ (ht.2.trans_le (min_le_right _ _))
  refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
  · rw [interior_Ioo] at ht
    exact (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo] at ht
    rw [(hd t ht).deriv]
    exact h.trace_sphereDefect_nonpos hRic he hv ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      (ht.2.trans_le (min_le_right _ _))

theorem IsRiccati.logSphereRatio_nonpos (h : IsRiccati (𝓡 n) e v T P S)
    (he : IsExpAt (𝓡 n) p e) (hv : ‖v‖ = 1) {t : ℝ} (ht : t ∈ Ioo 0 T) (hπ : t < Real.pi) :
    logSphereRatio S t ≤ 0 := by
  have hT := ht.1.trans ht.2
  refine ge_of_tendsto (tendsto_logSphereRatio h.continuousOn_apply hT h.tendsto) ?_
  filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
  exact h.antitoneOn_logSphereRatio hRic he hv hT ⟨hs.1, hs.2.trans (lt_min ht.2 hπ)⟩
    ⟨ht.1, lt_min ht.2 hπ⟩ hs.2.le

variable (hn : 0 < n) [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M] [BorelSpace M]

include hn

/-- **The volume density divided by that of the unit sphere does not increase along the rays**, if
`Ric ≥ n - 1`. -/
theorem HasCutLocus.antitoneOn_jacobianAt_sphere (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hR : HasRiccati e) (hv : ‖v‖ = 1) :
    AntitoneOn (fun t : ℝ => (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (t • v) *
      (t / Real.sin t) ^ (n - 1)) (Ioo 0 Real.pi) := by
  intro s hs t ht hst
  have h0 : ∀ u ∈ Ioo 0 Real.pi, 0 < (u / Real.sin u) ^ (n - 1) := fun u hu =>
    pow_pos (div_pos hu.1 (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2)) _
  beta_reduce
  by_cases hd : t • v ∈ segmentDomain e
  · obtain ⟨T, hT, h1, P, S, h⟩ := hc.exists_isRiccati he hR hv ht.1 hd
    have hsT : s < T := hst.trans_lt hT
    rw [indicator_of_mem hd, indicator_of_mem (h1 s ⟨hs.1.le, hsT⟩),
      ← h.exp_logSphereRatio hn ⟨ht.1, hT⟩ ht.2, ← h.exp_logSphereRatio hn ⟨hs.1, hsT⟩ hs.2,
      Real.exp_le_exp]
    exact h.antitoneOn_logSphereRatio hRic he hv (ht.1.trans hT) ⟨hs.1, lt_min hsT hs.2⟩
      ⟨ht.1, lt_min hT ht.2⟩ hst
  · rw [indicator_of_notMem hd, zero_mul]
    exact mul_nonneg (indicator_nonneg (fun _ _ => jacobianAt_nonneg e _) _) (h0 s hs).le

theorem HasCutLocus.indicator_jacobianAt_mul_le_one (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hR : HasRiccati e) (hv : ‖v‖ = 1) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (t • v) * (t / Real.sin t) ^ (n - 1) ≤ 1 := by
  by_cases hd : t • v ∈ segmentDomain e
  · obtain ⟨T, hT, h1, P, S, h⟩ := hc.exists_isRiccati he hR hv ht.1 hd
    rw [indicator_of_mem hd, ← h.exp_logSphereRatio hn ⟨ht.1, hT⟩ ht.2, Real.exp_le_one_iff]
    exact h.logSphereRatio_nonpos hRic he hv ⟨ht.1, hT⟩ ht.2
  · rw [indicator_of_notMem hd, zero_mul]
    exact zero_le_one

/-- **There are no points at a distance larger than `π`** (Bonnet, Myers): the rays leave the
segment domain at the distance `π` at the latest. -/
theorem HasCutLocus.notMem_segmentDomain (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hR : HasRiccati e) (hn1 : 1 < n) (hv : ‖v‖ = 1) {t : ℝ} (ht : Real.pi ≤ t) :
    t • v ∉ segmentDomain e := by
  intro hd
  have hRic0 : RicciNonneg (𝓡 n) M := fun x v => (mul_nonneg (sub_nonneg.2
    (by exact_mod_cast hn)) (sq_nonneg _)).trans (hRic x v)
  have ht0 := Real.pi_pos.trans_le ht
  have h1 := hc.jacobian_pos _ hd
  have h2 : ∀ s ∈ Ioo 0 Real.pi, jacobianAt (𝓡 n) e (t • v) * s ^ (n - 1) ≤
      Real.sin s ^ (n - 1) := fun s hs => by
    have h3 := hc.antitoneOn_jacobianAt he hR hRic0 hv hs.1 ht0 (hs.2.le.trans ht)
    beta_reduce at h3
    rw [indicator_of_mem hd] at h3
    have h4 := hc.indicator_jacobianAt_mul_le_one hRic hn he hR hv hs
    have h5 := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
    rw [div_pow, mul_div_assoc', div_le_one (pow_pos h5 _)] at h4
    exact (mul_le_mul_of_nonneg_right h3 (pow_nonneg hs.1.le _)).trans h4
  have h3 : jacobianAt (𝓡 n) e (t • v) * Real.pi ^ (n - 1) ≤ Real.sin Real.pi ^ (n - 1) := by
    have h4 : Continuous fun s : ℝ => jacobianAt (𝓡 n) e (t • v) * s ^ (n - 1) := by fun_prop
    have h5 : Continuous fun s : ℝ => Real.sin s ^ (n - 1) := by fun_prop
    refine le_of_tendsto_of_tendsto ((h4.tendsto Real.pi).mono_left nhdsWithin_le_nhds)
      ((h5.tendsto Real.pi).mono_left (nhdsWithin_le_nhds (s := Iio Real.pi))) ?_
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with s hs using h2 s hs
  rw [Real.sin_pi, zero_pow (by omega)] at h3
  exact absurd h3 (not_le.2 (mul_pos h1 (pow_pos Real.pi_pos _)))

/-! ### The means over the distance spheres, and the volume -/

variable (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p)

omit hn [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M] [BorelSpace M] in
private theorem ricciNonneg (hn : 0 < n) : RicciNonneg (𝓡 n) M := fun x v =>
  (mul_nonneg (sub_nonneg.2 (by exact_mod_cast hn)) (sq_nonneg _)).trans (hRic x v)

/-- **The inequality of Bishop and Gromov** for `Ric ≥ n - 1`: the mean of the quotient of the
volume densities does not increase. -/
theorem HasCutLocus.antitoneOn_rayMean_sphere (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hR : HasRiccati e) :
    AntitoneOn (fun t => rayMean e ι (fun _ => 1) t * (t / Real.sin t) ^ (n - 1))
      (Ioo 0 Real.pi) := by
  intro s hs t ht hst
  have hi : ∀ u : ℝ, 0 < u → _ := fun u hu =>
    hc.integrable_indicator_sphere ι he hR (ricciNonneg hRic hn) continuous_const
      (f := fun _ => 1) hu (C := 1) (by simp)
  beta_reduce
  rw [rayMean, rayMean, average_eq, average_eq, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc,
    ← integral_mul_const, ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left (integral_mono ((hi t ht.1).mul_const _)
    ((hi s hs.1).mul_const _) fun v => ?_) (inv_nonneg.2 measureReal_nonneg)
  simpa only [one_mul] using
    hc.antitoneOn_jacobianAt_sphere hRic hn he hR (v := ι v) (by simp) hs ht hst

theorem HasCutLocus.rayMean_mul_le_one (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hR : HasRiccati e) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    rayMean e ι (fun _ => 1) t * (t / Real.sin t) ^ (n - 1) ≤ 1 := by
  have hi := (hc.integrable_indicator_sphere ι he hR (ricciNonneg hRic hn) continuous_const
      (f := fun _ => 1) ht.1 (C := 1) (by simp)).mul_const ((t / Real.sin t) ^ (n - 1))
  have h1 := integral_mono hi (integrable_const (1 : ℝ)) fun v => by
    simpa only [one_mul] using
      hc.indicator_jacobianAt_mul_le_one hRic hn he hR (v := ι v) (by simp) ht
  rw [integral_const, smul_eq_mul, mul_one, integral_mul_const] at h1
  rw [rayMean, average_eq, smul_eq_mul, mul_assoc]
  exact inv_mul_le_one_of_le₀ h1 measureReal_nonneg

theorem HasCutLocus.rayMean_eq_zero (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hR : HasRiccati e) (hn1 : 1 < n) (f : M → ℝ) {t : ℝ} (ht : Real.pi ≤ t) :
    rayMean e ι f t = 0 := by
  have h1 : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (segmentDomain e).indicator
      (fun w => f (e w) * jacobianAt (𝓡 n) e w) (t • ι v) = 0 := fun v =>
    indicator_of_notMem (hc.notMem_segmentDomain hRic hn he hR hn1 (by simp) ht) _
  simp only [rayMean, h1]
  simp [average_eq]

/-- **The volume of a manifold with `Ric ≥ n - 1`**: if `D` is the deficit of the volume density at
the distance `r`, the volume is at most `n ω (∫₀^π sin^{n-1} - D ∫_r^π sin^{n-1})`; for `D = 0` this
is the volume of the unit sphere. -/
theorem HasCutLocus.vol_univ_le (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hR : HasRiccati e) (hn1 : 1 < n) {r D : ℝ} (hr : r ∈ Ioo 0 Real.pi)
    (hD : rayMean e ι (fun _ => 1) r * (r / Real.sin r) ^ (n - 1) ≤ 1 - D) :
    (vol n M).real univ ≤ n * omega n * ((∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 1)) -
      D * ∫ t in r..Real.pi, Real.sin t ^ (n - 1)) := by
  have hprof := hc.hasRadialProfile ι he hn hR (ricciNonneg hRic hn)
  have hcont : Continuous fun t => Real.sin t ^ (n - 1) := by fun_prop
  have hω := omega_pos n
  have h1 := hprof.integral_comp_dist (g := fun _ => 1) measurable_const
  rw [integral_const, smul_eq_mul, mul_one] at h1
  rw [h1]
  let G : ℝ → ℝ := fun t => n * omega n * ((Iic Real.pi).indicator (fun t => Real.sin t ^ (n - 1)) t
    - D * (Ioc r Real.pi).indicator (fun t => Real.sin t ^ (n - 1)) t)
  have hi1 : IntegrableOn ((Iic Real.pi).indicator fun t => Real.sin t ^ (n - 1)) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    exact (hcont.integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Ioc_subset_Icc_self
  have hi2 : IntegrableOn ((Ioc r Real.pi).indicator fun t => Real.sin t ^ (n - 1)) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
    exact ((hcont.integrableOn_Icc (a := r) (b := Real.pi)).mono_set Ioc_subset_Icc_self).restrict
  have hG : ∫ t in Ioi (0 : ℝ), G t = n * omega n *
      ((∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 1)) -
        D * ∫ t in r..Real.pi, Real.sin t ^ (n - 1)) := by
    rw [integral_const_mul, integral_sub hi1 (hi2.const_mul D), integral_const_mul,
      setIntegral_indicator measurableSet_Iic, setIntegral_indicator measurableSet_Ioc,
      Ioi_inter_Iic, inter_eq_right.2 (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hr.1.le)),
      intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le hr.2.le]
  rw [← hG]
  refine integral_mono_of_nonneg
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_))
    ((hi1.sub (hi2.const_mul D)).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_))
  · beta_reduce
    rw [mul_one]
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (le_of_lt ht) _))
      (hprof.nonneg t ht)
  · have ht0 : 0 < t := ht
    beta_reduce
    rw [mul_one, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases lt_or_ge t Real.pi with h2 | h2
    · have hs := Real.sin_pos_of_pos_of_lt_pi ht0 h2
      have key : ∀ K, rayMean e ι (fun _ => 1) t * (t / Real.sin t) ^ (n - 1) ≤ K →
          t ^ (n - 1) * rayMean e ι (fun _ => 1) t ≤ K * Real.sin t ^ (n - 1) := fun K hK => by
        rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hs _)] at hK
        rwa [mul_comm]
      rw [indicator_of_mem (mem_Iic.2 h2.le)]
      by_cases h3 : t ∈ Ioc r Real.pi
      · rw [indicator_of_mem h3]
        refine (key _ ((hc.antitoneOn_rayMean_sphere hRic hn ι he hR hr ⟨ht0, h2⟩
          h3.1.le).trans hD)).trans_eq ?_
        ring
      · rw [indicator_of_notMem h3, mul_zero, sub_zero]
        simpa using key _ (hc.rayMean_mul_le_one hRic hn ι he hR ⟨ht0, h2⟩)
    · rw [hc.rayMean_eq_zero hRic hn ι he hR hn1 _ h2, mul_zero]
      rcases h2.eq_or_lt with h3 | h3
      · have h4 : Real.sin t ^ (n - 1) = 0 := by rw [← h3, Real.sin_pi, zero_pow (by omega)]
        simp only [indicator, h4]
        simp
      · rw [indicator_of_notMem (fun h => absurd h3 (not_lt.2 h)),
          indicator_of_notMem (fun h : t ∈ Ioc r Real.pi => absurd h3 (not_lt.2 h.2))]
        simp

end ray

/-! ### Einstein manifolds -/

section einstein

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

theorem continuous_norm_nablaRiemann : Continuous fun x : M => nablaRiemannNorm (𝓡 n) x :=
  Real.continuous_sqrt.comp (ContMDiff.continuous (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (n := ∞)
    (contMDiffAt_tensorInner isSmoothTensor_riemannAt.nablaAt isSmoothTensor_riemannAt.nablaAt))

variable {p : M} {e : TangentSpace (𝓡 n) p → M} {v : TangentSpace (𝓡 n) p} {T : ℝ}
  {P : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (e (t • v))} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}

/-- The Jacobi operator of the trace-free part of the curvature tensor, along a geodesic. -/
def rayTraceFree (e : TangentSpace (𝓡 n) p → M) (v : TangentSpace (𝓡 n) p)
    (P : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (e (t • v))) (u : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  rayCurvature e v P u - (1 - vecMulVec (rayDirection e v P) (rayDirection e v P))

theorem IsRiccati.rayTraceFree_apply (h : IsRiccati (𝓡 n) e v T P S) (he : IsExpAt (𝓡 n) p e)
    (hv : ‖v‖ = 1) {t : ℝ} (ht : t ∈ Ico 0 T) (i j : Fin n) : rayTraceFree e v P t i j =
      traceFreeAt (𝓡 n) 1 (e (t • v)) ![velocity (𝓡 n) (fun t : ℝ => e (t • v)) t, P i t,
        velocity (𝓡 n) (fun t : ℝ => e (t • v)) t, P j t] := by
  have h1 : (inner ℝ (P i t) (P j t) : ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    rw [Matrix.one_apply]
    exact orthonormal_iff_ite.1 (h.orthonormal t ht) i j
  have h2 : (inner ℝ (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t)
      (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, he.norm_velocity, hv, one_pow]
  simp only [rayTraceFree, rayCurvature, traceFreeAt, constCurvatureAt, Matrix.sub_apply,
    Matrix.of_apply, jacobiAt, Matrix.cons_val, vecMulVec_apply, h1, h2,
    ← h.inner_velocity he ht, real_inner_comm (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) (P i t)]
  ring

/-- The Jacobi operator along a geodesic, paired with a matrix of norm at most `1`, changes at most
by the integral of `b |∇R|`, if `|∇_v R_v| ≤ b |∇R|`. -/
theorem IsRiccati.le_sum_mul_rayTraceFree (h : IsRiccati (𝓡 n) e v T P S)
    (he : IsExpAt (𝓡 n) p e) (hv : ‖v‖ = 1) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ (x : M) (w : TangentSpace (𝓡 n) x) (c : OrthonormalBasis (Fin n) ℝ
      (TangentSpace (𝓡 n) x)), ‖w‖ = 1 → ∑ i, ∑ j, nablaJacobiAt (𝓡 n) x w (c i) (c j) ^ 2 ≤
        b ^ 2 * nablaRiemannNorm (𝓡 n) x ^ 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∑ i, ∑ j, A i j ^ 2 ≤ 1) {u : ℝ} (hu : u ∈ Ioo 0 T) :
    ∑ i, ∑ j, A i j * rayTraceFree e v P 0 i j -
        b * ∫ w in (0 : ℝ)..u, nablaRiemannNorm (𝓡 n) (e (w • v)) ≤
      ∑ i, ∑ j, A i j * rayTraceFree e v P u i j := by
  have hT : 0 < T := hu.1.trans hu.2
  have hcont : Continuous fun u : ℝ => nablaRiemannNorm (𝓡 n) (e (u • v)) :=
    continuous_norm_nablaRiemann.comp (he.isGeodesic v).1.continuous
  let d : ℝ → Fin n → Fin n → ℝ := fun u i j => nablaJacobiAt (𝓡 n) (e (u • v))
    (velocity (𝓡 n) (fun t : ℝ => e (t • v)) u) (P i u) (P j u)
  have hd : ∀ u ∈ Ico 0 T, HasDerivWithinAt (fun u => ∑ i, ∑ j, A i j * rayTraceFree e v P u i j)
      (∑ i, ∑ j, A i j * d u i j) (Ico 0 T) u := fun u hu =>
    HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
      (((he.isGeodesic v).hasDerivWithinAt_jacobiAt (h.parallel i) (h.parallel j) hu).sub_const
        _).const_mul _
  have hd2 : ∀ u ∈ Ico 0 T, -(b * nablaRiemannNorm (𝓡 n) (e (u • v))) ≤
      ∑ i, ∑ j, A i j * d u i j := fun u hu => by
    have h1 := hb (e (u • v)) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) u) (h.basis hu)
      (by rw [he.norm_velocity, hv])
    simp only [h.basis_apply] at h1
    have h2 : (∑ i, ∑ j, A i j * d u i j) ^ 2 ≤
        (b * nablaRiemannNorm (𝓡 n) (e (u • v))) ^ 2 := by
      rw [mul_pow]
      refine le_trans ?_ h1
      simp only [← Finset.sum_product'] at hA ⊢
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hA
    exact (abs_le.1 (abs_le_of_sq_le_sq h2 (mul_nonneg hb0 (Real.sqrt_nonneg _)))).1
  let f : ℝ → ℝ := fun u => ∑ i, ∑ j, A i j * rayTraceFree e v P u i j +
    b * ∫ w in (0 : ℝ)..u, nablaRiemannNorm (𝓡 n) (e (w • v))
  have hf : ∀ u ∈ Ico 0 T, HasDerivWithinAt f (∑ i, ∑ j, A i j * d u i j +
      b * nablaRiemannNorm (𝓡 n) (e (u • v))) (Ico 0 T) u := fun u hu =>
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

/-- The integral of a function of `arctan s`. -/
private theorem integral_comp_arctan {g : ℝ → ℝ} (hg : Continuous g) (s : ℝ) :
    ∫ u in (0 : ℝ)..s, (1 + u ^ 2)⁻¹ * g (Real.arctan u) = ∫ t in (0 : ℝ)..Real.arctan s, g t := by
  have h1 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := s) (f := Real.arctan)
    (f' := fun u => (1 + u ^ 2)⁻¹) (g := g) (fun u _ => by
      simpa only [one_div] using Real.hasDerivAt_arctan u) (Continuous.continuousOn
        ((by fun_prop : Continuous fun u : ℝ => 1 + u ^ 2).inv₀ fun u => by positivity)) hg
  rw [Real.arctan_zero] at h1
  rw [← h1]
  exact intervalIntegral.integral_congr fun u _ => mul_comm _ _

/-- **The equation of Riccati along one geodesic** of an Einstein manifold with `Ric = n - 1`,
inside the cut locus, compared with the unit sphere, in the variable `s = tan t`: for the quotient
`x` of the volume densities, `-log x` is at least the integral of the square of the lower bound for
the shape operator. -/
theorem HasCutLocus.lintegral_sq_le_neg_log_sphere [IsRiemannianManifold (𝓡 n) M]
    [MeasurableSpace M] [BorelSpace M] (hn : 0 < n)
    (hRic : ∀ (x : M) (u v : TangentSpace (𝓡 n) x), ricciAt (𝓡 n) x u v = (n - 1) * inner ℝ u v)
    (he : IsExpAt (𝓡 n) p e) (hc : HasCutLocus e) (hR : HasRiccati e) (hv : ‖v‖ = 1) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : ∀ (x : M) (w : TangentSpace (𝓡 n) x) (c : OrthonormalBasis (Fin n) ℝ
      (TangentSpace (𝓡 n) x)), ‖w‖ = 1 → ∑ i, ∑ j, nablaJacobiAt (𝓡 n) x w (c i) (c j) ^ 2 ≤
        b ^ 2 * nablaRiemannNorm (𝓡 n) x ^ 2) {r q : ℝ} (hr : 0 < r) (hq : 1 + r ^ 2 < q)
    (hd : Real.arctan r • v ∈ segmentDomain e) {x : ℝ}
    (hx : x = jacobianAt (𝓡 n) e (Real.arctan r • v) *
      (Real.arctan r / Real.sin (Real.arctan r)) ^ (n - 1)) :
    ∫⁻ t in Ioo 0 r, ENNReal.ofReal (t * (1 - t / r)) *
      (ENNReal.ofReal (t / 3 * ((q ^ 2)⁻¹ * √(traceFreeJacobiSq (𝓡 n) 1 p v))) -
        (ENNReal.ofReal (b / (3 * t ^ 2)) * (∫⁻ u in Ioc 0 t, ENNReal.ofReal ((t ^ 3 - u ^ 3) *
            ((1 + u ^ 2)⁻¹ * nablaRiemannNorm (𝓡 n) (e (Real.arctan u • v))))) +
          ENNReal.ofReal (-Real.log x / (t * (1 - t / r))))) ^ (2 : ℝ) ≤
      ENNReal.ofReal (-Real.log x) := by
  have hr' : 0 < Real.arctan r := Real.arctan_pos.2 hr
  have hπ : ∀ u, Real.arctan u < Real.pi := fun u => by
    linarith [Real.arctan_lt_pi_div_two u, Real.pi_pos]
  obtain ⟨T, hrT, -, P, S, h⟩ := hc.exists_isRiccati he hR hv hr' hd
  have hT : 0 < T := hr'.trans hrT
  -- a longer interval in the variable `s`
  obtain ⟨T', hT', hrT'⟩ : ∃ T', (Real.arctan T' < T ∧ 1 + T' ^ 2 < q) ∧ r < T' := by
    have h1 : ∀ᶠ s in 𝓝 r, Real.arctan s < T ∧ 1 + s ^ 2 < q :=
      ((Real.continuous_arctan.tendsto r).eventually (Iio_mem_nhds hrT)).and
        (((by fun_prop : Continuous fun s : ℝ => 1 + s ^ 2).tendsto r).eventually
          (Iio_mem_nhds hq))
    exact ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi r ∈ 𝓝[>] r)).exists
  have hT'0 : 0 < T' := hr.trans hrT'
  have hmem : ∀ s ∈ Ioo 0 T', Real.arctan s ∈ Ioo 0 T := fun s hs =>
    ⟨Real.arctan_pos.2 hs.1, (Real.arctan_strictMono.monotone hs.2.le).trans_lt hT'.1⟩
  set c := rayDirection e v P with hcdef
  have hcs := h.sum_rayDirection_sq he hv hT
  have hRc : ∀ t ∈ Ioo 0 T, rayCurvature e v P t *ᵥ c = 0 := fun t ht =>
    h.rayCurvature_mulVec he ⟨ht.1.le, ht.2⟩
  have hcont : Continuous fun u : ℝ => nablaRiemannNorm (𝓡 n) (e (u • v)) :=
    continuous_norm_nablaRiemann.comp (he.isGeodesic v).1.continuous
  have hinv : Continuous fun u : ℝ => (1 + u ^ 2)⁻¹ :=
    (by fun_prop : Continuous fun u : ℝ => 1 + u ^ 2).inv₀ fun u => by positivity
  have hcont' : Continuous fun u : ℝ =>
      (1 + u ^ 2)⁻¹ * nablaRiemannNorm (𝓡 n) (e (Real.arctan u • v)) :=
    hinv.mul (hcont.comp Real.continuous_arctan)
  set k := √(traceFreeJacobiSq (𝓡 n) 1 p v) with hk
  have hk2 : ∑ i, ∑ j, rayTraceFree e v P 0 i j ^ 2 = k ^ 2 := by
    rw [hk, Real.sq_sqrt (traceFreeJacobiSq_nonneg _ _)]
    have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
    have h1 : traceFreeJacobiSq (𝓡 n) 1 (e ((0 : ℝ) • v))
        (velocity (𝓡 n) (fun t : ℝ => e (t • v)) 0) = traceFreeJacobiSq (𝓡 n) 1 p v := by
      have h2 : ∀ (y : M) (hy : y = p) (w : TangentSpace (𝓡 n) y),
          (show EuclideanSpace ℝ (Fin n) from w) = (show EuclideanSpace ℝ (Fin n) from v) →
            traceFreeJacobiSq (𝓡 n) 1 y w = traceFreeJacobiSq (𝓡 n) 1 p v := by
        rintro y rfl w hw
        have h3 : w = v := hw
        rw [h3]
      exact h2 _ (by rw [zero_smul, he.map_zero]) _ (he.velocity_zero v)
    rw [← h1, traceFreeJacobiSq_eq_sum (h.basis h0)]
    simp only [h.rayTraceFree_apply he hv h0, h.basis_apply]
  let A : Matrix (Fin n) (Fin n) ℝ := .of fun i j => k⁻¹ * rayTraceFree e v P 0 i j
  have hA : ∑ i, ∑ j, A i j ^ 2 ≤ 1 := by
    simp only [A, Matrix.of_apply, mul_pow, ← Finset.mul_sum, hk2]
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      inv_mul_le_one
  have hAk : ∑ i, ∑ j, A i j * rayTraceFree e v P 0 i j = k := by
    have h1 : ∀ i j, A i j * rayTraceFree e v P 0 i j = k⁻¹ * rayTraceFree e v P 0 i j ^ 2 :=
      fun i j => by simp only [A, Matrix.of_apply]; ring
    simp only [h1, ← Finset.mul_sum, hk2]
    rcases eq_or_ne k 0 with h2 | h2
    · simp [h2]
    · field_simp
  refine lintegral_sq_le_of_riccati (T := T') (S := projDefect S c)
    (Q := projCurvature (rayCurvature e v P) c)
    (fun s hs => isSymm_projDefect (h.isSymm _ (hmem s hs)))
    (fun s hs => hasDerivAt_projDefect h.isSymm h.hasDerivAt h.tendsto hRc hcs hs.1 (hmem s hs).2)
    (tendsto_projDefect h.tendsto) (fun s hs => ?_) ⟨hr, hrT'⟩ hA hcont'
    (fun u => mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hb0 (fun s hs => ?_) ?_
  · have h1 := hmem s hs
    rw [trace_projCurvature hcs, h.trace_rayCurvature ⟨h1.1.le, h1.2⟩, hRic,
      real_inner_self_eq_norm_sq, he.norm_velocity, hv, Fintype.card_fin]
    ring
  · have h1 := h.le_sum_mul_rayTraceFree he hv hb0 hb hA (hmem s hs)
    rw [hAk] at h1
    rw [integral_comp_arctan (g := fun u => nablaRiemannNorm (𝓡 n) (e (u • v))) hcont]
    have h2 : ∑ i, ∑ j, A i j * projCurvature (rayCurvature e v P) c s i j =
        ((1 + s ^ 2) ^ 2)⁻¹ * ∑ i, ∑ j, A i j * rayTraceFree e v P (Real.arctan s) i j := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [projCurvature, Matrix.smul_apply, smul_eq_mul, rayTraceFree]
      ring
    rw [h2]
    have h3 : 0 ≤ ∫ w in (0 : ℝ)..Real.arctan s, nablaRiemannNorm (𝓡 n) (e (w • v)) :=
      intervalIntegral.integral_nonneg (hmem s hs).1.le fun _ _ => Real.sqrt_nonneg _
    have h4 : 1 + s ^ 2 ≤ q := by nlinarith [hs.1, hs.2, hT'.2]
    have h5 : 1 ≤ 1 + s ^ 2 := by nlinarith [hs.1]
    have h6 : (q ^ 2)⁻¹ ≤ ((1 + s ^ 2) ^ 2)⁻¹ := by gcongr
    have h7 : ((1 + s ^ 2) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h5)
    have h8 : 0 ≤ ((1 + s ^ 2) ^ 2)⁻¹ := by positivity
    have h9 := mul_le_mul_of_nonneg_left h1 h8
    have h10 := mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg (traceFreeJacobiSq (𝓡 n) 1 p v))
    rw [← hk] at h10
    have h11 := mul_le_mul_of_nonneg_right h7 (mul_nonneg hb0 h3)
    linarith
  · rw [integral_trace_projDefect h.continuousOn_apply h.tendsto hcs hr hrT, hx,
      ← h.exp_logSphereRatio hn ⟨hr', hrT⟩ (hπ r), Real.log_exp]

end einstein

end
