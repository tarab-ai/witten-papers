/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.AntitoneWeight
import Geomlib.Manifold.Complete.Cutoff
import Geomlib.Manifold.Riemannian.Green
import Geomlib.Manifold.Riemannian.PolarCoordinates
import Geomlib.Manifold.Riemannian.Rescale
import Geomlib.Spectral.BishopGromovLimit
import Geomlib.Spectral.RadialProfile

/-!
# Comparison theorems for manifolds with `Ric ≥ 0`

The consequences of geodesic polar coordinates (`Geomlib.Manifold.Riemannian.PolarCoordinates`) for
a complete Riemannian manifold with `Ric ≥ 0`. The exponential map `e` at `p` with the properties
`HasCutLocus e` and `HasRiccati e` is an argument of the theorems.

## Main definitions

* `HasRiccati`: the equation of Riccati holds along the geodesics from `p`.
* `truncGreen n s`: the function `(t^{2-n} - s^{2-n})₊ / (n - 2)`.
* `modelNormSq`, `Rauch n`: the statement of Rauch's comparison theorem for the differential of the
  exponential map, for all complete manifolds of dimension `n`.

## Main statements

* `IsRiccati.trace_nonpos`: the comparison of the mean curvature of the distance spheres.
* `HasCutLocus.antitoneOn_jacobianAt`: the volume density does not increase along the rays.
* `HasCutLocus.hasRadialProfile`, `HasCutLocus.isBishopGromovAt`: the volume of the balls, and the
  inequality of Bishop and Gromov.
* `HasCutLocus.mvfderiv_dist`: the gradient of the distance inside the cut locus.
* `HasCutLocus.integral_green_mul_laplaceAt_nonneg`: the comparison of the Laplacian, integrated.
* `HasCutLocus.integral_kernel_mul_rayMean_le`: a bound for means over the distance spheres by a
  comparison function.
-/

open Set Filter Module Bundle MeasureTheory Metric MetricMeasure CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal NNReal

noncomputable section

universe w

private theorem norm_map_sphere {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ι : V ≃ₗᵢ[ℝ] W) (v : sphere (0 : V) 1) :
    ‖ι v‖ = 1 := by simp

section riccati

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

/-- The equation of Riccati holds along all geodesics `t ↦ e(t v)`, `|v| = 1`, as long as there is
no conjugate point. -/
def HasRiccati {p : M} (e : TangentSpace (𝓡 n) p → M) : Prop :=
  ∀ v : TangentSpace (𝓡 n) p, ‖v‖ = 1 → ∀ T > 0,
    (∀ t ∈ Ioo 0 T, 0 < jacobianAt (𝓡 n) e (t • v)) →
    ∃ (P : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (e (t • v)))
      (S : ℝ → Matrix (Fin n) (Fin n) ℝ), IsRiccati (𝓡 n) e v T P S

/-- The trace of the operator of Jacobi is the Ricci curvature. -/
theorem sum_jacobiAt_eq_ricciAt {ι : Type*} [Fintype ι] {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) x)) (v : TangentSpace (𝓡 n) x) :
    ∑ i, jacobiAt (𝓡 n) x v (b i) (b i) = ricciAt (𝓡 n) x v v := by
  rw [ricciAt_eq_trace, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : jacobiAt (𝓡 n) x v (b i) (b i) = riemannAt (𝓡 n) x ![b i, v, b i, v] := by
    rw [jacobiAt, riemannAt_swap_left, riemannAt_swap_right, neg_neg]
  rw [h1, real_inner_comm]
  rfl

variable {p : M} {e : TangentSpace (𝓡 n) p → M} {v : TangentSpace (𝓡 n) p} {T : ℝ}
  {P : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (e (t • v))} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}

/-- The frame of the equation of Riccati is an orthonormal basis. -/
def IsRiccati.basis (h : IsRiccati (𝓡 n) e v T P S) {t : ℝ} (ht : t ∈ Ico 0 T) :
    OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) (e (t • v))) :=
  OrthonormalBasis.mk (h.orthonormal t ht) (by
    have h1 : Fintype.card (Fin n) = finrank ℝ (TangentSpace (𝓡 n) (e (t • v))) := by
      rw [Fintype.card_fin]
      exact finrank_euclideanSpace_fin.symm
    exact ((h.orthonormal t ht).linearIndependent.span_eq_top_of_card_eq_finrank' h1).ge)

theorem IsRiccati.basis_apply (h : IsRiccati (𝓡 n) e v T P S) {t : ℝ} (ht : t ∈ Ico 0 T)
    (i : Fin n) : h.basis ht i = P i t := by simp [IsRiccati.basis]

/-- The trace of the curvature term is the Ricci curvature in the direction of the geodesic. -/
theorem IsRiccati.sum_jacobiAt (h : IsRiccati (𝓡 n) e v T P S) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∑ i, jacobiAt (𝓡 n) (e (t • v)) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) (P i t) (P i t) =
      ricciAt (𝓡 n) (e (t • v)) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t)
        (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) := by
  rw [← sum_jacobiAt_eq_ricciAt (h.basis ht)]
  exact Finset.sum_congr rfl fun i _ => by rw [h.basis_apply ht]

theorem IsRiccati.tendsto_trace (h : IsRiccati (𝓡 n) e v T P S) :
    Tendsto (fun t => (S t).trace) (𝓝[>] 0) (𝓝 0) := by
  simpa [Matrix.trace] using tendsto_finsetSum Finset.univ fun i _ => h.tendsto i i

theorem IsRiccati.continuousOn_trace (h : IsRiccati (𝓡 n) e v T P S) :
    ContinuousOn (fun t => (S t).trace) (Ioo 0 T) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact continuousOn_finsetSum _ fun i _ t ht =>
    (h.hasDerivAt t ht i i).continuousAt.continuousWithinAt

/-- The trace of the equation of Riccati, multiplied by `t²`. -/
theorem IsRiccati.hasDerivAt_sq_mul_trace (h : IsRiccati (𝓡 n) e v T P S) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : HasDerivAt (fun t => t ^ 2 * (S t).trace)
      (-(t ^ 2 * (∑ i, ∑ j, S t i j ^ 2 +
        ricciAt (𝓡 n) (e (t • v)) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t)
          (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t)))) t := by
  have h1 : HasDerivAt (fun t => (S t).trace) (∑ i, (-(2 / t) * S t i i - (S t * S t) i i -
      jacobiAt (𝓡 n) (e (t • v)) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) (P i t) (P i t)))
      t := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact HasDerivAt.fun_sum fun i _ => h.hasDerivAt t ht i i
  refine (((hasDerivAt_id t).fun_pow 2).mul h1).congr_deriv ?_
  have h2 : ∑ i, (S t * S t) i i = ∑ i, ∑ j, S t i j ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(h.isSymm t ht).apply j i, sq]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h2,
    h.sum_jacobiAt ⟨ht.1.le, ht.2⟩, Matrix.trace]
  have h3 := ht.1.ne'
  simp only [id, Matrix.diag_apply]
  push_cast
  field_simp
  ring

/-- **The comparison of the mean curvature**: for `Ric ≥ 0` the trace of `S` is not positive. -/
theorem IsRiccati.trace_nonpos (h : IsRiccati (𝓡 n) e v T P S) (hRic : RicciNonneg (𝓡 n) M)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : (S t).trace ≤ 0 := by
  have h1 : AntitoneOn (fun t => t ^ 2 * (S t).trace) (Ioo 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 T)
      (fun t ht => (h.hasDerivAt_sq_mul_trace ht).continuousAt.continuousWithinAt)
      (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ioo] at ht
      exact (h.hasDerivAt_sq_mul_trace ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at ht
      rw [(h.hasDerivAt_sq_mul_trace ht).deriv]
      have h2 : 0 ≤ ∑ i, ∑ j, S t i j ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      exact neg_nonpos.2 (mul_nonneg (sq_nonneg _) (add_nonneg h2 (hRic _ _)))
  have h2 : Tendsto (fun t => t ^ 2 * (S t).trace) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pow 2).tendsto' (0 : ℝ) 0 (by simp)).mono_left nhdsWithin_le_nhds
    simpa using h3.mul h.tendsto_trace
  have h3 : t ^ 2 * (S t).trace ≤ 0 := by
    refine ge_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact h1 ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le
  exact nonpos_of_mul_nonpos_right h3 (pow_pos ht.1 2)

theorem IsRiccati.intervalIntegrable_trace (h : IsRiccati (𝓡 n) e v T P S) {a b : ℝ}
    (ha : a ∈ Ico 0 T) (hb : b ∈ Ico 0 T) :
    IntervalIntegrable (fun t => (S t).trace) volume a b := by
  have key : ∀ r ∈ Ico 0 T, IntervalIntegrable (fun t => (S t).trace) volume 0 r := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | h0
    · exact .refl
    have h1 : Tendsto (fun t => (S t).trace) (𝓝[<] r) (𝓝 (S r).trace) :=
      ((h.continuousOn_trace r ⟨h0, hr.2⟩).continuousAt (Ioo_mem_nhds h0 hr.2)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hc : ContinuousOn (fun t => (S t).trace) (Ioo 0 r) :=
      h.continuousOn_trace.mono (Ioo_subset_Ioo_right hr.2.le)
    have h2 := continuousOn_Icc_extendFrom_Ioo hc h.tendsto_trace h1
    rw [← uIcc_of_le hr.1] at h2
    refine h2.intervalIntegrable.congr_uIoo fun t ht => ?_
    rw [uIoo_of_le hr.1] at ht
    exact extendFrom_extends hc t ht
  exact (key a ha).symm.trans (key b hb)

variable [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M] [BorelSpace M]

/-- If `t v` is inside the cut locus, there is a longer interval without conjugate points, and the
equation of Riccati holds on it. -/
theorem HasCutLocus.exists_isRiccati (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hR : HasRiccati e) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t) (hd : t • v ∈ segmentDomain e) :
    ∃ T > t, (∀ s ∈ Ico 0 T, s • v ∈ segmentDomain e) ∧
      ∃ (P : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (e (t • v)))
        (S : ℝ → Matrix (Fin n) (Fin n) ℝ), IsRiccati (𝓡 n) e v T P S := by
  have hcont : Continuous fun s : ℝ => s • v := by fun_prop
  have h1 : ∀ᶠ s in 𝓝 t, s • v ∈ segmentDomain e :=
    (hcont.tendsto t).eventually (hc.isOpen.mem_nhds hd)
  obtain ⟨T, hT, hTv⟩ := (h1.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : Ioi t ∈ 𝓝[>] t)).exists
  have hT0 : 0 < T := ht.trans hTv
  have h2 : ∀ s ∈ Ico 0 T, s • v ∈ segmentDomain e := fun s hs => by
    have h3 := he.smul_mem_segmentDomain hT (div_nonneg hs.1 hT0.le) ((div_le_one hT0).2 hs.2.le)
    simpa [smul_smul, div_mul_cancel₀ _ hT0.ne'] using h3
  exact ⟨T, hTv, h2, hR v hv T hT0 fun s hs => hc.jacobian_pos _ (h2 s ⟨hs.1.le, hs.2⟩)⟩

/-- **The volume density does not increase along the rays**, if `Ric ≥ 0`. -/
theorem HasCutLocus.antitoneOn_jacobianAt (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M) (hv : ‖v‖ = 1) :
    AntitoneOn (fun t : ℝ => (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (t • v))
      (Ioi 0) := by
  intro s hs t ht hst
  have hs0 : 0 < s := hs
  have ht0 : 0 < t := ht
  beta_reduce
  by_cases hd : t • v ∈ segmentDomain e
  · obtain ⟨T, hT, h1, P, S, h⟩ := hc.exists_isRiccati he hR hv ht0 hd
    have hsT : s < T := hst.trans_lt hT
    rw [indicator_of_mem hd, indicator_of_mem (h1 s ⟨hs0.le, hsT⟩), h.jacobian t ⟨ht0, hT⟩,
      h.jacobian s ⟨hs0, hsT⟩, Real.exp_le_exp, ← sub_nonpos,
      intervalIntegral.integral_interval_sub_left
        (h.intervalIntegrable_trace ⟨le_rfl, ht0.trans hT⟩ ⟨ht0.le, hT⟩)
        (h.intervalIntegrable_trace ⟨le_rfl, ht0.trans hT⟩ ⟨hs0.le, hsT⟩),
      intervalIntegral.integral_of_le hst]
    exact setIntegral_nonpos measurableSet_Ioc fun u hu =>
      h.trace_nonpos hRic ⟨hs0.trans hu.1, hu.2.trans_lt hT⟩
  · rw [indicator_of_notMem hd]
    exact indicator_nonneg (fun _ _ => jacobianAt_nonneg e _) _

/-- The volume density is at most that of the Euclidean space, if `Ric ≥ 0`. -/
theorem HasCutLocus.indicator_jacobianAt_le_one (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t) :
    (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (t • v) ≤ 1 := by
  by_cases hd : t • v ∈ segmentDomain e
  · obtain ⟨T, hT, h1, P, S, h⟩ := hc.exists_isRiccati he hR hv ht hd
    rw [indicator_of_mem hd, h.jacobian t ⟨ht, hT⟩, Real.exp_le_one_iff,
      intervalIntegral.integral_of_le ht.le]
    exact setIntegral_nonpos measurableSet_Ioc fun u hu =>
      h.trace_nonpos hRic ⟨hu.1, hu.2.trans_lt hT⟩
  · rw [indicator_of_notMem hd]
    exact zero_le_one

/-! ### The profile of the volume -/

variable (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p)

omit [IsRiemannianManifold (𝓡 n) M] in
/-- A mean over the distance spheres, for a continuous function, is a measurable function on the
unit sphere. -/
theorem HasCutLocus.measurable_indicator_sphere (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    {f : M → ℝ} (hf : Continuous f) (t : ℝ) :
    Measurable fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      (segmentDomain e).indicator (fun w => f (e w) * jacobianAt (𝓡 n) e w) (t • ι v) := by
  have h1 : Continuous fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => t • ι v := by
    have h2 : Continuous fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        t • (v : EuclideanSpace ℝ (Fin n)) := by fun_prop
    simpa only [Function.comp_def, map_smul] using ι.continuous.comp h2
  exact Measurable.indicator
    (f := fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      f (e (t • ι v)) * jacobianAt (𝓡 n) e (t • ι v))
    (s := (fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => t • ι v) ⁻¹' segmentDomain e)
    (((hf.comp he.contMDiff.continuous).comp h1).mul
      ((continuous_jacobianAt he.contMDiff).comp h1)).measurable
    (hc.isOpen.preimage h1).measurableSet

/-- The function in the definition of `rayMean` is integrable over the unit sphere, for a bounded
continuous function `f` on a manifold with `Ric ≥ 0`. -/
theorem HasCutLocus.integrable_indicator_sphere (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M) {f : M → ℝ} (hf : Continuous f) {t : ℝ}
    (ht : 0 < t) {C : ℝ} (hC : ∀ x, dist x p ≤ t → |f x| ≤ C) :
    Integrable (fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      (segmentDomain e).indicator (fun w => f (e w) * jacobianAt (𝓡 n) e w) (t • ι v))
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  refine Integrable.of_bound (hc.measurable_indicator_sphere ι he hf t).aestronglyMeasurable |C|
    (.of_forall fun v => ?_)
  by_cases hd : t • ι v ∈ segmentDomain e
  · have h1 := hc.indicator_jacobianAt_le_one he hR hRic (norm_map_sphere ι v) ht
    rw [indicator_of_mem hd] at h1
    have h2 : dist (e (t • ι v)) p ≤ t := by
      rw [dist_comm, he.dist_eq hd, norm_smul, norm_map_sphere, mul_one,
        Real.norm_of_nonneg ht.le]
    rw [indicator_of_mem hd, norm_mul, Real.norm_of_nonneg (jacobianAt_nonneg e _)]
    calc ‖f (e (t • ι v))‖ * jacobianAt (𝓡 n) e (t • ι v) ≤ |C| * 1 := by
          gcongr
          · exact jacobianAt_nonneg e _
          · exact (hC _ h2).trans (le_abs_self C)
      _ = |C| := mul_one _
  · rw [indicator_of_notMem hd, norm_zero]
    exact abs_nonneg C

/-- The profile `t ↦ rayMean e ι 1 t` does not increase. -/
theorem HasCutLocus.antitoneOn_rayMean (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M) :
    AntitoneOn (rayMean e ι fun _ => 1) (Ioi 0) := by
  intro s hs t ht hst
  have hi : ∀ u : ℝ, 0 < u → _ := fun u hu =>
    hc.integrable_indicator_sphere ι he hR hRic continuous_const (f := fun _ => 1) hu (C := 1)
      (by simp)
  rw [rayMean, rayMean, average_eq, average_eq, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono (hi t ht) (hi s hs) fun v => ?_)
    (inv_nonneg.2 measureReal_nonneg)
  simpa only [one_mul] using hc.antitoneOn_jacobianAt he hR hRic (norm_map_sphere ι v) hs ht hst

theorem HasCutLocus.rayMean_one_le_one (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M) {t : ℝ} (ht : 0 < t) :
    rayMean e ι (fun _ => 1) t ≤ 1 := by
  have h1 : ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (segmentDomain e).indicator (fun w => 1 * jacobianAt (𝓡 n) e w) (t • ι v)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ≤
      ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    refine integral_mono (hc.integrable_indicator_sphere ι he hR hRic continuous_const
      (f := fun _ => 1) ht (C := 1) (by simp)) (integrable_const _) fun v => ?_
    simpa only [one_mul] using hc.indicator_jacobianAt_le_one he hR hRic (norm_map_sphere ι v) ht
  rw [integral_const, smul_eq_mul, mul_one] at h1
  rw [rayMean, average_eq, smul_eq_mul]
  exact inv_mul_le_one_of_le₀ h1 measureReal_nonneg

/-- **The volume of the balls round `p`**: the mean of the volume density over the unit sphere is a
profile that does not increase. -/
theorem HasCutLocus.hasRadialProfile (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e) (hn : 0 < n)
    (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M) :
    HasRadialProfile n (vol n M) p (rayMean e ι fun _ => 1) := by
  refine ⟨hc.antitoneOn_rayMean ι he hR hRic, fun r _ => rayMean_nonneg ι (fun _ => zero_le_one) r,
    ?_⟩
  have hd : Measurable fun x : M => dist x p := (continuous_id.dist continuous_const).measurable
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm := (hc.measurable_polarDensity he ι).ennreal_ofReal
  have h0 : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
      (volume.restrict (Ioi (0 : ℝ))), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have hfd : Measurable fun x => f (dist x p) := hf.comp hd
  have hθ : AEMeasurable (fun r => ENNReal.ofReal (n * omega n * r ^ (n - 1) *
      rayMean e ι (fun _ => 1) r)) (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Measurable fun r : ℝ => n * omega n * r ^ (n - 1)).aemeasurable.mul
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi
        (hc.antitoneOn_rayMean ι he hR hRic))).ennreal_ofReal
  have hfm : Measurable fun z => f (dist (polarMap e ι z) p) :=
    hfd.comp (he.continuous_polarMap ι).measurable
  rw [lintegral_map hf hd, lintegral_withDensity_eq_lintegral_mul₀ hθ hf.aemeasurable,
    ← hc.map_polarMeasure he hn ι, lintegral_map hfd (he.continuous_polarMap ι).measurable,
    polarMeasure, lintegral_withDensity_eq_lintegral_mul₀ hm.aemeasurable hfm.aemeasurable]
  have h1 : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
      (volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (polarDensity e ι z) * f (dist (polarMap e ι z) p) =
        ENNReal.ofReal (polarDensity e ι z) * f z.2 := by
    filter_upwards [h0] with z hz
    rw [polarDensity, polarMap]
    by_cases h : z.2 • ι z.1 ∈ segmentDomain e
    · rw [dist_comm, he.dist_eq h, norm_smul, norm_map_sphere, mul_one, Real.norm_of_nonneg hz.le]
    · rw [indicator_of_notMem h, mul_zero, ENNReal.ofReal_zero, zero_mul, zero_mul]
  simp only [Pi.mul_apply]
  have h5 : Measurable fun z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ =>
      ENNReal.ofReal (polarDensity e ι z) * f z.2 := hm.mul (hf.comp measurable_snd)
  rw [lintegral_congr_ae h1, lintegral_prod_symm _ h5.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have h2 : Measurable fun v => ENNReal.ofReal (polarDensity e ι (v, t)) :=
    hm.comp measurable_prodMk_right
  dsimp only
  rw [lintegral_mul_const _ h2, ← ofReal_integral_eq_lintegral_ofReal _
    (.of_forall fun v => polarDensity_nonneg e ι ht0.le)]
  · congr 2
    simp only [polarDensity]
    have h3 := integral_sphere_eq (e := e) ι hn (fun _ => 1) t
    simp only [one_mul] at h3
    rw [integral_const_mul, h3]
    ring
  · have h3 := (hc.integrable_indicator_sphere ι he hR hRic continuous_const (f := fun _ => 1) ht0
      (C := 1) (by simp)).const_mul (t ^ (n - 1))
    simp only [one_mul] at h3
    exact h3

/-- **The inequality of Bishop and Gromov**, from geodesic polar coordinates. -/
theorem HasCutLocus.isBishopGromovAt (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e) (hn : 0 < n)
    (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M) : IsBishopGromovAt n (vol n M) p :=
  (hc.hasRadialProfile ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).equiv
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)) (Equiv.refl _)) he hn hR hRic).isBishopGromovAt

end riccati

/-! ### The truncated Green function -/

section green

/-- The function `(t^{2-n} - s^{2-n})₊ / (n - 2)`: as a function of the distance to a point of `ℝⁿ`
this is the Green function of the ball of radius `s`, up to the factor `n ω`. -/
def truncGreen (n : ℕ) (s t : ℝ) : ℝ := max ((t ^ (n - 2))⁻¹ - (s ^ (n - 2))⁻¹) 0 / (n - 2)

variable {n : ℕ} {s t ε : ℝ}

theorem truncGreen_nonneg (hn : 2 ≤ n) (s t : ℝ) : 0 ≤ truncGreen n s t :=
  div_nonneg (le_max_right _ _) (sub_nonneg.2 (by exact_mod_cast hn))

theorem truncGreen_of_le (hs : 0 < s) (ht : s ≤ t) : truncGreen n s t = 0 := by
  have h1 : (t ^ (n - 2))⁻¹ ≤ (s ^ (n - 2))⁻¹ := by gcongr
  rw [truncGreen, max_eq_right (sub_nonpos.2 h1), zero_div]

theorem truncGreen_of_lt (ht : 0 < t) (hts : t ≤ s) :
    truncGreen n s t = ((t ^ (n - 2))⁻¹ - (s ^ (n - 2))⁻¹) / (n - 2) := by
  have h1 : (s ^ (n - 2))⁻¹ ≤ (t ^ (n - 2))⁻¹ := by gcongr
  rw [truncGreen, max_eq_left (sub_nonneg.2 h1)]

theorem truncGreen_anti (hn : 2 ≤ n) (ht : 0 < t) (h : t ≤ ε) :
    truncGreen n s ε ≤ truncGreen n s t := by
  have h1 : (ε ^ (n - 2))⁻¹ ≤ (t ^ (n - 2))⁻¹ := by gcongr
  have h2 : (0 : ℝ) ≤ n - 2 := sub_nonneg.2 (by exact_mod_cast hn)
  rw [truncGreen, truncGreen]
  gcongr

private theorem hasDerivAt_inv_pow (hn : 3 ≤ n) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t ^ (n - 2))⁻¹) (-((n - 2) * (t ^ (n - 1))⁻¹)) t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h1 := (hasDerivAt_pow (m + 1) t).fun_inv (pow_pos ht _).ne'
  refine h1.congr_deriv ?_
  have h2 := ht.ne'
  simp only [Nat.add_sub_cancel]
  rw [show m + 3 - 1 = m + 2 by omega]
  push_cast
  field_simp
  ring

private theorem hasDerivAt_truncGreen (hn : 3 ≤ n) (ht : t ∈ Ioo 0 s) :
    HasDerivAt (truncGreen n s) (-(t ^ (n - 1))⁻¹) t := by
  have h0 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 := ((hasDerivAt_inv_pow hn ht.1).sub_const (s ^ (n - 2))⁻¹).div_const ((n : ℝ) - 2)
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq ?_
  · field_simp
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu using truncGreen_of_lt hu.1 hu.2.le

/-- The derivative of `t ↦ truncGreen n s (max t ε)`, away from `ε` and `s`. -/
theorem hasDerivAt_truncGreen_max (hn : 3 ≤ n) (hs : 0 < s) (ht : 0 < t) (h1 : t ≠ ε)
    (h2 : t ≠ s) : HasDerivAt (fun t => truncGreen n s (max t ε))
      ((Ioo ε s).indicator (fun t => -(t ^ (n - 1))⁻¹) t) t := by
  rcases h1.lt_or_gt with h1 | h1
  · rw [indicator_of_notMem fun h : t ∈ Ioo ε s => absurd h.1 h1.not_gt]
    refine (hasDerivAt_const t (truncGreen n s ε)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h1] with u hu
    rw [max_eq_right hu.le]
  · rcases h2.lt_or_gt with h2 | h2
    · rw [indicator_of_mem (show t ∈ Ioo ε s from ⟨h1, h2⟩)]
      refine (hasDerivAt_truncGreen hn ⟨ht, h2⟩).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h1] with u hu
      rw [max_eq_left hu.le]
    · rw [indicator_of_notMem fun h : t ∈ Ioo ε s => absurd h.2 h2.not_gt]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h2] with u hu
      exact truncGreen_of_le hs (hu.le.trans (le_max_left _ _))

/-- The function `t ↦ truncGreen n s (max t ε)` is Lipschitz. -/
theorem exists_lipschitzWith_truncGreen_max (hn : 3 ≤ n) (s : ℝ) (hε : 0 < ε) :
    ∃ K, LipschitzWith K fun t => truncGreen n s (max t ε) := by
  have h2 : (0 : ℝ) < n - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 : LipschitzOnWith (Real.toNNReal ((n - 2) * (ε ^ (n - 1))⁻¹))
      (fun t : ℝ => (t ^ (n - 2))⁻¹) (Ici ε) := by
    refine (convex_Ici ε).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => (hasDerivAt_inv_pow hn (hε.trans_le ht)).hasDerivWithinAt) fun t ht => ?_
    have ht0 : 0 < t := hε.trans_le ht
    have ht' : ε ≤ t := ht
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity), norm_neg,
      Real.norm_of_nonneg (by positivity)]
    gcongr
  have h3 : LipschitzWith 1 fun t : ℝ => max t ε := LipschitzWith.id.max_const ε
  have h4 := lipschitzOnWith_univ.1 (h1.comp (s := univ) (lipschitzOnWith_univ.2 h3)
    fun t _ => le_max_right t ε)
  have h5 := (((h4.sub (LipschitzWith.const (s ^ (n - 2))⁻¹)).max_const 0))
  have h6 := (lipschitzWith_smul ((n : ℝ) - 2)⁻¹).comp h5
  have h7 : (fun t => truncGreen n s (max t ε)) = (fun x : ℝ => ((n : ℝ) - 2)⁻¹ • x) ∘ fun t =>
      max (((fun t : ℝ => (t ^ (n - 2))⁻¹) ∘ fun t => max t ε) t - (s ^ (n - 2))⁻¹) 0 := by
    funext t
    simp only [truncGreen, Function.comp_apply, smul_eq_mul]
    rw [div_eq_inv_mul]
  rw [h7]
  exact ⟨_, h6⟩

/-- A weighted integral of a derivative against a function that does not increase. -/
private theorem neg_integral_mul_deriv_le {F q : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hF0 : ∀ t, 0 ≤ F t)
    (hq : AntitoneOn q (Ioi 0)) (hq0 : ∀ t, 0 < t → 0 ≤ q t) (hq1 : ∀ t, 0 < t → q t ≤ 1)
    (hε : 0 < ε) (hεs : ε < s) : -∫ t in ε..s, deriv F t * q t ≤ F ε := by
  have hs := hε.trans hεs
  have hqm : AEStronglyMeasurable q (volume.restrict (Ioc 0 s)) :=
    ((aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hq).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).aestronglyMeasurable
  have hqb : ∀ᵐ t ∂volume.restrict (Ioc 0 s), ‖q t‖ ≤ 1 :=
    (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht => by
      rw [Real.norm_of_nonneg (hq0 t ht.1)]
      exact hq1 t ht.1)
  have hdc : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hqi : IntervalIntegrable q volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).2
      (Integrable.of_bound hqm 1 hqb)
  let g : ℝ → ℝ := fun t => if t ≤ ε then -(F ε / ε) else -deriv F t
  have hg1 : ∀ t ∈ uIoc 0 ε, g t = -(F ε / ε) := fun t ht => by
    rw [uIoc_of_le hε.le] at ht
    exact ite_eq_left ht.2
  have hg2 : ∀ r, ε ≤ r → ∀ t ∈ uIoc ε r, g t = -deriv F t := fun r hr t ht => by
    rw [uIoc_of_le hr] at ht
    exact ite_eq_right (not_le.2 ht.1)
  have hi1 : IntervalIntegrable g volume 0 ε :=
    (intervalIntegrable_const (c := -(F ε / ε))).congr fun t ht => (hg1 t ht).symm
  have hi2 : ∀ r, ε ≤ r → IntervalIntegrable g volume ε r := fun r hr =>
    (hdc.neg.intervalIntegrable ε r).congr fun t ht => (hg2 r hr t ht).symm
  have hsub1 : IntervalIntegrable q volume 0 ε := hqi.mono_set (by
    rw [uIcc_of_le hε.le, uIcc_of_le hs.le]
    exact Icc_subset_Icc_right hεs.le)
  have hsub2 : IntervalIntegrable q volume ε s := hqi.mono_set (by
    rw [uIcc_of_le hεs.le, uIcc_of_le hs.le]
    exact Icc_subset_Icc_left hε.le)
  have hj1 : IntervalIntegrable (fun t => g t * q t) volume 0 ε :=
    (hsub1.const_mul (-(F ε / ε))).congr fun t ht => by
      rw [hg1 t ht]
  have hj2 : IntervalIntegrable (fun t => g t * q t) volume ε s :=
    (hsub2.continuousOn_mul hdc.neg.continuousOn).congr fun t ht => by
      rw [hg2 s hεs.le t ht]
      rfl
  have key := intervalIntegral_mul_antitoneOn_nonpos (g := g) (θ := q) hs.le
    (hi1.trans (hi2 s hεs.le)) (fun t ht => ?_)
    (hq.mono Ioo_subset_Ioi_self) (fun t ht => hq0 t ht.1) (hj1.trans hj2)
  · rw [← intervalIntegral.integral_add_adjacent_intervals hj1 hj2,
      intervalIntegral.integral_congr_ae (g := fun t => -(F ε / ε) * q t)
        (.of_forall fun t ht => by rw [hg1 t ht]),
      intervalIntegral.integral_congr_ae (a := ε) (g := fun t => -(deriv F t * q t))
        (.of_forall fun t ht => by rw [hg2 s hεs.le t ht, neg_mul]),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_neg] at key
    have h1 : ∫ t in (0 : ℝ)..ε, q t ≤ ε := by
      calc ∫ t in (0 : ℝ)..ε, q t ≤ ∫ _ in (0 : ℝ)..ε, 1 := by
            refine intervalIntegral.integral_mono_on_of_le_Ioo hε.le hsub1
              intervalIntegrable_const fun t ht => hq1 t ht.1
        _ = ε := by simp
    have h2 : F ε / ε * ∫ t in (0 : ℝ)..ε, q t ≤ F ε / ε * ε :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg (hF0 ε) hε.le)
    rw [div_mul_cancel₀ _ hε.ne'] at h2
    linarith
  · rcases le_total t ε with h | h
    · rw [intervalIntegral.integral_congr_ae (g := fun _ => -(F ε / ε)) (.of_forall fun u hu => by
        rw [uIoc_of_le ht.1] at hu
        exact ite_eq_left (hu.2.trans h)), intervalIntegral.integral_const, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1])
        (neg_nonpos.2 (div_nonneg (hF0 ε) hε.le))
    · rw [← intervalIntegral.integral_add_adjacent_intervals hi1 (hi2 t h),
        intervalIntegral.integral_congr_ae (g := fun _ => -(F ε / ε)) (.of_forall fun u hu =>
          hg1 u hu),
        intervalIntegral.integral_congr_ae (a := ε) (g := fun t => -deriv F t) (.of_forall
          fun u hu => hg2 t h u hu), intervalIntegral.integral_neg (a := ε),
        intervalIntegral.integral_deriv_eq_sub (fun u _ => (hF.differentiable (by simp)) u)
          (hdc.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
      have h1 : (ε - 0) * -(F ε / ε) = -F ε := by field_simp; ring
      have h2 := hF0 t
      linarith

end green

/-! ### The gradient of the distance -/

section distance

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M]
  {p : M} {e : TangentSpace (𝓡 n) p → M} {v : TangentSpace (𝓡 n) p}

/-- **The gradient of the distance** to `p` at a point inside the cut locus is the velocity of the
geodesic from `p`. -/
theorem HasCutLocus.mvfderiv_dist [MeasurableSpace M] [BorelSpace M] (hc : HasCutLocus e)
    (he : IsExpAt (𝓡 n) p e) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t) (hd : t • v ∈ segmentDomain e)
    (hm : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun x => dist x p) (e (t • v)))
    (u : TangentSpace (𝓡 n) (e (t • v))) :
    mvfderiv (𝓡 n) (fun x => dist x p) (e (t • v)) u =
      inner ℝ (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) u := by
  set γ' := velocity (𝓡 n) (fun t : ℝ => e (t • v)) t with hγ'
  set g := gradAt (𝓡 n) (fun x => dist x p) (e (t • v)) with hg
  have h1 : ‖g‖ ≤ 1 := by
    rw [hg, norm_gradAt]
    exact norm_mvfderiv_dist_le (I := 𝓡 n) p _
  have h2 : ‖γ'‖ = 1 := (he.norm_velocity v t).trans hv
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => e (t • v)) t :=
    (he.isGeodesic v).1.mdifferentiableAt (by simp)
  have h3 : inner ℝ g γ' = 1 := by
    rw [hg, inner_gradAt]
    have h4 := hasDerivAt_comp_velocity (γ := fun t : ℝ => e (t • v)) (t := t) hm hγ
    have hcont : Continuous fun s : ℝ => s • v := by fun_prop
    have h5 : (fun s : ℝ => dist (e (s • v)) p) =ᶠ[𝓝 t] fun s => s := by
      filter_upwards [(hcont.tendsto t).eventually (hc.isOpen.mem_nhds hd), lt_mem_nhds ht]
        with s hs hs0
      rw [dist_comm, he.dist_eq hs, norm_smul, hv, mul_one, Real.norm_of_nonneg hs0.le]
    exact h4.unique ((hasDerivAt_id t).congr_of_eventuallyEq h5)
  have h4 : g = γ' := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    refine le_antisymm ?_ (sq_nonneg _)
    rw [norm_sub_sq_real, h3, h2]
    nlinarith [norm_nonneg g]
  rw [← inner_gradAt, ← hg, h4]

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] in
/-- The chain rule for a function of the distance. -/
theorem mvfderiv_comp_dist {φ : ℝ → ℝ} {φ' : ℝ} {x : M}
    (hm : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun x => dist x p) x)
    (hφ : HasDerivAt φ φ' (dist x p)) (u : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun x => φ (dist x p)) x u =
      φ' * mvfderiv (𝓡 n) (fun x => dist x p) x u := by
  have h1 := hφ.hasFDerivAt.hasMFDerivAt.comp x hm.hasMFDerivAt
  have h2 := h1.mfderiv
  have h3 := congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] ℝ => L u) h2
  refine h3.trans ?_
  exact mul_comm _ _

omit [IsRiemannianManifold (𝓡 n) M] in
/-- The Laplacian of a smooth function is continuous. -/
theorem continuous_laplaceAt {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Continuous (laplaceAt (𝓡 n) f) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨W, -, hW, hb⟩ := exists_contMDiff_orthonormalFrame x
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x))
  have hg := hf.gradAt
  have h1 : ContinuousAt (fun y => ∑ i, hessAt (𝓡 n) f y (W i y) (W i y)) x := by
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (contMDiffAt_inner_tangent (contMDiffAt_leviCivitaConnection (hW i x) (hg x))
      (hW i x)).continuousAt
  refine h1.congr ?_
  filter_upwards [hb] with y hy
  obtain ⟨b', hb'⟩ := hy
  let L : TangentSpace (𝓡 n) y →ₗ[ℝ] TangentSpace (𝓡 n) y :=
    (leviCivitaConnection (𝓡 n) M (gradAt (𝓡 n) f) y).toLinearMap
  have h2 : ∀ {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℝ (TangentSpace (𝓡 n) y)),
      ∑ i, hessAt (𝓡 n) f y (b i) (b i) = LinearMap.trace ℝ _ L := fun b => by
    rw [L.trace_eq_sum_inner b]
    exact Finset.sum_congr rfl fun i _ => (real_inner_comm _ _).symm
  rw [laplaceAt, h2, ← h2 b']
  exact Finset.sum_congr rfl fun i _ => by rw [hb']

end distance

/-! ### The comparison of the Laplacian, integrated -/

section comparison

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M]
  [MeasurableSpace M] [BorelSpace M]
  {p : M} {e : TangentSpace (𝓡 n) p → M}
  (ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p)

private theorem ae_mdifferentiableAt_dist (p : M) :
    ∀ᵐ x ∂vol n M, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun x => dist x p) x := by
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  have h1 : IsLocallyHaarOn (𝓡 n) univ (vol n M) := by
    rw [vol_eq_riemannianVolume]
    exact isLocallyHaarOn_riemannianVolume
  exact (h1.ae_mdifferentiableAt isOpen_univ
    (LipschitzWith.dist_left p).locallyLipschitz.locallyLipschitzOn.mlocallyLipschitzOn).mono
      fun x hx => hx (mem_univ x)

variable [CompleteSpace M]

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [MeasurableSpace M] [BorelSpace M] in
/-- The function `truncGreen n s (max (d_p) ε)` on a complete manifold has a compact support. -/
theorem hasCompactSupport_truncGreen_max_dist {s ε : ℝ} (hs : 0 < s) :
    HasCompactSupport fun x : M => truncGreen n s (max (dist x p) ε) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have := (IsRiemannianManifold.hasIntermediatePoints (𝓡 n) M).properSpace
  refine HasCompactSupport.intro (isCompact_closedBall p s) fun x hx => ?_
  rw [mem_closedBall, not_le] at hx
  exact truncGreen_of_le hs (hx.le.trans (le_max_left _ _))

/-- The derivative of the function `f ∘ γ_v` with the weight of the volume, on one ray. -/
private theorem green_ray (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e) (hn : 3 ≤ n)
    (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (h0 : ∀ x, 0 ≤ f x) {s ε : ℝ} (hε : 0 < ε) (hεs : ε < s) :
    -∫ x, truncGreen n s (max (dist x p) ε) * laplaceAt (𝓡 n) f x ∂vol n M ≤
      ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (e (ε • ι v))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hn0 : 0 < n := by omega
  have hs := hε.trans hεs
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  obtain ⟨K, hK⟩ := exists_lipschitzWith_truncGreen_max hn s hε
  have hφ : LipschitzWith (K * 1) fun x : M => truncGreen n s (max (dist x p) ε) :=
    hK.comp (LipschitzWith.dist_left p)
  have hsm : Continuous fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => ε • ι v := by
    have h2 : Continuous fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        ε • (v : EuclideanSpace ℝ (Fin n)) := by fun_prop
    simpa only [Function.comp_def, map_smul] using ι.continuous.comp h2
  rw [integral_mul_laplaceAt hf ⟨_, hφ⟩ (hasCompactSupport_truncGreen_max_dist hs), neg_neg]
  set h : M → ℝ := fun x =>
    mvfderiv (𝓡 n) (fun x => truncGreen n s (max (dist x p) ε)) x (gradAt (𝓡 n) f x) with hh
  by_cases hi : Integrable h (vol n M)
  swap
  · rw [integral_undef hi]
    exact integral_nonneg fun v => h0 _
  -- the integrand in polar coordinates
  let F : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℝ := fun v t => f (e (t • ι v))
  let q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ → ℝ := fun v t =>
    (segmentDomain e).indicator (jacobianAt (𝓡 n) e) (t • ι v)
  let L : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ := fun z =>
    (Ioo ε s).indicator (fun t => -(deriv (F z.1) t * q z.1 t)) z.2
  have hm := (he.continuous_polarMap ι).measurable
  have hae1 : ∀ᵐ z ∂σ.prod (volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (polarDensity e ι z) ≠ 0 →
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun x => dist x p) (polarMap e ι z) := by
    have h1 := ae_mdifferentiableAt_dist (n := n) p
    rw [← hc.map_polarMeasure he hn0 ι] at h1
    exact (ae_withDensity_iff (hc.measurable_polarDensity he ι).ennreal_ofReal).1
      (ae_of_ae_map hm.aemeasurable h1)
  have hae2 : ∀ᵐ z ∂σ.prod (volume.restrict (Ioi (0 : ℝ))), 0 < z.2 ∧ z.2 ≠ ε ∧ z.2 ≠ s := by
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun t : ℝ => 0 < t ∧ t ≠ ε ∧ t ≠ s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Measure.ae_ne volume ε), ae_restrict_of_ae (Measure.ae_ne volume s)]
      with t h1 h2 h3 using ⟨h1, h2, h3⟩
  have hae : (fun z => polarDensity e ι z * h (polarMap e ι z)) =ᵐ[
      σ.prod (volume.restrict (Ioi (0 : ℝ)))] L := by
    filter_upwards [hae1, hae2] with z h1 ⟨h2, h3, h4⟩
    by_cases hd : z.2 • ι z.1 ∈ segmentDomain e
    · have hv := norm_map_sphere ι z.1
      have hJ := hc.jacobian_pos _ hd
      have hpd : polarDensity e ι z = z.2 ^ (n - 1) * jacobianAt (𝓡 n) e (z.2 • ι z.1) := by
        rw [polarDensity, indicator_of_mem hd]
      have hdiff := h1 (ENNReal.ofReal_pos.2 (hpd ▸ mul_pos (pow_pos h2 _) hJ)).ne'
      have hdist : dist (e (z.2 • ι z.1)) p = z.2 := by
        rw [dist_comm, he.dist_eq hd, norm_smul, hv, mul_one, Real.norm_of_nonneg h2.le]
      have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => e (t • ι z.1)) z.2 :=
        (he.isGeodesic (ι z.1)).1.mdifferentiableAt (by simp)
      have h5 : h (polarMap e ι z) = (Ioo ε s).indicator (fun t => -(t ^ (n - 1))⁻¹) z.2 *
          deriv (F z.1) z.2 := by
        have h6 := hasDerivAt_truncGreen_max hn hs h2 h3 h4
        rw [← hdist] at h6
        have h7 := mvfderiv_comp_dist (φ := fun t => truncGreen n s (max t ε)) hdiff h6
          (gradAt (𝓡 n) f (e (z.2 • ι z.1)))
        rw [hdist] at h7
        refine h7.trans ?_
        congr 1
        have h8 := hc.mvfderiv_dist he hv h2 hd hdiff (gradAt (𝓡 n) f (e (z.2 • ι z.1)))
        refine h8.trans ?_
        rw [real_inner_comm, inner_gradAt]
        exact (hasDerivAt_comp_velocity (γ := fun t : ℝ => e (t • ι z.1)) (t := z.2)
          (hf.mdifferentiableAt (by simp)) hγ).deriv.symm
      rw [h5, hpd]
      simp only [L, q]
      by_cases h6 : z.2 ∈ Ioo ε s
      · rw [indicator_of_mem h6, indicator_of_mem h6, indicator_of_mem hd]
        have := (pow_pos h2 (n - 1)).ne'
        field_simp
      · rw [indicator_of_notMem h6, indicator_of_notMem h6]
        ring
    · have h5 : polarDensity e ι z = 0 := by rw [polarDensity, indicator_of_notMem hd, mul_zero]
      have h6 : q z.1 z.2 = 0 := indicator_of_notMem hd _
      simp only [L]
      rw [h5, zero_mul]
      by_cases h7 : z.2 ∈ Ioo ε s
      · rw [indicator_of_mem h7, h6, mul_zero, neg_zero]
      · rw [indicator_of_notMem h7]
  have hL : Integrable L (σ.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    ((hc.integrable_polar_iff he hn0 ι hi.aestronglyMeasurable).1 hi).congr hae
  rw [hc.integral_polar he hn0 ι hi, integral_congr_ae hae, integral_prod _ hL]
  refine integral_mono hL.integral_prod_left ?_ fun v => ?_
  · exact ((hf.continuous.comp he.contMDiff.continuous).comp hsm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · have hv := norm_map_sphere ι v
    have hF : ContDiff ℝ 1 (F v) :=
      ((hf.comp (he.isGeodesic (ι v)).1).contDiff).of_le (by simp)
    have h1 := neg_integral_mul_deriv_le (q := q v) hF (fun t => h0 _)
      (hc.antitoneOn_jacobianAt he hR hRic hv)
      (fun t _ => indicator_nonneg (fun _ _ => jacobianAt_nonneg e _) _)
      (fun t ht => hc.indicator_jacobianAt_le_one he hR hRic hv ht) hε hεs
    have h2 : Ioi (0 : ℝ) ∩ Ioo ε s = Ioo ε s := inter_eq_right.2 fun t ht => hε.trans ht.1
    simp only [L]
    rw [setIntegral_indicator measurableSet_Ioo, h2, integral_neg,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hεs.le]
    exact h1

/-- **The comparison of the Laplacian, integrated**: on a complete manifold with `Ric ≥ 0` let
`G_s = (d_p^{2-n} - s^{2-n})₊ / (n - 2)`. A smooth function `f ≥ 0` with `f(p) = 0` satisfies
`∫ G_s Δf ≥ 0`. -/
theorem HasCutLocus.integral_green_mul_laplaceAt_nonneg (hc : HasCutLocus e)
    (he : IsExpAt (𝓡 n) p e) (hn : 3 ≤ n) (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (h0 : ∀ x, 0 ≤ f x) (hp : f p = 0) {s : ℝ}
    (hs : 0 < s) :
    0 ≤ ∫ x, truncGreen n s (dist x p) * laplaceAt (𝓡 n) f x ∂vol n M := by
  by_cases hi : Integrable (fun x => truncGreen n s (dist x p) * laplaceAt (𝓡 n) f x) (vol n M)
  swap
  · rw [integral_undef hi]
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
  have h1 : Tendsto (fun ε : ℝ => ∫ x, truncGreen n s (max (dist x p) ε) *
      laplaceAt (𝓡 n) f x ∂vol n M) (𝓝[>] 0)
      (𝓝 (∫ x, truncGreen n s (dist x p) * laplaceAt (𝓡 n) f x ∂vol n M)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖truncGreen n s (dist x p) * laplaceAt (𝓡 n) f x‖) ?_ ?_ hi.norm ?_
    · filter_upwards [hev] with ε hε
      obtain ⟨K, hK⟩ := exists_lipschitzWith_truncGreen_max hn s hε.1
      exact (integrable_mul_laplaceAt hf ⟨_, hK.comp (LipschitzWith.dist_left p)⟩
        (hasCompactSupport_truncGreen_max_dist hs)).aestronglyMeasurable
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
  have h2 : Tendsto (fun ε : ℝ => ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (e (ε • ι v))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Continuous fun z : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        f (e (z.1 • ι z.2)) := by
      have h4 : Continuous fun z : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
          z.1 • (z.2 : EuclideanSpace ℝ (Fin n)) := by fun_prop
      have h5 := (hf.continuous.comp he.contMDiff.continuous).comp (ι.continuous.comp h4)
      simpa only [Function.comp_def, map_smul] using h5
    have h4 := (continuous_parametric_integral_of_continuous (X := ℝ)
      (f := fun ε (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) => f (e (ε • ι v))) h3
      (isCompact_univ (X := sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)).tendsto 0
    simp only [Measure.restrict_univ, zero_smul, he.map_zero, hp, integral_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine ge_of_tendsto h3 ?_
  filter_upwards [hev] with ε hε
  have := green_ray ι hc he hn hR hRic hf h0 hε.1 hε.2
  linarith

/-- The weight `t^{n-1} G_s(t)`. -/
theorem pow_mul_truncGreen (hn : 3 ≤ n) {s t : ℝ} (ht : t ∈ Ioc 0 s) :
    t ^ (n - 1) * truncGreen n s t = (t - t ^ (n - 1) / s ^ (n - 2)) / (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h1 := ht.1.ne'
  have h2 := (ht.1.trans_le ht.2).ne'
  rw [truncGreen_of_lt ht.1 ht.2, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
  field_simp
  ring

private theorem pow_mul_truncGreen_le (hn : 3 ≤ n) {s t : ℝ} (ht : t ∈ Ioc 0 s) :
    t ^ (n - 1) * truncGreen n s t ≤ s := by
  have h1 : (1 : ℝ) ≤ n - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs := ht.1.trans_le ht.2
  have h2 : 0 ≤ t ^ (n - 1) / s ^ (n - 2) := div_nonneg (pow_nonneg ht.1.le _) (pow_nonneg hs.le _)
  rw [pow_mul_truncGreen hn ht, div_le_iff₀ (by linarith)]
  nlinarith [ht.2]

theorem measurable_truncGreen (n : ℕ) (s : ℝ) : Measurable (truncGreen n s) := by
  unfold truncGreen
  fun_prop

/-- The Green function, multiplied by a continuous function, is integrable. -/
theorem HasCutLocus.integrable_truncGreen_mul (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hn : 3 ≤ n) (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M) {g : M → ℝ} (hg : Continuous g)
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => truncGreen n s (dist x p) * g x) (vol n M) := by
  let ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace (𝓡 n) p :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).equiv
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)) (Equiv.refl _)
  have hn2 : 2 ≤ n := by omega
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have := (IsRiemannianManifold.hasIntermediatePoints (𝓡 n) M).properSpace
  obtain ⟨B, hB⟩ := (isCompact_closedBall p s).exists_bound_of_continuousOn hg.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p (mem_closedBall_self hs.le))
  have hm : Measurable fun x : M => truncGreen n s (dist x p) :=
    (measurable_truncGreen n s).comp (continuous_id.dist continuous_const).measurable
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  have hms := (hm.mul hg.measurable).aestronglyMeasurable (μ := vol n M)
  refine (hc.integrable_polar_iff he (by omega) ι hms).2 ?_
  have h1 : Integrable ((univ ×ˢ Ioc 0 s).indicator fun _ => s * B)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Ioc)).2
      (integrableOn_const ?_)
    rw [Measure.prod_prod]
    refine ENNReal.mul_ne_top (measure_ne_top _ _) (ne_top_of_le_ne_top ?_
      (Measure.restrict_apply_le _ _))
    simp
  refine h1.mono' ((hc.measurable_polarDensity he ι).mul ((hm.mul hg.measurable).comp
    (he.continuous_polarMap ι).measurable)).aestronglyMeasurable ?_
  have h0 : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.prod
      (volume.restrict (Ioi (0 : ℝ))), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [h0] with z hz
  have h4 := polarDensity_mul_eq he ι (truncGreen n s) g hz
  change ‖polarDensity e ι z * (truncGreen n s (dist (polarMap e ι z) p) * g (polarMap e ι z))‖ ≤ _
  rw [h4]
  by_cases hzs : z.2 ≤ s
  · rw [indicator_of_mem (show z ∈ univ ×ˢ Ioc 0 s from ⟨mem_univ _, hz, hzs⟩), norm_mul,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg hz.le _) (truncGreen_nonneg hn2 _ _))]
    refine mul_le_mul (pow_mul_truncGreen_le hn ⟨hz, hzs⟩) ?_ (norm_nonneg _) hs.le
    by_cases hd : z.2 • ι z.1 ∈ segmentDomain e
    · have hv := norm_map_sphere ι z.1
      have h2 := hc.indicator_jacobianAt_le_one he hR hRic hv hz
      rw [indicator_of_mem hd] at h2
      have h3 : e (z.2 • ι z.1) ∈ closedBall p s := by
        rw [mem_closedBall, dist_comm, he.dist_eq hd, norm_smul, hv, mul_one,
          Real.norm_of_nonneg hz.le]
        exact hzs
      rw [indicator_of_mem hd, norm_mul, Real.norm_of_nonneg (jacobianAt_nonneg e _)]
      calc _ ≤ B * 1 := mul_le_mul (hB _ h3) h2 (jacobianAt_nonneg e _) hB0
        _ = B := mul_one B
    · rw [indicator_of_notMem hd, norm_zero]
      exact hB0
  · rw [truncGreen_of_le hs (not_le.1 hzs).le, mul_zero, zero_mul, norm_zero]
    exact indicator_nonneg (fun _ _ => mul_nonneg hs.le hB0) _

/-- The integral with the Green function, as an integral over the distance. -/
theorem HasCutLocus.integral_truncGreen_mul (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hn : 3 ≤ n) (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M) {g : M → ℝ} (hg : Continuous g)
    {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun t => (t - t ^ (n - 1) / s ^ (n - 2)) / (n - 2) * rayMean e ι g t)
        volume 0 s ∧
      ∫ x, truncGreen n s (dist x p) * g x ∂vol n M = n * omega n *
        ∫ t in (0 : ℝ)..s, (t - t ^ (n - 1) / s ^ (n - 2)) / (n - 2) * rayMean e ι g t := by
  obtain ⟨h1, h2⟩ := hc.integral_dist_mul he (by omega) ι
    (hc.integrable_truncGreen_mul he hn hR hRic hg hs)
  have h3 : EqOn (fun t => t ^ (n - 1) * truncGreen n s t * rayMean e ι g t)
      ((Ioc 0 s).indicator fun t => (t - t ^ (n - 1) / s ^ (n - 2)) / (n - 2) * rayMean e ι g t)
      (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    beta_reduce
    by_cases hts : t ≤ s
    · rw [indicator_of_mem (show t ∈ Ioc 0 s from ⟨ht0, hts⟩), pow_mul_truncGreen hn ⟨ht0, hts⟩]
    · rw [indicator_of_notMem fun h : t ∈ Ioc 0 s => hts h.2, truncGreen_of_le hs
        (not_le.1 hts).le, mul_zero, zero_mul]
  have h4 : Ioi (0 : ℝ) ∩ Ioc 0 s = Ioc 0 s := inter_eq_right.2 Ioc_subset_Ioi_self
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le]
    have h5 := (integrableOn_congr_fun h3 measurableSet_Ioi).1 h1
    rwa [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc, inter_comm, h4] at h5
  · rw [h2, setIntegral_congr_fun measurableSet_Ioi h3, setIntegral_indicator measurableSet_Ioc,
      h4, intervalIntegral.integral_of_le hs.le]

/-- The integral of the kernel `(t - t^{n-1} s^{2-n}) / (n - 2) = t^{n-1} truncGreen n s t`. -/
theorem integral_sub_pow_div_pow_div (hn : 3 ≤ n) {s : ℝ} (hs : 0 < s) :
    ∫ t in (0 : ℝ)..s, (t - t ^ (n - 1) / s ^ (n - 2)) / (n - 2) = s ^ 2 / (2 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (continuous_id'.intervalIntegrable _ _)
    (((continuous_pow _).div_const _).intervalIntegrable _ _), integral_id,
    intervalIntegral.integral_div, integral_pow, show m + 3 - 1 = m + 2 by omega,
    show m + 3 - 2 = m + 1 by omega]
  have h1 := hs.ne'
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  rw [show (m : ℝ) + 3 - 2 = m + 1 by ring]
  field_simp
  ring

/-- **A bound for the means over the distance spheres** by a comparison function: on a complete
manifold with `Ric ≥ 0` let `f ≥ 0` be smooth with `f(p) = 0` and `Δf ≤ C - h` with a continuous
function `h ≥ 0`. Then the integral of the means of `h` with the kernel
`(t - t^{n-1} s^{2-n}) / (n - 2)` is at most `C s² / (2n)`, its value for `h = C` on `ℝⁿ`. -/
theorem HasCutLocus.integral_kernel_mul_rayMean_le (hc : HasCutLocus e) (he : IsExpAt (𝓡 n) p e)
    (hn : 3 ≤ n) (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M) {f h : M → ℝ} {C : ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (h0 : ∀ x, 0 ≤ f x) (hp : f p = 0) (hh : Continuous h)
    (hC : 0 ≤ C) (hL : ∀ x, laplaceAt (𝓡 n) f x ≤ C - h x) {s : ℝ} (hs : 0 < s) :
    ∫ t in (0 : ℝ)..s, (t - t ^ (n - 1) / s ^ (n - 2)) / (n - 2) * rayMean e ι h t ≤
      C * s ^ 2 / (2 * n) := by
  have hn2 : 2 ≤ n := by omega
  have hω : 0 < (n : ℝ) * omega n := mul_pos (by exact_mod_cast (by omega : 0 < n)) (omega_pos n)
  have hi1 := hc.integrable_truncGreen_mul he hn hR hRic (continuous_laplaceAt hf) hs
  have hi2 := hc.integrable_truncGreen_mul he hn hR hRic hh hs
  have hi3 := hc.integrable_truncGreen_mul he hn hR hRic (continuous_const (y := C)) hs
  have h1 := hc.integral_green_mul_laplaceAt_nonneg he hn hR hRic hf h0 hp hs
  have h2 : ∫ x, truncGreen n s (dist x p) * laplaceAt (𝓡 n) f x ∂vol n M ≤
      ∫ x, truncGreen n s (dist x p) * C ∂vol n M -
        ∫ x, truncGreen n s (dist x p) * h x ∂vol n M := by
    rw [← integral_sub hi3 hi2]
    refine integral_mono hi1 (hi3.sub hi2) fun x => ?_
    beta_reduce
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hL x) (truncGreen_nonneg hn2 _ _)
  obtain ⟨h3, h4⟩ := hc.integral_truncGreen_mul ι he hn hR hRic (continuous_const (y := C)) hs
  obtain ⟨-, h5⟩ := hc.integral_truncGreen_mul ι he hn hR hRic hh hs
  have h6 : ∀ t : ℝ, rayMean e ι (fun _ => C) t = C * rayMean e ι (fun _ => 1) t := fun t => by
    rw [← rayMean_const_mul]
    simp only [mul_one]
  have h7 : ∫ t in (0 : ℝ)..s, (t - t ^ (n - 1) / s ^ (n - 2)) / (n - 2) *
      rayMean e ι (fun _ => C) t ≤
      ∫ t in (0 : ℝ)..s, (t - t ^ (n - 1) / s ^ (n - 2)) / (n - 2) * C := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hs.le h3 ?_ fun t ht => ?_
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · have h8 : 0 ≤ (t - t ^ (n - 1) / s ^ (n - 2)) / (n - 2) := by
        rw [← pow_mul_truncGreen hn ⟨ht.1, ht.2.le⟩]
        exact mul_nonneg (pow_nonneg ht.1.le _) (truncGreen_nonneg hn2 _ _)
      refine mul_le_mul_of_nonneg_left ?_ h8
      rw [h6]
      calc _ ≤ C * 1 := mul_le_mul_of_nonneg_left (hc.rayMean_one_le_one ι he hR hRic ht.1) hC
        _ = C := mul_one C
  rw [intervalIntegral.integral_mul_const, integral_sub_pow_div_pow_div hn hs] at h7
  have h8 := h1.trans h2
  rw [h4, h5, ← mul_sub] at h8
  have h9 := nonneg_of_mul_nonneg_right h8 hω
  calc _ ≤ _ := sub_nonneg.1 h9
    _ ≤ _ := h7
    _ = _ := by ring

end comparison

/-! ### Rauch's comparison theorem -/

/-- `|u|²` for the metric `dr² + (sn r)² dθ²` on the tangent space at the point `w`:
`⟪u, w/|w|⟫² + (sn |w| / |w|)² (|u|² - ⟪u, w/|w|⟫²)`. -/
def modelNormSq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (sn : ℝ → ℝ)
    (w u : V) : ℝ :=
  (inner ℝ u w / ‖w‖) ^ 2 + (sn ‖w‖ / ‖w‖) ^ 2 * (‖u‖ ^ 2 - (inner ℝ u w / ‖w‖) ^ 2)

/-- For `sn r = r` the metric is Euclidean. -/
theorem modelNormSq_id {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {w : V}
    (hw : w ≠ 0) (u : V) : modelNormSq (fun r => r) w u = ‖u‖ ^ 2 := by
  rw [modelNormSq, div_self (norm_ne_zero_iff.2 hw)]
  ring

/-- **Rauch's comparison theorem** (with the lemma of Gauss), for the differential of the
exponential map: comparison with curvature `-L` from above and with curvature `L` from below.

The proof is `rauch` in `Geomlib.Manifold.Riemannian.Rauch`. H. E. Rauch, *A contribution to
differential geometry in the large*, Ann. of Math. 54 (1951), 38-55; the proof is also in
M. P. do Carmo, *Riemannian Geometry*, Birkhäuser 1992, Chapter 10. -/
def Rauch (n : ℕ) : Prop :=
  ∀ (M : Type w) [MetricSpace M] [CompleteSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] (p : M)
    (e : TangentSpace (𝓡 n) p → M), IsExpAt (𝓡 n) p e → ∀ L > 0,
    ((∀ (x : M) (u v : TangentSpace (𝓡 n) x),
        -L * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) ≤ riemannAt (𝓡 n) x ![u, v, u, v]) →
      ∀ w : TangentSpace (𝓡 n) p, w ≠ 0 →
        (∀ t ∈ Ioo (0 : ℝ) 1, 0 < jacobianAt (𝓡 n) e (t • w)) → ∀ u : TangentSpace (𝓡 n) p,
        ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u‖ ^ 2 ≤
          modelNormSq (fun r => Real.sinh (√L * r) / √L) w u) ∧
    ((∀ (x : M) (u v : TangentSpace (𝓡 n) x),
        riemannAt (𝓡 n) x ![u, v, u, v] ≤ L * (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2)) →
      ∀ w : TangentSpace (𝓡 n) p, w ≠ 0 → ‖w‖ < Real.pi / √L → ∀ u : TangentSpace (𝓡 n) p,
        modelNormSq (fun r => Real.sin (√L * r) / √L) w u ≤
          ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u‖ ^ 2)

/-- The equation of Riccati holds along the lines of a Euclidean space. -/
theorem hasRiccati_vectorSpace {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    HasRiccati (n := n) (expVectorSpace p) := fun v _ T _ _ =>
  ⟨_, _, isRiccati_vectorSpace p v T (EuclideanSpace.basisFun (Fin n) ℝ)⟩

end
