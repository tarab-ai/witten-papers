/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.BishopGromov
import Geomlib.Manifold.Riemannian.HyperbolicSegment

/-!
# The equality case of the theorem of Bishop and Gromov

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Let `M` be a complete manifold of dimension `n` with `Ric ≥ 0`. If a ball of radius `r` has the
volume `ω rⁿ` of the Euclidean ball, then the ball of radius `r / 2` with the same centre is
isometric to a Euclidean ball, for the distance of `M`.

Proof. In the coordinates of the exponential map the volume of the ball is the integral of a density
that is at most `1`. So the density is `1`, and there is no cut point in the ball. Then the trace of
the solution `S` of the equation of Riccati is `0`, and `(t² tr S)' = -t² (|S|² + Ric)` gives
`S = 0`. So the exponential map preserves the metric on the ball of radius `r`. It is injective
there, and a minimal geodesic between two points of the ball of radius `r / 2` does not leave the
ball of radius `r`, so it has a lift of the same length.

## Main statements

* `HasCutLocus.jacobianAt_eq_one_of_vol_ball`: no cut point in the ball, and density `1`.
* `IsRiccati.eq_zero_of_jacobianAt_eq_one`: density `1` gives `S = 0`.
* `IsExpAt.norm_mfderiv_eq_of_jacobianAt_eq_one`: density `1` gives an isometric differential.
* `IsExpAt.isEuclideanBall_of_norm_mfderiv`: from the metric to the distance.
* `isEuclideanBall_of_vol_ball_eq`: the equality case.
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure Module
open scoped ENNReal NNReal Topology Manifold ContDiff

noncomputable section

universe w

section riccati

variable {n : ℕ} {M : Type w} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]
  {p : M} {e : TangentSpace (𝓡 n) p → M} {v : TangentSpace (𝓡 n) p} {T r : ℝ}
  {P : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (e (t • v))} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}

/-- If the volume density is `1` along a geodesic, the solution of the equation of Riccati
vanishes. -/
theorem IsRiccati.eq_zero_of_jacobianAt_eq_one (h : IsRiccati (𝓡 n) e v T P S)
    (hRic : RicciNonneg (𝓡 n) M) (hJ : ∀ t ∈ Ioo 0 T, jacobianAt (𝓡 n) e (t • v) = 1) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : S t = 0 := by
  -- the trace is not positive and its integral is `0`
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hint : ∀ s ∈ Ioo 0 T, ∫ x in (0 : ℝ)..s, (S x).trace = 0 := fun s hs => by
    have h1 := h.jacobian s hs
    rw [hJ s hs] at h1
    exact (Real.exp_eq_one_iff _).1 h1.symm
  have htr : ∀ s ∈ Ioo 0 T, (S s).trace = 0 := fun s hs => by
    have h1 : HasDerivAt (fun r => ∫ x in (0 : ℝ)..r, (S x).trace) (S s).trace s := by
      refine intervalIntegral.integral_hasDerivAt_right
        (h.intervalIntegrable_trace h0 ⟨hs.1.le, hs.2⟩) ?_
        (h.continuousOn_trace.continuousAt (isOpen_Ioo.mem_nhds hs))
      exact h.continuousOn_trace.stronglyMeasurableAtFilter isOpen_Ioo s hs
    have h2 : (fun r => ∫ x in (0 : ℝ)..r, (S x).trace) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using hint r hr
    exact h1.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h2)
  have h3 := h.hasDerivAt_sq_mul_trace ht
  have h4 : (fun s => s ^ 2 * (S s).trace) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [htr s hs, mul_zero]
  have h5 := h3.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h4)
  have h6 := hRic (e (t • v)) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t)
  have h7 : ∑ i, ∑ j, S t i j ^ 2 ≤ 0 := by
    have := ht.1
    have h8 : ∑ i, ∑ j, S t i j ^ 2 + ricciAt (𝓡 n) (e (t • v))
        (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t)
          (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) = 0 := by
      have h9 : t ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.1 (neg_eq_zero.1 h5)).resolve_left h9
    linarith
  ext i j
  have h8 : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, S t i j ^ 2 := fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have h9 := (Finset.sum_eq_zero_iff_of_nonneg h8).1 (h7.antisymm (Finset.sum_nonneg h8)) i
    (Finset.mem_univ i)
  have h10 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h9 j (Finset.mem_univ j)
  simpa using h10

/-- Where the volume density is `1`, the exponential map preserves the metric. -/
theorem IsExpAt.norm_mfderiv_eq_of_jacobianAt_eq_one (he : IsExpAt (𝓡 n) p e)
    (hRic : RicciNonneg (𝓡 n) M) (h : ∀ w, ‖w‖ < r → jacobianAt (𝓡 n) e w = 1)
    {w : TangentSpace (𝓡 n) p} (hw : ‖w‖ < r) (u : TangentSpace (𝓡 n) p) :
    ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u‖ = ‖u‖ := by
  rcases eq_or_ne w 0 with rfl | hw0
  · exact he.norm_mfderiv_zero u
  -- the unit vector in the direction of `w`
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨v, hv, t, ht0, htr, rfl⟩ : ∃ v : TangentSpace (𝓡 n) p, ‖v‖ = 1 ∧
      ∃ t : ℝ, 0 < t ∧ t < r ∧ t • v = w :=
    ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'], ‖w‖, h0, hw,
      by rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]⟩
  have hr : 0 < r := ht0.trans htr
  have hJ : ∀ s ∈ Ioo 0 r, jacobianAt (𝓡 n) e (s • v) = 1 := fun s hs => h _ (by
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hs.1.le]
    exact hs.2)
  obtain ⟨P, S, hS, hd⟩ := he.exists_isRiccati hv hr fun s hs => by
    rw [hJ s hs]
    exact one_pos
  -- the coordinates of the image of `u` in the parallel frame are constant
  let y : ℝ → Fin n → ℝ := fun s i =>
    inner ℝ (P i s) (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (s • v) u)
  have hy : ∀ s ∈ Ioo 0 r, ∀ i, HasDerivAt (fun s => y s i) 0 s := fun s hs i =>
    (hd s hs u i).congr_deriv (by simp [hS.eq_zero_of_jacobianAt_eq_one hRic hJ hs])
  have hyt : ∀ s ∈ Ioo 0 r, y s = y t := fun s hs => funext fun i =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hy x hx i).differentiableAt.differentiableWithinAt)
      (fun x hx => (hy x hx i).deriv) hs ⟨ht0, htr⟩
  have hN : ∀ s ∈ Ioo 0 r, ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (s • v) u‖ ^ 2 =
      ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u‖ ^ 2 := fun s hs => by
    rw [hS.norm_mfderiv_sq_eq ⟨hs.1.le, hs.2⟩, hS.norm_mfderiv_sq_eq ⟨ht0.le, htr⟩]
    exact congrArg (fun z : Fin n → ℝ => z ⬝ᵥ z) (hyt s hs)
  have h1 := tendsto_nhds_unique (he.tendsto_norm_mfderiv_sq v u)
    (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs using (hN s hs).symm))
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1).symm

end riccati

section complete

variable {n : ℕ} {M : Type w} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M]
  {p : M} {e : TangentSpace (𝓡 n) p → M} {r : ℝ}

/-- **The equality case of the volume of balls**: there is no cut point in the ball, and the
volume density is `1`. -/
theorem HasCutLocus.jacobianAt_eq_one_of_vol_ball [CompleteSpace M] [MeasurableSpace M]
    [BorelSpace M] (hc : HasCutLocus e)
    (he : IsExpAt (𝓡 n) p e) (hR : HasRiccati e) (hRic : RicciNonneg (𝓡 n) M) (hr : 0 < r)
    (h : (vol n M).real (ball p r) = omega n * r ^ n) {w : TangentSpace (𝓡 n) p} (hw : ‖w‖ < r) :
    w ∈ segmentDomain e ∧ jacobianAt (𝓡 n) e w = 1 := by
  obtain ⟨ι⟩ := nonempty_tangentSpace_linearIsometryEquiv (n := n) p
  have hJ : Continuous fun z => jacobianAt (𝓡 n) e (ι z) :=
    (continuous_jacobianAt he.contMDiff).comp ι.continuous
  have hD : MeasurableSet (ι ⁻¹' segmentDomain e) :=
    (hc.isOpen.preimage ι.continuous).measurableSet
  -- the density
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    (ι ⁻¹' segmentDomain e).indicator fun z => ENNReal.ofReal (jacobianAt (𝓡 n) e (ι z))
  have hg : Measurable g := (hJ.measurable.ennreal_ofReal).indicator hD
  have hg1 : ∀ z, g z ≤ 1 := fun z => by
    by_cases hz : ι z ∈ segmentDomain e
    · have h1 : g z = _ := indicator_of_mem (s := ι ⁻¹' segmentDomain e) hz _
      rw [h1, ENNReal.ofReal_le_one]
      rcases eq_or_ne z 0 with rfl | hz0
      · rw [map_zero, he.jacobianAt_zero]
      have h0 : 0 < ‖ι z‖ := by rwa [ι.norm_map, norm_pos_iff]
      have h2 := hc.indicator_jacobianAt_le_one he hR hRic (v := ‖ι z‖⁻¹ • ι z)
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']) h0
      rwa [smul_smul, mul_inv_cancel₀ h0.ne', one_smul, indicator_of_mem hz] at h2
    · have h1 : g z = 0 := indicator_of_notMem (s := ι ⁻¹' segmentDomain e) hz _
      rw [h1]
      exact zero_le_one
  -- the volume of the ball is the integral of the density
  have hvol : vol n M (ball p r) = ∫⁻ z in ball 0 r, g z := by
    rw [← lintegral_indicator_one measurableSet_ball, hc.lintegral_eq he ι,
      ← lintegral_indicator hD, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun z => ?_
    by_cases hz : ι z ∈ segmentDomain e
    · rw [indicator_of_mem (by exact hz)]
      by_cases hzr : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r
      · have h1 : e (ι z) ∈ ball p r := by
          rw [mem_ball, dist_comm, he.dist_eq hz, ι.norm_map]
          exact mem_ball_zero_iff.1 hzr
        rw [indicator_of_mem h1, indicator_of_mem hzr, Pi.one_apply, mul_one]
        exact (indicator_of_mem (s := ι ⁻¹' segmentDomain e) hz
          fun z => ENNReal.ofReal (jacobianAt (𝓡 n) e (ι z))).symm
      · have h1 : e (ι z) ∉ ball p r := by
          rw [mem_ball, dist_comm, he.dist_eq hz, ι.norm_map]
          exact fun h2 => hzr (mem_ball_zero_iff.2 h2)
        rw [indicator_of_notMem h1, indicator_of_notMem hzr, mul_zero]
    · rw [indicator_of_notMem (by exact hz)]
      by_cases hzr : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r
      · rw [indicator_of_mem hzr]
        exact (indicator_of_notMem (s := ι ⁻¹' segmentDomain e) hz _).symm
      · rw [indicator_of_notMem hzr]
  have hball : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      ENNReal.ofReal (omega n * r ^ n) := by
    rw [Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace_fin, mul_comm (omega n),
      ENNReal.ofReal_mul (by positivity), omega, ofReal_measureReal measure_ball_lt_top.ne]
  have hlt : vol n M (ball p r) ≠ ⊤ :=
    ne_top_of_le_ne_top (vol_closedBall_ne_top p r) (measure_mono ball_subset_closedBall)
  have hint : ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) r, g z =
      ∫⁻ _ in ball (0 : EuclideanSpace ℝ (Fin n)) r, 1 := by
    rw [← hvol, setLIntegral_one, hball, ← h, measureReal_def, ENNReal.ofReal_toReal hlt]
  have hae : g =ᵐ[volume.restrict (ball 0 r)] fun _ => 1 := by
    refine ae_eq_of_ae_le_of_lintegral_le (.of_forall hg1) ?_ aemeasurable_const hint.ge
    rw [hint, setLIntegral_one]
    exact measure_ball_lt_top.ne
  have hae2 : ∀ᵐ z ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r),
      ι z ∈ segmentDomain e ∧ jacobianAt (𝓡 n) e (ι z) = 1 := by
    filter_upwards [hae] with z hz
    by_cases hzd : ι z ∈ segmentDomain e
    · refine ⟨hzd, ?_⟩
      have h1 : g z = _ := indicator_of_mem (s := ι ⁻¹' segmentDomain e) hzd _
      rw [h1] at hz
      exact ENNReal.ofReal_eq_one.1 hz
    · have h1 : g z = 0 := indicator_of_notMem (s := ι ⁻¹' segmentDomain e) hzd _
      rw [h1] at hz
      exact absurd hz zero_ne_one
  have h1 : EqOn (fun z => jacobianAt (𝓡 n) e (ι z)) (fun _ => 1) (ball 0 r) :=
    Measure.eqOn_open_of_ae_eq (hae2.mono fun z hz => hz.2) isOpen_ball hJ.continuousOn
      continuousOn_const
  have h2 : EqOn (fun z => dist p (e (ι z))) (fun z => ‖z‖) (ball 0 r) := by
    refine Measure.eqOn_open_of_ae_eq (hae2.mono fun z hz => ?_) isOpen_ball
      (continuous_const.dist (he.contMDiff.continuous.comp ι.continuous)).continuousOn
        continuous_norm.continuousOn
    exact (he.dist_eq hz.1).trans (ι.norm_map z)
  have hw' : ∀ u : TangentSpace (𝓡 n) p, ‖u‖ < r → ι.symm u ∈ ball 0 r := fun u hu => by
    rw [mem_ball_zero_iff, ι.symm.norm_map]
    exact hu
  constructor
  · -- a little behind `w` the geodesic is still minimal
    obtain ⟨s, hs1, hs⟩ : ∃ s : ℝ, 1 < s ∧ s * ‖w‖ < r := by
      have h3 : ∀ᶠ s in 𝓝[>] (1 : ℝ), s * ‖w‖ < r := by
        refine nhdsWithin_le_nhds (Tendsto.eventually_lt_const (u := r) (v := 1 * ‖w‖)
          (by rwa [one_mul]) ?_)
        exact (continuous_id.mul continuous_const).tendsto 1
      obtain ⟨s, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
      exact ⟨s, h5, h4⟩
    refine ⟨s, hs1, ?_⟩
    have h3 : ‖s • w‖ = s * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (one_pos.trans hs1).le]
    have h4 := h2 (hw' (s • w) (by rwa [h3]))
    simpa only [ι.apply_symm_apply, ι.symm.norm_map, h3] using h4
  · simpa using h1 (hw' w hw)

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] in
/-- The image of a lift: the end points of a lift have at most the distance of the length of the
curve, if the differential preserves the metric. -/
private theorem norm_sub_le_of_lift (hG : IsGaussMap n e r)
    (h : ∀ w, ‖w‖ < r → ∀ u, ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u‖ = ‖u‖)
    {c : ℝ → M} (hc : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) c) {L : ℝ}
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, ‖velocity (𝓡 n) c t‖ ≤ L) {w₀ : TangentSpace (𝓡 n) p}
    (h0 : e w₀ = c 0) (hr : ‖w₀‖ + L < r) :
    ∃ w₁ : TangentSpace (𝓡 n) p, e w₁ = c 1 ∧ ‖w₁‖ < r ∧ ‖w₁ - w₀‖ ≤ L := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨β, hβ, hβ0, hβ1⟩ := hG.exists_lift hc hL h0 hr
  have hβr : ∀ t ∈ Icc (0 : ℝ) 1, ‖β t‖ < r := fun t ht =>
    ((hβ1 t ht).2.trans (by nlinarith [ht.1, ht.2])).trans_lt hr
  have h1 : ∀ s ∈ Ico (0 : ℝ) 1, ∃ b : TangentSpace (𝓡 n) p,
      HasDerivWithinAt β b (Ici s) s ∧ ‖b‖ ≤ L := fun s hs => by
    have hsub : Icc s 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hs.1
    obtain ⟨b, h2, h3⟩ := hG.exists_hasDerivWithinAt hs.2 (hβ.mono hsub) (hc s)
      (hβr s ⟨hs.1, hs.2.le⟩) fun t ht => (hβ1 t (hsub ht)).1
    refine ⟨b, h2, ?_⟩
    exact ((h _ (hβr s ⟨hs.1, hs.2.le⟩) b).symm.trans h3).le.trans (hL s ⟨hs.1, hs.2.le⟩)
  choose! b hb1 hb2 using h1
  have h2 := norm_image_sub_le_of_norm_deriv_right_le_segment hβ hb1 hb2 1
    (right_mem_Icc.2 zero_le_one)
  rw [hβ0, sub_zero, mul_one] at h2
  exact ⟨β 1, (hβ1 1 (right_mem_Icc.2 zero_le_one)).1, hβr 1 (right_mem_Icc.2 zero_le_one), h2⟩

/-- If the exponential map preserves the metric on the ball of radius `r` and has no cut point
there, the ball of radius `r / 2` is a Euclidean ball. -/
theorem IsExpAt.isEuclideanBall_of_norm_mfderiv [CompleteSpace M] (he : IsExpAt (𝓡 n) p e)
    (hd : ∀ w, ‖w‖ < r → w ∈ segmentDomain e)
    (h : ∀ w, ‖w‖ < r → ∀ u, ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w u‖ = ‖u‖) :
    IsEuclideanBall n p (r / 2) := by
  obtain ⟨ι⟩ := nonempty_tangentSpace_linearIsometryEquiv (n := n) p
  have hG : IsGaussMap n e r :=
    { contMDiff := he.contMDiff
      injective := fun w hw => (injective_iff_map_eq_zero _).2 fun u hu => by
        have h1 := h w hw u
        rw [hu, norm_zero] at h1
        exact norm_eq_zero.1 h1.symm
      inner_le := fun w hw u => by
        rw [h w hw u]
        exact real_inner_le_norm w u
      finrank_eq := finrank_euclideanSpace_fin }
  have hle : ∀ a b : TangentSpace (𝓡 n) p, ‖a‖ < r / 2 → ‖b‖ < r / 2 →
      dist (e a) (e b) ≤ ‖b - a‖ := fun a b ha hb => by
    have hr : 0 < r := by linarith [norm_nonneg a]
    have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a + t • (b - a)) (b - a) t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const (b - a)).const_add a
    have h2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ fun t : ℝ => e (a + t • (b - a)) := by
      have h3 : ContDiff ℝ ∞ fun t : ℝ => a + t • (b - a) := by fun_prop
      exact he.contMDiff.comp h3.contMDiff
    have h4 : ∀ t ∈ Icc (0 : ℝ) 1, ‖a + t • (b - a)‖ < r := fun t ht => by
      have h5 : a + t • (b - a) ∈ ball (0 : TangentSpace (𝓡 n) p) r :=
        (convex_ball _ _).add_smul_sub_mem (mem_ball_zero_iff.2 (by linarith))
          (mem_ball_zero_iff.2 (by linarith)) ht
      exact mem_ball_zero_iff.1 h5
    have h5 := dist_le_of_norm_velocity_le (n := n) (γ := fun t : ℝ => e (a + t • (b - a)))
      (C := ‖b - a‖) zero_le_one (h2.of_le (by simp)).contMDiffOn fun t ht => by
        rw [velocity_comp (he.contMDiff.mdifferentiableAt (by simp)) (h1 t)]
        exact (h _ (h4 t ht) _).le
    simpa using h5
  have hge : ∀ a b : TangentSpace (𝓡 n) p, ‖a‖ < r / 2 → ‖b‖ < r / 2 →
      ‖b - a‖ ≤ dist (e a) (e b) := fun a b ha hb => by
    -- the minimal geodesic, and its two halves
    obtain ⟨f, hf⟩ := exists_isExpAt (n := n) (e a)
    obtain ⟨u, hu, hun⟩ := hf.exists_norm_eq_dist (e b)
    have hL : ‖u‖ < r := by
      rw [hun]
      refine (hle a b ha hb).trans_lt ((norm_sub_le _ _).trans_lt (by linarith))
    have hγ : ∀ {s : ℝ → ℝ} {s' : ℝ}, (∀ t, HasDerivAt s s' t) →
        MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun t => f (s t • u)) ∧
          ∀ t, ‖velocity (𝓡 n) (fun t => f (s t • u)) t‖ = |s'| * ‖u‖ := by
      intro s s' hs
      have h1 : ∀ t, HasDerivAt (fun t => s t • u) (s' • u) t := fun t => (hs t).smul_const u
      have h2 : ∀ z, MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 n) (e a)) (𝓡 n) f z := fun z =>
        hf.contMDiff.mdifferentiableAt (by simp)
      refine ⟨fun t => (h2 _).comp t (h1 t).differentiableAt.mdifferentiableAt, fun t => ?_⟩
      have h3 := hf.norm_velocity u (s t)
      have h4 : HasDerivAt (fun t : ℝ => t • u) u (s t) := by
        simpa using (hasDerivAt_id (s t)).smul_const u
      rw [velocity_comp (h2 _) h4] at h3
      have h5 := (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) (e a)) (𝓡 n) f (s t • u)).map_smul s' u
      rw [velocity_comp (h2 _) (h1 t)]
      refine (congrArg (fun z => ‖z‖) h5).trans ?_
      rw [norm_smul, Real.norm_eq_abs, h3]
    have h1 := hγ (s := fun t => t / 2) (s' := 1 / 2) fun t => (hasDerivAt_id t).div_const 2
    have h2 := hγ (s := fun t => 1 - t / 2) (s' := -(1 / 2)) fun t =>
      ((hasDerivAt_id t).div_const 2).const_sub 1
    obtain ⟨w₁, h3, h4, h5⟩ := norm_sub_le_of_lift hG h h1.1 (L := ‖u‖ / 2) (w₀ := a)
      (fun t _ => by rw [h1.2, abs_of_pos one_half_pos]; linarith) (by simp [hf.map_zero])
      (by linarith)
    obtain ⟨w₂, h6, h7, h8⟩ := norm_sub_le_of_lift hG h h2.1 (L := ‖u‖ / 2) (w₀ := b)
      (fun t _ => by rw [h2.2, abs_neg, abs_of_pos one_half_pos]; linarith) (by simp [hu])
      (by linarith)
    have h9 : w₁ = w₂ := by
      have h10 : e w₁ = e w₂ := by
        rw [h3, h6]
        norm_num
      refine he.eq_of_mem_segmentDomain (hd _ h7) h10 ?_
      rw [← he.dist_eq (hd _ h4), ← he.dist_eq (hd _ h7), h10]
    subst h9
    calc ‖b - a‖ = ‖(w₁ - a) - (w₁ - b)‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ ‖w₁ - a‖ + ‖w₁ - b‖ := norm_sub_le _ _
      _ ≤ dist (e a) (e b) := by rw [← hun]; linarith
  refine ⟨fun x => e (ι x), by simp [he.map_zero], ?_, fun x hx y hy => ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_ball, dist_comm]
      refine (he.dist_le_norm (ι x)).trans_lt ?_
      rw [ι.norm_map]
      exact mem_ball_zero_iff.1 hx
    · intro hy
      obtain ⟨w, hw, hwn⟩ := he.exists_norm_eq_dist y
      refine ⟨ι.symm w, ?_, by simp [hw]⟩
      rw [mem_ball_zero_iff, ι.symm.norm_map, hwn, dist_comm]
      exact hy
  · have hx' : ‖ι x‖ < r / 2 := by rw [ι.norm_map]; exact mem_ball_zero_iff.1 hx
    have hy' : ‖ι y‖ < r / 2 := by rw [ι.norm_map]; exact mem_ball_zero_iff.1 hy
    rw [(hle _ _ hx' hy').antisymm (hge _ _ hx' hy'), ← map_sub, ι.norm_map, dist_comm,
      dist_eq_norm]

/-- **The equality case of the theorem of Bishop and Gromov** on a complete manifold. -/
theorem isEuclideanBall_of_vol_ball_eq [CompleteSpace M] [ConnectedSpace M] [MeasurableSpace M]
    [BorelSpace M] (hRic : RicciNonneg (𝓡 n) M) (p : M) (hr : 0 < r)
    (h : (vol n M).real (ball p r) = omega n * r ^ n) : IsEuclideanBall n p (r / 2) := by
  obtain ⟨e, he, hc, hR⟩ := geodesicPolarCoordinates n M p
  have h1 := fun w hw => hc.jacobianAt_eq_one_of_vol_ball he hR hRic hr h (w := w) hw
  exact he.isEuclideanBall_of_norm_mfderiv (fun w hw => (h1 w hw).1) fun w hw u =>
    he.norm_mfderiv_eq_of_jacobianAt_eq_one hRic (fun w hw => (h1 w hw).2) hw u

end complete

/-- The hypotheses hold in the Euclidean space, for every ball. -/
example (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    IsEuclideanBall n p (r / 2) := by
  refine isEuclideanBall_of_vol_ball_eq (fun x v => ?_) p hr ?_
  · exact (Finset.sum_eq_zero fun i _ => by
      rw [curvatureAt_vectorSpace, inner_zero_left]).ge
  · rw [vol, EuclideanSpace.euclideanHausdorffMeasure_eq_volume, measureReal_def,
      Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), mul_comm, omega, measureReal_def]

end
