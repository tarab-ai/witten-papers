/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.LengthSpace
import Geomlib.Manifold.Lipschitz
import Geomlib.Manifold.Riemannian.MetricInChart
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# The Riemannian distance and Lipschitz functions

`M` is a manifold with a Riemannian metric whose distance is the infimum of the lengths of paths:
Mathlib's `[PseudoEMetricSpace M] [IsRiemannianManifold I M]`. Infinite distances are allowed, so
`M` need not be connected.

## Main statements

* `IsRiemannianManifold.hasIntermediatePoints`: between two points there are intermediate points.
* `IsSmoothChart.edist_symm_le`: the distance of two points in a chart is at most the length of the
  segment between them.
* `IsSmoothChart.locallyLipschitzOn_symm`: the inverse of a smooth chart is locally Lipschitz.
* `LocallyLipschitzOn.mlocallyLipschitzOn`: a function that is locally Lipschitz for the Riemannian
  distance is locally Lipschitz in all charts.
* `LipschitzOnWith.norm_mvfderiv_le`: if a function has the Lipschitz constant `C` near `x`, its
  derivative at `x` has norm at most `C`.
-/

open Set Filter Manifold Bundle MeasureTheory
open scoped Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  {e : OpenPartialHomeomorph M E}

variable (I M) in
include I in
/-- **Intermediate points.** For a Riemannian distance, between two points at distance less than
`a + b` there is a point at distance at most `a` from the first and at most `b` from the second. -/
theorem IsRiemannianManifold.hasIntermediatePoints : HasIntermediatePoints M := by
  refine hasIntermediatePoints_iff.2 fun x y a b _ ha _ _ h1 h2 => ?_
  rw [IsRiemannianManifold.out (I := I) x y] at h2
  obtain ⟨γ, h0, h1', hγ, hl⟩ := exists_lt_of_riemannianEDist_lt h2
  -- a point of the path at distance `a` from `x`
  have hc : ContinuousOn (fun t => edist x (γ t)) (Icc 0 1) :=
    (continuous_const.edist continuous_id).comp_continuousOn hγ.continuousOn
  obtain ⟨t, ht, hta⟩ : ∃ t ∈ Icc (0 : ℝ) 1, edist x (γ t) = a := by
    refine intermediate_value_Icc zero_le_one hc ⟨?_, ?_⟩
    · simp [h0]
    · simpa [h1'] using h1.le
  refine ⟨γ t, hta.le, ?_⟩
  have h3 : a ≤ pathELength I γ 0 t := by
    rw [← hta, IsRiemannianManifold.out (I := I) x]
    exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) h0 rfl ht.1
  have h4 : edist (γ t) y ≤ pathELength I γ t 1 := by
    rw [IsRiemannianManifold.out (I := I) (γ t)]
    exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_left ht.1)) rfl h1' ht.2
  rw [← pathELength_add ht.1 ht.2] at hl
  refine h4.trans ?_
  by_contra hcon
  exact absurd hl (not_lt.2 (add_le_add h3 (not_le.1 hcon).le))

/-- **The distance of two points in a chart** is at most `A` if the segment between them lies in the
chart and its velocity has norm at most `A` at every point. -/
theorem IsSmoothChart.edist_symm_le (he : IsSmoothChart I e) {y z : E}
    (hyz : segment ℝ y z ⊆ e.target) {A : ℝ≥0∞}
    (hA : ∀ w ∈ segment ℝ y z, ‖chartDerivSymm I e w (z - y)‖ₑ ≤ A) :
    edist (e.symm y) (e.symm z) ≤ A := by
  let η : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap y z
  have hη : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ segment ℝ y z := fun t ht => by
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (e.symm ∘ η) (Icc 0 1) :=
    (he.contMDiffOn_symm.of_le (by simp)).comp η.contDiff.contMDiff.contMDiffOn
      fun t ht => hyz (hη t ht)
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, ℝ) I (e.symm ∘ η) t (1 : ℝ)‖ₑ ≤ A := fun t ht => by
    have h3 : HasDerivAt η (z - y) t := by
      simpa [η, ContinuousAffineMap.coe_lineMap_eq] using
        (AffineMap.hasDerivAt_lineMap (a := y) (b := z) (x := t))
    have h4 := (he.mdifferentiableAt_symm (hyz (hη t ht))).hasMFDerivAt.comp t
      h3.hasFDerivAt.hasMFDerivAt
    rw [h4.mfderiv]
    have h5 : ((mfderiv 𝓘(ℝ, E) I e.symm (η t)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (z - y))) (1 : ℝ) =
          chartDerivSymm I e (η t) (z - y) := by
      refine congrArg (chartDerivSymm I e (η t)) ?_
      exact one_smul ℝ (z - y)
    exact (congrArg (fun v : TangentSpace I (e.symm (η t)) => ‖v‖ₑ) h5).le.trans (hA _ (hη t ht))
  rw [IsRiemannianManifold.out (I := I) (e.symm y)]
  refine (riemannianEDist_le_pathELength h1 (by simp [η, ContinuousAffineMap.coe_lineMap_eq])
    (by simp [η, ContinuousAffineMap.coe_lineMap_eq]) zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  calc _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, A := setLIntegral_mono' measurableSet_Icc h2
    _ = A := by simp

variable [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- **The derivative of a Lipschitz function.** If `χ` has the Lipschitz constant `C` near `x` for
the Riemannian distance, its derivative at `x` has norm at most `C`. The function need not be
differentiable at `x`: then its derivative is `0` by convention. -/
theorem LipschitzOnWith.norm_mvfderiv_le [BoundarylessManifold I M] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {χ : M → G} {C : ℝ≥0} {x : M} {s : Set M}
    (h : LipschitzOnWith C χ s) (hs : s ∈ 𝓝 x) : ‖mvfderiv I χ x‖ ≤ C := by
  set e := interiorChartAt I x with he0
  have hx : x ∈ e.source := mem_interiorChartAt_source x
  have he : IsSmoothChart I e := isSmoothChart_interiorChartAt x
  by_cases hd : DifferentiableAt ℝ (χ ∘ e.symm) (e x)
  swap
  · rw [mvfderiv_eq_fderiv_comp he χ hx, fderiv_zero_of_not_differentiableAt hd,
      ContinuousLinearMap.zero_comp, norm_zero]
    exact C.coe_nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg fun v => ?_
  let u : E := he.mfderivEquiv hx v
  have hv : ‖v‖ = √(metricInChart I e (e x) u u) := by
    rw [metricInChart_apply_chart he hx, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    exact congrArg (fun w : TangentSpace I x => ‖w‖)
      ((he.mfderivEquiv hx).symm_apply_apply v).symm
  -- it is enough to have the bound with a slightly larger constant
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ C * η ≤ ε :=
    ⟨ε / (C + 1), by positivity, by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [C.coe_nonneg]⟩
  have h1 : ∀ᶠ y in 𝓝 (e x), y ∈ e.target ∧ √(metricInChart I e y u u) ≤ ‖v‖ + η := by
    have h2 : ContinuousAt (fun y => √(metricInChart I e y u u)) (e x) :=
      ((continuousOn_metricInChart_apply he u u).continuousAt
        (e.open_target.mem_nhds (e.map_source hx))).sqrt
    exact (e.open_target.eventually_mem (e.map_source hx)).and
      ((h2.eventually_lt continuousAt_const (by simpa [← hv] using hη)).mono fun _ => le_of_lt)
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  -- the curve through `x` with velocity `v`
  let γ : ℝ → E := fun t => e x + t • u
  have hγ : HasDerivAt γ u 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (e x)
    rwa [one_smul] at this
  have hγ0 : γ 0 = e x := by simp [γ]
  have h3 : HasDerivAt (χ ∘ e.symm ∘ γ) (fderiv ℝ (χ ∘ e.symm) (e x) u) 0 := by
    have := hd.hasFDerivAt
    rw [← hγ0] at this
    have h := this.comp_hasDerivAt (0 : ℝ) hγ
    rwa [hγ0] at h
  have h4 : mvfderiv I χ x v = fderiv ℝ (χ ∘ e.symm) (e x) u := by
    rw [mvfderiv_eq_fderiv_comp he χ hx]
    rfl
  have h5 : Tendsto γ (𝓝 0) (𝓝 (e x)) := hγ0 ▸ hγ.continuousAt.tendsto
  have h6 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖(χ ∘ e.symm ∘ γ) t - (χ ∘ e.symm ∘ γ) 0‖ ≤
      C * (‖v‖ + η) * ‖t - 0‖ := by
    have h7 : Tendsto (e.symm ∘ γ) (𝓝 0) (𝓝 x) := by
      have := (e.continuousAt_symm (e.map_source hx)).tendsto
      rw [e.left_inv hx] at this
      exact this.comp h5
    filter_upwards [h5 (Metric.ball_mem_nhds _ hr), h7 hs] with t ht hts
    have h8 : edist ((e.symm ∘ γ) t) x ≤ ENNReal.ofReal (|t| * (‖v‖ + η)) := by
      have hseg : segment ℝ (e x) (γ t) ⊆ Metric.ball (e x) r :=
        (convex_ball _ _).segment_subset (Metric.mem_ball_self hr) ht
      have := he.edist_symm_le (I := I) (y := e x) (z := γ t)
        (A := ENNReal.ofReal (|t| * (‖v‖ + η))) (fun w hw => (hrb w (hseg hw)).1) fun w hw => by
          have h9 : γ t - e x = t • u := by simp [γ]
          rw [← ofReal_norm, h9, map_smul, norm_smul, Real.norm_eq_abs]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          refine le_trans (le_of_eq ?_) (hrb w (hseg hw)).2
          rw [metricInChart_self, Real.sqrt_sq (norm_nonneg _)]
      rw [e.left_inv hx, edist_comm] at this
      exact this
    have h10 := (h hts (mem_of_mem_nhds hs)).trans (mul_le_mul_right h8 (C : ℝ≥0∞))
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg, eDist_eq_eNorm_sub,
      ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h10
    have h11 : (χ ∘ e.symm ∘ γ) 0 = χ x := by
      simp only [Function.comp, hγ0, e.left_inv hx]
    rw [h11, sub_zero, Real.norm_eq_abs]
    exact h10.trans (le_of_eq (by ring))
  have h12 := h3.hasFDerivAt.le_of_lip' (by positivity) h6
  rw [ContinuousLinearMap.norm_toSpanSingleton] at h12
  rw [h4]
  calc _ ≤ C * (‖v‖ + η) := h12
    _ = C * ‖v‖ + C * η := by ring
    _ ≤ _ := by gcongr

/-- **The derivative of a Lipschitz function** for the Riemannian distance has norm at most the
Lipschitz constant, at every point. -/
theorem LipschitzWith.norm_mvfderiv_le [BoundarylessManifold I M] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {χ : M → G} {C : ℝ≥0} (h : LipschitzWith C χ)
    (x : M) : ‖mvfderiv I χ x‖ ≤ C :=
  (h.lipschitzOnWith (s := univ)).norm_mvfderiv_le univ_mem

variable [FiniteDimensional ℝ E]

/-- **The inverse of a smooth chart is locally Lipschitz** for the Riemannian distance. -/
theorem IsSmoothChart.locallyLipschitzOn_symm (he : IsSmoothChart I e) :
    LocallyLipschitzOn e.target e.symm := by
  intro y hy
  have := FiniteDimensional.proper_real E
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (e.open_target.mem_nhds hy)
  obtain ⟨C, hC, h⟩ := exists_norm_chartDerivSymm_comparison he (isCompact_closedBall y r) hrt
  lift C to ℝ≥0 using hC.le
  refine ⟨C, Metric.closedBall y r, mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds y hr), fun a ha b hb => ?_⟩
  have hs := (convex_closedBall y r).segment_subset ha hb
  refine he.edist_symm_le (hs.trans hrt) fun w hw => ?_
  have h1 := (h w (hs hw) (b - a)).1
  rw [edist_comm, eDist_eq_eNorm_sub, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h1

/-- A function that is locally Lipschitz for the Riemannian distance is locally Lipschitz in all
smooth charts. -/
theorem LocallyLipschitzOn.mlocallyLipschitzOn {G : Type*} [PseudoEMetricSpace G]
    {χ : M → G} {U : Set M} (h : LocallyLipschitzOn U χ) :
    MLocallyLipschitzOn I U χ := fun _ he =>
  h.comp (he.locallyLipschitzOn_symm.mono inter_subset_left) fun _ hy => hy.2
