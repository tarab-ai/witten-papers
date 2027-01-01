/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SmoothInverse
import Geomlib.Manifold.Complete.LipschitzMap
import Geomlib.Manifold.Riemannian.GeodesicComplete
import Geomlib.Manifold.Riemannian.NormalChart

/-!
# Normal balls

Short geodesics are minimal, and their initial velocity is a smooth function of both end points.

## Main statements

* `exists_smooth_log`: in a chart the initial velocity `V(x, y)` of the short geodesic from `x` to
  `y` is a smooth function of `x` and `y`.
* `IsExpAt.norm_le_dist`: if `e` has a smooth inverse near the image of a closed ball, then the
  geodesics `t ↦ e (t u)` in this ball are minimal.
* `exists_normal_ball`: every point `x₀` has a ball such that for all points `q` of the ball the
  distance to `q` is smooth on the ball without `q`, and such that all points of the ball are
  reached from `q` by a geodesic of minimal length.

## References

* M. P. do Carmo, *Riemannian Geometry*, Chapter 3. That short geodesics are minimal is proved here
  with a function of class `C^1` whose gradient has length at most `1`, and not with polar
  coordinates along a curve.
-/

open Set Filter Module Bundle Metric MetricMeasure CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal NNReal

noncomputable section

/-- A function of class `C^1` with slope at most `1` that is the identity on `(-∞, a]` and constant
on `[b, ∞)`. -/
private theorem exists_truncation {a b : ℝ} (hab : a < b) : ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧
    (∀ s ≤ a, g s = s) ∧ (∀ s, b ≤ s → g s = g b) ∧ ∀ s, |deriv g s| ≤ 1 := by
  let θ : ℝ → ℝ := fun t => max 0 (min 1 ((b - t) / (b - a)))
  have hθ : Continuous θ := by fun_prop
  have hba : 0 < b - a := sub_pos.2 hab
  have hi : ∀ s t, IntervalIntegrable θ MeasureTheory.volume s t := fun s t =>
    hθ.intervalIntegrable s t
  let g : ℝ → ℝ := fun s => a + ∫ t in a..s, θ t
  have hg : ∀ s, HasDerivAt g (θ s) s := fun s =>
    (intervalIntegral.integral_hasDerivAt_right (hi a s)
      hθ.stronglyMeasurable.stronglyMeasurableAtFilter hθ.continuousAt).const_add a
  have hg' : deriv g = θ := funext fun s => (hg s).deriv
  refine ⟨g, contDiff_one_iff_deriv.2 ⟨fun s => (hg s).differentiableAt, hg' ▸ hθ⟩,
    fun s hs => ?_, fun s hs => ?_, fun s => ?_⟩
  · have h1 : ∫ t in a..s, θ t = ∫ _ in a..s, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_ge hs] at ht
      have h2 : 1 ≤ (b - t) / (b - a) := (one_le_div hba).2 (by linarith [ht.2])
      simp only [θ, min_eq_left h2, max_eq_right zero_le_one]
    simp only [g, h1, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have h1 : ∫ t in b..s, θ t = 0 := by
      rw [← intervalIntegral.integral_zero (a := b) (b := s) (μ := MeasureTheory.volume)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hs] at ht
      have h2 : (b - t) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hba.le
      exact max_eq_left ((min_le_right _ _).trans h2)
    simp only [g]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b s), h1, add_zero]
  · rw [hg', abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)

/-- A function of two points that is small at `(x₀, x₀)` is small for all pairs of points of a
ball. -/
private theorem exists_ball_forall_lt {X Y Z : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    [SeminormedAddCommGroup Z] {c : X → Y} {V : Y × Y → Z} {x₀ : X} (hc : ContinuousAt c x₀)
    (hV : ContinuousAt V (c x₀, c x₀)) (h0 : V (c x₀, c x₀) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ q ∈ ball x₀ r, ∀ y ∈ ball x₀ r, ‖V (c q, c y)‖ < ε := by
  have h1 : Tendsto (fun z : X × X => c z.1) (𝓝 (x₀, x₀)) (𝓝 (c x₀)) :=
    hc.tendsto.comp (continuous_fst.tendsto (x₀, x₀))
  have h2 : Tendsto (fun z : X × X => c z.2) (𝓝 (x₀, x₀)) (𝓝 (c x₀)) :=
    hc.tendsto.comp (continuous_snd.tendsto (x₀, x₀))
  have h3 := (hV.tendsto.comp (h1.prodMk_nhds h2)).norm
  rw [h0, norm_zero] at h3
  obtain ⟨r, hr, h4⟩ := Metric.mem_nhds_iff.1 (h3.eventually (gt_mem_nhds hε))
  refine ⟨r, hr, fun q hq y hy => ?_⟩
  have h5 : (q, y) ∈ ball (x₀, x₀) r := by
    rw [← ball_prod_same]
    exact ⟨hq, hy⟩
  exact h4 h5

section minimal

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]
  {p : M} {e : TangentSpace (𝓡 n) p → M} {G : M → TangentSpace (𝓡 n) p} {W : Set M}

/-- If `G` is a smooth right inverse of `e`, then `|∇ (½ |G|²)| ≤ |G|`, by the lemma of Gauss. -/
private theorem IsExpAt.abs_inner_mfderiv_le (he : IsExpAt (𝓡 n) p e) (hW : IsOpen W)
    (hG : ContMDiffOn (𝓡 n) 𝓘(ℝ, TangentSpace (𝓡 n) p) 1 G W) (hr : ∀ y ∈ W, e (G y) = y)
    {y : M} (hy : y ∈ W) (v : TangentSpace (𝓡 n) y) :
    |(inner ℝ (G y) (show TangentSpace (𝓡 n) p from
      mfderiv (𝓡 n) 𝓘(ℝ, TangentSpace (𝓡 n) p) G y v) : ℝ)| ≤ ‖G y‖ * ‖v‖ := by
  have hGd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, TangentSpace (𝓡 n) p) G y :=
    (hG.contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have hed : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (G y) :=
    he.contMDiff.mdifferentiableAt (by simp)
  set u : TangentSpace (𝓡 n) p := mfderiv (𝓡 n) 𝓘(ℝ, TangentSpace (𝓡 n) p) G y v with hu
  -- `de (dG v) = v`
  have h1 : (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (G y) u : EuclideanSpace ℝ (Fin n)) =
      (v : EuclideanSpace ℝ (Fin n)) := by
    have h2 : HasMFDerivAt (𝓡 n) (𝓡 n) (e ∘ G) y
        ((mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (G y)).comp
          (mfderiv (𝓡 n) 𝓘(ℝ, TangentSpace (𝓡 n) p) G y)) :=
      hed.hasMFDerivAt.comp y hGd.hasMFDerivAt
    have h3 : e ∘ G =ᶠ[𝓝 y] id := by
      filter_upwards [hW.mem_nhds hy] with z hz using hr z hz
    have h4 := h2.mfderiv.symm.trans h3.mfderiv_eq
    rw [mfderiv_id] at h4
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v) h4
  have hnorm : ∀ {q q' : M} (_ : q = q') (z : EuclideanSpace ℝ (Fin n)),
      norm (E := TangentSpace (𝓡 n) q) z = norm (E := TangentSpace (𝓡 n) q') z := by
    rintro q _ rfl z
    rfl
  have h2 : ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (G y) u‖ = ‖v‖ :=
    (congrArg (fun z : EuclideanSpace ℝ (Fin n) =>
      norm (E := TangentSpace (𝓡 n) (e (G y))) z) h1).trans (hnorm (hr y hy) v)
  change |(inner ℝ (G y) u : ℝ)| ≤ _
  rw [← he.inner_mfderiv (G y) u]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [h2, he.norm_mfderiv_self]

variable [IsRiemannianManifold (𝓡 n) M]

/-- **Short geodesics are minimal.** Let `G` be a smooth right inverse of `e` on the open set `W`
that contains the image of the closed ball of radius `R`, and an inverse on this ball. Then
`t ↦ e (t u)` is minimal on `[0, 1]` for `|u| < R`. -/
theorem IsExpAt.norm_le_dist (he : IsExpAt (𝓡 n) p e) (hW : IsOpen W)
    (hG : ContMDiffOn (𝓡 n) 𝓘(ℝ, TangentSpace (𝓡 n) p) 1 G W) (hr : ∀ y ∈ W, e (G y) = y)
    {R : ℝ} (hl : ∀ u, ‖u‖ ≤ R → e u ∈ W ∧ G (e u) = u) {u : TangentSpace (𝓡 n) p}
    (hu : ‖u‖ < R) : ‖u‖ ≤ dist p (e u) := by
  classical
  have := FiniteDimensional.proper_real (TangentSpace (𝓡 n) p)
  refine le_of_forall_pos_le_add fun η hη => ?_
  -- `s w = √(|w|² + ε²)`, with a small `ε`
  obtain ⟨a, hua, haR⟩ := exists_between hu
  have ha : 0 < a := (norm_nonneg u).trans_lt hua
  set ε := min η (a - ‖u‖) with hε
  have hε0 : 0 < ε := lt_min hη (sub_pos.2 hua)
  let s : TangentSpace (𝓡 n) p → ℝ := fun w => √(‖w‖ ^ 2 + ε ^ 2)
  have hs0 : ∀ w : TangentSpace (𝓡 n) p, ‖w‖ ^ 2 + ε ^ 2 ≠ 0 := fun w => by positivity
  have hsw : ∀ w : TangentSpace (𝓡 n) p, ‖w‖ ≤ s w := fun w => Real.le_sqrt_of_sq_le (by nlinarith)
  have hspos : ∀ w, 0 < s w := fun w => Real.sqrt_pos.2 (by positivity)
  have hsu : s u ≤ a := by
    have h1 : ‖u‖ + ε ≤ a := by linarith [min_le_right η (a - ‖u‖)]
    refine le_trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) h1
    nlinarith [norm_nonneg u]
  have hs00 : s 0 = ε := by simp [s, Real.sqrt_sq hε0.le]
  obtain ⟨g, hg, hga, hgR, hg1⟩ := exists_truncation haR
  let k : TangentSpace (𝓡 n) p → ℝ := fun w => g (s w)
  have hsc : ContDiff ℝ 1 s := ((contDiff_norm_sq ℝ).add contDiff_const).sqrt hs0
  have hk : ContDiff ℝ 1 k := hg.comp hsc
  have hkd : ∀ w v, fderiv ℝ k w v = deriv g (s w) * (inner ℝ w v / s w) := fun w v => by
    have h1 : HasFDerivAt (fun w : TangentSpace (𝓡 n) p => ‖w‖ ^ 2 + ε ^ 2)
        (2 • innerSL ℝ w) w := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.add_const _
    have h2 := ((hg.differentiable one_ne_zero (s w)).hasDerivAt.comp_hasFDerivAt w
      (h1.sqrt (hs0 w)))
    have h3 : fderiv ℝ k w = _ := h2.fderiv
    rw [h3]
    simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    have h4 : √(‖w‖ ^ 2 + ε ^ 2) = s w := rfl
    rw [h4]
    have := (hspos w).ne'
    push_cast
    field_simp
  -- the function `F = g(√(|G|² + ε²))`, continued by a constant
  let K : Set M := e '' closedBall 0 R
  have hK : IsClosed K := ((isCompact_closedBall _ _).image he.contMDiff.continuous).isClosed
  have hKW : K ⊆ W := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hl w (mem_closedBall_zero_iff.1 hw)).1
  let F : M → ℝ := fun y => if y ∈ W then k (G y) else g R
  have hF1 : ∀ y ∈ W, F =ᶠ[𝓝 y] k ∘ G := fun y hy => by
    filter_upwards [hW.mem_nhds hy] with z hz using ite_eq_left hz
  have hF2 : ∀ y ∉ W, F =ᶠ[𝓝 y] fun _ => g R := fun y hy => by
    filter_upwards [hK.isOpen_compl.mem_nhds fun h => hy (hKW h)] with z hz
    by_cases hzW : z ∈ W
    · have h1 : R < ‖G z‖ := by
        by_contra! h
        exact hz ⟨G z, mem_closedBall_zero_iff.2 h, hr z hzW⟩
      rw [show F z = k (G z) from ite_eq_left hzW]
      exact hgR _ (h1.le.trans (hsw _))
    · exact ite_eq_right hzW
  have hFc : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 F := fun y => by
    by_cases hy : y ∈ W
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (hF1 y hy)
      exact hk.contMDiff.contMDiffAt.comp y (hG.contMDiffAt (hW.mem_nhds hy))
    · exact contMDiffAt_const.congr_of_eventuallyEq (hF2 y hy)
  have hFL : LipschitzWith 1 F := by
    refine lipschitzWith_of_norm_mfderiv_le (I := 𝓡 n) (J := 𝓘(ℝ, ℝ)) hFc one_ne_zero
      fun y v => ?_
    rw [NNReal.coe_one, one_mul, norm_tangentSpace_vectorSpace]
    by_cases hy : y ∈ W
    · have hGd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, TangentSpace (𝓡 n) p) G y :=
        (hG.contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt one_ne_zero
      have h1 : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 n) p) 𝓘(ℝ, ℝ) k (G y) :=
        (hk.differentiable one_ne_zero _).mdifferentiableAt
      have h2 := (hF1 y hy).mfderiv_eq.trans (mfderiv_comp y h1 hGd)
      rw [mfderiv_eq_fderiv] at h2
      have h3 := congrArg (fun L : TangentSpace (𝓡 n) y →L[ℝ] ℝ => ‖L v‖) h2
      refine (le_of_eq h3).trans ?_
      change ‖fderiv ℝ k (G y) (show TangentSpace (𝓡 n) p from
        mfderiv (𝓡 n) 𝓘(ℝ, TangentSpace (𝓡 n) p) G y v)‖ ≤ _
      rw [hkd, norm_mul, Real.norm_eq_abs, norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (hspos _)]
      have h4 := he.abs_inner_mfderiv_le hW hG hr hy v
      refine (mul_le_of_le_one_left (by positivity) (hg1 _)).trans ?_
      rw [div_le_iff₀ (hspos _), mul_comm ‖v‖]
      exact h4.trans (mul_le_mul_of_nonneg_right (hsw _) (norm_nonneg _))
    · have h1 := ((hasMFDerivAt_const (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (g R) y).congr_of_eventuallyEq
        (hF2 y hy)).mfderiv
      have h3 := congrArg (fun L : TangentSpace (𝓡 n) y →L[ℝ] ℝ => ‖L v‖) h1
      refine (le_of_eq h3).trans ?_
      exact norm_zero.le.trans (norm_nonneg v)
  -- the values of `F` at `e u` and at `p`
  have hR0 : 0 ≤ R := (norm_nonneg u).trans hu.le
  have h1 : F (e u) = s u := by
    obtain ⟨h2, h3⟩ := hl u hu.le
    rw [show F (e u) = k (G (e u)) from ite_eq_left h2, h3]
    exact hga _ hsu
  have h2 : F p = ε := by
    obtain ⟨h2, h3⟩ := hl 0 (by rwa [norm_zero])
    rw [he.map_zero] at h2 h3
    rw [show F p = k (G p) from ite_eq_left h2, h3]
    refine (hga _ ?_).trans hs00
    rw [hs00]
    linarith [min_le_right η (a - ‖u‖), norm_nonneg u]
  have h3 := hFL.dist_le_mul (e u) p
  rw [NNReal.coe_one, one_mul, h1, h2, Real.dist_eq, dist_comm] at h3
  have h4 := (le_abs_self _).trans h3
  linarith [hsw u, min_le_left η (a - ‖u‖)]

end minimal

section ball

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

variable [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

/-- The end point `X(x, ξ)` of the geodesic with the initial velocity `ξ` at `x`, in a chart, is a
smooth function near `(y₀, 0)`. -/
private theorem exists_smooth_endpoint
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hc : IsSmoothChart (𝓡 n) c) {y₀ : EuclideanSpace ℝ (Fin n)} (hy : y₀ ∈ c.target) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)), IsOpen U ∧ (y₀, 0) ∈ U ∧
      ∃ X : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ ∞ X U ∧ ∀ x ξ, (x, ξ) ∈ U → x ∈ c.target ∧ X (x, ξ) ∈ c.target ∧
          ∀ e : TangentSpace (𝓡 n) (c.symm x) → M, IsExpAt (𝓡 n) (c.symm x) e →
            e (chartDerivSymm (𝓡 n) c x ξ) = c.symm (X (x, ξ)) := by
  obtain ⟨U, hU, hzU, δ, hδ, φ, hφ, h⟩ := exists_smooth_local_geodesics hc
    (z₀ := (y₀, (0 : EuclideanSpace ℝ (Fin n)))) hy
  set τ := δ / 2 with hτ
  have hτ0 : 0 < τ := by positivity
  have hτδ : τ ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  let σ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun z => (z.1, τ⁻¹ • z.2)
  have hσ : ContDiff ℝ ∞ σ := by fun_prop
  refine ⟨σ ⁻¹' U, hU.preimage hσ.continuous, by simpa [σ] using hzU, fun z => φ (σ z, τ),
    hφ.comp (hσ.prodMk contDiff_const).contDiffOn fun z hz => ⟨hz, hτδ⟩, fun x ξ hz => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h (σ (x, ξ)) hz
  have h2' : φ (σ (x, ξ), 0) = x := h2
  have hx : x ∈ c.target := h2' ▸ h1 0 h0δ
  refine ⟨hx, h1 τ hτδ, fun e he => ?_⟩
  have hφ1 : DifferentiableAt ℝ (fun t => φ (σ (x, ξ), t)) 0 := by
    have h5 : ContDiffAt ℝ ∞ φ (σ (x, ξ), 0) :=
      hφ.contDiffAt ((hU.prod isOpen_Ioo).mem_nhds ⟨hz, h0δ⟩)
    exact (h5.differentiableAt (by simp)).comp (0 : ℝ)
      ((differentiableAt_const _).prodMk differentiableAt_id)
  set u := chartDerivSymm (𝓡 n) c x (τ⁻¹ • ξ) with hu
  have hγ : IsGeodesicOn (n := n) (fun t : ℝ => e (t • u)) (Ioo (-δ) δ) :=
    (he.isGeodesic u).isGeodesicOn _
  have hD : ∀ {a b : EuclideanSpace ℝ (Fin n)} (_ : a = b) (v : EuclideanSpace ℝ (Fin n)),
      (chartDerivSymm (𝓡 n) c a v : EuclideanSpace ℝ (Fin n)) = chartDerivSymm (𝓡 n) c b v := by
    rintro a _ rfl v
    rfl
  have h5 := hγ.eqOn h4 h0δ (by simp only [zero_smul, he.map_zero, h2']) (by
    refine (he.velocity_zero u).trans ?_
    refine Eq.trans ?_ (hc.velocity_symm_comp hφ1 (h1 0 h0δ)).symm
    rw [h3]
    exact (hD h2' _).symm) hτδ
  refine Eq.trans ?_ h5
  change _ = e (τ • u)
  rw [hu, ← map_smul, smul_inv_smul₀ hτ0.ne']

variable [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M]

/-- **The initial velocity of short geodesics.** In a chart, near `(y₀, y₀)`, the initial velocity
`V(x, y)` of the short geodesic from `x` to `y` is a smooth function. -/
theorem exists_smooth_log {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hc : IsSmoothChart (𝓡 n) c) {y₀ : EuclideanSpace ℝ (Fin n)} (hy : y₀ ∈ c.target) :
    ∃ N : Set (EuclideanSpace ℝ (Fin n)), IsOpen N ∧ y₀ ∈ N ∧ N ⊆ c.target ∧ ∃ ρ > 0,
      ∃ V : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ ∞ V (N ×ˢ N) ∧ ∀ x ∈ N, ∀ e : TangentSpace (𝓡 n) (c.symm x) → M,
          IsExpAt (𝓡 n) (c.symm x) e →
            (∀ y ∈ N, e (chartDerivSymm (𝓡 n) c x (V (x, y))) = c.symm y) ∧
            ∀ ξ, ‖ξ‖ < ρ → e (chartDerivSymm (𝓡 n) c x ξ) ∈ c.symm '' N →
              V (x, c (e (chartDerivSymm (𝓡 n) c x ξ))) = ξ := by
  obtain ⟨U, hU, hzU, X, hX, h⟩ := exists_smooth_endpoint hc hy
  have hXd : DifferentiableAt ℝ X (y₀, 0) :=
    (hX.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have hX0 : ∀ x, (x, 0) ∈ U → X (x, 0) = x := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := h x 0 hx
    obtain ⟨e, he⟩ := exists_isExpAt (n := n) (c.symm x)
    refine c.symm.injOn h2 h1 ?_
    rw [← h3 e he, map_zero, he.map_zero]
  -- the derivative of the end point at `(y₀, 0)` is `(a, b) ↦ a + b`
  have hd1 : ∀ a, fderiv ℝ X (y₀, 0) (a, 0) = a := fun a => by
    have h1 : HasDerivAt (fun s : ℝ => (y₀ + s • a, (0 : EuclideanSpace ℝ (Fin n))))
        (a, 0) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add y₀
    have h2 : HasFDerivAt X (fderiv ℝ X (y₀, 0)) (y₀ + (0 : ℝ) • a, 0) := by
      simpa using hXd.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 : (fun s : ℝ => y₀ + s • a) =ᶠ[𝓝 0]
        X ∘ fun s : ℝ => (y₀ + s • a, (0 : EuclideanSpace ℝ (Fin n))) := by
      have h5 : U ∈ 𝓝 (y₀ + (0 : ℝ) • a, (0 : EuclideanSpace ℝ (Fin n))) := by
        simpa using hU.mem_nhds hzU
      filter_upwards [h1.continuousAt.eventually h5] with s hs using (hX0 _ hs).symm
    have h5 : HasDerivAt (fun s : ℝ => y₀ + s • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add y₀
    exact (h3.congr_of_eventuallyEq h4).unique h5
  have hd2 : ∀ b, fderiv ℝ X (y₀, 0) (0, b) = b := fun b => by
    obtain ⟨e, he⟩ := exists_isExpAt (n := n) (c.symm y₀)
    have h1 : HasDerivAt (fun s : ℝ => (y₀, s • b)) (0, b) 0 := by
      refine HasDerivAt.prodMk (hasDerivAt_const _ _) ?_
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
    have h2 : HasFDerivAt X (fderiv ℝ X (y₀, 0)) (y₀, (0 : ℝ) • b) := by
      simpa using hXd.hasFDerivAt
    have h3 : HasDerivAt (fun s : ℝ => X (y₀, s • b)) (fderiv ℝ X (y₀, 0) (0, b)) 0 :=
      h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 : X (y₀, (0 : ℝ) • b) = y₀ := by rw [zero_smul, hX0 _ hzU]
    -- this is the velocity of a geodesic at the time `0`
    have h5 := hc.velocity_symm_comp h3.differentiableAt (by rw [h4]; exact hy)
    rw [h3.deriv] at h5
    have h6 : (fun s : ℝ => e (s • chartDerivSymm (𝓡 n) c y₀ b)) =ᶠ[𝓝 0]
        fun s : ℝ => c.symm (X (y₀, s • b)) := by
      have h7 : U ∈ 𝓝 (y₀, (0 : ℝ) • b) := by simpa using hU.mem_nhds hzU
      filter_upwards [h1.continuousAt.eventually h7] with s hs
      rw [← map_smul]
      exact (h _ _ hs).2.2 e he
    have h7 := he.velocity_zero (chartDerivSymm (𝓡 n) c y₀ b)
    have h8 := h6.velocity_eq (I := 𝓡 n)
    have hD : ∀ {a a' : EuclideanSpace ℝ (Fin n)} (_ : a = a') (v : EuclideanSpace ℝ (Fin n)),
        (chartDerivSymm (𝓡 n) c a v : EuclideanSpace ℝ (Fin n)) =
          chartDerivSymm (𝓡 n) c a' v := by
      rintro a _ rfl v
      rfl
    refine (hc.bijective_chartDerivSymm hy).injective ?_
    exact ((hD h4 _).symm.trans h5.symm).trans (h8.symm.trans h7)
  -- the map `(x, ξ) ↦ (x, X(x, ξ))` has a smooth inverse
  let Ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun z => (z.1, X z)
  have hΨ : ContDiffOn ℝ ∞ Ψ U := contDiff_fst.contDiffOn.prodMk hX
  have hΨd : (fderiv ℝ Ψ (y₀, 0)).IsInvertible := by
    let A : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      (ContinuousLinearEquiv.refl ℝ _).skewProd (ContinuousLinearEquiv.refl ℝ _)
        (ContinuousLinearMap.id ℝ _)
    refine ⟨A, ?_⟩
    have h1 : HasFDerivAt Ψ ((ContinuousLinearMap.fst ℝ _ _).prod (fderiv ℝ X (y₀, 0)))
        (y₀, 0) := hasFDerivAt_fst.prodMk hXd.hasFDerivAt
    rw [h1.fderiv]
    refine ContinuousLinearMap.ext fun z => ?_
    have h2 : z = (z.1, 0) + (0, z.2) := by simp
    refine Prod.ext rfl ?_
    change z.2 + z.1 = fderiv ℝ X (y₀, 0) z
    conv_rhs => rw [h2, map_add, hd1, hd2]
    exact add_comm _ _
  obtain ⟨Φ, hΦ0, hΦU, hΦ, -, hΦs⟩ := hΨ.exists_openPartialHomeomorph hU hzU hΨd
  have hΦ1 : Φ (y₀, 0) = (y₀, y₀) := by rw [hΦ]; exact Prod.ext rfl (hX0 _ hzU)
  -- a product of balls in the domain and in the image
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.mem_nhds_iff.1 (Φ.open_source.mem_nhds hΦ0)
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.mem_nhds_iff.1 (Φ.open_target.mem_nhds
    (hΦ1 ▸ Φ.map_source hΦ0))
  obtain ⟨ε₃, hε₃, h3⟩ := Metric.mem_nhds_iff.1 (c.open_target.mem_nhds hy)
  rw [← ball_prod_same] at h1 h2
  set r := min ε₁ (min ε₂ ε₃) with hr
  have hr1 : ball y₀ r ⊆ ball y₀ ε₁ := ball_subset_ball (min_le_left _ _)
  have hr2 : ball y₀ r ⊆ ball y₀ ε₂ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : ball y₀ r ⊆ ball y₀ ε₃ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ball y₀ r, isOpen_ball, mem_ball_self (lt_min hε₁ (lt_min hε₂ hε₃)), hr3.trans h3, ε₁,
    hε₁, fun z => (Φ.symm z).2, ?_, fun x hx e he => ⟨fun y hy' => ?_, fun ξ hξ _ => ?_⟩⟩
  · exact contDiff_snd.comp_contDiffOn (hΦs.mono ((prod_mono hr2 hr2).trans h2))
  · have h4 : (x, y) ∈ Φ.target := h2 ⟨hr2 hx, hr2 hy'⟩
    have h5 : Ψ (Φ.symm (x, y)) = (x, y) := by rw [← hΦ, Φ.right_inv h4]
    have h6 : Φ.symm (x, y) = (x, (Φ.symm (x, y)).2) :=
      Prod.ext (congrArg (fun z => z.1) h5) rfl
    have h7 := h x (Φ.symm (x, y)).2 (h6 ▸ hΦU (Φ.map_target h4))
    rw [h7.2.2 e he, ← h6]
    exact congrArg c.symm (congrArg (fun z => z.2) h5)
  · have h4 : (x, ξ) ∈ Φ.source := h1 ⟨hr1 hx, mem_ball_zero_iff.2 hξ⟩
    have h5 := h x ξ (hΦU h4)
    have h6 : (x, c (e (chartDerivSymm (𝓡 n) c x ξ))) = Φ (x, ξ) := by
      rw [h5.2.2 e he, c.right_inv h5.2.1, hΦ]
    simp only [h6, Φ.left_inv h4]

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] in
/-- The inverse of the exponential map at the point `x` of a chart is smooth. -/
private theorem contMDiffOn_log {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hc : IsSmoothChart (𝓡 n) c) {N : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : ContDiffOn ℝ ∞ V (N ×ˢ N)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ N) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun y => V (x, c y))
      (c.source ∩ c ⁻¹' N) := by
  have h1 : ContDiffOn ℝ ∞ (fun y => V (x, y)) N :=
    hV.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy => ⟨hx, hy⟩
  exact h1.contMDiffOn.comp (hc.contMDiffOn.mono inter_subset_left) fun y hy => hy.2

omit [CompleteSpace M] in
/-- The geodesics with the initial velocities `V(x, y)` of `exists_smooth_log` are minimal, if
`V(x, y)` is small. -/
private theorem norm_log_eq_dist {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hc : IsSmoothChart (𝓡 n) c) {N : Set (EuclideanSpace ℝ (Fin n))} (hN : IsOpen N)
    (hNc : N ⊆ c.target)
    {V : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : ContDiffOn ℝ ∞ V (N ×ˢ N)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ N)
    {e : TangentSpace (𝓡 n) (c.symm x) → M} (he : IsExpAt (𝓡 n) (c.symm x) e)
    (h1 : ∀ y ∈ N, e (chartDerivSymm (𝓡 n) c x (V (x, y))) = c.symm y) {ρ : ℝ}
    (h2 : ∀ ξ, ‖ξ‖ < ρ → e (chartDerivSymm (𝓡 n) c x ξ) ∈ c.symm '' N →
      V (x, c (e (chartDerivSymm (𝓡 n) c x ξ))) = ξ) {C R : ℝ} (hC : 0 < C)
    (hCn : ∀ ξ, ‖chartDerivSymm (𝓡 n) c x ξ‖ ≤ C * ‖ξ‖ ∧
      ‖ξ‖ ≤ C * ‖chartDerivSymm (𝓡 n) c x ξ‖) (hR : C * R < ρ)
    (hball : closedBall (c.symm x) R ⊆ c.source ∩ c ⁻¹' N) {y : M}
    (hy : y ∈ c.source ∩ c ⁻¹' N) (hyR : ‖V (x, c y)‖ < R / C) :
    e (chartDerivSymm (𝓡 n) c x (V (x, c y))) = y ∧
      ‖chartDerivSymm (𝓡 n) c x (V (x, c y))‖ = dist (c.symm x) y := by
  have hr : ∀ y ∈ c.source ∩ c ⁻¹' N, e (chartDerivSymm (𝓡 n) c x (V (x, c y))) = y :=
    fun y hy => by rw [h1 (c y) hy.2, c.left_inv hy.1]
  have hG : ContMDiffOn (𝓡 n) 𝓘(ℝ, TangentSpace (𝓡 n) (c.symm x)) 1
      (fun y => chartDerivSymm (𝓡 n) c x (V (x, c y))) (c.source ∩ c ⁻¹' N) :=
    (chartDerivSymm (𝓡 n) c x).contDiff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_log hc hV hx).of_le (by simp))
  have hGy : ‖chartDerivSymm (𝓡 n) c x (V (x, c y))‖ < R := by
    rw [lt_div_iff₀ hC, mul_comm] at hyR
    exact (hCn _).1.trans_lt hyR
  refine ⟨hr y hy, le_antisymm ?_ ?_⟩
  · have h3 := he.norm_le_dist (c.isOpen_inter_preimage hN) hG hr (R := R) (fun u hu => ?_) hGy
    · rwa [hr y hy] at h3
    obtain ⟨ξ, rfl⟩ := (hc.bijective_chartDerivSymm (hNc hx)).surjective u
    have h4 : ‖ξ‖ < ρ := ((hCn ξ).2.trans (mul_le_mul_of_nonneg_left hu hC.le)).trans_lt hR
    have h5 : e (chartDerivSymm (𝓡 n) c x ξ) ∈ c.source ∩ c ⁻¹' N := by
      refine hball ?_
      rw [mem_closedBall, dist_comm]
      exact (he.dist_le_norm _).trans hu
    exact ⟨h5, congrArg (chartDerivSymm (𝓡 n) c x) (h2 ξ h4 ⟨_, h5.2, c.left_inv h5.1⟩)⟩
  · have h3 := he.dist_le_norm (chartDerivSymm (𝓡 n) c x (V (x, c y)))
    rwa [hr y hy] at h3

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] in
/-- The length of `V(x, y)` is a smooth function of `y` where it is not `0`. -/
private theorem contMDiffAt_norm_log {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hc : IsSmoothChart (𝓡 n) c) {N : Set (EuclideanSpace ℝ (Fin n))} (hN : IsOpen N)
    {V : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : ContDiffOn ℝ ∞ V (N ×ˢ N)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ N) {y : M}
    (hy : y ∈ c.source ∩ c ⁻¹' N) (h0 : chartDerivSymm (𝓡 n) c x (V (x, c y)) ≠ 0) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => ‖chartDerivSymm (𝓡 n) c x (V (x, c y))‖) y := by
  have h5 : ContDiffAt ℝ ∞ (fun ξ => ‖chartDerivSymm (𝓡 n) c x ξ‖) (V (x, c y)) :=
    (contDiffAt_norm ℝ h0).comp _ (chartDerivSymm (𝓡 n) c x).contDiff.contDiffAt
  exact ContMDiffAt.comp (g := fun ξ => ‖chartDerivSymm (𝓡 n) c x ξ‖) y h5.contMDiffAt
    ((contMDiffOn_log hc hV hx).contMDiffAt ((c.isOpen_inter_preimage hN).mem_nhds hy))

/-- **Normal balls with a common radius**: for `q` in a ball round `x₀` the distance to `q` is
smooth on the ball without `q`, and every point of the ball is reached by a geodesic from `q` of
minimal length. -/
theorem exists_normal_ball (x₀ : M) : ∃ r > 0, ∀ q ∈ ball x₀ r,
    ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => dist y q) (ball x₀ r \ {q}) ∧
      ∀ e : TangentSpace (𝓡 n) q → M, IsExpAt (𝓡 n) q e →
        ∀ y ∈ ball x₀ r, ∃ w : TangentSpace (𝓡 n) q, e w = y ∧ ‖w‖ = dist q y := by
  have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) x₀
  have hxc := mem_interiorChartAt_source (I := 𝓡 n) x₀
  generalize interiorChartAt (𝓡 n) x₀ = c at hc hxc
  obtain ⟨N, hN, hyN, hNc, ρ, hρ, V, hV, h⟩ := exists_smooth_log hc (c.map_source hxc)
  -- the norms at the points of a compact ball in the chart are comparable
  obtain ⟨η, hη, hηN⟩ := nhds_basis_closedBall.mem_iff.1 (hN.mem_nhds hyN)
  obtain ⟨C, hC, hCn⟩ := exists_norm_chartDerivSymm_comparison hc
    (isCompact_closedBall (c x₀) η) (hηN.trans hNc)
  have hW : IsOpen (c.source ∩ c ⁻¹' N) := c.isOpen_inter_preimage hN
  -- the radii
  obtain ⟨r₁, hr₁, h1⟩ : ∃ r > 0, ball x₀ r ⊆
      c.source ∩ c ⁻¹' N ∩ c ⁻¹' closedBall (c x₀) η := by
    refine Metric.mem_nhds_iff.1 (inter_mem (hW.mem_nhds ⟨hxc, hyN⟩) ?_)
    exact (c.continuousAt hxc).preimage_mem_nhds (closedBall_mem_nhds _ hη)
  obtain ⟨R, hR0, hRr, hRρ⟩ : ∃ R > 0, R < r₁ / 2 ∧ C * R < ρ := by
    obtain ⟨R, h2, h3⟩ := exists_between (lt_min (half_pos hr₁) (div_pos hρ hC))
    refine ⟨R, h2, h3.trans_le (min_le_left _ _), ?_⟩
    have h4 := h3.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ hC, mul_comm] at h4
  have hV0 : V (c x₀, c x₀) = 0 := by
    obtain ⟨e, he⟩ := exists_isExpAt (n := n) (c.symm (c x₀))
    have h2 : e (chartDerivSymm (𝓡 n) c (c x₀) 0) = c.symm (c x₀) := by
      rw [map_zero, he.map_zero]
    have h3 := (h _ hyN e he).2 0 (by rwa [norm_zero]) ⟨c x₀, hyN, h2.symm⟩
    rwa [h2, c.right_inv (c.map_source hxc)] at h3
  obtain ⟨r₂, hr₂, h2⟩ := exists_ball_forall_lt (c.continuousAt hxc)
    (hV.continuousOn.continuousAt ((hN.prod hN).mem_nhds ⟨hyN, hyN⟩)) hV0 (div_pos hR0 hC)
  refine ⟨min r₂ (r₁ / 2), by positivity, fun q hq => ?_⟩
  have hq1 : q ∈ ball x₀ (r₁ / 2) := ball_subset_ball (min_le_right _ _) hq
  have hq2 : q ∈ ball x₀ r₂ := ball_subset_ball (min_le_left _ _) hq
  obtain ⟨hqW, hqη⟩ := h1 (ball_subset_ball (by linarith) hq1)
  obtain ⟨x, hxN, hxη, rfl⟩ : ∃ x ∈ N, x ∈ closedBall (c x₀) η ∧ c.symm x = q :=
    ⟨c q, hqW.2, hqη, c.left_inv hqW.1⟩
  have hcx : c (c.symm x) = x := c.right_inv (hNc hxN)
  have hball : closedBall (c.symm x) R ⊆ c.source ∩ c ⁻¹' N := fun z hz => by
    refine (h1 ?_).1
    have h7 := dist_triangle z (c.symm x) x₀
    rw [mem_closedBall] at hz
    rw [mem_ball] at hq1 ⊢
    linarith
  have hyW : ∀ y ∈ ball x₀ (min r₂ (r₁ / 2)), y ∈ c.source ∩ c ⁻¹' N := fun y hy =>
    (h1 (ball_subset_ball ((min_le_right _ _).trans (by linarith)) hy)).1
  -- the inverse of the exponential map at `q`
  have key : ∀ e : TangentSpace (𝓡 n) (c.symm x) → M, IsExpAt (𝓡 n) (c.symm x) e →
      ∀ y ∈ ball x₀ (min r₂ (r₁ / 2)), e (chartDerivSymm (𝓡 n) c x (V (x, c y))) = y ∧
        ‖chartDerivSymm (𝓡 n) c x (V (x, c y))‖ = dist (c.symm x) y := by
    intro e he y hy
    refine norm_log_eq_dist hc hN hNc hV hxN he (h x hxN e he).1 (h x hxN e he).2 hC
      (hCn x hxη) hRρ hball (hyW y hy) ?_
    have h3 : ‖V (c (c.symm x), c y)‖ < R / C :=
      h2 _ hq2 y (ball_subset_ball (min_le_left _ _) hy)
    rwa [hcx] at h3
  refine ⟨?_, fun e he y hy => ⟨_, key e he y hy⟩⟩
  obtain ⟨e, he⟩ := exists_isExpAt (n := n) (c.symm x)
  have h3 : ∀ y ∈ ball x₀ (min r₂ (r₁ / 2)) \ {c.symm x},
      dist y (c.symm x) = ‖chartDerivSymm (𝓡 n) c x (V (x, c y))‖ :=
    fun y hy => by rw [(key e he y hy.1).2, dist_comm]
  refine ContMDiffOn.congr (fun y hy => ?_) h3
  have h4 : chartDerivSymm (𝓡 n) c x (V (x, c y)) ≠ 0 := fun h4 => hy.2 (by
    have h5 := (key e he y hy.1).1
    rw [h4, he.map_zero] at h5
    exact h5.symm)
  exact (contMDiffAt_norm_log hc hN hV hxN (hyW y hy.1) h4).contMDiffWithinAt

end ball

end
