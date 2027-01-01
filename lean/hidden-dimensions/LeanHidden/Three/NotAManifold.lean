/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Manifold
import LeanHidden.Three.Law
import LeanHidden.Three.Manifold

/-!
# The law `P` is not the law of a manifold

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns cryptography
or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 5.3, after Theorem 5.6. The law `P` of
Theorem 5.6 satisfies the rules (R1) to (R5) with `λ = j²`, but it is not the law of three points of
a closed manifold of dimension 3 with `Ric ≥ 0`. The proof needs only the law of one distance.

Let the distance of two independent points of `M` have the law `n r^(n-1) dr` on `[0, 1]`. So the
mean of `vol B_r(x)` is `V rⁿ` for `r ≤ 1`. By Bishop and Gromov `vol B_r(x) ≤ ω rⁿ`, and the
quotient tends to `1` for `r → 0`. Hence `V = ω`, and then `vol B_r(x) = ω rⁿ` for every `x`, so all
balls of radius `1/2` are Euclidean. A compact length space of dimension `n ≥ 2` with this property
has a volume different from `ω`.

## Main statements

* `ThreePoints.map_dist_ne`: for `n ≥ 2` the distance of two independent points of a closed manifold
  with `Ric ≥ 0` does not have the law `n r^(n-1) dr` on `[0, 1]`. (For `n = 1` the circle of length
  `2` has this law.)
* `ThreePoints.lawOf_ne_law`: the law of three points of a closed 3-manifold with `Ric ≥ 0` is not
  `law`; `ThreePoints.map_lawOf_ne_distLaw`: the same for the three distances alone.

Nothing is quoted, and nothing is assumed about the volume.
-/

open MeasureTheory Filter Set Metric MetricMeasure
open scoped Topology ENNReal Manifold

universe w

namespace ThreePoints

variable {n : ℕ} {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- If the mean volume of the balls of radius `r` is `V rⁿ` for `r ≤ 1`, then `V = ω`, and every
open ball of radius `1` has the volume `ω`. -/
private theorem volume_of_mean (hn : 0 < n) (hM : IsClosedRicciNonneg n M)
    (h : ∀ r ∈ Ioc (0 : ℝ) 1, ∫ x, (vol n M).real (closedBall x r) ∂(vol n M) =
      (vol n M).real univ ^ 2 * r ^ n) :
    (vol n M).real univ = omega n ∧ ∀ x, (vol n M).real (ball x 1) = omega n := by
  have := hM.isFiniteMeasure_vol
  have hcomp : CompactSpace M := hM.1
  have hω := omega_pos n
  have hV := hM.vol_real_univ_pos
  have hle (x : M) {r : ℝ} (hr : 0 < r) : (vol n M).real (closedBall x r) ≤ omega n * r ^ n := by
    simpa using (bishopGromov _ M hM x).measureReal_closedBall_le hn (hM.hasDensityAt x) hr
  have hmeas (r : ℝ) :
      AEStronglyMeasurable (fun x => (vol n M).real (closedBall x r)) (vol n M) := by
    have h1 : MeasurableSet {z : M × M | dist z.2 z.1 ≤ r} :=
      measurableSet_le (by fun_prop) measurable_const
    exact (measurable_measure_prodMk_left h1).ennreal_toReal.aestronglyMeasurable
  have hint {r : ℝ} (hr : 0 < r) :
      Integrable (fun x => (vol n M).real (closedBall x r)) (vol n M) :=
    Integrable.of_bound (hmeas r) (omega n * r ^ n) (.of_forall fun x => by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact hle x hr)
  -- the limit `r → 0` of the means
  have hVω : (vol n M).real univ = omega n := by
    have h1 : Tendsto (fun r : ℝ => ∫ x, (vol n M).real (closedBall x r) / (omega n * r ^ n)
        ∂(vol n M)) (𝓝[>] 0) (𝓝 (∫ _ : M, (1 : ℝ) ∂(vol n M))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
        (.of_forall fun r => by
          simpa only [div_eq_mul_inv] using (hmeas r).mul_const _) ?_ (integrable_const _)
        (.of_forall fun x => hM.hasDensityAt x)
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : 0 < r := hr
      refine .of_forall fun x => ?_
      rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
      exact hle x hr'
    have h2 : (fun _ : ℝ => (vol n M).real univ ^ 2 / omega n) =ᶠ[𝓝[>] 0]
        fun r : ℝ => ∫ x, (vol n M).real (closedBall x r) / (omega n * r ^ n) ∂(vol n M) := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with r hr
      have := hr.1
      rw [integral_div, h r hr]
      field_simp
    have h3 := tendsto_nhds_unique (h1.congr' h2.symm) tendsto_const_nhds
    rw [integral_const, smul_eq_mul, mul_one, eq_div_iff hω.ne', pow_two] at h3
    exact (mul_left_cancel₀ hV.ne' h3).symm
  refine ⟨hVω, fun x => le_antisymm ?_ ?_⟩
  · refine (measureReal_mono ball_subset_closedBall).trans ?_
    simpa using hle x one_pos
  -- almost every ball has the largest volume
  have hae {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
      ∀ᵐ y ∂(vol n M), (vol n M).real (closedBall y r) = omega n * r ^ n := by
    have h1 : ∫ y, (omega n * r ^ n - (vol n M).real (closedBall y r)) ∂(vol n M) = 0 := by
      rw [integral_sub (integrable_const _) (hint hr.1), integral_const, h r hr, hVω, smul_eq_mul]
      ring
    have h2 := (integral_eq_zero_iff_of_nonneg (fun y => sub_nonneg.2 (hle y hr.1))
      ((integrable_const _).sub (hint hr.1))).1 h1
    filter_upwards [h2] with y hy
    exact (sub_eq_zero.1 hy).symm
  have hpos {δ : ℝ} (hδ : 0 < δ) : vol n M (ball x δ) ≠ 0 := by
    intro h0
    have h1 := ((hM.hasDensityAt x).eventually_const_lt (zero_lt_one (α := ℝ))).and
      (Ioo_mem_nhdsGT hδ)
    obtain ⟨r, h2, h3⟩ := h1.exists
    have h4 : (vol n M).real (closedBall x r) = 0 := by
      rw [measureReal_def, measure_mono_null (closedBall_subset_ball h3.2) h0, ENNReal.toReal_zero]
    rw [h4, zero_div] at h2
    exact lt_irrefl _ h2
  have hge {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
      omega n * (1 - δ) ^ n ≤ (vol n M).real (ball x 1) := by
    have h1 : 1 - δ ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ ball x δ, (vol n M).real (closedBall y (1 - δ)) =
        omega n * (1 - δ) ^ n := by
      by_contra! h2
      exact hpos hδ.1 (measure_mono_null (fun y hy => h2 y hy) (hae h1))
    rw [← hy']
    refine measureReal_mono fun z hz => ?_
    rw [mem_ball] at hy ⊢
    rw [mem_closedBall] at hz
    linarith [dist_triangle z y x]
  have h1 : Tendsto (fun δ : ℝ => omega n * (1 - δ) ^ n) (𝓝[>] 0) (𝓝 (omega n * (1 - 0) ^ n)) :=
    (by fun_prop : Continuous fun δ : ℝ => omega n * (1 - δ) ^ n).continuousWithinAt
  rw [sub_zero, one_pow, mul_one] at h1
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with δ hδ
  exact hge hδ

/-- The mean volume of the balls of radius `r` of a closed manifold of dimension `n ≥ 2` with
`Ric ≥ 0` is not `V rⁿ` for all `r ≤ 1`. -/
theorem not_forall_integral_vol_closedBall (hn : 2 ≤ n) (hM : IsClosedRicciNonneg n M) :
    ¬ ∀ r ∈ Ioc (0 : ℝ) 1, ∫ x, (vol n M).real (closedBall x r) ∂(vol n M) =
      (vol n M).real univ ^ 2 * r ^ n := by
  intro h
  have : CompactSpace M := hM.1
  have : ConnectedSpace M := hM.2.1
  obtain ⟨h1, h2⟩ := volume_of_mean (by omega) hM h
  have h3 (p : M) : (vol n M).real (ball p 1) = omega n * 1 ^ n := by
    rw [h2, one_pow, mul_one]
  have h4 : HasIntermediatePoints M := by
    obtain ⟨-, -, _, _, _, _, _, -⟩ := hM
    exact IsRiemannianManifold.hasIntermediatePoints (𝓡 n) M
  refine vol_univ_ne_of_isEuclideanBall hn h4 one_pos
    (fun p => hM.isEuclideanBall p one_pos (h3 p)) h3 ?_
  rw [h1, one_pow, mul_one]

/-- The measure of `[0, r]` for the law of the distance of two independent points. -/
private theorem prod_dist_le (hM : IsClosedRicciNonneg n M) (r : ℝ) :
    (((vol n M univ)⁻¹ • vol n M).prod ((vol n M univ)⁻¹ • vol n M)).real
      {z | dist z.1 z.2 ≤ r} =
        (∫ x, (vol n M).real (closedBall x r) ∂(vol n M)) / (vol n M).real univ ^ 2 := by
  have := hM.isFiniteMeasure_vol
  have hcomp : CompactSpace M := hM.1
  have h1 : MeasurableSet {z : M × M | dist z.1 z.2 ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  have h2 (x : M) : Prod.mk x ⁻¹' {z : M × M | dist z.1 z.2 ≤ r} = closedBall x r := by
    ext y
    simp [dist_comm]
  have h3 : (vol n M).prod (vol n M) {z | dist z.1 z.2 ≤ r} =
      ∫⁻ x, vol n M (closedBall x r) ∂(vol n M) := by
    rw [Measure.prod_apply h1]
    simp only [h2]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, measureReal_def, smul_apply,
    smul_apply, h3, smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => measureReal_nonneg)]
  · have h4 (x : M) : ENNReal.ofReal ((vol n M).real (closedBall x r)) =
        vol n M (closedBall x r) := ofReal_measureReal (measure_ne_top _ _)
    simp only [h4]
    rw [← measureReal_def]
    field_simp
  · have h4 := measurable_measure_prodMk_left (ν := vol n M) h1
    simp only [h2] at h4
    exact h4.ennreal_toReal.aestronglyMeasurable

/-- **For `n ≥ 2` the distance of two independent points of a closed manifold with `Ric ≥ 0` does
not have the law `n r^(n-1) dr` on `[0, 1]`.** -/
theorem map_dist_ne (hn : 2 ≤ n) (hM : IsClosedRicciNonneg n M) :
    (((vol n M univ)⁻¹ • vol n M).prod ((vol n M univ)⁻¹ • vol n M)).map (fun z => dist z.1 z.2) ≠
      (volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun r => ENNReal.ofReal (n * r ^ (n - 1)) := by
  intro h
  have hcomp : CompactSpace M := hM.1
  refine not_forall_integral_vol_closedBall hn hM fun r hr => ?_
  have hV := hM.vol_real_univ_pos
  have h1 := congrArg (fun ν : Measure ℝ => ν.real (Iic r)) h
  have h2 : (fun z : M × M => dist z.1 z.2) ⁻¹' Iic r = {z | dist z.1 z.2 ≤ r} := rfl
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic, h2, prod_dist_le hM,
    div_eq_iff (by positivity), mul_comm] at h1
  rw [h1]
  congr 1
  rw [measureReal_def, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic, min_eq_right hr.2,
    ← ofReal_integral_eq_lintegral_ofReal, ENNReal.toReal_ofReal,
    ← intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_const_mul, integral_pow]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    push_cast
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    simp
  · exact setIntegral_nonneg measurableSet_Ioc fun s hs => by have := hs.1; positivity
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have := hs.1
    positivity

/-- **The law of the three distances of a closed 3-manifold with `Ric ≥ 0` is not `distLaw`**, the
law of the distances under `P`. -/
theorem map_lawOf_ne_distLaw (hM : IsClosedRicciNonneg 3 M) :
    (lawOf (vol 3 M)).map (fun q => (q.1, q.2.1, q.2.2.1)) ≠ distLaw := by
  intro h
  have hcomp : CompactSpace M := hM.1
  have := hM.isFiniteMeasure_vol
  have hV : NeZero (vol 3 M) := ⟨fun h2 => hM.vol_real_univ_pos.ne' (by simp [h2])⟩
  -- the law of the first distance
  have h2 : distLaw.map Prod.fst = radial := by
    have h3 : (Prod.fst : ℝ × ℝ × ℝ → ℝ) = Prod.fst ∘ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) := rfl
    rw [h3, ← Measure.map_map (by fun_prop) (by fun_prop), map_distLaw]
    change (radial.prod radial).map Prod.fst = radial
    rw [Measure.map_fst_prod]
    simp
  have h4 : (lawOf (vol 3 M)).map Prod.fst = radial := by
    rw [← h2, ← h, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  refine map_dist_ne (by norm_num) hM ?_
  rw [← map_fst_lawOf, h4, radial]
  norm_num

/-- **`P` is not the law of a closed 3-manifold with `Ric ≥ 0`.** The volume of `M` is not
prescribed. -/
theorem lawOf_ne_law (hM : IsClosedRicciNonneg 3 M) : lawOf (vol 3 M) ≠ law := fun h =>
  map_lawOf_ne_distLaw hM (by rw [h, map_law_dist])

end ThreePoints
