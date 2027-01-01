import LeanHidden.Geodesics
import Geomlib.Analysis.RiccatiUpper
import Geomlib.Manifold.Riemannian.GeodesicReverse
import Geomlib.Manifold.Riemannian.HyperbolicSegment
import Geomlib.Manifold.Riemannian.Preimages
import Geomlib.MeasureTheory.SphereCap
import Mathlib.Probability.CDF
import LeanHidden.RicciFlat.CapNumbers
import LeanHidden.RicciFlat.Gradient

/-!
# Section 6.7: the case `|Rm| ≤ 0.7`

Context: pure mathematics (spectral geometry). Section 6 of the paper "One limit for the hidden
dimensions": closed Ricci-flat 7-manifolds with the volume of the unit ball and `|Rm| ≤ 0.7`. The
sectional curvature is at most `0.7/√6`, so the exponential map has no critical point in the ball of
radius `5.8`.

* `le_jacobianAt`: a lower bound for the Jacobian in the ball of radius `1.24`.
* `exists_short_loop`: **step 1**, a geodesic loop of length at most `2 ρ₁` at every point.
* `capAreaOf_le`: **step 2**, a cap is missing in the distance spheres.
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure
open scoped ENNReal NNReal Topology Manifold ContDiff RealInnerProductSpace

noncomputable section

universe w

namespace RicciFlat

/-! ### Numbers -/

/-- The integral of the weight `1 - |w|²/b²` over the ball of radius `b` of `ℝ⁷`. -/
theorem lintegral_ball_weight {b : ℝ} (hb : 0 < b) :
    ∫⁻ w in ball (0 : EuclideanSpace ℝ (Fin 7)) b, ENNReal.ofReal (1 - ‖w‖ ^ 2 / b ^ 2) =
      ENNReal.ofReal (2 / 9 * omega 7 * b ^ 7) := by
  have h1 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 7)))
    ((Iio b).indicator fun r => 1 - r ^ 2 / b ^ 2)
  have h2 : ∀ w : EuclideanSpace ℝ (Fin 7), (Iio b).indicator (fun r => 1 - r ^ 2 / b ^ 2) ‖w‖ =
      (ball (0 : EuclideanSpace ℝ (Fin 7)) b).indicator (fun w => 1 - ‖w‖ ^ 2 / b ^ 2) w :=
    fun w => by simp [indicator]
  have h3 : ∫ y in Ioi (0 : ℝ), y ^ (7 - 1) • (Iio b).indicator (fun r => 1 - r ^ 2 / b ^ 2) y =
      2 / 63 * b ^ 7 := by
    have h4 : ∀ y : ℝ, y ^ (7 - 1) • (Iio b).indicator (fun r => 1 - r ^ 2 / b ^ 2) y =
        (Iio b).indicator (fun y => y ^ 6 - (b ^ 2)⁻¹ * y ^ 8) y := fun y => by
      by_cases h : y ∈ Iio b
      · rw [indicator_of_mem h, indicator_of_mem h, smul_eq_mul]
        ring
      · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]
    simp only [h4]
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y : ℝ => y ^ 6).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun y : ℝ => (b ^ 2)⁻¹ * y ^ 8).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    field_simp
    ring
  simp only [h2, finrank_euclideanSpace_fin, h3] at h1
  rw [integral_indicator measurableSet_ball] at h1
  rw [← ofReal_integral_eq_lintegral_ofReal, h1]
  · congr 1
    rw [nsmul_eq_mul, smul_eq_mul, omega]
    push_cast
    ring
  · exact ((by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin 7) =>
      1 - ‖w‖ ^ 2 / b ^ 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 b)).mono_set
        ball_subset_closedBall
  · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    have h4 := mem_ball_zero_iff.1 hw
    simp only [Pi.zero_apply, sub_nonneg]
    rw [div_le_one (by positivity)]
    gcongr

/-- The radius without conjugate points. -/
theorem lt_pi_div_root : 5.8 < Real.pi / √(0.7 / √6) := by
  obtain ⟨h1, h2⟩ := root_mem
  have h3 := Real.pi_gt_d2
  have h4 : (0 : ℝ) < √(0.7 / √6) := by positivity
  rw [lt_div_iff₀ h4]
  have h5 : (upRoot : ℝ) = 0.534578155 := by
    rw [upRoot]
    norm_num
  rw [h5] at h2
  nlinarith

/-- The integral of the weight over a ball of radius `b > b₀` is larger than `ω`. -/
theorem one_lt_of_ballRadius_lt {b : ℝ} (hb : ballRadius < b) :
    1 < (1 - 0.1107 ^ 2 * 1.24 ^ 4 / 20) * (2 / 9 * b ^ 7) := by
  have h0 : 0 < jacobianBound := Real.exp_pos _
  have h1 : ballRadius ^ 7 < b ^ 7 := by
    have := ballRadius_mem.1
    gcongr
  have h2 : jacobianBound < 1 - 0.1107 ^ 2 * 1.24 ^ 4 / 20 :=
    jacobianBound_mem.2.trans (by norm_num)
  calc (1 : ℝ) = jacobianBound * (2 / 9 * ballRadius ^ 7) := by
        rw [ballRadius_pow]
        field_simp
    _ < (1 - 0.1107 ^ 2 * 1.24 ^ 4 / 20) * (2 / 9 * b ^ 7) := by
        have := ballRadius_mem.1
        have h3 : 0 < ballRadius := lt_trans (by norm_num) this
        gcongr

section manifold

variable {M : Type w} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 7)) M]
  [IsManifold (𝓡 7) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 7) x]
  [IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
    fun x : M => TangentSpace (𝓡 7) x]

/-- Lemma 6.8 (c) for `|Rm| ≤ 0.7`. -/
theorem sectionalBound_of_le (hRic : RicciFlat (𝓡 7) M)
    (hK : ∀ x : M, riemannNorm (𝓡 7) x ≤ 0.7) : SectionalBound 7 M (0.7 / √6) := fun x u v => by
  refine (abs_riemannAt_le hRic u v).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · have := hK x
    gcongr
  · rw [sub_nonneg, ← mul_pow]
    exact sq_le_sq' (by linarith [neg_le_of_abs_le (abs_real_inner_le_norm u v)])
      (real_inner_le_norm u v)

variable [IsRiemannianManifold (𝓡 7) M] [CompleteSpace M] [ConnectedSpace M] {p : M}
  {e : TangentSpace (𝓡 7) p → M}

/-- `Λ = 0.7/√6` is positive. -/
theorem root_pos : 0 < 0.7 / √6 := by positivity

/-- No critical points in the ball of radius `5.8`. -/
theorem isGaussMap_of_le (hRic : RicciFlat (𝓡 7) M)
    (hK : ∀ x : M, riemannNorm (𝓡 7) x ≤ 0.7) (he : IsExpAt (𝓡 7) p e) :
    IsGaussMap 7 e (Real.pi / √(0.7 / √6)) :=
  (sectionalBound_of_le hRic hK).isGaussMap root_pos he

/-- **A lower bound for the Jacobian** in the ball of radius `1.24`. -/
theorem le_jacobianAt (hRic : RicciFlat (𝓡 7) M)
    (hK : ∀ x : M, riemannNorm (𝓡 7) x ≤ 0.7) (he : IsExpAt (𝓡 7) p e) (hR : HasRiccati e)
    {w : TangentSpace (𝓡 7) p} (h0 : w ≠ 0) (hw : ‖w‖ ≤ 1.24) :
    1 - 0.1107 ^ 2 * 1.24 ^ 4 / 20 ≤ jacobianAt (𝓡 7) e w := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 h0
  set v : TangentSpace (𝓡 7) p := ‖w‖⁻¹ • w with hv
  have hv1 : ‖v‖ = 1 := by
    rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
  have hwv : ‖w‖ • v = w := by rw [hv, smul_smul, mul_inv_cancel₀ hw0.ne', one_smul]
  obtain ⟨P, S, h⟩ := hR v hv1 1.25 (by norm_num) fun t ht =>
    jacobianAt_pos_of_injective ((isGaussMap_of_le hRic hK he).injective _ (by
      rw [norm_smul, hv1, mul_one, Real.norm_of_nonneg ht.1.le]
      exact (ht.2.trans (by norm_num)).trans lt_pi_div_root))
  let Q : ℝ → Matrix (Fin 7) (Fin 7) ℝ := fun t => Matrix.of fun i j =>
    jacobiAt (𝓡 7) (e (t • v)) (velocity (𝓡 7) (fun t : ℝ => e (t • v)) t) (P i t) (P j t)
  have hr : ‖w‖ ∈ Ioo (0 : ℝ) 1.25 := ⟨hw0, hw.trans_lt (by norm_num)⟩
  have hQ0 : ∀ t ∈ Ioo (0 : ℝ) 1.25, (Q t).trace = 0 := fun t ht =>
    (h.sum_jacobiAt (Ioo_subset_Ico_self ht)).trans (hRic _ _ _)
  have hQ : ∀ t ∈ Ioo (0 : ℝ) 1.25, ∑ i, ∑ j, Q t i j ^ 2 ≤ √0.098 ^ 2 := fun t ht => by
    have h1 := bilinNormSq_jacobiAt (velocity (𝓡 7) (fun t : ℝ => e (t • v)) t)
      (h.basis (Ioo_subset_Ico_self ht))
    simp only [h.basis_apply] at h1
    have h2 := bilinNormSq_jacobiAt_le hRic (v := velocity (𝓡 7) (fun t : ℝ => e (t • v)) t)
      ((he.norm_velocity v t).trans hv1)
    rw [h1] at h2
    refine h2.trans ?_
    rw [Real.sq_sqrt (by norm_num)]
    have h3 := hK (e (t • v))
    have h4 : 0 ≤ riemannNorm (𝓡 7) (e (t • v)) := Real.sqrt_nonneg _
    nlinarith
  have hq : √0.098 ≤ (0.31305 : ℝ) := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have key := neg_integral_trace_le_of_riccati (Q := Q) (c := 0.1107) h.isSymm h.hasDerivAt
    h.tendsto hQ0 (Real.sqrt_nonneg _) hQ (by norm_num) hr (by
      have h1 : (0.1107 * ‖w‖) ^ 2 ≤ (0.1107 * 1.24) ^ 2 := by gcongr
      norm_num at h1 hq ⊢
      linarith)
  have hJ := h.jacobian ‖w‖ hr
  rw [hwv] at hJ
  rw [hJ]
  have h5 : ‖w‖ ^ 4 ≤ 1.24 ^ 4 := by gcongr
  have h6 := Real.add_one_le_exp (∫ u in (0 : ℝ)..‖w‖, (S u).trace)
  norm_num at h5 key ⊢
  linarith

/-- The image of a segment between two points of the ball of radius `b ≤ 1.24` whose distance is
less than `√2 b` is a curve with speed at most `2 ρ(b)`. -/
theorem norm_velocity_segment_le (hRic : RicciFlat (𝓡 7) M)
    (hK : ∀ x : M, riemannNorm (𝓡 7) x ≤ 0.7) (he : IsExpAt (𝓡 7) p e)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1.24) {u₁ u₂ : TangentSpace (𝓡 7) p} (h1 : ‖u₁‖ ≤ b)
    (h2 : ‖u₂‖ ≤ b) (h12 : ‖u₂ - u₁‖ ^ 2 ≤ 2 * b ^ 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖velocity (𝓡 7) (fun t : ℝ => e (u₁ + t • (u₂ - u₁))) t‖ ≤ 2 * loopRadius b := by
  have hd : HasDerivAt (fun t : ℝ => u₁ + t • (u₂ - u₁)) (u₂ - u₁) t := by
    simpa using ((hasDerivAt_id t).smul_const (u₂ - u₁)).const_add u₁
  have h3 : u₁ + t • (u₂ - u₁) ∈ closedBall (0 : TangentSpace (𝓡 7) p) b :=
    (convex_closedBall (0 : TangentSpace (𝓡 7) p) b).add_smul_sub_mem
      (mem_closedBall_zero_iff.2 h1) (mem_closedBall_zero_iff.2 h2) ht
  have h4 := (sectionalBound_of_le hRic hK).norm_mfderiv_le root_pos he
    (r := b) hb (lt_pi_div_root.trans' (hb'.trans_lt (by norm_num)))
    (mem_closedBall_zero_iff.1 h3) (u₂ - u₁)
  rw [velocity_comp (he.contMDiff.mdifferentiableAt (by simp)) hd]
  have h5 : ‖u₂ - u₁‖ ≤ √2 * b := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rwa [mul_pow, Real.sq_sqrt zero_le_two]
  have hk : 0 < √(0.7 / √6) := Real.sqrt_pos.2 root_pos
  have h6 : 0 ≤ Real.sinh (√(0.7 / √6) * b) / (√(0.7 / √6) * b) :=
    div_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (by positivity)
  refine h4.trans ((mul_le_mul_of_nonneg_left h5 h6).trans ?_)
  have h7 : Real.sinh (√(0.7 / √6) * b) / (√(0.7 / √6) * b) * (√2 * b) =
      2 * (Real.sinh (√(0.7 / √6) * b) / (√(0.7 / √6) * √2)) := by
    have h8 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp
    linear_combination h8
  rw [h7, loopRadius]

variable [MeasurableSpace M] [BorelSpace M]

/-- The integral with the Jacobian over a ball of radius `b > b₀` is larger than the volume. -/
theorem vol_lt_lintegral (hRic : RicciFlat (𝓡 7) M)
    (hV : (vol 7 M).real univ = omega 7) (hK : ∀ x : M, riemannNorm (𝓡 7) x ≤ 0.7)
    (he : IsExpAt (𝓡 7) p e) (hR : HasRiccati e)
    (ι : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) p) {b : ℝ} (hb : ballRadius < b)
    (hb' : b ≤ 1.24) :
    vol 7 M univ < ∫⁻ w in ball (0 : EuclideanSpace ℝ (Fin 7)) b,
      ENNReal.ofReal (jacobianAt (𝓡 7) e (ι w)) * ENNReal.ofReal (1 - ‖w‖ ^ 2 / b ^ 2) := by
  have hω := omega_pos 7
  have hb0 : 0 < b := lt_trans (by norm_num) (ballRadius_mem.1.trans hb)
  have h1 : vol 7 M univ = ENNReal.ofReal (omega 7) := by
    rw [← hV, Measure.real, ENNReal.ofReal_toReal]
    intro h2
    rw [Measure.real, h2, ENNReal.toReal_top] at hV
    exact hω.ne hV
  have h2 : ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin 7))), w ≠ 0 := by
    rw [ae_iff]
    simp
  have h3 : ENNReal.ofReal (1 - 0.1107 ^ 2 * 1.24 ^ 4 / 20) *
      ENNReal.ofReal (2 / 9 * omega 7 * b ^ 7) ≤
        ∫⁻ w in ball (0 : EuclideanSpace ℝ (Fin 7)) b,
          ENNReal.ofReal (jacobianAt (𝓡 7) e (ι w)) * ENNReal.ofReal (1 - ‖w‖ ^ 2 / b ^ 2) := by
    rw [← lintegral_ball_weight hb0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae h2] with w hw hw0
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_jacobianAt hRic hK he hR ?_ ?_)) _
    · exact fun h => hw0 (ι.injective (h.trans (map_zero ι).symm))
    · rw [ι.norm_map]
      exact (mem_ball_zero_iff.1 hw).le.trans hb'
  refine lt_of_lt_of_le ?_ h3
  rw [h1, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_lt_ofReal_iff_of_nonneg hω.le]
  calc omega 7 = 1 * omega 7 := (one_mul _).symm
    _ < (1 - 0.1107 ^ 2 * 1.24 ^ 4 / 20) * (2 / 9 * b ^ 7) * omega 7 :=
      mul_lt_mul_of_pos_right (one_lt_of_ballRadius_lt hb) hω
    _ = _ := by ring

/-- An isometry of the Euclidean space with a tangent space. -/
theorem exists_isometry (p : M) :
    Nonempty (EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) p) :=
  ⟨(stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 7))).equiv
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 7) p)) (Equiv.refl _)⟩

/-- **Section 6.7, step 1**, for a radius `b > b₀`: a geodesic loop of length at most `2 ρ(b)`. -/
theorem exists_short_loop_of_lt (hRic : RicciFlat (𝓡 7) M) (hV : (vol 7 M).real univ = omega 7)
    (hK : ∀ x : M, riemannNorm (𝓡 7) x ≤ 0.7) (he : IsExpAt (𝓡 7) p e) {b : ℝ}
    (hb : ballRadius < b) (hb' : b ≤ 1.24) :
    ∃ z ≠ 0, e z = p ∧ ‖z‖ ≤ 2 * loopRadius b := by
  obtain ⟨ι⟩ := exists_isometry p
  have hR := he.hasRiccati
  have hG := isGaussMap_of_le hRic hK he
  have hb0 : 0 < b := lt_trans (by norm_num) (ballRadius_mem.1.trans hb)
  -- the exponential maps at the other points, and the geodesics in the opposite direction
  choose E hE using fun x : M => geodesicPolarCoordinates 7 M x
  choose ρ hρi hρ using fun x : M => he.exists_reverse (hE x).1
  obtain ⟨x, w₁, w₂, hne, h1, h2, h3, h4, h5⟩ := hG.exists_norm_sub_lt ι (b := b) hb0
    (lt_pi_div_root.trans' (hb'.trans_lt (by norm_num))).le ρ (fun w => (hρ _ w rfl).1)
    (vol_lt_lintegral hRic hV hK he hR ι hb hb')
  have h6 : ρ x w₁ ≠ ρ x w₂ := fun h => hne (hρi x h1 h2 h)
  obtain ⟨h7, h8⟩ := hρ x w₁ h1
  obtain ⟨h9, h10⟩ := hρ x w₂ h2
  obtain ⟨z, hz0, hz1, hz2⟩ := (isGaussMap_of_le hRic hK (hE x).1).exists_ne_zero_of_eq hG
    he.norm_velocity h6 (h8.trans h10.symm) (he.map_zero.trans h8.symm)
    (b := b) (L := 2 * loopRadius b) (h7.trans_le h3.le) (h9.trans_le h4.le)
    (fun t ht => norm_velocity_segment_le hRic hK (hE x).1 hb0 hb' (h7.trans_le h3.le)
      (h9.trans_le h4.le) h5.le ht)
    (lt_pi_div_root.trans' (by
      have := (loopRadius_mono hb').trans_lt number_shortRadius
      rw [shortRadius] at this
      linarith))
  exact ⟨z, hz0, hz1.trans h8, hz2⟩

/-- **Section 6.7, step 1**: a geodesic loop of length at most `2 ρ₁`, `ρ₁ = 0.942447…` -/
theorem exists_short_loop (hRic : RicciFlat (𝓡 7) M) (hV : (vol 7 M).real univ = omega 7)
    (hK : ∀ x : M, riemannNorm (𝓡 7) x ≤ 0.7) (he : IsExpAt (𝓡 7) p e) :
    ∃ z ≠ 0, e z = p ∧ ‖z‖ ≤ 2 * rhoOne := by
  -- the shortest vector over `p` outside the domain of the segments
  set S : Set (TangentSpace (𝓡 7) p) :=
    closedBall 0 (2 * loopRadius 1.24) ∩ ((segmentDomain e)ᶜ ∩ e ⁻¹' {p}) with hS
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_right
    (he.isOpen_segmentDomain.isClosed_compl.inter
      (isClosed_singleton.preimage he.contMDiff.continuous))
  have hmem : ∀ b, ballRadius < b → b ≤ 1.24 → ∃ z ∈ S, ‖z‖ ≤ 2 * loopRadius b := by
    intro b h1 h2
    obtain ⟨z, hz0, hz1, hz2⟩ := exists_short_loop_of_lt hRic hV hK he h1 h2
    refine ⟨z, ⟨mem_closedBall_zero_iff.2 (hz2.trans (by gcongr; exact loopRadius_mono h2)),
      fun h => hz0 ?_, hz1⟩, hz2⟩
    have h3 := he.dist_eq h
    rw [hz1, dist_self] at h3
    exact norm_eq_zero.1 h3.symm
  obtain ⟨z₀, hz₀, -⟩ := hmem 1.24 (ballRadius_mem.2.trans (by norm_num)) le_rfl
  obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn ⟨z₀, hz₀⟩ continuous_norm.continuousOn
  refine ⟨z, ?_, hz.2.2, ?_⟩
  · rintro rfl
    exact hz.2.1 (zero_mem_segmentDomain he.map_zero)
  · have h1 : Tendsto (fun b => 2 * loopRadius b) (𝓝[>] ballRadius) (𝓝 (2 * rhoOne)) := by
      have h2 : Continuous fun b => 2 * loopRadius b := by
        unfold loopRadius
        fun_prop
      exact (h2.tendsto _).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioc_mem_nhdsGT (ballRadius_mem.2.trans (by norm_num : (1.239996 : ℝ) < 1.24))]
      with b hb
    obtain ⟨y, hy, h3⟩ := hmem b hb.1 hb.2
    exact (hmin hy).trans h3

/-- The measure of a cap, for the exponential map: if the rays with direction in a cap leave the
domain inside the cut locus before the time `s`, then the profile at `s` is at most the measure of
the rest of the sphere. -/
theorem rayMean_one_le_of_cap (hRic : RicciFlat (𝓡 7) M) (he : IsExpAt (𝓡 7) p e)
    (hc : HasCutLocus e) (hR : HasRiccati e)
    (ι : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) p) {a : EuclideanSpace ℝ (Fin 7)}
    (ha : ‖a‖ = 1) {c s : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (hs : 0 < s)
    (h : ∀ v : EuclideanSpace ℝ (Fin 7), ‖v‖ = 1 → c < ⟪v, a⟫ → s • ι v ∉ segmentDomain e) :
    rayMean e ι (fun _ => 1) s ≤ 1 - (1 / 2 - 15 / 16 * (c - 2 * c ^ 3 / 3 + c ^ 5 / 5)) := by
  set A : Set (sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :=
    {v | c < ⟪(v : EuclideanSpace ℝ (Fin 7)), a⟫} with hA
  have hAm : MeasurableSet A := (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hRic' := ricciNonneg_of_ricciFlat hRic
  have hS : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 7))).toSphere.real univ := by
    rw [toSphere_real_univ]
    exact mul_pos (by norm_num) (omega_pos 7)
  have h2 : ∫ v : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      (segmentDomain e).indicator (fun w => 1 * jacobianAt (𝓡 7) e w) (s • ι v)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 7))).toSphere ≤
      ∫ v, Aᶜ.indicator (fun _ => 1) v
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 7))).toSphere := by
    refine integral_mono (hc.integrable_indicator_sphere ι he hR hRic' continuous_const
      (f := fun _ => 1) hs (C := 1) (by simp)) ((integrable_const _).indicator hAm.compl)
        fun v => ?_
    beta_reduce
    by_cases hv : v ∈ A
    · rw [indicator_of_notMem (h v (mem_sphere_zero_iff_norm.1 v.2) hv),
        indicator_of_notMem (notMem_compl_iff.2 hv)]
    · rw [indicator_of_mem (mem_compl hv)]
      simpa only [one_mul] using hc.indicator_jacobianAt_le_one he hR hRic'
        ((ι.norm_map v).trans (mem_sphere_zero_iff_norm.1 v.2)) hs
  rw [integral_indicator hAm.compl, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_compl hAm, hA, toSphere_cap_seven ha h0 h1] at h2
  rw [rayMean, average_eq, smul_eq_mul, inv_mul_le_iff₀ hS]
  refine h2.trans (le_of_eq ?_)
  ring

end manifold

/-- Two forms of the profile of the distance to a point. The law `ν` gives the function that is
continuous from the right, so it is the smaller one. -/
theorem HasRadialLaw.real_Ioi_le {X : Type*} [MetricSpace X] [MeasurableSpace X] {n : ℕ}
    (hn : 0 < n) {μ : Measure X} {p : X} {ν : Measure ℝ} {θ : ℝ → ℝ} (hν : HasRadialLaw n μ p ν)
    (hθ : HasRadialProfile n μ p θ) {s : ℝ} (hs : 0 < s) : ν.real (Ioi s) ≤ θ s := by
  have := hν.isProbabilityMeasure
  have hω := omega_pos n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : ∀ {f : ℝ → ℝ}, AntitoneOn f (Ioi 0) →
      AEMeasurable (fun r => ENNReal.ofReal (n * omega n * r ^ (n - 1) * f r))
        (volume.restrict (Ioi 0)) := fun hf =>
    ((by fun_prop : Measurable fun r : ℝ => n * omega n * r ^ (n - 1)).aemeasurable.mul
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hf)).ennreal_ofReal
  have h1 := (withDensity_eq_iff_of_sigmaFinite (hm hν.hasRadialProfile.antitone)
    (hm hθ.antitone)).1 (hν.hasRadialProfile.map_dist.symm.trans hθ.map_dist)
  by_contra! hlt
  have h2 : ∀ r, ν.real (Ioi r) = 1 - ProbabilityTheory.cdf ν r := fun r => by
    rw [ProbabilityTheory.cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have h3 : ∀ᶠ r in 𝓝[≥] s, θ s < ν.real (Ioi r) := by
    have h4 := (ProbabilityTheory.cdf ν).right_continuous s
    have h5 : ContinuousWithinAt (fun r => ν.real (Ioi r)) (Ici s) s := by
      simp only [h2]
      exact continuousWithinAt_const.sub h4
    exact h5.eventually (lt_mem_nhds hlt)
  obtain ⟨u, hu, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (nhdsWithin_mono s Ioi_subset_Ici_self h3)
  have h5 : (volume.restrict (Ioi (0 : ℝ))) (Ioo s u) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hs.le)), Real.volume_Ioo]
    simpa using hu
  obtain ⟨r, hr, h6⟩ := (frequently_ae_mem_iff.2 h5).and_eventually h1 |>.exists
  have hr0 : 0 < r := hs.trans hr.1
  have h7 : 0 < n * omega n * r ^ (n - 1) := by positivity
  have h8 := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg h7.le measureReal_nonneg)
    (mul_nonneg h7.le (hθ.nonneg r hr0))).1 h6
  have h9 : θ s < ν.real (Ioi r) := h4 hr
  rw [mul_left_cancel₀ h7.ne' h8] at h9
  exact h9.not_ge (hθ.antitone hs hr0 hr.1.le)

section manifold

variable {M : Type w} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 7)) M]
  [IsManifold (𝓡 7) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 7) x]
  [IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
    fun x : M => TangentSpace (𝓡 7) x] [IsRiemannianManifold (𝓡 7) M] [CompleteSpace M]
  [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Section 6.7, step 2**: a cap is missing, `ν_p([0, s]) ≥ cap(s)` for `ρ₁ ≤ s ≤ 1`. -/
theorem capAreaOf_le (hRic : RicciFlat (𝓡 7) M) (hV : (vol 7 M).real univ = omega 7)
    (hK : ∀ x : M, riemannNorm (𝓡 7) x ≤ 0.7) {p : M} {ν : Measure ℝ}
    (hν : HasRadialLaw 7 (vol 7 M) p ν) {s : ℝ} (hs : s ∈ Icc rhoOne 1) :
    capAreaOf rhoOne s ≤ ν.real (Iic s) := by
  have := hν.isProbabilityMeasure
  obtain ⟨e, he, -⟩ := geodesicPolarCoordinates 7 M p
  have hc := he.hasCutLocus
  have hR := he.hasRiccati
  obtain ⟨ι⟩ := exists_isometry p
  obtain ⟨z, hz0, hz1, hz2⟩ := exists_short_loop hRic hV hK he
  have hr : (0 : ℝ) < rhoOne := lt_trans (by norm_num) rhoOne_mem.1
  have hs0 : 0 < s := hr.trans_le hs.1
  have hk : 0 < √(0.7 / √6) := Real.sqrt_pos.2 root_pos
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have ht : 0 < Real.tanh (√(0.7 / √6) * s) := tanh_pos (mul_pos hk hs0)
  have h1 : rayMean e ι (fun _ => 1) s ≤ 1 - capAreaOf rhoOne s := by
    refine rayMean_one_le_of_cap hRic he hc hR ι (a := ι.symm (‖z‖⁻¹ • z)) ?_ ?_ ?_ hs0 ?_
    · rw [LinearIsometryEquiv.norm_map, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · exact div_nonneg (tanh_pos (mul_pos hk hr)).le ht.le
    · rw [div_le_one ht]
      exact tanh_le_tanh (mul_le_mul_of_nonneg_left hs.1 hk.le)
    · intro v hv hv2 hd
      have h2 : ⟪v, ι.symm (‖z‖⁻¹ • z)⟫ = inner ℝ z (ι v) / ‖z‖ := by
        rw [← ι.inner_map_map, ι.apply_symm_apply, real_inner_smul_right, real_inner_comm]
        ring
      have h3 := (sectionalBound_of_le hRic hK).dist_lt root_pos he hz0 hz1
        (hz2.trans_lt (lt_pi_div_root.trans' (by linarith [rhoOne_mem.2])))
        ((ι.norm_map v).trans hv) hs0 (hs.2.trans_lt (lt_pi_div_root.trans' (by norm_num)))
        (lt_of_le_of_lt (div_le_div_of_nonneg_right (tanh_le_tanh
          (mul_le_mul_of_nonneg_left (by linarith) hk.le)) ht.le) (h2 ▸ hv2))
      rw [he.dist_eq hd, norm_smul, ι.norm_map, hv, mul_one, Real.norm_of_nonneg hs0.le] at h3
      exact h3.false
  have h2 := hν.real_Ioi_le (by norm_num)
    (hc.hasRadialProfile ι he (by norm_num) hR (ricciNonneg_of_ricciFlat hRic)) hs0
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic] at h2
  linarith

/-- The same for `ρ₁` rounded up. -/
theorem capArea_le (hRic : RicciFlat (𝓡 7) M) (hV : (vol 7 M).real univ = omega 7)
    (hK : ∀ x : M, riemannNorm (𝓡 7) x ≤ 0.7) {p : M} {ν : Measure ℝ}
    (hν : HasRadialLaw 7 (vol 7 M) p ν) {s : ℝ} (hs : s ∈ Icc shortRadius 1) :
    capArea s ≤ ν.real (Iic s) := by
  have h1 : (0 : ℝ) < rhoOne := lt_trans (by norm_num) rhoOne_mem.1
  have h2 := rhoOne_lt_shortRadius.le
  exact (capAreaOf_mono h1.le h2 (h1.trans_le (h2.trans hs.1)) le_rfl).trans
    (capAreaOf_le hRic hV hK hν ⟨h2.trans hs.1, hs.2⟩)

end manifold

end RicciFlat
