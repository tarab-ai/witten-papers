import LeanHidden.Geodesics
import Geomlib.Manifold.Riemannian.BishopGromov
import Geomlib.Manifold.Riemannian.Einstein
import Geomlib.Manifold.Riemannian.Rescale
import LeanHidden.RicciFlat.CapIntegral
import LeanHidden.RicciFlat.Defect
import LeanHidden.RicciFlat.PropositionR
import LeanHidden.RicciFlat.Small

/-!
# Theorem 6.1 and Corollary 6.12

Context: pure mathematics (spectral geometry). Section 6 of the paper "One limit for the hidden
dimensions": every closed Ricci-flat 7-manifold has `λ₁ ≤ (1 - 6·10⁻⁸) j² (ω/V)^(2/7)` and
`V ≤ (1 - 1.9·10⁻⁷) ω D⁷`.

* `IsClosedRicciFlat.exists_rescaled`, `exists_volume_omega`: change of scale.
* `HasRadialLaw.le_outside`: `X_p ≥ (1 - r⁷) ν_p([0, r])`.
* `lt_real_Iic_of_le`: Section 6.6, the case `max |Rm| ≥ 0.7`.
* `large_curvature`: in this case `λ₁ ≤ (1 - 6.2·10⁻⁸) j²` if `X ≤ 0.01`, and
  `λ₁ ≤ (1 - 1.42·10⁻⁷) j²` if `X ≥ 0.01`.
* `formula_6_11`: Section 6.7, the case `max |Rm| ≤ 0.7`, `∫ H dν_p ≥ 8.8·10⁻⁸`.
* `corollary_6_12_small`: in this case `X_p ≥ 1.35·10⁻⁵`.
* `theorem_6_1`, `corollary_6_12`.

Nothing is quoted: the theorems on geodesic polar coordinates and of Rauch are proved in `geomlib`.
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure CovariantDerivative
open scoped ENNReal NNReal Topology Manifold ContDiff

noncomputable section

universe w

/-! ### Change of scale -/

/-- A closed Ricci-flat manifold with the distance `c * dist` is again closed and Ricci-flat. -/
theorem IsClosedRicciFlat.exists_rescaled {n : ℕ} {M : Type w} [MetricSpace M]
    (hM : IsClosedRicciFlat n M) {c : ℝ} (hc : 0 < c) :
    ∃ (M' : Type w) (_ : MetricSpace M') (e : M ≃ M'), IsClosedRicciFlat n M' ∧
      ∀ x y, dist (e x) (e y) = c * dist x y := by
  have : Fact (0 < c) := ⟨hc⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hM
  have h9 : ∀ (x : M) (u v : TangentSpace (𝓡 n) x), ricciAt (𝓡 n) (toRescaled c M x)
      (Rescaled.vector c u) (Rescaled.vector c v) = 0 * inner ℝ (Rescaled.vector c u)
        (Rescaled.vector c v) := fun x u v => by
    rw [Rescaled.ricciAt_eq, h8 x u v, zero_mul, zero_mul]
  exact ⟨Rescaled c M, inferInstance, toRescaled c M, ⟨inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h9⟩, fun _ _ => rfl⟩

namespace RicciFlat

/-- **Volume `ω` by a change of scale.** -/
theorem exists_volume_omega {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (hM : IsClosedRicciFlat 7 M) :
    ∃ (M' : Type w) (_ : MetricSpace M') (_ : MeasurableSpace M') (_ : BorelSpace M') (c : ℝ),
      0 < c ∧ IsClosedRicciFlat 7 M' ∧ (vol 7 M').real univ = omega 7 ∧
      c ^ 7 * (vol 7 M).real univ = omega 7 ∧
      firstEigenvalue (vol 7 M') = firstEigenvalue (vol 7 M) / c ^ 2 ∧
      diam (univ : Set M') ≤ c * diam (univ : Set M) := by
  have hω := omega_pos 7
  have hV : 0 < (vol 7 M).real univ := (hM.isClosedRicciNonneg le_rfl).vol_real_univ_pos
  set V := (vol 7 M).real univ with hVdef
  set c := (omega 7 / V) ^ (1 / 7 : ℝ) with hcdef
  have hc : 0 < c := by positivity
  have hcV : c ^ 7 * V = omega 7 := by
    rw [hcdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    exact div_mul_cancel₀ _ hV.ne'
  obtain ⟨M', i, e, h1, h2⟩ := IsClosedRicciFlat.exists_rescaled hM hc
  let : MeasurableSpace M' := borel M'
  have : BorelSpace M' := ⟨rfl⟩
  obtain ⟨h3, h4, -⟩ := massNumber_of_homothety (n := 7) (by norm_num) e hc h2
  refine ⟨M', i, inferInstance, inferInstance, c, hc, h1, ?_, hcV, h4, ?_⟩
  · rw [h3, ← hVdef, hcV]
  · have := hM.1
    refine diam_le_of_forall_dist_le (mul_nonneg hc.le diam_nonneg) fun x _ y _ => ?_
    have h5 := h2 (e.symm x) (e.symm y)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h5
    rw [h5]
    exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem isCompact_univ.isBounded
      (mem_univ _) (mem_univ _)) hc.le

/-! ### The volume outside the unit ball -/

/-- `X_p = ∫₀¹ 7 s⁶ ν_p([0, s]) ds ≥ (1 - r⁷) ν_p([0, r])`. -/
theorem HasRadialLaw.le_outside {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {p : X} {ν : Measure ℝ} (hν : HasRadialLaw 7 μ p ν)
    (hV : μ.real univ = omega 7) (r : ℝ) : (1 - r ^ 7) * ν.real (Iic r) ≤ outside μ p := by
  have := hν.isProbabilityMeasure
  rw [(hν.outside_eq hV).2]
  have h1 : ∫ s, (Iic r).indicator (fun _ => 1 - r ^ 7) s ∂ν = (1 - r ^ 7) * ν.real (Iic r) := by
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_comm]
  rw [← h1]
  refine integral_mono_ae ((integrable_const _).indicator measurableSet_Iic)
    (hν.integrable_max hV).2 ?_
  filter_upwards [hν.ae_pos] with s hs
  by_cases h : s ∈ Iic r
  · rw [indicator_of_mem h]
    refine le_max_of_le_left ?_
    have : s ^ 7 ≤ r ^ 7 := pow_le_pow_left₀ hs.le h 7
    linarith
  · rw [indicator_of_notMem h]
    exact le_max_right _ _

/-- `X_p = ∫₀¹ 7 s⁶ ν_p([0, s]) ds`. -/
theorem outside_eq_integral {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {p : X} {ν : Measure ℝ} (hν : HasRadialLaw 7 μ p ν)
    (hV : μ.real univ = omega 7) :
    outside μ p = ∫ s in (0 : ℝ)..1, 7 * s ^ 6 * ν.real (Iic s) := by
  have := hν.isProbabilityMeasure
  rw [(hν.outside_eq hV).2, integral_mul_real_Iic (g := fun s => 1 - s ^ 7)
    (w := fun s => 7 * s ^ 6) zero_le_one (by fun_prop)
    (fun s _ => by simpa using (hasDerivAt_pow 7 s).const_sub 1)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hν.ae_pos] with s hs
  by_cases h : s ≤ 1
  · rw [indicator_of_mem (mem_Iic.2 h), max_eq_left hs.le,
      max_eq_left (sub_nonneg.2 (pow_le_one₀ hs.le h))]
    ring
  · rw [indicator_of_notMem (by simpa using h),
      max_eq_right (sub_nonpos.2 (one_le_pow₀ (not_le.1 h).le))]

section manifold

variable {M : Type w} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 7)) M]
  [IsManifold (𝓡 7) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 7) x]
  [IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
    fun x : M => TangentSpace (𝓡 7) x]

/-- The norm of the curvature tensor is a continuous function. -/
theorem continuous_riemannNorm : Continuous fun x : M => riemannNorm (𝓡 7) x :=
  Real.continuous_sqrt.comp (ContMDiff.continuous (I := 𝓡 7) (I' := 𝓘(ℝ, ℝ)) (n := ∞)
    (contMDiffAt_tensorInner isSmoothTensor_riemannAt isSmoothTensor_riemannAt))

variable [IsRiemannianManifold (𝓡 7) M] [CompleteSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M]

/-- **Section 6.6**: at a point where `|Rm|` has a maximum `≥ 0.7`, a part of the law `ν_p` is on
`[0, r]`, if the number of Lemma 6.11 for `r` is a good one. -/
theorem lt_real_Iic_of_le (hRic : RicciFlat (𝓡 7) M)
    {p : M} (hK : 0.7 ≤ riemannNorm (𝓡 7) p)
    (hmax : ∀ x : M, riemannNorm (𝓡 7) x ≤ riemannNorm (𝓡 7) p) {ν : Measure ℝ}
    (hν : HasRadialLaw 7 (vol 7 M) p ν) {r d : ℝ} (hr : 0 < r)
    (hd : d < defectBound g₀ 5e-4 d (r * √0.7)) : d < ν.real (Iic r) := by
  have := hν.isProbabilityMeasure
  obtain ⟨e, he, -⟩ := geodesicPolarCoordinates 7 M p
  have hc := he.hasCutLocus
  have hR := he.hasRiccati
  obtain ⟨ι⟩ := exists_isometry p
  have hK0 : 0 < riemannNorm (𝓡 7) p := lt_of_lt_of_le (by norm_num) hK
  have hζ : (5e-4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h1 : d < 1 - polarMean e ι (fun _ => 1) r :=
    lt_of_defectBound_le hζ (mul_pos hr (Real.sqrt_pos.2 (by norm_num)))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hK) hr.le) hd
      (lemma_6_10_of_le hRic hK0 he hc hR hr hζ fun t ht =>
        lemma_6_9 hRic hK0 hmax he ι ht.1)
  have h2 := hν.real_Ioi_le (by norm_num)
    (hc.hasRadialProfile ι he (by norm_num) hR (ricciNonneg_of_ricciFlat hRic)) hr
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic] at h2
  rw [polarMean_eq_rayMean] at h1
  linarith

omit [IsManifold (𝓡 7) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 7) x] in
/-- **(6.4) with Lemma 6.7**: `H(0) ν_p([0, 0.795]) ≤ ∫_{[0,1]} H dν_p`. -/
theorem radH_zero_mul_le {p : M} {ν : Measure ℝ} (hν : HasRadialLaw 7 (vol 7 M) p ν) :
    radH 0 * ν.real (Iic 0.795) ≤ ∫ s in Icc 0 1, radH s ∂ν := by
  have := hν.isProbabilityMeasure
  obtain ⟨-, h4, -, h5⟩ := lemma_6_7
  have h7 : ∫ s in Icc 0 1, (Iic (0.795 : ℝ)).indicator (fun _ => radH 0) s ∂ν =
      radH 0 * ν.real (Iic 0.795) := by
    rw [setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    refine measureReal_congr ?_
    filter_upwards [hν.ae_pos] with s hs
    exact ⟨fun h => h.2, fun h => ⟨⟨hs.le, le_trans h (by norm_num)⟩, h⟩⟩
  rw [← h7]
  refine setIntegral_mono_on ((integrable_const _).indicator measurableSet_Iic).integrableOn
    (continuous_radH.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
      fun s hs => ?_
  by_cases h : s ∈ Iic (0.795 : ℝ)
  · rw [indicator_of_mem h]
    exact h4 s ⟨hs.1, le_trans h (by norm_num)⟩
  · rw [indicator_of_notMem h]
    exact h5 s hs

/-- **Section 6.6, large curvature.** Let `V = ω`, and let the maximum `K` of `|Rm|` be attained at
`p`, with `K ≥ 0.7`. Then `ν_p([0, 0.795]) ≥ 2.2·10⁻⁷`; if `X_p ≤ 0.01`, then
`λ₁ ≤ j² (1 - 6.2·10⁻⁸)`, and if `X_p ≥ 0.01`, then `λ₁ ≤ j² (1 - 1.42·10⁻⁷)`. -/
theorem large_curvature [CompactSpace M] (hRic : RicciFlat (𝓡 7) M)
    (hV : (vol 7 M).real univ = omega 7) {p : M} (hK : 0.7 ≤ riemannNorm (𝓡 7) p)
    (hmax : ∀ x : M, riemannNorm (𝓡 7) x ≤ riemannNorm (𝓡 7) p) {ν : Measure ℝ}
    (hν : HasRadialLaw 7 (vol 7 M) p ν) :
    2.2e-7 ≤ ν.real (Iic 0.795) ∧
      (outside (vol 7 M) p ≤ 0.01 →
        firstEigenvalue (vol 7 M) ≤ besselZero 7 ^ 2 * (1 - 6.2e-8)) ∧
      (0.01 ≤ outside (vol 7 M) p →
        firstEigenvalue (vol 7 M) ≤ besselZero 7 ^ 2 * (1 - 1.42e-7)) := by
  have hM : IsClosedRicciNonneg 7 M := IsClosedEinstein.isClosedRicciNonneg le_rfl
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, fun x u v => (hRic x u v).trans (zero_mul _).symm⟩
  have h1 := (lt_real_Iic_of_le hRic hK hmax hν (by norm_num) lemma_6_11_a).le
  refine ⟨h1, fun hX => ?_, fun hX => ?_⟩
  · refine (firstEigenvalue_le_radH hM hV hν hX).trans ?_
    gcongr
    refine le_trans ?_ (radH_zero_mul_le hν)
    rw [lemma_6_7.1]
    norm_num at h1 ⊢
    linarith
  · refine (proposition_6_5 hM hV (by norm_num) (by norm_num) hX).trans ?_
    gcongr
    rw [diamBound]
    exact le_min (by norm_num) (by norm_num)

/-- **Formula (6.11).** Let `|Rm| ≤ 0.7` and `V = ω`. For every point `p` with the law `ν_p` of the
distance, `∫_{[0,1]} H dν_p ≥ ∫_{ρ₁}^1 (-H') ν_p([0, s]) ds ≥ ∫_{ρ₁}^1 (-H') cap(s) ds ≥ 8.8·10⁻⁸`,
where `ρ₁ = 0.942447…` is the radius `rhoOne` and `cap = capAreaOf rhoOne`. -/
theorem formula_6_11 (hRic : RicciFlat (𝓡 7) M) (hV : (vol 7 M).real univ = omega 7)
    (hK : ∀ x : M, riemannNorm (𝓡 7) x ≤ 0.7) {p : M} {ν : Measure ℝ}
    (hν : HasRadialLaw 7 (vol 7 M) p ν) :
    ∫ s in rhoOne..1, -deriv radH s * ν.real (Iic s) ≤ ∫ s in Icc 0 1, radH s ∂ν ∧
      ∫ s in rhoOne..1, -deriv radH s * capAreaOf rhoOne s ≤
        ∫ s in rhoOne..1, -deriv radH s * ν.real (Iic s) ∧
      8.8e-8 ≤ ∫ s in rhoOne..1, -deriv radH s * capAreaOf rhoOne s := by
  have := hν.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := rhoOne_mem
  have h0 : 0 < rhoOne := lt_trans (by norm_num) h1
  have h3 : rhoOne ≤ 1 := h2.le.trans (by norm_num)
  have h4 : 0.94 ≤ rhoOne := le_trans (by norm_num) h1.le
  obtain ⟨h5, h6⟩ := integral_mul_cap_le h0 h3 (intervalIntegrable_deriv_radH h0 h3)
    (fun s hs => neg_nonneg.2 (deriv_radH_nonpos ⟨lt_of_lt_of_le (by norm_num)
      (h4.trans hs.1.le), hs.2⟩)) fun s hs => capAreaOf_le hRic hV hK hν hs
  exact ⟨integral_deriv_radH_le hν.measure_Iic h4 h3, h6,
    le_integral_deriv_radH h4 rhoOne_lt_shortRadius.le h5⟩

/-- **The case `K ≤ 0.7` in the proof of Corollary 6.12**: for every point `p`,
`X_p = ∫₀¹ 7 s⁶ ν_p([0, s]) ds ≥ ∫_{ρ₁}^1 7 s⁶ cap(s) ds ≥ 1.35·10⁻⁵`. -/
theorem corollary_6_12_small (hRic : RicciFlat (𝓡 7) M) (hV : (vol 7 M).real univ = omega 7)
    (hK : ∀ x : M, riemannNorm (𝓡 7) x ≤ 0.7) {p : M} {ν : Measure ℝ}
    (hν : HasRadialLaw 7 (vol 7 M) p ν) :
    outside (vol 7 M) p = ∫ s in (0 : ℝ)..1, 7 * s ^ 6 * ν.real (Iic s) ∧
      ∫ s in rhoOne..1, 7 * s ^ 6 * capAreaOf rhoOne s ≤ outside (vol 7 M) p ∧
      1.35e-5 ≤ ∫ s in rhoOne..1, 7 * s ^ 6 * capAreaOf rhoOne s := by
  have := hν.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := rhoOne_mem
  have h0 : 0 < rhoOne := lt_trans (by norm_num) h1
  have h3 : rhoOne ≤ 1 := h2.le.trans (by norm_num)
  have hw : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ => 7 * s ^ 6) volume a b := fun a b =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  have : IsFiniteMeasure (vol 7 M) := by
    refine ⟨lt_top_iff_ne_top.2 fun h => (omega_pos 7).ne ?_⟩
    rw [← hV, measureReal_def, h, ENNReal.toReal_top]
  have h4 := outside_eq_integral hν hV
  obtain ⟨h5, h6⟩ := integral_mul_cap_le h0 h3 (hw _ _) (fun s _ => by positivity)
    fun s hs => capAreaOf_le hRic hV hK hν hs
  refine ⟨h4, h6.trans ?_, le_integral_pow h0 rhoOne_lt_shortRadius.le h5⟩
  rw [h4]
  refine intervalIntegral.integral_mono_interval h0.le h3 le_rfl ?_
    (intervalIntegrable_mul_real_Iic zero_le_one (hw _ _))
  exact .of_forall fun s => mul_nonneg (by positivity) measureReal_nonneg

/-- **The two cases** `max |Rm| ≥ 0.7` and `max |Rm| ≤ 0.7`, for `V = ω`: there is a point with a
part of the volume outside the unit ball, and the integral of `H` is large. -/
theorem exists_point
    [CompactSpace M] (hRic : RicciFlat (𝓡 7) M) (hV : (vol 7 M).real univ = omega 7)
    (hν : ∀ p : M, ∃ ν, HasRadialLaw 7 (vol 7 M) p ν) :
    ∃ (p : M) (ν : Measure ℝ), HasRadialLaw 7 (vol 7 M) p ν ∧ 1.9e-7 ≤ outside (vol 7 M) p ∧
      6e-8 ≤ ∫ s in Icc 0 1, radH s ∂ν := by
  have := isFiniteMeasure_vol 7 M
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_riemannNorm (M := M)).continuousOn
  have hmax : ∀ x : M, riemannNorm (𝓡 7) x ≤ riemannNorm (𝓡 7) p := fun x => hp (mem_univ x)
  obtain ⟨ν, hν⟩ := hν p
  have := hν.isProbabilityMeasure
  refine ⟨p, ν, hν, ?_⟩
  rcases le_total 0.7 (riemannNorm (𝓡 7) p) with hK | hK
  · have h1 := lt_real_Iic_of_le hRic hK hmax hν (by norm_num) lemma_6_11_a
    have h2 := lt_real_Iic_of_le hRic hK hmax hν (by norm_num) lemma_6_11_b
    constructor
    · have h3 := hν.le_outside hV 0.6
      norm_num at h2 h3 ⊢
      linarith
    · have h3 := lemma_6_7.1
      refine le_trans ?_ (radH_zero_mul_le hν)
      rw [h3]
      norm_num at h1 ⊢
      linarith
  · have hK' : ∀ x : M, riemannNorm (𝓡 7) x ≤ 0.7 := fun x => (hmax x).trans hK
    constructor
    · obtain ⟨-, h1, h2⟩ := corollary_6_12_small hRic hV hK' hν
      exact (h2.trans h1).trans' (by norm_num)
    · obtain ⟨h1, h2, h3⟩ := formula_6_11 hRic hV hK' hν
      exact (h3.trans (h2.trans h1)).trans' (by norm_num)

end manifold

variable {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

private theorem exists_point_of_closed
    (hM : IsClosedRicciFlat 7 M) (hV : (vol 7 M).real univ = omega 7) :
    ∃ (p : M) (ν : Measure ℝ), HasRadialLaw 7 (vol 7 M) p ν ∧ 1.9e-7 ≤ outside (vol 7 M) p ∧
      6e-8 ≤ ∫ s in Icc 0 1, radH s ∂ν := by
  have hν := exists_hasRadialLaw (hM.isClosedRicciNonneg le_rfl)
  obtain ⟨_, _, _, _, _, _, _, h⟩ := hM
  exact exists_point (fun x u v => (h x u v).trans (zero_mul _)) hV hν

/-- Theorem 6.1 for `V = ω`. -/
theorem firstEigenvalue_le_of_volume_omega
    (hM : IsClosedRicciFlat 7 M) (hV : (vol 7 M).real univ = omega 7) :
    firstEigenvalue (vol 7 M) ≤ besselZero 7 ^ 2 * (1 - 6e-8) := by
  have hR := hM.isClosedRicciNonneg le_rfl
  obtain ⟨p, ν, hν, -, h1⟩ := exists_point_of_closed hM hV
  rcases le_total (outside (vol 7 M) p) 0.01 with h | h
  · refine (firstEigenvalue_le_radH hR hV hν h).trans ?_
    gcongr
  · refine (proposition_6_5 hR hV (by norm_num) (by norm_num)
      h).trans ?_
    gcongr
    rw [diamBound]
    exact le_min (by norm_num) (by norm_num)

/-- **Theorem 6.1.** -/
theorem theorem_6_1 (hM : IsClosedRicciFlat 7 M) :
    firstEigenvalue (vol 7 M) ≤ (1 - 6e-8) * (besselZero 7 ^ 2 *
      (omega 7 / (vol 7 M).real univ) ^ (2 / 7 : ℝ)) ∧ massNumber 7 M ≤ 8.72345852 := by
  have hω := omega_pos 7
  have hj := besselZero_seven_pos
  have hV : 0 < (vol 7 M).real univ := (hM.isClosedRicciNonneg le_rfl).vol_real_univ_pos
  have h1 : firstEigenvalue (vol 7 M) ≤ (1 - 6e-8) * (besselZero 7 ^ 2 *
      (omega 7 / (vol 7 M).real univ) ^ (2 / 7 : ℝ)) := by
    obtain ⟨M', _, _, _, c, hc, hM', hV', h2, h3, -⟩ := exists_volume_omega hM
    have h4 := firstEigenvalue_le_of_volume_omega hM' hV'
    have h5 : (omega 7 / (vol 7 M).real univ) ^ (2 / 7 : ℝ) = c ^ 2 := by
      rw [← h2, mul_div_cancel_right₀ _ hV.ne', ← Real.rpow_natCast, ← Real.rpow_mul hc.le,
        ← Real.rpow_natCast]
      norm_num
    rw [h3, div_le_iff₀ (by positivity)] at h4
    rw [h5]
    linarith
  refine ⟨h1, ?_⟩
  have h2 : massNumber 7 M ≤ √(1 - 6e-8) * besselZero 7 * omega 7 ^ (1 / (7 : ℕ) : ℝ) := by
    refine massNumber_le_of_firstEigenvalue_le (by norm_num) (by positivity) hω.le fun _ _ => ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_assoc]
    exact_mod_cast h1
  have h3 : (omega 7 ^ (1 / (7 : ℕ) : ℝ)) ^ 7 = omega 7 := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hω.le (by norm_num)
  refine h2.trans (le_of_pow_le_pow_left₀ (n := 14) (by norm_num) (by norm_num) ?_)
  refine le_trans (le_of_eq ?_) number_6_1.le
  calc (√(1 - 6e-8) * besselZero 7 * omega 7 ^ (1 / (7 : ℕ) : ℝ)) ^ 14 =
        (√(1 - 6e-8) ^ 2) ^ 7 * besselZero 7 ^ 14 * ((omega 7 ^ (1 / (7 : ℕ) : ℝ)) ^ 7) ^ 2 := by
        ring
    _ = _ := by
        rw [h3, Real.sq_sqrt (by norm_num)]
        ring

/-- **Corollary 6.12.** -/
theorem corollary_6_12 (hM : IsClosedRicciFlat 7 M) :
    (vol 7 M).real univ ≤ (1 - 1.9e-7) * (omega 7 * diam (univ : Set M) ^ 7) := by
  have hω := omega_pos 7
  obtain ⟨M', _, _, _, c, hc, hM', hV', h2, -, h3⟩ := exists_volume_omega hM
  obtain ⟨p, ν, -, h4, -⟩ := exists_point_of_closed hM' hV'
  have h5 := (remark_6_6 (hM'.isClosedRicciNonneg le_rfl) hV').1 _ p h4
  have h6 : diam (univ : Set M') ^ 7 ≤ (c * diam (univ : Set M)) ^ 7 :=
    pow_le_pow_left₀ diam_nonneg h3 7
  have h7 : c ^ 7 * (vol 7 M).real univ ≤
      c ^ 7 * ((1 - 1.9e-7) * (omega 7 * diam (univ : Set M) ^ 7)) := by
    refine (h2.trans hV'.symm).trans_le (h5.trans ?_)
    calc (1 - 1.9e-7) * (omega 7 * diam (univ : Set M') ^ 7) ≤
          (1 - 1.9e-7) * (omega 7 * (c * diam (univ : Set M)) ^ 7) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h7 (by positivity)

end RicciFlat
