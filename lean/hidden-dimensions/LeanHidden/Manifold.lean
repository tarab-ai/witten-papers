import LeanHidden.Geodesics
import Geomlib.Analysis.EuclideanBalls
import Geomlib.Manifold.Riemannian.VolumeRigidity
import LeanHidden.Circle
import LeanHidden.Density

/-!
# Theorem 2.1: the bound with one point, for closed manifolds

Context: pure mathematics (spectral geometry). Theorem 2.1 of the paper "One limit for the hidden
dimensions": for a closed connected Riemannian manifold with `Ric ≥ 0` the number `m` is at most
`m*_n = j_n ω_n^{1/n}`, with equality only in dimension one, for the circle.

The inequality of Bishop and Gromov is `bishopGromov` (`LeanHidden/Geodesics.lean`).
The equality case is `isEuclideanBall_of_vol_ball_eq` of the library. No theorem is quoted.
-/

open MeasureTheory Set Metric MetricMeasure
open scoped ENNReal Manifold

universe w

variable {n : ℕ} {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Theorem 2.1**, the inequality. -/
theorem massNumber_le_massBound (hn : 0 < n)
    (hM : IsClosedRicciNonneg n M) : massNumber n M ≤ massBound n := by
  have : ConnectedSpace M := hM.2.1
  obtain ⟨p⟩ : Nonempty M := inferInstance
  simpa using massNumber_le_of_isBishopGromovAt hn (bishopGromov _ M hM p) (hM.hasDensityAt p)

/-- **Theorem 2.1**, the inequality for `λ₁`: `λ₁ ≤ j² (ω / V)^{2/n}`. -/
theorem firstEigenvalue_le_of_isClosedRicciNonneg (hn : 0 < n)
    (hM : IsClosedRicciNonneg n M) :
    firstEigenvalue (vol n M) ≤
      besselZero n ^ 2 * (omega n / (vol n M).real univ) ^ (2 / n : ℝ) := by
  have : ConnectedSpace M := hM.2.1
  have := hM.isFiniteMeasure_vol
  obtain ⟨p⟩ : Nonempty M := inferInstance
  have h0 : vol n M ≠ 0 := fun h => by simpa [h] using hM.vol_real_univ_pos
  simpa using firstEigenvalue_le_of_isBishopGromovAt hn (bishopGromov _ M hM p)
    (hM.hasDensityAt p) h0

/-- If the bound is attained, every ball of radius `R`, `ω Rⁿ = V`, has the volume `ω Rⁿ`. -/
theorem vol_ball_of_massNumber_eq (hn : 0 < n)
    (hM : IsClosedRicciNonneg n M) (h : massNumber n M = massBound n) {R : ℝ} (hR : 0 < R)
    (hV : omega n * R ^ n = (vol n M).real univ) (p : M) :
    (vol n M).real (ball p R) = omega n * R ^ n := by
  have := hM.isFiniteMeasure_vol
  have hω := omega_pos n
  have hV0 := hM.vol_real_univ_pos
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h0 : vol n M ≠ 0 := fun h => by simp [h] at hV0
  have he : firstEigenvalue (vol n M) =
      besselZero n ^ 2 * (1 * omega n / (vol n M).real univ) ^ (2 / n : ℝ) := by
    have h1 : √(firstEigenvalue (vol n M)) =
        besselZero n * (omega n / (vol n M).real univ) ^ (1 / n : ℝ) := by
      rw [Real.div_rpow hω.le hV0.le, ← mul_div_assoc, eq_div_iff (by positivity)]
      exact h
    have h2 : (omega n / (vol n M).real univ) ^ (2 / n : ℝ) =
        ((omega n / (vol n M).real univ) ^ (1 / n : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    rw [one_mul, h2, ← mul_pow, ← h1, Real.sq_sqrt (firstEigenvalue_nonneg _)]
  obtain ⟨θ, hθ, hθ1, -⟩ := (bishopGromov _ M hM p).exists_hasRadialProfile hn (hM.hasDensityAt p)
  have hθR := hθ.eq_of_firstEigenvalue_eq hn hθ1 h0 he hR (by rw [one_mul, hV])
  have hball : ball p R = (fun x => dist x p) ⁻¹' Iio R := rfl
  have h3 : vol n M (ball p R) = ∫⁻ r in Ioo 0 R, ENNReal.ofReal (n * omega n * r ^ (n - 1)) := by
    rw [hball, ← Measure.map_apply (by fun_prop) measurableSet_Iio, hθ.map_dist,
      withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, Ioi_inter_Iio]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    simp only [hθR r hr, mul_one]
  rw [measureReal_def, h3, ← ofReal_integral_eq_lintegral_ofReal, ENNReal.toReal_ofReal,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_const_mul, integral_pow]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hn' ⊢
    push_cast at hn' ⊢
    field_simp
    simp
  · exact setIntegral_nonneg measurableSet_Ioo fun r hr => by have := hr.1; positivity
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have := hr.1
    positivity

/-- **The equality case of Bishop and Gromov for closed manifolds**, in the form of
`VolumeRigidity`. -/
theorem IsClosedRicciNonneg.isEuclideanBall (hM : IsClosedRicciNonneg n M) (p : M) {r : ℝ}
    (hr : 0 < r) (h : (vol n M).real (ball p r) = omega n * r ^ n) :
    IsEuclideanBall n p (r / 2) := by
  obtain ⟨_, _, _, _, _, _, _, hRic⟩ := hM
  exact isEuclideanBall_of_vol_ball_eq hRic p hr h

/-- **Theorem 2.1.** Let `M` be a closed connected manifold of dimension `n` with `Ric ≥ 0`. Then
`m(M) ≤ m*_n`, with equality if and only if `n = 1`. In dimension one `M` is a circle, by
`nonempty_isometryEquiv_addCircle`. -/
theorem theorem_2_1 (hn : 0 < n) (hM : IsClosedRicciNonneg n M) :
    massNumber n M ≤ massBound n ∧ (massNumber n M = massBound n ↔ n = 1) := by
  refine ⟨massNumber_le_massBound hn hM, fun h => ?_, ?_⟩
  · by_contra h1
    have h2 : 2 ≤ n := by omega
    have : CompactSpace M := hM.1
    have : ConnectedSpace M := hM.2.1
    have hω := omega_pos n
    have hV0 := hM.vol_real_univ_pos
    have hR : 0 < ((vol n M).real univ / omega n) ^ (n⁻¹ : ℝ) := by positivity
    have hV : omega n * (((vol n M).real univ / omega n) ^ (n⁻¹ : ℝ)) ^ n =
        (vol n M).real univ := by
      rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
      field_simp
    have h3 := vol_ball_of_massNumber_eq hn hM h hR hV
    have h4 : HasIntermediatePoints M := by
      obtain ⟨-, -, _, _, _, _, _, -⟩ := hM
      exact IsRiemannianManifold.hasIntermediatePoints (𝓡 n) M
    exact vol_univ_ne_of_isEuclideanBall h2 h4 hR
      (fun p => hM.isEuclideanBall p hR (h3 p)) h3 hV.symm
  · rintro rfl
    exact massNumber_eq_massBound_one hM
