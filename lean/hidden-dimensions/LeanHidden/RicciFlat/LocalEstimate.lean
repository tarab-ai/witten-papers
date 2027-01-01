/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Geodesics
import Geomlib.Manifold.Riemannian.WeakComparison
import Geomlib.Spectral.ProfileVolume
import LeanHidden.RicciFlat.Defect
import LeanHidden.RicciFlat.Gap

/-!
# The local estimate for the curvature of Ricci-flat 7-manifolds

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Corollary 6.13. If `|Rm|(x₀) R² > 10¹⁶`, there is
a point `y` in `B_R(x₀)` that is almost a maximum of `|Rm|`: on the ball of radius
`100 / √|Rm|(y)` round `y` the function `|Rm|² - a d_o²` has its maximum at `y`, with a very small
number `a`. The proofs of Lemma 6.9 and Lemma 6.10 give the lower bound `2.901·10⁻⁷` for the
deficit of the volume at `y`, with the constant `3.33` in place of `g₀ = 3.32714…`.

## What is quoted

* Nothing for part (a); for part (b) `ColdingVolumePointed` and `AndersonRegular`.

## Main statements

* `RicciFlat.lt_defectBound_local`: the certificate for the constant `3.33`.
* `RicciFlat.exists_almost_maximum`: the choice of the point.
* `RicciFlat.ballRatio_lt_of_almost_maximum`: the volume of a ball round this point.
* `localCurvatureEstimate`: the local estimate.
* `corollary_6_13_a`, `corollary_6_13_b`: **Corollary 6.13**.
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure Module
open scoped ENNReal Topology Manifold ContDiff

noncomputable section

universe w w'

namespace RicciFlat

/-- The certificate for the local estimate: `Φ(2.901·10⁻⁷, 100) > 2.901·10⁻⁷` with the constant
`3.33` in place of `g₀`. -/
theorem lt_defectBound_local : 2.901e-7 < defectBound 3.33 5e-4 2.901e-7 100 := by
  have hval : (2.901e-7 : ℝ) < (1 - 5e-4) * ∫ τ in (0.024 : ℝ)..0.288,
      (τ * (1 - τ / 100) * (0.0513 * τ - 0.1767325 * τ ^ 2) ^ 2 -
        2 * 1.205e-5 * (0.0513 * τ - 0.1767325 * τ ^ 2) + 1.205e-5 ^ 2 * (4 / 100)) := by
    simp only [div_eq_mul_inv _ (100 : ℝ)]
    rw [integral_certificate]
    norm_num
  refine hval.trans_le ?_
  have hB : 1 / 4 * √(3 / 20) * √(3.33 / (1 - 5e-4)) ≤ 0.1767325 := by
    have h1 : √(3 / 20) ≤ 0.38729834 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have h2 : √(3.33 / (1 - 5e-4)) ≤ 1.8252852 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    calc 1 / 4 * √(3 / 20) * √(3.33 / (1 - 5e-4)) ≤ 1 / 4 * 0.38729834 * 1.8252852 := by gcongr
      _ ≤ 0.1767325 := by norm_num
  have hC : √(-Real.log (1 - 5e-4) * 2.901e-7 / (1 - 5e-4)) ≤ 1.205e-5 := by
    have h1 : -Real.log (1 - 5e-4) ≤ 5e-4 / (1 - 5e-4) := by
      have := Real.one_sub_inv_le_log_of_pos (x := 1 - 5e-4) (by norm_num)
      have h : (1 : ℝ) - (1 - 5e-4)⁻¹ = -(5e-4 / (1 - 5e-4)) := by norm_num
      linarith
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    calc -Real.log (1 - 5e-4) * 2.901e-7 / (1 - 5e-4)
        ≤ 5e-4 / (1 - 5e-4) * 2.901e-7 / (1 - 5e-4) := by
          have : (0 : ℝ) < 1 - 5e-4 := by norm_num
          gcongr
      _ ≤ _ := by norm_num
  have hA : 0.0513 ≤ 1 / 3 * √(1 / 42 - 2.901e-7 / (5 * 5e-4)) := by
    have := Real.le_sqrt_of_sq_le (x := 3 * 0.0513) (y := 1 / 42 - 2.901e-7 / (5 * 5e-4))
      (by norm_num)
    linarith
  have h := le_integral_defectIntegrand (α := 0.024) (β := 0.288) (ρ := 100) (ρ' := 100)
    (by norm_num) hA (by positivity) hB (Real.sqrt_nonneg _) hC (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (fun τ hτ => ?_)
  · unfold defectBound
    have h9 : (0 : ℝ) ≤ 1 - 5e-4 := by norm_num
    gcongr
  · -- a cubic polynomial and its chord
    obtain ⟨h1, h2⟩ := hτ
    have h3 : τ * (0.0513 * τ - 0.1767325 * τ ^ 2) =
        (0.288 - τ) / 0.264 * (0.024 ^ 2 * (0.0513 - 0.1767325 * 0.024)) +
        (τ - 0.024) / 0.264 * (0.288 ^ 2 * (0.0513 - 0.1767325 * 0.288)) +
        (τ - 0.024) * (0.288 - τ) * (0.1767325 * (τ + 0.312) - 0.0513) := by
      ring
    have h4 : 0 ≤ (τ - 0.024) * (0.288 - τ) * (0.1767325 * (τ + 0.312) - 0.0513) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h5 : 2.7e-5 ≤ τ * (0.0513 * τ - 0.1767325 * τ ^ 2) := by
      rw [h3]
      linarith
    calc (1.205e-5 : ℝ) ≤ (1 - 0.288 / 100) * 2.7e-5 := by norm_num
      _ ≤ (1 - τ / 100) * (τ * (0.0513 * τ - 0.1767325 * τ ^ 2)) := by
          have : (0 : ℝ) ≤ 1 - 0.288 / 100 := by norm_num
          have : 1 - 0.288 / 100 ≤ 1 - τ / 100 := by linarith
          gcongr
      _ = _ := by ring

/-! ### The choice of a point -/

/-- The first step: the maximum of `k (R - d)²`. -/
private theorem exists_first_point {X : Type*} [MetricSpace X] [ProperSpace X] {k : X → ℝ}
    (hk : Continuous k) (h0 : ∀ x, 0 ≤ k x) {x₀ : X} {R : ℝ} (hR : 0 < R)
    (h : 10 ^ 16 < k x₀ * R ^ 2) : ∃ (o : X) (b : ℝ), 0 < b ∧ 2 * b ≤ R ∧ 0 < k o ∧
      10 ^ 16 < k o * (2 * b) ^ 2 ∧ ∀ x, dist x o ≤ b → dist x x₀ + b ≤ R ∧ k x ≤ 4 * k o := by
  obtain ⟨o, ho, hmax⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn ⟨x₀, mem_closedBall_self hR.le⟩
    (f := fun x => k x * (R - dist x x₀) ^ 2) (by fun_prop)
  rw [mem_closedBall] at ho
  set b : ℝ := (R - dist o x₀) / 2 with hb
  set K₀ := k o with hK₀
  have h1 : 10 ^ 16 < K₀ * (2 * b) ^ 2 := by
    have h2 := hmax (mem_closedBall_self hR.le)
    simp only [mem_ofPred_eq, dist_self, sub_zero] at h2
    rw [show 2 * b = R - dist o x₀ by rw [hb]; ring]
    exact h.trans_le h2
  have hb0 : 0 < b := by
    rcases (show 0 ≤ b by rw [hb]; linarith).eq_or_lt with h2 | h2
    · rw [← h2] at h1
      norm_num at h1
    · exact h2
  have hK₀0 : 0 < K₀ := by
    by_contra! h2
    have : K₀ * (2 * b) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg _)
    linarith
  have hbR : 2 * b ≤ R := by rw [hb]; linarith [dist_nonneg (x := o) (y := x₀)]
  refine ⟨o, b, hb0, hbR, hK₀0, h1, fun x hx => ?_⟩
  have h2 := dist_triangle x o x₀
  have h3 : dist x x₀ + b ≤ R := by
    have : 2 * b = R - dist o x₀ := by rw [hb]; ring
    linarith
  refine ⟨h3, ?_⟩
  have h4 := hmax (show x ∈ closedBall x₀ R by rw [mem_closedBall]; linarith)
  simp only [mem_ofPred_eq] at h4
  rw [show R - dist o x₀ = 2 * b by rw [hb]; ring] at h4
  have h5 : k x * b ^ 2 ≤ k x * (R - dist x x₀) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0.le (by linarith) 2) (h0 x)
  have h6 : k x * b ^ 2 ≤ 4 * K₀ * b ^ 2 := by linarith
  exact le_of_mul_le_mul_right h6 (by positivity)

/-- The last step in the choice of a point: near the maximum of `k² - a d_o²` the values of `k` are
at most `1.0001 k(y)`. -/
private theorem le_of_sq_sub_le {u v K₀ a b d d' r : ℝ} (hu : 0 ≤ u) (hK₀ : 0 < K₀) (hv : K₀ ≤ v)
    (ha : 0 ≤ a) (hab : a * b ^ 2 = 16 * K₀ ^ 2) (hb : 0 < b) (hr0 : 0 < r) (hr : r ≤ 2e-6 * b)
    (hd : d ≤ 0.97 * b) (hd' : 0 ≤ d') (hdd : d' ≤ d + r)
    (h : u ^ 2 - a * d' ^ 2 ≤ v ^ 2 - a * d ^ 2) : u ≤ 1.0001 * v := by
  have h4 : d' ^ 2 - d ^ 2 ≤ r * (2 * b) := by
    have h5 : d' ^ 2 ≤ (d + r) ^ 2 := pow_le_pow_left₀ hd' hdd 2
    have h6 : 2 * d + r ≤ 2 * b := by linarith
    calc _ ≤ r * (2 * d + r) := by linarith
      _ ≤ _ := by gcongr
  have h5 : a * (d' ^ 2 - d ^ 2) ≤ 6.4e-5 * v ^ 2 := by
    calc _ ≤ a * (2e-6 * b * (2 * b)) := by gcongr; exact h4.trans (by gcongr)
      _ = 4e-6 * (a * b ^ 2) := by ring
      _ = 6.4e-5 * K₀ ^ 2 := by rw [hab]; ring
      _ ≤ _ := by gcongr
  refine (sq_le_sq₀ hu (by linarith)).1 ?_
  have h6 : 0 ≤ v ^ 2 := by positivity
  rw [mul_pow]
  linarith

/-- **The choice of a point.** Let `k ≥ 0` be continuous with `k(x₀) R² > 10¹⁶`. There is a point
`y` in the ball of radius `R` round `x₀` such that `k ≤ 1.0001 k(y)` on the ball of radius
`r = 100 / √k(y)` round `y`, and `k² - a d_o²` has its maximum in this ball at `y`; here `a` is
small compared with `k(y)³`. -/
theorem exists_almost_maximum {X : Type*} [MetricSpace X] [ProperSpace X] {k : X → ℝ}
    (hk : Continuous k) (h0 : ∀ x, 0 ≤ k x) {x₀ : X} {R : ℝ} (hR : 0 < R)
    (h : 10 ^ 16 < k x₀ * R ^ 2) : ∃ (o y : X) (a r : ℝ), 0 < k y ∧ 0 < r ∧ r * √(k y) = 100 ∧
      0 ≤ a ∧ dist y x₀ < R ∧ 10 * r ≤ R ∧ 7 * a ≤ 1e-6 * k y ^ 3 ∧
      ∀ x, dist x y ≤ r → k x ≤ 1.0001 * k y ∧
        k x ^ 2 - a * dist x o ^ 2 ≤ k y ^ 2 - a * dist y o ^ 2 := by
  obtain ⟨o, b, hb0, hbR, hK₀0, h1, hball⟩ := exists_first_point hk h0 hR h
  set K₀ := k o with hK₀
  -- the second step: the maximum of `k² - a d_o²`
  set a : ℝ := 16 * K₀ ^ 2 / b ^ 2 with ha
  have hab : a * b ^ 2 = 16 * K₀ ^ 2 := by rw [ha]; field_simp
  have ha0 : 0 < a := by positivity
  have hc : Continuous fun x => k x ^ 2 - a * dist x o ^ 2 :=
    (hk.pow 2).sub (((continuous_id.dist continuous_const).pow 2).const_mul a)
  have hne : (closedBall o b).Nonempty := ⟨o, mem_closedBall_self hb0.le⟩
  obtain ⟨y, hy, hmax2⟩ := (isCompact_closedBall o b).exists_isMaxOn hne hc.continuousOn
  rw [mem_closedBall] at hy
  have h2 : K₀ ^ 2 + a * dist y o ^ 2 ≤ k y ^ 2 := by
    have h3 := hmax2 (mem_closedBall_self hb0.le)
    simp only [mem_ofPred_eq, dist_self] at h3
    linarith
  have hKK : K₀ ≤ k y := by
    refine (sq_le_sq₀ hK₀0.le (h0 y)).1 ?_
    have : 0 ≤ a * dist y o ^ 2 := by positivity
    linarith
  have hy0 : 0 < k y := hK₀0.trans_le hKK
  have hdy : dist y o ≤ 0.97 * b := by
    have h3 : k y ^ 2 ≤ (4 * K₀) ^ 2 := pow_le_pow_left₀ (h0 y) (hball y hy).2 2
    have h4 : a * dist y o ^ 2 ≤ a * (0.97 * b) ^ 2 := by
      rw [mul_pow, mul_left_comm, hab]
      nlinarith
    exact (sq_le_sq₀ dist_nonneg (by positivity)).1 (le_of_mul_le_mul_left h4 ha0)
  set κ := √(k y) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.2 hy0
  have hκ2 : κ ^ 2 = k y := Real.sq_sqrt hy0.le
  have hbκ : 5e7 < b * κ := by
    refine (sq_lt_sq₀ (by norm_num) (by positivity)).1 ?_
    have h3 : K₀ * b ^ 2 ≤ k y * b ^ 2 := by gcongr
    rw [mul_pow, hκ2]
    linarith
  have hr : 100 / κ ≤ 2e-6 * b := by
    rw [div_le_iff₀ hκ0]
    linarith
  have hr0 : 0 < 100 / κ := by positivity
  refine ⟨o, y, a, 100 / κ, hy0, hr0, div_mul_cancel₀ _ hκ0.ne', ha0.le, ?_, ?_, ?_,
    fun x hx => ?_⟩
  · linarith [(hball y hy).1]
  · linarith
  · -- the size of `a`
    have h3 : 1 ≤ 4e-16 * (K₀ * b ^ 2) := by linarith
    have h4 : a ≤ 6.4e-15 * K₀ ^ 3 := by
      rw [ha, div_le_iff₀ (by positivity)]
      calc 16 * K₀ ^ 2 = 16 * K₀ ^ 2 * 1 := by ring
        _ ≤ 16 * K₀ ^ 2 * (4e-16 * (K₀ * b ^ 2)) := by gcongr
        _ = _ := by ring
    have h5 : K₀ ^ 3 ≤ k y ^ 3 := by gcongr
    have h6 : 0 ≤ k y ^ 3 := by positivity
    linarith
  · have hxo : dist x o ≤ dist y o + 100 / κ := by
      linarith [dist_triangle x y o]
    have hxb : dist x o ≤ b := by linarith
    have h3 := hmax2 (show x ∈ closedBall o b from hxb)
    simp only [mem_ofPred_eq] at h3
    refine ⟨?_, h3⟩
    exact le_of_sq_sub_le (h0 x) hK₀0 hKK ha0.le hab hb0 hr0 hr hdy dist_nonneg hxo h3

/-! ### The estimate -/

variable {M : Type w} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 7)) M]
  [IsManifold (𝓡 7) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 7) x]
  [IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
    fun x : M => TangentSpace (𝓡 7) x]

theorem continuous_riemannNorm : Continuous fun x : M => riemannNorm (𝓡 7) x :=
  Real.continuous_sqrt.comp (ContMDiff.continuous (I := 𝓡 7) (I' := 𝓘(ℝ, ℝ)) (n := ∞)
    (contMDiffAt_tensorInner isSmoothTensor_riemannAt isSmoothTensor_riemannAt))

variable [IsRiemannianManifold (𝓡 7) M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
  [ConnectedSpace M]

/-- **The volume at an almost maximum of `|Rm|`.** At the point `y` of `exists_almost_maximum` for
`k = |Rm|` the ball of radius `10 r` has less than the volume `1 - 2.9·10⁻⁷` of a Euclidean ball. -/
theorem ballRatio_lt_of_almost_maximum
    (hRic : RicciFlat (𝓡 7) M) {o y : M} {a r : ℝ} (hK : 0 < riemannNorm (𝓡 7) y) (hr : 0 < r)
    (hrK : r * √(riemannNorm (𝓡 7) y) = 100) (ha : 0 ≤ a)
    (haK : 7 * a ≤ 1e-6 * riemannNorm (𝓡 7) y ^ 3)
    (hmax : ∀ x, dist x y ≤ r → riemannNorm (𝓡 7) x ≤ 1.0001 * riemannNorm (𝓡 7) y ∧
      riemannNorm (𝓡 7) x ^ 2 - a * dist x o ^ 2 ≤
        riemannNorm (𝓡 7) y ^ 2 - a * dist y o ^ 2) :
    ballRatio 7 (vol 7 M) y (10 * r) < 1 - gap := by
  have hRic0 := ricciNonneg_of_ricciFlat hRic
  obtain ⟨e, he, -⟩ := geodesicPolarCoordinates 7 M y
  have hc := he.hasCutLocus
  have hR := he.hasRiccati
  obtain ⟨e', he', -⟩ := geodesicPolarCoordinates 7 M o
  have hc' := he'.hasCutLocus
  have hR' := he'.hasRiccati
  let ι : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) y :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 7))).equiv
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 7) y)) (Equiv.refl _)
  set K := riemannNorm (𝓡 7) y with hKdef
  have hg := g₀_pos
  -- Lemma 6.9 with the constant `3.33`
  have h1 : ∀ t ∈ Ioo 0 r, ∫ u in (0 : ℝ)..t, (t ^ 3 - u ^ 3) *
      √(polarMean e ι (fun x : M => nablaRiemannNorm (𝓡 7) x ^ 2) u) ≤
        3 / 4 * t ^ 4 * √(3.33 * K ^ 3) := by
    intro t ht
    have h2 := hc.integral_cube_sub_mul_sqrt_rayMean_nabla_le_of_ball ι he hR hc' he' hR'
      (by norm_num) hRic0 isSmoothTensor_riemannAt (a := a) (G := g₀ * (1.0001 * K) ^ 3) ha
      (by positivity) ht.1 (fun x hx => ?_) fun x hx => ?_
    · simp only [nablaRiemannNorm_sq]
      refine h2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
        (by have := ht.1; positivity))
      have h3 : g₀ * (1.0001 * K) ^ 3 ≤ 3.32715 * (1.0001 * K) ^ 3 := by
        have : g₀ ≤ 3.32715 := g₀_lt.le.trans (by norm_num)
        gcongr
      have h4 : 0 ≤ K ^ 3 := by positivity
      push_cast
      rw [mul_pow] at h3 ⊢
      linarith
    · have h3 := (hmax x (hx.trans ht.2.le)).2
      rwa [riemannNorm_sq, riemannNorm_sq] at h3
    · refine (neg_tensorInner_roughLaplacianAt_le hRic x).trans ?_
      have h3 := (hmax x (hx.trans ht.2.le)).1
      have : 0 ≤ riemannNorm (𝓡 7) x := Real.sqrt_nonneg _
      gcongr
  -- Lemma 6.10
  have h2 := lemma_6_10_of_le (ι := ι) hRic hK he hc hR (ζ := 5e-4) hr (by norm_num) h1
  rw [hrK] at h2
  have h3 : 2.901e-7 < 1 - polarMean e ι (fun _ => 1) r :=
    lt_of_defectBound_le (by norm_num) (by norm_num) le_rfl lt_defectBound_local h2
  -- the larger ball
  have hM : IsCompleteRicciFlat 7 M := ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hRic⟩
  have h4 := (hc.hasRadialProfile ι he (by norm_num) hR hRic0).ballRatio_le (R := 10 * r)
    (vol_closedBall_ne_top y r) (hM.ballRatio_le_one (by norm_num) y hr) hr (by linarith)
  rw [show r / (10 * r) = 1 / 10 by field_simp] at h4
  have h5 : polarMean e ι (fun _ => 1) r = rayMean e ι (fun _ => 1) r := rfl
  rw [h5] at h3
  have h6 := rayMean_nonneg (e := e) ι (fun _ => zero_le_one) r (f := fun _ => (1 : ℝ))
  refine h4.trans_lt ?_
  rw [gap]
  norm_num
  linarith

end RicciFlat

/-- **The local estimate** follows from geodesic polar coordinates, with the constant `10¹⁶`. -/
theorem localCurvatureEstimate :
    LocalCurvatureEstimate.{w} := by
  refine ⟨10 ^ 16, by norm_num, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ hRic x₀ R hR h
  by_contra! h1
  rw [div_lt_iff₀ (by positivity)] at h1
  have := IsRiemannianManifold.properSpace (𝓡 7) M
  obtain ⟨o, y, a, r, hK, hr, hrK, ha, hy, hrR, haK, hmax⟩ := RicciFlat.exists_almost_maximum
    RicciFlat.continuous_riemannNorm (fun _ => Real.sqrt_nonneg _) hR h1
  exact (RicciFlat.ballRatio_lt_of_almost_maximum hRic hK hr hrK ha haK hmax).not_ge
    (h y hy (10 * r) ⟨by positivity, hrR⟩)

/-- **Corollary 6.13 (a)**: a complete Ricci-flat 7-manifold with an asymptotic volume ratio larger
than `1 - 2.9·10⁻⁷` is flat. That `M` is not compact is not needed: for a compact manifold the limit
is `0`. -/
theorem corollary_6_13_a {M : Type w} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 7)) M] [IsManifold (𝓡 7) ∞ M]
    [RiemannianBundle fun x : M => TangentSpace (𝓡 7) x]
    [IsContMDiffRiemannianBundle (𝓡 7) ∞ (EuclideanSpace ℝ (Fin 7))
      fun x : M => TangentSpace (𝓡 7) x] [IsRiemannianManifold (𝓡 7) M]
    (hRic : RicciFlat (𝓡 7) M) (x₀ : M) {Θ : ℝ}
    (hΘ : Tendsto (fun r => (vol 7 M).real (closedBall x₀ r) / (omega 7 * r ^ 7)) atTop (𝓝 Θ))
    (h : 1 - gap < Θ) (x : M) (u v w : TangentSpace (𝓡 7) x) : curvatureAt (𝓡 7) x u v w = 0 :=
  corollary_6_13_a_of_local localCurvatureEstimate hRic x₀ hΘ h x u v w

/-- **Corollary 6.13 (b)**: a non-collapsed pointed limit of complete Ricci-flat 7-manifolds has a
density at every point, and at a singular point it is at most `1 - 2.9·10⁻⁷`. -/
theorem corollary_6_13_b
    (colding : ColdingVolumePointed.{w, w'} 7) (anderson : AndersonRegular.{w, w'} 7)
    {M : ℕ → Type w} [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] {p : ∀ i, M i} {X : Type w'} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {x : X} {f : ∀ i, X → M i} {v : ℝ≥0∞}
    (hM : ∀ i, IsCompleteRicciFlat 7 (M i)) (hf : IsPointedLimit M p x f) (hv0 : 0 < v)
    (hv : ∀ i, v ≤ vol 7 (M i) (ball (p i) 1)) (y : X) :
    ∃ d, HasDensityAt 7 (vol 7 X) y d ∧ (¬ IsRegularPoint 7 y → d ≤ 1 - gap) :=
  corollary_6_13_b_of_local localCurvatureEstimate colding anderson hM hf hv0 hv y
