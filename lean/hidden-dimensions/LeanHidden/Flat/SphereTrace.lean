/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Trace
import Geomlib.Fourier.BallTransform
import Geomlib.Spectral.RoundSphere
import LeanHidden.Flat.Sphere

/-!
# The trace inequality fails on `S²`, `S³` and `S⁷`

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Remark 3.8: "For `Δ` itself the same failure was
computed on `S²`, `S³` and `S⁷`." Here this is a theorem: for `n = 2, 3, 7` there is a radial
Schwartz function `f` on `ℝⁿ` with `𝓕 f ≥ 0` such that the sum of `f (√λ / 2π)` over the eigenvalues
`λ = l (l + n - 1)` of `Δ` on the unit sphere `Sⁿ`, with multiplicity, is negative. The other side
`V 𝓕 f 0` of the inequality of Theorem 3.1 is `≥ 0`. Nothing is assumed.

The function is `f = e^{-ε|x|²} b`, where `b` is the Fourier transform of the image under the
projection `ℝ^{2k+1} → ℝⁿ` of the uniform measure of the ball of radius `4π`; `4π` is the length of
the closed geodesics, run through twice. With `κ = √λ` one has `4πκ = 2π (2l + n - 1) + O(1/l)`, so
`cos (4πκ) → 1`, and `b` is `-c κ^{-(k+1)} cos (4πκ)` up to smaller terms, with `c > 0` for `k = 1`
and for `k = 5`. The multiplicity of `λ` grows like `l^{n-1}`. If `k + 1 ≤ n`, the sum of the
terms without the factor `e^{-ε|x|²}` diverges to `-∞`, so the sum is negative for small `ε`.
This argument is different from the computation of the paper, which uses narrow bumps.

## Main statements

* `exists_sphere_sum_neg_of_weight`: the argument, for any `n` and `k` with `n ≤ 2k + 1`,
  `k + 1 ≤ n` and a condition on the integral over the slices.
* `exists_sphere_sum_neg_two`, `exists_sphere_sum_neg_three`, `exists_sphere_sum_neg_seven`,
  `not_trace_inequality_sphere`.
* `sphereEigenspace_eq_bot`, `sphereEigenspace_complete`: the numbers `l (l + n - 1)` are the whole
  spectrum.
-/

open MeasureTheory Module Filter Set Metric Real MetricMeasure
open scoped Topology SchwartzMap FourierTransform ComplexOrder

namespace FlatOrbifold

/-! ### The spectrum of the sphere -/

/-- There are no other eigenvalues than `l (l + n - 1)`. -/
theorem sphereEigenspace_eq_bot {n : ℕ} {μ : ℝ} (h : ∀ l : ℕ, μ ≠ l * (l + n - 1)) :
    sphereEigenspace n μ = ⊥ := by
  rw [sphereEigenspace_eq]
  refine SphericalHarmonics.eigenspace_eq_bot fun l hl => h l ?_
  rw [hl, Fintype.card_fin]
  push_cast
  ring

/-- The eigenfunctions are complete. -/
theorem sphereEigenspace_complete {n : ℕ} (hn : 1 ≤ n) {u : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hu : ContinuousOn u (sphere 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ ⨆ μ, sphereEigenspace n μ, ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ‖u x - v x‖ < ε := by
  obtain ⟨v, hv, h⟩ := SphericalHarmonics.exists_mem_iSup_near hu hε
  refine ⟨v, (iSup_le fun k => ?_ : _ ≤ ⨆ μ, sphereEigenspace n μ) hv, h⟩
  rw [← sphereEigenspace_eq_harmonicSpace hn k]
  exact le_iSup (sphereEigenspace n) _

/-- The multiplicity of the eigenvalue `l (l + n - 1)` on `Sⁿ`. -/
noncomputable def sphereMult (n l : ℕ) : ℕ := finrank ℂ (sphereEigenspace n (l * (l + n - 1)))

/-- An upper bound for the multiplicity. -/
theorem sphereMult_le {n : ℕ} (hn : 1 ≤ n) (l : ℕ) : sphereMult n l ≤ (n + 1).multichoose l := by
  rw [sphereMult, sphereEigenspace_eq_harmonicSpace hn, SphericalHarmonics.finrank_harmonicSpace]
  rcases lt_or_ge l 2 with hl | hl
  · exact ((HarmonicPolynomial.finrank_harmonic_of_lt hl).trans (by rw [Fintype.card_fin])).le
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
    have h := HarmonicPolynomial.finrank_harmonic_add (K := ℂ) (ι := Fin (n + 1)) k
    rw [Fintype.card_fin] at h
    omega

/-- A lower bound for the multiplicity. -/
theorem multichoose_le_sphereMult {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    n.multichoose l ≤ sphereMult n l := by
  rw [sphereMult, sphereEigenspace_eq_harmonicSpace hn, SphericalHarmonics.finrank_harmonicSpace]
  rcases lt_or_ge l 2 with hl | hl
  · rw [HarmonicPolynomial.finrank_harmonic_of_lt hl, Fintype.card_fin]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | rfl
    · obtain rfl : l = 0 := by omega
      simp
    · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
    have h := HarmonicPolynomial.finrank_harmonic_add (K := ℂ) (ι := Fin (n + 1)) k
    rw [Fintype.card_fin] at h
    have h1 : (n + 1).multichoose (k + 2) = n.multichoose (k + 2) + (n + 1).multichoose (k + 1) :=
      Nat.multichoose_succ_succ n (k + 1)
    have h2 : (n + 1).multichoose (k + 1) = n.multichoose (k + 1) + (n + 1).multichoose k :=
      Nat.multichoose_succ_succ n k
    omega

/-- The multiplicity grows like `l^{n-1}`. -/
theorem le_sphereMult {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    ((l : ℝ) + 1) ^ (n - 1) / (n - 1).factorial ≤ sphereMult n l := by
  have h1 : (l + 1) ^ (n - 1) ≤ (n - 1).factorial * n.multichoose l := by
    rw [Nat.multichoose_eq, show n + l - 1 = l + (n - 1) by omega, Nat.choose_symm_add,
      ← Nat.ascFactorial_eq_factorial_mul_choose]
    exact Nat.pow_succ_le_ascFactorial (l + 1) (n - 1)
  rw [div_le_iff₀ (by positivity)]
  calc ((l : ℝ) + 1) ^ (n - 1) ≤ (n - 1).factorial * n.multichoose l := by exact_mod_cast h1
    _ ≤ (n - 1).factorial * sphereMult n l := by
      gcongr
      exact multichoose_le_sphereMult hn l
    _ = _ := mul_comm _ _

/-- The multiplicity is at most `(n (l + 1))ⁿ`. -/
theorem sphereMult_le_pow {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    (sphereMult n l : ℝ) ≤ (n * (l + 1)) ^ n := by
  have h1 : (n + 1).multichoose l ≤ (n * (l + 1)) ^ n := by
    rw [Nat.multichoose_eq, show n + 1 + l - 1 = l + n by omega, Nat.choose_symm_add]
    refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _)
    nlinarith
  calc (sphereMult n l : ℝ) ≤ (n + 1).multichoose l := by exact_mod_cast sphereMult_le hn l
    _ ≤ _ := by exact_mod_cast h1

/-! ### Sums which diverge to `-∞` -/

/-- If `a l ≤ -c / (l + 1)` for large `l`, the sum of `a l e^{-δ μ l}` is negative for small `δ`. -/
theorem exists_tsum_mul_exp_neg {a μ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : ∀ᶠ l : ℕ in atTop, a l ≤ -(c / (l + 1)))
    (hs : ∀ δ : ℝ, 0 < δ → Summable fun l => a l * rexp (-(δ * μ l))) :
    ∃ δ : ℝ, 0 < δ ∧ ∑' l, a l * rexp (-(δ * μ l)) < 0 := by
  obtain ⟨L, hL⟩ := eventually_atTop.1 ha
  -- a negative partial sum
  obtain ⟨N, hN, hneg⟩ : ∃ N, L ≤ N ∧ ∑ l ∈ Finset.range N, a l < 0 := by
    set K := ∑ l ∈ Finset.range L, a l + c * ∑ l ∈ Finset.range L, 1 / ((l : ℝ) + 1) with hK
    obtain ⟨N, h1, h2⟩ := ((tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
      (K / c)).and (eventually_ge_atTop L)).exists
    refine ⟨N, h2, ?_⟩
    rw [div_lt_iff₀ hc] at h1
    have h3 : ∑ l ∈ Finset.Ico L N, a l ≤ -(c * ∑ l ∈ Finset.Ico L N, 1 / ((l : ℝ) + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun l hl => (hL l (Finset.mem_Ico.1 hl).1).trans_eq ?_
      ring
    have h4 := Finset.sum_range_add_sum_Ico a h2
    have h5 := Finset.sum_range_add_sum_Ico (fun l : ℕ => 1 / ((l : ℝ) + 1)) h2
    rw [← h5] at h1
    rw [← h4]
    linarith
  -- small `δ`
  have h1 : Tendsto (fun δ : ℝ => ∑ l ∈ Finset.range N, a l * rexp (-(δ * μ l))) (𝓝[>] 0)
      (𝓝 (∑ l ∈ Finset.range N, a l)) := by
    have h2 : Continuous fun δ : ℝ => ∑ l ∈ Finset.range N, a l * rexp (-(δ * μ l)) := by
      fun_prop
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h3
  obtain ⟨δ, h2, h3⟩ := ((h1.eventually_lt_const hneg).and self_mem_nhdsWithin).exists
  refine ⟨δ, h3, ?_⟩
  rw [← (hs δ h3).sum_add_tsum_nat_add N]
  have h4 : ∑' l, a (l + N) * rexp (-(δ * μ (l + N))) ≤ 0 := by
    refine tsum_nonpos fun l => mul_nonpos_of_nonpos_of_nonneg ?_ (exp_pos _).le
    refine (hL (l + N) (by omega)).trans (neg_nonpos.2 (by positivity))
  linarith

/-! ### The frequencies -/

/-- The number `√λ` for the eigenvalue `λ = l (l + n - 1)`. -/
noncomputable def sphereFreq (n l : ℕ) : ℝ := √(l * (l + n - 1))

/-- The square of `√λ`. -/
theorem sphereFreq_sq {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    sphereFreq n l ^ 2 = l * (l + n - 1) := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.sq_sqrt (mul_nonneg (by positivity) (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]))

/-- `√λ ≥ 0`. -/
theorem sphereFreq_nonneg (n l : ℕ) : 0 ≤ sphereFreq n l := Real.sqrt_nonneg _

/-- `l ≤ √λ`. -/
theorem le_sphereFreq {n : ℕ} (hn : 1 ≤ n) (l : ℕ) : (l : ℝ) ≤ sphereFreq n l := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]

/-- `√λ ≤ l + (n - 1) / 2`. -/
theorem sphereFreq_le {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    sphereFreq n l ≤ l + ((n : ℝ) - 1) / 2 := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

/-- `4π √λ` is close to a multiple of `2π`: the cosine is at least `1/2` for large `l`. -/
theorem half_le_cos_sphereFreq {n : ℕ} (hn : 1 ≤ n) {l : ℕ} (hl : 1 ≤ l)
    (h : π * ((n : ℝ) - 1) ^ 2 ≤ l) : 1 / 2 ≤ cos (sphereFreq n l * (4 * π)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h1 := le_sphereFreq hn l
  have h2 := sphereFreq_le hn l
  have h3 := sphereFreq_sq hn l
  set κ := sphereFreq n l
  set y := 4 * π * (l + ((n : ℝ) - 1) / 2 - κ) with hy
  have hy0 : 0 ≤ y := mul_nonneg (by positivity) (by linarith)
  have h4 : (l + ((n : ℝ) - 1) / 2 - κ) * (l + ((n : ℝ) - 1) / 2 + κ) = ((n : ℝ) - 1) ^ 2 / 4 := by
    linear_combination -h3
  have hy1 : y ≤ 1 := by
    have h5 : (l + ((n : ℝ) - 1) / 2 - κ) * l ≤ ((n : ℝ) - 1) ^ 2 / 4 := by
      rw [← h4]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : y * l ≤ 1 * l := by
      calc y * l = 4 * π * ((l + ((n : ℝ) - 1) / 2 - κ) * l) := by rw [hy]; ring
        _ ≤ 4 * π * (((n : ℝ) - 1) ^ 2 / 4) := by gcongr
        _ ≤ 1 * l := by linarith
    exact le_of_mul_le_mul_right h6 (by linarith)
  have h7 : κ * (4 * π) = ((2 * l + (n - 1) : ℕ) : ℝ) * (2 * π) - y := by
    rw [hy]
    push_cast [Nat.cast_sub hn]
    ring
  rw [h7, Real.cos_nat_mul_two_pi_sub]
  have h8 := Real.one_sub_sq_div_two_le_cos (x := y)
  nlinarith

/-! ### The test function -/

/-- An isometric embedding of `ℝⁿ` in `ℝᵐ`. -/
theorem exists_isometric_embedding {n m : ℕ} (h : n ≤ m) :
    Nonempty (EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin m) := fun i => EuclideanSpace.basisFun (Fin m) ℝ
    (Fin.castLE h i)
  have hv : Orthonormal ℝ v :=
    (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.comp _ (Fin.castLE_injective h)
  refine ⟨(b.toBasis.constr ℝ v).isometryOfOrthonormal (v := b.toBasis) ?_ ?_⟩
  · simp
  · have : (b.toBasis.constr ℝ v) ∘ b.toBasis = v := funext fun i => by simp
    rwa [this]

/-- The integral over the slices of the ball of radius `4π` in `ℝ^{2k+1}`. -/
noncomputable def sliceIntegral (k : ℕ) (κ : ℝ) : ℝ :=
  ∫ s in -(4 * π)..4 * π, ((4 * π) ^ 2 - s ^ 2) ^ k * cos (κ * s)

/-- **The test function**: a radial Schwartz function on `ℝⁿ` with a Fourier transform `≥ 0`, which
is `b κ e^{-δκ²}` at the points of norm `κ / 2π`. -/
theorem exists_testFunction {n k : ℕ} (hk : n ≤ 2 * k + 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ (∀ x, 0 ≤ 𝓕 f x) ∧
      ∀ e, ‖e‖ = 1 → ∀ κ : ℝ, 0 ≤ κ → f ((κ / (2 * π)) • e) =
        ((omega (2 * k) * sliceIntegral k κ * rexp (-(δ * κ ^ 2)) : ℝ) : ℂ) := by
  obtain ⟨T⟩ := exists_isometric_embedding hk
  set c : ℝ := √(4 * π * δ) with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c ^ 2 = 4 * π * δ := Real.sq_sqrt (by positivity)
  let g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.dilate c hc0.ne' (SchwartzMap.gaussian (EuclideanSpace ℝ (Fin n)))
  have hg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ 𝓕 g x := by
    rw [SchwartzMap.fourier_dilate hc0, SchwartzMap.fourier_gaussian, SchwartzMap.gaussian_apply]
    exact smul_nonneg (by positivity) (Complex.zero_le_real.2 (exp_pos _).le)
  have hR : (0 : ℝ) ≤ 4 * π := by positivity
  have hμ : ∀ᵐ v ∂((volume : Measure (EuclideanSpace ℝ (Fin (2 * k + 1)))).restrict
      (closedBall 0 (4 * π))), ‖v‖ ≤ 4 * π := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with v hv
    exact mem_closedBall_zero_iff.1 hv
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin (2 * k + 1)))).restrict
      (closedBall 0 (4 * π))) := isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hf (x : EuclideanSpace ℝ (Fin n)) : PositiveDefinite.mulCharInt
      ((volume : Measure (EuclideanSpace ℝ (Fin (2 * k + 1)))).restrict (closedBall 0 (4 * π)))
      T.toContinuousLinearMap g x = ((omega (2 * k) * sliceIntegral k (2 * π * ‖x‖) *
        rexp (-(π * (c * ‖x‖) ^ 2)) : ℝ) : ℂ) := by
    rw [PositiveDefinite.mulCharInt_apply hμ, BallTransform.charInt_closedBall k _ hR,
      SchwartzMap.dilate_apply, SchwartzMap.gaussian_apply, norm_smul,
      Real.norm_of_nonneg hc0.le, sliceIntegral]
    push_cast
    rfl
  refine ⟨_, fun x y h => ?_, PositiveDefinite.fourier_mulCharInt_nonneg hμ
    T.toContinuousLinearMap hg, fun e he κ hκ => ?_⟩
  · rw [hf, hf, h]
  · have h1 : ‖(κ / (2 * π)) • e‖ = κ / (2 * π) := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
    rw [hf, h1]
    congr 4
    · field_simp
    · rw [mul_pow, hc2]
      field_simp
      ring

/-- **The argument.** Let `n ≤ 2k + 1` and `k + 1 ≤ n`, and suppose that the integral
`∫_{-t}^{t} (t² - x²)^k cos x dx` is at most `-c t^k` for all large `t` with `cos t ≥ 1/2`. Then the
inequality of Theorem 3.1 fails on the unit sphere `Sⁿ`: there is a radial Schwartz function `f` on
`ℝⁿ` with `𝓕 f ≥ 0` for which the sum of `f (√λ / 2π)` over the spectrum of `Δ` is negative. -/
theorem exists_sphere_sum_neg_of_weight {n k : ℕ} (hk : n ≤ 2 * k + 1) (hn : k + 1 ≤ n) {c t₀ : ℝ}
    (hc : 0 < c) (h : ∀ t, t₀ ≤ t → 1 / 2 ≤ cos t →
      ∫ x in -t..t, (t ^ 2 - x ^ 2) ^ k * cos x ≤ -(c * t ^ k)) :
    ∃ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ (∀ x, 0 ≤ 𝓕 f x) ∧
      ∀ e, ‖e‖ = 1 →
        Summable (fun l : ℕ => (sphereMult n l : ℂ) * f ((sphereFreq n l / (2 * π)) • e)) ∧
        ∑' l : ℕ, (sphereMult n l : ℂ) * f ((sphereFreq n l / (2 * π)) • e) < 0 := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hω := omega_pos (2 * k)
  let a : ℕ → ℝ := fun l => sphereMult n l * (omega (2 * k) * sliceIntegral k (sphereFreq n l))
  -- the terms are negative and not too small
  have ha : ∀ᶠ l : ℕ in atTop, a l ≤
      -(((omega (2 * k) * c * (4 * π) ^ k / (n - 1).factorial / n ^ n)) / (l + 1)) := by
    filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (π * ((n : ℝ) - 1) ^ 2), tendsto_natCast_atTop_atTop.eventually_ge_atTop t₀] with l h1 h2 h3
    have hl : (1 : ℝ) ≤ l := by exact_mod_cast h1
    have h4 := le_sphereFreq hn1 l
    have h5 := sphereFreq_le hn1 l
    have h6 := half_le_cos_sphereFreq hn1 h1 h2
    set κ := sphereFreq n l
    have hκ : 0 < κ := by linarith
    have h7 : t₀ ≤ κ * (4 * π) := by nlinarith [Real.pi_gt_three]
    have h8 := h _ h7 h6
    have h9 : κ ≤ n * (l + 1) := by nlinarith
    have h10 : 1 ≤ (n : ℝ) * (l + 1) := by nlinarith
    have h11 : sliceIntegral k κ ≤ -(c * (4 * π) ^ k / (n * (l + 1)) ^ n) := by
      rw [sliceIntegral, BallTransform.integral_weight_scale k _ hκ.ne']
      calc (κ ^ (2 * k + 1))⁻¹ * ∫ x in -(κ * (4 * π))..κ * (4 * π),
            ((κ * (4 * π)) ^ 2 - x ^ 2) ^ k * cos x
          ≤ (κ ^ (2 * k + 1))⁻¹ * -(c * (κ * (4 * π)) ^ k) := by gcongr
        _ = -(c * (4 * π) ^ k / κ ^ (k + 1)) := by
          field_simp
          ring
        _ ≤ _ := by
          have h12 : κ ^ (k + 1) ≤ (n * (l + 1) : ℝ) ^ n :=
            (pow_le_pow_left₀ hκ.le h9 _).trans (pow_le_pow_right₀ h10 hn)
          gcongr
    have h13 := le_sphereMult hn1 l
    calc a l ≤ sphereMult n l * (omega (2 * k) * -(c * (4 * π) ^ k / (n * (l + 1)) ^ n)) := by
          change sphereMult n l * (omega (2 * k) * sliceIntegral k κ) ≤ _
          gcongr
      _ = -(sphereMult n l * (omega (2 * k) * (c * (4 * π) ^ k / (n * (l + 1)) ^ n))) := by ring
      _ ≤ -(((l : ℝ) + 1) ^ (n - 1) / (n - 1).factorial *
            (omega (2 * k) * (c * (4 * π) ^ k / (n * (l + 1)) ^ n))) := by gcongr
      _ = _ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
          rw [Nat.add_sub_cancel, mul_pow ((m + 1 : ℕ) : ℝ), pow_succ ((l : ℝ) + 1)]
          field_simp
  -- convergence
  have hs (δ : ℝ) (hδ : 0 < δ) :
      Summable fun l => a l * rexp (-(δ * (sphereFreq n l) ^ 2)) := by
    obtain ⟨B, hB⟩ : ∃ B, ∀ κ, |sliceIntegral k κ| ≤ B := by
      refine ⟨((4 * π) ^ 2) ^ k * |4 * π - -(4 * π)|, fun κ => ?_⟩
      rw [← Real.norm_eq_abs, sliceIntegral]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hs
      have h1 : s ^ 2 ≤ (4 * π) ^ 2 := sq_le_sq' hs.1.le hs.2
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (by linarith)]
      calc ((4 * π) ^ 2 - s ^ 2) ^ k * ‖cos (κ * s)‖ ≤ ((4 * π) ^ 2 - s ^ 2) ^ k * 1 := by
            gcongr
            exact Real.abs_cos_le_one _
        _ ≤ ((4 * π) ^ 2) ^ k := by
            rw [mul_one]
            gcongr
            linarith [sq_nonneg s]
    have h1 := ((summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul n hδ)).mul_left
      ((n : ℝ) ^ n * (omega (2 * k) * B) * rexp δ)
    refine h1.of_norm_bounded fun l => ?_
    have h2 : (l : ℝ) ≤ sphereFreq n l ^ 2 := by
      rw [sphereFreq_sq hn1]
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp
      · have : (1 : ℝ) ≤ l := by exact_mod_cast hl
        nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_mul, Nat.abs_cast, abs_mul,
      abs_of_pos hω]
    calc sphereMult n l * (omega (2 * k) * |sliceIntegral k (sphereFreq n l)|) *
          rexp (-(δ * sphereFreq n l ^ 2))
        ≤ (n * (l + 1)) ^ n * (omega (2 * k) * B) * rexp (-(δ * l)) := by
          have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
          gcongr
          · exact sphereMult_le_pow hn1 l
          · exact hB _
      _ = _ := by
          rw [mul_pow, show -(δ * (l : ℝ)) = δ + -δ * ((l + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.exp_add]
          push_cast
          ring
  obtain ⟨δ, hδ, hneg⟩ := exists_tsum_mul_exp_neg (by positivity) ha hs
  obtain ⟨f, h1, h2, h3⟩ := exists_testFunction hk hδ
  refine ⟨f, h1, h2, fun e he => ?_⟩
  have h4 (l : ℕ) : (sphereMult n l : ℂ) * f ((sphereFreq n l / (2 * π)) • e) =
      ((a l * rexp (-(δ * sphereFreq n l ^ 2)) : ℝ) : ℂ) := by
    rw [h3 e he _ (sphereFreq_nonneg n l)]
    simp only [a]
    push_cast
    ring
  simp only [h4]
  refine ⟨Complex.ofRealCLM.summable (hs δ hδ), ?_⟩
  rw [← Complex.ofReal_tsum]
  exact_mod_cast hneg

/-! ### The three spheres -/

/-- The condition for `k = 1`. -/
theorem weight_one_le (t : ℝ) (ht : 4 ≤ t) (h : 1 / 2 ≤ cos t) :
    ∫ x in -t..t, (t ^ 2 - x ^ 2) ^ 1 * cos x ≤ -(1 * t ^ 1) := by
  rw [BallTransform.integral_weight_one]
  nlinarith [Real.sin_le_one t]

/-- The condition for `k = 5`. -/
theorem weight_five_le (t : ℝ) (ht : 100 ≤ t) (h : 1 / 2 ≤ cos t) :
    ∫ x in -t..t, (t ^ 2 - x ^ 2) ^ 5 * cos x ≤ -(1 * t ^ 5) := by
  rw [BallTransform.integral_weight_five]
  have h1 : 10000 ≤ t ^ 2 := by nlinarith
  have h2 : 115200 * (t ^ 4 - 28 * t ^ 2 + 63) * sin t ≤ 115200 * t ^ 4 := by
    have h3 : 0 ≤ t ^ 4 - 28 * t ^ 2 + 63 := by nlinarith
    calc 115200 * (t ^ 4 - 28 * t ^ 2 + 63) * sin t ≤ 115200 * (t ^ 4 - 28 * t ^ 2 + 63) * 1 := by
          gcongr
          exact Real.sin_le_one t
      _ ≤ _ := by linarith
  have h4 : 7680 * t * (t ^ 4 / 2) * (1 / 2) ≤
      7680 * t * (t ^ 4 - 105 * t ^ 2 + 945) * cos t := by
    have h5 : t ^ 4 / 2 ≤ t ^ 4 - 105 * t ^ 2 + 945 := by nlinarith
    have h6 : 0 ≤ t ^ 4 - 105 * t ^ 2 + 945 := le_trans (by positivity) h5
    gcongr
  have h7 : 100 * t ^ 4 ≤ t ^ 5 := by
    rw [pow_succ' t 4]
    gcongr
  have h8 : 7680 * t * (t ^ 4 / 2) * (1 / 2) = 1920 * t ^ 5 := by ring
  have h9 : 0 ≤ t ^ 5 := by positivity
  linarith

/-- **`S²`.** -/
theorem exists_sphere_sum_neg_two : ∃ f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
    (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ (∀ x, 0 ≤ 𝓕 f x) ∧ ∀ e, ‖e‖ = 1 →
      Summable (fun l : ℕ => (sphereMult 2 l : ℂ) * f ((sphereFreq 2 l / (2 * π)) • e)) ∧
      ∑' l : ℕ, (sphereMult 2 l : ℂ) * f ((sphereFreq 2 l / (2 * π)) • e) < 0 :=
  exists_sphere_sum_neg_of_weight (k := 1) (by norm_num) (by norm_num) one_pos weight_one_le

/-- **`S³`.** -/
theorem exists_sphere_sum_neg_three : ∃ f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
    (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ (∀ x, 0 ≤ 𝓕 f x) ∧ ∀ e, ‖e‖ = 1 →
      Summable (fun l : ℕ => (sphereMult 3 l : ℂ) * f ((sphereFreq 3 l / (2 * π)) • e)) ∧
      ∑' l : ℕ, (sphereMult 3 l : ℂ) * f ((sphereFreq 3 l / (2 * π)) • e) < 0 :=
  exists_sphere_sum_neg_of_weight (k := 1) (by norm_num) (by norm_num) one_pos weight_one_le

/-- **`S⁷`.** -/
theorem exists_sphere_sum_neg_seven : ∃ f : 𝓢(EuclideanSpace ℝ (Fin 7), ℂ),
    (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ (∀ x, 0 ≤ 𝓕 f x) ∧ ∀ e, ‖e‖ = 1 →
      Summable (fun l : ℕ => (sphereMult 7 l : ℂ) * f ((sphereFreq 7 l / (2 * π)) • e)) ∧
      ∑' l : ℕ, (sphereMult 7 l : ℂ) * f ((sphereFreq 7 l / (2 * π)) • e) < 0 :=
  exists_sphere_sum_neg_of_weight (k := 5) (by norm_num) (by norm_num) one_pos weight_five_le

/-- **The inequality of Theorem 3.1 is false on `S²`, `S³` and `S⁷`**: for each of them there is a
radial Schwartz function `f` on `ℝⁿ` with `𝓕 f ≥ 0` for which the sum of `f (√λ / 2π)` over the
eigenvalues of `Δ`, with multiplicity, is negative, although `V 𝓕 f 0 ≥ 0`. -/
theorem not_trace_inequality_sphere {n : ℕ} (hn : n = 2 ∨ n = 3 ∨ n = 7) :
    ∃ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ (∀ x, 0 ≤ 𝓕 f x) ∧
      ∀ e, ‖e‖ = 1 → ∑' l : ℕ, (finrank ℂ (sphereEigenspace n (l * (l + n - 1))) : ℂ) *
        f ((√(l * (l + n - 1)) / (2 * π)) • e) < 0 ∧
          0 ≤ ((vol n (RoundSphere n)).real univ : ℂ) * 𝓕 f 0 := by
  obtain ⟨f, h1, h2, h3⟩ : ∃ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧
      (∀ x, 0 ≤ 𝓕 f x) ∧ ∀ e, ‖e‖ = 1 →
        Summable (fun l : ℕ => (sphereMult n l : ℂ) * f ((sphereFreq n l / (2 * π)) • e)) ∧
        ∑' l : ℕ, (sphereMult n l : ℂ) * f ((sphereFreq n l / (2 * π)) • e) < 0 := by
    rcases hn with rfl | rfl | rfl
    exacts [exists_sphere_sum_neg_two, exists_sphere_sum_neg_three, exists_sphere_sum_neg_seven]
  exact ⟨f, h1, h2, fun e he => ⟨(h3 e he).2,
    mul_nonneg (Complex.zero_le_real.2 measureReal_nonneg) (h2 0)⟩⟩

end FlatOrbifold
