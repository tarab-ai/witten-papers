/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.SphericalHarmonics
import Geomlib.Fourier.RadialThree
import LeanHidden.Three.CheegerYau
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The unit sphere `S³`

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Remark 3.8. On `S³` the operator `√(Δ + 1)` has
the eigenvalues `k = 1, 2, …` with the multiplicity `k²`, and Poisson's formula gives a formula for
the sum of `f (k / 2π)` over this spectrum. For a suitable `f` with `𝓕 f ≥ 0` and `𝓕 f 0 = 0` the
sum is negative, so the inequality of Theorem 3.1 does not hold on `S³`. For a centred Gaussian it
holds on every closed manifold with `Ric ≥ 0`.

The spherical harmonics and the formula in dimension `3` are in `geomlib`
(`Geomlib/Analysis/SphericalHarmonics.lean`, `Geomlib/Fourier/RadialThree.lean`).

## Main statements

* `finrank_sphereEigenspace_three`, `sphereEigenspace_three_eq_bot`,
  `sphereEigenspace_three_complete`: the spectrum of `S³`.
* `hasSum_sphere`: the formula of Remark 3.8.
* `exists_sphere_sum_neg`: the negative sum.
* `volume_mul_gaussian_le`: centred Gaussians.
-/

open MeasureTheory Module Filter Set Metric Real MetricMeasure ThreePoints
open scoped Topology SchwartzMap FourierTransform Laplacian ComplexOrder

universe w

namespace FlatOrbifold

/-- The eigenspace of the Laplace operator of the unit sphere: functions `u` such that the extension
`u (x / |x|)`, constant on the rays, is of class `C²` outside `0` and satisfies `-Δ u = μ u` on the
sphere. (For such an extension the Laplace operator of `ℝ^{n+1}` is that of the sphere there.) -/
noncomputable def sphereEigenspace (n : ℕ) (μ : ℝ) :
    Submodule ℂ (EuclideanSpace ℝ (Fin (n + 1)) → ℂ) where
  carrier := {u | (∀ x ≠ 0, u x = u ((1 / ‖x‖) • x)) ∧ u 0 = 0 ∧ ContDiffOn ℝ 2 u {0}ᶜ ∧
    ∀ x, ‖x‖ = 1 → -(Δ u) x = μ * u x}
  add_mem' := by
    simp only [one_div]
    exact (SphericalHarmonics.eigenspace ℂ (Fin (n + 1)) μ).add_mem'
  zero_mem' := by
    simp only [one_div]
    exact (SphericalHarmonics.eigenspace ℂ (Fin (n + 1)) μ).zero_mem'
  smul_mem' := by
    simp only [one_div]
    exact (SphericalHarmonics.eigenspace ℂ (Fin (n + 1)) μ).smul_mem'

theorem sphereEigenspace_eq (n : ℕ) (μ : ℝ) :
    sphereEigenspace n μ = SphericalHarmonics.eigenspace ℂ (Fin (n + 1)) μ := by
  ext u
  change (_ ∧ _) ↔ (_ ∧ _)
  simp only [one_div]
  rfl

/-- The spherical harmonics of degree `k` on `Sⁿ`, `n ≥ 1`. -/
theorem sphereEigenspace_eq_harmonicSpace {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    sphereEigenspace n (k * (k + n - 1)) = SphericalHarmonics.harmonicSpace ℂ (Fin (n + 1)) k := by
  rw [← SphericalHarmonics.eigenspace_eq_harmonicSpace (by simpa using hn), sphereEigenspace_eq]
  congr 1
  rw [Fintype.card_fin]
  push_cast
  ring

/-- On the unit sphere `S³` the operator `√(Δ + 1)` has the eigenvalues `k = 1, 2, …` with the
multiplicity `k²`. -/
theorem finrank_sphereEigenspace_three (k : ℕ) (hk : 1 ≤ k) :
    finrank ℂ (sphereEigenspace 3 (k ^ 2 - 1)) = k ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h : (((j + 1 : ℕ) : ℝ) ^ 2 - 1) = j * (j + (3 : ℕ) - 1) := by push_cast; ring
  rw [h, sphereEigenspace_eq_harmonicSpace (by norm_num), SphericalHarmonics.finrank_harmonicSpace,
    HarmonicPolynomial.finrank_harmonic_four (by simp)]

/-- There are no other eigenvalues. -/
theorem sphereEigenspace_three_eq_bot {μ : ℝ} (h : ¬ ∃ k : ℕ, 1 ≤ k ∧ μ = k ^ 2 - 1) :
    sphereEigenspace 3 μ = ⊥ := by
  rw [sphereEigenspace_eq]
  refine SphericalHarmonics.eigenspace_eq_bot fun k hk => h ⟨k + 1, by omega, ?_⟩
  rw [hk]
  simp
  ring

/-- The eigenfunctions are complete. -/
theorem sphereEigenspace_three_complete {u : EuclideanSpace ℝ (Fin 4) → ℂ}
    (hu : ContinuousOn u (sphere 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ ⨆ μ, sphereEigenspace 3 μ, ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖u x - v x‖ < ε := by
  obtain ⟨v, hv, h⟩ := SphericalHarmonics.exists_mem_iSup_near hu hε
  refine ⟨v, (iSup_le fun k => ?_ : _ ≤ ⨆ μ, sphereEigenspace 3 μ) hv, h⟩
  rw [← sphereEigenspace_eq_harmonicSpace (n := 3) (by norm_num) k]
  exact le_iSup (sphereEigenspace 3) _

/-- **The formula of Remark 3.8.** `Φ ρ = 𝓕 f (ρ • e)` is the function `φ`, extended to an even
function on `ℝ`, and `2 π²` is the volume of `S³`. -/
theorem hasSum_sphere {f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)} (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y)
    {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) {Φ : ℝ → ℂ} (hΦ : ∀ ρ, Φ ρ = 𝓕 f (ρ • e)) :
    HasSum (fun k : ℕ => (k + 1 : ℂ) ^ 2 * f (((k + 1) / (2 * π) : ℝ) • e))
      (2 * π ^ 2 * (Φ 0 + 2 * ∑' l : ℕ,
        (Φ (2 * π * (l + 1)) + 2 * π * (l + 1) * deriv Φ (2 * π * (l + 1))))) :=
  RadialThree.hasSum_sq_mul hf he hΦ

/-- A bump function on `ℝ` around `0` with the radii `1/2` and `1`. -/
private noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private theorem bump_eq_zero {s : ℝ} (hs : 1 ≤ |s|) : bump s = 0 :=
  bump.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])

/-- At some point of `(0, 1)` the bump function decreases so fast that `χ + 2π χ' < 0`. -/
private theorem exists_bump_add_deriv_neg :
    ∃ y ∈ Ioo (0 : ℝ) 1, bump y + 2 * π * deriv bump y < 0 := by
  have hd (y : ℝ) : HasDerivAt bump (deriv bump y) y :=
    ((bump.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt
  have hg (y : ℝ) : HasDerivAt (fun y => exp (y / (2 * π)) * bump y)
      (exp (y / (2 * π)) * (1 / (2 * π)) * bump y + exp (y / (2 * π)) * deriv bump y) y :=
    (((hasDerivAt_id y).div_const (2 * π)).exp).mul (hd y)
  obtain ⟨y, hy, h⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (continuous_iff_continuousAt.2 fun y => (hg y).continuousAt).continuousOn fun y _ => hg y
  refine ⟨y, hy, ?_⟩
  have h0 : bump (0 : ℝ) = 1 := bump.one_of_mem_closedBall (mem_closedBall_self bump.rIn_pos.le)
  rw [h0, bump_eq_zero (s := 1) (by simp)] at h
  have h1 : 0 < exp (y / (2 * π)) := exp_pos _
  have h2 : exp (y / (2 * π)) * (bump y + 2 * π * deriv bump y) = -(2 * π) := by
    simp only [mul_zero, zero_div, exp_zero, one_mul, zero_sub, sub_zero, div_one] at h
    have : (2 * π) ≠ 0 := by positivity
    field_simp at h ⊢
    linarith
  have h3 : exp (y / (2 * π)) * (bump y + 2 * π * deriv bump y) < 0 := by
    rw [h2]
    linarith [Real.pi_pos]
  nlinarith

/-- **Remark 3.8.** The inequality of Theorem 3.1 fails on `S³` for a suitable `f`. -/
theorem exists_sphere_sum_neg : ∃ f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
    (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ (∀ x, 0 ≤ 𝓕 f x) ∧ 𝓕 f 0 = 0 ∧ ∀ e, ‖e‖ = 1 →
      ∑' k : ℕ, (finrank ℂ (sphereEigenspace 3 ((k + 1) ^ 2 - 1)) : ℂ) *
        f (((k + 1) / (2 * π) : ℝ) • e) < 0 := by
  obtain ⟨y, ⟨hy0, hy1⟩, hy⟩ := exists_bump_add_deriv_neg
  have hπ := Real.pi_gt_three
  -- the Fourier transform
  let φ : EuclideanSpace ℝ (Fin 3) → ℂ := fun x => ((bump (‖x‖ - 2 * π + y) : ℝ) : ℂ)
  have hφ1 : ContDiff ℝ (⊤ : ℕ∞) φ := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) one_pos] with x hx
      rw [mem_ball_zero_iff] at hx
      simp only [φ]
      rw [bump_eq_zero, Complex.ofReal_zero]
      rw [abs_of_neg (by linarith)]
      linarith
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (bump.contDiff.contDiffAt.comp x
        (((contDiffAt_norm ℝ hx).sub contDiffAt_const).add contDiffAt_const))
  have hφ2 : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 (2 * π + 1)) fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    simp only [φ]
    rw [bump_eq_zero, Complex.ofReal_zero]
    rw [abs_of_pos (by linarith)]
    linarith
  let g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := hφ2.toSchwartzMap hφ1
  have hg (x : EuclideanSpace ℝ (Fin 3)) : 𝓕 (𝓕⁻ g) x = φ x := by
    rw [FourierTransform.fourier_fourierInv_eq]
    rfl
  have hf : ∀ x y, ‖x‖ = ‖y‖ → (𝓕⁻ g) x = (𝓕⁻ g) y := by
    intro x y h
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
    refine RadialThree.fourier_eq_of_norm_eq (fun x y h => ?_) (by rw [norm_neg, norm_neg, h])
    change φ x = φ y
    simp only [φ, h]
  refine ⟨𝓕⁻ g, hf, fun x => ?_, ?_, fun e he => ?_⟩
  · rw [hg]
    exact Complex.zero_le_real.2 bump.nonneg
  · rw [hg]
    simp only [φ, norm_zero]
    rw [bump_eq_zero, Complex.ofReal_zero]
    rw [abs_of_neg (by linarith)]
    linarith
  · let Φ : ℝ → ℂ := fun ρ => φ (ρ • e)
    have h1 := (hasSum_sphere hf he (Φ := Φ) fun ρ => (hg _).symm).tsum_eq
    have hfin (k : ℕ) : (finrank ℂ (sphereEigenspace 3 (((k : ℝ) + 1) ^ 2 - 1)) : ℂ) =
        (k + 1 : ℂ) ^ 2 := by
      have := finrank_sphereEigenspace_three (k + 1) (by omega)
      rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, this]
      push_cast
      rfl
    simp only [hfin]
    rw [h1]
    -- the values of `Φ` and of its derivative
    have hΦ (ρ : ℝ) (hρ : 0 < ρ) : Φ =ᶠ[𝓝 ρ] fun ρ => ((bump (ρ - 2 * π + y) : ℝ) : ℂ) := by
      filter_upwards [lt_mem_nhds hρ] with ρ hρ
      simp only [Φ, φ, norm_smul, he, mul_one, Real.norm_of_nonneg hρ.le]
    have hΦd (ρ : ℝ) (hρ : 0 < ρ) : deriv Φ ρ = ((deriv bump (ρ - 2 * π + y) : ℝ) : ℂ) := by
      rw [(hΦ ρ hρ).deriv_eq]
      have h2 : HasDerivAt bump (deriv bump (ρ - 2 * π + y)) (ρ - 2 * π + y) :=
        ((bump.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      have h3 := h2.comp ρ (((hasDerivAt_id ρ).sub_const (2 * π)).add_const y)
      rw [mul_one] at h3
      exact h3.ofReal_comp.deriv
    have hΦv (ρ : ℝ) (hρ : 0 < ρ) : Φ ρ = ((bump (ρ - 2 * π + y) : ℝ) : ℂ) :=
      (hΦ ρ hρ).self_of_nhds
    have h0 : Φ 0 = 0 := by
      simp only [Φ, φ, zero_smul, norm_zero]
      rw [bump_eq_zero, Complex.ofReal_zero]
      rw [abs_of_neg (by linarith)]
      linarith
    have h2 : ∀ l : ℕ, l ≠ 0 →
        Φ (2 * π * (l + 1)) + 2 * π * (l + 1) * deriv Φ (2 * π * (l + 1)) = 0 := by
      intro l hl
      have h3 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hl
      have h4 : 0 < 2 * π * (l + 1) := by positivity
      have h5 : 2 ≤ 2 * π * (l + 1) - 2 * π + y := by nlinarith
      have h6 : deriv bump (2 * π * (l + 1) - 2 * π + y) = 0 := by
        have : bump =ᶠ[𝓝 (2 * π * (l + 1) - 2 * π + y)] fun _ => 0 := by
          filter_upwards [lt_mem_nhds (show 1 < 2 * π * (l + 1) - 2 * π + y by linarith)] with s hs
          exact bump_eq_zero (hs.le.trans (le_abs_self s))
        rw [this.deriv_eq, deriv_const]
      rw [hΦd _ h4, hΦv _ h4, h6,
        bump_eq_zero (le_trans (by linarith) (le_abs_self _))]
      simp
    rw [tsum_eq_single 0 h2, h0]
    have h3 : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 * π * (((0 : ℕ) : ℝ) + 1)) = 2 * π by simp, hΦd _ h3, hΦv _ h3,
      sub_self, zero_add, zero_add]
    have h4 : (2 * π ^ 2 * (2 * (((bump y : ℝ) : ℂ) + 2 * π * (((0 : ℕ) : ℂ) + 1) *
        ((deriv bump y : ℝ) : ℂ))) : ℂ) =
        ((2 * π ^ 2 * (2 * (bump y + 2 * π * deriv bump y)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h4]
    have h5 : 2 * π ^ 2 * (2 * (bump y + 2 * π * deriv bump y)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    exact_mod_cast h5

/-! ### Centred Gaussians -/

open scoped ENNReal

/-- The inequality of Cauchy and Schwarz on a set of finite measure. -/
theorem sq_integral_div_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {φ : X → ℝ} (h1 : Integrable φ μ) (h2 : Integrable (fun x => φ x ^ 2) μ) :
    (∫ x, φ x ∂μ) ^ 2 / μ.real univ ≤ ∫ x, φ x ^ 2 ∂μ := by
  rcases (measureReal_nonneg (μ := μ) (s := univ)).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    exact integral_nonneg fun _ => sq_nonneg _
  set I := ∫ x, φ x ∂μ
  have h3 : 0 ≤ ∫ x, (φ x - I / μ.real univ) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h4 : ∫ x, (φ x - I / μ.real univ) ^ 2 ∂μ =
      ∫ x, φ x ^ 2 ∂μ - 2 * (I / μ.real univ) * I + μ.real univ * (I / μ.real univ) ^ 2 := by
    have h5 (x : X) : (φ x - I / μ.real univ) ^ 2 =
        φ x ^ 2 - 2 * (I / μ.real univ) * φ x + (I / μ.real univ) ^ 2 := by ring
    simp only [h5]
    have h6 : Integrable (fun x => 2 * (I / μ.real univ) * φ x) μ := h1.const_mul _
    have h7 : Integrable (fun x => φ x ^ 2 - 2 * (I / μ.real univ) * φ x) μ := h2.sub h6
    rw [integral_add h7 (integrable_const _), integral_sub h2 h6, integral_const_mul,
      integral_const, smul_eq_mul]
  rw [h4] at h3
  have h5 : 2 * (I / μ.real univ) * I - μ.real univ * (I / μ.real univ) ^ 2 =
      I ^ 2 / μ.real univ := by
    field_simp
    ring
  linarith

theorem gaussian_nonneg' {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (r : ℝ) : 0 ≤ gaussian n τ r :=
  euclideanHeatKernel_nonneg n hτ r

theorem gaussian_le' {n : ℕ} {τ : ℝ} (hτ : 0 < τ) {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) :
    gaussian n τ s ≤ gaussian n τ r := euclideanHeatKernel_le_of_le n hτ hr h

/-- Remark 3.8, last part: for a centred Gaussian the inequality of Theorem 3.1 holds on every
closed manifold with `Ric ≥ 0`. The sum is written in `[0, ∞]`. -/
theorem volume_mul_gaussian_le {n : ℕ} {M : Type w}
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] (hM : IsClosedRicciNonneg n M)
    {φ : ℕ → M → ℝ} {l : ℕ → ℝ} (hφ : IsEigenbasis (vol n M) φ l) {τ : ℝ} (hτ : 0 < τ) :
    ENNReal.ofReal ((vol n M).real univ * gaussian n τ 0) ≤
      ∑' i, ENNReal.ofReal (exp (-(τ * l i))) := by
  have : CompactSpace M := hM.1
  set μ := vol n M with hμ
  rcases eq_or_ne (μ univ) ∞ with hinf | hfin
  · simp [measureReal_def, hinf]
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.2 hfin⟩
  rcases isEmpty_or_nonempty M with hne | hne
  · simp [measureReal_def, Measure.eq_zero_of_isEmpty μ]
  have hcont : Continuous (gaussian n τ) := continuous_euclideanHeatKernel n τ
  have hint (i : ℕ) : Integrable (φ i) μ := by
    obtain ⟨K, hK⟩ := hφ.lipschitz i
    exact hK.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 (i : ℕ) : Integrable (fun x => φ i x ^ 2) μ := by
    obtain ⟨K, hK⟩ := hφ.lipschitz i
    exact (hK.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- the estimate with a partition into sets of diameter `≤ ε`
  have key (ε : ℝ) (hε : 0 < ε) : ENNReal.ofReal (μ.real univ * gaussian n τ ε) ≤
      ∑' i, ENNReal.ofReal (exp (-(τ * l i))) := by
    let U (j : ℕ) : Set M := ball (TopologicalSpace.denseSeq M j) (ε / 2)
    let A : ℕ → Set M := disjointed U
    have hA (j : ℕ) : MeasurableSet (A j) :=
      MeasurableSet.disjointed (fun _ => measurableSet_ball) j
    have hAd : Pairwise (Function.onFun Disjoint A) := disjoint_disjointed U
    have hAU : ⋃ j, A j = univ := by
      rw [iUnion_disjointed]
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      exact (TopologicalSpace.denseRange_denseSeq M).exists_dist_lt x (half_pos hε)
    have hdist (j : ℕ) (y z : M) (hy : y ∈ A j) (hz : z ∈ A j) : dist y z ≤ ε := by
      have h1 : dist y (TopologicalSpace.denseSeq M j) < ε / 2 := disjointed_subset U j hy
      have h2 : dist z (TopologicalSpace.denseSeq M j) < ε / 2 := disjointed_subset U j hz
      linarith [dist_triangle_right y z (TopologicalSpace.denseSeq M j)]
    let c (i j : ℕ) : ℝ := (∫ x in A j, φ i x ∂μ) ^ 2 / μ.real (A j)
    have hc (i j : ℕ) : 0 ≤ c i j := div_nonneg (sq_nonneg _) measureReal_nonneg
    have h1 (j : ℕ) : μ (A j) * ENNReal.ofReal (gaussian n τ ε) ≤
        ∑' i, ENNReal.ofReal (exp (-(τ * l i)) * c i j) := by
      rcases (measureReal_nonneg (μ := μ) (s := A j)).eq_or_lt with h0 | h0
      · rw [← ofReal_measureReal (μ := μ) (s := A j), ← h0]
        simp
      set a : M → ℝ := (A j).indicator 1 with ha
      have ham : Measurable a := measurable_one.indicator (hA j)
      have ha0 (x : M) : 0 ≤ a x := indicator_nonneg (fun _ _ => zero_le_one) x
      have ha1 (x : M) : a x ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) x
      have h3 := cheegerYau n M hM φ l hφ a a ham ham ⟨1, fun x => ⟨ha0 x, ha1 x⟩⟩
        ⟨1, fun x => ⟨ha0 x, ha1 x⟩⟩ τ hτ
      have h4 (i : ℕ) : ∫ x, a x * φ i x ∂μ = ∫ x in A j, φ i x ∂μ := by
        rw [← integral_indicator (hA j)]
        refine integral_congr_ae (.of_forall fun x => ?_)
        by_cases hx : x ∈ A j <;> simp [ha, hx]
      have h5 : ∫ x, a x ∂μ = μ.real (A j) := by
        rw [ha, integral_indicator_one (hA j)]
      -- the left side
      have h6 (E : ℝ → ℝ) (hE : Continuous E) (hE1 : ∀ r, 0 ≤ E r) (hE2 : ∀ r, 0 ≤ r → E r ≤ E 0) :
          Integrable (fun p : M × M => a p.1 * a p.2 * E (dist p.1 p.2)) (μ.prod μ) := by
        refine Integrable.of_bound (C := E 0) ?_ (.of_forall fun p => ?_)
        · exact ((ham.comp measurable_fst).mul (ham.comp measurable_snd)).aestronglyMeasurable.mul
            (hE.comp (continuous_fst.dist continuous_snd)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (ha0 _) (ha0 _)) (hE1 _))]
          exact (mul_le_of_le_one_left (hE1 _) ((mul_le_of_le_one_left (ha0 _)
            (ha1 _)).trans (ha1 _))).trans (hE2 _ dist_nonneg)
      have h7 : μ.real (A j) ^ 2 * gaussian n τ ε ≤
          ∫ y, ∫ z, a y * a z * gaussian n τ (dist y z) ∂μ ∂μ := by
        have h8 := h6 (fun _ => gaussian n τ ε) continuous_const (fun _ => gaussian_nonneg' hτ _)
          fun _ _ => le_rfl
        have h9 := h6 (gaussian n τ) hcont (fun _ => gaussian_nonneg' hτ _)
          fun r hr => gaussian_le' hτ le_rfl hr
        have h10 : ∫ p : M × M, a p.1 * a p.2 * gaussian n τ ε ∂(μ.prod μ) =
            μ.real (A j) ^ 2 * gaussian n τ ε := by
          rw [integral_mul_const, integral_prod_mul, h5, sq]
        rw [← h10, ← integral_prod
          (f := fun p : M × M => a p.1 * a p.2 * gaussian n τ (dist p.1 p.2)) h9]
        refine integral_mono h8 h9 fun p => ?_
        by_cases hp1 : p.1 ∈ A j
        · by_cases hp2 : p.2 ∈ A j
          · exact mul_le_mul_of_nonneg_left (gaussian_le' hτ dist_nonneg (hdist j _ _ hp1 hp2))
              (mul_nonneg (ha0 _) (ha0 _))
          · simp [ha, hp2]
        · simp [ha, hp1]
      rw [← hμ] at h3
      simp only [h4] at h3
      have h8 : μ.real (A j) * gaussian n τ ε ≤ ∑' i, exp (-(τ * l i)) * c i j := by
        have h9 : ∑' i, exp (-(τ * l i)) * c i j = (∑' i, exp (-(τ * l i)) *
            (∫ x in A j, φ i x ∂μ) * ∫ x in A j, φ i x ∂μ) / μ.real (A j) := by
          rw [← tsum_div_const]
          refine tsum_congr fun i => ?_
          simp only [c]
          ring
        rw [h9, le_div_iff₀ h0]
        calc μ.real (A j) * gaussian n τ ε * μ.real (A j)
            = μ.real (A j) ^ 2 * gaussian n τ ε := by ring
          _ ≤ _ := h7.trans h3
      rw [← ofReal_measureReal (μ := μ) (s := A j), ← ENNReal.ofReal_mul measureReal_nonneg]
      refine (ENNReal.ofReal_le_ofReal h8).trans ?_
      by_cases hs : Summable fun i => exp (-(τ * l i)) * c i j
      · rw [ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (exp_pos _).le (hc i j)) hs]
      · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
        exact zero_le
    have h2 (i : ℕ) : ∑' j, ENNReal.ofReal (c i j) ≤ 1 := by
      calc ∑' j, ENNReal.ofReal (c i j)
          ≤ ∑' j, ∫⁻ x in A j, ENNReal.ofReal (φ i x ^ 2) ∂μ := by
            refine tsum_le_tsum fun j => ?_
            rw [← ofReal_integral_eq_lintegral_ofReal (hint2 i).integrableOn
              (.of_forall fun _ => sq_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := sq_integral_div_le (μ := μ.restrict (A j)) (hint i).integrableOn
              (hint2 i).integrableOn
            rwa [measureReal_restrict_apply_univ] at this
        _ = ∫⁻ x, ENNReal.ofReal (φ i x ^ 2) ∂μ := by
            rw [← lintegral_iUnion hA hAd, hAU, Measure.restrict_univ]
        _ = 1 := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hint2 i) (.of_forall fun _ => sq_nonneg _)]
            have := hφ.orthonormal i i
            simp only [← sq, ite_true] at this
            rw [this, ENNReal.ofReal_one]
    calc ENNReal.ofReal (μ.real univ * gaussian n τ ε)
        = ∑' j, μ (A j) * ENNReal.ofReal (gaussian n τ ε) := by
          rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ENNReal.tsum_mul_right,
            ← measure_iUnion hAd hA, hAU]
      _ ≤ ∑' j, ∑' i, ENNReal.ofReal (exp (-(τ * l i)) * c i j) := tsum_le_tsum h1
      _ = ∑' i, ENNReal.ofReal (exp (-(τ * l i))) * ∑' j, ENNReal.ofReal (c i j) := by
          rw [tsum_comm]
          simp only [ENNReal.ofReal_mul (exp_pos _).le, ENNReal.tsum_mul_left]
      _ ≤ ∑' i, ENNReal.ofReal (exp (-(τ * l i))) :=
          tsum_le_tsum fun i => mul_le_of_le_one_right' (h2 i)
  have h1 : Tendsto (fun ε => ENNReal.ofReal (μ.real univ * gaussian n τ ε)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (μ.real univ * gaussian n τ 0))) :=
    ((ENNReal.continuous_ofReal.comp (hcont.const_mul _)).tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

end FlatOrbifold
