/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.PiconeLipschitz
import Geomlib.Spectral.EvenSphere

/-!
# Inequalities of Poincaré on the unit ball for functions with a parity

Let `μ > 0`. For Lipschitz functions `w` on the closed unit ball `B` of `ℝⁿ`:

* `mul_integral_sq_le_of_boundary_zero`: `μ ∫_B w² ≤ ∫_B |∇w|²` if `w = 0` on the unit sphere and
  `₀F₁(; n/2; -μ r²/4)` has no zero in `[0, 1]`;
* `exists_mul_integral_sq_le_of_even`: `μ ∫_B (w - a)² ≤ ∫_B |∇w|²` for a constant `a`, if `w` is
  even, `μ ≤ j²` for the Neumann number `j` of the radial functions, and
  `R = r² ₀F₁(; n/2 + 2; -μ r²/4)` has no zero in `(0, 1]` and `R'(1) ≥ 0`;
* `exists_mul_integral_sq_le_of_antipodal`: the same for all `w` with `w(-z) = w(z)` on the unit
  sphere, under both assumptions.
-/

open MeasureTheory Set Filter Metric Module
open scoped ENNReal NNReal Topology

noncomputable section

namespace MetricMeasure

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {w : 𝔼 n → ℝ} {K : ℝ≥0} {μ : ℝ}

/-- An integral over the ball in polar coordinates. -/
theorem integral_closedBall_eq_polar (hn : 0 < n) {F : 𝔼 n → ℝ} (hF : Measurable F) :
    ∫ y in closedBall (0 : 𝔼 n) 1, F y =
      ∫ z, F (z.2 • (z.1 : 𝔼 n)) ∂(sphereMeasure n).prod (radialMeasure n) := by
  have h := measurePreserving_polar hn
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]

private theorem ae_snd (n : ℕ) :
    ∀ᵐ z ∂(sphereMeasure n).prod (radialMeasure n), z.2 ∈ Ioc (0 : ℝ) 1 :=
  Measure.quasiMeasurePreserving_snd.ae ae_radialMeasure

private theorem integrable_of_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ᵐ z ∂ν, |f z| ≤ C) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C h

/-- The integral of the squares, with respect to the mean. -/
private theorem integral_sub_sq_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (h1 : Integrable f ν) (h2 : Integrable (fun z => f z ^ 2) ν)
    {m : ℝ} (hm : ∫ z, f z ∂ν = ν.real univ * m) (a : ℝ) :
    ∫ z, (f z - a) ^ 2 ∂ν = ∫ z, (f z - m) ^ 2 ∂ν + ν.real univ * (m - a) ^ 2 := by
  have h : ∀ b, ∫ z, (f z - b) ^ 2 ∂ν =
      ∫ z, f z ^ 2 ∂ν - 2 * b * (ν.real univ * m) + ν.real univ * b ^ 2 := fun b => by
    have h3 : ∀ z, (f z - b) ^ 2 = f z ^ 2 - 2 * b * f z + b ^ 2 := fun z => by ring
    simp only [h3]
    have h4 : Integrable (fun z => f z ^ 2 - 2 * b * f z) ν := h2.sub (h1.const_mul _)
    rw [integral_add h4 (integrable_const _), integral_sub h2 (h1.const_mul _),
      integral_const_mul, hm, integral_const, smul_eq_mul]
  rw [h, h]
  ring

/-! ### Integrals over a product -/

section product

variable {α : Type*} [MeasurableSpace α] {σ : Measure α} {ρ : Measure ℝ} [IsFiniteMeasure σ]
  [IsFiniteMeasure ρ] {f g h : α × ℝ → ℝ} {k : ℝ → ℝ} {c : ℝ}

private theorem integral_prod_eq_add (hf : Integrable f (σ.prod ρ)) (hg : Integrable g (σ.prod ρ))
    (hk : Integrable k ρ)
    (H : ∀ᵐ r ∂ρ, ∫ v, f (v, r) ∂σ = ∫ v, g (v, r) ∂σ + c * k r) :
    ∫ z, f z ∂σ.prod ρ = ∫ z, g z ∂σ.prod ρ + c * ∫ r, k r ∂ρ := by
  rw [integral_prod_symm f hf, integral_prod_symm g hg, ← integral_const_mul,
    ← integral_add hg.integral_prod_right (hk.const_mul c)]
  exact integral_congr_ae H

private theorem mul_integral_prod_le_sub (hf : Integrable f (σ.prod ρ))
    (hg : Integrable g (σ.prod ρ)) (hh : Integrable h (σ.prod ρ))
    (H : ∀ᵐ r ∂ρ, c * ∫ v, f (v, r) ∂σ ≤ ∫ v, (g (v, r) - h (v, r)) ∂σ) :
    c * ∫ z, f z ∂σ.prod ρ ≤ ∫ z, g z ∂σ.prod ρ - ∫ z, h z ∂σ.prod ρ := by
  have hi : Integrable (fun z => g z - h z) (σ.prod ρ) := hg.sub hh
  rw [← integral_sub hg hh, integral_prod_symm f hf, integral_prod_symm _ hi,
    ← integral_const_mul]
  exact integral_mono_ae (hf.integral_prod_right.const_mul c) hi.integral_prod_right H

private theorem mul_integral_prod_le_add {d : ℝ} (hf : Integrable f (σ.prod ρ))
    (hg : Integrable g (σ.prod ρ)) (hh : Integrable h (σ.prod ρ))
    (H : ∀ᵐ v ∂σ, c * ∫ r, f (v, r) ∂ρ ≤ ∫ r, g (v, r) ∂ρ + d * ∫ r, h (v, r) ∂ρ) :
    c * ∫ z, f z ∂σ.prod ρ ≤ ∫ z, g z ∂σ.prod ρ + d * ∫ z, h z ∂σ.prod ρ := by
  rw [integral_prod f hf, integral_prod g hg, integral_prod h hh, ← integral_const_mul,
    ← integral_const_mul, ← integral_add hg.integral_prod_left (hh.integral_prod_left.const_mul d)]
  exact integral_mono_ae (hf.integral_prod_left.const_mul c)
    (hg.integral_prod_left.add (hh.integral_prod_left.const_mul d)) H

end product

section ray

variable (hw : LipschitzWith K w)
include hw

private theorem abs_fderiv_ray_le (z : sphere (0 : 𝔼 n) 1 × ℝ) :
    |fderiv ℝ w (z.2 • (z.1 : 𝔼 n)) (z.1 : 𝔼 n)| ≤ K := by
  have h := (fderiv ℝ w (z.2 • (z.1 : 𝔼 n))).le_opNorm (z.1 : 𝔼 n)
  rw [norm_eq_of_mem_sphere, mul_one] at h
  exact h.trans (norm_fderiv_le_of_lipschitz ℝ hw)

private theorem integrable_fderiv_ray_sq :
    Integrable (fun z : sphere (0 : 𝔼 n) 1 × ℝ =>
      fderiv ℝ w (z.2 • (z.1 : 𝔼 n)) (z.1 : 𝔼 n) ^ 2)
      ((sphereMeasure n).prod (radialMeasure n)) := by
  refine integrable_of_le ((measurable_fderiv_ray w).pow_const 2) (K ^ 2) (.of_forall fun z => ?_)
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  gcongr
  exact abs_fderiv_ray_le hw z

omit hw in
private theorem measurable_norm_fderiv_sq (w : 𝔼 n → ℝ) : Measurable fun y => ‖fderiv ℝ w y‖ ^ 2 :=
  (measurable_fderiv ℝ w).norm.pow_const 2

private theorem integrable_norm_fderiv_ray_sq :
    Integrable (fun z : sphere (0 : 𝔼 n) 1 × ℝ => ‖fderiv ℝ w (z.2 • (z.1 : 𝔼 n))‖ ^ 2)
      ((sphereMeasure n).prod (radialMeasure n)) := by
  refine integrable_of_le ((measurable_norm_fderiv_sq w).comp (by fun_prop)) (K ^ 2)
    (.of_forall fun z => ?_)
  rw [abs_of_nonneg (sq_nonneg _)]
  gcongr
  exact norm_fderiv_le_of_lipschitz ℝ hw

omit hw in
private theorem sq_fderiv_ray_le (w : 𝔼 n → ℝ) (z : sphere (0 : 𝔼 n) 1 × ℝ) :
    fderiv ℝ w (z.2 • (z.1 : 𝔼 n)) (z.1 : 𝔼 n) ^ 2 ≤ ‖fderiv ℝ w (z.2 • (z.1 : 𝔼 n))‖ ^ 2 := by
  rw [← sq_abs]
  gcongr
  simpa using (fderiv ℝ w (z.2 • (z.1 : 𝔼 n))).le_opNorm (z.1 : 𝔼 n)

end ray

/-- **Functions that vanish on the boundary.** -/
theorem mul_integral_sq_le_of_boundary_zero (hn : 0 < n) (hw : LipschitzWith K w)
    (h0 : ∀ z, ‖z‖ = 1 → w z = 0) (hA : ∀ r ∈ Icc (0 : ℝ) 1, 0 < hyp (n / 2) (μ * r ^ 2)) :
    μ * ∫ y in closedBall (0 : 𝔼 n) 1, w y ^ 2 ≤
      ∫ y in closedBall (0 : 𝔼 n) 1, ‖fderiv ℝ w y‖ ^ 2 := by
  have hwc := hw.continuous
  rw [integral_closedBall_eq_polar hn (F := fun y => w y ^ 2) (by fun_prop),
    integral_closedBall_eq_polar hn (measurable_norm_fderiv_sq w), ← integral_const_mul]
  refine le_trans ?_ (integral_mono (integrable_fderiv_ray_sq hw)
    (integrable_norm_fderiv_ray_sq hw) (sq_fderiv_ray_le w))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : 𝔼 n) 1).exists_bound_of_continuousOn
    hwc.continuousOn
  have hi : Integrable (fun z : sphere (0 : 𝔼 n) 1 × ℝ => μ * w (z.2 • (z.1 : 𝔼 n)) ^ 2)
      ((sphereMeasure n).prod (radialMeasure n)) := by
    refine (integrable_of_le (by fun_prop) (C ^ 2) ?_).const_mul μ
    filter_upwards [ae_snd n] with z hz
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    gcongr
    refine hC _ (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hz.1.le]
    exact hz.2
  rw [integral_prod _ hi, integral_prod _ (integrable_fderiv_ray_sq hw)]
  refine integral_mono_ae hi.integral_prod_left (integrable_fderiv_ray_sq hw).integral_prod_left ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_differentiableAt_polar hn hw)] with v hv
  have hg := lipschitzWith_ray hw v
  have h1 := hg.mul_integral_sq_le_of_eq_zero (by rw [one_smul]; exact h0 _ (by simp)) hn hA
  have hd : ∫ r, fderiv ℝ w (r • (v : 𝔼 n)) (v : 𝔼 n) ^ 2 ∂radialMeasure n =
      ∫ r, deriv (fun r : ℝ => w (r • (v : 𝔼 n))) r ^ 2 ∂radialMeasure n := by
    refine integral_congr_ae ?_
    filter_upwards [hv] with r hr
    rw [(hasDerivAt_ray hr).deriv]
  have i1 : Integrable (fun r => deriv (fun r : ℝ => w (r • (v : 𝔼 n))) r ^ 2)
      (radialMeasure n) := by
    refine integrable_of_le ((measurable_deriv _).pow_const 2) (K ^ 2) (.of_forall fun r => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    gcongr
    exact norm_deriv_le_of_lipschitz hg
  have i2 : Integrable (fun r => μ * w (r • (v : 𝔼 n)) ^ 2) (radialMeasure n) := by
    refine (integrable_of_le (by fun_prop) (C ^ 2) ?_).const_mul μ
    filter_upwards [ae_radialMeasure (n := n)] with r hz
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    gcongr
    refine hC _ (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hz.1.le]
    exact hz.2
  beta_reduce
  rw [hd, ← sub_nonneg, ← integral_sub i1 i2, integral_radialMeasure]
  refine h1.trans_eq (intervalIntegral.integral_congr fun r _ => ?_)
  beta_reduce
  ring

/-- For almost every radius the function is differentiable at almost every point of the sphere. -/
theorem ae_ae_differentiableAt_sphere (hn : 0 < n) (hw : LipschitzWith K w) :
    ∀ᵐ r ∂radialMeasure n, ∀ᵐ v : sphere (0 : 𝔼 n) 1 ∂sphereMeasure n,
      DifferentiableAt ℝ w (r • (v : 𝔼 n)) :=
  Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (ae_differentiableAt_polar hn hw))

/-- The derivative of the mean over spheres is the mean of the derivatives along the rays. -/
theorem ae_integral_fderiv_ray (hn : 0 < n) (hw : LipschitzWith K w) :
    ∀ᵐ r ∂radialMeasure n,
      ∫ v : sphere (0 : 𝔼 n) 1, fderiv ℝ w (r • (v : 𝔼 n)) (v : 𝔼 n) ∂sphereMeasure n =
        (sphereMeasure n).real univ * deriv (sphereMean w) r := by
  have := neZero_toSphere hn
  have hwc := hw.continuous
  filter_upwards [ae_ae_differentiableAt_sphere hn hw] with r hr
  have h1 := hasDerivAt_integral_of_dominated_loc_of_lip (μ := sphereMeasure n) (𝕜 := ℝ)
    (F := fun r v => w (r • (v : 𝔼 n))) (x₀ := r) (s := univ) (bound := fun _ => K)
    (F' := fun v => fderiv ℝ w (r • (v : 𝔼 n)) (v : 𝔼 n)) univ_mem
    (.of_forall fun s => (by fun_prop : Continuous fun v : sphere (0 : 𝔼 n) 1 =>
      w (s • (v : 𝔼 n))).aestronglyMeasurable) (integrable_sphere hwc r)
    (measurable_fderiv_sphere w r).aestronglyMeasurable
    (.of_forall fun v => by
      rw [Real.nnabs_coe]
      exact (lipschitzWith_ray hw v).lipschitzOnWith) (integrable_const _)
    (hr.mono fun v hv => hasDerivAt_ray hv)
  have h2 : sphereMean w = fun r => ((sphereMeasure n).real univ)⁻¹ *
      ∫ v : sphere (0 : 𝔼 n) 1, w (r • (v : 𝔼 n)) ∂sphereMeasure n := funext fun r => by
    rw [sphereMean, average_eq, smul_eq_mul]
  rw [h2, (h1.2.const_mul _).deriv, ← mul_assoc, mul_inv_cancel₀ measureReal_univ_pos.ne', one_mul]

/-! ### Even functions: the four steps -/

section steps

private theorem abs_sq_le {x C : ℝ} (h : |x| ≤ C) : |x ^ 2| ≤ C ^ 2 := by
  rw [abs_pow]
  gcongr

variable (hw : LipschitzWith K w)
include hw

/-- Near the centre `w` is near its mean over the sphere. -/
private theorem abs_sub_sphereMean_le (hn : 0 < n) (v : sphere (0 : 𝔼 n) 1) {r : ℝ} (hr : 0 ≤ r) :
    |w (r • (v : 𝔼 n)) - sphereMean w r| ≤ 2 * K * r := by
  have := neZero_toSphere hn
  have e0 : sphereMean w 0 = w 0 := by
    rw [sphereMean]
    simp only [zero_smul, average_const]
  have e1 := (lipschitzWith_ray hw v).dist_le_mul r 0
  have e2 := (lipschitzWith_sphereMean hn hw).dist_le_mul r 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hr] at e1 e2
  rw [zero_smul] at e1
  have e3 : w (r • (v : 𝔼 n)) - sphereMean w r =
      (w (r • (v : 𝔼 n)) - w 0) - (sphereMean w r - sphereMean w 0) := by linarith
  rw [e3]
  refine (abs_sub _ _).trans ?_
  linarith

private theorem abs_sub_sphereMean_sq_le (hn : 0 < n) (v : sphere (0 : 𝔼 n) 1) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    |(w (r • (v : 𝔼 n)) - sphereMean w r) ^ 2| ≤ (2 * K) ^ 2 :=
  abs_sq_le ((abs_sub_sphereMean_le hw hn v hr.1.le).trans
    (mul_le_of_le_one_right (by positivity) hr.2))

private theorem abs_sub_sphereMean_div_le (hn : 0 < n) (v : sphere (0 : 𝔼 n) 1) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    |(w (r • (v : 𝔼 n)) - sphereMean w r) ^ 2 / r ^ 2| ≤ (2 * K) ^ 2 := by
  rw [← div_pow]
  refine abs_sq_le ?_
  rw [abs_div, abs_of_pos hr.1, div_le_iff₀ hr.1]
  exact abs_sub_sphereMean_le hw hn v hr.1.le

private theorem integrable_sub_mean_sq (hn : 0 < n) :
    Integrable (fun z : sphere (0 : 𝔼 n) 1 × ℝ =>
      (w (z.2 • (z.1 : 𝔼 n)) - sphereMean w z.2) ^ 2)
      ((sphereMeasure n).prod (radialMeasure n)) := by
  have h1 := hw.continuous
  have h2 := (lipschitzWith_sphereMean hn hw).continuous
  refine integrable_of_le (by fun_prop) ((2 * K) ^ 2) ?_
  filter_upwards [ae_snd n] with z hz
  exact abs_sub_sphereMean_sq_le hw hn z.1 hz

private theorem integrable_sub_mean_div (hn : 0 < n) :
    Integrable (fun z : sphere (0 : 𝔼 n) 1 × ℝ =>
      (w (z.2 • (z.1 : 𝔼 n)) - sphereMean w z.2) ^ 2 / z.2 ^ 2)
      ((sphereMeasure n).prod (radialMeasure n)) := by
  have h1 := hw.continuous
  have h2 := (lipschitzWith_sphereMean hn hw).continuous
  refine integrable_of_le (by fun_prop) ((2 * K) ^ 2) ?_
  filter_upwards [ae_snd n] with z hz
  exact abs_sub_sphereMean_div_le hw hn z.1 hz

private theorem integrable_fderiv_sub_sq (hn : 0 < n) :
    Integrable (fun z : sphere (0 : 𝔼 n) 1 × ℝ =>
      (fderiv ℝ w (z.2 • (z.1 : 𝔼 n)) (z.1 : 𝔼 n) - deriv (sphereMean w) z.2) ^ 2)
      ((sphereMeasure n).prod (radialMeasure n)) := by
  refine integrable_of_le
    (((measurable_fderiv_ray w).sub ((measurable_deriv _).comp measurable_snd)).pow_const 2)
      ((2 * K) ^ 2) (.of_forall fun z => abs_sq_le ?_)
  refine (abs_sub _ _).trans ?_
  have h1 := abs_fderiv_ray_le hw z
  have h2 := norm_deriv_le_of_lipschitz (x₀ := z.2) (lipschitzWith_sphereMean hn hw)
  rw [Real.norm_eq_abs] at h2
  linarith

private theorem integrable_mean_sub_sq (hn : 0 < n) (a : ℝ) :
    Integrable (fun r => (sphereMean w r - a) ^ 2) (radialMeasure n) := by
  have hmc := (lipschitzWith_sphereMean hn hw).continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hmc.sub (continuous_const (y := a))).continuousOn
  refine integrable_of_le (by fun_prop) (C ^ 2) ?_
  filter_upwards [ae_radialMeasure (n := n)] with r hr
  exact abs_sq_le (hC r (Ioc_subset_Icc_self hr))

private theorem integrable_deriv_mean_sq (hn : 0 < n) :
    Integrable (fun r => deriv (sphereMean w) r ^ 2) (radialMeasure n) :=
  integrable_of_le ((measurable_deriv _).pow_const 2) ((K : ℝ) ^ 2)
    (.of_forall fun _ => abs_sq_le
      (norm_deriv_le_of_lipschitz (lipschitzWith_sphereMean hn hw)))

/-- The radial part. -/
private theorem exists_radial_le (hn : 0 < n) (hj : μ ≤ besselZero n ^ 2) :
    ∃ a : ℝ, μ * ∫ r, (sphereMean w r - a) ^ 2 ∂radialMeasure n ≤
      ∫ r, deriv (sphereMean w) r ^ 2 ∂radialMeasure n := by
  have hmL := lipschitzWith_sphereMean hn hw
  have hmc := hmL.continuous
  set m := sphereMean w
  set a : ℝ := (∫ s in (0 : ℝ)..1, m s * s ^ (n - 1)) / (1 / n) with ha
  have hI : ∫ s in (0 : ℝ)..1, s ^ (n - 1) = 1 / n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [integral_pow]
  have h0 : ∫ s in (0 : ℝ)..1, (m s - a) * s ^ (n - 1) = 0 := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, hI,
      ha, div_mul_cancel₀ _ (by positivity), sub_self]
  have hh : LipschitzWith K fun s => m s - a := fun x y => by
    simpa [edist_sub_right] using hmL x y
  have h2 := radial_poincare hn one_pos (hh.lipschitzOnWith (s := Icc 0 1)) h0
  have hd : ∀ s, deriv (fun s => m s - a) s = deriv m s := fun s => deriv_sub_const _
  simp only [hd, div_one, mul_comm _ (_ ^ (n - 1))] at h2
  refine ⟨a, ?_⟩
  rw [integral_radialMeasure, integral_radialMeasure]
  refine le_trans (mul_le_mul_of_nonneg_right hj ?_) h2
  refine intervalIntegral.integral_nonneg zero_le_one fun s hs => ?_
  exact mul_nonneg (pow_nonneg hs.1 _) (sq_nonneg _)

/-- Step 1: the squares. -/
private theorem integral_sq_eq (hn : 0 < n) (a : ℝ) :
    ∫ z, (w (z.2 • (z.1 : 𝔼 n)) - a) ^ 2 ∂(sphereMeasure n).prod (radialMeasure n) =
      ∫ z, (w (z.2 • (z.1 : 𝔼 n)) - sphereMean w z.2) ^ 2
        ∂(sphereMeasure n).prod (radialMeasure n) +
      (sphereMeasure n).real univ * ∫ r, (sphereMean w r - a) ^ 2 ∂radialMeasure n := by
  have := neZero_toSphere hn
  have hwc := hw.continuous
  have iH2 := integrable_sub_mean_sq hw hn
  have ima := integrable_mean_sub_sq hw hn a
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : 𝔼 n) 1).exists_bound_of_continuousOn
    (hwc.sub (continuous_const (y := a))).continuousOn
  have ifa : Integrable (fun z : sphere (0 : 𝔼 n) 1 × ℝ => (w (z.2 • (z.1 : 𝔼 n)) - a) ^ 2)
      ((sphereMeasure n).prod (radialMeasure n)) := by
    refine integrable_of_le (by fun_prop) (C ^ 2) ?_
    filter_upwards [ae_snd n] with z hz
    refine abs_sq_le (hC _ (mem_closedBall_zero_iff.2 ?_))
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hz.1.le]
    exact hz.2
  refine integral_prod_eq_add ifa iH2 ima (.of_forall fun r => ?_)
  have e1 : ∫ v : sphere (0 : 𝔼 n) 1, w (r • (v : 𝔼 n)) ∂sphereMeasure n =
      (sphereMeasure n).real univ * sphereMean w r := by
    rw [sphereMean, average_eq, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ measureReal_univ_pos.ne', one_mul]
  exact integral_sub_sq_eq (ν := sphereMeasure n) (f := fun v => w (r • (v : 𝔼 n)))
    (integrable_sphere hwc r) (integrable_sphere (w := fun y => w y ^ 2) (by fun_prop) r) e1 a

/-- Step 2 on one sphere. -/
private theorem integral_sphere_fderiv_sq_eq {r b : ℝ}
    (hr : ∫ v : sphere (0 : 𝔼 n) 1, fderiv ℝ w (r • (v : 𝔼 n)) (v : 𝔼 n) ∂sphereMeasure n =
      (sphereMeasure n).real univ * b) :
    ∫ v : sphere (0 : 𝔼 n) 1, fderiv ℝ w (r • (v : 𝔼 n)) (v : 𝔼 n) ^ 2 ∂sphereMeasure n =
      ∫ v : sphere (0 : 𝔼 n) 1, (fderiv ℝ w (r • (v : 𝔼 n)) (v : 𝔼 n) - b) ^ 2 ∂sphereMeasure n +
        (sphereMeasure n).real univ * b ^ 2 := by
  have e1 := measurable_fderiv_sphere w r
  have e2 := integral_sub_sq_eq (ν := sphereMeasure n)
    (integrable_of_le e1 K (.of_forall fun v => abs_fderiv_ray_le hw (v, r)))
    (integrable_of_le (e1.pow_const 2) ((K : ℝ) ^ 2)
      (.of_forall fun v => abs_sq_le (abs_fderiv_ray_le hw (v, r)))) hr 0
  simp only [sub_zero] at e2
  exact e2

/-- Step 2: the derivatives along the rays. -/
private theorem integral_fderiv_sq_eq (hn : 0 < n) :
    ∫ z, fderiv ℝ w (z.2 • (z.1 : 𝔼 n)) (z.1 : 𝔼 n) ^ 2
        ∂(sphereMeasure n).prod (radialMeasure n) =
      ∫ z, (fderiv ℝ w (z.2 • (z.1 : 𝔼 n)) (z.1 : 𝔼 n) - deriv (sphereMean w) z.2) ^ 2
        ∂(sphereMeasure n).prod (radialMeasure n) +
      (sphereMeasure n).real univ * ∫ r, deriv (sphereMean w) r ^ 2 ∂radialMeasure n := by
  have iD2 := integrable_fderiv_ray_sq hw
  have iDm := integrable_fderiv_sub_sq hw hn
  have im2 := integrable_deriv_mean_sq hw hn
  refine integral_prod_eq_add iD2 iDm im2 ?_
  filter_upwards [ae_integral_fderiv_ray hn hw] with r hr
  exact integral_sphere_fderiv_sq_eq hw hr

/-- Step 3: the spheres. -/
private theorem mul_integral_div_le (hn : 3 ≤ n) (he : ∀ y, w (-y) = w y) :
    2 * n * ∫ z, (w (z.2 • (z.1 : 𝔼 n)) - sphereMean w z.2) ^ 2 / z.2 ^ 2
        ∂(sphereMeasure n).prod (radialMeasure n) ≤
      ∫ z, ‖fderiv ℝ w (z.2 • (z.1 : 𝔼 n))‖ ^ 2 ∂(sphereMeasure n).prod (radialMeasure n) -
        ∫ z, fderiv ℝ w (z.2 • (z.1 : 𝔼 n)) (z.1 : 𝔼 n) ^ 2
          ∂(sphereMeasure n).prod (radialMeasure n) := by
  have hn0 : 0 < n := by omega
  have iD2 := integrable_fderiv_ray_sq hw
  have iG := integrable_norm_fderiv_ray_sq hw
  have iHr := integrable_sub_mean_div hw hn0
  refine mul_integral_prod_le_sub iHr iG iD2 ?_
  filter_upwards [ae_ae_differentiableAt_sphere hn0 hw, ae_radialMeasure (n := n)] with r hr hr0
  have e1 := mul_integral_sphere_sq_le_of_even hn hw he hr0.1 hr
  rw [integral_const_mul] at e1
  have e2 : 0 < r ^ 2 := pow_pos hr0.1 2
  beta_reduce
  simp only [integral_div]
  rw [← mul_div_assoc, div_le_iff₀ e2, mul_comm _ (r ^ 2)]
  exact e1

/-- Step 4 on one ray. -/
private theorem mul_integral_ray_le (hn : 3 ≤ n)
    (hA : ∀ r ∈ Icc (0 : ℝ) 1, 0 < hyp (n / 2 + 2) (μ * r ^ 2))
    (h1 : 0 ≤ 2 * hyp (n / 2 + 2) μ - μ / (n + 4) * hyp (n / 2 + 3) μ)
    (v : sphere (0 : 𝔼 n) 1)
    (hv : ∀ᵐ r ∂radialMeasure n, DifferentiableAt ℝ w (r • (v : 𝔼 n))) :
    μ * ∫ r, (w (r • (v : 𝔼 n)) - sphereMean w r) ^ 2 ∂radialMeasure n ≤
      ∫ r, (fderiv ℝ w (r • (v : 𝔼 n)) (v : 𝔼 n) - deriv (sphereMean w) r) ^ 2
        ∂radialMeasure n +
      2 * n * ∫ r, (w (r • (v : 𝔼 n)) - sphereMean w r) ^ 2 / r ^ 2 ∂radialMeasure n := by
  have hn0 : 0 < n := by omega
  have hmL := lipschitzWith_sphereMean hn0 hw
  set g : ℝ → ℝ := fun r => w (r • (v : 𝔼 n)) - sphereMean w r with hg
  have hgL : LipschitzWith (K + K) g := (lipschitzWith_ray hw v).sub hmL
  have e1 := hgL.mul_integral_sq_le_of_deriv_nonneg hn hA h1
  have hgc := hgL.continuous
  have j1 : Integrable (fun r => deriv g r ^ 2) (radialMeasure n) :=
    integrable_of_le ((measurable_deriv g).pow_const 2) (((K + K : ℝ≥0) : ℝ) ^ 2)
      (.of_forall fun r => abs_sq_le (norm_deriv_le_of_lipschitz hgL))
  have j2 : Integrable (fun r => g r ^ 2 / r ^ 2) (radialMeasure n) := by
    refine integrable_of_le (by fun_prop) ((2 * K) ^ 2) ?_
    filter_upwards [ae_radialMeasure (n := n)] with r hr
    exact abs_sub_sphereMean_div_le hw hn0 v hr
  have j3 : Integrable (fun r => g r ^ 2) (radialMeasure n) := by
    refine integrable_of_le (by fun_prop) ((2 * K) ^ 2) ?_
    filter_upwards [ae_radialMeasure (n := n)] with r hr
    exact abs_sub_sphereMean_sq_le hw hn0 v hr
  have e2 : ∫ r, (fderiv ℝ w (r • (v : 𝔼 n)) (v : 𝔼 n) - deriv (sphereMean w) r) ^ 2
      ∂radialMeasure n = ∫ r, deriv g r ^ 2 ∂radialMeasure n := by
    refine integral_congr_ae ?_
    have e3 : ∀ᵐ r ∂radialMeasure n, DifferentiableAt ℝ (sphereMean w) r := by
      refine Measure.AbsolutelyContinuous.ae_le ?_ hmL.ae_differentiableAt_real
      exact (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
    filter_upwards [hv, e3] with r hr hr2
    rw [((hasDerivAt_ray hr).fun_sub hr2.hasDerivAt).deriv]
  have e3 : 0 ≤ ∫ r, (deriv g r ^ 2 + 2 * n * (g r ^ 2 / r ^ 2) - μ * g r ^ 2)
      ∂radialMeasure n := by
    rw [integral_radialMeasure]
    refine e1.trans_eq (intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_))
    rw [uIoc_of_le zero_le_one] at hr
    have e4 := hr.1.ne'
    have e5 : r ^ (n - 1) = r ^ (n - 3) * r ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [e5]
    field_simp
    ring
  have j4 : Integrable (fun r => deriv g r ^ 2 + 2 * n * (g r ^ 2 / r ^ 2)) (radialMeasure n) :=
    j1.add (j2.const_mul _)
  rw [integral_sub j4 (j3.const_mul _), integral_add j1 (j2.const_mul _),
    integral_const_mul, integral_const_mul] at e3
  rw [e2]
  linarith

/-- Step 4: the rays. -/
private theorem mul_integral_sub_mean_le (hn : 3 ≤ n)
    (hA : ∀ r ∈ Icc (0 : ℝ) 1, 0 < hyp (n / 2 + 2) (μ * r ^ 2))
    (h1 : 0 ≤ 2 * hyp (n / 2 + 2) μ - μ / (n + 4) * hyp (n / 2 + 3) μ) :
    μ * ∫ z, (w (z.2 • (z.1 : 𝔼 n)) - sphereMean w z.2) ^ 2
        ∂(sphereMeasure n).prod (radialMeasure n) ≤
      ∫ z, (fderiv ℝ w (z.2 • (z.1 : 𝔼 n)) (z.1 : 𝔼 n) - deriv (sphereMean w) z.2) ^ 2
        ∂(sphereMeasure n).prod (radialMeasure n) +
      2 * n * ∫ z, (w (z.2 • (z.1 : 𝔼 n)) - sphereMean w z.2) ^ 2 / z.2 ^ 2
        ∂(sphereMeasure n).prod (radialMeasure n) := by
  have hn0 : 0 < n := by omega
  have iH2 := integrable_sub_mean_sq hw hn0
  have iHr := integrable_sub_mean_div hw hn0
  have iDm := integrable_fderiv_sub_sq hw hn0
  refine mul_integral_prod_le_add iH2 iDm iHr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_differentiableAt_polar hn0 hw)] with v hv
  exact mul_integral_ray_le hw hn hA h1 v hv

end steps

/-- **Even functions.** -/
theorem exists_mul_integral_sq_le_of_even (hn : 3 ≤ n) (hw : LipschitzWith K w)
    (he : ∀ y, w (-y) = w y) (hj : μ ≤ besselZero n ^ 2)
    (hA : ∀ r ∈ Icc (0 : ℝ) 1, 0 < hyp (n / 2 + 2) (μ * r ^ 2))
    (h1 : 0 ≤ 2 * hyp (n / 2 + 2) μ - μ / (n + 4) * hyp (n / 2 + 3) μ) :
    ∃ a : ℝ, μ * ∫ y in closedBall (0 : 𝔼 n) 1, (w y - a) ^ 2 ≤
      ∫ y in closedBall (0 : 𝔼 n) 1, ‖fderiv ℝ w y‖ ^ 2 := by
  have hn0 : 0 < n := by omega
  have hwc := hw.continuous
  obtain ⟨a, ha⟩ := exists_radial_le hw hn0 hj
  refine ⟨a, ?_⟩
  rw [integral_closedBall_eq_polar hn0 (F := fun y => (w y - a) ^ 2) (by fun_prop),
    integral_closedBall_eq_polar hn0 (measurable_norm_fderiv_sq w), integral_sq_eq hw hn0 a]
  have s2 := integral_fderiv_sq_eq hw hn0
  have s3 := mul_integral_div_le hw hn he
  have s4 := mul_integral_sub_mean_le hw hn hA h1
  have s5 := mul_le_mul_of_nonneg_left ha
    (measureReal_nonneg : 0 ≤ (sphereMeasure n).real univ)
  linarith

/-- The identity of the parallelogram for linear forms. -/
private theorem norm_add_sq_add_norm_sub_sq (L L' : 𝔼 n →L[ℝ] ℝ) :
    ‖L + L'‖ ^ 2 + ‖L - L'‖ ^ 2 = 2 * (‖L‖ ^ 2 + ‖L'‖ ^ 2) := by
  have h := parallelogram_law_with_norm ℝ ((InnerProductSpace.toDual ℝ (𝔼 n)).symm L)
    ((InnerProductSpace.toDual ℝ (𝔼 n)).symm L')
  rw [← map_add, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h
  linarith

/-- **Functions with equal values at antipodal points of the boundary.** -/
theorem exists_mul_integral_sq_le_of_antipodal (hn : 3 ≤ n) (hw : LipschitzWith K w)
    (hb : ∀ z, ‖z‖ = 1 → w (-z) = w z) (hj : μ ≤ besselZero n ^ 2)
    (hA0 : ∀ r ∈ Icc (0 : ℝ) 1, 0 < hyp (n / 2) (μ * r ^ 2))
    (hA : ∀ r ∈ Icc (0 : ℝ) 1, 0 < hyp (n / 2 + 2) (μ * r ^ 2))
    (h1 : 0 ≤ 2 * hyp (n / 2 + 2) μ - μ / (n + 4) * hyp (n / 2 + 3) μ) :
    ∃ a : ℝ, μ * ∫ y in closedBall (0 : 𝔼 n) 1, (w y - a) ^ 2 ≤
      ∫ y in closedBall (0 : 𝔼 n) 1, ‖fderiv ℝ w y‖ ^ 2 := by
  have hwc := hw.continuous
  have hneg : LipschitzWith K fun y => w (-y) := by
    simpa [Function.comp_def] using hw.comp (LipschitzWith.id.neg (α := 𝔼 n))
  -- the even and the odd part
  set p : 𝔼 n → ℝ := fun y => (w y + w (-y)) / 2 with hp
  set q : 𝔼 n → ℝ := fun y => (w y - w (-y)) / 2 with hq
  have hpL : LipschitzWith K p := LipschitzWith.of_dist_le_mul fun x y => by
    have e1 := hw.dist_le_mul x y
    have e2 := hneg.dist_le_mul x y
    rw [Real.dist_eq] at e1 e2 ⊢
    have e3 : p x - p y = (w x - w y) / 2 + (w (-x) - w (-y)) / 2 := by simp only [hp]; ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_two]
    linarith
  have hqL : LipschitzWith K q := LipschitzWith.of_dist_le_mul fun x y => by
    have e1 := hw.dist_le_mul x y
    have e2 := hneg.dist_le_mul x y
    rw [Real.dist_eq] at e1 e2 ⊢
    have e3 : q x - q y = (w x - w y) / 2 - (w (-x) - w (-y)) / 2 := by simp only [hq]; ring
    rw [e3]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_two]
    linarith
  obtain ⟨a, ha⟩ := exists_mul_integral_sq_le_of_even hn hpL (fun y => by
    simp only [hp, neg_neg]; ring) hj hA h1
  have hb' := mul_integral_sq_le_of_boundary_zero (by omega) hqL (fun z hz => by
    simp only [hq]; rw [hb z hz]; ring) hA0
  refine ⟨a, ?_⟩
  -- the reflection in the origin
  have hrefl : MeasurePreserving (fun y : 𝔼 n => -y) (volume.restrict (closedBall 0 1))
      (volume.restrict (closedBall 0 1)) := by
    have e1 := (Measure.measurePreserving_neg (volume : Measure (𝔼 n))).restrict_preimage
      (measurableSet_closedBall (x := (0 : 𝔼 n)) (ε := 1))
    have e2 : Neg.neg ⁻¹' closedBall (0 : 𝔼 n) 1 = closedBall 0 1 := by
      ext y
      simp
    rwa [e2] at e1
  have hrefl' : ∀ F : 𝔼 n → ℝ, ∫ y in closedBall (0 : 𝔼 n) 1, F (-y) =
      ∫ y in closedBall (0 : 𝔼 n) 1, F y := fun F =>
    hrefl.integral_comp (Homeomorph.neg (𝔼 n)).measurableEmbedding F
  have ic : ∀ {F : 𝔼 n → ℝ}, Continuous F →
      Integrable F (volume.restrict (closedBall (0 : 𝔼 n) 1)) := fun {F} hF =>
    hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have ig : ∀ {F : 𝔼 n → ℝ}, LipschitzWith K F →
      Integrable (fun y => ‖fderiv ℝ F y‖ ^ 2) (volume.restrict (closedBall (0 : 𝔼 n) 1)) :=
    fun {F} hF => by
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : 𝔼 n) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    refine integrable_of_le (measurable_norm_fderiv_sq F) ((K : ℝ) ^ 2) (.of_forall fun y => ?_)
    refine abs_sq_le ?_
    rw [abs_norm]
    exact norm_fderiv_le_of_lipschitz ℝ hF
  have e1 : ∫ y in closedBall (0 : 𝔼 n) 1, (w y - a) ^ 2 =
      (∫ y in closedBall (0 : 𝔼 n) 1, (p y - a) ^ 2) +
        ∫ y in closedBall (0 : 𝔼 n) 1, q y ^ 2 := by
    have e2 : ∫ y in closedBall (0 : 𝔼 n) 1, (w y - a) ^ 2 =
        ∫ y in closedBall (0 : 𝔼 n) 1, ((w y - a) ^ 2 / 2 + (w (-y) - a) ^ 2 / 2) := by
      have i1 : Continuous fun y => (w y - a) ^ 2 / 2 := by fun_prop
      have i2 : Continuous fun y => (w (-y) - a) ^ 2 / 2 := by fun_prop
      rw [integral_add (ic i1) (ic i2), integral_div, integral_div, hrefl' fun y => (w y - a) ^ 2]
      ring
    have i3 : Continuous fun y => (p y - a) ^ 2 := by fun_prop
    have i4 : Continuous fun y => q y ^ 2 := by fun_prop
    refine e2.trans (Eq.trans ?_ (integral_add (ic i3) (ic i4)))
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [hp, hq]
    ring
  have e3 : (∫ y in closedBall (0 : 𝔼 n) 1, ‖fderiv ℝ p y‖ ^ 2) +
      ∫ y in closedBall (0 : 𝔼 n) 1, ‖fderiv ℝ q y‖ ^ 2 =
        ∫ y in closedBall (0 : 𝔼 n) 1, ‖fderiv ℝ w y‖ ^ 2 := by
    have i1 := ig hw
    have i2 : Integrable (fun y => ‖fderiv ℝ w (-y)‖ ^ 2)
        (volume.restrict (closedBall (0 : 𝔼 n) 1)) :=
      hrefl.integrable_comp_of_integrable i1
    have e4 : ∫ y in closedBall (0 : 𝔼 n) 1, ‖fderiv ℝ w y‖ ^ 2 =
        ∫ y in closedBall (0 : 𝔼 n) 1, (‖fderiv ℝ w y‖ ^ 2 / 2 + ‖fderiv ℝ w (-y)‖ ^ 2 / 2) := by
      rw [integral_add (i1.div_const 2) (i2.div_const 2), integral_div, integral_div,
        hrefl' fun y => ‖fderiv ℝ w y‖ ^ 2]
      ring
    refine (integral_add (ig hpL) (ig hqL)).symm.trans (Eq.trans ?_ e4.symm)
    refine integral_congr_ae ?_
    have d1 : ∀ᵐ y ∂volume.restrict (closedBall (0 : 𝔼 n) 1), DifferentiableAt ℝ w y :=
      ae_restrict_of_ae hw.ae_differentiableAt
    filter_upwards [d1, hrefl.quasiMeasurePreserving.ae d1] with y hy hy'
    have f1 : HasFDerivAt (fun y => w (-y)) (-fderiv ℝ w (-y)) y := by
      have := hy'.hasFDerivAt.comp y (hasFDerivAt_id y).neg
      refine this.congr_fderiv ?_
      ext v
      simp
    have f2 := ((hy.hasFDerivAt.fun_add f1).mul_const (2 : ℝ)⁻¹).fderiv
    have f3 := ((hy.hasFDerivAt.fun_sub f1).mul_const (2 : ℝ)⁻¹).fderiv
    simp only [← div_eq_mul_inv] at f2 f3
    have f4 := norm_add_sq_add_norm_sub_sq (fderiv ℝ w y) (fderiv ℝ w (-y))
    beta_reduce
    rw [f2, f3, norm_smul, norm_smul, mul_pow, mul_pow, ← sub_eq_add_neg, sub_neg_eq_add,
      norm_inv, Real.norm_two]
    linarith
  rw [e1, ← e3]
  linarith

end MetricMeasure
