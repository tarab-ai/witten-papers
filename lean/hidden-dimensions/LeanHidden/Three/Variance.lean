/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Three.Flux

/-!
# Three points: variance and energy for a given distance

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns cryptography
or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 5.3, Theorem 5.6 (v).

## Main statements

* `ThreePoints.hasSum_mean_mul`: for given `r`, the mean of `u(s) v(t)` as a series in `F_k(r)`.
* `ThreePoints.hasSum_mean_deriv`: for given `r`, the mean of `c̄ u'(s) v'(t)` as a series in
  `β_k² F_k(r)`.
* `ThreePoints.variance_le_energy`: Theorem 5.6 (v) for Lipschitz functions `g₁`, `g₂`. The paper
  has every function; `LeanHidden/Three/VarianceAC.lean` has the theorem for all functions of finite
  energy.
-/

open MeasureTheory Filter Set Real MetricMeasure
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace ThreePoints

/-! ### Bilinear forms for given `r` -/

theorem integral_kernel_snd {s r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫ t, kernel s t r ∂radial = 1 := by
  simp_rw [← kernel_swap_right s _ r]
  rw [integral_radial]
  exact integral_kernel' (Ioo_subset_Ioc_self hs) (Ioo_subset_Ioc_self hr)

theorem integral_F_mul_kernel_snd (k : ℕ) {s r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) : ∫ t, F k t * kernel s t r ∂radial = F k s * F k r := by
  simp_rw [← kernel_swap_right s _ r]
  rw [integral_radial]
  exact integral_F_mul_kernel' k (Ioo_subset_Ioc_self hs) (Ioo_subset_Ioc_self hr)

theorem integrable_kernel_snd {s r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun t => kernel s t r) radial := by
  simp_rw [← kernel_swap_right s _ r]
  exact integrable_kernel (Ioo_subset_Ioc_self hs) (Ioo_subset_Ioc_self hr)

/-- Bounded functions are integrable for given `r`. -/
theorem integrable_mul_kernel_prod {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (radial.prod radial)) {C : ℝ}
    (hC : ∀ z, kernel z.1 z.2 r ≠ 0 → |f z| ≤ C) :
    Integrable (fun z => f z * kernel z.1 z.2 r) (radial.prod radial) := by
  refine ((integrable_kernel_prod (Ioo_subset_Ioc_self hr)).const_mul C).mono'
    (hf.mul (Measurable.aestronglyMeasurable (by fun_prop))) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _ _ _)]
  by_cases h : kernel z.1 z.2 r = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_right (hC z h) (kernel_nonneg _ _ _)

/-- The operator with the kernel `f (s, t) K(s, t, r)`, applied to `1`. -/
theorem memLp_integral_mul_kernel {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ z, kernel z.1 z.2 r ≠ 0 → |f z| ≤ C) :
    MemLp (fun s => ∫ t, f (s, t) * kernel s t r ∂radial) 2 radial := by
  have h1 : Measurable fun z : ℝ × ℝ => f z * kernel z.1 z.2 r := by fun_prop
  refine memLp_radial (C := C) h1.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (fun s hs => ?_) 2
  have h2 : ∀ᵐ t ∂radial, ‖f (s, t) * kernel s t r‖ ≤ C * kernel s t r := by
    refine .of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _ _ _)]
    by_cases h : kernel s t r = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (hC (s, t) h) (kernel_nonneg _ _ _)
  refine (norm_integral_le_of_norm_le ((integrable_kernel_snd hs hr).const_mul C) h2).trans_eq ?_
  rw [integral_const_mul, integral_kernel_snd hs hr, mul_one]

/-- The mean of `u(s) v(t)` for given `r` is integrable. -/
theorem integrable_mul_mul_kernel {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {u v : ℝ → ℝ} (hu : Measurable u)
    (hv : Measurable v) {A B : ℝ} (hA : ∀ t ∈ Ioc (0 : ℝ) 1, |u t| ≤ A)
    (hB : ∀ t ∈ Ioc (0 : ℝ) 1, |v t| ≤ B) :
    Integrable (fun z : ℝ × ℝ => u z.1 * v z.2 * kernel z.1 z.2 r) (radial.prod radial) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 1 (by simp))
  refine integrable_mul_kernel_prod (f := fun z => u z.1 * v z.2) (C := A * B) hr
    (Measurable.aestronglyMeasurable (by fun_prop)) fun z hz => ?_
  obtain ⟨h1, h2, -⟩ := mem_of_kernel_ne_zero hz
  rw [abs_mul]
  exact mul_le_mul (hA _ h1) (hB _ h2) (abs_nonneg _) hA0

/-- The mean of `F_k(s) v(t)` for given `r`. -/
theorem integral_F_mul_mul_kernel {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {v : ℝ → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : ∀ t ∈ Ioc (0 : ℝ) 1, |v t| ≤ C) (k : ℕ) :
    ∫ z, F k z.1 * v z.2 * kernel z.1 z.2 r ∂radial.prod radial = F k r * coeff v k := by
  have h1 := integrable_mul_mul_kernel hr (continuous_F k).measurable hv
    (fun t _ => abs_F_le_one k t) hC
  refine (integral_prod_symm _ h1).trans ?_
  rw [coeff, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_radial] with t ht
  have h3 (s : ℝ) : F k s * v t * kernel s t r = v t * (F k s * kernel t s r) := by
    rw [kernel_swap_left t s r]
    ring
  simp_rw [h3]
  rw [integral_const_mul, integral_F_mul_kernel_snd k ht hr]
  ring

/-- Parseval's identity for the mean of `u(s) v(t)` for given `r`. -/
theorem hasSum_mean_mul {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {u v : ℝ → ℝ} (hu : Measurable u)
    (hv : Measurable v) {A B : ℝ} (hA : ∀ t ∈ Ioc (0 : ℝ) 1, |u t| ≤ A)
    (hB : ∀ t ∈ Ioc (0 : ℝ) 1, |v t| ≤ B) :
    HasSum (fun k => F k r * (coeff u k * coeff v k / N k))
      (∫ z, u z.1 * v z.2 * kernel z.1 z.2 r ∂radial.prod radial) := by
  have hu2 : MemLp u 2 radial :=
    memLp_radial hu.aestronglyMeasurable (fun t ht => hA t (Ioo_subset_Ioc_self ht)) 2
  set w := fun s => ∫ t, v t * kernel s t r ∂radial
  have hw : MemLp w 2 radial := memLp_integral_mul_kernel (f := fun z => v z.2) hr (by fun_prop)
    fun z hz => hB _ (mem_of_kernel_ne_zero hz).2.1
  have h1 (p : ℝ → ℝ) (hp : Measurable p) (D : ℝ) (hD : ∀ t ∈ Ioc (0 : ℝ) 1, |p t| ≤ D) :
      ∫ s, p s * w s ∂radial = ∫ z, p z.1 * v z.2 * kernel z.1 z.2 r ∂radial.prod radial := by
    refine Eq.trans ?_ (integral_prod _ (integrable_mul_mul_kernel hr hp hv hD hB)).symm
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [w, ← integral_const_mul, mul_assoc]
  have h2 (k : ℕ) : coeff w k = F k r * coeff v k := by
    rw [← integral_F_mul_mul_kernel hr hv hB k, ← h1 _ (continuous_F k).measurable 1
      fun t _ => abs_F_le_one k t, coeff]
    simp_rw [mul_comm]
  have h3 := hasSum_coeff hu2 hw
  rw [h1 u hu A hA] at h3
  refine h3.congr_fun fun k => ?_
  rw [h2]
  ring

/-! ### The energy for given `r` -/

/-- Projection to `[0, 1]`. -/
private noncomputable def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem clamp_mem (x : ℝ) : clamp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem lipschitzWith_clamp : LipschitzWith 1 clamp :=
  (LipschitzWith.id.const_min 1).const_max 0

private theorem clamp_eventuallyEq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : clamp =ᶠ[𝓝 x] id := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  simp [clamp, hy.1.le, hy.2.le]

/-- A product of a function of `s` and a function of `t`, both Lipschitz on `[0, 1]`, extended to a
Lipschitz function on the plane. -/
private theorem exists_lipschitz_mul {p q : ℝ → ℝ} {P Q : ℝ≥0} (hp : LipschitzOnWith P p (Icc 0 1))
    (hq : LipschitzWith Q q) :
    ∃ K, LipschitzWith K fun z : ℝ × ℝ => p (clamp z.1) * q (clamp z.2) := by
  have hp' : LipschitzWith P (p ∘ clamp) := by
    have := (hp.comp (lipschitzWith_clamp.lipschitzOnWith (s := univ)) fun x _ => clamp_mem x)
    rw [lipschitzOnWith_univ, mul_one] at this
    exact this
  have hq' : LipschitzWith Q (q ∘ clamp) := by simpa using hq.comp lipschitzWith_clamp
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hp.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hq.continuous.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  refine ⟨A.toNNReal * Q + B.toNNReal * P, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h1 := (hp'.dist_le_mul x.1 y.1).trans (mul_le_mul_of_nonneg_left
    (le_max_left (dist x.1 y.1) (dist x.2 y.2)) P.2)
  have h2 := (hq'.dist_le_mul x.2 y.2).trans (mul_le_mul_of_nonneg_left
    (le_max_right (dist x.1 y.1) (dist x.2 y.2)) Q.2)
  rw [← Prod.dist_eq] at h1 h2
  rw [Real.dist_eq] at h1 h2 ⊢
  simp only [Function.comp_apply] at h1 h2
  have h3 := hA _ (clamp_mem x.1)
  have h4 := hB _ (clamp_mem y.2)
  rw [Real.norm_eq_abs] at h3 h4
  push_cast
  rw [Real.coe_toNNReal _ hA0, Real.coe_toNNReal _ hB0]
  calc |p (clamp x.1) * q (clamp x.2) - p (clamp y.1) * q (clamp y.2)|
      = |p (clamp x.1) * (q (clamp x.2) - q (clamp y.2)) +
          (p (clamp x.1) - p (clamp y.1)) * q (clamp y.2)| := by ring_nf
    _ ≤ |p (clamp x.1)| * |q (clamp x.2) - q (clamp y.2)| +
          |p (clamp x.1) - p (clamp y.1)| * |q (clamp y.2)| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ A * (Q * dist x y) + P * dist x y * B := by gcongr
    _ = _ := by ring

/-- For given `r` the mean of `c̄ F_k'(s) g'(t)` is `β_k² F_k(r) ĝ_k`. -/
theorem integral_deriv_F_mul_deriv_mul_cBar {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg : ∃ K, LipschitzWith K g) (k : ℕ) :
    ∫ z, deriv (F k) z.1 * deriv g z.2 * cBar z.1 z.2 r * kernel z.1 z.2 r ∂radial.prod radial =
      tanRoot k ^ 2 * (F k r * coeff g k) := by
  set p := deriv (F k)
  have hp : ContDiff ℝ ⊤ p := contDiff_deriv_F k
  obtain ⟨Q, hQ⟩ := hg
  obtain ⟨P, hP⟩ := (hp.of_le (m := 1) (by simp)).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (0 : ℝ) 1) isCompact_Icc
  obtain ⟨L, hL⟩ := exists_lipschitz_mul hP hQ
  have h1 := integral_rule_three hr ⟨L, hL⟩
  have h2 : clamp 1 = 1 := by simp [clamp]
  have h3 : p 1 = 0 := deriv_F_one k
  simp only [h2, h3, zero_mul, intervalIntegral.integral_zero] at h1
  rw [integral_density (fun z =>
    fderiv ℝ (fun z : ℝ × ℝ => p (clamp z.1) * g (clamp z.2)) z (1, 0) +
    cBar z.1 z.2 r * fderiv ℝ (fun z : ℝ × ℝ => p (clamp z.1) * g (clamp z.2)) z (0, 1) +
      2 / z.1 * (p (clamp z.1) * g (clamp z.2)))] at h1
  -- the derivatives of the product
  have hd : ∀ᵐ t ∂radial, DifferentiableAt ℝ g t :=
    ae_radial_iff.2 (hQ.ae_differentiableAt_real.mono fun t ht _ => ht)
  have h4 : ∀ᵐ z ∂radial.prod radial,
      (fderiv ℝ (fun z : ℝ × ℝ => p (clamp z.1) * g (clamp z.2)) z (1, 0) +
        cBar z.1 z.2 r * fderiv ℝ (fun z : ℝ × ℝ => p (clamp z.1) * g (clamp z.2)) z (0, 1) +
          2 / z.1 * (p (clamp z.1) * g (clamp z.2))) * kernel z.1 z.2 r =
      p z.1 * deriv g z.2 * cBar z.1 z.2 r * kernel z.1 z.2 r -
        tanRoot k ^ 2 * (F k z.1 * g z.2 * kernel z.1 z.2 r) := by
    filter_upwards [ae_mem_radial_prod, Measure.quasiMeasurePreserving_snd.ae hd] with z hz hg'
    have e1 : (fun z : ℝ × ℝ => p (clamp z.1) * g (clamp z.2)) =ᶠ[𝓝 z] fun z => p z.1 * g z.2 := by
      have a1 := (clamp_eventuallyEq hz.1).comp_tendsto continuous_fst.continuousAt
      have a2 := (clamp_eventuallyEq hz.2).comp_tendsto continuous_snd.continuousAt
      filter_upwards [a1, a2] with y h5 h6
      simp only [Function.comp_apply, id] at h5 h6
      rw [h5, h6]
    have e0 : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
      hasFDerivAt_snd
    have e2 : HasFDerivAt (fun z : ℝ × ℝ => p z.1 * g z.2) _ z :=
      (((hp.differentiable (by simp) z.1).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst)).mul
        (hg'.hasDerivAt.comp_hasFDerivAt z e0)
    have e3 := e1.eq_of_nhds
    rw [e1.fderiv_eq, e2.fderiv, e3]
    have e4 := mul_deriv_deriv_F k z.1
    have hz1 := hz.1.1.ne'
    have e5 : deriv p z.1 = -(tanRoot k ^ 2 * F k z.1) - 2 / z.1 * p z.1 := by
      field_simp
      linear_combination e4
    simp [e5]
    ring
  rw [integral_congr_ae h4] at h1
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hQ.continuous.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
  have hg0 : Measurable (deriv g) := measurable_deriv g
  have hp0 := hp.continuous.measurable
  have i1 : Integrable (fun z : ℝ × ℝ => p z.1 * deriv g z.2 * cBar z.1 z.2 r * kernel z.1 z.2 r)
      (radial.prod radial) := by
    refine integrable_mul_kernel_prod (f := fun z => p z.1 * deriv g z.2 * cBar z.1 z.2 r)
      (C := A * Q * 1) hr (Measurable.aestronglyMeasurable (by fun_prop)) fun z hz => ?_
    obtain ⟨h5, h6, -⟩ := mem_of_kernel_ne_zero hz
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hA _ (Ioc_subset_Icc_self h5)) (norm_deriv_le_of_lipschitz hQ)
      (abs_nonneg _) hA0) (abs_cBar_le hz) (abs_nonneg _) (by positivity)
  have hB' : ∀ t ∈ Ioc (0 : ℝ) 1, |g t| ≤ B := fun t ht => hB t (Ioc_subset_Icc_self ht)
  have i2 := (integrable_mul_mul_kernel hr (continuous_F k).measurable hQ.continuous.measurable
    (fun t _ => abs_F_le_one k t) hB').const_mul (tanRoot k ^ 2)
  rw [integral_sub i1 i2, integral_const_mul,
    integral_F_mul_mul_kernel hr hQ.continuous.measurable hB' k] at h1
  linarith

/-- The mean of `c̄ g₁'(s) g₂'(t)` for given `r`. -/
theorem hasSum_mean_deriv {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {g₁ g₂ : ℝ → ℝ}
    (h₁ : ∃ K, LipschitzWith K g₁) (h₂ : ∃ K, LipschitzWith K g₂) :
    HasSum (fun k => tanRoot k ^ 2 * (F k r * (coeff g₁ k * coeff g₂ k / N k)))
      (∫ z, deriv g₁ z.1 * deriv g₂ z.2 * cBar z.1 z.2 r * kernel z.1 z.2 r
        ∂radial.prod radial) := by
  have h₁' := h₁
  have h₂' := h₂
  obtain ⟨K₁, hK₁⟩ := h₁
  obtain ⟨K₂, hK₂⟩ := h₂
  have hm₁ : Measurable (deriv g₁) := measurable_deriv g₁
  have hm₂ : Measurable (deriv g₂) := measurable_deriv g₂
  have hb (z : ℝ × ℝ) (hz : kernel z.1 z.2 r ≠ 0) : |deriv g₂ z.2 * cBar z.1 z.2 r| ≤ K₂ := by
    rw [abs_mul]
    exact (mul_le_mul (norm_deriv_le_of_lipschitz hK₂) (abs_cBar_le hz) (abs_nonneg _)
      K₂.2).trans_eq (mul_one _)
  set w := fun s => ∫ t, deriv g₂ t * cBar s t r * kernel s t r ∂radial
  have hw : MemLp w 2 radial := memLp_integral_mul_kernel
    (f := fun z => deriv g₂ z.2 * cBar z.1 z.2 r) hr (by fun_prop) hb
  have h3 (p : ℝ → ℝ) (hp : Measurable p) (D : ℝ) (hD : ∀ t ∈ Icc (0 : ℝ) 1, |p t| ≤ D) :
      ∫ s, p s * w s ∂radial =
        ∫ z, p z.1 * deriv g₂ z.2 * cBar z.1 z.2 r * kernel z.1 z.2 r ∂radial.prod radial := by
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 (by simp))
    have i1 : Integrable (fun z : ℝ × ℝ => p z.1 * deriv g₂ z.2 * cBar z.1 z.2 r *
        kernel z.1 z.2 r) (radial.prod radial) := by
      refine integrable_mul_kernel_prod (f := fun z => p z.1 * deriv g₂ z.2 * cBar z.1 z.2 r)
        (C := D * K₂) hr (Measurable.aestronglyMeasurable (by fun_prop)) fun z hz => ?_
      rw [mul_assoc, abs_mul]
      exact mul_le_mul (hD _ (Ioc_subset_Icc_self (mem_of_kernel_ne_zero hz).1)) (hb z hz)
        (abs_nonneg _) hD0
    refine Eq.trans ?_ (integral_prod _ i1).symm
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [w, ← integral_const_mul, mul_assoc]
  have h4 := hasSum_deriv (memLp_deriv_of_lipschitz h₁' 2) hw
  rw [h3 _ hm₁ K₁ fun t _ => norm_deriv_le_of_lipschitz hK₁] at h4
  refine h4.congr_fun fun k => ?_
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_deriv_F k).continuousOn
  have h5 : ∫ s, w s * deriv (F k) s ∂radial = tanRoot k ^ 2 * (F k r * coeff g₂ k) := by
    rw [← integral_deriv_F_mul_deriv_mul_cBar hr h₂' k,
      ← h3 _ (continuous_deriv_F k).measurable A hA]
    simp_rw [mul_comm]
  rw [h5, integral_deriv_mul_deriv_F (ac_of_lipschitz h₁' 0 1)]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [tanRoot_zero]
  · have := (tanRoot_pos hk).ne'
    have := (N_pos k).ne'
    field_simp

/-- The marginals for given `r` are `3s² ds` and `3t² dt`. -/
theorem integral_marginals {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {u : ℝ → ℝ} (hu : Measurable u) {A : ℝ}
    (hA : ∀ t ∈ Ioc (0 : ℝ) 1, |u t| ≤ A) :
    (Integrable (fun z : ℝ × ℝ => u z.1 * kernel z.1 z.2 r) (radial.prod radial) ∧
      ∫ z, u z.1 * kernel z.1 z.2 r ∂radial.prod radial = ∫ s, u s ∂radial) ∧
    Integrable (fun z : ℝ × ℝ => u z.2 * kernel z.1 z.2 r) (radial.prod radial) ∧
      ∫ z, u z.2 * kernel z.1 z.2 r ∂radial.prod radial = ∫ s, u s ∂radial := by
  have i1 : Integrable (fun z : ℝ × ℝ => u z.1 * kernel z.1 z.2 r) (radial.prod radial) :=
    integrable_mul_kernel_prod (f := fun z => u z.1) hr (Measurable.aestronglyMeasurable
      (by fun_prop)) fun z hz => hA _ (mem_of_kernel_ne_zero hz).1
  have i2 : Integrable (fun z : ℝ × ℝ => u z.2 * kernel z.1 z.2 r) (radial.prod radial) :=
    integrable_mul_kernel_prod (f := fun z => u z.2) hr (Measurable.aestronglyMeasurable
      (by fun_prop)) fun z hz => hA _ (mem_of_kernel_ne_zero hz).2.1
  refine ⟨⟨i1, ?_⟩, i2, ?_⟩
  · rw [integral_prod _ i1]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_radial] with s hs
    rw [integral_const_mul, integral_kernel_snd hs hr, mul_one]
  · rw [integral_prod_symm _ i2]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_radial] with t ht
    have h1 (s : ℝ) : kernel s t r = kernel t s r := (kernel_swap_left s t r).symm
    simp only [h1]
    rw [integral_const_mul, integral_kernel_snd ht hr, mul_one]

/-- **Theorem 5.6 (v)** for given `r` and all Lipschitz functions `g₁`, `g₂`. For all functions of
finite energy it is `variance_le_energy_of_finiteEnergy`. -/
theorem variance_le_energy {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {g₁ g₂ : ℝ → ℝ}
    (h₁ : ∃ K, LipschitzWith K g₁) (h₂ : ∃ K, LipschitzWith K g₂) :
    besselZero 3 ^ 2 * ((∫ z : ℝ × ℝ, (g₁ z.1 + g₂ z.2) ^ 2 * density r z.1 z.2) -
        (∫ z : ℝ × ℝ, (g₁ z.1 + g₂ z.2) * density r z.1 z.2) ^ 2) ≤
      ∫ z : ℝ × ℝ, (deriv g₁ z.1 ^ 2 + deriv g₂ z.2 ^ 2 +
        2 * cBar z.1 z.2 r * deriv g₁ z.1 * deriv g₂ z.2) * density r z.1 z.2 := by
  have h₁' := h₁
  have h₂' := h₂
  obtain ⟨K₁, hK₁⟩ := h₁
  obtain ⟨K₂, hK₂⟩ := h₂
  have hm₁ : Measurable g₁ := hK₁.continuous.measurable
  have hm₂ : Measurable g₂ := hK₂.continuous.measurable
  have hd₁ : Measurable (deriv g₁) := measurable_deriv g₁
  have hd₂ : Measurable (deriv g₂) := measurable_deriv g₂
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hK₁.continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hK₂.continuous.continuousOn
  have hA' : ∀ t ∈ Ioc (0 : ℝ) 1, |g₁ t| ≤ A := fun t ht => hA t (Ioc_subset_Icc_self ht)
  have hB' : ∀ t ∈ Ioc (0 : ℝ) 1, |g₂ t| ≤ B := fun t ht => hB t (Ioc_subset_Icc_self ht)
  have sq_le {x C : ℝ} (h : |x| ≤ C) : |x ^ 2| ≤ C ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [integral_density (fun z => (g₁ z.1 + g₂ z.2) ^ 2),
    integral_density (fun z => g₁ z.1 + g₂ z.2),
    integral_density (fun z => deriv g₁ z.1 ^ 2 + deriv g₂ z.2 ^ 2 +
        2 * cBar z.1 z.2 r * deriv g₁ z.1 * deriv g₂ z.2)]
  -- the mean
  obtain ⟨⟨m1, m2⟩, -⟩ := integral_marginals hr hm₁ hA'
  obtain ⟨-, m3, m4⟩ := integral_marginals hr hm₂ hB'
  have hmean : ∫ z, (g₁ z.1 + g₂ z.2) * kernel z.1 z.2 r ∂radial.prod radial =
      coeff g₁ 0 + coeff g₂ 0 := by
    simp_rw [add_mul]
    rw [integral_add m1 m3, m2, m4]
    simp [coeff, F_zero_left]
  -- the mean of the square
  obtain ⟨⟨s1, s2⟩, -⟩ := integral_marginals hr (hm₁.pow_const 2) fun t ht => sq_le (hA' t ht)
  obtain ⟨-, s3, s4⟩ := integral_marginals hr (hm₂.pow_const 2) fun t ht => sq_le (hB' t ht)
  have s5 := integrable_mul_mul_kernel hr hm₁ hm₂ hA' hB'
  have hsq : HasSum (fun k => (coeff g₁ k ^ 2 + coeff g₂ k ^ 2 +
      2 * F k r * coeff g₁ k * coeff g₂ k) / N k)
      (∫ z, (g₁ z.1 + g₂ z.2) ^ 2 * kernel z.1 z.2 r ∂radial.prod radial) := by
    have e1 (z : ℝ × ℝ) : (g₁ z.1 + g₂ z.2) ^ 2 * kernel z.1 z.2 r =
        g₁ z.1 ^ 2 * kernel z.1 z.2 r + g₂ z.2 ^ 2 * kernel z.1 z.2 r +
          2 * (g₁ z.1 * g₂ z.2 * kernel z.1 z.2 r) := by ring
    simp_rw [e1]
    rw [integral_add (f := fun z : ℝ × ℝ => g₁ z.1 ^ 2 * kernel z.1 z.2 r +
      g₂ z.2 ^ 2 * kernel z.1 z.2 r) (s1.add s3) (s5.const_mul 2), integral_add s1 s3, s2, s4,
      integral_const_mul]
    have e2 := hasSum_coeff (memLp_of_lipschitz h₁' 2) (memLp_of_lipschitz h₁' 2)
    have e3 := hasSum_coeff (memLp_of_lipschitz h₂' 2) (memLp_of_lipschitz h₂' 2)
    simp_rw [pow_two (g₁ _), pow_two (g₂ _)]
    refine ((e2.add e3).add ((hasSum_mean_mul hr hm₁ hm₂ hA' hB').mul_left 2)).congr_fun fun k => ?_
    ring
  -- the energy
  have hD₁ : ∀ t ∈ Ioc (0 : ℝ) 1, |deriv g₁ t| ≤ K₁ := fun t _ => norm_deriv_le_of_lipschitz hK₁
  have hD₂ : ∀ t ∈ Ioc (0 : ℝ) 1, |deriv g₂ t| ≤ K₂ := fun t _ => norm_deriv_le_of_lipschitz hK₂
  obtain ⟨⟨t1, t2⟩, -⟩ := integral_marginals hr (hd₁.pow_const 2) fun t ht => sq_le (hD₁ t ht)
  obtain ⟨-, t3, t4⟩ := integral_marginals hr (hd₂.pow_const 2) fun t ht => sq_le (hD₂ t ht)
  have t5 : Integrable (fun z : ℝ × ℝ => deriv g₁ z.1 * deriv g₂ z.2 * cBar z.1 z.2 r *
      kernel z.1 z.2 r) (radial.prod radial) := by
    refine integrable_mul_kernel_prod (f := fun z => deriv g₁ z.1 * deriv g₂ z.2 * cBar z.1 z.2 r)
      (C := K₁ * K₂ * 1) hr (Measurable.aestronglyMeasurable (by fun_prop)) fun z hz => ?_
    obtain ⟨h5, h6, -⟩ := mem_of_kernel_ne_zero hz
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hD₁ _ h5) (hD₂ _ h6) (abs_nonneg _) K₁.2) (abs_cBar_le hz)
      (abs_nonneg _) (by positivity)
  have hen : HasSum (fun k => tanRoot k ^ 2 * ((coeff g₁ k ^ 2 + coeff g₂ k ^ 2 +
      2 * F k r * coeff g₁ k * coeff g₂ k) / N k))
      (∫ z, (deriv g₁ z.1 ^ 2 + deriv g₂ z.2 ^ 2 +
        2 * cBar z.1 z.2 r * deriv g₁ z.1 * deriv g₂ z.2) * kernel z.1 z.2 r
          ∂radial.prod radial) := by
    have e1 (z : ℝ × ℝ) : (deriv g₁ z.1 ^ 2 + deriv g₂ z.2 ^ 2 +
        2 * cBar z.1 z.2 r * deriv g₁ z.1 * deriv g₂ z.2) * kernel z.1 z.2 r =
        deriv g₁ z.1 ^ 2 * kernel z.1 z.2 r + deriv g₂ z.2 ^ 2 * kernel z.1 z.2 r +
          2 * (deriv g₁ z.1 * deriv g₂ z.2 * cBar z.1 z.2 r * kernel z.1 z.2 r) := by ring
    simp_rw [e1]
    rw [integral_add (f := fun z : ℝ × ℝ => deriv g₁ z.1 ^ 2 * kernel z.1 z.2 r +
      deriv g₂ z.2 ^ 2 * kernel z.1 z.2 r) (t1.add t3) (t5.const_mul 2), integral_add t1 t3, t2, t4,
      integral_const_mul]
    have e2 := hasSum_energy h₁' h₁'
    have e3 := hasSum_energy h₂' h₂'
    simp_rw [pow_two (deriv g₁ _), pow_two (deriv g₂ _)]
    refine ((e2.add e3).add ((hasSum_mean_deriv hr h₁' h₂').mul_left 2)).congr_fun fun k => ?_
    ring
  rw [hmean]
  set a := fun k => (coeff g₁ k ^ 2 + coeff g₂ k ^ 2 + 2 * F k r * coeff g₁ k * coeff g₂ k) / N k
  have ha (k : ℕ) : 0 ≤ a k := by
    refine div_nonneg ?_ (N_pos k).le
    have h3 := abs_le.1 (abs_F_le_one k r)
    nlinarith [
      mul_nonneg (by linarith [h3.1] : 0 ≤ 1 + F k r) (sq_nonneg (coeff g₁ k + coeff g₂ k)),
      mul_nonneg (by linarith [h3.2] : 0 ≤ 1 - F k r) (sq_nonneg (coeff g₁ k - coeff g₂ k))]
  have ha0 : a 0 = (coeff g₁ 0 + coeff g₂ 0) ^ 2 := by
    simp only [a, F_zero_left, N_zero]
    ring
  have h3 := (hen.sub (hsq.mul_left (besselZero 3 ^ 2))).add
    (hasSum_ite_eq 0 (besselZero 3 ^ 2 * a 0))
  have h4 := h3.nonneg fun k => ?_
  · rw [ha0] at h4
    linarith
  · change 0 ≤ tanRoot k ^ 2 * a k - besselZero 3 ^ 2 * a k + _
    rcases eq_or_ne k 0 with rfl | hk
    · simp [tanRoot_zero]
    · rw [ite_eq_right hk, add_zero, ← sub_mul, ← tanRoot_one]
      refine mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (tanRoot_nonneg 1) ?_ 2)) (ha k)
      exact strictMono_tanRoot.monotone (Nat.one_le_iff_ne_zero.2 hk)

end ThreePoints
