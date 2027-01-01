/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.Resolvent
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Comparison for subsolutions of the heat equation

Let `φ i` be an eigenbasis of a compact metric space with a finite measure, with the eigenvalues
`l i`, such that the energy is the series `∑ l i * (∫ φ i * u) ^ 2` (`HasEnergySeries`). The heat
semigroup multiplies the coefficient `∫ φ i * b` by `exp (-(t * l i))`.

* `MetricMeasure.IsEigenbasis.integral_mul_le_of_subsolution`: the comparison for one implicit Euler
  step.
* `MetricMeasure.IsEigenbasis.integral_mul_le_heat`: **the comparison for subsolutions of the heat
  equation**, tested with functions `b ≥ 0`.
* `MetricMeasure.IsEigenbasis.exists_heat`: the heat semigroup preserves positivity and the
  integral.
* `MetricMeasure.IsEigenbasis.integral_mul_eq_exp`: the heat semigroup does not depend on the
  eigenbasis.

No heat kernel and no regularity of the solutions is used: all statements are limits of the
statements for the powers of the resolvent `(1 - (t / N) * Δ)⁻¹`.
-/

open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology

namespace MetricMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {φ ψ : ℕ → X → ℝ}
  {l m : ℕ → ℝ}

/-- An eigenfunction with an eigenvalue `≠ 0` has the integral `0`. -/
theorem IsEigenbasis.mul_integral_eq_zero (h : IsEigenbasis μ φ l) (i : ℕ) :
    l i * ∫ x, φ i x ∂μ = 0 := by
  have h1 := h.weak i (fun _ => 1) ⟨0, LipschitzWith.const 1⟩
  have h2 (c : ℝ) : energy μ (φ i + fun _ => c) = energy μ (φ i) := by simp [energy, lipAt]
  rw [dirichlet, sub_eq_add_neg (φ i), show -(fun _ : X => (1 : ℝ)) = fun _ => -1 from rfl, h2,
    h2, sub_self, zero_div] at h1
  simpa using h1.symm

/-- The powers of the resolvent converge to the heat semigroup, for one eigenvalue `a`. -/
private theorem tendsto_inv_pow (T a : ℝ) :
    Tendsto (fun N : ℕ => (1 + T / N * a)⁻¹ ^ N) atTop (𝓝 (exp (-(T * a)))) := by
  rw [exp_neg]
  refine ((tendsto_one_add_div_pow_exp (T * a)).inv₀ (exp_ne_zero _)).congr fun N => ?_
  rw [inv_pow, div_mul_eq_mul_div]

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]

omit [CompactSpace X] in
/-- A function of the Laplacian with the value `1` at `0` does not change the integral. -/
private theorem IsEigenbasis.integral_eq (h : IsEigenbasis μ φ l) {b r : X → ℝ}
    (hb : MemLp b 2 μ) (hr : MemLp r 2 μ) {c : ℕ → ℝ} (hc : ∀ i, l i = 0 → c i = 1)
    (hrb : ∀ i, ∫ x, φ i x * r x ∂μ = c i * ∫ x, φ i x * b x ∂μ) :
    ∫ x, r x ∂μ = ∫ x, b x ∂μ := by
  have h1 : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  have h2 := h.hasSum_mul_integral h1 hr
  have h3 := h.hasSum_mul_integral h1 hb
  simp only [one_mul, mul_one] at h2 h3
  refine h2.unique (h3.congr_fun fun i => ?_)
  rw [hrb]
  rcases mul_eq_zero.1 (h.mul_integral_eq_zero i) with h4 | h4
  · rw [hc i h4, one_mul]
  · rw [h4, zero_mul, zero_mul]

/-- **The comparison for one step.** If `v` is Lipschitz and `v - t * Δ v ≤ f` in the weak sense,
then `v ≤ (1 - t * Δ)⁻¹ f`, tested with `b ≥ 0`. -/
theorem IsEigenbasis.integral_mul_le_of_subsolution (h : IsEigenbasis μ φ l)
    (hE : HasEnergySeries μ φ l) {v f b r : X → ℝ} (hv : ∃ K, LipschitzWith K v)
    (hf : MemLp f 2 μ) (hb : MemLp b 2 μ) (h0 : 0 ≤ᵐ[μ] b) {t : ℝ} (ht : 0 < t) (hr : MemLp r 2 μ)
    (hrb : ∀ i, ∫ x, φ i x * r x ∂μ = (1 + t * l i)⁻¹ * ∫ x, φ i x * b x ∂μ)
    (hsub : ∀ u : X → ℝ, (∃ K, LipschitzWith K u) → (∀ x, 0 ≤ u x) →
      ∫ x, v x * u x ∂μ + t * dirichlet μ v u ≤ ∫ x, f x * u x ∂μ) :
    ∫ x, v x * b x ∂μ ≤ ∫ x, f x * r x ∂μ := by
  have hv2 := memLp_two_of_lipschitz (μ := μ) hv
  have hl (i : ℕ) : 1 ≤ 1 + t * l i := le_add_of_nonneg_right (mul_nonneg ht.le (h.nonneg i))
  have hA := ((h.hasSum_sq_integral hv2).add ((hE v hv).mul_left t)).add (h.hasSum_sq_integral hf)
  set A := (∫ x, v x ^ 2 ∂μ) + t * energy μ v + ∫ x, f x ^ 2 ∂μ
  have hA0 : 0 ≤ A := hA.nonneg fun i => by
    have := h.nonneg i
    positivity
  have key (δ : ℝ) (hδ : 0 < δ) : (∫ x, v x * b x ∂μ) - ∫ x, f x * r x ∂μ ≤ δ * (A + 1) := by
    obtain ⟨w, hw, hw0, hs, hwε⟩ :=
      h.exists_nonneg_approx hE hb h0 ht (ε := 2 * δ ^ 2) (by positivity)
    have hw2 := memLp_two_of_lipschitz (μ := μ) hw
    have h1 := hsub w hw hw0
    have h2 := ((h.hasSum_mul_integral hv2 hb).sub (h.hasSum_mul_integral hf hr)).sub
      (((h.hasSum_mul_integral hv2 hw2).add ((h.hasSum_dirichlet hE hv hw).mul_left t)).sub
        (h.hasSum_mul_integral hf hw2))
    have h3 := hasSum_le (fun i => ?_) h2 ((hA.mul_left δ).add (hs.hasSum.mul_left (2 * δ)⁻¹))
    · have h4 := mul_le_mul_of_nonneg_left hwε (inv_nonneg.2 (by positivity : 0 ≤ 2 * δ))
      have h5 : (2 * δ)⁻¹ * (2 * δ ^ 2) = δ := by field_simp
      linarith
    · rw [← hrb i]
      have h4 : ∫ x, φ i x * b x ∂μ = (1 + t * l i) * ∫ x, φ i x * r x ∂μ := by
        rw [hrb i, mul_inv_cancel_left₀ (zero_lt_one.trans_le (hl i)).ne']
      rw [h4]
      generalize ∫ x, φ i x * v x ∂μ = p, ∫ x, φ i x * r x ∂μ = q, ∫ x, φ i x * f x ∂μ = g,
        ∫ x, φ i x * w x ∂μ = z
      have h5 (x y : ℝ) : x * y ≤ δ * x ^ 2 + (2 * δ)⁻¹ * (y ^ 2 / 2) := by
        have h6 : δ * x ^ 2 + (2 * δ)⁻¹ * (y ^ 2 / 2) - x * y = δ * (x - y / (2 * δ)) ^ 2 := by
          field_simp
          ring
        have h7 := mul_nonneg hδ.le (sq_nonneg (x - y / (2 * δ)))
        linarith
      have h6 := mul_le_mul_of_nonneg_left (h5 p (q - z)) (zero_le_one.trans (hl i))
      have h7 := h5 g (z - q)
      have h8 : (2 * δ)⁻¹ * ((z - q) ^ 2 / 2) ≤ (1 + t * l i) * ((2 * δ)⁻¹ * ((z - q) ^ 2 / 2)) :=
        le_mul_of_one_le_left (by positivity) (hl i)
      calc _ = (1 + t * l i) * (p * (q - z)) + g * (z - q) := by ring
        _ ≤ _ := (add_le_add h6 (h7.trans (add_le_add_right h8 _)))
        _ = _ := by ring
  refine sub_nonpos.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  refine (key (ε / (A + 1)) (by positivity)).trans_eq ?_
  rw [zero_add, div_mul_cancel₀ _ (by positivity)]

/-- `k` steps of the implicit Euler method with the step `τ`. -/
private theorem IsEigenbasis.integral_mul_le_steps (h : IsEigenbasis μ φ l)
    (hE : HasEnergySeries μ φ l) {v v' : ℝ → X → ℝ} {s₀ s₁ C : ℝ}
    (hv : ∀ s ∈ Icc s₀ s₁, ∃ K, LipschitzWith K (v s)) (hv' : ∀ s ∈ Icc s₀ s₁, Continuous (v' s))
    (hC : ∀ s ∈ Icc s₀ s₁, ∀ s' ∈ Icc s₀ s₁, ∀ x,
      |v s x - v s' x - (s - s') * v' s x| ≤ C * (s - s') ^ 2)
    (hsub : ∀ s ∈ Icc s₀ s₁, ∀ u : X → ℝ, (∃ K, LipschitzWith K u) → (∀ x, 0 ≤ u x) →
      ∫ x, v' s x * u x ∂μ + dirichlet μ (v s) u ≤ 0)
    {τ : ℝ} (hτ : 0 < τ) (k : ℕ) (hk : s₀ + k * τ ≤ s₁) {b : X → ℝ} (hb : MemLp b 2 μ)
    (h0 : 0 ≤ᵐ[μ] b) :
    ∫ x, v (s₀ + k * τ) x * b x ∂μ ≤ ∑' i, (1 + τ * l i)⁻¹ ^ k *
      ((∫ x, φ i x * v s₀ x ∂μ) * ∫ x, φ i x * b x ∂μ) + k * (C * τ ^ 2) * ∫ x, b x ∂μ := by
  induction k generalizing b with
  | zero =>
    have h1 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, by simpa using hk⟩
    have h2 := h.hasSum_mul_integral (memLp_two_of_lipschitz (μ := μ) (hv _ h1)) hb
    simp [h2.tsum_eq]
  | succ k ih =>
    have hk0 : 0 ≤ k * τ := by positivity
    have hk1 : s₀ + (k + 1 : ℕ) * τ = s₀ + k * τ + τ := by push_cast; ring
    rw [hk1] at hk ⊢
    set s := s₀ + k * τ
    have hs : s ∈ Icc s₀ s₁ := ⟨by linarith, by linarith⟩
    have hs' : s + τ ∈ Icc s₀ s₁ := ⟨by linarith, hk⟩
    have hvs := memLp_two_of_lipschitz (μ := μ) (hv _ hs)
    have hf : MemLp (fun x => v s x + C * τ ^ 2) 2 μ := hvs.add (memLp_const _)
    obtain ⟨r, hr, hr0, hrb⟩ := h.exists_resolvent hE hb h0 hτ
    have h1 := h.integral_mul_le_of_subsolution hE (hv _ hs') hf hb h0 hτ hr hrb
      fun u hu hu0 => by
        have hu2 := memLp_two_of_lipschitz (μ := μ) hu
        have h2 := hsub _ hs' u hu hu0
        have h3 : Integrable (fun x => v (s + τ) x * u x) μ :=
          (memLp_two_of_lipschitz (hv _ hs')).integrable_mul hu2
        have hv'2 : MemLp (v' (s + τ)) 2 μ :=
          (hv' _ hs').memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have h4 : Integrable (fun x => v' (s + τ) x * u x) μ := hv'2.integrable_mul hu2
        have h5 : (∫ x, v (s + τ) x * u x ∂μ) - τ * ∫ x, v' (s + τ) x * u x ∂μ ≤
            ∫ x, (v s x + C * τ ^ 2) * u x ∂μ := by
          rw [← integral_const_mul, ← integral_sub h3 (h4.const_mul τ)]
          refine integral_mono (h3.sub (h4.const_mul τ)) (hf.integrable_mul hu2) fun x => ?_
          have h6 := (abs_le.1 (hC _ hs' _ hs x)).2
          rw [add_sub_cancel_left] at h6
          have h7 := mul_le_mul_of_nonneg_right
            (show v (s + τ) x - τ * v' (s + τ) x ≤ v s x + C * τ ^ 2 by linarith) (hu0 x)
          calc _ = (v (s + τ) x - τ * v' (s + τ) x) * u x := by ring
            _ ≤ _ := h7
        have h6 := mul_le_mul_of_nonneg_left h2 hτ.le
        linarith
    have h2 := ih (by linarith) hr hr0
    have h3 : ∫ x, r x ∂μ = ∫ x, b x ∂μ := h.integral_eq hb hr (fun i hi => by simp [hi]) hrb
    have h4 : ∫ x, (v s x + C * τ ^ 2) * r x ∂μ =
        (∫ x, v s x * r x ∂μ) + C * τ ^ 2 * ∫ x, b x ∂μ := by
      have h5 : Integrable (fun x => v s x * r x) μ := hvs.integrable_mul hr
      simp only [add_mul]
      rw [integral_add h5 ((hr.integrable one_le_two).const_mul _), integral_const_mul, h3]
    have h5 : ∑' i, (1 + τ * l i)⁻¹ ^ k * ((∫ x, φ i x * v s₀ x ∂μ) * ∫ x, φ i x * r x ∂μ) =
        ∑' i, (1 + τ * l i)⁻¹ ^ (k + 1) *
          ((∫ x, φ i x * v s₀ x ∂μ) * ∫ x, φ i x * b x ∂μ) := tsum_congr fun i => by
      rw [hrb i]
      ring
    rw [h5, h3] at h2
    push_cast
    linarith

/-- **The comparison for subsolutions of the heat equation.** `v s` is a family of Lipschitz
functions with the derivative `v' s`, and `v' ≤ Δ v` in the weak sense. -/
theorem IsEigenbasis.integral_mul_le_heat (h : IsEigenbasis μ φ l) (hE : HasEnergySeries μ φ l)
    {v v' : ℝ → X → ℝ} {s₀ s₁ C : ℝ} (h01 : s₀ ≤ s₁)
    (hv : ∀ s ∈ Icc s₀ s₁, ∃ K, LipschitzWith K (v s)) (hv' : ∀ s ∈ Icc s₀ s₁, Continuous (v' s))
    (hC : ∀ s ∈ Icc s₀ s₁, ∀ s' ∈ Icc s₀ s₁, ∀ x,
      |v s x - v s' x - (s - s') * v' s x| ≤ C * (s - s') ^ 2)
    (hsub : ∀ s ∈ Icc s₀ s₁, ∀ u : X → ℝ, (∃ K, LipschitzWith K u) → (∀ x, 0 ≤ u x) →
      ∫ x, v' s x * u x ∂μ + dirichlet μ (v s) u ≤ 0)
    {b : X → ℝ} (hb : MemLp b 2 μ) (h0 : 0 ≤ᵐ[μ] b) :
    ∫ x, v s₁ x * b x ∂μ ≤ ∑' i, exp (-((s₁ - s₀) * l i)) *
      ((∫ x, φ i x * v s₀ x ∂μ) * ∫ x, φ i x * b x ∂μ) := by
  have h1 := h.hasSum_mul_integral
    (memLp_two_of_lipschitz (μ := μ) (hv s₀ ⟨le_rfl, h01⟩)) hb
  rcases h01.eq_or_lt with rfl | h01
  · simp [h1.tsum_eq]
  have hT : 0 < s₁ - s₀ := sub_pos.2 h01
  -- the sums converge
  have h2 : Tendsto (fun N : ℕ => ∑' i, (1 + (s₁ - s₀) / N * l i)⁻¹ ^ N *
      ((∫ x, φ i x * v s₀ x ∂μ) * ∫ x, φ i x * b x ∂μ)) atTop
      (𝓝 (∑' i, exp (-((s₁ - s₀) * l i)) *
        ((∫ x, φ i x * v s₀ x ∂μ) * ∫ x, φ i x * b x ∂μ))) := by
    refine tendsto_tsum_of_dominated_convergence h1.summable.norm
      (fun i => (tendsto_inv_pow _ _).mul_const _) (.of_forall fun N i => ?_)
    have h3 : 1 ≤ 1 + (s₁ - s₀) / N * l i :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) (h.nonneg i))
    rw [norm_mul, norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h3))
  -- the errors of the steps go to zero
  have h3 : Tendsto (fun N : ℕ => N * (C * ((s₁ - s₀) / N) ^ 2) * ∫ x, b x ∂μ) atTop (𝓝 0) := by
    have h4 := (tendsto_const_div_atTop_nhds_zero_nat
      (C * (s₁ - s₀) ^ 2 * ∫ x, b x ∂μ))
    refine h4.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    field_simp
  have h4 := h2.add h3
  rw [add_zero] at h4
  refine ge_of_tendsto h4 ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h5 : s₀ + N * ((s₁ - s₀) / N) = s₁ := by
    field_simp
    ring
  have h6 := h.integral_mul_le_steps hE hv hv' hC hsub (τ := (s₁ - s₀) / N) (by positivity) N
    h5.le hb h0
  rwa [h5] at h6

/-- The powers of the resolvent preserve positivity. -/
private theorem IsEigenbasis.exists_resolvent_pow (h : IsEigenbasis μ φ l)
    (hE : HasEnergySeries μ φ l) {τ : ℝ} (hτ : 0 < τ) (k : ℕ) {b : X → ℝ} (hb : MemLp b 2 μ)
    (h0 : 0 ≤ᵐ[μ] b) : ∃ r : X → ℝ, MemLp r 2 μ ∧ 0 ≤ᵐ[μ] r ∧
      ∀ i, ∫ x, φ i x * r x ∂μ = (1 + τ * l i)⁻¹ ^ k * ∫ x, φ i x * b x ∂μ := by
  induction k with
  | zero => exact ⟨b, hb, h0, by simp⟩
  | succ k ih =>
    obtain ⟨r, hr, hr0, hrb⟩ := ih
    obtain ⟨u, hu, hu0, hur⟩ := h.exists_resolvent hE hr hr0 hτ
    exact ⟨u, hu, hu0, fun i => by rw [hur, hrb, pow_succ', mul_assoc]⟩

/-- **The heat semigroup** of a function `b ≥ 0`. -/
theorem IsEigenbasis.exists_heat (h : IsEigenbasis μ φ l) (hE : HasEnergySeries μ φ l)
    {b : X → ℝ} (hb : MemLp b 2 μ) (h0 : 0 ≤ᵐ[μ] b) {t : ℝ} (ht : 0 ≤ t) :
    ∃ u : X → ℝ, MemLp u 2 μ ∧ 0 ≤ᵐ[μ] u ∧ ∫ x, u x ∂μ = ∫ x, b x ∂μ ∧
      ∀ i, ∫ x, φ i x * u x ∂μ = exp (-(t * l i)) * ∫ x, φ i x * b x ∂μ := by
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨b, hb, h0, rfl, by simp⟩
  have hs := (h.hasSum_sq_integral hb).summable
  have he (i : ℕ) : exp (-(t * l i)) ≤ 1 :=
    exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht.le (h.nonneg i)))
  obtain ⟨u, hu, hub⟩ := h.exists_memLp
    (c := fun i => exp (-(t * l i)) * ∫ x, φ i x * b x ∂μ) <|
    Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (exp_pos _).le (he i))) hs
  refine ⟨u, hu, ?_, h.integral_eq hb hu (fun i hi => by simp [hi]) hub, hub⟩
  -- the powers of the resolvent converge to `u` in `L²`
  have h1 : Tendsto (fun N : ℕ => ∑' i, ((1 + t / N * l i)⁻¹ ^ N * (∫ x, φ i x * b x ∂μ) -
      exp (-(t * l i)) * ∫ x, φ i x * b x ∂μ) ^ 2) atTop (𝓝 (∑' _ : ℕ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun i => ?_) (.of_forall fun N i => ?_)
    · simpa using (((tendsto_inv_pow t (l i)).mul_const (∫ x, φ i x * b x ∂μ)).sub_const
        (exp (-(t * l i)) * ∫ x, φ i x * b x ∂μ)).pow 2
    · have h3 : 1 ≤ 1 + t / N * l i :=
        le_add_of_nonneg_right (mul_nonneg (by positivity) (h.nonneg i))
      have h4 : (1 + t / N * l i)⁻¹ ^ N ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h3)
      have h5 : 0 ≤ (1 + t / N * l i)⁻¹ ^ N := by positivity
      rw [← sub_mul, mul_pow, norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 ?_)
      rw [abs_le]
      constructor <;> linarith [exp_pos (-(t * l i)), he i]
  rw [tsum_zero] at h1
  refine ae_nonneg_of_forall_exists_integral_sq_sub_le hu fun ε hε => ?_
  obtain ⟨N, hN, hN0⟩ := ((h1.eventually_lt_const hε).and (eventually_gt_atTop 0)).exists
  obtain ⟨r, hr, hr0, hrb⟩ := h.exists_resolvent_pow hE (τ := t / N) (by positivity) N hb h0
  refine ⟨r, hr, hr0, le_trans (le_of_eq ?_) hN.le⟩
  refine (h.hasSum_sq_integral (hr.sub hu)).tsum_eq.symm.trans (tsum_congr fun i => ?_)
  simp only [Pi.sub_apply, mul_sub]
  rw [integral_sub (h.integrable_mul hr i) (h.integrable_mul hu i), hrb, hub]

omit [CompactSpace X] [IsFiniteMeasure μ] in
/-- **The heat semigroup does not depend on the eigenbasis.** -/
theorem IsEigenbasis.integral_mul_eq_exp (hφ : IsEigenbasis μ φ l) (hψ : IsEigenbasis μ ψ m)
    {b u : X → ℝ} (hb : MemLp b 2 μ) (hu : MemLp u 2 μ) {t : ℝ}
    (h : ∀ i, ∫ x, ψ i x * u x ∂μ = exp (-(t * m i)) * ∫ x, ψ i x * b x ∂μ) (i : ℕ) :
    ∫ x, φ i x * u x ∂μ = exp (-(t * l i)) * ∫ x, φ i x * b x ∂μ := by
  have hd (u v : X → ℝ) : dirichlet μ u v = dirichlet μ v u := by
    have hl (u : X → ℝ) (x : X) : lipAt (-u) x = lipAt u x := by
      have hh (y : X) : ‖(-u) y - (-u) x‖ₑ = ‖u y - u x‖ₑ := by
        rw [← eNorm_neg]
        congr 1
        simp only [Pi.neg_apply]
        ring
      simp only [lipAt, hh]
    have he (u : X → ℝ) : energy μ (-u) = energy μ u := by
      simp only [energy, hl]
    rw [dirichlet, dirichlet, add_comm u v, ← neg_sub v u, he]
  -- the scalar products of eigenfunctions with different eigenvalues vanish
  have h1 (j : ℕ) : (l i - m j) * ∫ x, ψ j x * φ i x ∂μ = 0 := by
    have e1 := hφ.weak i (ψ j) (hψ.lipschitz j)
    have e2 := hψ.weak j (φ i) (hφ.lipschitz i)
    rw [hd, e2] at e1
    have e3 : ∫ x, φ i x * ψ j x ∂μ = ∫ x, ψ j x * φ i x ∂μ :=
      integral_congr_ae (.of_forall fun x => mul_comm _ _)
    rw [e3] at e1
    linarith
  have h2 := hψ.hasSum_mul_integral (hφ.memLp i) hu
  have h3 := (hψ.hasSum_mul_integral (hφ.memLp i) hb).mul_left (exp (-(t * l i)))
  refine h2.unique (h3.congr_fun fun j => ?_)
  rw [h j]
  rcases mul_eq_zero.1 (h1 j) with h4 | h4
  · rw [sub_eq_zero.1 h4]
    ring
  · rw [h4]
    ring

end MetricMeasure
