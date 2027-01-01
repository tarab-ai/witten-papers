/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.Parseval

/-!
# The resolvent of the Laplacian preserves positivity

Let `φ i` be an eigenbasis of a compact metric space with a finite measure, with the eigenvalues
`l i`, such that the energy of every Lipschitz function `u` is the series `∑ l i * (∫ φ i * u) ^ 2`.

* `MetricMeasure.HasEnergySeries`: the condition on the energy. `exists_isEigenbasis_vol` proves it
  for closed Riemannian manifolds.
* `MetricMeasure.IsEigenbasis.nonneg`: the eigenvalues are not negative.
* `MetricMeasure.IsEigenbasis.hasSum_dirichlet`: the Dirichlet form of two Lipschitz functions.
* `MetricMeasure.energy_max_zero_le`: the energy of the positive part is at most the energy.
* `MetricMeasure.IsEigenbasis.exists_resolvent`: for `b ≥ 0` in `L²` and `t > 0` the function `u`
  with `u - t * Δ u = b` is not negative.

The proof does not use the regularity of `u`. For a Lipschitz function `v` the number
`∫ v ^ 2 + t * energy v - 2 * ∫ v * b` is, up to a constant, the square of the distance from `v` to
`u` in the norm `∑ (1 + t * l i) * v i ^ 2`, and it does not increase if `v` is replaced by its
positive part. So `u` is a limit of Lipschitz functions `≥ 0` (`IsEigenbasis.exists_nonneg_approx`).
The theorem of Riesz and Fischer, `IsEigenbasis.exists_memLp`, is in `Geomlib.Spectral.Parseval`.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

namespace MetricMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {φ : ℕ → X → ℝ}
  {l : ℕ → ℝ}

/-- The energy of every Lipschitz function `u` is the series `∑ l i * (∫ φ i * u) ^ 2`. -/
def HasEnergySeries (μ : Measure X) (φ : ℕ → X → ℝ) (l : ℕ → ℝ) : Prop :=
  ∀ u : X → ℝ, (∃ K, LipschitzWith K u) →
    HasSum (fun i => l i * (∫ x, φ i x * u x ∂μ) ^ 2) (energy μ u)

/-- The eigenvalues are not negative. -/
theorem IsEigenbasis.nonneg (h : IsEigenbasis μ φ l) (i : ℕ) : 0 ≤ l i := by
  have h1 := h.weak i (φ i) (h.lipschitz i)
  have h2 : energy μ (0 : X → ℝ) = 0 := by
    simp [energy, show ∀ x, lipAt (0 : X → ℝ) x = 0 from fun x => lipAt_const 0 x]
  rw [h.orthonormal i i, ite_eq_left rfl, mul_one, dirichlet, sub_self, h2, sub_zero] at h1
  rw [← h1]
  exact div_nonneg (energy_nonneg _ _) (by norm_num)

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]

/-- A Lipschitz function on a compact space with a finite measure is square integrable. -/
theorem memLp_two_of_lipschitz {u : X → ℝ} (hu : ∃ K, LipschitzWith K u) : MemLp u 2 μ := by
  obtain ⟨K, hK⟩ := hu
  exact hK.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)

/-- The Dirichlet form of two Lipschitz functions, from the energy by polarisation. -/
theorem IsEigenbasis.hasSum_dirichlet (h : IsEigenbasis μ φ l) (hE : HasEnergySeries μ φ l)
    {u v : X → ℝ} (hu : ∃ K, LipschitzWith K u) (hv : ∃ K, LipschitzWith K v) :
    HasSum (fun i => l i * ((∫ x, φ i x * u x ∂μ) * ∫ x, φ i x * v x ∂μ)) (dirichlet μ u v) := by
  have hu2 := h.integrable_mul (memLp_two_of_lipschitz hu)
  have hv2 := h.integrable_mul (memLp_two_of_lipschitz hv)
  obtain ⟨K, hK⟩ := hu
  obtain ⟨L, hL⟩ := hv
  refine (((hE (u + v) ⟨_, hK.add hL⟩).sub (hE (u - v) ⟨_, hK.sub hL⟩)).div_const 4).congr_fun
    fun i => ?_
  simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub]
  rw [integral_add (hu2 i) (hv2 i), integral_sub (hu2 i) (hv2 i)]
  ring

omit [CompactSpace X] [BorelSpace X] in
/-- The energy of the positive part. -/
theorem energy_max_zero_le {u : X → ℝ} (hu : ∃ K, LipschitzWith K u) :
    energy μ (fun x => max (u x) 0) ≤ energy μ u := by
  obtain ⟨K, hK⟩ := hu
  refine ENNReal.toReal_mono (lintegral_lipAt_sq_lt_top hK).ne (lintegral_mono fun x => ?_)
  refine pow_le_pow_left₀ zero_le (limsup_le_limsup (.of_forall fun y => ?_)) 2
  exact ENNReal.div_le_div_right (eNorm_le_iff_norm_le.2 (abs_max_sub_max_le_abs _ _ _)) _

omit [MeasurableSpace X] [CompactSpace X] [BorelSpace X] in
/-- The positive part of a Lipschitz function is a Lipschitz function. -/
private theorem exists_lipschitzWith_max_zero {u : X → ℝ} (hu : ∃ K, LipschitzWith K u) :
    ∃ K, LipschitzWith K fun x => max (u x) 0 := by
  obtain ⟨K, hK⟩ := hu
  exact ⟨K, hK.max_const 0⟩

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
/-- Finite linear combinations of the eigenfunctions are Lipschitz functions. -/
private theorem IsEigenbasis.exists_lipschitzWith_sum (h : IsEigenbasis μ φ l) (c : ℕ → ℝ)
    (N : ℕ) : ∃ K, LipschitzWith K fun x => ∑ i ∈ Finset.range N, c i * φ i x := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨L, hL⟩ := h.lipschitz N
    refine ⟨K + ‖c N‖₊ * L, ?_⟩
    simp only [Finset.sum_range_succ]
    exact hK.add ((lipschitzWith_smul (c N)).comp hL)

omit [CompactSpace X] [IsFiniteMeasure μ] in
/-- The coefficients of finite linear combinations of the eigenfunctions. -/
private theorem IsEigenbasis.integral_mul_sum (h : IsEigenbasis μ φ l) (c : ℕ → ℝ) (N i : ℕ) :
    ∫ x, φ i x * ∑ k ∈ Finset.range N, c k * φ k x ∂μ = if i ∈ Finset.range N then c i else 0 := by
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ => h.integrable_mul ((h.memLp k).const_mul (c k)) i]
  have h1 (k : ℕ) : ∫ x, φ i x * (c k * φ k x) ∂μ = if i = k then c k else 0 := by
    simp only [mul_left_comm (φ i _), integral_const_mul, h.orthonormal, mul_ite, mul_one, mul_zero]
  simp only [h1, Finset.sum_ite_eq]

omit [CompactSpace X] [IsFiniteMeasure μ] in
/-- The series `∑ (1 + t * l i)⁻¹ * b i ^ 2` converges. -/
private theorem IsEigenbasis.summable_inv_mul_sq (h : IsEigenbasis μ φ l) {b : X → ℝ}
    (hb : MemLp b 2 μ) {t : ℝ} (ht : 0 < t) :
    Summable fun i => (1 + t * l i)⁻¹ * (∫ x, φ i x * b x ∂μ) ^ 2 := by
  have h1 (i : ℕ) : 1 ≤ 1 + t * l i := le_add_of_nonneg_right (mul_nonneg ht.le (h.nonneg i))
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (h.hasSum_sq_integral hb).summable
  · have := h1 i
    positivity
  · exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (h1 i))

/-- The square of the distance to the resolvent of `b`, in the norm `∑ (1 + t * l i) * v i ^ 2`. -/
private theorem IsEigenbasis.hasSum_sq_sub (h : IsEigenbasis μ φ l) (hE : HasEnergySeries μ φ l)
    {b v : X → ℝ} (hb : MemLp b 2 μ) (hv : ∃ K, LipschitzWith K v) {t : ℝ} (ht : 0 < t) :
    HasSum (fun i => (1 + t * l i) *
        ((∫ x, φ i x * v x ∂μ) - (1 + t * l i)⁻¹ * ∫ x, φ i x * b x ∂μ) ^ 2)
      ((∫ x, v x ^ 2 ∂μ) + t * energy μ v - 2 * (∫ x, v x * b x ∂μ) +
        ∑' i, (1 + t * l i)⁻¹ * (∫ x, φ i x * b x ∂μ) ^ 2) := by
  have hv2 := memLp_two_of_lipschitz (μ := μ) hv
  refine ((((h.hasSum_sq_integral hv2).add ((hE v hv).mul_left t)).sub
    ((h.hasSum_mul_integral hv2 hb).mul_left 2)).add
      (h.summable_inv_mul_sq hb ht).hasSum).congr_fun fun i => ?_
  have h1 : 1 + t * l i ≠ 0 := by
    have := mul_nonneg ht.le (h.nonneg i)
    positivity
  field_simp
  ring

/-- **Approximation of the resolvent by Lipschitz functions `≥ 0`.** For `b ≥ 0` let
`u i = (1 + t * l i)⁻¹ * b i`. The positive parts `w` of the partial sums of `∑ u i * φ i` converge
to `u` in the norm `∑ (1 + t * l i) * w i ^ 2`. -/
theorem IsEigenbasis.exists_nonneg_approx (h : IsEigenbasis μ φ l) (hE : HasEnergySeries μ φ l)
    {b : X → ℝ} (hb : MemLp b 2 μ) (h0 : 0 ≤ᵐ[μ] b) {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : X → ℝ, (∃ K, LipschitzWith K w) ∧ (∀ x, 0 ≤ w x) ∧
      Summable (fun i => (1 + t * l i) *
        ((∫ x, φ i x * w x ∂μ) - (1 + t * l i)⁻¹ * ∫ x, φ i x * b x ∂μ) ^ 2) ∧
      ∑' i, (1 + t * l i) *
        ((∫ x, φ i x * w x ∂μ) - (1 + t * l i)⁻¹ * ∫ x, φ i x * b x ∂μ) ^ 2 ≤ ε := by
  have hg := h.summable_inv_mul_sq hb ht
  obtain ⟨N, hN⟩ := (hg.hasSum.tendsto_sum_nat.eventually_const_lt (sub_lt_self _ hε)).exists
  let s : X → ℝ := fun x =>
    ∑ i ∈ Finset.range N, ((1 + t * l i)⁻¹ * ∫ x, φ i x * b x ∂μ) * φ i x
  have hs : ∃ K, LipschitzWith K s := h.exists_lipschitzWith_sum _ N
  have hw := exists_lipschitzWith_max_zero hs
  have hs2 := memLp_two_of_lipschitz (μ := μ) hs
  have hw2 := memLp_two_of_lipschitz (μ := μ) hw
  have h1 := h.hasSum_sq_sub hE hb hs ht
  have h2 := h.hasSum_sq_sub hE hb hw ht
  refine ⟨_, hw, fun x => le_max_right _ _, h2.summable, h2.tsum_eq.trans_le ?_⟩
  -- the number for the partial sum `s` is the remainder of a convergent series
  have h3 := h1.unique <| (hg.hasSum.sub (hasSum_sum_of_ne_finset_zero (s := Finset.range N)
      (f := fun i => if i ∈ Finset.range N then (1 + t * l i)⁻¹ * (∫ x, φ i x * b x ∂μ) ^ 2 else 0)
      fun i hi => ite_eq_right hi)).congr_fun fun i => by
    have h4 : 1 + t * l i ≠ 0 := by
      have := mul_nonneg ht.le (h.nonneg i)
      positivity
    simp only [s, h.integral_mul_sum]
    split_ifs with hi
    · simp
    · field_simp
      ring
  rw [Finset.sum_congr rfl fun i hi => ite_eq_left hi] at h3
  -- the number does not increase if `s` is replaced by its positive part
  have h5 : ∫ x, max (s x) 0 ^ 2 ∂μ ≤ ∫ x, s x ^ 2 ∂μ :=
    integral_mono hw2.integrable_sq hs2.integrable_sq fun x => by
      rcases le_total (s x) 0 with hx | hx
      · simpa [max_eq_right hx] using sq_nonneg (s x)
      · simp [max_eq_left hx]
  have h6 : ∫ x, s x * b x ∂μ ≤ ∫ x, max (s x) 0 * b x ∂μ :=
    integral_mono_ae (hs2.integrable_mul hb) (hw2.integrable_mul hb) <| by
      filter_upwards [h0] with x hx
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  have h7 := mul_le_mul_of_nonneg_left (energy_max_zero_le (μ := μ) hs) ht.le
  linarith

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
/-- A limit in `L²` of functions `≥ 0` is `≥ 0` almost everywhere. -/
theorem ae_nonneg_of_forall_exists_integral_sq_sub_le {u : X → ℝ} (hu : MemLp u 2 μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ w : X → ℝ, MemLp w 2 μ ∧ 0 ≤ᵐ[μ] w ∧
      ∫ x, (w x - u x) ^ 2 ∂μ ≤ ε) : 0 ≤ᵐ[μ] u := by
  have h1 : MemLp (fun x => max (-u x) 0) 2 μ := hu.neg.pos_part
  have h2 : ∫ x, max (-u x) 0 ^ 2 ∂μ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (integral_nonneg fun x => sq_nonneg _)
    obtain ⟨w, hw, hw0, hwε⟩ := h ε hε
    rw [zero_add]
    refine (integral_mono_ae h1.integrable_sq (hw.sub hu).integrable_sq ?_).trans hwε
    filter_upwards [hw0] with x hx
    have hx : 0 ≤ w x := hx
    rcases le_total (-u x) 0 with h3 | h3
    · simpa [max_eq_right h3] using sq_nonneg (w x - u x)
    · simp only [max_eq_left h3, Pi.sub_apply]
      exact pow_le_pow_left₀ h3 (by linarith) 2
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) h1.integrable_sq).1 h2]
    with x hx
  have h3 : max (-u x) 0 = 0 := by simpa using hx
  simpa using h3

/-- **The resolvent preserves positivity.** -/
theorem IsEigenbasis.exists_resolvent (h : IsEigenbasis μ φ l) (hE : HasEnergySeries μ φ l)
    {b : X → ℝ} (hb : MemLp b 2 μ) (h0 : 0 ≤ᵐ[μ] b) {t : ℝ} (ht : 0 < t) :
    ∃ u : X → ℝ, MemLp u 2 μ ∧ 0 ≤ᵐ[μ] u ∧
      ∀ i, ∫ x, φ i x * u x ∂μ = (1 + t * l i)⁻¹ * ∫ x, φ i x * b x ∂μ := by
  have h1 (i : ℕ) : 1 ≤ 1 + t * l i := le_add_of_nonneg_right (mul_nonneg ht.le (h.nonneg i))
  obtain ⟨u, hu, hub⟩ := h.exists_memLp
    (c := fun i => (1 + t * l i)⁻¹ * ∫ x, φ i x * b x ∂μ) <| by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
      (h.hasSum_sq_integral hb).summable
    rw [mul_pow]
    have h2 := h1 i
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h2))
  refine ⟨u, hu, ae_nonneg_of_forall_exists_integral_sq_sub_le hu fun ε hε => ?_, hub⟩
  obtain ⟨w, hw, hw0, hs, hwε⟩ := h.exists_nonneg_approx hE hb h0 ht hε
  have hw2 := memLp_two_of_lipschitz (μ := μ) hw
  refine ⟨w, hw2, .of_forall hw0, le_trans ?_ hwε⟩
  refine hasSum_le (fun i => ?_) (h.hasSum_sq_integral (hw2.sub hu)) hs.hasSum
  simp only [mul_sub]
  rw [integral_sub (h.integrable_mul hw2 i) (h.integrable_mul hu i), hub]
  exact le_mul_of_one_le_left (sq_nonneg _) (h1 i)

end MetricMeasure
