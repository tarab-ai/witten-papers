/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# The digamma function on the positive reals: series and Gauss' integral

Context: pure mathematics. Nothing here concerns cryptography, code-breaking or security.

For `z > 0` and `ψ = Γ'/Γ = logDeriv Real.Gamma`:

* `Real.hasSum_one_div_add_sub`: `∑ (1/(n + z) - 1/(n + 1)) = ψ(1) - ψ(z)`;
* `Real.integral_rpow_sub_one_div_one_sub`: `∫₀¹ (t^(z-1) - 1)/(1 - t) dt = ψ(1) - ψ(z)` (Gauss);
* `Real.tendsto_logDeriv_Gamma_add_natCast_sub_log`: `ψ(z + n) - log n → 0`.

Source: Whittaker and Watson, A Course of Modern Analysis, Chapter XII.
-/

open Filter Set MeasureTheory Finset
open scoped Topology

noncomputable section

namespace Real

private theorem differentiableAt_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ Gamma x :=
  differentiableAt_Gamma fun m => by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith

private theorem deriv_log_Gamma {x : ℝ} (hx : 0 < x) :
    deriv (log ∘ Gamma) x = logDeriv Gamma x := by
  rw [Function.comp_def, deriv.log (differentiableAt_Gamma_of_pos hx) (Gamma_pos_of_pos hx).ne',
    logDeriv_apply]

private theorem differentiableAt_log_Gamma {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (log ∘ Gamma) x :=
  (differentiableAt_Gamma_of_pos hx).log (Gamma_pos_of_pos hx).ne'

private theorem log_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    (log ∘ Gamma) (x + 1) = (log ∘ Gamma) x + log x := by
  simp only [Function.comp_apply, Gamma_add_one hx.ne',
    log_mul hx.ne' (Gamma_pos_of_pos hx).ne', add_comm]

/-- `ψ(x + 1) = ψ(x) + 1/x` for `x > 0`. -/
theorem logDeriv_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    logDeriv Gamma (x + 1) = logDeriv Gamma x + 1 / x := by
  have h := Gamma_pos_of_pos hx
  have h1 : deriv Gamma (x + 1) = Gamma x + x * deriv Gamma x := by
    rw [← deriv_comp_add_const]
    have h2 : (fun y => Gamma (y + 1)) =ᶠ[𝓝 x] fun y => y * Gamma y := by
      filter_upwards [eventually_gt_nhds hx] with y hy using Gamma_add_one hy.ne'
    have h3 := (hasDerivAt_id x).mul (differentiableAt_Gamma_of_pos hx).hasDerivAt
    rw [h2.deriv_eq]
    exact (h3.deriv.trans (by simp))
  rw [logDeriv_apply, logDeriv_apply, h1, Gamma_add_one hx.ne']
  field_simp
  ring

/-- `log x ≤ ψ(x + 1)` for `x > 0`. -/
theorem log_le_logDeriv_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    log x ≤ logDeriv Gamma (x + 1) := by
  have hx1 : 0 < x + 1 := by positivity
  rw [← deriv_log_Gamma hx1]
  refine (le_of_eq ?_).trans (convexOn_log_Gamma.slope_le_deriv (mem_Ioi.2 hx) (mem_Ioi.2 hx1)
    (by linarith) (differentiableAt_log_Gamma hx1))
  rw [slope_def_field, log_Gamma_add_one hx]
  ring

/-- `ψ(x) ≤ log x` for `x > 0`. -/
theorem logDeriv_Gamma_le_log {x : ℝ} (hx : 0 < x) : logDeriv Gamma x ≤ log x := by
  have hx1 : 0 < x + 1 := by positivity
  rw [← deriv_log_Gamma hx]
  refine (convexOn_log_Gamma.deriv_le_slope (mem_Ioi.2 hx) (mem_Ioi.2 hx1)
    (by linarith) (differentiableAt_log_Gamma hx)).trans (le_of_eq ?_)
  rw [slope_def_field, log_Gamma_add_one hx]
  ring

/-- `ψ(z + n) = ψ(z) + ∑_{k < n} 1/(k + z)`. -/
theorem logDeriv_Gamma_add_natCast {z : ℝ} (hz : 0 < z) (n : ℕ) :
    logDeriv Gamma (z + n) = logDeriv Gamma z + ∑ k ∈ range n, 1 / ((k : ℝ) + z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, Nat.cast_succ, ← add_assoc,
      logDeriv_Gamma_add_one (by positivity), add_comm z]

/-- `ψ(z + n) - log n → 0`. -/
theorem tendsto_logDeriv_Gamma_add_natCast_sub_log {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ => logDeriv Gamma (z + n) - log n) atTop (𝓝 0) := by
  have h (y : ℝ) : Tendsto (fun n : ℕ => log (n + y) - log n) atTop (𝓝 0) :=
    (tendsto_log_comp_add_sub_log y).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h (z - 1)) (h z) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := log_le_logDeriv_Gamma_add_one (x := n + (z - 1)) (by linarith)
    rw [show (n : ℝ) + (z - 1) + 1 = z + n by ring] at this
    linarith
  · filter_upwards with n
    have := logDeriv_Gamma_le_log (x := z + n) (by positivity)
    rw [add_comm z] at this ⊢
    linarith

private theorem tendsto_sum_one_div_add_sub {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ => ∑ k ∈ range n, (1 / ((k : ℝ) + z) - 1 / (k + 1))) atTop
      (𝓝 (logDeriv Gamma 1 - logDeriv Gamma z)) := by
  have h1 := (tendsto_logDeriv_Gamma_add_natCast_sub_log hz).sub
    (tendsto_logDeriv_Gamma_add_natCast_sub_log one_pos)
  have h2 := h1.add_const (logDeriv Gamma 1 - logDeriv Gamma z)
  rw [sub_zero, zero_add] at h2
  refine h2.congr fun n => ?_
  rw [logDeriv_Gamma_add_natCast hz, logDeriv_Gamma_add_natCast one_pos, sum_sub_distrib]
  ring

/-! ### Gauss' integral -/

theorem integrableOn_rpow_Ioo {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => t ^ p) (Ioo 0 1) :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 hp

theorem integral_rpow_Ioo {p : ℝ} (hp : -1 < p) : ∫ t in Ioo (0 : ℝ) 1, t ^ p = 1 / (p + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hp), one_rpow, zero_rpow (by linarith), sub_zero]

/-- The integrand of Gauss lies below an integrable function. -/
theorem abs_rpow_sub_one_le {z t : ℝ} (hz : 0 < z) (ht : t ∈ Ioo (0 : ℝ) 1) :
    |t ^ (z - 1) - 1| ≤ (t ^ (z - 1) + z) * (1 - t) := by
  obtain ⟨ht0, ht1⟩ := ht
  have h0 : 0 < t ^ (z - 1) := rpow_pos_of_pos ht0 _
  have h1 : t ^ (z - 1) * t = t ^ z := by
    rw [← rpow_add_one ht0.ne', sub_add_cancel]
  rcases le_total z 1 with h | h
  · have h2 : 1 ≤ t ^ (z - 1) := one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1.le (by linarith)
    have h3 : t ^ z ≤ 1 := rpow_le_one ht0.le ht1.le hz.le
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  · have h2 : t ^ (z - 1) ≤ 1 := rpow_le_one ht0.le ht1.le (by linarith)
    rw [abs_of_nonpos (by linarith)]
    have h3 : 1 - t ^ (z - 1) ≤ z * (1 - t) := by
      rcases le_total 1 (z - 1) with h' | h'
      · have := one_add_mul_self_le_rpow_one_add (s := t - 1) (by linarith) h'
        rw [add_sub_cancel] at this
        nlinarith
      · have : t ^ (1 : ℝ) ≤ t ^ (z - 1) := rpow_le_rpow_of_exponent_ge ht0 ht1.le h'
        rw [rpow_one] at this
        nlinarith
    nlinarith

theorem integrableOn_rpow_sub_one_div {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => (t ^ (z - 1) - 1) / (1 - t)) (Ioo 0 1) := by
  have h1 : IntegrableOn (fun t : ℝ => t ^ (z - 1) + z) (Ioo 0 1) :=
    (integrableOn_rpow_Ioo (by linarith)).add (integrableOn_const (by simp))
  refine Integrable.mono' h1 (by fun_prop : Measurable _).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
  rw [norm_div, norm_eq_abs, norm_eq_abs, abs_of_pos (sub_pos.2 ht.2),
    div_le_iff₀ (sub_pos.2 ht.2)]
  exact abs_rpow_sub_one_le hz ht

private theorem hasSum_one_div_add_sub_integral {z : ℝ} (hz : 0 < z) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + z) - 1 / (n + 1))
      (∫ t in Ioo (0 : ℝ) 1, (t ^ (z - 1) - 1) / (1 - t)) := by
  have hg (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
      HasSum (fun n : ℕ => c * t ^ n) (c / (1 - t)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one ht.1.le ht.2).mul_left c
  have h1 := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := fun (n : ℕ) (t : ℝ) => (t ^ (z - 1) - 1) * t ^ n)
    (f := fun t => (t ^ (z - 1) - 1) / (1 - t)) (fun n t => |t ^ (z - 1) - 1| * |t| ^ n)
    (fun n => by fun_prop) (fun n => Eventually.of_forall fun t => by simp)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => by
      simpa [abs_of_pos ht.1] using (hg t ht |t ^ (z - 1) - 1|).summable)
    ((integrableOn_rpow_sub_one_div hz).norm.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => by
        dsimp only
        rw [abs_of_pos ht.1, (hg t ht _).tsum_eq, norm_div, norm_eq_abs, norm_eq_abs,
          abs_of_pos (sub_pos.2 ht.2)]))
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hg t ht _)
  refine h1.congr_fun fun n => ?_
  have h2 : ∫ t in Ioo (0 : ℝ) 1, (t ^ (z - 1) - 1) * t ^ n =
      ∫ t in Ioo (0 : ℝ) 1, (t ^ (n + z - 1) - t ^ (n : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [sub_mul, one_mul, ← rpow_natCast, ← rpow_add ht.1]
    congr 2
    ring
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [h2, integral_sub (integrableOn_rpow_Ioo (by linarith)) (integrableOn_rpow_Ioo (by linarith)),
    integral_rpow_Ioo (by linarith), integral_rpow_Ioo (by linarith), sub_add_cancel]

/-- **Gauss' integral** for the digamma function. -/
theorem integral_rpow_sub_one_div_one_sub {z : ℝ} (hz : 0 < z) :
    ∫ t in Ioo (0 : ℝ) 1, (t ^ (z - 1) - 1) / (1 - t) =
      logDeriv Gamma 1 - logDeriv Gamma z :=
  tendsto_nhds_unique (hasSum_one_div_add_sub_integral hz).tendsto_sum_nat
    (tendsto_sum_one_div_add_sub hz)

/-- `∑ (1/(n + z) - 1/(n + 1)) = ψ(1) - ψ(z)`. -/
theorem hasSum_one_div_add_sub {z : ℝ} (hz : 0 < z) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + z) - 1 / (n + 1))
      (logDeriv Gamma 1 - logDeriv Gamma z) :=
  integral_rpow_sub_one_div_one_sub hz ▸ hasSum_one_div_add_sub_integral hz

/-- `2ψ(1) - ψ(1/3) - ψ(2/3) = 3 log 3`. -/
theorem two_mul_logDeriv_Gamma_one_sub_thirds :
    2 * logDeriv Gamma 1 - logDeriv Gamma (1 / 3) - logDeriv Gamma (2 / 3) = 3 * log 3 := by
  have h1 := ((tendsto_sum_one_div_add_sub (z := 1 / 3) (by norm_num)).add
    (tendsto_sum_one_div_add_sub (z := 2 / 3) (by norm_num)))
  have h2 : Tendsto (fun n : ℕ => 3 * (((harmonic (3 * n) : ℚ) - log ((3 * n : ℕ) : ℝ)) -
      ((harmonic n : ℚ) - log (n : ℝ)) + log 3)) atTop
      (𝓝 (3 * (eulerMascheroniConstant - eulerMascheroniConstant + log 3))) := by
    refine (((tendsto_harmonic_sub_log.comp ?_).sub tendsto_harmonic_sub_log).add_const _).const_mul
      _
    exact tendsto_id.const_mul_atTop' (by norm_num)
  have h3 (n : ℕ) : ∑ k ∈ range n, (1 / ((k : ℝ) + 1 / 3) - 1 / (k + 1)) +
      ∑ k ∈ range n, (1 / ((k : ℝ) + 2 / 3) - 1 / (k + 1)) =
      3 * ((harmonic (3 * n) : ℚ) - (harmonic n : ℚ) : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring,
        harmonic_succ, harmonic_succ, harmonic_succ, harmonic_succ]
      push_cast
      have h4 : (0 : ℝ) ≤ n := n.cast_nonneg
      have h5 : 1 / ((n : ℝ) + 1 / 3) + 1 / ((n : ℝ) + 2 / 3) - 2 * (1 / (n + 1)) =
          3 * ((3 * n + 1 : ℝ)⁻¹ + (3 * n + 1 + 1 : ℝ)⁻¹ + (3 * n + 1 + 1 + 1 : ℝ)⁻¹ -
          (n + 1 : ℝ)⁻¹) := by
        field_simp
        ring
      linear_combination ih + h5
  have h6 := tendsto_nhds_unique (h1.congr h3) (h2.congr' ?_)
  · rw [sub_self, zero_add] at h6
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast
    rw [log_mul (by norm_num) this.ne']
    ring

end Real
