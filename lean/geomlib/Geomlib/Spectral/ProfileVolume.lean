/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.BallRatio
import Geomlib.Spectral.RadialProfile

/-!
# The volume of large balls and the profile at a small radius

If the profile `θ` of the distance to `p` is small at one radius `r`, the quotient
`μ (B_R(p)) / (ω R^n)` is small for all `R` that are much larger than `r`.

## Main statements

* `HasRadialProfile.measure_annulus_le`: `μ {r < d_p ≤ R} ≤ ω θ(r) (R^n - r^n)`.
* `HasRadialProfile.ballRatio_le`: `ballRatio n μ p R ≤ θ(r) + (1 - θ(r)) (r / R)^n`.
-/

open MeasureTheory Set Metric

noncomputable section

namespace MetricMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {n : ℕ}
  {p : X} {θ : ℝ → ℝ} {r R : ℝ}

/-- The volume of an annulus is at most the value for the constant profile `θ(r)`. -/
theorem HasRadialProfile.measure_annulus_le (h : HasRadialProfile n μ p θ) (hr : 0 < r)
    (hR : r ≤ R) : μ {x | r < dist x p ∧ dist x p ≤ R} ≤
      ENNReal.ofReal (omega n * θ r * (R ^ n - r ^ n)) := by
  have hω := (omega_pos n).le
  have hθ := h.nonneg r hr
  have hc : Continuous fun t : ℝ => omega n * θ r * (n * t ^ (n - 1)) := by fun_prop
  rw [h.measure_annulus hr.le]
  calc _ ≤ ∫⁻ t in Ioc r R, ENNReal.ofReal (omega n * θ r * (n * t ^ (n - 1))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal ?_
        have ht0 : 0 < t := hr.trans ht.1
        have h1 : θ t ≤ θ r := h.antitone hr ht0 ht.1.le
        calc _ = n * omega n * t ^ (n - 1) * θ t := rfl
          _ ≤ n * omega n * t ^ (n - 1) * θ r := by gcongr
          _ = _ := by ring
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc
          ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht => ?_)),
          ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_pow n t)]
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
        · have ht0 : 0 < t := hr.trans ht.1
          positivity

/-- **The quotient of a large ball**, if the quotient of the small ball is at most `1`. -/
theorem HasRadialProfile.ballRatio_le (h : HasRadialProfile n μ p θ)
    (hfin : μ (closedBall p r) ≠ ⊤) (h1 : ballRatio n μ p r ≤ 1) (hr : 0 < r) (hR : r ≤ R) :
    ballRatio n μ p R ≤ θ r + (1 - θ r) * (r / R) ^ n := by
  have hω := omega_pos n
  have hR0 := hr.trans_le hR
  have hθ := h.nonneg r hr
  have h2 : 0 ≤ omega n * θ r * (R ^ n - r ^ n) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_pow_left₀ hr.le hR n))
  have h3 : closedBall p R ⊆ closedBall p r ∪ {x | r < dist x p ∧ dist x p ≤ R} := fun x hx => by
    rcases le_or_gt (dist x p) r with h4 | h4
    · exact .inl h4
    · exact .inr ⟨h4, hx⟩
  have h4 : μ.real (closedBall p R) ≤
      μ.real (closedBall p r) + omega n * θ r * (R ^ n - r ^ n) := by
    have h5 := (measure_mono h3).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (h.measure_annulus_le hr hR)))
    have h6 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) h5
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h2] at h6
  have h5 : μ.real (closedBall p r) ≤ omega n * r ^ n := by
    rw [← ballRatio_mul n μ p hr]
    exact mul_le_of_le_one_left (by positivity) h1
  rw [ballRatio, div_le_iff₀ (by positivity), div_pow]
  have h6 : μ.real (closedBall p R) ≤ omega n * r ^ n + omega n * θ r * (R ^ n - r ^ n) := by
    linarith
  refine h6.trans_eq ?_
  field_simp
  ring

end MetricMeasure
