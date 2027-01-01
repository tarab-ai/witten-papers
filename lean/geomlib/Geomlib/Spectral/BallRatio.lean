/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.BishopGromovLimit

/-!
# The quotient of the volume of a ball and the volume of a Euclidean ball

`Geomlib/Spectral/BishopGromovLimit.lean` treats finite measures. Here the measure is only finite on
the balls round the point, as on a complete manifold.

## Main definitions

* `ballRatio n μ p r = μ (B_r(p)) / (ω r^n)`, for closed balls.

## Main statements

* `IsBishopGromovAt.antitoneOn_ballRatio`: under the inequality of Bishop and Gromov the quotient
  does not increase.
* `exists_hasDensityAt_of_antitoneOn`: then the density exists.
* `ballRatio_le_of_hasDensityAt`: the quotient is at most the density.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

noncomputable section

namespace MetricMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {n : ℕ} {p : X} {d : ℝ}

/-- The quotient `μ (B_r(p)) / (ω r^n)`; the density is its limit for `r → 0`. -/
def ballRatio (n : ℕ) (μ : Measure X) (p : X) (r : ℝ) : ℝ :=
  μ.real (closedBall p r) / (omega n * r ^ n)

theorem hasDensityAt_iff : HasDensityAt n μ p d ↔ Tendsto (ballRatio n μ p) (𝓝[>] 0) (𝓝 d) :=
  Iff.rfl

theorem ballRatio_nonneg (n : ℕ) (μ : Measure X) (p : X) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ballRatio n μ p r :=
  div_nonneg measureReal_nonneg (mul_nonneg (omega_pos n).le (pow_nonneg hr n))

theorem ballRatio_mul (n : ℕ) (μ : Measure X) (p : X) {r : ℝ} (hr : 0 < r) :
    ballRatio n μ p r * (omega n * r ^ n) = μ.real (closedBall p r) :=
  div_mul_cancel₀ _ (mul_pos (omega_pos n) (pow_pos hr n)).ne'

/-- **The quotient does not increase**, if the inequality of Bishop and Gromov holds at `p`. The
measure is finite on the balls round `p`. -/
theorem IsBishopGromovAt.antitoneOn_ballRatio (hn : 0 < n) (h : IsBishopGromovAt n μ p)
    (h0 : μ {p} = 0) (hfin : ∀ r, μ (closedBall p r) ≠ ∞) :
    AntitoneOn (ballRatio n μ p) (Ioi 0) := by
  intro r hr s hs hrs
  have hr' : 0 < r := hr
  have hs' : 0 < s := hs
  have h1 : ∀ R, μ {x | 0 < dist x p ∧ dist x p ≤ R} = μ (closedBall p R) := fun R => by
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    have h2 : ∀ᵐ x ∂μ, x ≠ p := by simpa [ae_iff] using h0
    exact h2.mono fun x hx => ⟨fun h => h.2, fun h => ⟨dist_pos.2 hx, h⟩⟩
  have h2 := h le_rfl hr' hs' le_rfl hrs
  simp only [h1, zero_pow hn.ne', sub_zero] at h2
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (hfin r) ENNReal.ofReal_ne_top) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h3
  have hω := omega_pos n
  rw [ballRatio, ballRatio, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ = omega n * (μ.real (closedBall p s) * r ^ n) := by ring
    _ ≤ omega n * (μ.real (closedBall p r) * s ^ n) := mul_le_mul_of_nonneg_left h3 hω.le
    _ = _ := by ring

/-- **The density exists**, if the quotient is bounded and does not increase. -/
theorem exists_hasDensityAt_of_antitoneOn (h : AntitoneOn (ballRatio n μ p) (Ioi 0)) {C : ℝ}
    (hC : ∀ r, 0 < r → ballRatio n μ p r ≤ C) :
    ∃ d ≤ C, HasDensityAt n μ p d ∧ ∀ r, 0 < r → ballRatio n μ p r ≤ d := by
  have hbdd : BddAbove (ballRatio n μ p '' Ioi 0) := ⟨C, by
    rintro _ ⟨r, hr, rfl⟩
    exact hC r hr⟩
  refine ⟨sSup (ballRatio n μ p '' Ioi 0), csSup_le ((nonempty_Ioi).image _) ?_,
    h.tendsto_nhdsGT hbdd, fun r hr => le_csSup hbdd ⟨r, hr, rfl⟩⟩
  rintro _ ⟨r, hr, rfl⟩
  exact hC r hr

/-- The quotient is at most the density. -/
theorem ballRatio_le_of_hasDensityAt (h : AntitoneOn (ballRatio n μ p) (Ioi 0))
    (hd : HasDensityAt n μ p d) {r : ℝ} (hr : 0 < r) : ballRatio n μ p r ≤ d := by
  refine ge_of_tendsto (hasDensityAt_iff.1 hd) ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  exact h hs.1 hr hs.2.le

end MetricMeasure
