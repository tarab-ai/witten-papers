/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The arc length of an ellipse

The ellipse is `φ ↦ (sin φ, ε cos φ)`, with `0 < ε ≤ 1`. Its arc length from the end of the short
half axis is `arc ε φ = ∫₀^φ √(cos² t + ε² sin² t) dt`; `angle ε` is the inverse function.

## Main statements

* `Ellipse.hasStrictDerivAt_angle`: the derivative of the inverse function.
* `Ellipse.abs_sin_angle_le`: `|sin (angle ε s)| ≤ |s|`.
* `Ellipse.arc_le`: `arc ε φ ≤ (1 + ε) sin φ` on `[0, π/2]`.
-/

open Set Filter Real
open scoped Topology

noncomputable section

namespace Ellipse

variable {ε : ℝ}

/-- The speed of the curve `φ ↦ (sin φ, ε cos φ)`. -/
def speed (ε φ : ℝ) : ℝ := √(cos φ ^ 2 + (ε * sin φ) ^ 2)

/-- The arc length of the ellipse. -/
def arc (ε φ : ℝ) : ℝ := ∫ t in (0 : ℝ)..φ, speed ε t

theorem continuous_speed (ε : ℝ) : Continuous (speed ε) := by unfold speed; fun_prop

theorem speed_sq (ε φ : ℝ) : speed ε φ ^ 2 = cos φ ^ 2 + (ε * sin φ) ^ 2 :=
  sq_sqrt (by positivity)

theorem abs_cos_le_speed (ε φ : ℝ) : |cos φ| ≤ speed ε φ :=
  abs_le_sqrt (by nlinarith [sq_nonneg (ε * sin φ)])

theorem le_speed (h0 : 0 < ε) (h1 : ε ≤ 1) (φ : ℝ) : ε ≤ speed ε φ := by
  refine le_sqrt_of_sq_le ?_
  have h2 : cos φ ^ 2 = 1 - sin φ ^ 2 := by linarith [sin_sq_add_cos_sq φ]
  have h3 : ε ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  rw [h2, mul_pow]
  nlinarith [sin_sq_le_one φ]

theorem speed_pos (h0 : 0 < ε) (h1 : ε ≤ 1) (φ : ℝ) : 0 < speed ε φ :=
  h0.trans_le (le_speed h0 h1 φ)

theorem speed_le (h0 : 0 < ε) {φ : ℝ} (hc : 0 ≤ cos φ) (hs : 0 ≤ sin φ) :
    speed ε φ ≤ cos φ + ε * sin φ := by
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg hc (mul_nonneg h0.le hs)]

theorem hasStrictDerivAt_arc (ε φ : ℝ) : HasStrictDerivAt (arc ε) (speed ε φ) φ :=
  (continuous_speed ε).integral_hasStrictDerivAt 0 φ

theorem hasDerivAt_arc (ε φ : ℝ) : HasDerivAt (arc ε) (speed ε φ) φ :=
  (hasStrictDerivAt_arc ε φ).hasDerivAt

@[simp] theorem arc_zero (ε : ℝ) : arc ε 0 = 0 := by simp [arc]

theorem strictMono_arc (h0 : 0 < ε) (h1 : ε ≤ 1) : StrictMono (arc ε) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_arc ε) (speed_pos h0 h1)

theorem continuous_arc (ε : ℝ) : Continuous (arc ε) :=
  continuous_iff_continuousAt.2 fun φ => (hasDerivAt_arc ε φ).continuousAt

theorem monotone_arc_sub (h0 : 0 < ε) (h1 : ε ≤ 1) : Monotone fun φ => arc ε φ - ε * φ := by
  refine monotone_of_hasDerivAt_nonneg (f' := fun φ => speed ε φ - ε) (fun φ => ?_)
    fun φ => sub_nonneg.2 (le_speed h0 h1 φ)
  have h := (hasDerivAt_arc ε φ).sub ((hasDerivAt_id φ).const_mul ε)
  rw [mul_one] at h
  exact h

theorem surjective_arc (h0 : 0 < ε) (h1 : ε ≤ 1) : Function.Surjective (arc ε) := by
  have h := monotone_arc_sub h0 h1
  refine (continuous_arc ε).surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop h0)
    filter_upwards [eventually_ge_atTop 0] with φ hφ
    have := h hφ
    simp only [arc_zero, mul_zero, sub_zero] at this
    simpa using this
  · refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot h0)
    filter_upwards [eventually_le_atBot 0] with φ hφ
    have := h hφ
    simp only [arc_zero, mul_zero, sub_zero] at this
    simpa using this

/-- The inverse function of the arc length. -/
def angle (ε : ℝ) : ℝ → ℝ := Function.invFun (arc ε)

variable (h0 : 0 < ε) (h1 : ε ≤ 1)

include h0 h1

@[simp] theorem arc_angle (s : ℝ) : arc ε (angle ε s) = s :=
  Function.rightInverse_invFun (surjective_arc h0 h1) s

@[simp] theorem angle_arc (φ : ℝ) : angle ε (arc ε φ) = φ :=
  Function.leftInverse_invFun (strictMono_arc h0 h1).injective φ

theorem strictMono_angle : StrictMono (angle ε) := fun s t h =>
  (strictMono_arc h0 h1).lt_iff_lt.1 (by rwa [arc_angle h0 h1, arc_angle h0 h1])

@[simp] theorem angle_zero : angle ε 0 = 0 := by simpa using angle_arc h0 h1 0

theorem continuous_angle : Continuous (angle ε) :=
  (strictMono_angle h0 h1).monotone.continuous_of_surjective fun φ => ⟨arc ε φ, angle_arc h0 h1 φ⟩

theorem hasStrictDerivAt_angle (s : ℝ) :
    HasStrictDerivAt (angle ε) (speed ε (angle ε s))⁻¹ s :=
  (hasStrictDerivAt_arc ε _).of_local_left_inverse (continuous_angle h0 h1).continuousAt
    (speed_pos h0 h1 _).ne' (.of_forall fun t => arc_angle h0 h1 t)

theorem contDiff_angle : ContDiff ℝ 1 (angle ε) := by
  refine contDiff_one_iff_deriv.2
    ⟨fun s => (hasStrictDerivAt_angle h0 h1 s).hasDerivAt.differentiableAt, ?_⟩
  have h : deriv (angle ε) = fun s => (speed ε (angle ε s))⁻¹ :=
    funext fun s => (hasStrictDerivAt_angle h0 h1 s).hasDerivAt.deriv
  rw [h]
  exact ((continuous_speed ε).comp (continuous_angle h0 h1)).inv₀
    fun s => (speed_pos h0 h1 _).ne'

omit h0 h1 in
theorem sin_le_arc {φ : ℝ} (hφ : 0 ≤ φ) : |sin φ| ≤ arc ε φ := by
  have h2 : ∀ a : ℝ, |a| ≤ 1 → Monotone fun φ => arc ε φ - a * sin φ := fun a ha => by
    refine monotone_of_hasDerivAt_nonneg (f' := fun φ => speed ε φ - a * cos φ) (fun φ => ?_)
      fun φ => sub_nonneg.2 ?_
    · exact (hasDerivAt_arc ε φ).sub ((hasDerivAt_sin φ).const_mul a)
    · calc a * cos φ ≤ |a| * |cos φ| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ 1 * |cos φ| := by gcongr
        _ ≤ speed ε φ := by rw [one_mul]; exact abs_cos_le_speed ε φ
  have h3 := h2 1 (by simp) hφ
  have h4 := h2 (-1) (by simp) hφ
  simp only [arc_zero, sin_zero, mul_zero, sub_zero, one_mul, neg_mul, sub_neg_eq_add] at h3 h4
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The radius of a parallel is at most the distance from the pole. -/
theorem abs_sin_angle_le {s : ℝ} (hs : 0 ≤ s) : |sin (angle ε s)| ≤ s := by
  have h2 : 0 ≤ angle ε s := by
    rw [← angle_zero h0 h1]
    exact (strictMono_angle h0 h1).monotone hs
  simpa [arc_angle h0 h1] using sin_le_arc (ε := ε) h2

omit h1 in
theorem arc_le {φ : ℝ} (hφ : φ ∈ Icc 0 (π / 2)) : arc ε φ ≤ (1 + ε) * sin φ := by
  have h2 : AntitoneOn (fun φ => arc ε φ - (sin φ - ε * cos φ)) (Icc 0 (π / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun φ => speed ε φ - (cos φ + ε * sin φ)) ?_ (fun φ _ => ?_) fun φ hφ => ?_
    · have := continuous_arc ε
      fun_prop
    · have h3 := (hasDerivAt_arc ε φ).sub ((hasDerivAt_sin φ).sub ((hasDerivAt_cos φ).const_mul ε))
      rw [mul_neg, sub_neg_eq_add] at h3
      exact h3.hasDerivWithinAt
    · rw [interior_Icc] at hφ
      exact sub_nonpos.2 (speed_le h0 (cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, pi_pos], hφ.2.le⟩)
        (sin_nonneg_of_nonneg_of_le_pi hφ.1.le (by linarith [hφ.2, pi_pos])))
  have h3 := h2 (left_mem_Icc.2 (by positivity)) hφ hφ.1
  simp only [arc_zero, sin_zero, cos_zero] at h3
  have h4 : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
  have h5 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, pi_pos])
  have h6 : 1 - cos φ ≤ sin φ := by nlinarith [sin_sq_add_cos_sq φ, mul_nonneg h4 h5]
  nlinarith [mul_le_mul_of_nonneg_left h6 h0.le]

theorem angle_mem_Icc {s : ℝ} (hs : s ∈ Icc 0 (arc ε (π / 2))) : angle ε s ∈ Icc 0 (π / 2) := by
  have h2 := (strictMono_angle h0 h1).monotone hs.1
  have h3 := (strictMono_angle h0 h1).monotone hs.2
  rw [angle_zero h0 h1] at h2
  rw [angle_arc h0 h1] at h3
  exact ⟨h2, h3⟩

/-- The radius of a parallel is at least the distance from the pole, up to the factor `1 + ε`. -/
theorem le_sin_angle {s : ℝ} (hs : s ∈ Icc 0 (arc ε (π / 2))) :
    s ≤ (1 + ε) * sin (angle ε s) := by
  simpa [arc_angle h0 h1] using arc_le h0 (angle_mem_Icc h0 h1 hs)

theorem arc_pos {φ : ℝ} (hφ : 0 < φ) : 0 < arc ε φ := by
  simpa using strictMono_arc h0 h1 hφ

end Ellipse
