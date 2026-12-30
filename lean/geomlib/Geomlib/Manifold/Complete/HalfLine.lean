/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.Core
import Geomlib.Manifold.Riemannian.Examples

/-!
# The half-line with the metric `dx² / x²`

An open subset of a Euclidean space has the distance of the space. For the metric of the space the
subset is not complete, unless it is empty or the whole space, and the minimal and the maximal
exterior derivative differ in general, see `FormExamples.extDerivMin_ne_extDeriv`. Here the open
subset `(0, ∞)` of the line has the metric `dx² / x²`, which is complete. The distance of the type
is still that of the line; so the theorems for manifolds with small cut-offs are used.

* `HalfLine.metric`: the metric, induced by the logarithm. It is active after `open HalfLine`; do
  not open `MetricExamples` at the same time, which gives the metric of the line.
* `HalfLine.norm_eq`: `|v|_x = |v| / x`.
* `HalfLine.hasSmallCutoffs`: small cut-offs, by the exhaustion function `√(1 + log² x)`.
* `HalfLine.extDerivMin_eq_extDeriv`: the smooth forms with compact support are a core of the
  exterior derivative.
-/

open Set Filter Module Bundle MeasureTheory
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The open subset `(0, ∞)` of the line. -/
def HalfLine : TopologicalSpace.Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

namespace HalfLine

/-- The logarithm on the half-line. -/
noncomputable def log (x : HalfLine) : ℝ := Real.log x

theorem pos (x : HalfLine) : (0 : ℝ) < x := x.2

theorem contMDiff_log : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ log := fun x =>
  (Real.contDiffAt_log.2 (pos x).ne').contMDiffAt.comp x (contMDiff_subtypeVal x)

/-- The derivative of the logarithm at `x` is `v ↦ x⁻¹ v`, where `v` is moved to the line by the
derivative of the inclusion. -/
theorem mvfderiv_log (x : HalfLine) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    mvfderiv 𝓘(ℝ, ℝ) log x v =
      (x : ℝ)⁻¹ * mvfderiv 𝓘(ℝ, ℝ) (fun y : HalfLine => (y : ℝ)) x v := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.log (x : ℝ) _ :=
    (Real.hasDerivAt_log (pos x).ne').hasFDerivAt.hasMFDerivAt
  have h2 := ((contMDiff_subtypeVal (I := 𝓘(ℝ, ℝ)) (U := HalfLine) (n := ∞)
    x).mdifferentiableAt (by simp)).hasMFDerivAt
  exact (DFunLike.congr_fun (h1.comp x h2).mfderiv v).trans
    (mul_comm (mvfderiv 𝓘(ℝ, ℝ) (fun y : HalfLine => (y : ℝ)) x v) _)

theorem injective_mfderiv_log (x : HalfLine) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) log x) := fun v w h => by
  have h1 := (mvfderiv_log x v).symm.trans (h.trans (mvfderiv_log x w))
  exact ((MetricExamples.isSmoothChart_subtypeVal HalfLine ⟨x⟩).mfderivEquiv (x := x)
    (by simp)).injective (mul_left_cancel₀ (inv_ne_zero (pos x).ne') h1)

/-- **The metric `dx² / x²`**, induced by the logarithm. -/
noncomputable def metric : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ
    (TangentSpace 𝓘(ℝ, ℝ) : HalfLine → Type _) :=
  .ofImmersion log contMDiff_log injective_mfderiv_log

/-- The metric `dx² / x²` on the tangent spaces. -/
noncomputable scoped instance riemannianBundle :
    RiemannianBundle (fun x : HalfLine => TangentSpace 𝓘(ℝ, ℝ) x) := ⟨metric.toRiemannianMetric⟩

scoped instance isContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℝ (fun x : HalfLine => TangentSpace 𝓘(ℝ, ℝ) x) :=
  metric.isContinuousRiemannianBundle

/-- The logarithm is an isometry on the tangent spaces. -/
theorem abs_mvfderiv_log (x : HalfLine) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    |mvfderiv 𝓘(ℝ, ℝ) log x v| = ‖v‖ := by
  rw [← Real.norm_eq_abs, @norm_eq_sqrt_real_inner ℝ, norm_eq_sqrt_real_inner v]
  rfl

/-- **The norm of a tangent vector** at `x` is `|v| / x`. -/
theorem norm_eq (x : HalfLine) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    ‖v‖ = |mvfderiv 𝓘(ℝ, ℝ) (fun y : HalfLine => (y : ℝ)) x v| / x := by
  rw [← abs_mvfderiv_log, mvfderiv_log, abs_mul, abs_of_pos (inv_pos.2 (pos x)), div_eq_inv_mul]

private theorem hasDerivAt_sqrt_one_add_sq (s : ℝ) :
    HasDerivAt (fun s : ℝ => √(1 + s ^ 2)) (s / √(1 + s ^ 2)) s := by
  refine (((hasDerivAt_pow 2 s).const_add 1).sqrt (by positivity)).congr_deriv ?_
  have : √(1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp
  ring

/-- **The half-line has small cut-offs**, by the exhaustion function `√(1 + log² x)`. -/
theorem hasSmallCutoffs : HasSmallCutoffs 𝓘(ℝ, ℝ) HalfLine := by
  refine hasSmallCutoffs_of_exhaustion (ρ := (fun s : ℝ => √(1 + s ^ 2)) ∘ log) (C := 1) ?_
    (fun x => ?_) fun R => ?_
  · have h1 : ContDiff ℝ 1 fun s : ℝ => √(1 + s ^ 2) :=
      (contDiff_const.add (contDiff_id.pow 2)).sqrt fun s => by positivity
    exact h1.contMDiff.comp (contMDiff_log.of_le (by simp))
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => √(1 + s ^ 2)) (log x) _ :=
      (hasDerivAt_sqrt_one_add_sq (log x)).hasFDerivAt.hasMFDerivAt
    have h2 : mvfderiv 𝓘(ℝ, ℝ) ((fun s : ℝ => √(1 + s ^ 2)) ∘ log) x v =
        mvfderiv 𝓘(ℝ, ℝ) log x v * (log x / √(1 + log x ^ 2)) :=
      DFunLike.congr_fun
        (h1.comp x ((contMDiff_log x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v
    have h3 : 0 < √(1 + log x ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [h2, Real.norm_eq_abs, abs_mul, abs_mvfderiv_log, one_mul, abs_div, abs_of_pos h3]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((div_le_one h3).2 (Real.abs_le_sqrt (by linarith)))
  · have h1 : IsCompact ((fun t : ℝ => (⟨Real.exp t, Real.exp_pos t⟩ : HalfLine)) ''
        Icc (-|R|) |R|) :=
      isCompact_Icc.image (Real.continuous_exp.subtype_mk _)
    have h2 : Continuous fun s : ℝ => √(1 + s ^ 2) := by fun_prop
    refine h1.of_isClosed_subset
      (isClosed_le (h2.comp contMDiff_log.continuous) continuous_const) fun x hx => ?_
    have h3 : |log x| ≤ |R| :=
      (Real.abs_le_sqrt (by linarith)).trans (le_trans hx (le_abs_self R))
    exact ⟨log x, abs_le.1 h3, Subtype.ext (Real.exp_log (pos x))⟩

/-- **The minimal and the maximal exterior derivative on the half-line are equal**, for the metric
`dx² / x²`. For the metric `dx²` on the interval `(0, 1)` they are different, see
`FormExamples.extDerivMin_ne_extDeriv`. -/
theorem extDerivMin_eq_extDeriv (n : ℕ) :
    LpForm.extDerivMin 𝓘(ℝ, ℝ) ℝ n 2 (riemannianVolume 𝓘(ℝ, ℝ) HalfLine) univ ℝ =
      LpForm.extDeriv 𝓘(ℝ, ℝ) ℝ n 2 (riemannianVolume 𝓘(ℝ, ℝ) HalfLine) univ ℝ :=
  LpForm.extDerivMin_eq_extDeriv_of_hasSmallCutoffs hasSmallCutoffs
    isLocallyHaarOn_riemannianVolume ENNReal.ofNat_ne_top

end HalfLine
