/-
Context (true and complete): pure mathematics (differential forms on a half-space and Hardy's
inequality, in Lean 4). Nothing here concerns cryptography or security.

Claim 4.10, examples: Lemma 16.2 for `D = (-1, 1)`, with the uniform measure `ρ` on `D`.

* `minus_example`: `e = 0`, `r = 3`, and the form `φ(s) ds` with a smooth function `φ` which is 0
  for `s ≤ 1` and 1 for `s ≥ 2`; in degree 0 the function `φ(s)`.
* `plus_example`: `e = 1` and the form `ds`; here `π(s) = 3r/4` and `k⁺ ds = s - 3r/4`, so that
  `d k⁺ ds = ds`.
-/
import LeanBridge.HalfSpaceBound
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set MeasureTheory
open scoped ENNReal

namespace LeanBridge.HalfSpace.Example

/-- The form `ds` on `ℝ × ℝ`. -/
noncomputable def dsForm : HS ℝ [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (HS ℝ) ℝ (0 : Fin 1) (prS ℝ)

theorem dsForm_apply (v : Fin 1 → HS ℝ) : dsForm v = (v 0).snd := rfl

/-- The uniform probability measure on the interval `(-1, 1)`. -/
noncomputable def unif : Measure ℝ := ENNReal.ofReal (1 / 2) • volume.restrict (Metric.ball 0 1)

instance : IsProbabilityMeasure unif := ⟨by
  rw [unif, smul_apply, Measure.restrict_apply_univ, Real.volume_ball, smul_eq_mul,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num⟩

/-- `f(s) ds` for a function `f` of `s`. -/
noncomputable def lineForm (φ : ℝ → ℝ) (x : HS ℝ) : HS ℝ [⋀^Fin 1]→L[ℝ] ℝ := φ x.snd • dsForm

/-- The function `φ(s)`, a form of degree 0. -/
noncomputable def lineFun (φ : ℝ → ℝ) (x : HS ℝ) : HS ℝ [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ (HS ℝ) (Fin 0) (φ x.snd)

theorem contDiff_lineForm {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) : ContDiff ℝ 1 (lineForm φ) :=
  (hφ.comp (prS ℝ).contDiff).smul contDiff_const

/-- `d(φ(s)) = φ'(s) ds`. -/
theorem extDeriv_lineFun {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) :
    extDeriv (lineFun φ) = lineForm (deriv φ) := by
  funext x
  have h1 : fderiv ℝ (φ ∘ prS ℝ) x = _ :=
    ((hφ x.snd).hasDerivAt.hasFDerivAt.comp x (prS ℝ).hasFDerivAt).fderiv
  refine (extDeriv_constOfIsEmpty (fun x : HS ℝ => φ x.snd) x).trans ?_
  ext v
  change fderiv ℝ (φ ∘ prS ℝ) x (v 0) = deriv φ x.snd * (v 0).snd
  rw [h1]
  simp [prS_apply, mul_comm]

theorem contDiff_lineFun {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) : ContDiff ℝ 1 (lineFun φ) :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (HS ℝ) ℝ (Fin 0)).contDiff.comp
    (hφ.comp (prS ℝ).contDiff)

/-- A smooth function which is 0 for `s ≤ 1` and 1 for `s ≥ 2`. -/
noncomputable def step (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

theorem contDiff_step : ContDiff ℝ 1 step :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

/-- **Lemma 16.2 (-) for `φ(s) ds`**, with `e = 0`, `r = 3`, `σ₀ = 1`; the form is not zero. -/
theorem minus_example :
    (∀ x ∈ Om (Metric.ball 0 1) 3, lineForm step x =
      extDeriv (lineInt 0 (lineForm step)) x + lineInt 0 (extDeriv (lineForm step)) x) ∧
    (∀ x ∈ Om (Metric.ball 0 1) 3, lineFun step x = lineInt 0 (lineForm (deriv step)) x) ∧
    (∀ β' : ℝ, 0 < β' → β' < 1 → wn 0 (Metric.ball 0 1) 3 1 β' (lineInt 0 (lineForm step)) ≤
      ENNReal.ofReal (1 / (1 - β')) * wn 0 (Metric.ball 0 1) 3 0 0 (lineForm step)) ∧
    ∃ x ∈ Om (Metric.ball (0 : ℝ) 1) 3, lineForm step x ≠ 0 := by
  have h0 (s : ℝ) (hs : s < 1) : step s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  obtain ⟨h1, -, h2⟩ := lemma_16_2_minus (D := Metric.ball (0 : ℝ) 1) Metric.isOpen_ball three_pos
    one_pos (contDiff_lineForm contDiff_step).contDiffOn
    fun x _ hx => by rw [lineForm, h0 _ hx, zero_smul]
  refine ⟨h1, fun x hx => ?_, fun β' h3 h4 => ?_, WithLp.toLp 2 (0, 2), ?_, fun h => ?_⟩
  · rw [← extDeriv_lineFun (contDiff_step.differentiable one_ne_zero)]
    refine lemma_16_2_minus_zero (D := Metric.ball (0 : ℝ) 1) Metric.isOpen_ball one_pos
      (contDiff_lineFun contDiff_step).contDiffOn (fun x _ hx => ?_) x hx
    rw [lineFun, h0 _ hx]
    rfl
  · simpa using h2 0 le_rfl 0 β' le_rfl h3.le h3 h4
  · exact toLp_mem_Om (Metric.mem_ball_self one_pos) (by norm_num)
  · have h5 := congrArg (fun α : HS ℝ [⋀^Fin 1]→L[ℝ] ℝ => α fun _ => WithLp.toLp 2 (0, 1)) h
    have h6 : step 2 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    change step 2 * 1 = 0 at h5
    rw [h6] at h5
    norm_num at h5

/-- `π(s) = 3r/4`. -/
theorem piPlus_lineFun_id {r : ℝ} (hr : 0 < r) : piPlus unif r (lineFun id) = 3 * r / 4 := by
  have h1 (y : ℝ) : mean r (lineFun id) y ![] = 3 * r / 4 := by
    have h2 (l : ℝ) : (lineFun id (WithLp.toLp 2 (y, l))).compContinuousLinearMap (inY ℝ) =
        l • ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ) := by
      ext
      simp [lineFun]
    change ((2 / r) • ∫ l in (r / 2)..r,
      (lineFun id (WithLp.toLp 2 (y, l))).compContinuousLinearMap (inY ℝ)) ![] = _
    simp only [h2]
    rw [intervalIntegral.integral_smul_const, integral_id]
    simp
    field_simp
    ring
  simp [piPlus, h1]

/-- **Lemma 16.2 (+) for `ds` and for the function `s`**, with `e = 1`: `k⁺ ds = s - 3r/4`. -/
theorem plus_example : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ r : ℝ, 0 < r →
    (∀ x ∈ Om (Metric.ball 0 1) r, kPlus unif r (lineForm 1) x ![] = x.snd - 3 * r / 4) ∧
    (∀ x ∈ Om (Metric.ball 0 1) r, lineForm 1 x = extDeriv (kPlus unif r (lineForm 1)) x +
      kPlus unif r (extDeriv (lineForm 1)) x) ∧
    (∀ β' : ℝ, 0 < β' → β' < 1 → wn 1 (Metric.ball 0 1) r 1 β' (kPlus unif r (lineForm 1)) ≤
      ENNReal.ofReal (C₀ / β' * (1 + 1 / r)) * wn 1 (Metric.ball 0 1) r 0 0 (lineForm 1)) ∧
    ENNReal.ofReal (3 * r ^ 2 / 4) ≤
      ENNReal.ofReal C₀ * wn 1 (Metric.ball 0 1) r 0 0 (lineFun id) := by
  obtain ⟨C₀, hC₀, h⟩ := lemma_16_2_plus 1 (e := 1) le_rfl (1 / 2)
  refine ⟨C₀, hC₀, fun r hr => ?_⟩
  have hsm {m : ℕ} {f : HS ℝ → HS ℝ [⋀^Fin m]→L[ℝ] ℝ} (hf : ContDiff ℝ 1 f) :
      SmoothUpTo (Metric.ball 0 1) r f := ⟨univ, isOpen_univ, subset_univ _, hf.contDiffOn⟩
  obtain ⟨h1, h2⟩ := h (W := ℝ) (E := ℝ) (Module.finrank_self ℝ) (D := Metric.ball 0 1) (y₀ := 0)
    (r₁ := 1) (r₂ := 1) Metric.isOpen_ball (convex_ball 0 1) hr one_pos subset_rfl subset_rfl unif
    (Measure.ae_smul_measure (ae_restrict_mem Metric.isOpen_ball.measurableSet) _)
    (by rw [unif, pow_one, div_one]; gcongr; exact Measure.restrict_le_self)
  obtain ⟨h3, h4⟩ := h1 0 (lineForm 1) (hsm (contDiff_lineForm contDiff_const))
  obtain ⟨h5, h6⟩ := h2 (lineFun id) (hsm (contDiff_lineFun contDiff_id))
  have h7 : extDeriv (lineFun id) = lineForm 1 := by
    rw [extDeriv_lineFun differentiable_id, deriv_id']
    rfl
  refine ⟨fun x hx => ?_, h3, fun β' h8 h9 => ?_, ?_⟩
  · rw [← h7, ← h5 x hx, piPlus_lineFun_id hr]
    rfl
  · simpa using h4 0 β' le_rfl h8.le h8 h9
  · have h8 := h6 0 le_rfl one_pos
    rw [piPlus_lineFun_id hr, Real.one_rpow, mul_one, zpow_one,
      Real.norm_of_nonneg (by positivity)] at h8
    convert h8 using 2
    ring

end LeanBridge.HalfSpace.Example
