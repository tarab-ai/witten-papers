/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.Operator
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The system (S) for walls between any two vacua, near a point

Context: pure mathematics (an elliptic system in two variables, maximum principles).
Paper: `papers/walls-any-two/walls-any-two.tex`, Section 2, formulas (AB), (S), (hopf1).

* `IsLocalSolution a U A B h`: `(A, B)` solves (S) on the open set `U`; `h` is the height, given by
  (AB) as a function of `(x, μ)`. As in the paper `V = A e^{h/a}`, `W = B e^{-h/a}`,
  `|K|² = a² + |V|² + |W|²`.
* `IsLocalSolution.px_qsq`, `IsLocalSolution.ksq_mul_pmu_qsq`: the first derivatives of `|W|²`.
* `IsLocalSolution.two_mul_qsq_le`: `|K|² L |W|² ≥ 2 |W|²` for `L f = f_xx + ∂_μ (|K|² f_μ)`.
* `IsLocalSolution.reflect`: the reflection `μ ↦ -μ` exchanges `V` and `W`.
* `subharmonic_W`: the same in the notation of the paper.

Difference to the paper: the paper says that `|w|²` is subharmonic on the minimal three-fold. Here
this is an inequality for the operator `L` in the coordinates `(x, μ)`, proved from (S) alone.
-/

open Filter Set Metric
open scoped Topology ComplexConjugate

namespace WallAnyTwo

/-- The partial derivative `∂_x` of a function of `(x, μ)`. -/
noncomputable def px {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F)
    (z : ℝ × ℝ) : F := fderiv ℝ f z (1, 0)

/-- The partial derivative `∂_μ` of a function of `(x, μ)`. -/
noncomputable def pmu {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F)
    (z : ℝ × ℝ) : F := fderiv ℝ f z (0, 1)

/-- The closed strip `|μ| ≤ T`. -/
def strip (T : ℝ) : Set (ℝ × ℝ) := {z | |z.2| ≤ T}

/-- `|K|² = a² + |V|² + |W|²`. -/
noncomputable def normK2 (a : ℝ) (V W : ℂ) : ℝ := a ^ 2 + ‖V‖ ^ 2 + ‖W‖ ^ 2

/-- A solution `(A, B)` of the system (S) near a point, on the open set `U`, together with the
height `h` as a function of `(x, μ)`: (AB) and (S) of the paper. -/
structure IsLocalSolution (a : ℝ) (U : Set (ℝ × ℝ)) (A B : ℝ × ℝ → ℂ) (h : ℝ × ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 2 A U ∧ ContDiffOn ℝ 2 B U ∧ ContDiffOn ℝ 2 h U
  /-- `μ = a h + ½ (|V|² - |W|²)`, `V = A e^{h/a}`, `W = B e^{-h/a}` -/
  height : ∀ z ∈ U, z.2 = a * h z + (‖A z‖ ^ 2 * Real.exp (2 * h z / a)
    - ‖B z‖ ^ 2 * Real.exp (-(2 * h z / a))) / 2
  eq₁ : ∀ z ∈ U, pmu A z = Complex.I
      / (a * normK2 a (A z * Real.exp (h z / a)) (B z * Real.exp (-(h z / a))) : ℝ) *
    ((a ^ 2 + ‖A z‖ ^ 2 * Real.exp (2 * h z / a) : ℝ) * Real.exp (-(2 * h z / a)) * conj (px B z)
      + A z * conj (B z) * conj (px A z))
  eq₂ : ∀ z ∈ U, pmu B z = -Complex.I
      / (a * normK2 a (A z * Real.exp (h z / a)) (B z * Real.exp (-(h z / a))) : ℝ) *
    ((a ^ 2 + ‖B z‖ ^ 2 * Real.exp (-(2 * h z / a)) : ℝ) * Real.exp (2 * h z / a) * conj (px A z)
      + conj (A z) * B z * conj (px B z))

variable {a : ℝ} {U : Set (ℝ × ℝ)} {A B : ℝ × ℝ → ℂ} {h : ℝ × ℝ → ℝ} {z : ℝ × ℝ}

/-! ### The functions `|V|²` and `|W|²` -/

/-- `|V|² = |A|² e^{2h/a}`. -/
noncomputable def psq (a : ℝ) (A : ℝ × ℝ → ℂ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ‖A z‖ ^ 2 * Real.exp (2 * h z / a)

/-- `|W|² = |B|² e^{-2h/a}`. -/
noncomputable def qsq (a : ℝ) (B : ℝ × ℝ → ℂ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ‖B z‖ ^ 2 * Real.exp (-(2 * h z / a))

theorem psq_nonneg (a : ℝ) (A : ℝ × ℝ → ℂ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : 0 ≤ psq a A h z :=
  mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

theorem qsq_nonneg (a : ℝ) (B : ℝ × ℝ → ℂ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : 0 ≤ qsq a B h z :=
  mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

theorem norm_V_sq (a : ℝ) (A : ℝ × ℝ → ℂ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    ‖A z * Real.exp (h z / a)‖ ^ 2 = psq a A h z := by
  rw [psq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

theorem norm_W_sq (a : ℝ) (B : ℝ × ℝ → ℂ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    ‖B z * Real.exp (-(h z / a))‖ ^ 2 = qsq a B h z := by
  rw [qsq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- `|K|² = a² + |V|² + |W|²`, as a function of `(x, μ)`. -/
noncomputable def ksq (a : ℝ) (A B : ℝ × ℝ → ℂ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  a ^ 2 + psq a A h z + qsq a B h z

theorem normK2_eq (a : ℝ) (A B : ℝ × ℝ → ℂ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    normK2 a (A z * Real.exp (h z / a)) (B z * Real.exp (-(h z / a))) = ksq a A B h z := by
  rw [normK2, norm_V_sq, norm_W_sq, ksq]

theorem ksq_pos (ha : 0 < a) (A B : ℝ × ℝ → ℂ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    0 < ksq a A B h z := by
  have h1 := psq_nonneg a A h z
  have h2 := qsq_nonneg a B h z
  rw [ksq]
  positivity

/-- The derivative of `|f|² e^φ`. -/
theorem fderiv_norm_sq_mul_exp {f : ℝ × ℝ → ℂ} {φ : ℝ × ℝ → ℝ} (hf : DifferentiableAt ℝ f z)
    (hφ : DifferentiableAt ℝ φ z) (e : ℝ × ℝ) :
    fderiv ℝ (fun z => ‖f z‖ ^ 2 * Real.exp (φ z)) z e =
      2 * (conj (f z) * fderiv ℝ f z e).re * Real.exp (φ z)
        + fderiv ℝ φ z e * (‖f z‖ ^ 2 * Real.exp (φ z)) := by
  have h1 : HasFDerivAt (fun z => ‖f z‖ ^ 2 * Real.exp (φ z)) _ z :=
    hf.hasFDerivAt.norm_sq.mul hφ.hasFDerivAt.exp
  rw [h1.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, nsmul_eq_mul,
    innerSL_apply_apply, Complex.inner]
  push_cast
  ring_nf

theorem differentiableAt_norm_sq_mul_exp {f : ℝ × ℝ → ℂ} {φ : ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f z) (hφ : DifferentiableAt ℝ φ z) :
    DifferentiableAt ℝ (fun z => ‖f z‖ ^ 2 * Real.exp (φ z)) z :=
  (hf.hasFDerivAt.norm_sq.mul hφ.hasFDerivAt.exp).differentiableAt

theorem exp_mul_exp_neg (a : ℝ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    Real.exp (2 * h z / a) * Real.exp (-(2 * h z / a)) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

section firstOrder

variable (hs : IsLocalSolution a U A B h)
include hs

theorem IsLocalSolution.contDiffAt (hU : IsOpen U) (hz : z ∈ U) :
    ContDiffAt ℝ 2 A z ∧ ContDiffAt ℝ 2 B z ∧ ContDiffAt ℝ 2 h z :=
  ⟨hs.contDiffOn.1.contDiffAt (hU.mem_nhds hz), hs.contDiffOn.2.1.contDiffAt (hU.mem_nhds hz),
    hs.contDiffOn.2.2.contDiffAt (hU.mem_nhds hz)⟩

theorem IsLocalSolution.differentiableAt_sq (hU : IsOpen U) (hz : z ∈ U) :
    DifferentiableAt ℝ (psq a A h) z ∧ DifferentiableAt ℝ (qsq a B h) z := by
  have hA := (hs.contDiffAt hU hz).1.differentiableAt two_ne_zero
  have hB := (hs.contDiffAt hU hz).2.1.differentiableAt two_ne_zero
  have hh := (hs.contDiffAt hU hz).2.2.differentiableAt two_ne_zero
  have h1 : DifferentiableAt ℝ (fun z => 2 * h z / a) z := by fun_prop
  have h2 : DifferentiableAt ℝ (fun z => -(2 * h z / a)) z := h1.neg
  exact ⟨differentiableAt_norm_sq_mul_exp hA h1, differentiableAt_norm_sq_mul_exp hB h2⟩

theorem IsLocalSolution.differentiableAt (hU : IsOpen U) (hz : z ∈ U) :
    DifferentiableAt ℝ A z ∧ DifferentiableAt ℝ B z ∧ DifferentiableAt ℝ h z := by
  obtain ⟨h1, h2, h3⟩ := hs.contDiffAt hU hz
  exact ⟨h1.differentiableAt two_ne_zero, h2.differentiableAt two_ne_zero,
    h3.differentiableAt two_ne_zero⟩

/-- The derivatives of `|V|²`, `|W|²`, and the derivative of the formula for the height. -/
theorem IsLocalSolution.fderiv_sq (hU : IsOpen U) (hz : z ∈ U) (e : ℝ × ℝ) :
    fderiv ℝ (psq a A h) z e = 2 * (conj (A z) * fderiv ℝ A z e).re * Real.exp (2 * h z / a)
        + 2 / a * fderiv ℝ h z e * psq a A h z ∧
      fderiv ℝ (qsq a B h) z e = 2 * (conj (B z) * fderiv ℝ B z e).re * Real.exp (-(2 * h z / a))
        - 2 / a * fderiv ℝ h z e * qsq a B h z ∧
      e.2 = a * fderiv ℝ h z e + (fderiv ℝ (psq a A h) z e - fderiv ℝ (qsq a B h) z e) / 2 := by
  obtain ⟨hA, hB, hh⟩ := hs.differentiableAt hU hz
  have h1 : HasFDerivAt (fun z => 2 * h z / a) ((2 / a) • fderiv ℝ h z) z :=
    ((hh.hasFDerivAt.const_mul (2 / a))).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by ring)
  have h2 : HasFDerivAt (fun z => -(2 * h z / a)) (-((2 / a) • fderiv ℝ h z)) z := h1.neg
  obtain ⟨hp, hq⟩ := hs.differentiableAt_sq hU hz
  refine ⟨?_, ?_, ?_⟩
  · have h3 := fderiv_norm_sq_mul_exp hA h1.differentiableAt e
    rw [h1.fderiv] at h3
    exact h3
  · have h3 := fderiv_norm_sq_mul_exp hB h2.differentiableAt e
    rw [h2.fderiv] at h3
    refine h3.trans ?_
    simp only [neg_apply, smul_apply, smul_eq_mul, qsq]
    ring
  · have h3 : (fun z : ℝ × ℝ => z.2) =ᶠ[𝓝 z]
        fun z => a * h z + (psq a A h z - qsq a B h z) * 2⁻¹ := by
      filter_upwards [hU.mem_nhds hz] with y hy
      rw [psq, qsq, ← div_eq_mul_inv]
      exact hs.height y hy
    have h4 := h3.fderiv_eq (𝕜 := ℝ)
    have h5 := ((hh.hasFDerivAt.const_mul a).add
      ((hp.hasFDerivAt.sub hq.hasFDerivAt).mul_const 2⁻¹)).fderiv
    have h6 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L e) (h4.trans h5)
    simp only [fderiv_snd, ContinuousLinearMap.coe_snd', add_apply, smul_apply, sub_apply,
      smul_eq_mul] at h6
    rw [h6]
    ring

/-- The system (S), multiplied by the denominator. -/
theorem IsLocalSolution.eq_mul (ha : 0 < a) (hz : z ∈ U) :
    ((a * ksq a A B h z : ℝ) : ℂ) * pmu A z = Complex.I *
        ((a ^ 2 + psq a A h z : ℝ) * Real.exp (-(2 * h z / a)) * conj (px B z)
          + A z * conj (B z) * conj (px A z)) ∧
      ((a * ksq a A B h z : ℝ) : ℂ) * pmu B z = -Complex.I *
        ((a ^ 2 + qsq a B h z : ℝ) * Real.exp (2 * h z / a) * conj (px A z)
          + conj (A z) * B z * conj (px B z)) := by
  have h1 := hs.eq₁ z hz
  have h2 := hs.eq₂ z hz
  rw [normK2_eq] at h1 h2
  have h3 : ((a * ksq a A B h z : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero ha.ne' (ksq_pos ha A B h z).ne'
  constructor
  · rw [h1, psq]
    field_simp
  · rw [h2, qsq]
    field_simp

/-- The system (S) in real numbers. -/
theorem IsLocalSolution.im_eq (ha : 0 < a) (hz : z ∈ U) :
    a * ksq a A B h z * (B z * pmu A z).im =
        (a ^ 2 + psq a A h z) * Real.exp (-(2 * h z / a)) * (conj (B z) * px B z).re
          + ‖B z‖ ^ 2 * (conj (A z) * px A z).re ∧
      a * ksq a A B h z * (conj (B z) * pmu B z).re =
        -((a ^ 2 + qsq a B h z) * Real.exp (2 * h z / a) * (B z * px A z).im
          + ‖B z‖ ^ 2 * (A z * px B z).im) ∧
      a * ksq a A B h z * (conj (A z) * pmu A z).re =
        (a ^ 2 + psq a A h z) * Real.exp (-(2 * h z / a)) * (A z * px B z).im
          + ‖A z‖ ^ 2 * (B z * px A z).im := by
  obtain ⟨h1', h2'⟩ := hs.eq_mul ha hz
  generalize a * ksq a A B h z = k at *
  generalize a ^ 2 + psq a A h z = c₁ at *
  generalize a ^ 2 + qsq a B h z = c₂ at *
  generalize Real.exp (-(2 * h z / a)) = E₁ at *
  generalize Real.exp (2 * h z / a) = E₂ at *
  generalize pmu A z = Am at *
  generalize pmu B z = Bm at *
  generalize px A z = Ax at *
  generalize px B z = Bx at *
  generalize A z = α at *
  generalize B z = β at *
  have e1 := congrArg Complex.re h1'
  have e2 := congrArg Complex.im h1'
  have e3 := congrArg Complex.re h2'
  have e4 := congrArg Complex.im h2'
  simp at e1 e2 e3 e4
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination β.im * e1 + β.re * e2
  · linear_combination β.re * e3 + β.im * e4
  · linear_combination α.re * e1 + α.im * e2

/-- `∂_x |W|² = 2 a Im (B A_μ)`. -/
theorem IsLocalSolution.px_qsq (hU : IsOpen U) (ha : 0 < a) (hz : z ∈ U) :
    px (qsq a B h) z = 2 * a * (B z * pmu A z).im := by
  obtain ⟨h1, h2, h3⟩ := hs.fderiv_sq hU hz (1, 0)
  have h4 := (hs.im_eq ha hz).1
  have hK := ksq_pos ha A B h z
  have hE := exp_mul_exp_neg a h z
  have hB : ‖B z‖ ^ 2 = qsq a B h z * Real.exp (2 * h z / a) := by
    rw [qsq, mul_assoc, mul_comm (Real.exp _), hE, mul_one]
  rw [hB] at h4
  change fderiv ℝ (qsq a B h) z (1, 0) = _
  refine mul_left_cancel₀ (mul_pos ha hK).ne' ?_
  change (0 : ℝ) = _ at h3
  simp only [px] at h4
  rw [h1, h2] at h3
  rw [h2]
  rw [ksq] at h4 ⊢
  generalize psq a A h z = p at *
  generalize qsq a B h z = q at *
  generalize fderiv ℝ h z (1, 0) = hx at *
  generalize (conj (A z) * fderiv ℝ A z (1, 0)).re = s at *
  generalize (conj (B z) * fderiv ℝ B z (1, 0)).re = t at *
  generalize Real.exp (2 * h z / a) = E at *
  generalize Real.exp (-(2 * h z / a)) = E' at *
  generalize (B z * pmu A z).im = J at *
  have hH : hx * (a ^ 2 + p + q) = a * (t * E' - s * E) := by
    field_simp at h3
    linear_combination -h3
  have hd : 2 / a * hx * q * a = 2 * hx * q := by field_simp
  linear_combination -2 * a * h4 - 2 * q * hH - (a ^ 2 + p + q) * hd

/-- `|K|² ∂_μ |W|² = -2 |W|² - 2 a Im (B A_x)`; on the top this is (hopf1). -/
theorem IsLocalSolution.ksq_mul_pmu_qsq (hU : IsOpen U) (ha : 0 < a) (hz : z ∈ U) :
    ksq a A B h z * pmu (qsq a B h) z = -2 * qsq a B h z - 2 * a * (B z * px A z).im := by
  obtain ⟨h1, h2, h3⟩ := hs.fderiv_sq hU hz (0, 1)
  obtain ⟨-, h4, h5⟩ := hs.im_eq ha hz
  have hE := exp_mul_exp_neg a h z
  have hB : ‖B z‖ ^ 2 = qsq a B h z * Real.exp (2 * h z / a) := by
    rw [qsq, mul_assoc, mul_comm (Real.exp _), hE, mul_one]
  have hA : ‖A z‖ ^ 2 = psq a A h z * Real.exp (-(2 * h z / a)) := by
    rw [psq, mul_assoc, hE, mul_one]
  rw [hB] at h4
  rw [hA] at h5
  change _ * fderiv ℝ (qsq a B h) z (0, 1) = _
  change (1 : ℝ) = _ at h3
  simp only [pmu] at h4 h5
  rw [h1, h2] at h3
  rw [h2]
  rw [ksq] at h4 h5 ⊢
  have hK := ksq_pos ha A B h z
  rw [ksq] at hK
  generalize psq a A h z = p at *
  generalize qsq a B h z = q at *
  generalize fderiv ℝ h z (0, 1) = hm at *
  generalize (conj (A z) * fderiv ℝ A z (0, 1)).re = s at *
  generalize (conj (B z) * fderiv ℝ B z (0, 1)).re = t at *
  generalize Real.exp (2 * h z / a) = E at *
  generalize Real.exp (-(2 * h z / a)) = E' at *
  generalize (A z * px B z).im = J at *
  generalize (B z * px A z).im = J' at *
  have hS : a * (a ^ 2 + p + q) * (s * E) = (a ^ 2 + p) * J + p * J' := by
    linear_combination E * h5 + ((a ^ 2 + p) * J + p * J') * hE
  have hT : a * (a ^ 2 + p + q) * (t * E') = -((a ^ 2 + q) * J' + q * J) := by
    linear_combination E' * h4 - ((a ^ 2 + q) * J' + q * J) * hE
  have hH : hm * (a ^ 2 + p + q) = a - a * (s * E) + a * (t * E') := by
    field_simp at h3
    linear_combination -h3
  refine mul_left_cancel₀ (mul_pos ha hK).ne' ?_
  have hd : 2 / a * hm * q * a = 2 * hm * q := by field_simp
  linear_combination (2 * (a ^ 2 + p + q) - 2 * q) * hT + 2 * q * hS -
    2 * q * (a ^ 2 + p + q) * hH - (a ^ 2 + p + q) ^ 2 * hd

/-- The two products of first derivatives in `L |W|²`. -/
theorem IsLocalSolution.im_eq' (ha : 0 < a) (hz : z ∈ U) :
    a * ksq a A B h z * (px B z * pmu A z).im =
        (a ^ 2 + psq a A h z) * Real.exp (-(2 * h z / a)) * ‖px B z‖ ^ 2
          + (A z * px B z * conj (B z * px A z)).re ∧
      a * ksq a A B h z * (pmu B z * px A z).im =
        -((a ^ 2 + qsq a B h z) * Real.exp (2 * h z / a) * ‖px A z‖ ^ 2
          + (A z * px B z * conj (B z * px A z)).re) := by
  obtain ⟨h1', h2'⟩ := hs.eq_mul ha hz
  generalize a * ksq a A B h z = k at *
  generalize a ^ 2 + psq a A h z = c₁ at *
  generalize a ^ 2 + qsq a B h z = c₂ at *
  generalize Real.exp (-(2 * h z / a)) = E₁ at *
  generalize Real.exp (2 * h z / a) = E₂ at *
  generalize pmu A z = Am at *
  generalize pmu B z = Bm at *
  generalize px A z = Ax at *
  generalize px B z = Bx at *
  generalize A z = α at *
  generalize B z = β at *
  have e1 := congrArg Complex.re h1'
  have e2 := congrArg Complex.im h1'
  have e3 := congrArg Complex.re h2'
  have e4 := congrArg Complex.im h2'
  simp at e1 e2 e3 e4
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  constructor
  · linear_combination Bx.im * e1 + Bx.re * e2
  · linear_combination Ax.im * e3 + Ax.re * e4

/-- `L |W|²` for the operator `L f = f_xx + ∂_μ (|K|² f_μ)`, in first derivatives. -/
theorem IsLocalSolution.laplace_qsq (hU : IsOpen U) (ha : 0 < a) (hz : z ∈ U) :
    px (px (qsq a B h)) z + pmu (fun z => ksq a A B h z * pmu (qsq a B h) z) z =
      2 * a * ((px B z * pmu A z).im - (pmu B z * px A z).im) - 2 * pmu (qsq a B h) z := by
  obtain ⟨hA, hB, hh⟩ := hs.contDiffAt hU hz
  have hB' := (hB.differentiableAt two_ne_zero).hasFDerivAt
  have hA' := hA.differentiableAt_fderiv
  have hAx : HasFDerivAt (px A) ((fderiv ℝ (fderiv ℝ A) z).flip (1, 0)) z := by
    refine (hA'.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) z)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => by simp
  have hAm : HasFDerivAt (pmu A) ((fderiv ℝ (fderiv ℝ A) z).flip (0, 1)) z := by
    refine (hA'.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) z)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => by simp
  have hsymm := fderiv_fderiv_symm hA.eventually_differentiableAt hA' (1, 0) (0, 1)
  have h1 : px (qsq a B h) =ᶠ[𝓝 z] fun z => 2 * a * (B z * pmu A z).im := by
    filter_upwards [hU.mem_nhds hz] with y hy using hs.px_qsq hU ha hy
  have h2 : (fun z => ksq a A B h z * pmu (qsq a B h) z) =ᶠ[𝓝 z]
      fun z => -2 * qsq a B h z - 2 * a * (B z * px A z).im := by
    filter_upwards [hU.mem_nhds hz] with y hy using hs.ksq_mul_pmu_qsq hU ha hy
  have h3 := ((Complex.imCLM.hasFDerivAt.comp z (hB'.mul hAm)).const_mul (2 * a))
  have h4 := ((hs.differentiableAt_sq hU hz).2.hasFDerivAt.const_mul (-2)).sub
    ((Complex.imCLM.hasFDerivAt.comp z (hB'.mul hAx)).const_mul (2 * a))
  have h5 : px (px (qsq a B h)) z = _ :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) (h1.fderiv_eq.trans h3.fderiv)
  have h6 : pmu (fun z => ksq a A B h z * pmu (qsq a B h) z) z = _ :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) (h2.fderiv_eq.trans h4.fderiv)
  rw [h5, h6]
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    ContinuousLinearMap.flip_apply, hsymm, Complex.imCLM_apply, Complex.add_im]
  simp only [px, pmu]
  rw [mul_comm (fderiv ℝ A z (0, 1)), mul_comm (fderiv ℝ A z (1, 0))]
  ring

/-- **`|W|²` is a subsolution**, with a positive lower bound where `W ≠ 0`:
`|K|² L |W|² ≥ 2 |W|²`. The proof is the identity `½ |K|² L |W|² = |A B_x + B A_x|²
+ a² (e^{-2h/a} |B_x|² + e^{2h/a} |A_x|²) + 2 |W|² + 2 a Im (B A_x)`. -/
theorem IsLocalSolution.two_mul_qsq_le (hU : IsOpen U) (ha : 0 < a) (hz : z ∈ U) :
    2 * qsq a B h z ≤ ksq a A B h z *
      (px (px (qsq a B h)) z + pmu (fun z => ksq a A B h z * pmu (qsq a B h) z) z) := by
  have h1 := hs.laplace_qsq hU ha hz
  have h2 := hs.ksq_mul_pmu_qsq hU ha hz
  obtain ⟨h3, h4⟩ := hs.im_eq' ha hz
  have hE := exp_mul_exp_neg a h z
  have hE1 := Real.exp_pos (2 * h z / a)
  have hE2 := Real.exp_pos (-(2 * h z / a))
  have hp : psq a A h z * Real.exp (-(2 * h z / a)) = ‖A z‖ ^ 2 := by
    rw [psq, mul_assoc, hE, mul_one]
  have hq : qsq a B h z * Real.exp (2 * h z / a) = ‖B z‖ ^ 2 := by
    rw [qsq, mul_assoc, mul_comm (Real.exp _), hE, mul_one]
  rw [h1]
  have h5 : ‖A z * px B z + B z * px A z‖ ^ 2 = ‖A z‖ ^ 2 * ‖px B z‖ ^ 2 +
      ‖B z‖ ^ 2 * ‖px A z‖ ^ 2 + 2 * (A z * px B z * conj (B z * px A z)).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul]
    simp only [Complex.normSq_eq_norm_sq]
  -- `a |Im (B A_x)| ≤ ½ (|W|² + a² e^{2h/a} |A_x|²)`
  have h6 : -(2 * a * (B z * px A z).im) ≤
      qsq a B h z + a ^ 2 * Real.exp (2 * h z / a) * ‖px A z‖ ^ 2 := by
    have h7 : -(B z * px A z).im ≤ ‖B z‖ * ‖px A z‖ := by
      rw [← norm_mul]
      exact (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    have h8 : (‖B z‖ * ‖px A z‖) ^ 2 =
        qsq a B h z * (Real.exp (2 * h z / a) * ‖px A z‖ ^ 2) := by
      rw [mul_pow, ← hq]
      ring
    have h9 := two_mul_le_add_sq (‖B z‖ * Real.sqrt (Real.exp (-(2 * h z / a))))
      (a * Real.sqrt (Real.exp (2 * h z / a)) * ‖px A z‖)
    have h10 : Real.sqrt (Real.exp (-(2 * h z / a))) * Real.sqrt (Real.exp (2 * h z / a)) = 1 := by
      rw [← Real.sqrt_mul hE2.le, mul_comm, hE, Real.sqrt_one]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hE2.le, Real.sq_sqrt hE1.le] at h9
    have h11 : 2 * (‖B z‖ * Real.sqrt (Real.exp (-(2 * h z / a)))) *
        (a * Real.sqrt (Real.exp (2 * h z / a)) * ‖px A z‖) = 2 * a * (‖B z‖ * ‖px A z‖) := by
      linear_combination 2 * a * (‖B z‖ * ‖px A z‖) * h10
    rw [h11] at h9
    have h12 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2 * a)
    rw [qsq]
    linarith
  have h7 : 0 ≤ ‖A z * px B z + B z * px A z‖ ^ 2 := sq_nonneg _
  have h8 : 0 ≤ a ^ 2 * Real.exp (-(2 * h z / a)) * ‖px B z‖ ^ 2 := by positivity
  have h9 : ksq a A B h z * (2 * a * ((px B z * pmu A z).im - (pmu B z * px A z).im) -
      2 * pmu (qsq a B h) z) = 2 * (‖A z * px B z + B z * px A z‖ ^ 2 +
        a ^ 2 * Real.exp (-(2 * h z / a)) * ‖px B z‖ ^ 2 +
        a ^ 2 * Real.exp (2 * h z / a) * ‖px A z‖ ^ 2 + 2 * qsq a B h z +
        2 * a * (B z * px A z).im) := by
    rw [h5]
    linear_combination 2 * h3 - 2 * h4 - 2 * h2 + 2 * ‖px B z‖ ^ 2 * hp + 2 * ‖px A z‖ ^ 2 * hq
  rw [h9]
  linarith

end firstOrder

/-! ### The reflection `μ ↦ -μ` -/

/-- The reflection `(x, μ) ↦ (x, -μ)`. -/
noncomputable def refl : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)

@[simp] theorem refl_apply (z : ℝ × ℝ) : refl z = (z.1, -z.2) := rfl

theorem refl_refl (z : ℝ × ℝ) : refl (refl z) = z := by simp

theorem px_comp_refl {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F)
    (z : ℝ × ℝ) : px (fun z => f (refl z)) z = px f (refl z) := by
  have h1 : fderiv ℝ (f ∘ refl) z = _ := refl.comp_right_fderiv
  change fderiv ℝ (f ∘ refl) z (1, 0) = _
  rw [h1]
  simp [px]

theorem pmu_comp_refl {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F)
    (z : ℝ × ℝ) : pmu (fun z => f (refl z)) z = -pmu f (refl z) := by
  have h1 : fderiv ℝ (f ∘ refl) z = _ := refl.comp_right_fderiv
  have h2 : ((0 : ℝ), (-1 : ℝ)) = -(0, 1) := by simp
  change fderiv ℝ (f ∘ refl) z (0, 1) = _
  rw [h1]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, refl_apply, h2, map_neg,
    pmu]

/-- The reflection exchanges `V` and `W`: with `(A, B, h)` also `(B, A, -h) ∘ refl` is a solution
of (S). -/
theorem IsLocalSolution.reflect (hs : IsLocalSolution a U A B h) :
    IsLocalSolution a (refl ⁻¹' U) (fun z => B (refl z)) (fun z => A (refl z))
      (fun z => -h (refl z)) := by
  have hc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
      (hf : ContDiffOn ℝ 2 f U) : ContDiffOn ℝ 2 (fun z => f (refl z)) (refl ⁻¹' U) :=
    hf.comp refl.contDiff.contDiffOn fun _ hz => hz
  have e1 (t : ℝ) : 2 * -t / a = -(2 * t / a) := by ring
  have e2 (t : ℝ) : -t / a = -(t / a) := by ring
  have hn (V W : ℂ) : normK2 a W V = normK2 a V W := by
    rw [normK2, normK2]
    ring
  refine ⟨⟨hc hs.contDiffOn.2.1, hc hs.contDiffOn.1, (hc hs.contDiffOn.2.2).neg⟩, fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := hs.height _ hz
    simp only [e1, neg_neg]
    have h2 : (refl z).2 = -z.2 := rfl
    rw [h2] at h1
    linarith
  · have h1 := hs.eq₂ _ hz
    rw [pmu_comp_refl, px_comp_refl, px_comp_refl]
    simp only [e1, e2, neg_neg]
    rw [h1, hn]
    ring
  · have h1 := hs.eq₁ _ hz
    rw [pmu_comp_refl, px_comp_refl, px_comp_refl]
    simp only [e1, e2, neg_neg]
    rw [h1, hn]
    ring

/-- **The core of the proof of Lemma 2.1**: `|W|²` is a subsolution, and the formula which gives
(hopf1) on the top. -/
theorem subharmonic_W {U : Set (ℝ × ℝ)} (hU : IsOpen U) (ha : 0 < a)
    (hs : IsLocalSolution a U A B h) {z : ℝ × ℝ} (hz : z ∈ U) :
    let V := fun z => A z * (Real.exp (h z / a) : ℂ)
    let W := fun z => B z * (Real.exp (-(h z / a)) : ℂ)
    0 ≤ px (px fun z => ‖W z‖ ^ 2) z
      + pmu (fun z => normK2 a (V z) (W z) * pmu (fun z => ‖W z‖ ^ 2) z) z ∧
    normK2 a (V z) (W z) * pmu (fun z => ‖W z‖ ^ 2) z =
      -2 * ‖W z‖ ^ 2 - 2 * (W z * (a * px V z - V z * px h z)).im := by
  intro V W
  have h1 : (fun z => ‖W z‖ ^ 2) = qsq a B h := funext fun z => norm_W_sq a B h z
  have h2 : (fun z => normK2 a (V z) (W z)) = ksq a A B h := funext fun z => normK2_eq a A B h z
  have h3 (z) : normK2 a (V z) (W z) = ksq a A B h z := congrFun h2 z
  have h4 : ‖W z‖ ^ 2 = qsq a B h z := norm_W_sq a B h z
  simp only [h1, h3, h4]
  constructor
  · have h5 := hs.two_mul_qsq_le hU ha hz
    have h6 := qsq_nonneg a B h z
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ksq a A B h z * _) (ksq_pos ha A B h z)
  · rw [hs.ksq_mul_pmu_qsq hU ha hz]
    -- `a V_x - V h_x = a e^{h/a} A_x`
    obtain ⟨hA, -, hh⟩ := hs.differentiableAt hU hz
    have h5 : HasFDerivAt (fun z => Real.exp (h z / a))
        ((Real.exp (h z / a) / a) • fderiv ℝ h z) z := by
      have h6 : HasFDerivAt (fun z => h z / a) (a⁻¹ • fderiv ℝ h z) z :=
        (hh.hasFDerivAt.const_mul a⁻¹).congr_of_eventuallyEq
          (Eventually.of_forall fun z => div_eq_inv_mul _ _)
      refine h6.exp.congr_fderiv ?_
      rw [smul_smul, ← div_eq_mul_inv]
    have h6 : px V z = A z * ((Real.exp (h z / a) / a * px h z : ℝ) : ℂ) +
        Real.exp (h z / a) * px A z := by
      have h7 := hA.hasFDerivAt.mul (Complex.ofRealCLM.hasFDerivAt.comp z h5)
      exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L (1, 0)) h7.fderiv
    have h7 : W z * (a * px V z - V z * px h z) = (a : ℝ) * (B z * px A z) := by
      have h8 : (Real.exp (-(h z / a)) : ℂ) * Real.exp (h z / a) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          Complex.ofReal_one]
      have h9 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      rw [h6]
      simp only [V, W]
      push_cast
      field_simp
      push_cast at h8
      linear_combination (a * B z * px A z) * h8
    rw [h7, Complex.im_ofReal_mul]
    ring

end WallAnyTwo
