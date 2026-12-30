/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.AnticommutingExample
import Geomlib.Operators.Localisation

/-!
# Example: zero vectors of an operator and of its adjoint

The operator `D φ = conj φ' + x φ` on functions `ℝ → ℂ`, linear over the real numbers, is the sum of
the operators `d/dx + x` for the real part and `-d/dx + x` for the imaginary part. So `D` has the
zero vector `g = exp (-x² / 2)`, and the adjoint operator has the zero vector `i g`. We apply the
cut-off argument `FirstOrder.IsElliptic.integral_inner_commutator_eq_zero` to these two vectors and
the unbounded field of linear maps `M x = i x`: the integral of `⟪i g, D (M g)⟫ = (2 x² - 1) g²`
vanishes, although the function is not zero.

## Main statements

* `FirstOrder.gaussian_mem_ker_conjOscillator`, `FirstOrder.I_mul_gaussian_mem_ker_formalAdjoint`:
  the zero vectors.
* `FirstOrder.integral_commutator_gaussian`: `∫ (2 x² - 1) exp (-x²) = 0`.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace ComplexConjugate

namespace FirstOrder

variable {c : ℂ}

theorem isElliptic_conjOscillator (hc : c ≠ 0) :
    (conjOscillator c).IsElliptic ‖c‖₊⁻¹ (volume : Measure ℝ) :=
  .of_pointwise fun T => by
    change ‖T‖ ≤ ‖c‖⁻¹ * ‖c * conj (T 1)‖
    rw [norm_mul, RCLike.norm_conj, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hc)]
    exact T.opNorm_le_bound (norm_nonneg _) fun x => by
      conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_smul, norm_smul, mul_comm]

private theorem conj_gaussian (x : ℝ) : conj (gaussian ℂ x) = gaussian ℂ x := Complex.conj_ofReal _

/-- The function `exp (-x² / 2)` is a zero vector of `conj d/dx + x`. -/
theorem gaussian_mem_ker_conjOscillator : ((memLp_gaussian (𝕜 := ℂ)).toLp _, 0) ∈
    ((conjOscillator 1).closedOp volume).graph := by
  refine mem_graph_closedOp_of_hasWeakFDeriv isLocallyBounded_conjOscillator
    (HasWeakFDeriv.of_contDiff (contDiff_gaussian.of_le (by simp)))
    (memLp_gaussian (𝕜 := ℂ)).coeFn_toLp
    ((Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun x => ?_))
  have h1 := conjOscillator_apply (c := 1) (gaussian ℂ) x
  rw [(hasDerivAt_gaussian (𝕜 := ℂ) x).deriv] at h1
  refine Eq.trans ?_ h1.symm
  simp [conj_gaussian]

theorem memLp_I_mul_gaussian : MemLp (fun x => Complex.I * gaussian ℂ x) 2 volume :=
  (memLp_gaussian (𝕜 := ℂ)).const_mul Complex.I

/-- The function `i exp (-x² / 2)` is a zero vector of the adjoint operator `-conj d/dx + x`. -/
theorem I_mul_gaussian_mem_ker_formalAdjoint : (memLp_I_mul_gaussian.toLp _, 0) ∈
    ((conjOscillator 1).formalAdjoint.closedOp volume).graph := by
  refine mem_graph_closedOp_of_hasWeakFDeriv isLocallyBounded_conjOscillator.formalAdjoint
    (HasWeakFDeriv.of_contDiff ((contDiff_const.mul (contDiff_gaussian (𝕜 := ℂ))).of_le (by simp)))
    memLp_I_mul_gaussian.coeFn_toLp
    ((Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun x => ?_))
  rw [formalAdjoint_conjOscillator]
  change 0 = -(1 * conj (deriv (fun x => Complex.I * gaussian ℂ x) x)) +
    x * conj 1 * (Complex.I * gaussian ℂ x)
  rw [((hasDerivAt_gaussian (𝕜 := ℂ) x).const_mul Complex.I).deriv]
  simp [conj_gaussian]
  ring

/-- The cut-off argument for the zero vectors `exp (-x² / 2)` and `i exp (-x² / 2)` and the field
`M x = i x` of linear maps, which is not bounded. -/
theorem integral_commutator_gaussian : ∫ x : ℝ, (2 * x ^ 2 - 1) * Real.exp (-x ^ 2) = 0 := by
  have hM : ContDiff ℝ 1 fun x : ℝ => ContinuousLinearMap.mul ℝ ℂ (x * Complex.I) :=
    (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  obtain ⟨v', hv', h⟩ := (isElliptic_conjOscillator one_ne_zero).integral_inner_commutator_eq_zero
    isLocallyBounded_conjOscillator gaussian_mem_ker_conjOscillator
    I_mul_gaussian_mem_ker_formalAdjoint hM (C := 1) fun x => by
      refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans ?_
      simp
  -- the function `M g` and its derivative
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => x * Complex.I * gaussian ℂ x)
      (Complex.I * (1 - x ^ 2) * gaussian ℂ x) x := by
    refine (((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).mul
      (hasDerivAt_gaussian (𝕜 := ℂ) x)).congr_deriv ?_
    simp
    ring
  have hg := (memLp_gaussian (𝕜 := ℂ)).coeFn_toLp
  have h1 : ContDiff ℝ 1 fun x : ℝ => x * Complex.I * gaussian ℂ x :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).mul (contDiff_gaussian.of_le (by simp))
  have h2 := (hv'.congr_ae (hg.mono fun x hx _ => by
    rw [ContinuousLinearMap.mul_apply', hx]) (Eventually.of_forall fun _ _ => rfl)).unique
    (HasWeakFDeriv.of_contDiff h1)
  have h3 : ∀ᵐ x : ℝ, ⟪memLp_I_mul_gaussian.toLp _ x, (conjOscillator 1).applyWith
      (fun x => ContinuousLinearMap.mul ℝ ℂ (x * Complex.I)
        ((memLp_gaussian (𝕜 := ℂ)).toLp _ x)) v' x⟫_ℝ = (2 * x ^ 2 - 1) * Real.exp (-x ^ 2) := by
    filter_upwards [h2, hg, memLp_I_mul_gaussian.coeFn_toLp] with x hx hx1 hx2
    have h4 : v' x 1 = Complex.I * (1 - x ^ 2) * gaussian ℂ x := by
      rw [hx (mem_univ x), fderiv_apply_one_eq_deriv, (hd x).deriv]
    have h5 : (gaussian ℂ x).re * (gaussian ℂ x).re = Real.exp (-x ^ 2) := by
      change Real.exp (-x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = _
      rw [← Real.exp_add]
      congr 1
      ring
    have h6 : (gaussian ℂ x).im = 0 := rfl
    rw [← h5, hx2]
    change ⟪_, 1 * conj (v' x 1) + (x * 1 : ℂ) *
      ((x * Complex.I) * (memLp_gaussian (𝕜 := ℂ)).toLp _ x)⟫_ℝ = _
    rw [h4, hx1]
    simp [Complex.inner, h6, ← Complex.ofReal_pow]
    ring
  have h4 : Integrable fun x : ℝ => (2 * x ^ 2 - 1) * Real.exp (-x ^ 2) := by
    have h5 := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := 2) (by norm_num)
    refine ((h5.const_mul 2).sub (integrable_exp_neg_mul_sq (b := 1) one_pos)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, neg_one_mul, Real.rpow_two]
    ring
  rw [← h (h4.congr (h3.mono fun _ hx => hx.symm))]
  exact integral_congr_ae (h3.mono fun _ hx => hx.symm)

end FirstOrder
