/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.EllipticAt
import Geomlib.Hodge.Regularity

/-!
# Examples of operators with variable coefficients

* **Where the coefficients degenerate.** The operator `∂/∂x + i a(x) ∂/∂y` on the plane is elliptic
  if and only if `a` has no zero (`isEllipticOn_shear_iff`). For `a(x) = x` this is the operator of
  Mizohata, which is not elliptic near the line `x = 0`.
* **The Euler operator** `P u (x) = u'(x) x` on a normed space. The divergence of its symbol is the
  dimension of the space, and the weak form of `P u = f` is `∫ φ f = - ∫ (n φ + φ'(x) x) u`. On the
  line `|x|` is a weak solution of `x u' = u`, and the theorem on the equation for the derivatives
  (`IsWeakSolution.fderiv_apply`) shows that `v = sign x` is a weak solution of `x v' = 0`, although
  the derivative of `v` is not a function. By the uniqueness of the right side the signs in that
  theorem are tested.
-/

open MeasureTheory Set Filter Metric Module
open scoped ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace VariableFirstOrder

/-! ### The operator `∂/∂x + i a(x) ∂/∂y` -/

section shear

variable {a : ℝ → ℝ}

/-- A gradient bound for `∂/∂x` on complex functions gives one on real functions. -/
private theorem ellipticAt_partialRe {z : ℂ} (h : (shear a).EllipticAt z volume)
    (h0 : a z.re = 0) (w : ℂ) : partialRe.EllipticAt w volume := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun φ hφ hφc => ?_⟩
  have h1 := hK (Complex.ofRealCLM ∘ φ) (Complex.ofRealCLM.contDiff.comp hφ)
    (hφc.comp_left (map_zero _))
  have h2 (x : ℂ) : fderiv ℝ (Complex.ofRealCLM ∘ φ) x = Complex.ofRealCLM ∘L fderiv ℝ φ x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
  have h3 (x : ℂ) : ((shear a).frozen z).symbol (fderiv ℝ (Complex.ofRealCLM ∘ φ) x) =
      ((fderiv ℝ φ x 1 : ℝ) : ℂ) := by
    simp [frozen, shear, h0, h2]
  have h4 : eLpNorm (fderiv ℝ (Complex.ofRealCLM ∘ φ)) 2 volume =
      eLpNorm (fderiv ℝ φ) 2 volume := by
    refine eLpNorm_congr_norm_ae ?_ ?_ (Eventually.of_forall fun x => ?_)
    · exact ((Complex.ofRealCLM.contDiff.comp hφ).continuous_fderiv (n := ∞)
        (by simp)).aestronglyMeasurable
    · exact (hφ.continuous_fderiv (by simp)).aestronglyMeasurable
    · rw [h2]
      exact Complex.ofRealLI.norm_toContinuousLinearMap_comp
  rw [h4] at h1
  refine h1.trans (mul_le_mul_right (le_of_eq ?_) _)
  simp_rw [h3]
  refine eLpNorm_congr_norm_ae ?_ ?_ (Eventually.of_forall fun x => Complex.norm_real _)
  · exact (Complex.continuous_ofReal.comp ((hφ.continuous_fderiv (by simp)).clm_apply
      continuous_const)).aestronglyMeasurable
  · exact ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable

/-- The operator `∂/∂x + i a(x) ∂/∂y` is elliptic at the points where `a` is not zero, and only at
these points. -/
theorem ellipticAt_shear_iff {z : ℂ} : (shear a).EllipticAt z volume ↔ a z.re ≠ 0 := by
  refine ⟨fun h h0 => not_isEllipticOn_partialRe (isEllipticOn_of_ellipticAt isOpen_univ
    isSmoothOn_partialRe.symbol.continuousOn isSmoothOn_partialRe.potential.continuousOn
      fun w _ => ellipticAt_partialRe h h0 w), fun h => EllipticAt.of_injective fun ξ hξ => ?_⟩
  have h1 : (ξ.re + a z.re * ξ.im * Complex.I : ℂ) ≠ 0 := by
    intro h0
    have h2 := congr_arg Complex.re h0
    have h3 := congr_arg Complex.im h0
    simp at h2 h3
    exact hξ (Complex.ext h2 (h3.resolve_left h))
  intro v w hvw
  rw [symbolAt_shear, symbolAt_shear] at hvw
  exact mul_left_cancel₀ h1 hvw

/-- **The operator `∂/∂x + i a(x) ∂/∂y` is elliptic on the plane if and only if `a` has no
zero.** -/
theorem isEllipticOn_shear_iff (ha : ContDiff ℝ ∞ a) :
    (shear a).IsEllipticOn univ volume ↔ ∀ x, a x ≠ 0 := by
  rw [isEllipticOn_iff_ellipticAt isOpen_univ (isSmoothOn_shear ha).symbol.continuousOn
    (isSmoothOn_shear ha).potential.continuousOn]
  exact ⟨fun h x => ellipticAt_shear_iff.1 (h x (mem_univ _)), fun h z _ =>
    ellipticAt_shear_iff.2 (h z.re)⟩

/-- The operator `∂/∂x + i x ∂/∂y` is not elliptic on the plane. -/
example : ¬(shear fun x => x).IsEllipticOn univ volume := fun h =>
  (isEllipticOn_shear_iff contDiff_id).1 h 0 rfl

end shear

/-! ### The Euler operator -/

section euler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- The Euler operator `P u (x) = u'(x) x` for real functions on `E`. -/
noncomputable def euler : VariableFirstOrder E ℝ ℝ where
  symbol x := ContinuousLinearMap.apply ℝ ℝ x
  potential := 0

theorem euler_apply (u : E → ℝ) (x : E) : (euler E).apply u x = fderiv ℝ u x x := add_zero _

/-- The symbol is linear in the point `x`. -/
private theorem hasFDerivAt_symbol_euler (x : E) : HasFDerivAt (euler E).symbol
    (ContinuousLinearMap.apply ℝ ℝ : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ) x :=
  (ContinuousLinearMap.apply ℝ ℝ : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ).hasFDerivAt

theorem isSmoothOn_euler (Ω : Set E) : (euler E).IsSmoothOn Ω :=
  ⟨(ContinuousLinearMap.apply ℝ ℝ : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.contDiffOn,
    contDiffOn_const⟩

/-- The divergence of the symbol is the dimension: `∑ ∂ᵢ xᵢ = n`. -/
theorem divSymbol_euler [FiniteDimensional ℝ E] (x : E) (v : ℝ) :
    (euler E).divSymbol x v = finrank ℝ E * v := by
  rw [divSymbol, _root_.sum_apply]
  simp [(hasFDerivAt_symbol_euler x).fderiv]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [BorelSpace E] in
/-- The weak equation, written out: `∫ φ f = - ∫ (n φ + φ'(x) x) u`. -/
theorem isWeakSolution_euler_iff {μ : Measure E} [μ.IsAddHaarMeasure] {u f : E → ℝ}
    (hu : LocallyIntegrable u μ) (hf : LocallyIntegrable f μ) :
    (euler E).IsWeakSolution univ u f μ ↔ ∀ φ : E → ℝ, IsTestFunction univ φ →
      ∫ x, φ x * f x ∂μ = -∫ x, (finrank ℝ E * φ x + fderiv ℝ φ x x) * u x ∂μ := by
  have h (φ : E → ℝ) (x : E) : φ x • ((euler E).potential x (u x) - (euler E).divSymbol x (u x)) -
      (euler E).symbolAt x (fderiv ℝ φ x) (u x) =
        -((finrank ℝ E * φ x + fderiv ℝ φ x x) * u x) := by
    rw [divSymbol_euler, symbolAt_apply]
    simp [euler]
    ring
  constructor
  · intro h1 φ hφ
    have h2 := h1.integral_smul_eq φ hφ
    simp_rw [h, integral_neg] at h2
    exact h2
  · intro h1
    refine ⟨isOpen_univ, hu.locallyIntegrableOn _, hf.locallyIntegrableOn _, fun φ hφ => ?_⟩
    simp_rw [h, integral_neg]
    exact h1 φ hφ

/-- The function `|x|` on the line has the weak derivative `sign x`. -/
private theorem hasWeakFDeriv_abs : HasWeakFDeriv univ (fun x : ℝ => |x|)
    (fun x => fderiv ℝ (fun x : ℝ => |x|) x) volume :=
  .of_locallyLipschitzOn isOpen_univ
    (lipschitzWith_one_norm (E := ℝ)).locallyLipschitz.locallyLipschitzOn

private theorem fderiv_abs_apply_one (x : ℝ) :
    fderiv ℝ (fun x : ℝ => |x|) x 1 = SignType.sign x := by
  rw [fderiv_apply_one_eq_deriv]
  exact deriv_abs x

/-- **`|x|` is a weak solution of `x u' = u`.** -/
theorem isWeakSolution_euler_abs :
    (euler ℝ).IsWeakSolution univ (fun x : ℝ => |x|) (fun x => |x|) volume := by
  refine .of_hasWeakFDeriv hasWeakFDeriv_abs ((isSmoothOn_euler univ).symbol.of_le (by simp))
    continuousOn_const (continuous_abs.locallyIntegrable.locallyIntegrableOn _)
      (Eventually.of_forall fun x _ => ?_)
  have h1 : fderiv ℝ (fun x : ℝ => |x|) x x = x * fderiv ℝ (fun x : ℝ => |x|) x 1 := by
    conv_lhs => rw [show x = x • (1 : ℝ) by simp]
    rw [map_smul]
    simp
  change fderiv ℝ (fun x : ℝ => |x|) x x + 0 = |x|
  rw [h1, fderiv_abs_apply_one, add_zero, self_mul_sign]

/-- **The sign is a weak solution of `x v' = 0`**, by the equation for the derivative of `|x|`. The
derivative of the sign is not a function. -/
theorem isWeakSolution_euler_sign :
    (euler ℝ).IsWeakSolution univ (fun x : ℝ => (SignType.sign x : ℝ)) (fun _ => 0) volume := by
  have h1 : (fun x : ℝ => fderiv ℝ (fun x : ℝ => |x|) x 1 -
      fderiv ℝ (euler ℝ).symbol x 1 (fderiv ℝ (fun x : ℝ => |x|) x) -
        fderiv ℝ (euler ℝ).potential x 1 |x|) = fun _ => 0 := by
    funext x
    rw [(hasFDerivAt_symbol_euler x).fderiv, show (euler ℝ).potential = fun _ => 0 from rfl]
    simp
  have h2 := isWeakSolution_euler_abs.fderiv_apply ((isSmoothOn_euler univ).symbol.of_le (by simp))
    contDiffOn_const hasWeakFDeriv_abs hasWeakFDeriv_abs 1
      (by rw [h1]; exact locallyIntegrable_zero.locallyIntegrableOn _)
  rw [h1] at h2
  simpa only [fderiv_abs_apply_one] using h2

/-- A test of the signs: no other constant is possible on the right side. With `f' + a' u'` in place
of `f' - a' u'` the right side would be `2 sign x`. -/
example (c : ℝ) (h : (euler ℝ).IsWeakSolution univ (fun x : ℝ => (SignType.sign x : ℝ))
    (fun _ => c) volume) : c = 0 := by
  obtain ⟨x, hx⟩ := (h.ae_eq_right isWeakSolution_euler_sign).exists
  exact hx (mem_univ x)

end euler

end VariableFirstOrder
