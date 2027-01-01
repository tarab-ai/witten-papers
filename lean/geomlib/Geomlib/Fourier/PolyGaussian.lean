/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.PolynomialPositivity
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Polynomials times a Gaussian, and their Fourier transforms

For a polynomial `P` with integer coefficients let `f x = P (2π|x|²) e^{-π|x|²}` on `ℝᵈ`. This is a
Schwartz function, and its Fourier transform has the same form, with another polynomial `Q`. If `P`
is multiplied by the variable `t`, then `Q` goes over into `T Q`, where
`T Q = -4 t Q'' + (4 t - 2 d) Q' + (d - t) Q`. So `Q` is computed from `P` by Horner's scheme, with
integers only, and the kernel can do it (`by decide +kernel`).

## Main definitions

* `SchwartzMap.gaussian E`: the function `e^{-π|x|²}` as a Schwartz function.
* `PolyPos.polyGaussian d p`: the function `P (2π|x|²) e^{-π|x|²}`, `P` given by the list `p` of its
  coefficients.
* `PolyPos.opT d p`: the coefficients of `T P`.
* `PolyPos.fourierList d p`: the coefficients of `Q`.

## Main statements

* `SchwartzMap.fourier_gaussian`: the Gaussian is its own Fourier transform.
* `SchwartzMap.laplacian_fourier`: multiplication by `|x|²` and the Laplace operator.
* `SchwartzMap.laplacian_apply_of_radial`: the Laplacian of a radial function.
* `PolyPos.fourier_polyGaussian_cons`: multiplication by `t` goes over into `T`.
* `PolyPos.fourier_polyGaussian`: the Fourier transform of `polyGaussian d p` is
  `polyGaussian d (fourierList d p)`.
-/

open Real Module
open scoped SchwartzMap FourierTransform RealInnerProductSpace Laplacian LineDeriv ContDiff Nat

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A power of `1 + r` times `exp (-(π r²))` is bounded. -/
private theorem one_add_pow_mul_exp_le (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ N * rexp (-(π * r ^ 2)) ≤ N ! * rexp 2 := by
  have h1 : (1 + r) ^ N ≤ N ! * rexp (1 + r) := by
    have := Real.pow_div_factorial_le_exp (1 + r) (by positivity) N
    rwa [div_le_iff₀' (by positivity)] at this
  calc (1 + r) ^ N * rexp (-(π * r ^ 2)) ≤ N ! * rexp (1 + r) * rexp (-(π * r ^ 2)) := by gcongr
    _ = N ! * rexp (1 + r - π * r ^ 2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ N ! * rexp 2 := by
      gcongr
      nlinarith [Real.pi_gt_three, sq_nonneg (r - 1), sq_nonneg r]

private theorem gaussian_decay (k n : ℕ) : ∃ C : ℝ, ∀ x : E,
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : E => rexp (-(π * ‖x‖ ^ 2))) x‖ ≤ C := by
  obtain ⟨m, C, hC, h⟩ :=
    (Function.hasTemperateGrowth_norm_sq (H := E)).norm_iteratedFDeriv_le_uniform n
  refine ⟨n ! * π ^ n * (C + 1) ^ n * ((k + m * n) ! * rexp 2), fun x => ?_⟩
  have h1 : (fun x : E => rexp (-(π * ‖x‖ ^ 2))) =
      (fun t : ℝ => rexp (-π * t)) ∘ fun x : E => ‖x‖ ^ 2 := by ext; simp
  have hD : (1 : ℝ) ≤ (C + 1) * (1 + ‖x‖) ^ m :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith [norm_nonneg x]))
  have h2 : ‖iteratedFDeriv ℝ n (fun x : E => rexp (-(π * ‖x‖ ^ 2))) x‖ ≤
      n ! * (π ^ n * rexp (-(π * ‖x‖ ^ 2))) * ((C + 1) * (1 + ‖x‖) ^ m) ^ n := by
    rw [h1]
    refine norm_iteratedFDeriv_comp_le (N := ∞) (by fun_prop) (contDiff_norm_sq ℝ)
      (by exact_mod_cast le_top) x (fun i hi => ?_) fun i hi hin => ?_
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul, norm_mul,
        norm_pow, norm_neg, Real.norm_of_nonneg pi_pos.le, Real.norm_of_nonneg (exp_pos _).le,
        neg_mul]
      gcongr
      linarith [pi_gt_three]
    · calc _ ≤ C * (1 + ‖x‖) ^ m := h i hin x
        _ ≤ (C + 1) * (1 + ‖x‖) ^ m := by gcongr; linarith
        _ ≤ _ := le_self_pow₀ hD (by omega)
  calc _ ≤ (1 + ‖x‖) ^ k *
        (n ! * (π ^ n * rexp (-(π * ‖x‖ ^ 2))) * ((C + 1) * (1 + ‖x‖) ^ m) ^ n) := by
        gcongr; linarith
    _ = n ! * π ^ n * (C + 1) ^ n * ((1 + ‖x‖) ^ (k + m * n) * rexp (-(π * ‖x‖ ^ 2))) := by
        rw [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_le _ (norm_nonneg x))
        (by positivity)

variable (E) in
/-- The Gaussian `exp (-π |x|²)` as a Schwartz function. -/
noncomputable def gaussian : 𝓢(E, ℂ) :=
  postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
    { toFun := fun x : E => rexp (-(π * ‖x‖ ^ 2))
      smooth' := by have := contDiff_norm_sq ℝ (E := E) (n := ∞); fun_prop
      decay' := gaussian_decay }

theorem gaussian_apply (x : E) : gaussian E x = rexp (-(π * ‖x‖ ^ 2)) := rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian `exp (-π |x|²)` is its own Fourier transform. -/
theorem fourier_gaussian : 𝓕 (gaussian E) = gaussian E := by
  ext x
  have h := fourier_gaussian_innerProductSpace (V := E) (b := π) (by simpa using pi_pos) x
  rw [fourier_coe]
  have h1 : (gaussian E : E → ℂ) = fun v => Complex.exp (-(π : ℂ) * ‖v‖ ^ 2) := by
    ext v; rw [gaussian_apply]; push_cast; ring_nf
  rw [h1, h]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [div_self this, Complex.one_cpow, one_mul]
  congr 1
  field_simp

/-- Multiplication by `|x|²` goes over into the Laplace operator under the Fourier transform. -/
theorem laplacian_fourier (f : 𝓢(E, ℂ)) :
    Δ (𝓕 f) = 𝓕 ((-(4 * π ^ 2) : ℝ) • smulLeftCLM ℂ (fun x : E => ‖x‖ ^ 2) f) := by
  have hs (m : E) : (inner ℝ · m).HasTemperateGrowth :=
    ((innerSL ℝ).flip m).hasTemperateGrowth
  rw [laplacian_eq_sum (stdOrthonormalBasis ℝ E)]
  simp_rw [lineDerivOp_fourier_eq, ← FourierTransform.fourier_sum]
  congr 1
  ext x
  have hn : (fun x : E => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  simp only [sum_apply, smul_apply, smulLeftCLM_apply_apply (hs _), smulLeftCLM_apply_apply hn]
  rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left x, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, Complex.real_smul, Real.norm_eq_abs, sq_abs]
  push_cast
  ring_nf
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of a radial function `x ↦ g (2π|x|²)`. -/
theorem _root_.hasFDerivAt_comp_two_pi_norm_sq {g : ℝ → ℝ} {g' : ℝ} {x : E}
    (hg : HasDerivAt g g' (2 * π * ‖x‖ ^ 2)) :
    HasFDerivAt (fun y : E => g (2 * π * ‖y‖ ^ 2)) ((4 * π * g') • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : E => 2 * π * ‖y‖ ^ 2) ((2 * π) • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (2 * π)
  refine (hg.comp_hasFDerivAt x h1).congr_fderiv ?_
  ext y
  simp
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The Laplacian of a radial Schwartz function** `f x = g t`, `t = 2π|x|²`:
`Δ f = 8π t g'' + 4π d g'`, where `d` is the dimension. -/
theorem laplacian_apply_of_radial {f : 𝓢(E, ℂ)} {g g' g'' : ℝ → ℝ}
    (hf : ∀ x, f x = g (2 * π * ‖x‖ ^ 2)) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t) (x : E) :
    Δ f x = (4 * π * (2 * (2 * π * ‖x‖ ^ 2) * g'' (2 * π * ‖x‖ ^ 2) +
      finrank ℝ E * g' (2 * π * ‖x‖ ^ 2)) : ℝ) := by
  have h1 (m y : E) : ∂_{m} f y = ((4 * π * ⟪y, m⟫ * g' (2 * π * ‖y‖ ^ 2) : ℝ) : ℂ) := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp y (hasFDerivAt_comp_two_pi_norm_sq (hg _)))
    have h' : (f : E → ℂ) = Complex.ofRealCLM ∘ fun y : E => g (2 * π * ‖y‖ ^ 2) := by
      ext y; simp [hf]
    rw [lineDerivOp_apply_eq_fderiv, h', h.fderiv]
    simp
    ring
  have h2 (m y : E) : ∂_{m} (∂_{m} f) y = ((4 * π * (‖m‖ ^ 2 * g' (2 * π * ‖y‖ ^ 2) +
      4 * π * ⟪y, m⟫ ^ 2 * g'' (2 * π * ‖y‖ ^ 2)) : ℝ) : ℂ) := by
    have h3 : HasFDerivAt (fun y : E => ⟪y, m⟫) ((innerSL ℝ).flip m) y :=
      ((innerSL ℝ).flip m).hasFDerivAt
    have h := Complex.ofRealCLM.hasFDerivAt.comp y
      ((h3.const_mul (4 * π)).mul (hasFDerivAt_comp_two_pi_norm_sq (hg' _)))
    have h' : ((∂_{m} f : 𝓢(E, ℂ)) : E → ℂ) = Complex.ofRealCLM ∘
        ((fun y : E => 4 * π * ⟪y, m⟫) * fun y : E => g' (2 * π * ‖y‖ ^ 2)) := by
      ext y; simp [h1]
    rw [lineDerivOp_apply_eq_fderiv, h', h.fderiv]
    simp [innerSL_apply_apply ℝ]
    ring
  rw [laplacian_eq_sum (stdOrthonormalBasis ℝ E), sum_apply]
  simp_rw [h2]
  rw [← Complex.ofReal_sum]
  congr 1
  simp_rw [← Finset.mul_sum, OrthonormalBasis.norm_eq_one, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  have h4 := (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left x
  simp only [Real.norm_eq_abs, sq_abs] at h4
  rw [h4]
  simp
  ring

end SchwartzMap

/-! ### Polynomials times the Gaussian -/

open SchwartzMap Polynomial

namespace PolyPos

theorem hasTemperateGrowth_ev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : List ℤ)
    {g : E → ℝ} (hg : g.HasTemperateGrowth) : (fun x => ev p (g x)).HasTemperateGrowth := by
  induction p with
  | nil => simp only [ev_nil]; fun_prop
  | cons c p ih => simp only [ev_cons]; fun_prop

/-- `P (2π|x|²) e^{-π|x|²}` as a Schwartz function. -/
noncomputable def polyGaussian (d : ℕ) (p : List ℤ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) => ev p (2 * π * ‖x‖ ^ 2)) (gaussian _)

theorem polyGaussian_apply (d : ℕ) (p : List ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    polyGaussian d p x = ev p (2 * π * ‖x‖ ^ 2) * Real.exp (-(π * ‖x‖ ^ 2)) := by
  rw [polyGaussian, smulLeftCLM_apply_apply (hasTemperateGrowth_ev p (by fun_prop)),
    gaussian_apply, Complex.real_smul]

/-- The coefficients of `T P = -4 t P'' + (4 t - 2 d) P' + (d - t) P`. -/
def opT (d : ℤ) (p : List ℤ) : List ℤ :=
  (List.range (p.length + 1)).map fun k : ℕ =>
    -(4 * (k + 1) * k + 2 * d * (k + 1)) * p.getD (k + 1) 0 + (4 * k + d) * p.getD k 0 -
      if k = 0 then 0 else p.getD (k - 1) 0

/-- The list `opT d p` is the operator `T` on polynomials. -/
theorem toPoly_opT (d : ℤ) (p : List ℤ) :
    toPoly (opT d p) = -(4 * X * derivative (derivative (toPoly p))) +
      (4 * X - C (2 * (d : ℝ))) * derivative (toPoly p) + (C (d : ℝ) - X) * toPoly p := by
  have h4 : (4 : ℝ[X]) = C 4 := rfl
  ext k
  rw [coeff_toPoly, h4]
  have h1 : (opT d p).getD k 0 =
      -(4 * (k + 1) * k + 2 * d * (k + 1)) * p.getD (k + 1) 0 + (4 * k + d) * p.getD k 0 -
      if k = 0 then 0 else p.getD (k - 1) 0 := by
    rcases lt_or_ge k (p.length + 1) with h | h
    · simp [opT, List.getD_eq_getElem?_getD, h]
    · have h2 : p.getD (k + 1) 0 = 0 := List.getD_eq_default _ _ (by omega)
      have h3 : p.getD k 0 = 0 := List.getD_eq_default _ _ (by omega)
      have h4 : p.getD (k - 1) 0 = 0 := List.getD_eq_default _ _ (by omega)
      rw [h2, h3, h4, List.getD_eq_default _ _ (by simpa [opT] using h)]
      simp
  rw [h1]
  cases k with
  | zero =>
    simp only [sub_mul, mul_assoc, coeff_add, coeff_neg, coeff_sub, coeff_C_mul, coeff_X_mul_zero,
      coeff_derivative, coeff_toPoly]
    push_cast
    ring
  | succ k =>
    simp only [sub_mul, mul_assoc, coeff_add, coeff_neg, coeff_sub, coeff_C_mul, coeff_X_mul,
      coeff_derivative, coeff_toPoly, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel]
    push_cast
    ring

theorem polyGaussian_add (d : ℕ) (p q : List ℤ) :
    polyGaussian d (add p q) = polyGaussian d p + polyGaussian d q := by
  ext x
  rw [add_apply]
  simp only [polyGaussian_apply, ev_add]
  push_cast
  ring

/-- Multiplication by `t = 2π|x|²` goes over into the operator `T` under the Fourier transform. -/
theorem fourier_polyGaussian_cons {d : ℕ} {p q : List ℤ}
    (h : 𝓕 (polyGaussian d p) = polyGaussian d q) :
    𝓕 (polyGaussian d (0 :: p)) = polyGaussian d (opT d q) := by
  have hn : (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have h1 : polyGaussian d (0 :: p) = (-(2 * π)⁻¹ : ℝ) •
      ((-(4 * π ^ 2) : ℝ) • smulLeftCLM ℂ (fun x => ‖x‖ ^ 2) (polyGaussian d p)) := by
    ext x
    simp only [smul_apply, smulLeftCLM_apply_apply hn, polyGaussian_apply, ev_cons,
      Complex.real_smul]
    push_cast
    field_simp
    ring
  rw [h1, FourierTransform.fourier_smul, ← laplacian_fourier, h]
  -- the function `Q e^{-t/2}` and its derivatives
  have hQ (P : ℝ[X]) (t : ℝ) : HasDerivAt (fun t => P.eval t * rexp (-(t / 2)))
      ((derivative P - C (1 / 2) * P).eval t * rexp (-(t / 2))) t := by
    have h2 : HasDerivAt (fun t : ℝ => rexp (-(t / 2))) (rexp (-(t / 2)) * -(1 / 2)) t :=
      ((hasDerivAt_id t).div_const 2).neg.exp
    convert (P.hasDerivAt t).mul h2 using 1
    simp
    ring
  ext x
  have hq (x : EuclideanSpace ℝ (Fin d)) : polyGaussian d q x =
      (((toPoly q).eval (2 * π * ‖x‖ ^ 2) * rexp (-(2 * π * ‖x‖ ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [polyGaussian_apply, ev_eq_eval]
    push_cast
    ring_nf
  rw [smul_apply, laplacian_apply_of_radial hq (hQ _) (hQ _), polyGaussian_apply, ev_eq_eval,
    toPoly_opT, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have h3 : -(2 * π * ‖x‖ ^ 2 / 2) = -(π * ‖x‖ ^ 2) := by ring
  simp only [h3, eval_add, eval_neg, eval_sub, eval_mul, eval_C, eval_X, derivative_sub,
    derivative_mul, derivative_C, finrank_euclideanSpace_fin, Int.cast_natCast,
    eval_ofNat, eval_zero]
  field_simp
  ring

/-- The Fourier transform on coefficient lists. -/
def fourierList (d : ℤ) (p : List ℤ) : List ℤ := p.foldr (fun a s => add [a] (opT d s)) []

/-- **The Fourier transform of `P (2π|x|²) e^{-π|x|²}`** is `Q (2π|x|²) e^{-π|x|²}`, where the
list of coefficients of `Q` is computed by `fourierList`. -/
theorem fourier_polyGaussian (d : ℕ) (p : List ℤ) :
    𝓕 (polyGaussian d p) = polyGaussian d (fourierList d p) := by
  induction p with
  | nil =>
    have h : polyGaussian d [] = 0 := by ext x; simp [polyGaussian_apply, ev_nil]
    rw [fourierList, List.foldr_nil, h, FourierTransform.fourier_zero]
  | cons a p ih =>
    have h1 : polyGaussian d [a] = (a : ℂ) • gaussian _ := by
      ext x
      simp [polyGaussian_apply, ev_cons, ev_nil, gaussian_apply]
    have h2 : polyGaussian d (a :: p) = polyGaussian d [a] + polyGaussian d (0 :: p) := by
      rw [← polyGaussian_add]; simp [add]
    rw [h2, FourierTransform.fourier_add, fourier_polyGaussian_cons ih, h1,
      FourierTransform.fourier_smul, fourier_gaussian, ← h1, ← polyGaussian_add]
    rfl

/-- An example: on `ℝ⁷` the function `(7 - 2t) e^{-t/2}`, `t = 2π|x|²`, is an eigenfunction of the
Fourier transform for the eigenvalue `-1`. -/
example (x : EuclideanSpace ℝ (Fin 7)) :
    𝓕 (polyGaussian 7 [7, -2]) x = -polyGaussian 7 [7, -2] x := by
  have h : fourierList (7 : ℕ) [7, -2] = [-7, 2] := by decide
  rw [fourier_polyGaussian, h, polyGaussian_apply, polyGaussian_apply]
  simp only [ev_cons, ev_nil]
  push_cast
  ring

end PolyPos
