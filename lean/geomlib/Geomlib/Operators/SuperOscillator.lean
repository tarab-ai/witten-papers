/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.SpectralFunction
import Geomlib.Operators.CliffordOscillator
import Geomlib.Operators.DiracHardy
import Geomlib.Operators.OscillatorTrace

/-!
# The sum of a rotation and the square of a linear supercharge

Let `D = θ(E p + V z)` be the supercharge with an isometry `E` and a linear map `V`, and let
`R = rotOp θ A B` be the generator of a rotation of the bosons and the fermions. The sum `R + D²` is
the oscillator `½ p² + ½ ‖V z‖²` with a term of first order and a bilinear of the fermions. If the
term of first order is `K Q z`, where `Q` is an oscillator frequency with `‖Q z‖ ≤ ‖V z‖` and `K` is
a skew contraction, and if the bilinear is bounded by a symmetric `P ≥ 0`, then as forms on test
functions

`R + D² ≥ ½ tr Q - ¼ tr P`.

This gives a lower bound for the charge `R` of the zero vectors of `D`, without the diagonalisation
of `D²`.

## Main statements

* `trace_sub_trace_mul_integral_norm_sq_le`: the bound for test functions.
* `le_charge_of_superOp_eq_zero`: a bound of this form for test functions gives the bound for the
  charge of a smooth square-integrable zero vector.
* `superOp_gaussian_smul`, `rotOp_gaussian_smul`: the Gaussian function `exp (-‖A z‖² / 2)` times a
  vector is a zero vector of `D`, and an eigenvector of `R`, under conditions on the vector.
-/

open Finset Filter InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff Topology
open ContinuousLinearMap (adjoint)

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] {θ : Θ →ₗ[ℝ] S →L[ℂ] S}
  {E : Z →L[ℝ] Θ} {A : Z →L[ℝ] Z} {B : Θ →L[ℝ] Θ}

/-- `Re ⟪w, D² w⟫ + Re ⟪w, R w⟫` at one point, without the Laplace operator. -/
private theorem re_inner_square_add_rotOp (hθ : IsCliffordRep θ) (hE : ∀ v, ‖E v‖ = ‖v‖)
    (V : Z →L[ℝ] Θ) {φ : Z → S} (hφ : ContDiff ℝ 2 φ) (z : Z) :
    (⟪φ z, (superOp θ E V).apply ((superOp θ E V).apply φ) z⟫_ℂ).re +
      (⟪φ z, rotOp θ A B φ z⟫_ℂ).re + 1 / 2 * (⟪φ z, Δ φ z⟫_ℂ).re =
    1 / 2 * (‖V z‖ ^ 2 * ‖φ z‖ ^ 2) +
      (⟪φ z, -(Complex.I • fderiv ℝ φ z (adjoint E (V z) + A z))⟫_ℂ).re +
      1 / 2 * (⟪φ z, cliffordBilin θ (V ∘L adjoint E - E ∘L adjoint V + B) (φ z)⟫_ℂ).im := by
  have hR (r : ℝ) (x : S) : r • x = (r : ℂ) • x := (Complex.coe_smul r x).symm
  have h1 : V ∘L adjoint E - adjoint (V ∘L adjoint E) = V ∘L adjoint E - E ∘L adjoint V := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have h2 : (⟪φ z, φ z⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) _
  have h3 : (⟪φ z, φ z⟫_ℂ).re = ‖φ z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h4 : (1 : S →L[ℂ] S) (φ z) = φ z := rfl
  rw [superOp_apply_apply E hθ hE hφ V.differentiableAt, V.fderiv, hθ.cliffordBilin_eq_skew, h1,
    rotOp, map_add, map_add]
  simp only [hR, h4, _root_.add_apply, _root_.smul_apply, inner_add_right, inner_sub_right,
    inner_neg_right, inner_smul_right, smul_add, Complex.add_re, Complex.sub_re,
    Complex.neg_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, h2, h3]
  ring

variable [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [μ.IsAddHaarMeasure] [CompleteSpace S]

/-- **The bound** `R + D² ≥ ½ tr Q - ¼ tr P` for the supercharge `D = θ(E p + V z)` with a linear
`V` and the rotation `R = rotOp θ A B`, on test functions. -/
theorem trace_sub_trace_mul_integral_norm_sq_le (hθ : IsCliffordRep θ) (hE : ∀ v, ‖E v‖ = ‖v‖)
    {V : Z →L[ℝ] Θ} {Q K : Z →L[ℝ] Z} {P : Θ →L[ℝ] Θ} (hK : adjoint K = -K)
    (hK1 : ∀ z, ‖K z‖ ≤ ‖z‖) (hQ : ∀ z, ‖Q z‖ ≤ ‖V z‖)
    (hA : ∀ z, adjoint E (V z) + A z = K (Q z)) (hP : adjoint P = P) (h0 : ∀ v, 0 ≤ ⟪P v, v⟫_ℝ)
    (hB : ∀ v, ‖V (adjoint E v) - E (adjoint V v) + B v‖ ≤ ‖P v‖) {φ : Z → S}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (LinearMap.trace ℝ Z Q.toLinearMap / 2 - LinearMap.trace ℝ Θ P.toLinearMap / 4) *
        ∫ z, ‖φ z‖ ^ 2 ∂μ ≤
      (∫ z, ⟪φ z, rotOp θ A B φ z⟫_ℂ ∂μ).re + ∫ z, ‖(superOp θ E V).apply φ z‖ ^ 2 ∂μ := by
  set b := stdOrthonormalBasis ℝ Z
  have h1 := trace_mul_integral_norm_sq_le_add_rotation (μ := μ) b Q hK hK1 hφ hc
  have h2 := integral_norm_sq_superOp_apply E μ hθ V.contDiff hφ hc
  have h3 := FirstOrder.integral_sum_norm_sq_fderiv (𝕜 := ℂ) (b := b) (μ := μ) hφ hc
  have hD : ContDiff ℝ ∞ ((superOp θ E V).apply ((superOp θ E V).apply φ)) :=
    contDiff_superOp_apply E V.contDiff (contDiff_superOp_apply E V.contDiff hφ)
  have hφ' (A : Z →L[ℝ] Z) : Continuous fun z => fderiv ℝ φ z (A z) :=
    (hφ.continuous_fderiv (by simp)).clm_apply A.continuous
  have hint {f : Z → S} (hf : Continuous f) : Integrable (fun z => ⟪φ z, f z⟫_ℂ) μ :=
    (hφ.continuous.inner hf).integrable_of_hasCompactSupport
      (hc.mono fun z hz h => hz (by simp [h]))
  have i1 : Integrable (fun z => ⟪φ z, rotOp θ A B φ z⟫_ℂ) μ := by
    refine hint ?_
    have := hφ' A
    have := hφ.continuous
    change Continuous fun z => -(Complex.I • (fderiv ℝ φ z (A z) + (1 / 2 : ℝ) •
      cliffordBilin θ B (φ z)))
    fun_prop
  have i2 := hint hD.continuous
  have i3 : Integrable (fun z => ⟪φ z, Δ φ z⟫_ℂ) μ := by
    refine hint ?_
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis φ b]
    have h : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    exact continuous_finsetSum _ fun i _ => h.continuous_iteratedFDeriv'.eval_const _
  have i4 : Integrable (fun z => ‖φ z‖ ^ 2) μ :=
    (hφ.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hc.mono fun z hz h => hz (by simp [h]))
  have i5 : Integrable (fun z => ∑ i, ‖fderiv ℝ φ z (b i)‖ ^ 2) μ :=
    hc.integrable_of_fderiv (by
      have h (i) : Continuous fun z => fderiv ℝ φ z (b i) :=
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      fun_prop) fun z _ h => by simp [h]
  have i6 : Integrable (fun z => ‖Q z‖ ^ 2 * ‖φ z‖ ^ 2 +
      2 * (⟪φ z, -(Complex.I • fderiv ℝ φ z (K (Q z)))⟫_ℂ).re) μ := by
    have h4 : Integrable (fun z => ‖Q z‖ ^ 2 * ‖φ z‖ ^ 2) μ := by
      have := hφ.continuous
      have h5 : Continuous fun z => ‖Q z‖ ^ 2 * ‖φ z‖ ^ 2 := by fun_prop
      exact h5.integrable_of_hasCompactSupport (hc.mono fun z hz h => hz (by simp [h]))
    exact h4.fun_add ((hint ((hφ' (K ∘L Q)).const_smul Complex.I).neg).re.const_mul 2)
  -- the inequality at one point
  have h4 (z : Z) : 1 / 2 * (‖Q z‖ ^ 2 * ‖φ z‖ ^ 2 +
      2 * (⟪φ z, -(Complex.I • fderiv ℝ φ z (K (Q z)))⟫_ℂ).re) -
        LinearMap.trace ℝ Θ P.toLinearMap / 4 * ‖φ z‖ ^ 2 ≤
      (⟪φ z, (superOp θ E V).apply ((superOp θ E V).apply φ) z⟫_ℂ).re +
        (⟪φ z, rotOp θ A B φ z⟫_ℂ).re + 1 / 2 * (⟪φ z, Δ φ z⟫_ℂ).re := by
    rw [re_inner_square_add_rotOp hθ hE V (hφ.of_le (by simp)), hA]
    have h5 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (φ z)
      (cliffordBilin θ (V ∘L adjoint E - E ∘L adjoint V + B) (φ z))))).1
    have h6 := mul_le_mul_of_nonneg_left (hθ.norm_cliffordBilin_apply_le_trace hP h0
      (B := V ∘L adjoint E - E ∘L adjoint V + B) hB (φ z)) (norm_nonneg (φ z))
    have h7 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hQ z) 2)
      (sq_nonneg ‖φ z‖)
    linarith
  have h5 := integral_mono ((i6.const_mul (1 / 2)).sub (i4.const_mul
    (LinearMap.trace ℝ Θ P.toLinearMap / 4))) ((i2.re.fun_add i1.re).fun_add
      (i3.re.const_mul (1 / 2))) h4
  rw [integral_sub' (i6.const_mul (1 / 2)) (i4.const_mul _), integral_const_mul,
    integral_const_mul] at h5
  have h6 : ∫ z, ‖(superOp θ E V).apply φ z‖ ^ 2 ∂μ =
      ∫ z, (⟪φ z, (superOp θ E V).apply ((superOp θ E V).apply φ) z⟫_ℂ).re ∂μ := by
    rw [← Complex.ofReal_re (∫ z, ‖(superOp θ E V).apply φ z‖ ^ 2 ∂μ), h2]
    exact (integral_re (𝕜 := ℂ) i2).symm
  have h7 : ∫ z, ∑ i, ‖fderiv ℝ φ z (b i)‖ ^ 2 ∂μ = -∫ z, (⟪φ z, Δ φ z⟫_ℂ).re ∂μ := by
    have h8 := congrArg Complex.re h3
    rw [Complex.neg_re] at h8
    refine h8.trans (congrArg Neg.neg ?_)
    exact (integral_re (𝕜 := ℂ) i3).symm
  have h8 : (∫ z, ⟪φ z, rotOp θ A B φ z⟫_ℂ ∂μ).re = ∫ z, (⟪φ z, rotOp θ A B φ z⟫_ℂ).re ∂μ :=
    (integral_re (𝕜 := ℂ) i1).symm
  have h9 : ∫ z, (∑ i, ‖fderiv ℝ φ z (b i)‖ ^ 2 + ‖Q z‖ ^ 2 * ‖φ z‖ ^ 2 +
      2 * (⟪φ z, -(Complex.I • fderiv ℝ φ z (K (Q z)))⟫_ℂ).re) ∂μ =
      ∫ z, ∑ i, ‖fderiv ℝ φ z (b i)‖ ^ 2 ∂μ + ∫ z, (‖Q z‖ ^ 2 * ‖φ z‖ ^ 2 +
        2 * (⟪φ z, -(Complex.I • fderiv ℝ φ z (K (Q z)))⟫_ℂ).re) ∂μ := by
    rw [← integral_add i5 i6]
    exact integral_congr_ae (.of_forall fun z => add_assoc _ _ _)
  have h10 : ∫ z, ((⟪φ z, (superOp θ E V).apply ((superOp θ E V).apply φ) z⟫_ℂ).re +
      (⟪φ z, rotOp θ A B φ z⟫_ℂ).re + 1 / 2 * (⟪φ z, Δ φ z⟫_ℂ).re) ∂μ =
      ∫ z, (⟪φ z, (superOp θ E V).apply ((superOp θ E V).apply φ) z⟫_ℂ).re ∂μ +
        ∫ z, (⟪φ z, rotOp θ A B φ z⟫_ℂ).re ∂μ + 1 / 2 * ∫ z, (⟪φ z, Δ φ z⟫_ℂ).re ∂μ := by
    have j1 : Integrable (fun z => (⟪φ z, (superOp θ E V).apply
      ((superOp θ E V).apply φ) z⟫_ℂ).re) μ := i2.re
    have j2 : Integrable (fun z => (⟪φ z, rotOp θ A B φ z⟫_ℂ).re) μ := i1.re
    have j3 : Integrable (fun z => 1 / 2 * (⟪φ z, Δ φ z⟫_ℂ).re) μ := i3.re.const_mul (1 / 2)
    rw [← integral_const_mul, ← integral_add j1 j2, ← integral_add (j1.fun_add j2) j3]
  rw [h9, h7] at h1
  replace h5 := h5.trans_eq h10
  rw [h6, h8]
  linarith

/-! ### Zero vectors -/

omit [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] [CompleteSpace S] in
/-- The generator depends linearly on the pair of the two maps. -/
theorem rotOp_smul_smul (c : ℝ) (φ : Z → S) (z : Z) :
    rotOp θ (c • A) (c • B) φ z = c • rotOp θ A B φ z := by
  simp only [rotOp, _root_.smul_apply, map_smul]
  module

omit [CompleteSpace S] in
/-- **The charge of a zero vector.** If `c ‖φ‖² ≤ ⟪φ, R φ⟫ + k ‖D φ‖²` holds for all test functions,
with `D = θ(E p + V)` and `R = rotOp θ A B` for a skew `A`, then every smooth square-integrable
`ψ ≠ 0` with `D ψ = 0` and `R ψ = s ψ` has `c ≤ s`. -/
theorem le_charge_of_superOp_eq_zero (hθ : IsCliffordRep θ) (hA : adjoint A = -A) {V : Z → Θ}
    {c k s : ℝ} (h : ∀ φ : Z → S, ContDiff ℝ ∞ φ → HasCompactSupport φ → c * ∫ z, ‖φ z‖ ^ 2 ∂μ ≤
      (∫ z, ⟪φ z, rotOp θ A B φ z⟫_ℂ ∂μ).re + k * ∫ z, ‖(superOp θ E V).apply φ z‖ ^ 2 ∂μ)
    {ψ : Z → S} (hψ : ContDiff ℝ ∞ ψ) (hL : MemLp ψ 2 μ) (h0 : ψ ≠ 0)
    (hD : ∀ z, (superOp θ E V).apply ψ z = 0) (hs : ∀ z, rotOp θ A B ψ z = s • ψ z) : c ≤ s := by
  obtain ⟨χ, C, hχ, hχc, hχ1, hχe, -, hχd, hχA⟩ := exists_radial_cutoff_seq Z
  have hd (n : ℕ) (z : Z) : DifferentiableAt ℝ (χ n) z := (hχ n).differentiable (by simp) z
  have hd' (z : Z) : DifferentiableAt ℝ ψ z := hψ.differentiable (by simp) z
  have i0 : Integrable (fun z => ‖ψ z‖ ^ 2) μ := hL.integrable_norm_pow two_ne_zero
  have h1 (n : ℕ) (z : Z) : ‖χ n z • ψ z‖ ^ 2 ≤ ‖ψ z‖ ^ 2 := by
    have h2 := hχ1 n z
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h2.1 h2.2)
  have h2 : Tendsto (fun n => ∫ z, ‖χ n z • ψ z‖ ^ 2 ∂μ) atTop (𝓝 (∫ z, ‖ψ z‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖ψ z‖ ^ 2)
      (fun n => (((hχ n).continuous.smul hψ.continuous).norm.pow 2).aestronglyMeasurable) i0
      (fun n => .of_forall fun z => ?_) (.of_forall fun z => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h1 n z
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
      rw [hχe n z ((Nat.le_ceil _).trans ((Nat.cast_le.2 hn).trans (by linarith))), one_smul]
  -- the operator applied to the cut-off function
  have h3 (n : ℕ) (z : Z) : ‖(superOp θ E V).apply (fun y => χ n y • ψ y) z‖ ^ 2 ≤
      (‖E‖ * (C / (n + 1))) ^ 2 * ‖ψ z‖ ^ 2 := by
    rw [superOp_apply_fun_smul E (hd n z) (hd' z), hD, smul_zero, zero_sub, norm_neg, norm_smul,
      Complex.norm_I, one_mul, hθ.norm_apply_sq]
    have h4 : ‖gradient (χ n) z‖ ≤ C / (n + 1) := by
      rw [gradient, LinearIsometryEquiv.norm_map]
      exact hχd n z
    have h5 : ‖E (gradient (χ n) z)‖ ≤ ‖E‖ * (C / (n + 1)) :=
      (E.le_opNorm _).trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg ‖ψ z‖)
    nlinarith [mul_nonneg (sq_nonneg ‖E (gradient (χ n) z)‖) (sq_nonneg ‖ψ z‖)]
  have h4 (n : ℕ) : (c - s) * ∫ z, ‖χ n z • ψ z‖ ^ 2 ∂μ ≤
      |k| * ((‖E‖ * (C / (n + 1))) ^ 2 * ∫ z, ‖ψ z‖ ^ 2 ∂μ) := by
    have h5 : c * ∫ z, ‖χ n z • ψ z‖ ^ 2 ∂μ ≤
        (∫ z, ⟪χ n z • ψ z, rotOp θ A B (fun y => χ n y • ψ y) z⟫_ℂ ∂μ).re +
          k * ∫ z, ‖(superOp θ E V).apply (fun y => χ n y • ψ y) z‖ ^ 2 ∂μ :=
      h _ ((hχ n).smul hψ) ((hχc n).smul_right (f' := ψ))
    have h6 : (∫ z, ⟪χ n z • ψ z, rotOp θ A B (fun y => χ n y • ψ y) z⟫_ℂ ∂μ).re =
        s * ∫ z, ‖χ n z • ψ z‖ ^ 2 ∂μ := by
      have h7 (z : Z) : ⟪χ n z • ψ z, rotOp θ A B (fun y => χ n y • ψ y) z⟫_ℂ =
          ((s * ‖χ n z • ψ z‖ ^ 2 : ℝ) : ℂ) := by
        rw [rotOp_fun_smul (hd n z) (hd' z) (hχA n z A hA), hs, smul_comm, ← Complex.coe_smul s,
          inner_smul_right, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      simp only [h7]
      rw [integral_complex_ofReal, Complex.ofReal_re, integral_const_mul]
    have h7 : k * ∫ z, ‖(superOp θ E V).apply (fun y => χ n y • ψ y) z‖ ^ 2 ∂μ ≤
        |k| * ((‖E‖ * (C / (n + 1))) ^ 2 * ∫ z, ‖ψ z‖ ^ 2 ∂μ) := by
      refine mul_le_mul (le_abs_self k) ?_ (integral_nonneg fun z => sq_nonneg _) (abs_nonneg k)
      rw [← integral_const_mul]
      exact integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) (i0.const_mul _)
        (.of_forall (h3 n))
    rw [sub_mul]
    linarith [h5.trans (add_le_add h6.le h7)]
  have h5 : Tendsto (fun n : ℕ => |k| * ((‖E‖ * (C / ((n : ℝ) + 1))) ^ 2 * ∫ z, ‖ψ z‖ ^ 2 ∂μ)) atTop
      (𝓝 0) := by
    have h6 : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (((h6.const_mul ‖E‖).pow 2).mul_const (∫ z, ‖ψ z‖ ^ 2 ∂μ)).const_mul |k|
  have h6 := le_of_tendsto_of_tendsto' (h2.const_mul (c - s)) h5 h4
  have h7 : 0 < ∫ z, ‖ψ z‖ ^ 2 ∂μ := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    exact integral_pos_of_integrable_nonneg_ne_zero (hψ.continuous.norm.pow 2) i0
      (fun z => sq_nonneg _) (x := x) (by simpa using hx)
  nlinarith

/-! ### Gaussian functions -/

section gaussian

open CliffordModel

omit [FiniteDimensional ℝ Θ] [MeasurableSpace Z] [BorelSpace Z] [CompleteSpace S]

/-- The derivative of `exp (-‖A z‖² / 2) η`. -/
private theorem fderiv_gaussian_smul (A : Z →L[ℝ] Z) (η : S) (z v : Z) :
    fderiv ℝ (fun z => gaussian (A z) • η) z v =
      -(⟪adjoint A (A z), v⟫_ℝ • gaussian (A z) • η) := by
  have h1 : HasFDerivAt (fun z => gaussian (A z)) (fderiv ℝ gaussian (A z) ∘L A) z :=
    (contDiff_gaussian.differentiable (by simp) (A z)).hasFDerivAt.comp z A.hasFDerivAt
  rw [(h1.smul_const η).fderiv, ContinuousLinearMap.adjoint_inner_left]
  change fderiv ℝ gaussian (A z) (A v) • η = _
  rw [fderiv_gaussian_apply, neg_smul, mul_smul]

/-- The function `exp (-‖A z‖² / 2) η` is a zero vector of `θ(E p + V z)`, if
`θ(V z) η = -i θ(E Aᵗ A z) η` for all `z`. -/
theorem superOp_gaussian_smul {V : Z → Θ} (A : Z →L[ℝ] Z) {η : S}
    (hη : ∀ z, θ (V z) η = -(Complex.I • θ (E (adjoint A (A z))) η)) (z : Z) :
    (superOp θ E V).apply (fun z => gaussian (A z) • η) z = 0 := by
  set b := stdOrthonormalBasis ℝ Z
  have h3 : ∑ j, θ (E (b j)) (⟪adjoint A (A z), b j⟫_ℝ • gaussian (A z) • η) =
      gaussian (A z) • θ (E (adjoint A (A z))) η := by
    have h4 : θ (E (adjoint A (A z))) η =
        ∑ j, ⟪adjoint A (A z), b j⟫_ℝ • θ (E (b j)) η := by
      conv_lhs => rw [← b.sum_repr (adjoint A (A z)), map_sum, map_sum, _root_.sum_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, b.repr_apply_apply, real_inner_comm, _root_.smul_apply]
    rw [h4, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower, smul_comm]
  rw [superOp_apply _ _ _ b]
  simp only [fderiv_gaussian_smul, map_neg, sum_neg_distrib, h3, smul_neg, neg_neg]
  rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul, hη, smul_neg, smul_comm, add_neg_cancel]

/-- The generator of a rotation that preserves `‖A z‖` acts on `exp (-‖A z‖² / 2) η` through the
bilinear of the fermions. -/
theorem rotOp_gaussian_smul [FiniteDimensional ℝ Θ] {A K : Z →L[ℝ] Z} {B : Θ →L[ℝ] Θ}
    (hK : ∀ z, ⟪A z, A (K z)⟫_ℝ = 0) (η : S) (z : Z) :
    rotOp θ K B (fun z => gaussian (A z) • η) z =
      gaussian (A z) • -((Complex.I / 2) • cliffordBilin θ B η) := by
  rw [rotOp, fderiv_gaussian_smul, ContinuousLinearMap.adjoint_inner_left, hK, zero_smul, neg_zero,
    zero_add, ContinuousLinearMap.map_smul_of_tower]
  module

omit [FiniteDimensional ℝ Z] in
theorem contDiff_gaussian_comp_smul (A : Z →L[ℝ] Z) (η : S) :
    ContDiff ℝ ∞ fun z => gaussian (A z) • η :=
  (contDiff_gaussian.comp A.contDiff).smul contDiff_const

theorem memLp_gaussian_comp_smul [MeasurableSpace Z] [BorelSpace Z] {A : Z →L[ℝ] Z}
    (hA : ∀ z, ‖z‖ ≤ ‖A z‖) (η : S) : MemLp (fun z => gaussian (A z) • η) 2 volume := by
  refine (memLp_gaussian_smul η).mono
    (contDiff_gaussian_comp_smul A η).continuous.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (gaussian_pos _).le,
    Real.norm_of_nonneg (gaussian_pos _).le]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have h := pow_le_pow_left₀ (norm_nonneg _) (hA z) 2
  linarith

end gaussian

/-! ### Examples -/

/-- The supersymmetric oscillator `D = θ(E p) + θ(V z)` with two isometries `E`, `V` with orthogonal
ranges: the fermion number `R` satisfies `R + D² ≥ ½ dim Z`. In the sum the bilinears cancel. -/
example (hθ : IsCliffordRep θ) {E V : Z →L[ℝ] Θ} (hE : ∀ v, ‖E v‖ = ‖v‖) (hV : ∀ v, ‖V v‖ = ‖v‖)
    (h : ∀ z, adjoint E (V z) = 0) {φ : Z → S} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (Module.finrank ℝ Z / 2 : ℝ) * ∫ z, ‖φ z‖ ^ 2 ∂μ ≤
      (∫ z, ⟪φ z, rotOp θ 0 (E ∘L adjoint V - V ∘L adjoint E) φ z⟫_ℂ ∂μ).re +
        ∫ z, ‖(superOp θ E V).apply φ z‖ ^ 2 ∂μ := by
  have h1 := trace_sub_trace_mul_integral_norm_sq_le (μ := μ) (A := 0)
    (B := E ∘L adjoint V - V ∘L adjoint E) (Q := ContinuousLinearMap.id ℝ Z) (K := 0) (P := 0)
    hθ hE (V := V) (by simp) (by simp) (fun z => (hV z).ge) (fun z => by simp [h]) (by simp)
    (by simp) (fun v => by simp) hφ hc
  simpa using h1

/-- In particular a zero vector with the fermion number `s` has `½ dim Z ≤ s`. -/
example (hθ : IsCliffordRep θ) {E V : Z →L[ℝ] Θ} (hE : ∀ v, ‖E v‖ = ‖v‖) (hV : ∀ v, ‖V v‖ = ‖v‖)
    (h : ∀ z, adjoint E (V z) = 0) {ψ : Z → S} (hψ : ContDiff ℝ ∞ ψ) (hL : MemLp ψ 2 μ)
    (h0 : ψ ≠ 0) (hD : ∀ z, (superOp θ E V).apply ψ z = 0) {s : ℝ}
    (hs : ∀ z, rotOp θ 0 (E ∘L adjoint V - V ∘L adjoint E) ψ z = s • ψ z) :
    (Module.finrank ℝ Z / 2 : ℝ) ≤ s := by
  refine le_charge_of_superOp_eq_zero (k := 1) hθ (by simp) (fun φ hφ hc => ?_) hψ hL h0 hD hs
  have h1 := trace_sub_trace_mul_integral_norm_sq_le (μ := μ) (A := 0)
    (B := E ∘L adjoint V - V ∘L adjoint E) (Q := ContinuousLinearMap.id ℝ Z) (K := 0) (P := 0)
    hθ hE (V := V) (by simp) (by simp) (fun z => (hV z).ge) (fun z => by simp [h]) (by simp)
    (by simp) (fun v => by simp) hφ hc
  simpa using h1
