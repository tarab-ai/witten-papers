/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.OscillatorBound

/-!
# The ground state energy of an oscillator as a trace

Let `Z` be a Euclidean space, `Q` a linear map of `Z`, and `K` a skew map with `‖K z‖ ≤ ‖z‖`. Then
on test functions

`-Δ + ‖Q z‖² - 2 i ∂_{K Q z} ≥ tr Q`.

For `K = 0` and a symmetric `Q ≥ 0` this is the ground state energy of the harmonic oscillator. The
bound needs no eigenvectors, no symmetry and no sign of `Q`. If `K` commutes with `Q`, the last term
is the generator of the rotation `K Q`; for a plane, `Q = κ` and `K = ± κ⁻¹ J` with the rotation `J`
by a right angle, it is the angular momentum. The proof completes squares: with the linear map
`G_z v = ∂_v φ + ⟪Q z, v⟫ φ` the difference of the two sides is the integral of
`∑ i, (‖G_z (b i)‖² - Re ⟪G_z (b i), i G_z (K (b i))⟫) ≥ 0`.

## Main statements

* `sum_norm_sq_comp_le`: `∑ i, ‖G (K (b i))‖² ≤ ∑ i, ‖G (b i)‖²` for a contraction `K`.
* `trace_mul_integral_norm_sq_le_add_rotation`: the bound with the rotation.
* `trace_mul_integral_norm_sq_le`: the bound for `K = 0`.
-/

open Finset InnerProductSpace MeasureTheory
open scoped ContDiff
open ContinuousLinearMap (adjoint)

variable {Z F : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {ι : Type*} [Fintype ι]

/-! ### The Hilbert-Schmidt norm and contractions -/

/-- `∑ i, ‖G (K (b i))‖² ≤ ∑ i, ‖G (b i)‖²` for a map `K` whose adjoint does not increase norms. -/
theorem sum_norm_sq_comp_le [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis ι ℝ Z) (G : Z →L[ℝ] F) {K : Z →L[ℝ] Z}
    (hK : ∀ z, ‖adjoint K z‖ ≤ ‖z‖) : ∑ i, ‖G (K (b i))‖ ^ 2 ≤ ∑ i, ‖G (b i)‖ ^ 2 := by
  let W := LinearMap.range G.toLinearMap
  let G' : Z →L[ℝ] W := LinearMap.toContinuousLinearMap G.toLinearMap.rangeRestrict
  let f := stdOrthonormalBasis ℝ W
  have h1 (K : Z →L[ℝ] Z) : ∑ i, ‖G (K (b i))‖ ^ 2 = ∑ a, ‖adjoint K (adjoint G' (f a))‖ ^ 2 := by
    have h2 (i : ι) : ‖G (K (b i))‖ ^ 2 = ∑ a, ⟪b i, adjoint K (adjoint G' (f a))⟫_ℝ ^ 2 := by
      have h3 : ‖G (K (b i))‖ = ‖G' (K (b i))‖ := rfl
      rw [h3, ← f.sum_sq_norm_inner_right]
      refine sum_congr rfl fun a _ => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
        real_inner_comm, Real.norm_eq_abs, sq_abs]
    simp only [h2]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← b.sum_sq_norm_inner_right]
    exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have h4 := h1 (ContinuousLinearMap.id ℝ Z)
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id] at h4
  rw [h1, h4]
  exact sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hK _) 2

/-! ### The bound -/

section bound

variable [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `Re ⟪w, -i v⟫ = Im ⟪w, v⟫` -/
private theorem re_inner_neg_I_smul (w v : F) :
    (⟪w, -(Complex.I • v)⟫_ℂ).re = (⟪w, v⟫_ℂ).im := by
  simp [inner_neg_right, inner_smul_right]

/-- `∑ i j, K i j ∫ Im ⟪∂ᵢ φ, ∂ⱼ φ⟫ = 0`, in the form `∑ i, ∫ Im ⟪∂ᵢ φ, ∂_{K b i} φ⟫ = 0`. -/
private theorem integral_im_inner_fderiv_eq_zero [CompleteSpace F] (u v : Z) {φ : Z → F}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ z, (⟪fderiv ℝ φ z u, fderiv ℝ φ z v⟫_ℂ).im ∂μ = 0 := by
  have h := FirstOrder.integral_inner_fderiv_comm (𝕜 := ℂ) (μ := μ) (ContinuousLinearMap.id ℂ F)
    (ContinuousLinearMap.id ℂ F) hφ hc u v
  have h1 (u : Z) : Continuous fun z => fderiv ℝ φ z u :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h3 (u v : Z) : ∫ z, (⟪fderiv ℝ φ z u, fderiv ℝ φ z v⟫_ℂ).im ∂μ =
      (∫ z, ⟪fderiv ℝ φ z u, fderiv ℝ φ z v⟫_ℂ ∂μ).im :=
    integral_im (𝕜 := ℂ) (hc.integrable_of_fderiv ((h1 u).inner (h1 v)) fun z _ h' => by simp [h'])
  have h4 : ∫ z, (⟪fderiv ℝ φ z v, fderiv ℝ φ z u⟫_ℂ).im ∂μ =
      -∫ z, (⟪fderiv ℝ φ z u, fderiv ℝ φ z v⟫_ℂ).im ∂μ := by
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun z => inner_im_symm (𝕜 := ℂ) _ _)
  have h5 := congrArg Complex.im h
  simp only [ContinuousLinearMap.id_apply] at h5
  rw [← h3, ← h3, h4] at h5
  linarith

omit [MeasurableSpace Z] [BorelSpace Z] in
/-- The terms of the completed square at one point. -/
private theorem sum_square_expand (b : OrthonormalBasis ι ℝ Z) (D : Z →L[ℝ] F) {K : Z →L[ℝ] Z}
    (hK : adjoint K = -K) (q : Z) (w : F) :
    ∑ i, (‖D (b i) + ⟪q, b i⟫_ℝ • w‖ ^ 2 +
      (⟪D (b i) + ⟪q, b i⟫_ℝ • w, D (K (b i)) + ⟪q, K (b i)⟫_ℝ • w⟫_ℂ).im) =
    ∑ i, ‖D (b i)‖ ^ 2 + ‖q‖ ^ 2 * ‖w‖ ^ 2 + 2 * (⟪w, D q⟫_ℂ).re + 2 * (⟪w, D (K q)⟫_ℂ).im +
      ∑ i, (⟪D (b i), D (K (b i))⟫_ℂ).im := by
  have hR (r : ℝ) (x : F) : r • x = (r : ℂ) • x := (Complex.coe_smul r x).symm
  have hq (v : Z) : D v = ∑ i, ⟪v, b i⟫_ℝ • D (b i) := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, b.repr_apply_apply, real_inner_comm]
  have hK' (v v' : Z) : ⟪v, K v'⟫_ℝ = -⟪K v, v'⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hK, neg_apply, inner_neg_left]
  have h1 (i : ι) : ‖D (b i) + ⟪q, b i⟫_ℝ • w‖ ^ 2 =
      ‖D (b i)‖ ^ 2 + 2 * (⟪w, ⟪q, b i⟫_ℝ • D (b i)⟫_ℂ).re + ⟪q, b i⟫_ℝ ^ 2 * ‖w‖ ^ 2 := by
    have h := norm_add_sq (𝕜 := ℂ) (D (b i)) (⟪q, b i⟫_ℝ • w)
    have h' : (⟪D (b i), w⟫_ℂ).re = (⟪w, D (b i)⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
    rw [h, hR, hR, norm_smul, inner_smul_right, inner_smul_right, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, h']
  have h2 (i : ι) : (⟪D (b i) + ⟪q, b i⟫_ℝ • w, D (K (b i)) + ⟪q, K (b i)⟫_ℝ • w⟫_ℂ).im =
      (⟪D (b i), D (K (b i))⟫_ℂ).im + (⟪w, ⟪K q, b i⟫_ℝ • D (b i)⟫_ℂ).im +
        (⟪w, D (⟪q, b i⟫_ℝ • K (b i))⟫_ℂ).im := by
    have h3 : (⟪D (b i), w⟫_ℂ).im = -(⟪w, D (b i)⟫_ℂ).im := inner_im_symm (𝕜 := ℂ) _ _
    have h4 : (⟪w, w⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) w
    rw [hK', map_smul]
    simp only [hR, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.add_im, Complex.im_ofReal_mul, h3, h4]
    ring
  have h5 : ∑ i, ⟪q, b i⟫_ℝ ^ 2 = ‖q‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_left]
    exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have h6 : ∑ i, D (⟪q, b i⟫_ℝ • K (b i)) = D (K q) := by
    rw [← map_sum]
    congr 1
    conv_rhs => rw [← b.sum_repr q, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, b.repr_apply_apply, real_inner_comm]
  simp only [h1, h2, sum_add_distrib, ← mul_sum, ← sum_mul, h5, ← Complex.re_sum, ← Complex.im_sum,
    ← inner_sum, ← hq, h6]
  ring

/-- **The ground state energy of an oscillator with a rotation.** Let `Q` be a linear map of `Z` and
`K` a skew map with `‖K z‖ ≤ ‖z‖`. Then
`tr Q ∫ ‖φ‖² ≤ ∫ (‖∇φ‖² + ‖Q z‖² ‖φ‖² + 2 Re ⟪φ, -i ∂_{K Q z} φ⟫)` for test functions `φ`. -/
theorem trace_mul_integral_norm_sq_le_add_rotation [CompleteSpace F] (b : OrthonormalBasis ι ℝ Z)
    (Q : Z →L[ℝ] Z) {K : Z →L[ℝ] Z} (hK : adjoint K = -K) (hK1 : ∀ z, ‖K z‖ ≤ ‖z‖) {φ : Z → F}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    LinearMap.trace ℝ Z Q.toLinearMap * ∫ z, ‖φ z‖ ^ 2 ∂μ ≤
      ∫ z, (∑ i, ‖fderiv ℝ φ z (b i)‖ ^ 2 + ‖Q z‖ ^ 2 * ‖φ z‖ ^ 2 +
        2 * (⟪φ z, -(Complex.I • fderiv ℝ φ z (K (Q z)))⟫_ℂ).re) ∂μ := by
  have h0 := hφ.continuous
  have h1 (A : Z →L[ℝ] Z) : Continuous fun z => fderiv ℝ φ z (A z) :=
    (hφ.continuous_fderiv (by simp)).clm_apply A.continuous
  have h1' (v : Z) : Continuous fun z => fderiv ℝ φ z v :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  let G (z : Z) : Z →L[ℝ] F := fderiv ℝ φ z + (innerSL ℝ (Q z)).smulRight (φ z)
  have hG (z v : Z) : G z v = fderiv ℝ φ z v + ⟪Q z, v⟫_ℝ • φ z := rfl
  -- the completed square is not negative
  have h2 (z : Z) : 0 ≤ ∑ i, (‖G z (b i)‖ ^ 2 + (⟪G z (b i), G z (K (b i))⟫_ℂ).im) := by
    let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
    have h3 := sum_norm_sq_comp_le b (G z) (K := K) fun z => by
      rw [hK, neg_apply, norm_neg]
      exact hK1 z
    have h4 (i : ι) : -((‖G z (b i)‖ ^ 2 + ‖G z (K (b i))‖ ^ 2) / 2) ≤
        (⟪G z (b i), G z (K (b i))⟫_ℂ).im := by
      have h5 := (abs_le.1 ((Complex.abs_im_le_norm _).trans
        (norm_inner_le_norm (𝕜 := ℂ) (G z (b i)) (G z (K (b i)))))).1
      nlinarith [sq_nonneg (‖G z (b i)‖ - ‖G z (K (b i))‖)]
    have h6 := sum_le_sum fun i (_ : i ∈ univ) => h4 i
    rw [sum_neg_distrib, ← sum_div, sum_add_distrib] at h6
    rw [sum_add_distrib]
    linarith
  -- the divergence of `Q z`
  have h7 : 2 * ∫ z, (⟪φ z, fderiv ℝ φ z (Q z)⟫_ℂ).re ∂μ =
      -(LinearMap.trace ℝ Z Q.toLinearMap * ∫ z, ‖φ z‖ ^ 2 ∂μ) := by
    let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
    have hf : ContDiff ℝ 1 fun z => ‖φ z‖ ^ 2 := (hφ.of_le (by simp)).norm_sq ℝ
    have hfc : HasCompactSupport fun z => ‖φ z‖ ^ 2 :=
      hc.comp_left (g := fun x => ‖x‖ ^ 2) (by simp)
    rw [← smul_eq_mul (LinearMap.trace ℝ Z Q.toLinearMap),
      ← integral_fderiv_clm_apply (μ := μ) Q hf hfc, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have h8 := ((hφ.differentiable (by simp) z).hasFDerivAt.norm_sq).fderiv
    simp only [h8]
    simp
    rfl
  have h9 (z : Z) := sum_square_expand b (fderiv ℝ φ z) hK (Q z) (φ z)
  simp only [← hG] at h9
  have i1 (A : Z →L[ℝ] Z) : Integrable (fun z => ⟪φ z, fderiv ℝ φ z (A z)⟫_ℂ) μ :=
    hc.integrable_of_fderiv (h0.inner (h1 A)) fun z h _ => by simp [h]
  have i2 (i : ι) : Integrable (fun z => (⟪fderiv ℝ φ z (b i), fderiv ℝ φ z (K (b i))⟫_ℂ).im) μ :=
    hc.integrable_of_fderiv (Complex.continuous_im.comp ((h1' _).inner (h1' _)))
      fun z _ h' => by simp [h']
  have i3 : Integrable (fun z => ∑ i, ‖fderiv ℝ φ z (b i)‖ ^ 2 + ‖Q z‖ ^ 2 * ‖φ z‖ ^ 2 +
      2 * (⟪φ z, -(Complex.I • fderiv ℝ φ z (K (Q z)))⟫_ℂ).re) μ := by
    have i4 : Integrable (fun z => ∑ i, ‖fderiv ℝ φ z (b i)‖ ^ 2 + ‖Q z‖ ^ 2 * ‖φ z‖ ^ 2) μ :=
      hc.integrable_of_fderiv (by have := h1'; fun_prop) fun z h h' => by simp [h, h']
    simp only [re_inner_neg_I_smul]
    exact i4.fun_add ((i1 (K ∘L Q)).im.const_mul 2)
  have i5 : Integrable (fun z => 2 * (⟪φ z, fderiv ℝ φ z (Q z)⟫_ℂ).re) μ := (i1 Q).re.const_mul 2
  have h10 : ∫ z, (∑ i, ‖fderiv ℝ φ z (b i)‖ ^ 2 + ‖Q z‖ ^ 2 * ‖φ z‖ ^ 2 +
      2 * (⟪φ z, -(Complex.I • fderiv ℝ φ z (K (Q z)))⟫_ℂ).re) ∂μ =
      ∫ z, ∑ i, (‖G z (b i)‖ ^ 2 + (⟪G z (b i), G z (K (b i))⟫_ℂ).im) ∂μ -
        2 * ∫ z, (⟪φ z, fderiv ℝ φ z (Q z)⟫_ℂ).re ∂μ -
          ∑ i, ∫ z, (⟪fderiv ℝ φ z (b i), fderiv ℝ φ z (K (b i))⟫_ℂ).im ∂μ := by
    have h11 (z : Z) : ∑ i, (‖G z (b i)‖ ^ 2 + (⟪G z (b i), G z (K (b i))⟫_ℂ).im) =
        (∑ i, ‖fderiv ℝ φ z (b i)‖ ^ 2 + ‖Q z‖ ^ 2 * ‖φ z‖ ^ 2 +
          2 * (⟪φ z, -(Complex.I • fderiv ℝ φ z (K (Q z)))⟫_ℂ).re) +
        2 * (⟪φ z, fderiv ℝ φ z (Q z)⟫_ℂ).re +
          ∑ i, (⟪fderiv ℝ φ z (b i), fderiv ℝ φ z (K (b i))⟫_ℂ).im := by
      rw [h9, re_inner_neg_I_smul]
      ring
    simp only [h11]
    rw [integral_add (i3.fun_add i5) (integrable_finsetSum _ fun i _ => i2 i),
      integral_add i3 i5, integral_const_mul, integral_finsetSum _ fun i _ => i2 i]
    ring
  have h12 := integral_nonneg (μ := μ) h2
  rw [h10, sum_eq_zero fun i _ => integral_im_inner_fderiv_eq_zero (μ := μ) _ _ hφ hc]
  linarith

/-- **The ground state energy of an oscillator**: `tr Q ∫ ‖φ‖² ≤ ∫ (‖∇φ‖² + ‖Q z‖² ‖φ‖²)` for a
linear map `Q`. -/
theorem trace_mul_integral_norm_sq_le [CompleteSpace F] (b : OrthonormalBasis ι ℝ Z)
    (Q : Z →L[ℝ] Z) {φ : Z → F} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    LinearMap.trace ℝ Z Q.toLinearMap * ∫ z, ‖φ z‖ ^ 2 ∂μ ≤
      ∫ z, (∑ i, ‖fderiv ℝ φ z (b i)‖ ^ 2 + ‖Q z‖ ^ 2 * ‖φ z‖ ^ 2) ∂μ := by
  simpa using trace_mul_integral_norm_sq_le_add_rotation (μ := μ) b Q (K := 0) (by simp)
    (by simp) hφ hc

end bound

/-! ### Examples -/

/-- The oscillator `-Δ + ‖z‖²` on `ℝⁿ` has at least the energy `n`. -/
example (n : ℕ) {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : n * ∫ z, ‖φ z‖ ^ 2 ≤
      ∫ z, (∑ i, ‖fderiv ℝ φ z (EuclideanSpace.basisFun _ ℝ i)‖ ^ 2 + ‖z‖ ^ 2 * ‖φ z‖ ^ 2) := by
  simpa using trace_mul_integral_norm_sq_le (μ := volume) (EuclideanSpace.basisFun (Fin n) ℝ)
    (ContinuousLinearMap.id ℝ _) hφ hc
