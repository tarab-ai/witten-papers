/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.DiracType
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Lower bounds for harmonic oscillators

Let `Z` be a Euclidean space. The operator `-½ Δ + 2 ‖A z‖²` is a harmonic oscillator; for a
symmetric `A` with the eigenvalues `d i` its frequencies are `2 |d i|`, and its ground state energy
is `∑ i, |d i|`. We prove this lower bound for functions of class `C¹` with compact support and with
values in an inner product space, by completing squares: `½ ‖∂_u φ + 2 |d| ⟪u, z⟫ φ‖² ≥ 0`.

In a plane the angular momentum `L = -i (x ∂_y - y ∂_x)` commutes with the oscillator of frequency
`κ` in both directions, and for `κ ≥ 1` the oscillator with `± L` still has the energy `κ`.

## Main statements

* `integral_fderiv_clm_apply`: `∫ f'(z) (A z) = -(tr A) ∫ f`, the divergence of the vector field
  `A z`.
* `abs_mul_integral_norm_sq_le`: the bound for one direction.
* `sum_norm_mul_integral_norm_sq_le`: the bound `∑ i, ‖A (b i)‖` for a map `A` that maps the
  orthonormal basis `b` to orthogonal vectors.
* `mul_integral_norm_sq_le_add_angular`: the bound with the angular momentum.

The kinetic energy is written as `½ ∫ ∑ i, ‖∂ᵢ φ‖²`; for smooth `φ` it is `-½ ∫ ⟪φ, Δ φ⟫` by
`FirstOrder.integral_sum_norm_sq_fderiv`.
-/

open Finset InnerProductSpace MeasureTheory
open scoped ContDiff

variable {Z F : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [μ.IsAddHaarMeasure]
  {ι : Type*} [Fintype ι]

/-! ### The divergence of a linear vector field -/

section divergence

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The vector field `z ↦ A z` has the divergence `tr A`: `∫ f'(z) (A z) = -(tr A) ∫ f` for `f` of
class `C¹` with compact support. -/
theorem integral_fderiv_clm_apply (A : Z →L[ℝ] Z) {f : Z → F} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∫ z, fderiv ℝ f z (A z) ∂μ = -(LinearMap.trace ℝ Z A.toLinearMap • ∫ z, f z ∂μ) := by
  set b := stdOrthonormalBasis ℝ Z
  have hd (v : Z) : Continuous fun z => fderiv ℝ f z v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc (v : Z) : HasCompactSupport fun z => fderiv ℝ f z v :=
    (hc.fderiv ℝ).comp_left (g := fun T : Z →L[ℝ] F => T v) rfl
  have hg (i) (z : Z) : HasFDerivAt (fun z => ⟪b i, A z⟫_ℝ) (innerSL ℝ (b i) ∘L A) z :=
    (innerSL ℝ (b i) ∘L A).hasFDerivAt
  have hgc (i) : Continuous fun z => ⟪b i, A z⟫_ℝ := (innerSL ℝ (b i) ∘L A).continuous
  have h1 (i) : Integrable (fun z => ⟪b i, A z⟫_ℝ • fderiv ℝ f z (b i)) μ :=
    ((hgc i).smul (hd (b i))).integrable_of_hasCompactSupport (hdc (b i)).smul_left
  have h2 (i) : ∫ z, ⟪b i, A z⟫_ℝ • fderiv ℝ f z (b i) ∂μ = -(⟪b i, A (b i)⟫_ℝ • ∫ z, f z ∂μ) := by
    rw [integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable _ (h1 i)
      (((hgc i).smul hf.continuous).integrable_of_hasCompactSupport hc.smul_left)
      (fun z _ => (hg i z).differentiableAt) (fun z _ => hf.differentiable one_ne_zero z)]
    · rw [← integral_smul]
      simp only [(hg i _).fderiv]
      rfl
    · simp only [(hg i _).fderiv]
      exact (hf.continuous.const_smul _).integrable_of_hasCompactSupport hc.smul_left
  have h3 (z : Z) : fderiv ℝ f z (A z) = ∑ i, ⟪b i, A z⟫_ℝ • fderiv ℝ f z (b i) := by
    conv_lhs => rw [← b.sum_repr (A z), map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, b.repr_apply_apply]
  simp only [h3]
  rw [integral_finsetSum _ fun i _ => h1 i, LinearMap.trace_eq_sum_inner _ b, sum_smul,
    ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => h2 i

omit [FiniteDimensional ℝ Z] [μ.IsAddHaarMeasure] in
/-- A continuous function which vanishes where `φ` and its derivative vanish is integrable, if `φ`
has compact support. -/
theorem HasCompactSupport.integrable_of_fderiv [IsFiniteMeasureOnCompacts μ] {G : Type*}
    [NormedAddCommGroup G] {φ : Z → F} (hc : HasCompactSupport φ) {g : Z → G} (hg : Continuous g)
    (h : ∀ z, φ z = 0 → fderiv ℝ φ z = 0 → g z = 0) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport <| .intro hc.isCompact fun z hz =>
    h z (image_eq_zero_of_notMem_tsupport hz)
      (image_eq_zero_of_notMem_tsupport fun h' => hz (tsupport_fderiv_subset ℝ h'))

end divergence

/-! ### One direction -/

section one

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `2 ∫ ⟪u, z⟫ ⟪φ, ∂_u φ⟫ = -∫ ‖φ‖²` for a unit vector `u`: the commutator of `∂_u` and the
coordinate `⟪u, z⟫` is `1`. -/
theorem integral_inner_mul_inner_fderiv {u : Z} (hu : ‖u‖ = 1) {φ : Z → F} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    2 * ∫ z, ⟪u, z⟫_ℝ * ⟪φ z, fderiv ℝ φ z u⟫_ℝ ∂μ = -∫ z, ‖φ z‖ ^ 2 ∂μ := by
  have hf : ContDiff ℝ 1 fun z => ‖φ z‖ ^ 2 := hφ.norm_sq ℝ
  have hfc : HasCompactSupport fun z => ‖φ z‖ ^ 2 := hc.comp_left (g := fun x => ‖x‖ ^ 2) (by simp)
  have h := integral_fderiv_clm_apply (μ := μ) ((innerSL ℝ u).smulRight u) hf hfc
  have ht : LinearMap.trace ℝ Z ((innerSL ℝ u).smulRight u).toLinearMap = 1 := by
    have : ((innerSL ℝ u).smulRight u).toLinearMap = (innerSL ℝ u).toLinearMap.smulRight u := rfl
    rw [this, LinearMap.trace_smulRight]
    simp [hu]
  rw [ht, one_smul] at h
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h1 := ((hφ.differentiable one_ne_zero z).hasFDerivAt.norm_sq).fderiv
  simp only [h1, ContinuousLinearMap.smulRight_apply, map_smul]
  simp
  ring

/-- **The ground state energy of an oscillator**, for one direction `u` and test functions:
`|d| ∫ ‖φ‖² ≤ ∫ (½ ‖∂_u φ‖² + 2 d² ⟪u, z⟫² ‖φ‖²)`. -/
theorem abs_mul_integral_norm_sq_le {u : Z} (hu : ‖u‖ = 1) (d : ℝ) {φ : Z → F}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    |d| * ∫ z, ‖φ z‖ ^ 2 ∂μ ≤
      ∫ z, (1 / 2 * ‖fderiv ℝ φ z u‖ ^ 2 + 2 * d ^ 2 * ⟪u, z⟫_ℝ ^ 2 * ‖φ z‖ ^ 2) ∂μ := by
  have h0 := hφ.continuous
  have h1 : Continuous fun z => fderiv ℝ φ z u :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have e (z : Z) : 1 / 2 * ‖fderiv ℝ φ z u‖ ^ 2 + 2 * d ^ 2 * ⟪u, z⟫_ℝ ^ 2 * ‖φ z‖ ^ 2 =
      1 / 2 * ‖fderiv ℝ φ z u + (2 * |d| * ⟪u, z⟫_ℝ) • φ z‖ ^ 2 -
        2 * |d| * (⟪u, z⟫_ℝ * ⟪φ z, fderiv ℝ φ z u⟫_ℝ) := by
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right,
      real_inner_comm (φ z), mul_pow, mul_pow, sq_abs]
    ring
  simp only [e]
  rw [integral_sub, integral_const_mul (2 * |d|)]
  · have h2 := integral_inner_mul_inner_fderiv (μ := μ) hu hφ hc
    have h3 : 0 ≤ ∫ z, 1 / 2 * ‖fderiv ℝ φ z u + (2 * |d| * ⟪u, z⟫_ℝ) • φ z‖ ^ 2 ∂μ :=
      integral_nonneg fun z => by positivity
    linear_combination h3 + |d| * h2
  · exact hc.integrable_of_fderiv (by fun_prop) fun z h h' => by simp [h, h']
  · exact hc.integrable_of_fderiv (by fun_prop) fun z h h' => by simp [h]

/-- **The ground state energy of an oscillator** with the potential `2 ‖A z‖²`, for a linear map `A`
which maps an orthonormal basis `b` to orthogonal vectors: the frequencies are `2 ‖A (b i)‖`, and
the energy is at least `∑ i, ‖A (b i)‖`. For a symmetric `A` with the basis `b` of eigenvectors this
is the sum of the absolute values of the eigenvalues. -/
theorem sum_norm_mul_integral_norm_sq_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (b : OrthonormalBasis ι ℝ Z) (A : Z →L[ℝ] W) (hA : ∀ i j, i ≠ j → ⟪A (b i), A (b j)⟫_ℝ = 0)
    {φ : Z → F} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∑ i, ‖A (b i)‖) * ∫ z, ‖φ z‖ ^ 2 ∂μ ≤
      ∫ z, (1 / 2 * ∑ i, ‖fderiv ℝ φ z (b i)‖ ^ 2 + 2 * ‖A z‖ ^ 2 * ‖φ z‖ ^ 2) ∂μ := by
  have h0 := hφ.continuous
  have h1 (u : Z) : Continuous fun z => fderiv ℝ φ z u :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 (z : Z) : ‖A z‖ ^ 2 = ∑ i, ‖A (b i)‖ ^ 2 * ⟪b i, z⟫_ℝ ^ 2 := by
    conv_lhs => rw [← b.sum_repr z, map_sum]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum, sum_eq_single i (fun j _ hj => by
      rw [map_smul, map_smul, inner_smul_left, inner_smul_right, hA i j hj.symm]; simp) (by simp),
      map_smul, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, b.repr_apply_apply]
    simp only [conj_trivial]
    ring
  have e (z : Z) : 1 / 2 * ∑ i, ‖fderiv ℝ φ z (b i)‖ ^ 2 + 2 * ‖A z‖ ^ 2 * ‖φ z‖ ^ 2 =
      ∑ i, (1 / 2 * ‖fderiv ℝ φ z (b i)‖ ^ 2 +
        2 * ‖A (b i)‖ ^ 2 * ⟪b i, z⟫_ℝ ^ 2 * ‖φ z‖ ^ 2) := by
    rw [h2, sum_add_distrib, mul_sum, mul_sum, sum_mul]
    simp only [mul_assoc]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => hc.integrable_of_fderiv
    (by have := h1 (b i); fun_prop) fun z h h' => by simp [h, h'], sum_mul]
  refine sum_le_sum fun i _ => ?_
  have h := abs_mul_integral_norm_sq_le (μ := μ) (b.norm_eq_one i) ‖A (b i)‖ hφ hc
  rwa [abs_of_nonneg (norm_nonneg _)] at h

end one

/-! ### An oscillator in a plane with its angular momentum -/

section plane

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private theorem re_inner_I_smul (x y : F) : (⟪x, Complex.I • y⟫_ℂ).re = -(⟪x, y⟫_ℂ).im := by
  simp [inner_smul_right]

/-- The square of the norm of `(a + κ s w) - i σ (b + κ t w)`. -/
private theorem norm_sq_combination (a b w : F) {κ σ : ℝ} (hκ : κ ≠ 0) (hσ : σ ^ 2 = 1) (s t : ℝ) :
    1 / 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) + κ ^ 2 / 2 * (s ^ 2 + t ^ 2) * ‖w‖ ^ 2 +
        σ * (⟪w, (-Complex.I) • (s • b - t • a)⟫_ℂ).re =
      (κ - 1) / κ * (1 / 2 * (‖a + (κ * s) • w‖ ^ 2 + ‖b + (κ * t) • w‖ ^ 2)) +
        1 / (2 * κ) * ‖(a + (κ * s) • w) - (σ : ℂ) • Complex.I • (b + (κ * t) • w)‖ ^ 2 -
        κ * (s * (⟪w, a⟫_ℂ).re + t * (⟪w, b⟫_ℂ).re) -
        σ / κ * (⟪a, b⟫_ℂ).im := by
  have hR (r : ℝ) (x : F) : r • x = (r : ℂ) • x := (Complex.coe_smul r x).symm
  have h1 (x : F) (r : ℝ) : ‖x + (κ * r) • w‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * κ * r * (⟪w, x⟫_ℂ).re + κ ^ 2 * r ^ 2 * ‖w‖ ^ 2 := by
    have h := norm_add_sq (𝕜 := ℂ) x ((κ * r) • w)
    have h' : (⟪x, w⟫_ℂ).re = (⟪w, x⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
    rw [h, hR, norm_smul, inner_smul_right, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, h']
    ring
  have h2 (A B : F) : ‖A - (σ : ℂ) • Complex.I • B‖ ^ 2 =
      ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * σ * (⟪A, B⟫_ℂ).im := by
    have h := norm_sub_sq (𝕜 := ℂ) A ((σ : ℂ) • Complex.I • B)
    rw [h, norm_smul, norm_smul, inner_smul_right, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, hσ, Complex.norm_I]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, re_inner_I_smul]
    ring
  have h3 : (⟪a, w⟫_ℂ).im = -(⟪w, a⟫_ℂ).im := inner_im_symm (𝕜 := ℂ) _ _
  have h4 : (⟪w, w⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) w
  have h5 : (⟪a + (κ * s) • w, b + (κ * t) • w⟫_ℂ).im =
      (⟪a, b⟫_ℂ).im - κ * t * (⟪w, a⟫_ℂ).im + κ * s * (⟪w, b⟫_ℂ).im := by
    simp only [hR, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.add_im, Complex.im_ofReal_mul, h3, h4]
    ring
  have h6 : (⟪w, (-Complex.I) • (s • b - t • a)⟫_ℂ).re =
      s * (⟪w, b⟫_ℂ).im - t * (⟪w, a⟫_ℂ).im := by
    rw [neg_smul, inner_neg_right, Complex.neg_re, re_inner_I_smul, neg_neg, inner_sub_right, hR,
      hR, inner_smul_right, inner_smul_right, Complex.sub_im, Complex.im_ofReal_mul,
      Complex.im_ofReal_mul]
  rw [h2, h5, h6, h1, h1]
  field_simp
  ring

/-- `∫ Im ⟪∂_u φ, ∂_v φ⟫ = 0`. -/
private theorem integral_im_inner_fderiv [CompleteSpace F] (u v : Z) {φ : Z → F}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ z, (⟪fderiv ℝ φ z u, fderiv ℝ φ z v⟫_ℂ).im ∂μ = 0 := by
  have h := FirstOrder.integral_inner_fderiv_comm (𝕜 := ℂ) (μ := μ) (ContinuousLinearMap.id ℂ F)
    (ContinuousLinearMap.id ℂ F) hφ hc u v
  have h1 : ∫ z, (⟪fderiv ℝ φ z u, fderiv ℝ φ z v⟫_ℂ).im ∂μ =
      ∫ z, (⟪fderiv ℝ φ z v, fderiv ℝ φ z u⟫_ℂ).im ∂μ := by
    have h1 (u : Z) : Continuous fun z => fderiv ℝ φ z u :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have h3 (u v : Z) : ∫ z, (⟪fderiv ℝ φ z u, fderiv ℝ φ z v⟫_ℂ).im ∂μ =
        (∫ z, ⟪fderiv ℝ φ z u, fderiv ℝ φ z v⟫_ℂ ∂μ).im :=
      integral_im (𝕜 := ℂ) (hc.integrable_of_fderiv
        ((h1 u).inner (h1 v)) fun z _ h' => by simp [h'])
    rw [h3, h3]
    exact congrArg Complex.im h
  have h2 : ∫ z, (⟪fderiv ℝ φ z v, fderiv ℝ φ z u⟫_ℂ).im ∂μ =
      -∫ z, (⟪fderiv ℝ φ z u, fderiv ℝ φ z v⟫_ℂ).im ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun z => ?_)
    exact inner_im_symm (𝕜 := ℂ) _ _
  linarith

/-- **An oscillator in a plane and its angular momentum.** Let `u`, `v` be unit vectors with the
coordinates `x = ⟪u, z⟫`, `y = ⟪v, z⟫`, let `κ ≥ 1` and `σ = ±1`. Then
`½ (|∂_u|² + |∂_v|² + κ² (x² + y²)) + σ (-i) (x ∂_v - y ∂_u) ≥ κ` on test functions. In use `u` and
`v` are orthogonal; the proof does not need it. The oscillator alone has the ground state energy
`κ`, and an angular momentum `m` costs at least `κ |m| ≥ |m|`. -/
theorem mul_integral_norm_sq_le_add_angular [CompleteSpace F] {u v : Z} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) {κ σ : ℝ} (hκ : 1 ≤ κ) (hσ : σ ^ 2 = 1) {φ : Z → F} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    κ * ∫ z, ‖φ z‖ ^ 2 ∂μ ≤
      ∫ z, (1 / 2 * (‖fderiv ℝ φ z u‖ ^ 2 + ‖fderiv ℝ φ z v‖ ^ 2) +
        κ ^ 2 / 2 * (⟪u, z⟫_ℝ ^ 2 + ⟪v, z⟫_ℝ ^ 2) * ‖φ z‖ ^ 2 +
        σ * (⟪φ z, (-Complex.I) • (⟪u, z⟫_ℝ • fderiv ℝ φ z v -
          ⟪v, z⟫_ℝ • fderiv ℝ φ z u)⟫_ℂ).re) ∂μ := by
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have h0 := hφ.continuous
  have h1 (u : Z) : Continuous fun z => fderiv ℝ φ z u :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 {u : Z} (hu : ‖u‖ = 1) :
      2 * ∫ z, ⟪u, z⟫_ℝ * (⟪φ z, fderiv ℝ φ z u⟫_ℂ).re ∂μ = -∫ z, ‖φ z‖ ^ 2 ∂μ := by
    let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
    exact integral_inner_mul_inner_fderiv hu (hφ.of_le (by simp)) hc
  set A : Z → F := fun z => fderiv ℝ φ z u + (κ * ⟪u, z⟫_ℝ) • φ z
  set B : Z → F := fun z => fderiv ℝ φ z v + (κ * ⟪v, z⟫_ℝ) • φ z
  have hA : Continuous A := by have := h1 u; fun_prop
  have hB : Continuous B := by have := h1 v; fun_prop
  let P (z : Z) : ℝ := (κ - 1) / κ * (1 / 2 * (‖A z‖ ^ 2 + ‖B z‖ ^ 2)) +
    1 / (2 * κ) * ‖A z - (σ : ℂ) • Complex.I • B z‖ ^ 2
  have hP : 0 ≤ ∫ z, P z ∂μ := integral_nonneg fun z => by
    have : 0 ≤ κ - 1 := sub_nonneg.2 hκ
    positivity
  have e (z : Z) := norm_sq_combination (fderiv ℝ φ z u) (fderiv ℝ φ z v) (φ z) hκ0.ne' hσ
    ⟪u, z⟫_ℝ ⟪v, z⟫_ℝ
  have hre {u : Z} : Continuous fun z => (⟪φ z, fderiv ℝ φ z u⟫_ℂ).re :=
    Complex.continuous_re.comp (h0.inner (h1 u))
  have i1 : Integrable P μ := hc.integrable_of_fderiv (by fun_prop) fun z h h' => by
    simp [P, A, B, h, h']
  have i2 (u : Z) : Integrable (fun z => ⟪u, z⟫_ℝ * (⟪φ z, fderiv ℝ φ z u⟫_ℂ).re) μ :=
    hc.integrable_of_fderiv (by have := hre (u := u); fun_prop) fun z h h' => by simp [h]
  have i3 : Integrable (fun z => (⟪fderiv ℝ φ z u, fderiv ℝ φ z v⟫_ℂ).im) μ :=
    hc.integrable_of_fderiv (Complex.continuous_im.comp ((h1 u).inner (h1 v)))
      fun z h h' => by simp [h']
  simp only [e]
  change _ ≤ ∫ z, (P z - κ * (⟪u, z⟫_ℝ * (⟪φ z, fderiv ℝ φ z u⟫_ℂ).re +
    ⟪v, z⟫_ℝ * (⟪φ z, fderiv ℝ φ z v⟫_ℂ).re) - σ / κ * (⟪fderiv ℝ φ z u, fderiv ℝ φ z v⟫_ℂ).im) ∂μ
  have i4 := ((i2 u).fun_add (i2 v)).const_mul κ
  have i5 : Integrable (fun z => P z - κ * (⟪u, z⟫_ℝ * (⟪φ z, fderiv ℝ φ z u⟫_ℂ).re +
    ⟪v, z⟫_ℝ * (⟪φ z, fderiv ℝ φ z v⟫_ℂ).re)) μ := i1.sub i4
  rw [integral_sub i5 (i3.const_mul _), integral_sub i1 i4, integral_const_mul,
    integral_const_mul, integral_add (i2 u) (i2 v), integral_im_inner_fderiv u v hφ hc]
  linear_combination hP + κ / 2 * h2 hu + κ / 2 * h2 hv

end plane

/-! ### Examples -/

/-- The oscillator `-½ Δ + ½ ‖z‖²` on `ℝⁿ` has at least the energy `n / 2`. -/
example (n : ℕ) {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    n / 2 * ∫ z, ‖φ z‖ ^ 2 ≤ ∫ z, (1 / 2 * ∑ i, ‖fderiv ℝ φ z (EuclideanSpace.basisFun _ ℝ i)‖ ^ 2 +
      1 / 2 * ‖z‖ ^ 2 * ‖φ z‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h := sum_norm_mul_integral_norm_sq_le (μ := volume) b
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _) (fun i j hij => by
      simp [inner_smul_left, inner_smul_right, b.inner_eq_zero hij]) (hφ.of_le (by simp)) hc
  have h1 (z : EuclideanSpace ℝ (Fin n)) :
      ‖((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z‖ = 1 / 2 * ‖z‖ := by
    rw [_root_.smul_apply, norm_smul]
    norm_num
  simp only [h1, b.norm_eq_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  convert h using 4 <;> ring

/-- In the plane, `½ (-Δ + ‖z‖²) - L ≥ 1`, where `L` is the angular momentum. The values of the left
side are `1 + 2 n` for `n ≥ 0`, each with infinite multiplicity, so the bound is sharp. -/
example {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ z, ‖φ z‖ ^ 2 ≤ ∫ z, (1 / 2 * (‖fderiv ℝ φ z (EuclideanSpace.single 0 1)‖ ^ 2 +
        ‖fderiv ℝ φ z (EuclideanSpace.single 1 1)‖ ^ 2) + 1 / 2 * (z 0 ^ 2 + z 1 ^ 2) * ‖φ z‖ ^ 2 -
      (⟪φ z, (-Complex.I) • (z 0 • fderiv ℝ φ z (EuclideanSpace.single 1 1) -
        z 1 • fderiv ℝ φ z (EuclideanSpace.single 0 1))⟫_ℂ).re) := by
  have h := mul_integral_norm_sq_le_add_angular (μ := volume) (κ := 1) (σ := -1)
    (u := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (v := EuclideanSpace.single 1 1) (by simp)
    (by simp) le_rfl (by norm_num) hφ hc
  simpa [EuclideanSpace.inner_single_left, sub_eq_add_neg] using h
