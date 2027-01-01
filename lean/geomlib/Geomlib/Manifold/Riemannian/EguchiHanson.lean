/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.LinearAlgebra.CurvatureArray
import Geomlib.Manifold.Riemannian.Cone
import Geomlib.Manifold.Riemannian.CurvatureFrame
import Geomlib.Manifold.Riemannian.CurvatureSecondDeriv

/-!
# The metric of Eguchi and Hanson near the exceptional sphere

The metric of Eguchi and Hanson with the parameter `a > 0` lives on the cotangent bundle of `ℂP¹`,
which is `ℂ²/±1` with the origin replaced by a sphere. We take the coordinates `(ζ, w)` in which the
point `± (z₁, z₂)` is `ζ = z₂/z₁`, `w = z₁²`; the exceptional sphere is `w = 0`. With
`q = 1 + |ζ|²` and `t = √(a⁴ + |w|² q²)` the metric is

`g = t |dζ|² / q² + q² / (4t) |dw + 2 w ζ̄ dζ / q|²`.

This is a smooth metric on all of `ℂ × ℂ`.

* `EguchiHanson a`: the manifold `ℂ × ℂ` with this metric, and `EguchiHanson.inner_eq`.
* `EguchiHanson.inner_pullback`: **the comparison with the usual form.** In the coordinates
  `z = (z₁, z₂)`, with `u = |z|²` and `t = √(a⁴ + u²)`,
  `g = (t/u) (|dz|² - |⟨z, dz⟩|²/u) + |⟨z, dz⟩|²/t`.
* `EguchiHanson.exists_curvatureArray_eq`: **the curvature tensor at a point of the exceptional
  sphere** is `(2/a²) eguchiHansonArray` in an orthonormal basis.
* `EguchiHanson.alpha_bolt`: there `α₁ + 4 α₂ = √(3/2) |R|³`.
-/

open Set Filter Module Bundle
open scoped Manifold Topology ComplexConjugate

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

/-- The coordinate space `ℂ × ℂ` of the cotangent bundle of `ℂP¹`, for the metric of Eguchi and
Hanson with the parameter `a`. -/
def EguchiHanson (_a : ℝ) : Type := ℂ × ℂ

namespace EguchiHanson

variable {a : ℝ}

instance : TopologicalSpace (EguchiHanson a) := inferInstanceAs (TopologicalSpace (ℂ × ℂ))
instance : T2Space (EguchiHanson a) := inferInstanceAs (T2Space (ℂ × ℂ))
instance : ChartedSpace (ℂ × ℂ) (EguchiHanson a) := inferInstanceAs (ChartedSpace (ℂ × ℂ) (ℂ × ℂ))
instance : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ (EguchiHanson a) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ (ℂ × ℂ))

variable (a) in
/-- The point with the coordinates `(ζ, w)`. -/
def mk (x : ℂ × ℂ) : EguchiHanson a := x

/-! ### The metric -/

/-- The function `q = 1 + |ζ|²`. -/
def qFun (x : ℂ × ℂ) : ℝ := 1 + Complex.normSq x.1

variable (a) in
/-- The function `t = √(a⁴ + |w|² q²)`, the square of the usual radius. -/
def tFun (x : ℂ × ℂ) : ℝ := √(a ^ 4 + Complex.normSq x.2 * qFun x ^ 2)

/-- The form `dw + 2 w ζ̄ dζ / q`. -/
def theta (x : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.snd ℝ ℂ ℂ + (2 * x.2 * conj x.1 / qFun x) • ContinuousLinearMap.fst ℝ ℂ ℂ

theorem theta_apply (x v : ℂ × ℂ) : theta x v = v.2 + 2 * x.2 * conj x.1 / qFun x * v.1 := rfl

variable (a) in
/-- The bilinear form of the metric. -/
def form (x : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ :=
  (tFun a x / qFun x ^ 2) • (innerSL ℝ (E := ℂ)).bilinearComp (ContinuousLinearMap.fst ℝ ℂ ℂ)
      (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    (qFun x ^ 2 / (4 * tFun a x)) • (innerSL ℝ (E := ℂ)).bilinearComp (theta x) (theta x)

theorem form_apply (x v w : ℂ × ℂ) : form a x v w =
    tFun a x / qFun x ^ 2 * inner ℝ v.1 w.1 +
      qFun x ^ 2 / (4 * tFun a x) * inner ℝ (theta x v) (theta x w) := rfl

theorem form_symm (x v w : ℂ × ℂ) : form a x v w = form a x w v := by
  rw [form_apply, form_apply, real_inner_comm v.1, real_inner_comm (theta x v)]

theorem qFun_pos (x : ℂ × ℂ) : 0 < qFun x := by
  have := Complex.normSq_nonneg x.1
  rw [qFun]
  linarith

private theorem radicand_pos (ha : 0 < a) (x : ℂ × ℂ) :
    0 < a ^ 4 + Complex.normSq x.2 * qFun x ^ 2 :=
  add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))

theorem tFun_pos (ha : 0 < a) (x : ℂ × ℂ) : 0 < tFun a x := Real.sqrt_pos.2 (radicand_pos ha x)

theorem form_self_pos (ha : 0 < a) (x v : ℂ × ℂ) (hv : v ≠ 0) : 0 < form a x v v := by
  have h1 := qFun_pos x
  have h2 := tFun_pos ha x
  rw [form_apply]
  by_cases h : v.1 = 0
  · have h3 : v.2 ≠ 0 := fun h3 => hv (Prod.ext h h3)
    have h4 : theta x v = v.2 := by rw [theta_apply, h, mul_zero, add_zero]
    rw [h4]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) real_inner_self_nonneg)
      (mul_pos (by positivity) (real_inner_self_pos.2 h3))
  · exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (real_inner_self_pos.2 h))
      (mul_nonneg (by positivity) real_inner_self_nonneg)

private theorem contDiff_normSq : ContDiff ℝ ∞ (Complex.normSq : ℂ → ℝ) := by
  have h : (Complex.normSq : ℂ → ℝ) = fun z => ‖z‖ ^ 2 := funext Complex.normSq_eq_norm_sq
  rw [h]
  exact contDiff_norm_sq ℝ

theorem contDiff_qFun : ContDiff ℝ ∞ qFun :=
  contDiff_const.add (contDiff_normSq.comp contDiff_fst)

theorem contDiff_tFun (ha : 0 < a) : ContDiff ℝ ∞ (tFun a) :=
  (contDiff_const.add ((contDiff_normSq.comp contDiff_snd).mul (contDiff_qFun.pow 2))).sqrt
    fun x => (radicand_pos ha x).ne'

/-- The metric is smooth. -/
theorem contDiffAt_form (ha : 0 < a) {X Y : ℂ × ℂ → ℂ × ℂ} {x : ℂ × ℂ} (hX : ContDiffAt ℝ ∞ X x)
    (hY : ContDiffAt ℝ ∞ Y x) : ContDiffAt ℝ ∞ (fun x => form a x (X x) (Y x)) x := by
  have hq : ContDiffAt ℝ ∞ qFun x := contDiff_qFun.contDiffAt
  have ht : ContDiffAt ℝ ∞ (tFun a) x := (contDiff_tFun ha).contDiffAt
  have hq0 := (qFun_pos x).ne'
  have ht0 := (tFun_pos ha x).ne'
  have hc : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => (2 * x.2 * conj x.1 / qFun x : ℂ)) x := by
    have h1 : (fun x : ℂ × ℂ => (2 * x.2 * conj x.1 / qFun x : ℂ)) =
        fun x => (qFun x)⁻¹ • (2 * x.2 * conj x.1) := funext fun x => by
      rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    rw [h1]
    exact (hq.inv hq0).smul ((contDiff_const.mul contDiff_snd).mul
      (Complex.conjCLE.contDiff.comp contDiff_fst)).contDiffAt
  have hθ : ∀ {X : ℂ × ℂ → ℂ × ℂ}, ContDiffAt ℝ ∞ X x →
      ContDiffAt ℝ ∞ (fun x => theta x (X x)) x := fun hX => hX.snd.add (hc.mul hX.fst)
  exact ((ht.div (hq.pow 2) (pow_ne_zero 2 hq0)).mul (hX.fst.inner ℝ hY.fst)).add
    (((hq.pow 2).div (contDiffAt_const.mul ht) (mul_ne_zero four_ne_zero ht0)).mul
      ((hθ hX).inner ℝ (hθ hY)))

/-- **The metric of Eguchi and Hanson** on `ℂ × ℂ`. -/
def metric (ha : 0 < a) : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ × ℂ) ∞ (ℂ × ℂ)
    (TangentSpace 𝓘(ℝ, ℂ × ℂ) : ℂ × ℂ → Type _) where
  inner x := form a x
  symm := form_symm
  pos := form_self_pos ha
  isVonNBounded x := ContinuousLinearMap.isVonNBounded_of_pos (E := ℂ × ℂ) (form a x)
    (form_self_pos ha x)
  contMDiff _ := contMDiffAt_bilin_of_forall (I := 𝓘(ℝ, ℂ × ℂ)) (M := ℂ × ℂ) (b := form a)
    fun _ _ hX hY => (contDiffAt_form ha (contMDiffAt_vectorSpace_iff_contDiffAt.1 hX)
      (contMDiffAt_vectorSpace_iff_contDiffAt.1 hY)).contMDiffAt

variable [ha : Fact (0 < a)]

instance : RiemannianBundle (fun x : EguchiHanson a => TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :=
  ⟨(metric ha.out).toRiemannianMetric⟩

instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ × ℂ) ∞ (ℂ × ℂ)
    (fun x : EguchiHanson a => TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :=
  ⟨(metric ha.out).inner, (metric ha.out).contMDiff, fun _ _ _ => rfl⟩

/-- **The formula of the metric.** -/
theorem inner_eq (x v w : ℂ × ℂ) :
    inner ℝ (E := TangentSpace 𝓘(ℝ, ℂ × ℂ) (mk a x)) v w =
      tFun a x / qFun x ^ 2 * inner ℝ v.1 w.1 +
        qFun x ^ 2 / (4 * tFun a x) * inner ℝ (theta x v) (theta x w) := rfl

/-! ### The comparison with the usual form -/

/-- The coordinates `ζ = z₂/z₁`, `w = z₁²` of the point `± (z₁, z₂)`. -/
def coord (z : ℂ × ℂ) : ℂ × ℂ := (z.2 / z.1, z.1 ^ 2)

theorem coord_neg (z : ℂ × ℂ) : coord (-z) = coord z := by
  simp [coord, neg_div_neg_eq]

theorem fderiv_coord {z : ℂ × ℂ} (hz : z.1 ≠ 0) (v : ℂ × ℂ) :
    fderiv ℝ coord z v = ((v.2 * z.1 - z.2 * v.1) / z.1 ^ 2, 2 * z.1 * v.1) := by
  have h1 : HasFDerivAt (fun z : ℂ × ℂ => z.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℂ × ℂ => z.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) z := hasFDerivAt_snd
  have h3 := (h2.mul ((hasDerivAt_inv hz).comp_hasFDerivAt z h1)).prodMk (h1.pow 2)
  have h4 : HasFDerivAt coord _ z := h3.restrictScalars ℝ
  rw [h4.fderiv]
  refine Prod.ext ?_ ?_
  · simp
    field_simp
    ring
  · simp

omit ha in
private theorem inner_self_complex (z : ℂ) : (inner ℝ z z : ℝ) = Complex.normSq z := by
  rw [real_inner_self_eq_norm_sq, Complex.normSq_eq_norm_sq]

/-- **The comparison with the usual form.** In the coordinates `z = (z₁, z₂)` of `ℂ²/±1`, with
`u = |z|²` and `t = √(a⁴ + u²)`, the metric is `(t/u) (|v|² - |⟨z, v⟩|²/u) + |⟨z, v⟩|²/t`; with
`t = r²` this is `dr²/(1 - a⁴/r⁴) + r² (σ₁² + σ₂² + (1 - a⁴/r⁴) σ₃²)`. For `a = 0` it would be the
flat metric `|v|²`. Here the forms `σᵢ` have `|dz|² = (d|z|)² + |z|² (σ₁² + σ₂² + σ₃²)`. -/
theorem inner_pullback {z : ℂ × ℂ} (hz : z.1 ≠ 0) (v : ℂ × ℂ) {u t h : ℝ}
    (hu : u = Complex.normSq z.1 + Complex.normSq z.2) (ht : t = √(a ^ 4 + u ^ 2))
    (hh : h = Complex.normSq (conj z.1 * v.1 + conj z.2 * v.2)) :
    inner ℝ (E := TangentSpace 𝓘(ℝ, ℂ × ℂ) (mk a (coord z))) (fderiv ℝ coord z v)
        (fderiv ℝ coord z v) =
      t / u * (Complex.normSq v.1 + Complex.normSq v.2 - h / u) + h / t := by
  have hn : 0 < Complex.normSq z.1 := Complex.normSq_pos.2 hz
  have hu0 : 0 < u := by
    rw [hu]
    exact add_pos_of_pos_of_nonneg hn (Complex.normSq_nonneg _)
  have hq : qFun (coord z) = u / Complex.normSq z.1 := by
    rw [qFun, coord, Complex.normSq_div, hu]
    field_simp
  have ht1 : tFun a (coord z) = t := by
    rw [tFun, hq, ht, coord, map_pow]
    congr 2
    field_simp
  have ht0 : 0 < t := ht1 ▸ tFun_pos ha.out _
  rw [inner_eq, ht1, hq, fderiv_coord hz]
  have h1 : theta (coord z) ((v.2 * z.1 - z.2 * v.1) / z.1 ^ 2, 2 * z.1 * v.1) =
      2 * z.1 ^ 2 / u * (conj z.1 * v.1 + conj z.2 * v.2) := by
    have hc : conj z.1 ≠ 0 := (map_ne_zero _).2 hz
    have hu1 : (u : ℂ) = conj z.1 * z.1 + conj z.2 * z.2 := by
      rw [hu, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    have hu2 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0.ne'
    rw [theta_apply, hq, coord, Complex.ofReal_div, Complex.normSq_eq_conj_mul_self, map_div₀]
    field_simp
    rw [hu1]
    ring
  rw [h1, inner_self_complex, inner_self_complex, map_mul Complex.normSq, map_div₀, map_div₀,
    map_mul Complex.normSq, map_pow, Complex.normSq_ofReal, ← hh]
  have h2 : Complex.normSq (v.2 * z.1 - z.2 * v.1) =
      u * (Complex.normSq v.1 + Complex.normSq v.2) - h := by
    rw [hu, hh]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h3 : Complex.normSq 2 = 4 := by norm_num [Complex.normSq_apply]
  rw [h2, h3]
  field_simp

/-! ### The second derivatives of the metric at the origin -/

/-- The point with the coordinates `x` in the orthonormal basis of the tangent space at the
origin. -/
private def vec (a : ℝ) (x : Fin 4 → ℝ) : ℂ × ℂ :=
  (⟨x 0 / a, x 1 / a⟩, ⟨2 * a * x 2, -(2 * a * x 3)⟩)

omit ha in
private theorem vec_add (x y : Fin 4 → ℝ) : vec a (x + y) = vec a x + vec a y := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [vec] <;> ring

omit ha in
private theorem inner_complex (z w : ℂ) : (inner ℝ z w : ℝ) = z.re * w.re + z.im * w.im := by
  rw [Complex.inner]
  simp [mul_comm]

/-- The coefficients of the metric along a line through the origin, as a function of the square of
the parameter. -/
private def lineFun (a z w A B C D r : ℝ) : ℝ :=
  √(a ^ 4 + r * w * (1 + r * z) ^ 2) / (1 + r * z) ^ 2 * A +
    ((1 + r * z) ^ 2 * B + r * (1 + r * z) * C + r ^ 2 * D) /
      (4 * √(a ^ 4 + r * w * (1 + r * z) ^ 2))

omit ha in
private theorem form_smul (p u v : ℂ × ℂ) (s : ℝ) : form a (s • p) u v =
    lineFun a (Complex.normSq p.1) (Complex.normSq p.2) (inner ℝ u.1 v.1) (inner ℝ u.2 v.2)
      (inner ℝ (2 * p.2 * conj p.1 * u.1) v.2 + inner ℝ u.2 (2 * p.2 * conj p.1 * v.1))
      (inner ℝ (2 * p.2 * conj p.1 * u.1) (2 * p.2 * conj p.1 * v.1)) (s ^ 2) := by
  have h1 : qFun (s • p) = 1 + s ^ 2 * Complex.normSq p.1 := by
    rw [qFun, Prod.smul_fst, Complex.real_smul, map_mul, Complex.normSq_ofReal, sq]
  have h2 : tFun a (s • p) =
      √(a ^ 4 + s ^ 2 * Complex.normSq p.2 * (1 + s ^ 2 * Complex.normSq p.1) ^ 2) := by
    rw [tFun, h1, Prod.smul_snd, Complex.real_smul, map_mul, Complex.normSq_ofReal, sq s]
  have h0 := (qFun_pos (s • p)).ne'
  rw [h1] at h0
  have h3 : ∀ u : ℂ × ℂ, theta (s • p) u =
      u.2 + (s ^ 2 / (1 + s ^ 2 * Complex.normSq p.1)) • (2 * p.2 * conj p.1 * u.1) := fun u => by
    rw [theta_apply, h1, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.real_smul,
      Complex.real_smul, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [form_apply, h1, h2, h3, h3, lineFun, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  congr 1
  rw [div_mul_eq_mul_div]
  congr 1
  field_simp
  ring

omit ha in
private theorem hasDerivAt_lineFun (ha : 0 < a) (z w A B C D : ℝ) :
    HasDerivAt (lineFun a z w A B C D)
      ((w / (2 * a ^ 2) - 2 * a ^ 2 * z) * A + (z / (2 * a ^ 2) - w / (8 * a ^ 6)) * B +
        C / (4 * a ^ 2)) 0 := by
  have h1 : HasDerivAt (fun r : ℝ => 1 + r * z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const z).const_add 1
  have h2 : HasDerivAt (fun r : ℝ => a ^ 4 + r * w * (1 + r * z) ^ 2) w 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const w).fun_mul (h1.fun_pow 2)).const_add (a ^ 4)
    simpa using this
  have h0 : √(a ^ 4) = a ^ 2 := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h3 : HasDerivAt (fun r : ℝ => √(a ^ 4 + r * w * (1 + r * z) ^ 2)) (w / (2 * a ^ 2)) 0 := by
    have := h2.sqrt (by simpa using ha.ne')
    simpa [h0] using this
  have h4 : HasDerivAt (fun r : ℝ => (1 + r * z) ^ 2 * B + r * (1 + r * z) * C + r ^ 2 * D)
      (2 * z * B + C) 0 := by
    have := (((h1.fun_pow 2).mul_const B).fun_add
      (((hasDerivAt_id (0 : ℝ)).fun_mul h1).mul_const C)).fun_add
        (((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const D)
    simpa using this
  have h5 := (((h3.fun_div (h1.fun_pow 2) (by simp)).mul_const A).fun_add
    (h4.fun_div (h3.const_mul 4) (by simpa [h0] using ha.ne')))
  refine h5.congr_deriv ?_
  simp only [zero_mul, add_zero, h0]
  have := ha.ne'
  field_simp
  ring

omit ha in
private theorem contDiffAt_lineFun (ha : 0 < a) (z w A B C D : ℝ) :
    ContDiffAt ℝ 2 (lineFun a z w A B C D) 0 := by
  have h1 : ContDiffAt ℝ 2 (fun r : ℝ => √(a ^ 4 + r * w * (1 + r * z) ^ 2)) 0 :=
    ContDiffAt.sqrt (by fun_prop) (by simpa using ha.ne')
  have h0 : √(a ^ 4 + 0 * w * (1 + 0 * z) ^ 2) ≠ 0 := by
    rw [zero_mul, zero_mul, add_zero]
    positivity
  exact ((h1.div (by fun_prop) (by simp)).mul contDiffAt_const).add
    (ContDiffAt.div (by fun_prop) (contDiffAt_const.mul h1) (mul_ne_zero four_ne_zero h0))

omit ha in
private theorem contDiff_form (ha : 0 < a) (u v : ℂ × ℂ) : ContDiff ℝ ∞ fun x => form a x u v :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_form ha contDiffAt_const contDiffAt_const

omit ha in
/-- The first derivatives of the metric are zero at the origin. -/
theorem fderiv_form (ha : 0 < a) (u v : ℂ × ℂ) : fderiv ℝ (fun x => form a x u v) 0 = 0 :=
  ContinuousLinearMap.ext fun p => fderiv_eq_zero_of_comp_sq
    ((contDiff_form ha u v).contDiffAt.differentiableAt (by simp))
      (hasDerivAt_lineFun ha _ _ _ _ _ _) (form_smul p u v)

/-- The quadratic form of the second derivatives, in orthonormal coordinates. -/
private def quad (u v p : Fin 4 → ℝ) : ℝ :=
  (p 2 ^ 2 + p 3 ^ 2 - p 0 ^ 2 - p 1 ^ 2) * (u 0 * v 0 + u 1 * v 1 - u 2 * v 2 - u 3 * v 3) +
    ((p 2 * p 0 - p 3 * p 1) * (u 0 * v 2 - u 1 * v 3 + v 0 * u 2 - v 1 * u 3) +
      (p 2 * p 1 + p 3 * p 0) * (u 1 * v 2 + u 0 * v 3 + v 1 * u 2 + v 0 * u 3))

omit ha in
private theorem fderiv_fderiv_form_self (ha : 0 < a) (u v p : Fin 4 → ℝ) :
    fderiv ℝ (fderiv ℝ fun x => form a x (vec a u) (vec a v)) 0 (vec a p) (vec a p) =
      4 / a ^ 2 * quad u v p := by
  rw [fderiv_fderiv_eq_of_comp_sq ((contDiff_form ha _ _).contDiffAt.of_le (by simp))
    (contDiffAt_lineFun ha _ _ _ _ _ _) (hasDerivAt_lineFun ha _ _ _ _ _ _) (form_smul _ _ _)]
  have := ha.ne'
  simp only [inner_complex, Complex.normSq_apply, vec, quad, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
  field_simp
  ring

omit ha in
/-- The second derivatives of the metric at the origin. -/
private theorem fderiv_fderiv_form (ha : 0 < a) (u v p r : Fin 4 → ℝ) :
    fderiv ℝ (fderiv ℝ fun x => form a x (vec a u) (vec a v)) 0 (vec a p) (vec a r) =
      2 / a ^ 2 * (quad u v (p + r) - quad u v p - quad u v r) := by
  have hc : ContDiffAt ℝ 2 (fun x => form a x (vec a u) (vec a v)) 0 :=
    (contDiff_form ha _ _).contDiffAt.of_le (by simp)
  have h1 := fderiv_fderiv_symm hc.eventually_differentiableAt hc.differentiableAt_fderiv
    (vec a p) (vec a r)
  have h2 := fderiv_fderiv_form_self ha u v (p + r)
  rw [vec_add] at h2
  simp only [map_add, _root_.add_apply] at h2
  rw [fderiv_fderiv_form_self ha, fderiv_fderiv_form_self ha, ← h1] at h2
  linear_combination h2 / 2

/-! ### The curvature at the origin -/

/-- The three self-dual forms of `ℝ⁴`, and the tensor `2 ω₁ ⊗ ω₁ - ω₂ ⊗ ω₂ - ω₃ ⊗ ω₃`. -/
private def model {A : Type*} [CommRing A] (u v w z : Fin 4 → A) : A :=
  2 * ((u 0 * v 1 - u 1 * v 0 + (u 2 * v 3 - u 3 * v 2)) *
      (w 0 * z 1 - w 1 * z 0 + (w 2 * z 3 - w 3 * z 2))) -
    (u 0 * v 2 - u 2 * v 0 - (u 1 * v 3 - u 3 * v 1)) *
      (w 0 * z 2 - w 2 * z 0 - (w 1 * z 3 - w 3 * z 1)) -
    (u 0 * v 3 - u 3 * v 0 + (u 1 * v 2 - u 2 * v 1)) *
      (w 0 * z 3 - w 3 * z 0 + (w 1 * z 2 - w 2 * z 1))

private theorem model_single (i j k l : Fin 4) :
    model (A := ℝ) (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) =
      CurvatureAlgebra.eguchiHansonArray i j k l := by
  have h1 : model (A := ℝ) (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) =
      (model (A := ℤ) (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) : ℤ) := by
    have h2 : ∀ i j : Fin 4, (Pi.single i 1 : Fin 4 → ℝ) j = ((Pi.single i 1 : Fin 4 → ℤ) j : ℤ) :=
      fun i j => by rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp
    simp only [model, h2]
    push_cast
    ring
  rw [h1]
  clear h1
  refine congrArg (Int.cast : ℤ → ℝ) ?_
  revert i j k l
  decide +kernel

/-- The curvature tensor of the metric at the origin. -/
private theorem inner_curvatureAt_vec (u v w z : Fin 4 → ℝ) :
    inner ℝ (E := TangentSpace 𝓘(ℝ, ℂ × ℂ) (mk a 0))
      (curvatureAt 𝓘(ℝ, ℂ × ℂ) (mk a 0) (vec a u) (vec a v) (vec a w)) (vec a z) =
        2 / a ^ 2 * model u v z w := by
  have ha := ha.out
  let _ : RiemannianBundle (fun x : ℂ × ℂ => TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :=
    ⟨(metric ha).toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ × ℂ) ∞ (ℂ × ℂ)
      (fun x : ℂ × ℂ => TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :=
    ⟨(metric ha).inner, (metric ha).contMDiff, fun _ _ _ => rfl⟩
  have h1 : ∀ u v : ℂ × ℂ, metricCoeff u v = fun x => form a x u v := fun _ _ => rfl
  have h2 := inner_curvatureAt_of_fderiv_eq_zero (x := (0 : ℂ × ℂ))
    (fun u v => by rw [h1]; exact fderiv_form ha u v) (vec a u) (vec a v) (vec a w) (vec a z)
  refine h2.trans ?_
  rw [h1, h1, h1, h1, fderiv_fderiv_form ha, fderiv_fderiv_form ha, fderiv_fderiv_form ha,
    fderiv_fderiv_form ha]
  simp only [quad, model, Pi.add_apply]
  ring

private theorem inner_vec (u v : Fin 4 → ℝ) :
    inner ℝ (E := TangentSpace 𝓘(ℝ, ℂ × ℂ) (mk a 0)) (vec a u) (vec a v) = ∑ i, u i * v i := by
  have ha := ha.out
  have h0 : √(a ^ 4) = a ^ 2 := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h1 := form_smul (a := a) 0 (vec a u) (vec a v) 0
  rw [zero_smul] at h1
  refine h1.trans ?_
  have := ha.ne'
  simp only [lineFun, inner_complex, vec, Fin.sum_univ_four]
  simp [h0]
  field_simp
  ring

/-- **The curvature tensor of the metric of Eguchi and Hanson at a point of the exceptional
sphere.** -/
theorem exists_curvatureArray_eq :
    ∃ b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, ℂ × ℂ) (mk a 0)), ∀ i j k l,
      curvatureArray b i j k l = 2 / a ^ 2 * CurvatureAlgebra.eguchiHansonArray i j k l := by
  let e : Fin 4 → TangentSpace 𝓘(ℝ, ℂ × ℂ) (mk a 0) := fun i => vec a (Pi.single i 1)
  have h1 : Orthonormal ℝ e := by
    refine orthonormal_iff_ite.2 fun i j => ?_
    refine (inner_vec _ _).trans ?_
    simp [Pi.single_apply, eq_comm]
  have h2 : Fintype.card (Fin 4) = finrank ℝ (TangentSpace 𝓘(ℝ, ℂ × ℂ) (mk a 0)) := by
    have h3 : finrank ℝ (ℂ × ℂ) = 4 := by rw [finrank_prod, Complex.finrank_real_complex]
    rw [Fintype.card_fin]
    exact h3.symm
  let b := (basisOfOrthonormalOfCardEqFinrank h1 h2).toOrthonormalBasis (by
    rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hb : ∀ i, b i = e i := fun i => by
    simp [b]
  refine ⟨b, fun i j k l => ?_⟩
  have h3 : curvatureArray b i j k l = inner ℝ
      (curvatureAt 𝓘(ℝ, ℂ × ℂ) (mk a 0) (b i) (b j) (b l)) (b k) := rfl
  rw [h3, hb, hb, hb, hb]
  refine (inner_curvatureAt_vec _ _ _ _).trans ?_
  rw [model_single]

open CurvatureAlgebra in
/-- **The cubic invariant at a point of the exceptional sphere**: `α₁ + 4 α₂ = √(3/2) |R|³`. For a
metric with `Ric = 0` the left side is `-⟪ΔR, R⟫`, see `tensorInner_roughLaplacianAt_riemannAt`. -/
theorem alpha_bolt :
    ∃ b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, ℂ × ℂ) (mk a 0)),
      alpha₁ (curvatureArray b) + 4 * alpha₂ (curvatureArray b) =
        √(3 / 2) * riemannNorm 𝓘(ℝ, ℂ × ℂ) (mk a 0) ^ 3 := by
  obtain ⟨b, hb⟩ := exists_curvatureArray_eq (a := a)
  refine ⟨b, ?_⟩
  have h0 : riemannNorm 𝓘(ℝ, ℂ × ℂ) (mk a 0) = √(normSq (curvatureArray b)) := by
    rw [normSq_curvatureArray]
    exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
  have hc : 0 ≤ 2 / a ^ 2 := by positivity
  have h1 : curvatureArray b = fun i j k l => 2 / a ^ 2 * eguchiHansonArray i j k l :=
    funext fun i => funext fun j => funext fun k => funext fun l => hb i j k l
  rw [h0, h1]
  set c := 2 / a ^ 2
  have h2 : normSq (fun i j k l => c * eguchiHansonArray (n := 4) i j k l) =
      c ^ 2 * normSq (eguchiHansonArray (n := 4)) := by
    simp only [normSq, Finset.mul_sum, mul_pow]
  have h3 : alpha₁ (fun i j k l => c * eguchiHansonArray (n := 4) i j k l) =
      c ^ 3 * alpha₁ (eguchiHansonArray (n := 4)) := by
    simp only [alpha₁, Finset.mul_sum]
    repeat refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  have h4 : alpha₂ (fun i j k l => c * eguchiHansonArray (n := 4) i j k l) =
      c ^ 3 * alpha₂ (eguchiHansonArray (n := 4)) := by
    simp only [alpha₂, Finset.mul_sum]
    repeat refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [h2, h3, h4, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  linear_combination c ^ 3 * alpha_eguchiHansonArray

end EguchiHanson

end
