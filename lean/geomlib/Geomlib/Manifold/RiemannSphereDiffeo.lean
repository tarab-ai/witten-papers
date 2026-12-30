/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.RiemannSphere
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The Riemann sphere and the unit sphere

`RiemannSphere.diffeomorphSphere`: **the Riemann sphere `ℂ ∪ {∞}` is diffeomorphic to the unit
sphere in `ℝ³`**, with the structure of a smooth manifold that Mathlib gives to spheres. The map is
the inverse of the stereographic projection from the north pole `(0, 0, 1)`,

`z ↦ (2 Re z, 2 Im z, |z|² - 1) / (|z|² + 1)`, `∞ ↦ (0, 0, 1)`.

In the coordinate `w = 1 / z` it is the same formula, followed by the rotation
`(x₀, x₁, x₂) ↦ (x₀, -x₁, -x₂)` by the angle `π`. So it is smooth in `∞` too. The inverse map is
`z = (x₀ + i x₁) / (1 - x₂)` where `x₂ ≠ 1`, and `w = (x₀ - i x₁) / (1 + x₂)` where `x₂ ≠ -1`.
-/

open Set Filter Topology OnePoint Module
open scoped Manifold RiemannSurface

/-- smooth, i.e. `C^∞` -/
local notation "C^∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace RiemannSphere

/-! ### The formulas -/

/-- The inverse of the stereographic projection on `ℂ`. -/
private noncomputable def vec (z : ℂ) : ℝ³ :=
  !₂[2 * z.re / (Complex.normSq z + 1), 2 * z.im / (Complex.normSq z + 1),
    (Complex.normSq z - 1) / (Complex.normSq z + 1)]

/-- The rotation `(x₀, x₁, x₂) ↦ (x₀, -x₁, -x₂)`. -/
private noncomputable def rot (x : ℝ³) : ℝ³ := !₂[x 0, -x 1, -x 2]

/-- The inverse of the stereographic projection. -/
private noncomputable def toVec (p : OnePoint ℂ) : ℝ³ := p.elim !₂[0, 0, 1] vec

/-- The coordinate `z` of a point of the sphere. -/
private noncomputable def coord (x : ℝ³) : ℂ := ⟨x 0 / (1 - x 2), x 1 / (1 - x 2)⟩

/-- The stereographic projection. -/
private noncomputable def ofVec (x : ℝ³) : OnePoint ℂ := if x 2 = 1 then ∞ else coord x

private theorem normSq_add_one_pos (z : ℂ) : 0 < Complex.normSq z + 1 :=
  add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) one_pos

private theorem mem_sphere_iff {x : ℝ³} :
    x ∈ Metric.sphere (0 : ℝ³) 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg x) zero_le_one, one_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem vec_mem_sphere (z : ℂ) : vec z ∈ Metric.sphere (0 : ℝ³) 1 := by
  have h := (normSq_add_one_pos z).ne'
  rw [mem_sphere_iff]
  change (2 * z.re / (Complex.normSq z + 1)) ^ 2 + (2 * z.im / (Complex.normSq z + 1)) ^ 2 +
    ((Complex.normSq z - 1) / (Complex.normSq z + 1)) ^ 2 = 1
  have h1 := Complex.normSq_apply z
  field_simp
  linear_combination -4 * h1

private theorem toVec_mem_sphere (p : OnePoint ℂ) : toVec p ∈ Metric.sphere (0 : ℝ³) 1 := by
  induction p using OnePoint.rec with
  | infty =>
    rw [mem_sphere_iff]
    change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = 1
    norm_num
  | coe z => exact vec_mem_sphere z

/-- In the coordinate `w = 1 / z` the map is the same formula, followed by the rotation. -/
private theorem toVec_inversion_coe (w : ℂ) : toVec (inversion w) = rot (vec w) := by
  obtain rfl | hw := eq_or_ne w 0
  · rw [inversion_zero]
    ext i
    change (!₂[0, 0, 1] : ℝ³) i = _
    fin_cases i <;> simp [rot, vec]
  · have h1 := Complex.normSq_pos.2 hw
    have h2 := (normSq_add_one_pos w).ne'
    have h3 : (Complex.normSq w)⁻¹ + 1 ≠ 0 := by positivity
    rw [inversion_coe hw]
    change vec w⁻¹ = _
    ext i
    fin_cases i
    all_goals
      simp [rot, vec]
      field_simp
      ring

private theorem contDiff_vec : ContDiff ℝ C^∞ vec := by
  have h1 : ContDiff ℝ C^∞ fun z : ℂ => Complex.normSq z := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have h2 (z : ℂ) := (normSq_add_one_pos z).ne'
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.mul Complex.reCLM.contDiff).div (h1.add contDiff_const) h2
  · exact (contDiff_const.mul Complex.imCLM.contDiff).div (h1.add contDiff_const) h2
  · exact (h1.sub contDiff_const).div (h1.add contDiff_const) h2

private theorem contDiff_rot : ContDiff ℝ C^∞ rot := by
  refine contDiff_euclidean.2 fun i => ?_
  have h (i : Fin 3) : ContDiff ℝ C^∞ fun x : ℝ³ => x i := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  fin_cases i
  exacts [h 0, (h 1).neg, (h 2).neg]

private theorem contMDiff_toVec : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ³) C^∞ toVec := by
  refine contMDiff_iff.2 ⟨contDiff_vec.contMDiff, ?_⟩
  simp only [toVec_inversion_coe]
  exact (contDiff_rot.comp contDiff_vec).contMDiff

/-! ### The inverse map -/

private theorem coord_vec (z : ℂ) : coord (vec z) = z := by
  have h := (normSq_add_one_pos z).ne'
  have h1 : 1 - (Complex.normSq z - 1) / (Complex.normSq z + 1) = 2 / (Complex.normSq z + 1) := by
    field_simp
    ring
  apply Complex.ext
  · change 2 * z.re / (Complex.normSq z + 1) /
      (1 - (Complex.normSq z - 1) / (Complex.normSq z + 1)) = _
    rw [h1]
    field_simp
  · change 2 * z.im / (Complex.normSq z + 1) /
      (1 - (Complex.normSq z - 1) / (Complex.normSq z + 1)) = _
    rw [h1]
    field_simp

private theorem ofVec_toVec (p : OnePoint ℂ) : ofVec (toVec p) = p := by
  induction p using OnePoint.rec with
  | infty => exact ite_eq_left rfl
  | coe z =>
    have h := (normSq_add_one_pos z).ne'
    refine (ite_eq_right fun h1 => ?_).trans (congrArg _ (coord_vec z))
    have h2 : (Complex.normSq z - 1) / (Complex.normSq z + 1) = 1 := h1
    rw [div_eq_one_iff_eq h] at h2
    linarith

private theorem normSq_coord {x : ℝ³} (hx : x ∈ Metric.sphere (0 : ℝ³) 1) (h : x 2 ≠ 1) :
    Complex.normSq (coord x) = (1 + x 2) / (1 - x 2) := by
  have h1 : 1 - x 2 ≠ 0 := sub_ne_zero.2 h.symm
  rw [Complex.normSq_apply]
  change x 0 / (1 - x 2) * (x 0 / (1 - x 2)) + x 1 / (1 - x 2) * (x 1 / (1 - x 2)) = _
  field_simp
  linear_combination mem_sphere_iff.1 hx

private theorem toVec_ofVec {x : ℝ³} (hx : x ∈ Metric.sphere (0 : ℝ³) 1) :
    toVec (ofVec x) = x := by
  by_cases h : x 2 = 1
  · have h1 := mem_sphere_iff.1 hx
    rw [h] at h1
    have h2 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h3 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    rw [ofVec, ite_eq_left h]
    ext i
    fin_cases i
    exacts [h2.symm, h3.symm, h.symm]
  · have h1 : 1 - x 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have h2 : Complex.normSq (coord x) + 1 = 2 / (1 - x 2) := by
      rw [normSq_coord hx h]
      field_simp
      ring
    rw [ofVec, ite_eq_right h]
    ext i
    fin_cases i
    · change 2 * (x 0 / (1 - x 2)) / (Complex.normSq (coord x) + 1) = x 0
      rw [h2]
      field_simp
    · change 2 * (x 1 / (1 - x 2)) / (Complex.normSq (coord x) + 1) = x 1
      rw [h2]
      field_simp
    · change (Complex.normSq (coord x) - 1) / (Complex.normSq (coord x) + 1) = x 2
      rw [h2, normSq_coord hx h]
      field_simp
      ring

private theorem rot_mem_sphere {x : ℝ³} (hx : x ∈ Metric.sphere (0 : ℝ³) 1) :
    rot x ∈ Metric.sphere (0 : ℝ³) 1 := by
  rw [mem_sphere_iff] at hx ⊢
  change x 0 ^ 2 + (-x 1) ^ 2 + (-x 2) ^ 2 = 1
  linear_combination hx

/-- The inverse map in the coordinate `w = 1 / z`. -/
private theorem ofVec_eq_inversion {x : ℝ³} (hx : x ∈ Metric.sphere (0 : ℝ³) 1) (h : x 2 ≠ -1) :
    ofVec x = inversion (coord (rot x)) := by
  have h1 : ofVec (rot x) = coord (rot x) := ite_eq_right fun h' => h (neg_eq_iff_eq_neg.1 h')
  have h2 : toVec (inversion (coord (rot x))) = x := by
    rw [toVec_inversion_coe]
    have h3 : vec (coord (rot x)) = rot x := by
      refine Eq.trans ?_ (toVec_ofVec (rot_mem_sphere hx))
      rw [h1]
      rfl
    rw [h3]
    ext i
    fin_cases i
    exacts [rfl, neg_neg _, neg_neg _]
  rw [← ofVec_toVec (inversion _), h2]

private theorem contDiffAt_coord {x : ℝ³} (h : x 2 ≠ 1) : ContDiffAt ℝ C^∞ coord x := by
  have h1 (i : Fin 3) : ContDiffAt ℝ C^∞ (fun x : ℝ³ => x i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have h2 : (1 : ℝ) - x 2 ≠ 0 := sub_ne_zero.2 h.symm
  have h3 : ContDiffAt ℝ C^∞ (fun x : ℝ³ => (x 0 / (1 - x 2), x 1 / (1 - x 2))) x :=
    ((h1 0).div (contDiffAt_const.sub (h1 2)) h2).prodMk
      ((h1 1).div (contDiffAt_const.sub (h1 2)) h2)
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x h3

private theorem fact_finrank : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨by simp⟩

private theorem contMDiff_ofVec :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) C^∞ fun x : Metric.sphere (0 : ℝ³) 1 => ofVec x := by
  have := fact_finrank
  intro x
  have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ³) C^∞ ((↑) : Metric.sphere (0 : ℝ³) 1 → ℝ³) x :=
    contMDiff_coe_sphere x
  have h2 : Continuous fun x : Metric.sphere (0 : ℝ³) 1 => (x : ℝ³) 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtypeVal
  by_cases h : (x : ℝ³) 2 = 1
  · have h3 : (x : ℝ³) 2 ≠ -1 := by rw [h]; norm_num
    have h4 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) C^∞
        (fun x : Metric.sphere (0 : ℝ³) 1 => coord (rot x)) x :=
      ((contDiffAt_coord (x := rot x) fun h' => h3 (neg_eq_iff_eq_neg.1 h')).comp (x : ℝ³)
        contDiff_rot.contDiffAt).contMDiffAt.comp x h1
    refine ((contMDiff_inversion_coe ℝ C^∞ _).comp x h4).congr_of_eventuallyEq ?_
    filter_upwards [h2.continuousAt.eventually_ne h3] with y hy
    exact ofVec_eq_inversion y.2 hy
  · refine ((contMDiff_coe ℝ C^∞ _).comp x
      ((contDiffAt_coord h).contMDiffAt.comp x h1)).congr_of_eventuallyEq ?_
    filter_upwards [h2.continuousAt.eventually_ne h] with y hy
    exact ite_eq_right hy

/-! ### The diffeomorphism -/

/-- **The Riemann sphere is diffeomorphic to the unit sphere in `ℝ³`**, by the inverse of the
stereographic projection from the north pole `(0, 0, 1)`. -/
noncomputable def diffeomorphSphere :
    OnePoint ℂ ≃ₘ^C^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun p := ⟨toVec p, toVec_mem_sphere p⟩
  invFun x := ofVec x
  left_inv := ofVec_toVec
  right_inv x := Subtype.ext (toVec_ofVec x.2)
  contMDiff_toFun :=
    have := fact_finrank
    contMDiff_toVec.codRestrict_sphere toVec_mem_sphere
  contMDiff_invFun := contMDiff_ofVec

theorem diffeomorphSphere_infty : (diffeomorphSphere ∞ : ℝ³) = !₂[0, 0, 1] := rfl

theorem diffeomorphSphere_coe (z : ℂ) : (diffeomorphSphere z : ℝ³) =
    !₂[2 * z.re / (Complex.normSq z + 1), 2 * z.im / (Complex.normSq z + 1),
      (Complex.normSq z - 1) / (Complex.normSq z + 1)] := rfl

/-- The inverse map is the stereographic projection `z = (x₀ + i x₁) / (1 - x₂)`. -/
theorem diffeomorphSphere_symm_apply {x : Metric.sphere (0 : ℝ³) 1} (h : (x : ℝ³) 2 ≠ 1) :
    diffeomorphSphere.symm x =
      ((⟨(x : ℝ³) 0 / (1 - (x : ℝ³) 2), (x : ℝ³) 1 / (1 - (x : ℝ³) 2)⟩ : ℂ) : OnePoint ℂ) :=
  ite_eq_right h

end RiemannSphere
