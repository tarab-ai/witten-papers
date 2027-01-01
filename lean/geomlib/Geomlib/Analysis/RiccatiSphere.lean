/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.RiccatiTrace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Module

/-!
# The equation of Riccati, compared with the unit sphere

Let `S` be a symmetric solution of `S' = -(2/t) S - S² - R` on `(0, T)` with `S → 0` for `t → 0`.
If `1/t + S` is the shape operator of the distance spheres round a point, in a frame that contains
the radial direction `c`, then `S̃ = S + (1/t - cot t) (1 - c cᵀ)` is the difference to the shape
operator in the unit sphere.

## Main definitions

* `cotDefect t = 1/t - cot t`, `sphereDefect S c`: the matrix `S̃`.
* `logSphereRatio S t`: the logarithm of the quotient of the volume densities.
* `projDefect S c s = (1 + s²)⁻¹ S̃(arctan s)`.

## Main statements

* `mulVec_eq_zero_of_riccati`: if `R c = 0`, then `S c = 0`.
* `hasDerivAt_sphereDefect`: `S̃' = -2 cot t S̃ - S̃² - (R - (1 - c cᵀ))`.
* `trace_sphereDefect_nonpos`: `tr S̃ ≤ 0` for `tr R ≥ n - 1`.
* `hasDerivAt_logSphereRatio`: `tr S̃` is the derivative of `logSphereRatio S`.
* `hasDerivAt_projDefect`: in the variable `s = tan t` the equation of `S̃` is the equation of the
  comparison with the Euclidean space, with the curvature term `(1 + s²)⁻² (R - (1 - c cᵀ))`.
-/

open MeasureTheory Set Filter Finset Matrix
open scoped Topology

/-- A function with limit `0` at `0` and nonnegative derivative is nonnegative. -/
private theorem nonneg_of_deriv_nonneg {T : ℝ} {f f' : ℝ → ℝ} (h0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hf : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Ioo 0 T, 0 ≤ f' t) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : 0 ≤ f t := by
  have h1 : MonotoneOn f (Ioo 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 T)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ioo] at ht
      exact (hf t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at ht
      rw [(hf t ht).deriv]
      exact hf' t ht
  refine le_of_tendsto h0 ?_
  filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
  exact h1 ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le

/-- A function that is continuous on `(0, T)` and has a limit at `0` is bounded on `(0, r)` for
`r < T`. -/
private theorem exists_bound {f : ℝ → ℝ} {T r l : ℝ} (hr : r ∈ Ioo 0 T)
    (hc : ContinuousOn f (Ioo 0 T)) (h0 : Tendsto f (𝓝[>] 0) (𝓝 l)) :
    ∃ C, ∀ t ∈ Ioo 0 r, |f t| ≤ C := by
  have h1 : Tendsto f (𝓝[<] r) (𝓝 (f r)) :=
    ((hc r hr).continuousAt (Ioo_mem_nhds hr.1 hr.2)).tendsto.mono_left nhdsWithin_le_nhds
  have hc' := hc.mono (Ioo_subset_Ioo_right hr.2.le)
  have h2 := continuousOn_Icc_extendFrom_Ioo hc' h0 h1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h2
  refine ⟨C, fun t ht => ?_⟩
  have := hC t (Ioo_subset_Icc_self ht)
  rwa [extendFrom_extends hc' t ht] at this

variable {ι : Type*} [Fintype ι] {S R : ℝ → Matrix ι ι ℝ} {T : ℝ} {c : ι → ℝ}

/-- **The kernel of the solution.** A vector `c` with `R c = 0` for all times is in the kernel of
the solution `S` of the equation of Riccati, too. -/
theorem mulVec_eq_zero_of_riccati (hS : ∀ t ∈ Ioo 0 T, ∀ i j,
      HasDerivAt (fun t => S t i j) (-(2 / t) * S t i j - (S t * S t) i j - R t i j) t)
    (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) (hR : ∀ t ∈ Ioo 0 T, R t *ᵥ c = 0)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : S t *ᵥ c = 0 := by
  let y : ι → ℝ → ℝ := fun i t => t ^ 2 * ∑ j, S t i j * c j
  have hy : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (y i) (-∑ k, S t i k * y k t) t := by
    intro t ht i
    have h1 : HasDerivAt (fun t => ∑ j, S t i j * c j)
        (∑ j, (-(2 / t) * S t i j - (S t * S t) i j - R t i j) * c j) t :=
      HasDerivAt.fun_sum fun j _ => (hS t ht i j).mul_const _
    refine ((hasDerivAt_pow 2 t).fun_mul h1).congr_deriv ?_
    have h2 : ∑ j, R t i j * c j = 0 := congrFun (hR t ht) i
    have h3 : ∑ j, (S t * S t) i j * c j = ∑ k, S t i k * ∑ j, S t k j * c j :=
      (congrFun (Matrix.mulVec_mulVec c (S t) (S t)) i).symm
    have h4 : ∑ k, S t i k * y k t = t ^ 2 * ∑ k, S t i k * ∑ j, S t k j * c j := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by simp only [y]; ring
    simp only [sub_mul, sum_sub_distrib, h2, h3, h4, mul_assoc, ← mul_sum]
    have := ht.1.ne'
    push_cast
    field_simp
    ring
  let σ : ℝ → ℝ := fun t => ∑ i, ∑ j, S t i j ^ 2
  have hσc : ContinuousOn σ (Ioo 0 T) := continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ =>
      ContinuousOn.pow (fun t ht => (hS t ht i j).continuousAt.continuousWithinAt) 2
  have hσ0 : Tendsto σ (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ => (h0 i j).pow 2
  obtain ⟨r, hr⟩ := exists_between ht.2
  obtain ⟨C, hC⟩ := exists_bound ⟨ht.1.trans hr.1, hr.2⟩ hσc hσ0
  let N : ℝ → ℝ := fun t => ∑ i, y i t ^ 2
  have hN : ∀ t ∈ Ioo 0 r, 0 ≤ -(Real.exp (-(1 + C) * t) * N t) := by
    intro s hs
    refine nonneg_of_deriv_nonneg (T := r) (f := fun t => -(Real.exp (-(1 + C) * t) * N t))
      (f' := fun t => Real.exp (-(1 + C) * t) * ((1 + C) * N t +
        2 * ∑ i, y i t * ∑ k, S t i k * y k t)) ?_ (fun t ht => ?_) (fun t ht => ?_) hs
    · have h1 : ∀ i, Tendsto (y i) (𝓝[>] 0) (𝓝 0) := fun i => by
        have h2 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) :=
          ((continuous_pow 2).tendsto' (0 : ℝ) 0 (by simp)).mono_left nhdsWithin_le_nhds
        simpa using h2.mul (tendsto_finsetSum univ fun j _ => (h0 i j).mul_const (c j))
      have h3 : Continuous fun t => Real.exp (-(1 + C) * t) := by fun_prop
      simpa using (((h3.tendsto 0).mono_left nhdsWithin_le_nhds).mul
        (tendsto_finsetSum univ fun i _ => (h1 i).pow 2)).neg
    · have hd : HasDerivAt N (∑ i, 2 * y i t * -∑ k, S t i k * y k t) t :=
        HasDerivAt.fun_sum fun i _ => by
          simpa using (hy t ⟨ht.1, ht.2.trans hr.2⟩ i).fun_pow 2
      have he : HasDerivAt (fun t => Real.exp (-(1 + C) * t))
          (Real.exp (-(1 + C) * t) * -(1 + C)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-(1 + C))).exp
      refine (he.fun_mul hd).fun_neg.congr_deriv ?_
      have h1 : ∑ i, 2 * y i t * -∑ k, S t i k * y k t =
          -(2 * ∑ i, y i t * ∑ k, S t i k * y k t) := by
        rw [mul_sum, ← sum_neg_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [h1]
      ring
    · refine mul_nonneg (Real.exp_pos _).le ?_
      have h1 : ∀ i, (∑ k, S t i k * y k t) ^ 2 ≤ (∑ k, S t i k ^ 2) * N t := fun i =>
        sum_mul_sq_le_sq_mul_sq _ _ _
      have h2 : ∀ i, -(y i t ^ 2 + (∑ k, S t i k ^ 2) * N t) ≤
          2 * (y i t * ∑ k, S t i k * y k t) := fun i => by
        nlinarith [h1 i, sq_nonneg (y i t + ∑ k, S t i k * y k t)]
      have h3 := sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
      rw [sum_neg_distrib, sum_add_distrib, ← sum_mul, ← mul_sum] at h3
      have h4 : σ t ≤ C := (le_abs_self _).trans (hC t ht)
      have h5 : 0 ≤ N t := sum_nonneg fun i _ => sq_nonneg _
      have h6 := mul_le_mul_of_nonneg_right h4 h5
      change -(N t + σ t * N t) ≤ _ at h3
      linarith
  have h1 : N t = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun i _ => sq_nonneg _)
    exact nonpos_of_mul_nonpos_right (neg_nonneg.1 (hN t ⟨ht.1, hr.1⟩)) (Real.exp_pos _)
  funext i
  have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (y i t)).1 h1 i (mem_univ i)
  have h3 : t ^ 2 * ∑ j, S t i j * c j = 0 := pow_eq_zero_iff two_ne_zero |>.1 h2
  exact (mul_eq_zero.1 h3).resolve_left (pow_pos ht.1 2).ne'

/-! ### The comparison with the unit sphere -/

section sphere

open Real

/-- `1/t - cot t`: the difference of the principal curvatures of the distance spheres in the
Euclidean space and in the unit sphere. -/
noncomputable def cotDefect (t : ℝ) : ℝ := 1 / t - cos t / sin t

theorem hasDerivAt_cotDefect {t : ℝ} (h0 : t ≠ 0) (hs : sin t ≠ 0) :
    HasDerivAt cotDefect (1 - 1 / t ^ 2 + (cos t / sin t) ^ 2) t := by
  have h1 := (hasDerivAt_inv h0).fun_sub ((hasDerivAt_cos t).fun_div (hasDerivAt_sin t) hs)
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => by simp [cotDefect])
  field_simp
  ring

/-- `0 ≤ 1/t - cot t ≤ t/2` on `(0, 1)`. -/
private theorem cotDefect_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : cotDefect t ∈ Icc 0 (t / 2) := by
  have h0 := ht.1
  have hπ := two_le_pi
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi h0 (by linarith [ht.2])
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, by linarith [ht.2]⟩
  have h1 : t * cos t ≤ sin t := by
    have := lt_tan h0 (by linarith [ht.2])
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at this
    exact this.le
  have h2 := one_sub_sq_div_two_le_cos (x := t)
  have h3 := sin_le h0.le
  have h4 : cotDefect t = (sin t - t * cos t) / (t * sin t) := by
    rw [cotDefect]
    field_simp
  rw [h4]
  constructor
  · exact div_nonneg (sub_nonneg.2 h1) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 h0.le, mul_nonneg (sq_nonneg t) (sub_nonneg.2 h3),
      ht.2, mul_pos h0 h0]

theorem tendsto_cotDefect : Tendsto cotDefect (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun t : ℝ => t / 2).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  · exact (cotDefect_mem ht).1
  · exact (cotDefect_mem ht).2

variable [DecidableEq ι]

/-- `S + (1/t - cot t) (1 - c cᵀ)`. If `1/t + S` is the shape operator of the distance spheres in a
frame that contains the radial direction `c`, this is the difference of the shape operator and the
shape operator `cot t` in the unit sphere. -/
noncomputable def sphereDefect (S : ℝ → Matrix ι ι ℝ) (c : ι → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  S t + cotDefect t • (1 - vecMulVec c c)

omit [Fintype ι] in
theorem isSymm_sphereDefect {t : ℝ} (h : (S t).IsSymm) : (sphereDefect S c t).IsSymm := by
  refine h.add (IsSymm.smul ?_ _)
  refine IsSymm.sub isSymm_one ?_
  ext i j
  simp [vecMulVec_apply, mul_comm]

omit [Fintype ι] in
theorem tendsto_sphereDefect (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) (i j : ι) :
    Tendsto (fun t => sphereDefect S c t i j) (𝓝[>] 0) (𝓝 0) := by
  simpa [sphereDefect] using
    (h0 i j).add (tendsto_cotDefect.mul_const ((1 - vecMulVec c c : Matrix ι ι ℝ) i j))

theorem trace_sphereDefect (hc : ∑ i, c i ^ 2 = 1) (t : ℝ) : (sphereDefect S c t).trace =
    (S t).trace + (Fintype.card ι - 1) * cotDefect t := by
  have h1 : (vecMulVec c c).trace = 1 := by
    rw [← hc]
    exact sum_congr rfl fun i _ => by simp [vecMulVec_apply, pow_two]
  rw [sphereDefect, trace_add, trace_smul, trace_sub, trace_one, h1, smul_eq_mul]
  ring

/-- **The equation of Riccati, compared with the unit sphere**: `S̃' = -2 cot t S̃ - S̃² - W` with
`W = R - (1 - c cᵀ)`. -/
theorem hasDerivAt_sphereDefect (hsymm : ∀ t ∈ Ioo 0 T, (S t).IsSymm)
    (hS : ∀ t ∈ Ioo 0 T, ∀ i j,
      HasDerivAt (fun t => S t i j) (-(2 / t) * S t i j - (S t * S t) i j - R t i j) t)
    (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) (hR : ∀ t ∈ Ioo 0 T, R t *ᵥ c = 0)
    (hc : ∑ i, c i ^ 2 = 1) {t : ℝ} (ht : t ∈ Ioo 0 T) (hπ : t < π) (i j : ι) :
    HasDerivAt (fun t => sphereDefect S c t i j)
      (-(2 * (cos t / sin t)) * sphereDefect S c t i j -
        (sphereDefect S c t * sphereDefect S c t) i j - (R t - (1 - vecMulVec c c)) i j) t := by
  have hs := (sin_pos_of_pos_of_lt_pi ht.1 hπ).ne'
  have h1 := (hS t ht i j).fun_add ((hasDerivAt_cotDefect ht.1.ne' hs).mul_const
    ((1 - vecMulVec c c : Matrix ι ι ℝ) i j))
  refine h1.congr_deriv ?_
  have hSc := mulVec_eq_zero_of_riccati hS h0 hR ht
  have hSc' : c ᵥ* S t = 0 := by rw [← mulVec_transpose, (hsymm t ht).eq, hSc]
  have hcc : c ⬝ᵥ c = 1 := by
    rw [← hc]
    exact sum_congr rfl fun i _ => (pow_two _).symm
  have e1 : S t * vecMulVec c c = 0 := by rw [mul_vecMulVec, hSc, zero_vecMulVec]
  have e2 : vecMulVec c c * S t = 0 := by rw [vecMulVec_mul, hSc', vecMulVec_zero]
  have e3 : vecMulVec c c * vecMulVec c c = vecMulVec c c := by
    rw [vecMulVec_mul_vecMulVec, hcc]
    simp
  have e4 : sphereDefect S c t * sphereDefect S c t = S t * S t + (2 * cotDefect t) • S t +
      cotDefect t ^ 2 • (1 - vecMulVec c c) := by
    simp only [sphereDefect, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, e1, e2, e3, sub_zero,
      sub_self, smul_zero]
    module
  rw [e4]
  simp only [sphereDefect, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [cotDefect]
  have := ht.1.ne'
  field_simp
  ring

/-- **The mean curvature of the distance spheres is at most that in the unit sphere**, if the trace
of `R`, the Ricci curvature, is at least `n - 1`. -/
theorem trace_sphereDefect_nonpos (hsymm : ∀ t ∈ Ioo 0 T, (S t).IsSymm)
    (hS : ∀ t ∈ Ioo 0 T, ∀ i j,
      HasDerivAt (fun t => S t i j) (-(2 / t) * S t i j - (S t * S t) i j - R t i j) t)
    (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) (hR : ∀ t ∈ Ioo 0 T, R t *ᵥ c = 0)
    (hc : ∑ i, c i ^ 2 = 1) (hRic : ∀ t ∈ Ioo 0 T, (Fintype.card ι - 1 : ℝ) ≤ (R t).trace)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hπ : t < π) : (sphereDefect S c t).trace ≤ 0 := by
  have hd : ∀ t ∈ Ioo 0 (min T π), HasDerivAt (fun t => (sphereDefect S c t).trace)
      (-(2 * (cos t / sin t)) * (sphereDefect S c t).trace -
        (∑ i, ∑ j, sphereDefect S c t i j ^ 2 + ((R t).trace - (Fintype.card ι - 1)))) t := by
    intro t ht
    have ht' : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hasDerivAt_sphereDefect hsymm hS h0
      hR hc ht' (ht.2.trans_le (min_le_right _ _)) i i).congr_deriv ?_
    have h1 : ∑ i, (sphereDefect S c t * sphereDefect S c t) i i =
        ∑ i, ∑ j, sphereDefect S c t i j ^ 2 := sum_congr rfl fun i _ => by
      rw [Matrix.mul_apply]
      exact sum_congr rfl fun j _ => by
        rw [(isSymm_sphereDefect (hsymm t ht')).apply, pow_two]
    have h2 : ∑ i, (R t - (1 - vecMulVec c c)) i i = (R t).trace - (Fintype.card ι - 1) := by
      have h3 : (vecMulVec c c).trace = 1 := by
        rw [← hc]
        exact sum_congr rfl fun i _ => by simp [vecMulVec_apply, pow_two]
      change (R t - (1 - vecMulVec c c)).trace = _
      rw [trace_sub, trace_sub, trace_one, h3]
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, h1, h2, sub_sub]
    rfl
  have h1 : 0 ≤ -(sin t ^ 2 * (sphereDefect S c t).trace) := by
    refine nonneg_of_deriv_nonneg (f := fun t => -(sin t ^ 2 * (sphereDefect S c t).trace))
      (f' := fun t => sin t ^ 2 * (∑ i, ∑ j, sphereDefect S c t i j ^ 2 +
        ((R t).trace - (Fintype.card ι - 1)))) ?_ (fun t ht => ?_) (fun t ht => ?_)
      ⟨ht.1, lt_min ht.2 hπ⟩
    · have h2 : Tendsto (fun t => sin t ^ 2) (𝓝[>] 0) (𝓝 0) :=
        ((by fun_prop : Continuous fun t => sin t ^ 2).tendsto' 0 0 (by simp)).mono_left
          nhdsWithin_le_nhds
      have h3 : Tendsto (fun t => (sphereDefect S c t).trace) (𝓝[>] 0) (𝓝 0) := by
        simpa [Matrix.trace] using tendsto_finsetSum univ fun i _ => tendsto_sphereDefect h0 i i
      simpa using (h2.mul h3).neg
    · have hs := (sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_le (min_le_right _ _))).ne'
      refine (((hasDerivAt_sin t).fun_pow 2).fun_mul (hd t ht)).fun_neg.congr_deriv ?_
      push_cast
      field_simp
      ring
    · exact mul_nonneg (sq_nonneg _) (add_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
        sq_nonneg _) (sub_nonneg.2 (hRic t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)))
  exact nonpos_of_mul_nonpos_right (neg_nonneg.1 h1)
    (pow_pos (sin_pos_of_pos_of_lt_pi ht.1 hπ) 2)

/-- The logarithm of the quotient of the volume density at the distance `t` and the volume density
of the unit sphere. -/
noncomputable def logSphereRatio (S : ℝ → Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..t, (S u).trace) + (Fintype.card ι - 1) * log (t / sin t)

theorem hasDerivAt_logSphereRatio (hS : ∀ i j, ContinuousOn (fun t => S t i j) (Ioo 0 T))
    (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) (hc : ∑ i, c i ^ 2 = 1) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (hπ : t < π) :
    HasDerivAt (logSphereRatio S) (sphereDefect S c t).trace t := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 hπ
  have hSc : ContinuousOn (fun t => (S t).trace) (Ioo 0 T) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuousOn_finsetSum _ fun i _ => hS i i
  have hS0 : Tendsto (fun t => (S t).trace) (𝓝[>] 0) (𝓝 0) := by
    simpa [Matrix.trace] using tendsto_finsetSum univ fun i _ => h0 i i
  have h1 : HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, (S u).trace) (S t).trace t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_
      (hSc.continuousAt (Ioo_mem_nhds ht.1 ht.2))
    · exact intervalIntegrable_of_continuousOn_Ioc_of_tendsto ht.1
        (hSc.mono fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩)
        hS0
    · exact hSc.stronglyMeasurableAtFilter isOpen_Ioo t ht
  have h2 : HasDerivAt (fun t => log (t / sin t)) (cotDefect t) t := by
    refine (((hasDerivAt_id t).fun_div (hasDerivAt_sin t) hs.ne').log
      (div_pos ht.1 hs).ne').congr_deriv ?_
    have := ht.1.ne'
    simp only [id, cotDefect]
    field_simp
  rw [trace_sphereDefect hc]
  exact h1.fun_add (h2.const_mul _)

omit [DecidableEq ι] in
theorem tendsto_logSphereRatio (hS : ∀ i j, ContinuousOn (fun t => S t i j) (Ioo 0 T)) (hT : 0 < T)
    (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (logSphereRatio S) (𝓝[>] 0) (𝓝 0) := by
  have hSc : ContinuousOn (fun t => (S t).trace) (Ioo 0 T) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuousOn_finsetSum _ fun i _ => hS i i
  have hS0 : Tendsto (fun t => (S t).trace) (𝓝[>] 0) (𝓝 0) := by
    simpa [Matrix.trace] using tendsto_finsetSum univ fun i _ => h0 i i
  obtain ⟨C, hC⟩ := exists_bound ⟨half_pos hT, half_lt_self hT⟩ hSc hS0
  have h1 : Tendsto (fun t => ∫ u in (0 : ℝ)..t, (S u).trace) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => C * |t - 0|) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun t : ℝ => C * |t - 0|).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [Ioo_mem_nhdsGT (half_pos hT)] with t ht
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [uIoc_of_le ht.1.le] at hu
    exact hC u ⟨hu.1, hu.2.trans_lt ht.2⟩
  have h3 : Tendsto (fun t : ℝ => log (t / sin t)) (𝓝[>] 0) (𝓝 0) := by
    have h4 : Tendsto (fun t => -log (sinc t)) (𝓝[>] 0) (𝓝 0) := by
      have h5 : Tendsto sinc (𝓝[>] 0) (𝓝 1) :=
        (continuous_sinc.tendsto' 0 1 sinc_zero).mono_left nhdsWithin_le_nhds
      simpa using ((continuousAt_log one_ne_zero).tendsto.comp h5).neg
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [sinc_of_ne_zero (mem_Ioi.1 ht).ne', ← log_inv, inv_div]
  have h4 := h1.add (h3.const_mul ((Fintype.card ι : ℝ) - 1))
  simp only [mul_zero, add_zero] at h4
  exact h4

/-! ### The variable `s = tan t` -/

/-- The substitution `s = tan t` (the central projection of the sphere to its tangent space):
`(1 + s²)⁻¹ S̃(arctan s)`. -/
noncomputable def projDefect (S : ℝ → Matrix ι ι ℝ) (c : ι → ℝ) (s : ℝ) : Matrix ι ι ℝ :=
  (1 + s ^ 2)⁻¹ • sphereDefect S c (arctan s)

/-- The curvature term in the variable `s = tan t`: `(1 + s²)⁻² (R - (1 - c cᵀ))(arctan s)`. -/
noncomputable def projCurvature (R : ℝ → Matrix ι ι ℝ) (c : ι → ℝ) (s : ℝ) : Matrix ι ι ℝ :=
  ((1 + s ^ 2) ^ 2)⁻¹ • (R (arctan s) - (1 - vecMulVec c c))

theorem trace_projCurvature (hc : ∑ i, c i ^ 2 = 1) (s : ℝ) : (projCurvature R c s).trace =
    ((1 + s ^ 2) ^ 2)⁻¹ * ((R (arctan s)).trace - (Fintype.card ι - 1)) := by
  have h1 : (vecMulVec c c).trace = 1 := by
    rw [← hc]
    exact sum_congr rfl fun i _ => by simp [vecMulVec_apply, pow_two]
  rw [projCurvature, trace_smul, trace_sub, trace_sub, trace_one, h1, smul_eq_mul]

omit [Fintype ι] in
theorem isSymm_projDefect {s : ℝ} (h : (S (arctan s)).IsSymm) : (projDefect S c s).IsSymm :=
  (isSymm_sphereDefect h).smul _

private theorem tendsto_arctan_zero : Tendsto arctan (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (continuous_arctan.tendsto' 0 0 arctan_zero).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact arctan_pos.2 hs

omit [Fintype ι] in
theorem tendsto_projDefect (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) (i j : ι) :
    Tendsto (fun s => projDefect S c s i j) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Continuous fun s : ℝ => (1 + s ^ 2)⁻¹ :=
    (by fun_prop : Continuous fun s : ℝ => 1 + s ^ 2).inv₀ fun s => by positivity
  simpa [projDefect] using ((h1.tendsto 0).mono_left nhdsWithin_le_nhds).mul
    ((tendsto_sphereDefect (c := c) h0 i j).comp tendsto_arctan_zero)

/-- **The substitution `s = tan t`** turns the equation of Riccati for the comparison with the unit
sphere into the equation for the comparison with the Euclidean space. -/
theorem hasDerivAt_projDefect (hsymm : ∀ t ∈ Ioo 0 T, (S t).IsSymm)
    (hS : ∀ t ∈ Ioo 0 T, ∀ i j,
      HasDerivAt (fun t => S t i j) (-(2 / t) * S t i j - (S t * S t) i j - R t i j) t)
    (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) (hR : ∀ t ∈ Ioo 0 T, R t *ᵥ c = 0)
    (hc : ∑ i, c i ^ 2 = 1) {s : ℝ} (hs : 0 < s) (hsT : arctan s < T) (i j : ι) :
    HasDerivAt (fun s => projDefect S c s i j)
      (-(2 / s) * projDefect S c s i j - (projDefect S c s * projDefect S c s) i j -
        projCurvature R c s i j) s := by
  have hq : 0 < 1 + s ^ 2 := by positivity
  have h1 := (hasDerivAt_sphereDefect hsymm hS h0 hR hc ⟨arctan_pos.2 hs, hsT⟩
    (by linarith [arctan_lt_pi_div_two s, pi_pos]) i j).comp s (hasDerivAt_arctan s)
  have h2 : HasDerivAt (fun s : ℝ => (1 + s ^ 2)⁻¹) (-(2 * s) / (1 + s ^ 2) ^ 2) s := by
    simpa using ((hasDerivAt_pow 2 s).const_add 1).fun_inv hq.ne'
  have h3 : cos (arctan s) / sin (arctan s) = 1 / s := by
    rw [← inv_div, ← tan_eq_sin_div_cos, tan_arctan, one_div]
  refine (h2.fun_mul h1).congr_deriv ?_
  have h4 : (projDefect S c s * projDefect S c s) i j =
      ((1 + s ^ 2) ^ 2)⁻¹ * (sphereDefect S c (arctan s) * sphereDefect S c (arctan s)) i j := by
    simp only [projDefect, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, pow_two (1 + s ^ 2)]
  rw [h3, h4]
  simp only [projDefect, projCurvature, Matrix.smul_apply, smul_eq_mul, Function.comp_apply]
  field_simp
  ring

/-- The integral of the trace is the logarithm of the quotient of the volume densities. -/
theorem integral_trace_projDefect (hS : ∀ i j, ContinuousOn (fun t => S t i j) (Ioo 0 T))
    (h0 : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)) (hc : ∑ i, c i ^ 2 = 1) {s : ℝ}
    (hs : 0 < s) (hsT : arctan s < T) :
    ∫ u in (0 : ℝ)..s, (projDefect S c u).trace = logSphereRatio S (arctan s) := by
  have hmem : ∀ u ∈ Ioc 0 s, arctan u ∈ Ioo 0 T := fun u hu =>
    ⟨arctan_pos.2 hu.1, (arctan_strictMono.monotone hu.2).trans_lt hsT⟩
  have hπ : ∀ u, arctan u < π := fun u => by linarith [arctan_lt_pi_div_two u, pi_pos]
  have hd : ∀ u ∈ Ioc 0 s, HasDerivAt (fun u => logSphereRatio S (arctan u))
      (projDefect S c u).trace u := fun u hu => by
    refine ((hasDerivAt_logSphereRatio hS h0 hc (hmem u hu) (hπ u)).comp u
      (hasDerivAt_arctan u)).congr_deriv ?_
    rw [projDefect, trace_smul, smul_eq_mul, one_div, mul_comm]
  have hT : 0 < T := (arctan_pos.2 hs).trans hsT
  have hcont : ContinuousOn (fun u => (projDefect S c u).trace) (Ioc 0 s) := by
    have h1 : ContinuousOn (fun t => (sphereDefect S c t).trace) (Ioo 0 T ∩ Iio π) := by
      have h2 : ContinuousOn cotDefect (Ioo 0 T ∩ Iio π) := fun t ht =>
        (hasDerivAt_cotDefect ht.1.1.ne'
          (sin_pos_of_pos_of_lt_pi ht.1.1 ht.2).ne').continuousAt.continuousWithinAt
      simp only [trace_sphereDefect hc]
      refine ContinuousOn.add ?_ (continuousOn_const.mul h2)
      simp only [Matrix.diag_apply]
      exact (continuousOn_finsetSum _ fun i _ => hS i i).mono inter_subset_left
    have h3 : Continuous fun s : ℝ => (1 + s ^ 2)⁻¹ :=
      (by fun_prop : Continuous fun s : ℝ => 1 + s ^ 2).inv₀ fun s => by positivity
    simp only [projDefect, trace_smul, smul_eq_mul]
    exact h3.continuousOn.mul (h1.comp continuous_arctan.continuousOn fun u hu =>
      ⟨hmem u hu, hπ u⟩)
  have h1 : Tendsto (fun u => (projDefect S c u).trace) (𝓝[>] 0) (𝓝 0) := by
    simpa [Matrix.trace] using tendsto_finsetSum univ fun i _ => tendsto_projDefect (c := c) h0 i i
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs
    (fun u hu => hd u (Ioo_subset_Ioc_self hu))
    (intervalIntegrable_of_continuousOn_Ioc_of_tendsto hs hcont h1)
    ((tendsto_logSphereRatio hS hT h0).comp tendsto_arctan_zero)
    ((hd s (right_mem_Ioc.2 hs)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds), sub_zero]

end sphere
