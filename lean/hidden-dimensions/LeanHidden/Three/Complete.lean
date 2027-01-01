/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Three.Kernel
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Three points: the functions `F_k` are complete

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns cryptography
or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 5.3, Proposition 5.5, the expansion with
respect to the `F_k`.

The functions `sin (β_k r)` with `tan β_k = β_k` are the eigenfunctions of `-φ''` on `(0, 1)` with
`φ(0) = 0` and `φ'(1) = φ(1)`. The proof writes the inverse of `-φ'' + φ` as an integral operator
with a continuous symmetric kernel, that is as a compact self-adjoint operator on `L²(0, 1)`, and
uses the spectral theorem.

## Main statements

* `ThreePoints.complete_F`: a function in `L²(3r² dr)` that is orthogonal to all `F_k` is zero.
* `ThreePoints.hasSum_coeff`: Parseval's formula.
* `ThreePoints.tendsto_expansion`, `ThreePoints.tendsto_series_kernel`: the expansions of a function
  and of the kernel converge in `L²(3r² dr)`.
* `ThreePoints.hasSum_energy`: Parseval's formula for the derivatives.
-/

open MeasureTheory Filter Set Real MetricMeasure
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace ThreePoints

section

/-! ### The Green operator -/

/-- The Green function of `-W'' + W = φ`, `W(0) = 0`, `W'(1) = W(1)` on `(0, 1)`. -/
noncomputable def green (x y : ℝ) : ℝ := sinh (min x y) * exp (max x y)

theorem green_comm (x y : ℝ) : green x y = green y x := by
  rw [green, green, min_comm, max_comm]

theorem continuous_green : Continuous fun p : ℝ × ℝ => green p.1 p.2 := by
  unfold green
  fun_prop

/-- The solution of the boundary value problem. -/
noncomputable def greenFun (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  exp x * (∫ y in (0 : ℝ)..x, sinh y * φ y) + sinh x * ∫ y in x..1, exp y * φ y

theorem integral_green {φ : ℝ → ℝ} (hφ : Continuous φ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..1, green x y * φ y = greenFun φ x := by
  have hc : Continuous fun y => green x y * φ y :=
    (continuous_green.comp (Continuous.prodMk_right x)).mul hφ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x 1), greenFun, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1
  · refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.1] at hy
    simp only [green, min_eq_right hy.2, max_eq_left hy.2]
    ring
  · refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.2] at hy
    simp only [green, min_eq_left hy.1, max_eq_right hy.1]
    ring

section ode

variable {φ : ℝ → ℝ} (hφ : Continuous φ)
include hφ

private theorem hasDerivAt_integral_sinh (x : ℝ) :
    HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, sinh y * φ y) (sinh x * φ x) x :=
  intervalIntegral.integral_hasDerivAt_right (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.stronglyMeasurableAtFilter (by fun_prop) _ _)
    (Continuous.continuousAt (by fun_prop))

private theorem hasDerivAt_integral_exp (x : ℝ) :
    HasDerivAt (fun x => ∫ y in x..1, exp y * φ y) (-(exp x * φ x)) x :=
  intervalIntegral.integral_hasDerivAt_left (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.stronglyMeasurableAtFilter (by fun_prop) _ _)
    (Continuous.continuousAt (by fun_prop))

/-- The derivative of `greenFun φ`. -/
private noncomputable def greenDeriv (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  exp x * (∫ y in (0 : ℝ)..x, sinh y * φ y) + cosh x * ∫ y in x..1, exp y * φ y

private theorem hasDerivAt_greenFun (x : ℝ) : HasDerivAt (greenFun φ) (greenDeriv φ x) x := by
  refine (((hasDerivAt_exp x).mul (hasDerivAt_integral_sinh hφ x)).add
    ((hasDerivAt_sinh x).mul (hasDerivAt_integral_exp hφ x))).congr_deriv ?_
  simp only [greenDeriv]
  ring

private theorem hasDerivAt_greenDeriv (x : ℝ) :
    HasDerivAt (greenDeriv φ) (greenFun φ x - φ x) x := by
  refine (((hasDerivAt_exp x).mul (hasDerivAt_integral_sinh hφ x)).add
    ((hasDerivAt_cosh x).mul (hasDerivAt_integral_exp hφ x))).congr_deriv ?_
  have h1 : exp x * (cosh x - sinh x) = 1 := by rw [cosh_sub_sinh, ← exp_add]; simp
  simp only [greenFun]
  linear_combination (-(φ x)) * h1

/-- **The eigenfunctions of the Green operator** are the multiples of `sin (β_k x)` and `x`. -/
theorem exists_eq_sineFun {lam : ℝ} (h : ∀ x ∈ Icc (0 : ℝ) 1, φ x = lam * greenFun φ x) :
    ∃ (k : ℕ) (c : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, φ x = c * sineFun (tanRoot k) x := by
  set W := fun x => lam * greenFun φ x
  set V := fun x => lam * greenDeriv φ x
  have hW (x : ℝ) : HasDerivAt W (V x) x := (hasDerivAt_greenFun hφ x).const_mul lam
  have hV (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivAt V ((1 - lam) * W x) x := by
    refine ((hasDerivAt_greenDeriv hφ x).const_mul lam).congr_deriv ?_
    rw [h x hx]
    ring
  have hW0 : W 0 = 0 := by simp [W, greenFun]
  have hV1 : V 1 = W 1 := by simp [W, V, greenFun, greenDeriv]
  -- the general solution of the differential equation
  have key (S C : ℝ → ℝ) (hS : ∀ x, HasDerivAt S (C x) x)
      (hC : ∀ x, HasDerivAt C ((1 - lam) * S x) x) (hS0 : S 0 = 0) (hC0 : C 0 = 1)
      (hSC : ∀ x, C x ^ 2 - (1 - lam) * S x ^ 2 = 1) :
      ∀ x ∈ Icc (0 : ℝ) 1, W x = V 0 * S x ∧ V x = V 0 * C x := by
    have e1 : ∀ x ∈ Icc (0 : ℝ) 1, W x * C x - V x * S x = 0 := by
      have h1 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
          HasDerivAt (fun x => W x * C x - V x * S x) 0 x := by
        refine (((hW x).mul (hC x)).sub ((hV x hx).mul (hS x))).congr_deriv ?_
        ring
      intro x hx
      have := constant_of_has_deriv_right_zero
        (fun x hx => (h1 x hx).continuousAt.continuousWithinAt)
        (fun x hx => (h1 x (Ico_subset_Icc_self hx)).hasDerivWithinAt) x hx
      rw [this, hW0, hS0]
      ring
    have e2 : ∀ x ∈ Icc (0 : ℝ) 1, V x * C x - (1 - lam) * (W x * S x) = V 0 := by
      have h1 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
          HasDerivAt (fun x => V x * C x - (1 - lam) * (W x * S x)) 0 x := by
        refine (((hV x hx).mul (hC x)).sub (((hW x).mul (hS x)).const_mul (1 - lam))).congr_deriv ?_
        ring
      intro x hx
      have := constant_of_has_deriv_right_zero
        (fun x hx => (h1 x hx).continuousAt.continuousWithinAt)
        (fun x hx => (h1 x (Ico_subset_Icc_self hx)).hasDerivWithinAt) x hx
      rw [this, hS0, hC0]
      ring
    intro x hx
    have h3 := e1 x hx
    have h4 := e2 x hx
    have h5 := hSC x
    constructor
    · linear_combination C x * h3 + S x * h4 - W x * h5
    · linear_combination C x * h4 + (1 - lam) * S x * h3 - V x * h5
  have one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hzero (h0 : V 0 = 0) {S : ℝ → ℝ} (h1 : ∀ x ∈ Icc (0 : ℝ) 1, W x = V 0 * S x) :
      ∃ (k : ℕ) (c : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, φ x = c * sineFun (tanRoot k) x := by
    refine ⟨0, 0, fun x hx => ?_⟩
    rw [zero_mul, h x hx]
    change W x = 0
    rw [h1 x hx, h0, zero_mul]
  rcases le_or_gt 1 lam with hl | hl
  · -- trigonometric functions
    set b := √(lam - 1)
    have hb : b ^ 2 = lam - 1 := sq_sqrt (by linarith)
    have h1 := key (sineFun b) (fun x => cos (b * x)) (hasDerivAt_sineFun b)
      (fun x => (hasDerivAt_cos_mul b x).congr_deriv (by rw [hb]; ring)) (by simp [sineFun])
      (by simp) (fun x => by
        have := sq_add_sq_sineFun b x
        rw [hb] at this
        linear_combination this)
    by_cases h0 : V 0 = 0
    · exact hzero h0 fun x hx => (h1 x hx).1
    have h2 := h1 1 one_mem
    have h3 : sinc b = cos b := by
      have h4 : V 0 * cos (b * 1) = V 0 * sineFun b 1 := by rw [← h2.1, ← h2.2, hV1]
      have h5 := mul_left_cancel₀ h0 h4
      simpa [sineFun] using h5.symm
    obtain ⟨k, hk⟩ := exists_tanRoot_eq (sqrt_nonneg _) h3
    refine ⟨k, V 0, fun x hx => ?_⟩
    rw [h x hx, hk]
    exact (h1 x hx).1
  · -- hyperbolic functions
    set b := √(1 - lam)
    have hb : b ^ 2 = 1 - lam := sq_sqrt (by linarith)
    have hb0 : 0 < b := sqrt_pos.2 (by linarith)
    have hm (x : ℝ) : HasDerivAt (fun x => b * x) b x := by
      simpa using (hasDerivAt_id x).const_mul b
    have h1 := key (fun x => sinh (b * x) / b) (fun x => cosh (b * x))
      (fun x => ((hm x).sinh.div_const b).congr_deriv (by field_simp))
      (fun x => (hm x).cosh.congr_deriv (by rw [← hb]; field_simp)) (by simp) (by simp)
      (fun x => by
        have := cosh_sq (b * x)
        rw [← hb, this]
        field_simp
        ring)
    refine hzero ?_ fun x hx => (h1 x hx).1
    have h2 := h1 1 one_mem
    have h4 : V 0 * (cosh b - sinh b / b) = 0 := by
      have h5 : V 0 * cosh (b * 1) = V 0 * (sinh (b * 1) / b) := by rw [← h2.1, ← h2.2, hV1]
      rw [mul_one] at h5
      rw [mul_sub, h5, sub_self]
    refine (mul_eq_zero.1 h4).resolve_right (sub_pos.2 ?_).ne'
    rw [div_lt_iff₀ hb0]
    -- `sinh b < b cosh b`
    have h6 : StrictMonoOn (fun x => x * cosh x - sinh x) (Ici 0) := by
      have h7 (x : ℝ) : HasDerivAt (fun x => x * cosh x - sinh x) (x * sinh x) x := by
        refine (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).congr_deriv ?_
        simp only [id]
        ring
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x _ => (h7 x).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Ici, mem_Ioi] at hx
      rw [(h7 x).deriv]
      exact mul_pos hx (sinh_pos_iff.2 hx)
    have h8 := h6 (mem_Ici.2 le_rfl) (mem_Ici.2 hb0.le) hb0
    simp only [zero_mul, sinh_zero, sub_zero] at h8
    linarith

end ode

/-- The Green operator inverts `φ ↦ φ - φ''` on functions with compact support in `(0, 1)`. -/
theorem greenFun_sub_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (h0 : φ 0 = 0) (h0' : deriv φ 0 = 0)
    (h1 : φ 1 = 0) (h1' : deriv φ 1 = 0) (x : ℝ) :
    greenFun (fun x => φ x - deriv (deriv φ) x) x = φ x := by
  have hd : ContDiff ℝ 1 (deriv φ) := ((contDiff_succ_iff_deriv (n := 1)).1 hφ).2.2
  have hdd : Continuous (deriv (deriv φ)) := hd.continuous_deriv le_rfl
  have hc : Continuous (deriv φ) := hd.continuous
  have hc0 : Continuous φ := hφ.continuous
  have d1 (x : ℝ) : HasDerivAt φ (deriv φ x) x := (hφ.differentiable (by simp) x).hasDerivAt
  have d2 (x : ℝ) : HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
    (hd.differentiable (by simp) x).hasDerivAt
  have e1 : ∫ y in (0 : ℝ)..x, sinh y * (φ y - deriv (deriv φ) y) =
      cosh x * φ x - sinh x * deriv φ x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => cosh x * φ x - sinh x * deriv φ x)
      (fun y _ =>
        (((hasDerivAt_cosh y).mul (d1 y)).sub ((hasDerivAt_sinh y).mul (d2 y))).congr_deriv
        (by ring)) (Continuous.intervalIntegrable (by fun_prop) _ _), h0, h0']
    ring
  have e2 : ∫ y in x..1, exp y * (φ y - deriv (deriv φ) y) =
      -(exp x * φ x) + exp x * deriv φ x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => exp x * φ x - exp x * deriv φ x)
      (fun y _ => (((hasDerivAt_exp y).mul (d1 y)).sub ((hasDerivAt_exp y).mul (d2 y))).congr_deriv
        (by ring)) (Continuous.intervalIntegrable (by fun_prop) _ _), h1, h1']
    ring
  have h2 : exp x * (cosh x - sinh x) = 1 := by rw [cosh_sub_sinh, ← exp_add]; simp
  rw [greenFun, e1, e2]
  linear_combination φ x * h2

end

/-! ### The Green operator in `L²(0, 1)` -/

/-- The space `L²([0, 1])`. -/
private abbrev H : Type := Lp ℝ 2 (volume : Measure (Icc (0 : ℝ) 1))

private theorem inner_real (a b : ℝ) : ⟪a, b⟫ = a * b := by simp [mul_comm]

private theorem continuous_green_Icc :
    Continuous fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => green p.1 p.2 := by
  unfold green
  fun_prop

/-- The Green function on `[0, 1] × [0, 1]`. -/
private noncomputable def greenK : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun p => green p.1 p.2, continuous_green_Icc⟩

/-- `y ↦ G(x, y)`, for `x` in `[0, 1]`. -/
private noncomputable def greenC : C(Icc (0 : ℝ) 1, C(Icc (0 : ℝ) 1, ℝ)) := greenK.curry

/-- `y ↦ G(x, y)` as an element of `L²(0, 1)`. -/
private noncomputable def greenL (x : Icc (0 : ℝ) 1) : H :=
  ContinuousMap.toLp 2 volume ℝ (greenC x)

private theorem continuous_greenL : Continuous greenL :=
  (ContinuousMap.toLp 2 volume ℝ).continuous.comp greenC.continuous

private theorem exists_greenL_le : ∃ C : ℝ, ∀ x, ‖greenL x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_greenL.continuousOn (s := univ))
  exact ⟨C, fun x => hC x (mem_univ x)⟩

private theorem inner_greenL (x : Icc (0 : ℝ) 1) (g : H) :
    ⟪greenL x, g⟫ = ∫ y : Icc (0 : ℝ) 1, green x y * g y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (greenC x)] with y hy
  rw [greenL, hy, inner_real]
  rfl

/-- `g ↦ ∫ G(·, y) g(y) dy`, with values in the continuous functions. -/
private noncomputable def greenA : H →L[ℝ] BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => BoundedContinuousFunction.mkOfCompact
        ⟨fun x => ⟪greenL x, g⟫, continuous_greenL.inner continuous_const⟩
      map_add' := fun g h => by
        ext x
        simp [inner_add_right]
      map_smul' := fun c g => by
        ext x
        simp [inner_smul_right] }
    exists_greenL_le.choose fun g => by
      refine (BoundedContinuousFunction.norm_le_of_nonempty).2 fun x => ?_
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (exists_greenL_le.choose_spec x) (norm_nonneg _))

private theorem greenA_apply (g : H) (x : Icc (0 : ℝ) 1) : greenA g x = ⟪greenL x, g⟫ := rfl

private theorem isCompactOperator_greenA : IsCompactOperator greenA := by
  obtain ⟨C, hC⟩ := exists_greenL_le
  refine (isCompactOperator_iff_isCompact_closure_image_ball
    (greenA : H →ₗ[ℝ] BoundedContinuousFunction (Icc (0 : ℝ) 1) ℝ) one_pos).2 ?_
  refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 C)
    (isCompact_closedBall _ _) _ ?_ ?_
  · rintro _ x ⟨g, hg, rfl⟩
    rw [mem_ball_zero_iff] at hg
    rw [mem_closedBall_zero_iff]
    refine (norm_inner_le_norm (𝕜 := ℝ) (greenL x) g).trans ?_
    calc ‖greenL x‖ * ‖g‖ ≤ C * 1 :=
          mul_le_mul (hC x) hg.le (norm_nonneg _) ((norm_nonneg _).trans (hC x))
      _ = C := mul_one C
  · intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 (continuous_greenL.tendsto x)) ε hε] with y hy
    rintro ⟨_, g, hg, rfl⟩
    rw [mem_ball_zero_iff] at hg
    change dist ⟪greenL x, g⟫ ⟪greenL y, g⟫ < ε
    rw [Real.dist_eq, ← inner_sub_left]
    refine (abs_real_inner_le_norm (greenL x - greenL y) g).trans_lt ?_
    rw [← dist_eq_norm (greenL x) (greenL y), dist_comm]
    exact (mul_le_of_le_one_right dist_nonneg hg.le).trans_lt hy

/-- The Green operator in `L²(0, 1)`. -/
private noncomputable def greenT : H →L[ℝ] H :=
  (BoundedContinuousFunction.toLp 2 volume ℝ).comp greenA

private theorem isCompactOperator_greenT : IsCompactOperator greenT :=
  isCompactOperator_greenA.clm_comp (BoundedContinuousFunction.toLp 2 volume ℝ)

private theorem coeFn_greenT (g : H) : greenT g =ᵐ[volume] greenA g :=
  BoundedContinuousFunction.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (greenA g)

private theorem isSymmetric_greenT : (greenT : H →ₗ[ℝ] H).IsSymmetric := by
  intro f g
  have hf : Integrable f (volume : Measure (Icc (0 : ℝ) 1)) :=
    (Lp.memLp f).integrable (by norm_num)
  have hg : Integrable g (volume : Measure (Icc (0 : ℝ) 1)) :=
    (Lp.memLp g).integrable (by norm_num)
  have hi : Integrable (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 =>
      green p.1 p.2 * (g p.1 * f p.2)) (volume.prod volume) :=
    (hg.mul_prod hf).bdd_mul greenK.continuous.aestronglyMeasurable
      (.of_forall fun p => greenK.norm_coe_le_norm p)
  have h1 (u v : H) : ⟪greenT u, v⟫ =
      ∫ x : Icc (0 : ℝ) 1, ∫ y : Icc (0 : ℝ) 1, green x y * (v x * u y) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_greenT u] with x hx
    rw [hx, greenA_apply, inner_greenL, inner_real, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun y => ?_)
    ring
  change ⟪greenT f, g⟫ = ⟪f, greenT g⟫
  rw [h1, real_inner_comm, h1, integral_integral_swap hi]
  refine integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y => ?_))
  simp only [green_comm (y : ℝ) x]
  ring

private theorem integral_Icc (f : ℝ → ℝ) :
    ∫ y : Icc (0 : ℝ) 1, f y = ∫ y in (0 : ℝ)..1, f y := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact integral_subtype measurableSet_Icc f

private theorem greenA_of_ae_eq {g : H} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ᵐ y : Icc (0 : ℝ) 1, g y = φ y) (x : Icc (0 : ℝ) 1) : greenA g x = greenFun φ x := by
  rw [greenA_apply, inner_greenL, ← integral_green hφ x.2, ← integral_Icc]
  exact integral_congr_ae (h.mono fun y hy => by simp only [hy])

/-- The Green operator is injective. -/
private theorem eq_zero_of_greenT_eq_zero {g : H} (h : greenT g = 0) : g = 0 := by
  -- the function on `ℝ`
  set u : ℝ → ℝ := Function.extend Subtype.val g 0
  have hu (y : Icc (0 : ℝ) 1) : u y = g y := Subtype.val_injective.extend_apply _ _ y
  have hum : Measurable u := (MeasurableEmbedding.subtypeVal measurableSet_Icc).measurable_extend
    (Lp.stronglyMeasurable g).measurable measurable_const
  have hui : IntegrableOn u (Icc 0 1) := by
    have h1 : Integrable g (volume : Measure (Icc (0 : ℝ) 1)) :=
      (Lp.memLp g).integrable (by norm_num)
    have h2 : Integrable (u ∘ Subtype.val) (volume : Measure (Icc (0 : ℝ) 1)) :=
      h1.congr (.of_forall fun y => (hu y).symm)
    exact ((measurePreserving_subtypeVal measurableSet_Icc).integrable_comp_emb
      (MeasurableEmbedding.subtypeVal measurableSet_Icc)).1 h2
  have h1 : ∀ᵐ y, y ∈ Ioo (0 : ℝ) 1 → u y = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hui.mono_set Ioo_subset_Icc_self).locallyIntegrableOn fun φ hφ hφc hφs => ?_
    have h0 (x : ℝ) (hx : x ∉ Ioo (0 : ℝ) 1) : φ x = 0 ∧ deriv φ x = 0 := by
      have h2 : x ∉ tsupport φ := fun h2 => hx (hφs h2)
      exact ⟨image_eq_zero_of_notMem_tsupport h2,
        image_eq_zero_of_notMem_tsupport fun h3 => h2 (tsupport_deriv_subset h3)⟩
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    set ψ := fun x => φ x - deriv (deriv φ) x
    have hψ : Continuous ψ := by
      have hd : ContDiff ℝ 1 (deriv φ) := ((contDiff_succ_iff_deriv (n := 1)).1 hφ2).2.2
      exact hφ.continuous.sub (hd.continuous_deriv le_rfl)
    have hψφ (x : ℝ) : greenFun ψ x = φ x :=
      greenFun_sub_deriv hφ2 (h0 0 (by simp)).1 (h0 0 (by simp)).2 (h0 1 (by simp)).1
        (h0 1 (by simp)).2 x
    set ψ' : H := ContinuousMap.toLp 2 volume ℝ
      ⟨fun x : Icc (0 : ℝ) 1 => ψ x, hψ.comp continuous_subtypeVal⟩
    have hψ' : ∀ᵐ y : Icc (0 : ℝ) 1, ψ' y = ψ y := ContinuousMap.coeFn_toLp _ _
    have h2 : ⟪greenT g, ψ'⟫ = ⟪g, greenT ψ'⟫ := isSymmetric_greenT g ψ'
    rw [h, inner_zero_left, L2.inner_def] at h2
    have h3 : ∫ y : Icc (0 : ℝ) 1, φ y * u y = 0 := by
      refine Eq.trans ?_ h2.symm
      refine integral_congr_ae ?_
      filter_upwards [coeFn_greenT ψ'] with y hy
      rw [hy, greenA_of_ae_eq hψ hψ', hψφ, hu, inner_real]
      ring
    have h4 : ∫ y, φ y * u y = ∫ y in Icc (0 : ℝ) 1, φ y * u y := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      rw [(h0 x fun h5 => hx (Ioo_subset_Icc_self h5)).1, zero_mul]
    simp only [smul_eq_mul]
    rw [h4, ← integral_subtype measurableSet_Icc fun y => φ y * u y, h3]
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have h2 : ∀ᵐ y ∂volume.restrict (Icc (0 : ℝ) 1), u y = 0 := by
    rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    exact h1
  have h3 := (ae_restrict_iff_subtype measurableSet_Icc).1 h2
  filter_upwards [h3] with y hy
  rw [← hu, hy, Pi.zero_apply]

/-- An eigenvector of the Green operator is a multiple of `sin (β_k x)` or of `x`. -/
private theorem exists_of_mem_eigenspace {mu : ℝ} {w : H}
    (h : w ∈ Module.End.eigenspace (greenT : H →ₗ[ℝ] H) mu) :
    ∃ (k : ℕ) (c : ℝ), ∀ᵐ y : Icc (0 : ℝ) 1, w y = c * sineFun (tanRoot k) y := by
  have h1 : greenT w = mu • w := Module.End.mem_eigenspace_iff.1 h
  rcases eq_or_ne mu 0 with rfl | hmu
  · rw [zero_smul] at h1
    refine ⟨0, 0, ?_⟩
    rw [eq_zero_of_greenT_eq_zero h1]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Icc (0 : ℝ) 1))] with y hy
    rw [hy, Pi.zero_apply, zero_mul]
  set φ : ℝ → ℝ := fun x => mu⁻¹ * greenA w (projIcc 0 1 zero_le_one x)
  have hφ : Continuous φ :=
    continuous_const.mul ((greenA w).continuous.comp continuous_projIcc)
  have h2 : ∀ᵐ y : Icc (0 : ℝ) 1, w y = φ y := by
    filter_upwards [coeFn_greenT w, Lp.coeFn_smul mu w] with y hy hy'
    simp only [φ, projIcc_val]
    rw [← hy, h1, hy', Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hmu]
  obtain ⟨k, c, h3⟩ := exists_eq_sineFun hφ (lam := mu⁻¹) fun x hx => by
    rw [← greenA_of_ae_eq hφ h2 ⟨x, hx⟩]
    simp only [φ, projIcc_of_mem zero_le_one hx]
  exact ⟨k, c, h2.mono fun y hy => by rw [hy, h3 y y.2]⟩

/-- **The functions `r` and `sin (β_k r)` are complete in `L²(0, 1)`.** -/
theorem ae_eq_zero_of_integral_sineFun {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Icc 0 1)))
    (h : ∀ k, ∫ r in (0 : ℝ)..1, u r * sineFun (tanRoot k) r = 0) :
    ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), u r = 0 := by
  have h1 : MemLp (fun y : Icc (0 : ℝ) 1 => u y) 2 volume :=
    hu.comp_measurePreserving (measurePreserving_subtypeVal measurableSet_Icc)
  have h2 : h1.toLp ∈ (⨆ μ, Module.End.eigenspace (greenT : H →ₗ[ℝ] H) μ)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro mu
    rw [Submodule.mem_orthogonal']
    intro w hw
    obtain ⟨k, c, h3⟩ := exists_of_mem_eigenspace hw
    rw [L2.inner_def]
    have h4 : ∫ y : Icc (0 : ℝ) 1, c * (u y * sineFun (tanRoot k) y) = 0 := by
      rw [integral_const_mul, integral_Icc fun y => u y * sineFun (tanRoot k) y, h, mul_zero]
    refine Eq.trans ?_ h4
    refine integral_congr_ae ?_
    filter_upwards [h3, h1.coeFn_toLp] with y hy hy'
    rw [hy, hy', inner_real]
    ring
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot isCompactOperator_greenT
    isSymmetric_greenT, Submodule.mem_bot] at h2
  rw [ae_restrict_iff_subtype measurableSet_Icc]
  have h3 := h1.coeFn_toLp
  rw [h2] at h3
  filter_upwards [h3, Lp.coeFn_zero ℝ 2 (volume : Measure (Icc (0 : ℝ) 1))] with y hy hy'
  rw [← hy, hy', Pi.zero_apply]

/-! ### Orthogonal systems in `L²(3r² dr)` -/

private theorem inner_toLp {u v : ℝ → ℝ} (hu : MemLp u 2 radial) (hv : MemLp v 2 radial) :
    ⟪hu.toLp, hv.toLp⟫ = ∫ r, u r * v r ∂radial := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with r h1 h2
  rw [h1, h2]
  simp [mul_comm]

theorem integrable_mul_radial {u v : ℝ → ℝ} (hu : MemLp u 2 radial) (hv : MemLp v 2 radial) :
    Integrable (fun r => u r * v r) radial := hu.integrable_mul hv

/-- The Cauchy-Schwarz inequality in `L²(3r² dr)`. -/
theorem abs_integral_mul_radial_le {u v : ℝ → ℝ} (hu : MemLp u 2 radial) (hv : MemLp v 2 radial) :
    |∫ r, u r * v r ∂radial| ≤ √(∫ r, u r ^ 2 ∂radial) * √(∫ r, v r ^ 2 ∂radial) := by
  have h (w : ℝ → ℝ) (hw : MemLp w 2 radial) : √(∫ r, w r ^ 2 ∂radial) = ‖hw.toLp‖ := by
    simp_rw [pow_two]
    rw [← inner_toLp hw hw, real_inner_self_eq_norm_sq, sqrt_sq (norm_nonneg _)]
  rw [h u hu, h v hv, ← inner_toLp hu hv]
  exact abs_real_inner_le_norm _ _

/-- **Parseval's formula** for an orthogonal system in `L²(3r² dr)` that is complete. -/
theorem hasSum_of_complete {φ : ℕ → ℝ → ℝ} (hφ : ∀ k, MemLp (φ k) 2 radial) {M : ℕ → ℝ}
    (hM : ∀ k, 0 < M k)
    (horth : ∀ k l, ∫ r, φ k r * φ l r ∂radial = if k = l then M k else 0)
    (hc : ∀ h : ℝ → ℝ, MemLp h 2 radial → (∀ k, ∫ r, h r * φ k r ∂radial = 0) →
      ∀ᵐ r ∂radial, h r = 0) {u v : ℝ → ℝ} (hu : MemLp u 2 radial) (hv : MemLp v 2 radial) :
    HasSum (fun k => (∫ r, u r * φ k r ∂radial) * (∫ r, v r * φ k r ∂radial) / M k)
      (∫ r, u r * v r ∂radial) := by
  set e : ℕ → Lp ℝ 2 radial := fun k => (√(M k))⁻¹ • (hφ k).toLp
  have hs (k : ℕ) : 0 < √(M k) := sqrt_pos.2 (hM k)
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro k l
    rw [real_inner_smul_left, real_inner_smul_right, inner_toLp, horth]
    split_ifs with h
    · subst h
      nth_rewrite 3 [← mul_self_sqrt (hM k).le]
      field_simp [(hs k).ne']
    · simp
  have hbot : (Submodule.span ℝ (range e))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal'] at hx
    rw [Submodule.mem_bot, Lp.eq_zero_iff_ae_eq_zero]
    refine hc x (Lp.memLp x) fun k => ?_
    have h1 := hx (e k) (Submodule.subset_span (mem_range_self k))
    rw [real_inner_smul_right] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (hs k).ne')
    rwa [← Lp.toLp_coeFn x (Lp.memLp x), inner_toLp] at h2
  set b := HilbertBasis.mkOfOrthogonalEqBot he hbot
  have h1 := b.hasSum_inner_mul_inner hu.toLp hv.toLp
  rw [inner_toLp] at h1
  refine h1.congr_fun fun k => ?_
  have h2 : b k = e k := congr_fun (HilbertBasis.coe_mkOfOrthogonalEqBot he hbot) k
  rw [h2, real_inner_smul_left, real_inner_smul_right, inner_toLp, inner_toLp]
  simp only [mul_comm (φ k _)]
  have h3 := mul_self_sqrt (hM k).le
  nth_rewrite 1 [← h3]
  field_simp

/-- The square of the distance of `u` to a partial sum of its expansion. -/
theorem integral_sub_sum_sq {φ : ℕ → ℝ → ℝ} (hφ : ∀ k, MemLp (φ k) 2 radial) {M : ℕ → ℝ}
    (horth : ∀ k l, ∫ r, φ k r * φ l r ∂radial = if k = l then M k else 0)
    {u : ℝ → ℝ} (hu : MemLp u 2 radial) {c : ℕ → ℝ}
    (hc : ∀ k, ∫ r, u r * φ k r ∂radial = c k * M k) (m : ℕ) :
    MemLp (fun r => u r - ∑ k ∈ Finset.range m, c k * φ k r) 2 radial ∧
    (∀ k, m ≤ k → ∫ r, (u r - ∑ i ∈ Finset.range m, c i * φ i r) * φ k r ∂radial = c k * M k) ∧
    ∫ r, (u r - ∑ k ∈ Finset.range m, c k * φ k r) ^ 2 ∂radial =
      (∫ r, u r ^ 2 ∂radial) - ∑ k ∈ Finset.range m, c k ^ 2 * M k := by
  induction m with
  | zero => simpa using ⟨hu, hc⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    set w := fun r => u r - ∑ k ∈ Finset.range m, c k * φ k r
    have hw : (fun r => u r - ∑ k ∈ Finset.range (m + 1), c k * φ k r) =
        fun r => w r - c m * φ m r := by
      ext r
      simp only [w, Finset.sum_range_succ]
      ring
    have hi (k : ℕ) : Integrable (fun r => w r * φ k r) radial := integrable_mul_radial h1 (hφ k)
    have hj (k l : ℕ) : Integrable (fun r => φ k r * φ l r) radial :=
      integrable_mul_radial (hφ k) (hφ l)
    refine ⟨?_, fun k hk => ?_, ?_⟩
    · rw [hw]
      exact h1.sub ((hφ m).const_mul (c m))
    · have h4 (r : ℝ) : (u r - ∑ i ∈ Finset.range (m + 1), c i * φ i r) * φ k r =
          w r * φ k r - c m * (φ m r * φ k r) := by rw [congr_fun hw r]; ring
      simp_rw [h4]
      rw [integral_sub (hi k) ((hj m k).const_mul _), integral_const_mul, h2 k (by omega), horth,
        ite_eq_right (by omega), mul_zero, sub_zero]
    · have h4 (r : ℝ) : (u r - ∑ i ∈ Finset.range (m + 1), c i * φ i r) ^ 2 =
          w r ^ 2 - (2 * c m) * (w r * φ m r) + c m ^ 2 * (φ m r * φ m r) := by
        rw [congr_fun hw r]; ring
      have h5 : Integrable (fun r => w r ^ 2 - (2 * c m) * (w r * φ m r)) radial :=
        h1.integrable_sq.sub ((hi m).const_mul _)
      simp_rw [h4]
      rw [integral_add h5 ((hj m m).const_mul _),
        integral_sub h1.integrable_sq ((hi m).const_mul _), integral_const_mul, integral_const_mul,
        h2 m le_rfl, h3, horth, ite_eq_left rfl, Finset.sum_range_succ]
      ring

/-! ### Completeness of the `F_k` -/

theorem memLp_F (k : ℕ) (p : ℝ≥0∞) : MemLp (F k) p radial :=
  memLp_radial_of_continuous (continuous_F k) p

theorem integral_F_mul_F (k l : ℕ) :
    ∫ r, F k r * F l r ∂radial = if k = l then N k else 0 := by
  rw [integral_radial]
  split_ifs with h
  · subst h
    simp_rw [N, pow_two (F k _)]
  · exact F_orthogonal h

theorem complete_F (h : ℝ → ℝ) (hh : MemLp h 2 radial)
    (h0 : ∀ k, ∫ r, h r * F k r ∂radial = 0) : ∀ᵐ r ∂radial, h r = 0 := by
  -- a measurable representative
  obtain ⟨g, hg, hgh⟩ := hh.aestronglyMeasurable
  have hg2 : MemLp g 2 radial := hh.ae_eq hgh
  have h1 : MemLp (fun r => r * g r) 2 (volume.restrict (Icc 0 1)) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have h2 := integrable_radial_iff.1 hg2.integrable_sq
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at h2
    refine (h2.const_mul (1 / 3)).congr (.of_forall fun r => ?_)
    ring
  have h2 := ae_eq_zero_of_integral_sineFun h1 fun k => by
    have h3 := h0 k
    rw [integral_congr_ae (hgh.mono fun r hr => by rw [hr]), integral_radial] at h3
    have h4 : ∫ r in (0 : ℝ)..1, r * g r * sineFun (tanRoot k) r =
        1 / 3 * ∫ r in (0 : ℝ)..1, g r * F k r * (3 * r ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [← mul_F]
      ring
    rw [h4, h3, mul_zero]
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo] at h2
  have h3 : ∀ᵐ r ∂radial, g r = 0 := ae_radial_iff.2 (h2.mono fun r hr h4 =>
    (mul_eq_zero.1 (hr h4)).resolve_left h4.1.ne')
  filter_upwards [hgh, h3] with r h4 h5
  rw [h4, h5]

/-- The coefficient `∫ u F_k 3r² dr`. -/
noncomputable def coeff (u : ℝ → ℝ) (k : ℕ) : ℝ := ∫ r, u r * F k r ∂radial

/-- **Parseval's formula** for the `F_k`. -/
theorem hasSum_coeff {u v : ℝ → ℝ} (hu : MemLp u 2 radial) (hv : MemLp v 2 radial) :
    HasSum (fun k => coeff u k * coeff v k / N k) (∫ r, u r * v r ∂radial) :=
  hasSum_of_complete (fun k => memLp_F k 2) N_pos integral_F_mul_F complete_F hu hv

theorem coeff_eq_mul_N (u : ℝ → ℝ) (k : ℕ) :
    ∫ r, u r * F k r ∂radial = coeff u k / N k * N k := by
  rw [div_mul_cancel₀ _ (N_pos k).ne', coeff]

/-- The expansion with respect to the `F_k`, with the measure `3r² dr`. -/
theorem tendsto_integral_sub_sum_sq {u : ℝ → ℝ} (hu : MemLp u 2 radial) :
    Tendsto (fun m => ∫ r, (u r - ∑ k ∈ Finset.range m, coeff u k / N k * F k r) ^ 2 ∂radial)
      atTop (𝓝 0) := by
  have h1 := (hasSum_coeff hu hu).tendsto_sum_nat.const_sub (∫ r, u r * u r ∂radial)
  rw [sub_self] at h1
  refine h1.congr fun m => ?_
  rw [(integral_sub_sum_sq (fun k => memLp_F k 2) integral_F_mul_F hu (coeff_eq_mul_N u) m).2.2]
  congr 1
  · simp_rw [pow_two]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have := (N_pos k).ne'
    field_simp

/-- The `F_k` are complete in `L²([0, 1], 3r² dr)`. -/
theorem tendsto_expansion {g : ℝ → ℝ}
    (hg : MemLp g 2 ((volume.restrict (Ioc 0 1)).withDensity fun r => ENNReal.ofReal (3 * r ^ 2))) :
    Tendsto (fun m => ∫ r in (0 : ℝ)..1, (g r - ∑ k ∈ Finset.range m,
      (∫ x in (0 : ℝ)..1, g x * F k x * (3 * x ^ 2)) / N k * F k r) ^ 2 * (3 * r ^ 2))
      atTop (𝓝 0) := by
  have h1 := tendsto_integral_sub_sum_sq (u := g) hg
  simpa only [coeff, integral_radial] using h1

/-- **Proposition 5.5 (b)**, the series, in `L²` in the variable `r`. The kernel is symmetric, so
the same holds in the other variables. -/
theorem tendsto_series_kernel {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun m => ∫ r in (0 : ℝ)..1, (kernel s t r - ∑ k ∈ Finset.range m,
      F k s * F k t * F k r / N k) ^ 2 * (3 * r ^ 2)) atTop (𝓝 0) := by
  have hm : Measurable (kernel s t) :=
    Measurable.kernel measurable_const measurable_const measurable_id
  have h1 : MemLp (kernel s t) 2 radial := by
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable, integrable_radial_iff,
      intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.of_bound (C := 3 * (exp 1 * (s⁻¹ * t⁻¹)) ^ 2)
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine .of_forall fun r hr => ?_
    have h2 := kernel_le hs.1 ht.1 hr.1
    have h3 := kernel_nonneg s t r
    rw [norm_of_nonneg (by positivity)]
    have h4 : kernel s t r * r ≤ exp 1 * (s⁻¹ * t⁻¹) := by
      calc kernel s t r * r ≤ exp 1 * (s⁻¹ * t⁻¹ * r⁻¹) * r := mul_le_mul_of_nonneg_right h2 hr.1.le
        _ = _ := by field_simp [hr.1.ne']
    calc kernel s t r ^ 2 * (3 * r ^ 2) = 3 * (kernel s t r * r) ^ 2 := by ring
      _ ≤ _ := by gcongr; exact mul_nonneg h3 hr.1.le
  refine (tendsto_expansion h1).congr fun m => ?_
  refine intervalIntegral.integral_congr fun r _ => ?_
  have h2 (k : ℕ) : ∫ x in (0 : ℝ)..1, kernel s t x * F k x * (3 * x ^ 2) = F k s * F k t := by
    rw [← integral_F_mul_kernel k hs ht]
    simp_rw [mul_comm (F k _)]
  simp only [h2]
  congr 3
  refine Finset.sum_congr rfl fun k _ => by ring

/-! ### The derivatives of the `F_k` are complete -/

theorem ac_of_contDiff {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (x y : ℝ) :
    AbsolutelyContinuousOnInterval a x y := ha.contDiffOn.absolutelyContinuousOnInterval

theorem ac_of_lipschitz {a : ℝ → ℝ} (ha : ∃ K, LipschitzWith K a) (x y : ℝ) :
    AbsolutelyContinuousOnInterval a x y :=
  ha.choose_spec.lipschitzOnWith.absolutelyContinuousOnInterval

theorem memLp_of_lipschitz {a : ℝ → ℝ} (ha : ∃ K, LipschitzWith K a) (p : ℝ≥0∞) :
    MemLp a p radial := memLp_radial_of_continuous ha.choose_spec.continuous p

theorem memLp_deriv_of_lipschitz {a : ℝ → ℝ} (ha : ∃ K, LipschitzWith K a) (p : ℝ≥0∞) :
    MemLp (deriv a) p radial := by
  obtain ⟨K, hK⟩ := ha
  exact memLp_radial (measurable_deriv a).aestronglyMeasurable
    (fun r _ => norm_deriv_le_of_lipschitz hK) p

theorem memLp_deriv_F (k : ℕ) (p : ℝ≥0∞) : MemLp (deriv (F k)) p radial :=
  memLp_radial_of_continuous (continuous_deriv_F k) p

/-- Partial integration with `F_k'(1) = 0`: `∫ a' F_k' 3r² dr = β_k² ∫ a F_k 3r² dr`. -/
theorem integral_deriv_mul_deriv_F {a : ℝ → ℝ} (ha : AbsolutelyContinuousOnInterval a 0 1) (k : ℕ) :
    ∫ r, deriv a r * deriv (F k) r ∂radial = tanRoot k ^ 2 * coeff a k := by
  have hq : ContDiff ℝ 1 (fun r => 3 * r ^ 2 * deriv (F k) r) :=
    (contDiff_const.mul (contDiff_id.pow 2)).mul ((contDiff_deriv_F k).of_le (by simp))
  have h1 := ha.integral_deriv_mul_eq_sub (ac_of_contDiff hq 0 1)
  have hd (r : ℝ) : deriv (fun r => 3 * r ^ 2 * deriv (F k) r) r =
      -(tanRoot k ^ 2 * (F k r * (3 * r ^ 2))) := (hasDerivAt_flux k r).deriv
  simp only [hd, deriv_F_one] at h1
  have i1 : IntervalIntegrable (fun r => deriv a r * (3 * r ^ 2 * deriv (F k) r)) volume 0 1 :=
    ha.intervalIntegrable_deriv.mul_continuousOn hq.continuous.continuousOn
  have i2 : IntervalIntegrable (fun r => a r * -(tanRoot k ^ 2 * (F k r * (3 * r ^ 2))))
      volume 0 1 :=
    ContinuousOn.intervalIntegrable (ha.continuousOn.mul (Continuous.continuousOn (by fun_prop)))
  rw [intervalIntegral.integral_add i1 i2] at h1
  have h2 : ∫ r in (0 : ℝ)..1, a r * -(tanRoot k ^ 2 * (F k r * (3 * r ^ 2))) =
      -(tanRoot k ^ 2 * coeff a k) := by
    rw [coeff, integral_radial, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun r _ => by ring
  rw [h2] at h1
  rw [integral_radial]
  have h3 : ∫ r in (0 : ℝ)..1, deriv a r * deriv (F k) r * (3 * r ^ 2) =
      ∫ r in (0 : ℝ)..1, deriv a r * (3 * r ^ 2 * deriv (F k) r) :=
    intervalIntegral.integral_congr fun r _ => by ring
  rw [h3]
  norm_num at h1
  linarith

theorem integral_deriv_F_mul_deriv_F (k l : ℕ) :
    ∫ r, deriv (F k) r * deriv (F l) r ∂radial = if k = l then tanRoot k ^ 2 * N k else 0 := by
  rw [integral_deriv_mul_deriv_F (ac_of_contDiff ((contDiff_F k).of_le (by simp)) 0 1), coeff,
    integral_F_mul_F]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

theorem deriv_F_zero_left (r : ℝ) : deriv (F 0) r = 0 := by
  have : F 0 = fun _ => 1 := funext F_zero_left
  simp [this]

/-- The derivative of a partial sum of the expansion of a primitive of `ψ`. -/
private theorem tendsto_deriv_sub_sum {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (h1 : ψ 1 = 0) :
    ∃ c : ℕ → ℝ, Tendsto (fun m => ∫ r, (ψ r - ∑ k ∈ Finset.range m, c k * deriv (F k) r) ^ 2
      ∂radial) atTop (𝓝 0) := by
  -- the primitive of `ψ`
  set a := fun r => ∫ x in (0 : ℝ)..r, ψ x
  have ha' (r : ℝ) : HasDerivAt a (ψ r) r :=
    intervalIntegral.integral_hasDerivAt_right (hψ.continuous.intervalIntegrable _ _)
      (hψ.continuous.stronglyMeasurableAtFilter _ _) hψ.continuous.continuousAt
  have had : deriv a = ψ := funext fun r => (ha' r).deriv
  have haC : ContDiff ℝ 1 a := contDiff_one_iff_deriv.2
    ⟨fun r => (ha' r).differentiableAt, by rw [had]; exact hψ.continuous⟩
  have ham : MemLp a 2 radial := memLp_radial_of_continuous haC.continuous 2
  have hψm : MemLp ψ 2 radial := memLp_radial_of_continuous hψ.continuous 2
  set c := fun k => coeff a k / N k
  refine ⟨c, ?_⟩
  have hc (k : ℕ) : ∫ r, ψ r * deriv (F k) r ∂radial = c k * (tanRoot k ^ 2 * N k) := by
    rw [← had, integral_deriv_mul_deriv_F (ac_of_contDiff haC 0 1)]
    have := (N_pos k).ne'
    simp only [c]
    field_simp
  have key := integral_sub_sum_sq (fun k => memLp_deriv_F k 2) integral_deriv_F_mul_deriv_F hψm hc
  -- the function `(2ψ + rψ') / r`
  set v := fun r => (2 * ψ r + r * deriv ψ r) / r
  have hψ' : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  have hv : MemLp v 2 radial := by
    have hvm : Measurable v :=
      (by fun_prop : Continuous fun r => 2 * ψ r + r * deriv ψ r).measurable.div measurable_id
    rw [memLp_two_iff_integrable_sq hvm.aestronglyMeasurable, integrable_radial_iff]
    have h2 : IntervalIntegrable (fun r => 3 * (2 * ψ r + r * deriv ψ r) ^ 2) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    refine h2.congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have := hr.1.ne'
    simp only [v]
    field_simp
  have h2 (m : ℕ) : ∫ r, (ψ r - ∑ k ∈ Finset.range m, c k * deriv (F k) r) ^ 2 ∂radial =
      -∫ r, (a r - ∑ k ∈ Finset.range m, c k * F k r) * v r ∂radial := by
    set b := fun r => a r - ∑ k ∈ Finset.range m, c k * F k r
    set b' := fun r => ψ r - ∑ k ∈ Finset.range m, c k * deriv (F k) r
    have hb (r : ℝ) : HasDerivAt b (b' r) r :=
      (ha' r).fun_sub (HasDerivAt.fun_sum fun k _ => (hasDerivAt_F k r).const_mul (c k))
    have hbc : Continuous b := haC.continuous.sub (by fun_prop)
    have hbc' : Continuous b' := hψ.continuous.sub (by fun_prop)
    -- the left side is `∫ b' ψ`
    have e1 : ∫ r, b' r ^ 2 ∂radial = ∫ r, b' r * ψ r ∂radial := by
      have i1 (k : ℕ) : Integrable (fun r => c k * (b' r * deriv (F k) r)) radial :=
        (integrable_mul_radial (key m).1 (memLp_deriv_F k 2)).const_mul _
      have h3 : ∫ r, b' r * ψ r - b' r ^ 2 ∂radial = 0 := by
        have h4 (r : ℝ) : b' r * ψ r - b' r ^ 2 =
            ∑ k ∈ Finset.range m, c k * (b' r * deriv (F k) r) := by
          have : ψ r = b' r + ∑ k ∈ Finset.range m, c k * deriv (F k) r := by simp [b']
          rw [this, mul_add, Finset.mul_sum, pow_two, add_sub_cancel_left]
          exact Finset.sum_congr rfl fun k _ => by ring
        simp_rw [h4]
        rw [integral_finsetSum _ fun k _ => i1 k]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk := Finset.mem_range.1 hk
        rw [integral_const_mul]
        have h5 : ∫ r, b' r * deriv (F k) r ∂radial = 0 := by
          have i2 (l : ℕ) : Integrable (fun r => c l * (deriv (F l) r * deriv (F k) r)) radial :=
            (integrable_mul_radial (memLp_deriv_F l 2) (memLp_deriv_F k 2)).const_mul _
          have h6 (r : ℝ) : b' r * deriv (F k) r = ψ r * deriv (F k) r -
              ∑ l ∈ Finset.range m, c l * (deriv (F l) r * deriv (F k) r) := by
            simp only [b', sub_mul, Finset.sum_mul]
            congr 1
            exact Finset.sum_congr rfl fun l _ => by ring
          simp_rw [h6]
          rw [integral_sub (integrable_mul_radial hψm (memLp_deriv_F k 2))
            (integrable_finsetSum _ fun l _ => i2 l), integral_finsetSum _ fun l _ => i2 l, hc]
          simp_rw [integral_const_mul, integral_deriv_F_mul_deriv_F]
          rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk)
            fun l _ hl => by rw [ite_eq_right hl, mul_zero], ite_eq_left rfl, sub_self]
        rw [h5, mul_zero]
      rw [integral_sub (integrable_mul_radial (key m).1 hψm) (key m).1.integrable_sq] at h3
      linarith
    -- partial integration
    have e2 : (∫ r in (0 : ℝ)..1, b' r * (3 * r ^ 2 * ψ r) +
        b r * (3 * (2 * r) * ψ r + 3 * r ^ 2 * deriv ψ r)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => b r * (3 * r ^ 2 * ψ r))
        (fun r _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _), h1]
      · simp
      · have h3 : HasDerivAt (fun r : ℝ => 3 * r ^ 2) (3 * (2 * r)) r := by
          simpa using (hasDerivAt_pow 2 r).const_mul 3
        exact (hb r).mul (h3.mul ((hψ.differentiable (by simp) r).hasDerivAt))
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)] at e2
    rw [e1, integral_radial, integral_radial]
    have e3 : ∫ r in (0 : ℝ)..1, b' r * ψ r * (3 * r ^ 2) =
        ∫ r in (0 : ℝ)..1, b' r * (3 * r ^ 2 * ψ r) :=
      intervalIntegral.integral_congr fun r _ => by ring
    have e4 : ∫ r in (0 : ℝ)..1, b r * v r * (3 * r ^ 2) =
        ∫ r in (0 : ℝ)..1, b r * (3 * (2 * r) * ψ r + 3 * r ^ 2 * deriv ψ r) := by
      refine intervalIntegral.integral_congr fun r _ => ?_
      rcases eq_or_ne r 0 with rfl | hr
      · simp
      · simp only [v]
        field_simp
    rw [e3, e4]
    linarith
  have h3 := (tendsto_integral_sub_sum_sq ham).sqrt.mul_const √(∫ r, v r ^ 2 ∂radial)
  rw [sqrt_zero, zero_mul] at h3
  refine squeeze_zero (fun m => integral_nonneg fun r => sq_nonneg _) (fun m => ?_) h3
  rw [h2 m]
  refine (neg_le_abs _).trans (abs_integral_mul_radial_le ?_ hv)
  exact (integral_sub_sum_sq (fun k => memLp_F k 2) integral_F_mul_F ham (coeff_eq_mul_N a) m).1

theorem complete_deriv_F (h : ℝ → ℝ) (hh : MemLp h 2 radial)
    (h0 : ∀ k, ∫ r, h r * deriv (F k) r ∂radial = 0) : ∀ᵐ r ∂radial, h r = 0 := by
  have h1 : ∀ᵐ r, r ∈ Ioo (0 : ℝ) 1 → h r * (3 * r ^ 2) = 0 := by
    have hi : IntegrableOn (fun r => h r * (3 * r ^ 2)) (Ioo 0 1) := by
      have := integrable_radial_iff.1 (hh.integrable (by norm_num))
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at this
      exact this
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
      fun ψ hψ hψc hψs => ?_
    have hψ0 (x : ℝ) (hx : x ∉ Ioo (0 : ℝ) 1) : ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h2 => hx (hψs h2)
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have hψm : MemLp ψ 2 radial := memLp_radial_of_continuous hψ.continuous 2
    obtain ⟨c, hc⟩ := tendsto_deriv_sub_sum hψ1 (hψ0 1 (by simp))
    have h2 : ∫ r, h r * ψ r ∂radial = 0 := by
      have h3 (m : ℕ) : |∫ r, h r * ψ r ∂radial| ≤ √(∫ r, h r ^ 2 ∂radial) *
          √(∫ r, (ψ r - ∑ k ∈ Finset.range m, c k * deriv (F k) r) ^ 2 ∂radial) := by
        have i1 (k : ℕ) : Integrable (fun r => c k * (h r * deriv (F k) r)) radial :=
          (integrable_mul_radial hh (memLp_deriv_F k 2)).const_mul _
        have h4 : ∫ r, h r * ψ r ∂radial =
            ∫ r, h r * (ψ r - ∑ k ∈ Finset.range m, c k * deriv (F k) r) ∂radial := by
          have h5 (r : ℝ) : h r * (ψ r - ∑ k ∈ Finset.range m, c k * deriv (F k) r) =
              h r * ψ r - ∑ k ∈ Finset.range m, c k * (h r * deriv (F k) r) := by
            rw [mul_sub, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun k _ => by ring
          simp_rw [h5]
          rw [integral_sub (integrable_mul_radial hh hψm) (integrable_finsetSum _ fun k _ => i1 k),
            integral_finsetSum _ fun k _ => i1 k]
          simp [integral_const_mul, h0]
        rw [h4]
        refine abs_integral_mul_radial_le hh ?_
        exact memLp_radial_of_continuous (hψ.continuous.sub (by fun_prop)) 2
      have h4 := hc.sqrt.const_mul √(∫ r, h r ^ 2 ∂radial)
      rw [sqrt_zero, mul_zero] at h4
      exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto' h4 h3) (abs_nonneg _))
    rw [integral_radial, intervalIntegral.integral_of_le zero_le_one] at h2
    rw [← h2]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    · exact integral_congr_ae (.of_forall fun r => by simp only [smul_eq_mul]; ring)
    · simp [hψ0 x fun h5 => hx (Ioo_subset_Ioc_self h5)]
  rw [ae_radial_iff]
  filter_upwards [h1] with r hr h2
  have := h2.1
  exact (mul_eq_zero.1 (hr h2)).resolve_right (by positivity)

/-- **Parseval's formula** for the derivatives `F_k'`. (The term for `k = 0` is `0`.) -/
theorem hasSum_deriv {u v : ℝ → ℝ} (hu : MemLp u 2 radial) (hv : MemLp v 2 radial) :
    HasSum (fun k => (∫ r, u r * deriv (F k) r ∂radial) * (∫ r, v r * deriv (F k) r ∂radial) /
      (tanRoot k ^ 2 * N k)) (∫ r, u r * v r ∂radial) := by
  have h1 := hasSum_of_complete (φ := fun k => deriv (F (k + 1)))
    (M := fun k => tanRoot (k + 1) ^ 2 * N (k + 1)) (fun k => memLp_deriv_F _ 2)
    (fun k => mul_pos (pow_pos (tanRoot_pos k.succ_ne_zero) 2) (N_pos _))
    (fun k l => by
      rw [integral_deriv_F_mul_deriv_F]
      exact if_congr (by simp) rfl rfl)
    (fun h hh h0 => complete_deriv_F h hh fun k => by
      cases k with
      | zero => simp [deriv_F_zero_left]
      | succ k => exact h0 k) hu hv
  refine (hasSum_nat_add_iff' 1).1 ?_
  simpa [deriv_F_zero_left] using h1

/-- **Parseval's formula** for the energy: `∫ a' b' 3r² dr = ∑ β_k² â_k b̂_k / N_k`. -/
theorem hasSum_energy {a b : ℝ → ℝ} (ha : ∃ K, LipschitzWith K a) (hb : ∃ K, LipschitzWith K b) :
    HasSum (fun k => tanRoot k ^ 2 * (coeff a k * coeff b k / N k))
      (∫ r, deriv a r * deriv b r ∂radial) := by
  refine (hasSum_deriv (memLp_deriv_of_lipschitz ha 2) (memLp_deriv_of_lipschitz hb 2)).congr_fun
    fun k => ?_
  rw [integral_deriv_mul_deriv_F (ac_of_lipschitz ha 0 1),
    integral_deriv_mul_deriv_F (ac_of_lipschitz hb 0 1)]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [tanRoot_zero]
  · have h1 := (N_pos k).ne'
    have h2 := (tanRoot_pos hk).ne'
    field_simp

end ThreePoints
