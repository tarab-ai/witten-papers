/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.CliffordSum
import Geomlib.Operators.CliffordSectors
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The ground state of the supersymmetric oscillator

The Gaussian function on a Euclidean space, and a zero vector of the supercharge `θ(E p + V)` for
a linear potential: the product of the Gaussian function and a vector `s` with
`θ(V z) s = -i θ(E z) s`.

## Main statements

* `CliffordModel.gaussian`, `memLp_gaussian_smul`: the function `exp (-‖z‖² / 2)`.
* `CliffordModel.gaussian_smul_mem_graph`: the zero vector.
* `CliffordModel.exists_oscillator_vacuum`: the vector `s` for the fermions `Y ⊕ Y`.
-/

open MeasureTheory Set
open scoped ContDiff InnerProductSpace
open ContinuousLinearMap (adjoint)

namespace CliffordModel

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- The function `exp (-‖z‖² / 2)`. -/
noncomputable def gaussian (z : Z) : ℝ := Real.exp (-‖z‖ ^ 2 / 2)

omit [InnerProductSpace ℝ Z] in
theorem gaussian_pos (z : Z) : 0 < gaussian z := Real.exp_pos _

theorem contDiff_gaussian : ContDiff ℝ ∞ (gaussian : Z → ℝ) :=
  Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).neg.div_const 2)

theorem fderiv_gaussian_apply (z v : Z) : fderiv ℝ gaussian z v = -(⟪z, v⟫_ℝ * gaussian z) := by
  have h1 : HasFDerivAt (fun z : Z => -‖z‖ ^ 2 / 2) (-innerSL ℝ z) z := by
    refine ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.neg.mul_const (2⁻¹ : ℝ)).congr_fderiv ?_
    ext v
    simp
  rw [show fderiv ℝ gaussian z = _ from h1.exp.fderiv]
  simp [gaussian, mul_comm]

variable [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

theorem memLp_gaussian_smul (s : S) : MemLp (fun z : Z => gaussian z • s) 2 volume := by
  have h1 : MemLp (gaussian : Z → ℝ) 2 volume := by
    rw [memLp_two_iff_integrable_sq contDiff_gaussian.continuous.aestronglyMeasurable]
    have h2 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Z) (b := 1)
      (by simp) 0 0).norm
    refine h2.congr (.of_forall fun z => ?_)
    dsimp only [gaussian]
    rw [Complex.norm_exp, ← Real.exp_natCast_mul]
    congr 1
    simp only [neg_mul, one_mul, zero_mul, add_zero, Complex.neg_re]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    push_cast
    ring
  exact (ContinuousLinearMap.toSpanSingleton ℝ s).comp_memLp' h1

variable [FiniteDimensional ℝ Θ] [FiniteDimensional ℂ S] {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {E : Z →L[ℝ] Θ}
  {V : Z → Θ}

/-- The product of the Gaussian function and a vector `s` with `θ(V z) s = -i θ(E z) s` is a zero
vector of the supercharge. -/
theorem gaussian_smul_mem_graph (hV : Continuous V) {s : S}
    (hs : ∀ z, θ (V z) s = -(Complex.I • θ (E z) s)) :
    ((memLp_gaussian_smul s).toLp _, 0) ∈ ((superOp θ E V).closedOp volume).graph := by
  have h1 : ContDiff ℝ ∞ fun z : Z => gaussian z • s := contDiff_gaussian.smul contDiff_const
  refine FirstOrder.mem_graph_closedOp_of_hasWeakFDeriv (isLocallyBounded_superOp E volume hV)
    (HasWeakFDeriv.of_contDiff (h1.of_le (by simp))) (memLp_gaussian_smul s).coeFn_toLp
    ((Lp.coeFn_zero _ _ _).trans (.of_forall fun z => ?_))
  set b := stdOrthonormalBasis ℝ Z
  have h2 (v : Z) : fderiv ℝ (fun z : Z => gaussian z • s) z v = -(⟪z, v⟫_ℝ • gaussian z • s) := by
    rw [((contDiff_gaussian.differentiable (by simp) z).hasFDerivAt.smul_const s).fderiv]
    change fderiv ℝ gaussian z v • s = _
    rw [fderiv_gaussian_apply, neg_smul, mul_smul]
  have h3 : ∑ j, θ (E (b j)) (⟪z, b j⟫_ℝ • gaussian z • s) = gaussian z • θ (E z) s := by
    have h4 : θ (E z) s = ∑ j, ⟪z, b j⟫_ℝ • θ (E (b j)) s := by
      conv_lhs => rw [← b.sum_repr z, map_sum, map_sum, _root_.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, b.repr_apply_apply, real_inner_comm, _root_.smul_apply]
    rw [h4, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower, smul_comm]
  change 0 = (superOp θ E V).apply (fun z : Z => gaussian z • s) z
  rw [superOp_apply _ _ _ b]
  simp only [h2, map_neg, Finset.sum_neg_distrib, h3, smul_neg, neg_neg]
  rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul, hs, smul_neg, smul_comm, add_neg_cancel]

omit [FiniteDimensional ℂ S] in
/-- For the fermions `Y ⊕ Y` there is a vector `s ≠ 0` with `θ(0, v) s = i θ(v, 0) s`. -/
theorem exists_oscillator_vacuum {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [Nontrivial S] {θ : WithLp 2 (Y × Y) →ₗ[ℝ] S →L[ℂ] S}
    (hθ : IsCliffordRep θ) : ∃ s : S, s ≠ 0 ∧
      ∀ v, θ (WithLp.toLp 2 (0, v)) s = Complex.I • θ (WithLp.toLp 2 (v, 0)) s := by
  let J : WithLp 2 (Y × Y) →L[ℝ] WithLp 2 (Y × Y) := LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (-x.snd, x.fst)
      map_add' := fun x y => by simp [← WithLp.toLp_add, add_comm]
      map_smul' := fun c x => by simp [← WithLp.toLp_smul] }
  have hJ (x : WithLp 2 (Y × Y)) : J x = WithLp.toLp 2 (-x.snd, x.fst) := rfl
  obtain ⟨s, hs, h⟩ := hθ.exists_vacuum (J := J) (by
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, hJ, hJ]
    simp [WithLp.prod_inner_apply, add_comm]) (fun v => by
    rw [hJ, hJ]
    rfl)
  refine ⟨s, hs, fun v => ?_⟩
  have h1 := h (WithLp.toLp 2 (v, 0))
  rw [hJ] at h1
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, neg_zero] at h1
  rw [h1, smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]

end CliffordModel
