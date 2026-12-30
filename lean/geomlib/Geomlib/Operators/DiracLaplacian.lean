/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.FirstOrderGrad
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Operators of Dirac type and the Laplace operator

Let `D = ∑ᵢ c(bᵢ) ∂ᵢ` be an operator of Dirac type with the constant `κ` and without a potential.
Then `D† D = -κ Δ` for the formal adjoint `D†`
(`FirstOrder.IsDiracType.formalAdjoint_apply_apply`). The gradient is a special case.

The symbol gives a function `x ↦ c(x) (u x)`, the Clifford multiplication by the position `x`. We
compute its derivative and its Laplacian: `Δ (c(x) u) = c(x) Δ u + 2 D u`
(`FirstOrder.laplacian_symbolVec_apply`). This is true for every operator of first order without a
potential.
-/

open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff InnerProductSpace
open ContinuousLinearMap (adjoint)

variable {𝕜 E F F' ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F']
  [Fintype ι] (b : OrthonormalBasis ι ℝ E)

/-- The Laplacian as the sum of the second partial derivatives. -/
theorem InnerProductSpace.laplacian_eq_sum_fderiv [FiniteDimensional ℝ E] {φ : E → F}
    (hφ : ContDiff ℝ 2 φ) (x : E) :
    Δ φ x = ∑ i, fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x (b i) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis φ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply h1 (differentiableAt_const _)]
  simp

namespace FirstOrder

variable {D : FirstOrder 𝕜 E F F'}

omit [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] in
theorem apply_eq_of_potential_eq_zero (hV : D.potential = 0) (φ : E → F) :
    D.apply φ = fun x => D.symbol (fderiv ℝ φ x) := by
  funext x
  rw [apply_apply, hV, Pi.zero_apply, zero_apply, add_zero]

theorem contDiff_apply_of_potential_eq_zero (hV : D.potential = 0) {φ : E → F}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (D.apply φ) := by
  rw [apply_eq_of_potential_eq_zero hV]
  exact (D.symbol.restrictScalars ℝ).contDiff.comp (hφ.fderiv_right (by simp))

/-! ### The square of an operator of Dirac type -/

section square

variable [FiniteDimensional ℝ E] [CompleteSpace F] [CompleteSpace F'] {κ : ℝ}

/-- **An operator of Dirac type is a square root of the Laplacian**: `D† D = -κ Δ`. -/
theorem IsDiracType.formalAdjoint_apply_apply (h : D.IsDiracType κ) (hV : D.potential = 0)
    {φ : E → F} (hφ : ContDiff ℝ 2 φ) :
    D.formalAdjoint.apply (D.apply φ) = -((κ : 𝕜) • Δ φ) := by
  funext x
  set b := stdOrthonormalBasis ℝ E
  have hd (v : E) : ContDiff ℝ 1 fun x => fderiv ℝ φ x v :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  set H := fun i j => fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x (b j) with hH
  have hsymm (i j) : H i j = H j i := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have h2 (i j) : H i j = fderiv ℝ (fderiv ℝ φ) x (b j) (b i) := by
      simp only [hH]
      rw [fderiv_clm_apply h1 (differentiableAt_const _)]
      simp
    rw [h2, h2]
    exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  -- the derivative of `D φ`
  have h1 (j) : fderiv ℝ (D.apply φ) x (b j) = ∑ i, D.symbolVec (b i) (H i j) := by
    have h2 : D.apply φ = fun x => ∑ i, D.symbolVec (b i) (fderiv ℝ φ x (b i)) := by
      rw [apply_eq_of_potential_eq_zero hV]
      exact funext fun x => D.symbol_eq_sum_symbolVec b _
    have h3 (i) : HasFDerivAt (fun x => D.symbolVec (b i) (fderiv ℝ φ x (b i)))
        ((D.symbolVec (b i)).restrictScalars ℝ ∘L
          fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x) x :=
      ((D.symbolVec (b i)).restrictScalars ℝ).hasFDerivAt.comp x
        ((hd _).differentiable one_ne_zero x).hasFDerivAt
    rw [h2, (HasFDerivAt.fun_sum fun i _ => h3 i).fderiv, sum_apply]
    rfl
  have h2 : D.formalAdjoint.apply (D.apply φ) x =
      -∑ j, ∑ i, adjoint (D.symbolVec (b j)) (D.symbolVec (b i) (H i j)) := by
    rw [apply_apply, formalAdjoint_potential, hV, Pi.zero_apply, map_zero, zero_apply, add_zero,
      symbol_eq_sum_symbolVec b, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [symbolVec, symbolAt_formalAdjoint, neg_apply, h1, map_sum]
    rfl
  have h3 : (2 : 𝕜) • ∑ j, ∑ i, adjoint (D.symbolVec (b j)) (D.symbolVec (b i) (H i j)) =
      (2 : 𝕜) • ((κ : 𝕜) • ∑ i, H i i) := by
    have h4 (i j) : adjoint (D.symbolVec (b i)) (D.symbolVec (b j) (H i j)) +
        adjoint (D.symbolVec (b j)) (D.symbolVec (b i) (H i j)) =
          if i = j then (2 : 𝕜) • (κ : 𝕜) • H i i else 0 := by
      have h5 := congrArg (fun T : F →L[𝕜] F => T (H i j)) (h.adjoint_comp_add (b i) (b j))
      simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, b.inner_eq_ite] at h5
      rw [h5]
      split_ifs with hij
      · subst hij
        rw [smul_smul]
        push_cast
        rw [mul_one]
      · simp
    rw [two_smul]
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    have h6 (i j) : adjoint (D.symbolVec (b i)) (D.symbolVec (b j) (H j i)) =
        adjoint (D.symbolVec (b i)) (D.symbolVec (b j) (H i j)) := by rw [hsymm]
    simp only [h6, h4, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.smul_sum]
  rw [h2, smul_right_injective F (two_ne_zero (α := 𝕜)) h3, Pi.neg_apply, Pi.smul_apply,
    InnerProductSpace.laplacian_eq_sum_fderiv b hφ]

end square

/-! ### Clifford multiplication by the position -/

omit [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] in
theorem symbolVec_smul (r : ℝ) (v : E) : D.symbolVec (r • v) = (r : 𝕜) • D.symbolVec v := by
  rw [symbolVec, map_smul, symbolAt_smul, symbolVec]

/-- The derivative of `x ↦ c(x) (φ x)`, where `c` is the symbol: `c(v) φ + c(x) φ'(v)`. -/
theorem hasFDerivAt_symbolVec_apply {φ : E → F} {φ' : E →L[ℝ] F} {x : E}
    (hφ : HasFDerivAt φ φ' x) : ∃ T : E →L[ℝ] F',
      HasFDerivAt (fun x => D.symbolVec x (φ x)) T x ∧
        ∀ v, T v = D.symbolVec v (φ x) + D.symbolVec x (φ' v) := by
  have h1 := (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := E) (F := F)).hasFDerivAt
    (innerSL ℝ x, φ x)
  have h2 := h1.comp x ((innerSL ℝ (E := E)).hasFDerivAt.prodMk hφ)
  refine ⟨_, (D.symbol.restrictScalars ℝ).hasFDerivAt.comp x h2, fun v => ?_⟩
  change D.symbol _ = D.symbol _ + D.symbol _
  rw [← map_add, add_comm]
  rfl

theorem contDiff_symbolVec_apply {φ : E → F} {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n fun x => D.symbolVec x (φ x) :=
  (D.symbol.restrictScalars ℝ).contDiff.comp
    ((isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := E) (F := F)).contDiff.comp
      ((innerSL ℝ (E := E)).contDiff.prodMk hφ))

theorem fderiv_symbolVec_apply {φ : E → F} {x : E} (hφ : DifferentiableAt ℝ φ x) (v : E) :
    fderiv ℝ (fun x => D.symbolVec x (φ x)) x v =
      D.symbolVec v (φ x) + D.symbolVec x (fderiv ℝ φ x v) := by
  obtain ⟨T, h1, h2⟩ := hasFDerivAt_symbolVec_apply (D := D) hφ.hasFDerivAt
  rw [h1.fderiv, h2]

/-- **The Laplacian of `c(x) φ`** is `c(x) Δ φ + 2 D φ`, for the operator `D` with the symbol `c`
and without a potential. -/
theorem laplacian_symbolVec_apply [FiniteDimensional ℝ E] (hV : D.potential = 0) {φ : E → F}
    (hφ : ContDiff ℝ 2 φ) (x : E) :
    Δ (fun x => D.symbolVec x (φ x)) x = D.symbolVec x (Δ φ x) + 2 • D.apply φ x := by
  set b := stdOrthonormalBasis ℝ E
  have hd (v : E) : Differentiable ℝ fun x => fderiv ℝ φ x v :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  have hφ1 : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  rw [InnerProductSpace.laplacian_eq_sum_fderiv b (contDiff_symbolVec_apply hφ),
    InnerProductSpace.laplacian_eq_sum_fderiv b hφ, apply_eq_of_potential_eq_zero hV]
  beta_reduce
  rw [D.symbol_eq_sum_symbolVec b, map_sum, two_nsmul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun y => fderiv ℝ (fun x => D.symbolVec x (φ x)) y (b i)) = fun y =>
      D.symbolVec (b i) (φ y) + D.symbolVec y (fderiv ℝ φ y (b i)) :=
    funext fun y => fderiv_symbolVec_apply (hφ1 y) _
  have h2 : HasFDerivAt (fun y => D.symbolVec (b i) (φ y))
      ((D.symbolVec (b i)).restrictScalars ℝ ∘L fderiv ℝ φ x) x :=
    ((D.symbolVec (b i)).restrictScalars ℝ).hasFDerivAt.comp x (hφ1 x).hasFDerivAt
  obtain ⟨T, h3, h4⟩ := hasFDerivAt_symbolVec_apply (D := D) (hd (b i) x).hasFDerivAt
  rw [h1, (h2.fun_add h3).fderiv, add_apply, h4]
  change D.symbolVec (b i) (fderiv ℝ φ x (b i)) + _ = _
  abel

end FirstOrder
