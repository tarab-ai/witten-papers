/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.L2Integral
import Geomlib.Operators.DiracLaplacian
import Geomlib.Operators.FirstOrderSymmetry
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The unitary flow of a skew linear vector field

Let `A` be a skew map of a Euclidean space `Z` and `X` a skew-adjoint map of a complex space `S`
of finite dimension. The operator `φ ↦ ∂_{A z} φ + X φ` on functions `Z → S` generates the unitary
flow `(U_t φ) z = e^{t X} φ (e^{t A} z)` on `L²(Z, S)`.

## Main definitions

* `spaceFlow hA t`, `valueFlow hX t`: the isometries `e^{t A}` and `e^{t X}`.
* `flowGen A X`: the generator `φ ↦ ∂_{A z} φ + X φ`.
* `flowFun hA hX t`, `l2Flow hA hX μ t`: the flow on functions and on `L²`.

## Main statements

* `hasDerivAt_integral_inner_flowFun`: the derivative of `t ↦ ⟪U_t φ, ψ⟫` for a test function `φ`
  and `ψ` in `L²`.
* `forall_l2Flow_eq_iff`: `ψ` in `L²` is an eigenvector of the generator in the sense of
  distributions if and only if it is an eigenvector of all `U_t`.
* `FirstOrder.isEquivariant_flow`: an operator of first order which commutes with the generator is
  equivariant under the flow.
* `FirstOrder.flowGen_apply_comm`: conditions on the symbol and the potential under which it
  commutes with the generator.
-/

open Filter Topology MeasureTheory Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace

variable {Z S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

/-! ### One-parameter groups of isometries -/

private theorem exp_smul_mem_unitary {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] [StarRing 𝔸] [ContinuousStar 𝔸] [StarModule ℝ 𝔸] {a : 𝔸} (ha : star a = -a)
    (t : ℝ) : NormedSpace.exp (t • a) ∈ unitary 𝔸 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.2 ?_)
  rw [star_smul, ha, star_trivial, smul_neg]

variable {A : Z →L[ℝ] Z} (hA : adjoint A = -A) {X : S →L[ℂ] S}
  (hX : ∀ x y, ⟪X x, y⟫_ℂ = -⟪x, X y⟫_ℂ)

/-- The isometry `e^{t A}` for a skew map `A`. -/
noncomputable def spaceFlow (t : ℝ) : Z ≃ₗᵢ[ℝ] Z :=
  Unitary.linearIsometryEquiv ⟨NormedSpace.exp (t • A),
    exp_smul_mem_unitary (by rw [star_eq_adjoint, hA]) t⟩

/-- The unitary map `e^{t X}` for a skew-adjoint map `X`. -/
noncomputable def valueFlow (t : ℝ) : S ≃ₗᵢ[ℂ] S :=
  have := FiniteDimensional.completeSpace ℂ S
  Unitary.linearIsometryEquiv ⟨NormedSpace.exp (t • X), exp_smul_mem_unitary (by
    rw [star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [neg_apply, inner_neg_left, hX, neg_neg]) t⟩

theorem spaceFlow_apply (t : ℝ) (z : Z) : spaceFlow hA t z = NormedSpace.exp (t • A) z := rfl

theorem valueFlow_apply (t : ℝ) (x : S) : valueFlow hX t x = NormedSpace.exp (t • X) x := rfl

theorem spaceFlow_add (s t : ℝ) (z : Z) :
    spaceFlow hA (s + t) z = spaceFlow hA s (spaceFlow hA t z) := by
  let +nondep : NormedAlgebra ℚ (Z →L[ℝ] Z) := .restrictScalars ℚ ℝ _
  rw [spaceFlow_apply, add_smul, NormedSpace.exp_add_of_commute
    (((Commute.refl A).smul_left s).smul_right t)]
  rfl

theorem valueFlow_add (s t : ℝ) (x : S) :
    valueFlow hX (s + t) x = valueFlow hX s (valueFlow hX t x) := by
  have := FiniteDimensional.completeSpace ℂ S
  let +nondep : NormedAlgebra ℚ (S →L[ℂ] S) := .restrictScalars ℚ ℝ _
  rw [valueFlow_apply, add_smul, NormedSpace.exp_add_of_commute
    (((Commute.refl X).smul_left s).smul_right t)]
  rfl

@[simp]
theorem spaceFlow_zero (z : Z) : spaceFlow hA 0 z = z := by simp [spaceFlow_apply]

@[simp]
theorem valueFlow_zero (x : S) : valueFlow hX 0 x = x := by simp [valueFlow_apply]

theorem spaceFlow_symm (t : ℝ) : (spaceFlow hA t).symm = spaceFlow hA (-t) := by
  ext z
  rw [LinearIsometryEquiv.symm_apply_eq, ← spaceFlow_add, add_neg_cancel, spaceFlow_zero]

theorem valueFlow_symm (t : ℝ) : (valueFlow hX t).symm = valueFlow hX (-t) := by
  ext x
  rw [LinearIsometryEquiv.symm_apply_eq, ← valueFlow_add, add_neg_cancel, valueFlow_zero]

theorem spaceFlow_comm (t : ℝ) (z : Z) : A (spaceFlow hA t z) = spaceFlow hA t (A z) := by
  let +nondep : NormedAlgebra ℚ (Z →L[ℝ] Z) := .restrictScalars ℚ ℝ _
  exact congr($(((Commute.refl A).smul_right t).exp_right.eq) z)

theorem valueFlow_comm {Y : S →L[ℂ] S} (hY : Commute Y X) (t : ℝ) (x : S) :
    Y (valueFlow hX t x) = valueFlow hX t (Y x) := by
  have := FiniteDimensional.completeSpace ℂ S
  let +nondep : NormedAlgebra ℚ (S →L[ℂ] S) := .restrictScalars ℚ ℝ _
  exact congr($((hY.smul_right t).exp_right.eq) x)

theorem hasDerivAt_exp_smul_space (t : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) (NormedSpace.exp (t • A) * A) t :=
  hasDerivAt_exp_smul_const A t

theorem hasDerivAt_exp_smul_value (t : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) (NormedSpace.exp (t • X) * X) t :=
  have := FiniteDimensional.completeSpace ℂ S
  hasDerivAt_exp_smul_const X t

/-! ### The flow on functions -/

variable (A X) in
/-- The generator `φ ↦ ∂_{A z} φ + X φ`. -/
noncomputable def flowGen (φ : Z → S) (z : Z) : S := fderiv ℝ φ z (A z) + X (φ z)

/-- The flow on functions, `(U_t φ) z = e^{t X} φ (e^{t A} z)`. -/
noncomputable def flowFun (t : ℝ) (φ : Z → S) (z : Z) : S :=
  valueFlow hX t (φ (spaceFlow hA t z))

theorem norm_flowFun (t : ℝ) (φ : Z → S) (z : Z) :
    ‖flowFun hA hX t φ z‖ = ‖φ (spaceFlow hA t z)‖ := (valueFlow hX t).norm_map _

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℂ S] in
theorem contDiff_flowGen {φ : Z → S} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (flowGen A X φ) :=
  ((hφ.fderiv_right (by simp)).clm_apply A.contDiff).add ((X.contDiff.restrict_scalars ℝ).comp hφ)

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℂ S] in
theorem continuous_flowGen {φ : Z → S} (hφ : ContDiff ℝ 1 φ) : Continuous (flowGen A X φ) :=
  ((hφ.continuous_fderiv one_ne_zero).clm_apply A.continuous).add (X.continuous.comp hφ.continuous)

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℂ S] in
theorem hasCompactSupport_flowGen {φ : Z → S} (hφ : HasCompactSupport φ) :
    HasCompactSupport (flowGen A X φ) := by
  refine hφ.mono' fun z hz => ?_
  by_contra h
  refine hz ?_
  rw [flowGen, image_eq_zero_of_notMem_tsupport h, map_zero, add_zero,
    image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_fderiv_subset ℝ h'), zero_apply]

theorem contDiff_flowFun {n : WithTop ℕ∞} {φ : Z → S} (hφ : ContDiff ℝ n φ) (t : ℝ) :
    ContDiff ℝ n (flowFun hA hX t φ) :=
  ((valueFlow hX t).contDiff.restrict_scalars ℝ).comp (hφ.comp (spaceFlow hA t).contDiff)

theorem hasCompactSupport_flowFun {φ : Z → S} (hφ : HasCompactSupport φ) (t : ℝ) :
    HasCompactSupport (flowFun hA hX t φ) :=
  (hφ.comp_homeomorph (spaceFlow hA t).toHomeomorph).comp_left (map_zero (valueFlow hX t))

/-- The generator commutes with the flow. -/
theorem flowGen_flowFun {φ : Z → S} (hφ : Differentiable ℝ φ) (t : ℝ) :
    flowGen A X (flowFun hA hX t φ) = flowFun hA hX t (flowGen A X φ) := by
  funext z
  let W : S →L[ℝ] S := ((valueFlow hX t).toContinuousLinearEquiv : S →L[ℂ] S).restrictScalars ℝ
  have h1 : HasFDerivAt (flowFun hA hX t φ) (W ∘L fderiv ℝ φ (spaceFlow hA t z) ∘L
      ((spaceFlow hA t).toContinuousLinearEquiv : Z →L[ℝ] Z)) z :=
    W.hasFDerivAt.comp z ((hφ _).hasFDerivAt.comp z
      (spaceFlow hA t).toContinuousLinearEquiv.hasFDerivAt)
  rw [flowGen, h1.fderiv, flowFun, flowFun, flowGen, map_add, spaceFlow_comm,
    valueFlow_comm hX (Commute.refl X)]
  rfl

/-- The derivative of the flow in `t`. -/
theorem hasDerivAt_flowFun {φ : Z → S} (hφ : Differentiable ℝ φ) (z : Z) (t : ℝ) :
    HasDerivAt (fun t => flowFun hA hX t φ z) (flowFun hA hX t (flowGen A X φ) z) t := by
  let R : (S →L[ℂ] S) →L[ℝ] S →L[ℝ] S := ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ
  have h1 : HasDerivAt (fun t => spaceFlow hA t z) (spaceFlow hA t (A z)) t :=
    ((hasDerivAt_exp_smul_space (A := A) t).clm_apply (hasDerivAt_const t z)).congr_deriv
      (by rw [map_zero, add_zero]; rfl)
  have h2 := (hφ (spaceFlow hA t z)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := R.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_value (X := X) t)
  refine (h3.clm_apply h2).congr_deriv ?_
  rw [flowFun, flowGen, map_add, spaceFlow_comm, add_comm]
  rfl

/-! ### Operators that commute with the generator -/

/-- If a function `N` with values in the operators satisfies `∂_{A z} N = [N, X]`, then
`e^{t X} N(e^{t A} z) = N(z) e^{t X}`. -/
theorem valueFlow_apply_spaceFlow {N : Z → S →L[ℂ] S} (hN : Differentiable ℝ N)
    (h : ∀ z, fderiv ℝ N z (A z) = N z * X - X * N z) (t : ℝ) (z : Z) (x : S) :
    valueFlow hX t (N (spaceFlow hA t z) x) = N z (valueFlow hX t x) := by
  have h1 (t : ℝ) : HasDerivAt (fun t => N (spaceFlow hA t z))
      (N (spaceFlow hA t z) * X - X * N (spaceFlow hA t z)) t := by
    rw [← h]
    refine ((hN _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_exp_smul_space (A := A) t).clm_apply (hasDerivAt_const t z))).congr_deriv ?_
    rw [map_zero, add_zero, spaceFlow_comm]
    rfl
  have h2 (t : ℝ) : HasDerivAt (fun t : ℝ => NormedSpace.exp (-t • X))
      (-(X * NormedSpace.exp (-t • X))) t := by
    have := FiniteDimensional.completeSpace ℂ S
    refine ((hasDerivAt_exp_smul_const' X (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_
    rw [neg_one_smul]
  have h3 (t : ℝ) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * N (spaceFlow hA t z) *
      NormedSpace.exp (-t • X)) 0 t := by
    refine (((hasDerivAt_exp_smul_value (X := X) t).mul (h1 t)).mul (h2 t)).congr_deriv ?_
    simp only [Pi.mul_apply]
    generalize NormedSpace.exp (-t • X) = a
    noncomm_ring
  have h4 := is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt)
    (fun t => (h3 t).deriv) t 0
  simp only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one, spaceFlow_zero] at h4
  have h5 := congr($h4 (valueFlow hX t x))
  rw [← h5]
  change _ = valueFlow hX t (N (spaceFlow hA t z) (valueFlow hX (-t) (valueFlow hX t x)))
  rw [← valueFlow_add, neg_add_cancel, valueFlow_zero]

/-- The symbol `v ↦ D.symbolVec v` as a linear map. -/
private noncomputable def FirstOrder.symbolVecLM (D : FirstOrder ℂ Z S S) :
    Z →ₗ[ℝ] S →L[ℂ] S where
  toFun := D.symbolVec
  map_add' v w := by
    rw [FirstOrder.symbolVec, map_add, FirstOrder.symbolAt_add]
    rfl
  map_smul' c v := by
    rw [FirstOrder.symbolVec_smul]
    exact Complex.coe_smul c _

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℂ S] in
private theorem FirstOrder.symbolVecLM_apply (D : FirstOrder ℂ Z S S) (v : Z) :
    D.symbolVecLM v = D.symbolVec v := rfl

/-- An operator of first order that commutes with the generator is equivariant under the flow. -/
theorem FirstOrder.isEquivariant_flow {D : FirstOrder ℂ Z S S} (hD : Differentiable ℝ D.potential)
    (h : ∀ φ : Z → S, ContDiff ℝ ∞ φ → ∀ z,
      flowGen A X (D.apply φ) z = D.apply (flowGen A X φ) z) (t : ℝ) :
    D.IsEquivariant D (spaceFlow hA (-t)).toContinuousLinearEquiv (valueFlow hX t)
      (valueFlow hX t) := by
  -- constant functions give the potential
  have h1 (z : Z) : fderiv ℝ D.potential z (A z) = D.potential z * X - X * D.potential z := by
    ext x
    have h2 := h (fun _ => x) contDiff_const z
    have h3 : flowGen A X (fun _ : Z => x) = fun _ => X x := by
      funext z
      simp [flowGen]
    have h4 (y : S) : D.apply (fun _ : Z => y) = fun z => D.potential z y := by
      funext z
      simp [FirstOrder.apply_apply]
    have h5 : fderiv ℝ (fun z => D.potential z x) z (A z) = fderiv ℝ D.potential z (A z) x := by
      let R : (S →L[ℂ] S) →L[ℝ] S := (ContinuousLinearMap.apply ℂ S x).restrictScalars ℝ
      exact congr($((R.hasFDerivAt.comp z (hD z).hasFDerivAt).fderiv) (A z))
    rw [h3, h4, h4, flowGen, h5] at h2
    exact eq_sub_of_add_eq h2
  -- linear functions, at the point `0`, give the symbol
  have h3 (v : Z) : D.symbolVec (A v) = D.symbolVec v * X - X * D.symbolVec v := by
    ext x
    have h4 (v : Z) (x : S) (z : Z) : HasFDerivAt (fun z => ⟪v, z⟫_ℝ • x)
        ((innerSL ℝ v).smulRight x) z := ((innerSL ℝ v).smulRight x).hasFDerivAt
    have h5 : flowGen A X (fun z => ⟪v, z⟫_ℝ • x) =
        fun z => ⟪v, z⟫_ℝ • X x - ⟪A v, z⟫_ℝ • x := by
      funext z
      have h6 : ⟪v, A z⟫_ℝ = -⟪A v, z⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hA, neg_apply, inner_neg_left]
      rw [flowGen, (h4 v x z).fderiv, X.map_smul_of_tower, smulRight_apply, innerSL_apply_apply, h6,
        neg_smul]
      abel
    have h2 := h (fun z => ⟪v, z⟫_ℝ • x) ((innerSL ℝ v).smulRight x).contDiff 0
    rw [h5, flowGen, map_zero, map_zero, zero_add, FirstOrder.apply_apply, FirstOrder.apply_apply,
      (h4 v x 0).fderiv, ((h4 v (X x) 0).fun_sub (h4 (A v) x 0)).fderiv, map_sub] at h2
    simp only [inner_zero_right, zero_smul, sub_zero, map_zero, add_zero] at h2
    change X (D.symbolVec v x) = D.symbolVec v (X x) - D.symbolVec (A v) x at h2
    change D.symbolVec (A v) x = D.symbolVec v (X x) - X (D.symbolVec v x)
    rw [h2]
    abel
  -- the symbol as a linear map
  let N : Z →L[ℝ] S →L[ℂ] S := LinearMap.toContinuousLinearMap D.symbolVecLM
  have h6 (v : Z) : spaceFlow hA t (spaceFlow hA (-t) v) = v := by
    rw [← spaceFlow_add, add_neg_cancel, spaceFlow_zero]
  refine ⟨fun ξ x => ?_, fun z x => ?_⟩
  · obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ Z).surjective ξ
    have h7 : (InnerProductSpace.toDual ℝ Z v : Z →L[ℝ] ℝ) ∘L
        ((spaceFlow hA (-t)).toContinuousLinearEquiv.symm : Z →L[ℝ] Z) =
          innerSL ℝ (spaceFlow hA (-t) v) := by
      ext z
      exact ((spaceFlow hA (-t)).inner_map_eq_flip v z).symm
    have h8 := valueFlow_apply_spaceFlow hA hX N.differentiable (fun z => by
      rw [N.fderiv]
      exact h3 z) t (spaceFlow hA (-t) v) x
    rw [h6] at h8
    rw [h7]
    exact h8.symm
  · have h8 := valueFlow_apply_spaceFlow hA hX hD h1 t (spaceFlow hA (-t) z) x
    rw [h6] at h8
    exact h8.symm

omit [FiniteDimensional ℂ S] in
include hA in
/-- An operator of first order commutes with the generator, if the symbol `c` and the potential `N`
satisfy `c(A v) = [c(v), X]` and `∂_{A z} N = [N, X]`. -/
theorem FirstOrder.flowGen_apply_comm {D : FirstOrder ℂ Z S S} (hD : Differentiable ℝ D.potential)
    (hσ : ∀ v, D.symbolVec (A v) = D.symbolVec v * X - X * D.symbolVec v)
    (hN : ∀ z, fderiv ℝ D.potential z (A z) = D.potential z * X - X * D.potential z) {φ : Z → S}
    (hφ : ContDiff ℝ 2 φ) (z : Z) :
    flowGen A X (D.apply φ) z = D.apply (flowGen A X φ) z := by
  let Xr : S →L[ℝ] S := X.restrictScalars ℝ
  have h1 : HasFDerivAt φ (fderiv ℝ φ z) z := (hφ.differentiable two_ne_zero z).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) z) z :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
  -- the derivative of `D φ`
  have h3 : fderiv ℝ (D.apply φ) z (A z) = D.symbol (fderiv ℝ (fderiv ℝ φ) z (A z)) +
      (D.potential z (fderiv ℝ φ z (A z)) + fderiv ℝ D.potential z (A z) (φ z)) := by
    let R : (S →L[ℂ] S) →L[ℝ] S →L[ℝ] S := ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ
    exact congr($((((D.symbol.restrictScalars ℝ).hasFDerivAt.comp z h2).add
      ((R.hasFDerivAt.comp z (hD z).hasFDerivAt).clm_apply h1)).fderiv) (A z))
  -- the derivative of the generator
  have h4 : fderiv ℝ (flowGen A X φ) z = fderiv ℝ (fderiv ℝ φ) z (A z) + fderiv ℝ φ z ∘L A +
      Xr ∘L fderiv ℝ φ z := by
    refine HasFDerivAt.fderiv (((h2.clm_apply A.hasFDerivAt).add
      (Xr.hasFDerivAt.comp z h1)).congr_fderiv ?_)
    have h7 : IsSymmSndFDerivAt ℝ φ z := hφ.contDiffAt.isSymmSndFDerivAt (by simp)
    ext v
    have h8 := h7 v (A z)
    simp only [add_apply, comp_apply, flip_apply, h8]
    abel
  -- the symbol
  have h5 (T : Z →L[ℝ] S) : X (D.symbol T) = D.symbol (T ∘L A) + D.symbol (Xr ∘L T) := by
    set b := stdOrthonormalBasis ℝ Z
    have h7 : D.symbol (T ∘L A) = -∑ j, D.symbolVec (A (b j)) (T (b j)) := by
      have h8 (v : Z) : A v = ∑ k, ⟪b k, A v⟫_ℝ • b k := by
        simpa [b.repr_apply_apply] using (b.sum_repr (A v)).symm
      have h9 (j k) : ⟪b j, A (b k)⟫_ℝ = -⟪b k, A (b j)⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hA, neg_apply, inner_neg_left,
          real_inner_comm]
      have h10 (j) : D.symbolVec (A (b j)) (T (b j)) =
          ∑ k, ⟪b k, A (b j)⟫_ℝ • D.symbolVec (b k) (T (b j)) := by
        conv_lhs => rw [h8 (b j), ← D.symbolVecLM_apply, map_sum, _root_.sum_apply]
        exact Finset.sum_congr rfl fun k _ => by
          rw [map_smul, _root_.smul_apply, D.symbolVecLM_apply]
      have h11 (j) : D.symbolVec (b j) (T (A (b j))) =
          ∑ k, ⟪b k, A (b j)⟫_ℝ • D.symbolVec (b j) (T (b k)) := by
        conv_lhs => rw [h8 (b j), map_sum, map_sum]
        simp only [map_smul, ContinuousLinearMap.map_smul_of_tower]
      rw [D.symbol_eq_sum_symbolVec b]
      simp only [comp_apply, h10, h11]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [h9, neg_smul]
    rw [h7, D.symbol_eq_sum_symbolVec b, D.symbol_eq_sum_symbolVec b, map_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hσ]
    change _ = -(D.symbolVec (b j) (X (T (b j))) - X (D.symbolVec (b j) (T (b j)))) +
      D.symbolVec (b j) (X (T (b j)))
    abel
  have h6 := congr($(hN z) (φ z))
  rw [flowGen, h3, FirstOrder.apply_apply, FirstOrder.apply_apply, h4, map_add, map_add, map_add,
    h5, h6, flowGen, map_add]
  change _ + (_ + (D.potential z (X (φ z)) - X (D.potential z (φ z)))) + _ = _
  abel

/-! ### The flow on `L²` -/

variable [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [μ.IsAddHaarMeasure]

/-- The derivative of `t ↦ ⟪U_t φ, ψ⟫` for a test function `φ` and `ψ` in `L²`. -/
theorem hasDerivAt_integral_inner_flowFun {φ ψ : Z → S} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hψ : MemLp ψ 2 μ) (t : ℝ) :
    HasDerivAt (fun t => ∫ z, ⟪flowFun hA hX t φ z, ψ z⟫_ℂ ∂μ)
      (∫ z, ⟪flowFun hA hX t (flowGen A X φ) z, ψ z⟫_ℂ ∂μ) t := by
  have hg := continuous_flowGen (A := A) (X := X) hφ
  have hgc := hasCompactSupport_flowGen (A := A) (X := X) hc
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  obtain ⟨ρ, hρ⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  have hloc : Integrable ((Metric.closedBall (0 : Z) ρ).indicator fun z => C * ‖ψ z‖) μ := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact (((hψ.locallyIntegrable one_le_two).integrableOn_isCompact
      (isCompact_closedBall 0 ρ)).norm).const_mul C
  have hcont (g : Z → S) (hg : Continuous g) (t : ℝ) : Continuous (flowFun hA hX t g) :=
    (valueFlow hX t).continuous.comp (hg.comp (spaceFlow hA t).continuous)
  have h1 (t : ℝ) : AEStronglyMeasurable (fun z => ⟪flowFun hA hX t φ z, ψ z⟫_ℂ) μ :=
    (hcont φ hφ.continuous t).aestronglyMeasurable.inner hψ.aestronglyMeasurable
  have h2 : Integrable (fun z => ⟪flowFun hA hX t φ z, ψ z⟫_ℂ) μ :=
    MemLp.integrable_inner ℂ ((hcont φ hφ.continuous t).memLp_of_hasCompactSupport
      (hasCompactSupport_flowFun hA hX hc t)) hψ
  have h3 : AEStronglyMeasurable (fun z => ⟪flowFun hA hX t (flowGen A X φ) z, ψ z⟫_ℂ) μ :=
    (hcont _ hg t).aestronglyMeasurable.inner hψ.aestronglyMeasurable
  have h4 (z : Z) (t : ℝ) : ‖⟪flowFun hA hX t (flowGen A X φ) z, ψ z⟫_ℂ‖ ≤
      (Metric.closedBall (0 : Z) ρ).indicator (fun z => C * ‖ψ z‖) z := by
    by_cases hz : z ∈ Metric.closedBall (0 : Z) ρ
    · rw [indicator_of_mem hz]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_flowFun]
      gcongr
      exact hC _
    · have h1 : flowGen A X φ (spaceFlow hA t z) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
        simpa using hρ h
      rw [indicator_of_notMem hz, flowFun, h1, map_zero, inner_zero_left, norm_zero]
  have h5 (z : Z) (t : ℝ) : HasDerivAt (fun t => ⟪flowFun hA hX t φ z, ψ z⟫_ℂ)
      ⟪flowFun hA hX t (flowGen A X φ) z, ψ z⟫_ℂ t := by
    have h6 := (hasDerivAt_flowFun hA hX (hφ.differentiable one_ne_zero) z t).inner ℂ
      (hasDerivAt_const t (ψ z))
    rwa [inner_zero_right, zero_add] at h6
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
    (.of_forall h1) h2 h3 (.of_forall fun z t _ => h4 z t) hloc
    (.of_forall fun z t _ => h5 z t)).2

/-- The unitary flow on `L²`, `(U_t u) z = e^{t X} u (e^{t A} z)`. -/
noncomputable def l2Flow (t : ℝ) : Lp S 2 μ ≃ₗᵢ[ℂ] Lp S 2 μ :=
  Lp.transport μ (spaceFlow hA (-t)).toContinuousLinearEquiv (valueFlow hX t)

theorem coeFn_l2Flow (t : ℝ) {u : Lp S 2 μ} {φ : Z → S} (h : u =ᵐ[μ] φ) :
    l2Flow hA hX μ t u =ᵐ[μ] flowFun hA hX t φ := by
  refine (Lp.coeFn_transport_isometry _ _ h).trans (.of_forall fun z => ?_)
  rw [spaceFlow_symm, neg_neg]
  rfl

theorem l2Flow_add (s t : ℝ) (u : Lp S 2 μ) :
    l2Flow hA hX μ (s + t) u = l2Flow hA hX μ s (l2Flow hA hX μ t u) := by
  rw [l2Flow, l2Flow, l2Flow, ← Lp.transport_trans]
  congr 2
  · ext z
    exact (congrArg (spaceFlow hA · z) (by ring)).trans (spaceFlow_add hA (-s) (-t) z)
  · ext x
    exact valueFlow_add hX s t x

@[simp]
theorem l2Flow_zero (u : Lp S 2 μ) : l2Flow hA hX μ 0 u = u :=
  Lp.ext ((coeFn_l2Flow hA hX μ 0 (ae_eq_refl u)).trans (.of_forall fun z => by simp [flowFun]))

theorem inner_l2Flow_left (t : ℝ) (u v : Lp S 2 μ) :
    ⟪l2Flow hA hX μ t u, v⟫_ℂ = ⟪u, l2Flow hA hX μ (-t) v⟫_ℂ := by
  rw [← (l2Flow hA hX μ t).inner_map_map u, ← l2Flow_add, add_neg_cancel, l2Flow_zero]

/-- **Eigenvectors of the generator.** `ψ` in `L²` satisfies `G ψ = i s ψ` in the sense of
distributions, for the generator `G` of the flow, if and only if `U_t ψ = e^{i s t} ψ` for all
`t`. -/
theorem forall_l2Flow_eq_iff (s : ℝ) (ψ : Lp S 2 μ) :
    (∀ t : ℝ, l2Flow hA hX μ t ψ = Complex.exp (t * (Complex.I * s)) • ψ) ↔
      ∀ φ : Z → S, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ z, ⟪flowGen A X φ z, ψ z⟫_ℂ ∂μ = -(Complex.I * s) * ∫ z, ⟪φ z, ψ z⟫_ℂ ∂μ := by
  -- the matrix element `⟪U_t φ, ψ⟫` for a test function `φ`
  have key {φ : Z → S} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (t : ℝ) :
      ∫ z, ⟪flowFun hA hX t φ z, ψ z⟫_ℂ ∂μ =
        ⟪(hφ.continuous.memLp_of_hasCompactSupport hc).toLp φ, l2Flow hA hX μ (-t) ψ⟫_ℂ := by
    rw [← inner_l2Flow_left, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_l2Flow hA hX μ t (hφ.continuous.memLp_of_hasCompactSupport
      hc (p := 2) (μ := μ)).coeFn_toLp] with z hz
    rw [hz]
  constructor
  · intro h φ hφ hc
    have h1 := hasDerivAt_integral_inner_flowFun hA hX μ (hφ.of_le (by simp)) hc (Lp.memLp ψ) 0
    have h2 (t : ℝ) : ∫ z, ⟪flowFun hA hX t φ z, ψ z⟫_ℂ ∂μ =
        Complex.exp (t * -(Complex.I * s)) * ∫ z, ⟪φ z, ψ z⟫_ℂ ∂μ := by
      have h3 := key hφ hc 0
      rw [neg_zero, l2Flow_zero] at h3
      rw [key hφ hc, h, inner_smul_right, ← h3]
      simp [flowFun]
    simp only [h2] at h1
    have h4 : HasDerivAt (fun t : ℝ => Complex.exp (t * -(Complex.I * s)) * ∫ z, ⟪φ z, ψ z⟫_ℂ ∂μ)
        (-(Complex.I * s) * ∫ z, ⟪φ z, ψ z⟫_ℂ ∂μ) 0 := by
      have h5 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (-(Complex.I * s))).cexp).mul_const
        (∫ z, ⟪φ z, ψ z⟫_ℂ ∂μ)
      simpa using h5
    have h6 := h1.unique h4
    simpa [flowFun] using h6
  · intro h t
    -- the matrix elements satisfy a linear differential equation
    have h1 {φ : Z → S} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (t : ℝ) :
        Complex.exp (t * (Complex.I * s)) * ∫ z, ⟪flowFun hA hX t φ z, ψ z⟫_ℂ ∂μ =
          ∫ z, ⟪φ z, ψ z⟫_ℂ ∂μ := by
      have h2 (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (t * (Complex.I * s)) *
          ∫ z, ⟪flowFun hA hX t φ z, ψ z⟫_ℂ ∂μ) 0 t := by
        have h3 := hasDerivAt_integral_inner_flowFun hA hX μ (hφ.of_le (by simp)) hc
          (Lp.memLp ψ) t
        rw [← flowGen_flowFun hA hX (hφ.differentiable (by simp)),
          h _ (contDiff_flowFun hA hX hφ t) (hasCompactSupport_flowFun hA hX hc t)] at h3
        have h4 := ((hasDerivAt_id t).ofReal_comp.mul_const (Complex.I * s)).cexp
        refine (h4.mul h3).congr_deriv ?_
        simp only [id_eq, Complex.ofReal_one]
        ring
      have h5 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt)
        (fun t => (h2 t).deriv) t 0
      simpa [flowFun] using h5
    refine (Lp.dense_hasCompactSupport_contDiff (F := S) (μ := μ) (p := 2)
      (by simp)).eq_of_inner_right ℂ fun u hu => ?_
    obtain ⟨φ, hu, hc, hφ⟩ := hu
    have h6 : (hφ.continuous.memLp_of_hasCompactSupport hc).toLp φ = u :=
      Lp.ext ((MemLp.coeFn_toLp _).trans hu.symm)
    have h7 := h1 hφ hc (-t)
    rw [key hφ hc, neg_neg, h6] at h7
    have h8 : ∫ z, ⟪φ z, ψ z⟫_ℂ ∂μ = ⟪u, ψ⟫_ℂ := by
      have h9 := key hφ hc 0
      rw [neg_zero, l2Flow_zero, h6] at h9
      rw [← h9]
      simp [flowFun]
    rw [inner_smul_right, ← h8, ← h7, ← mul_assoc, ← Complex.exp_add]
    simp
