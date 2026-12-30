/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.CliffordRep
import Geomlib.Operators.DiracExamples
import Geomlib.Operators.OscillatorBound
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Supercharges of first order

Let `Z` and `Θ` be Euclidean spaces, `θ` a Clifford representation of `Θ` on `S`, `E : Z → Θ` a
linear map and `V : Z → Θ` a function. We consider the operator

`Q = θ(E p + V) = -i ∑ j, θ(E e_j) ∂_j + θ(V)`,  `p = -i ∂`,

on functions `Z → S`. In supersymmetric quantum mechanics the supercharges have this form: `Z` is
the space of the bosons and `Θ` the space of the fermions. The anticommutator of two such operators
is

`-∑ i j, ⟪E e_i, E' e_j⟫ ∂_i ∂_j - i ∂_{Eᵗ V' + E'ᵗ V} - i ∑ e, θ(e) θ(M e) + ⟪V, V'⟫`

with `M = (D V') Eᵗ + (D V) E'ᵗ`, where `D V` is the derivative of `V` (`superOp_anticomm`).

A pair of skew maps, `A` on `Z` and `B` on `Θ`, gives the infinitesimal symmetry
`-i (∂_{A z} + ½ ∑ e, θ(e) θ(B e))` (`rotOp`).

## Main definitions

* `superOp θ E V`: the operator `Q`, an element of `FirstOrder ℂ Z S S`.
* `rotOp θ A B`.

## Main statements

* `superOp_anticomm`, `superOp_anticomm_mul`: the anticommutator with a second operator of this
  kind, and with `θ(n)` for a function `n : Z → Θ`.
* `superOp_apply_apply`: the square `Q² = -½ Δ + …` for an isometry `E`.
* `superOp_formalAdjoint`, `integral_norm_sq_superOp_apply`: `Q` is formally self-adjoint, and
  `‖Q φ‖² = ⟪φ, Q² φ⟫`.
* `superOp_apply_fun_smul`, `rotOp_fun_smul`: the product rules.
* `integral_inner_rotOp`: `rotOp θ A B` is formally self-adjoint for skew `A` and `B`.
* `exists_radial_cutoff_seq`: cut-off functions which commute with all rotations, and
  `exists_isometry_invariant_cutoff_seq` with the invariance under all linear isometries.
-/

open Finset InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff
open ContinuousLinearMap (adjoint)

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {ι : Type*} [Fintype ι]

/-! ### The operator -/

/-- The operator `θ(E p + V)` with `p = -i ∂`: `φ ↦ -i ∑ j, θ(E e_j) ∂_j φ + θ(V) φ`. -/
noncomputable def superOp (θ : Θ →ₗ[ℝ] S →L[ℂ] S) (E : Z →L[ℝ] Θ) (V : Z → Θ) :
    FirstOrder ℂ Z S S where
  symbol := (FirstOrder.ofCoeff ((-Complex.I) • (θ ∘ₗ E.toLinearMap))
    (stdOrthonormalBasis ℝ Z)).symbol
  potential z := θ (V z)

variable (θ : Θ →ₗ[ℝ] S →L[ℂ] S) (E E' : Z →L[ℝ] Θ) (V V' : Z → Θ)

@[simp]
theorem superOp_potential (z : Z) : (superOp θ E V).potential z = θ (V z) := rfl

@[simp]
theorem symbolVec_superOp (v : Z) : (superOp θ E V).symbolVec v = (-Complex.I) • θ (E v) :=
  FirstOrder.symbolVec_ofCoeff ((-Complex.I) • (θ ∘ₗ E.toLinearMap)) (stdOrthonormalBasis ℝ Z) v

/-- The operator in an arbitrary orthonormal basis. -/
theorem superOp_apply (b : OrthonormalBasis ι ℝ Z) (φ : Z → S) (z : Z) :
    (superOp θ E V).apply φ z =
      -(Complex.I • ∑ j, θ (E (b j)) (fderiv ℝ φ z (b j))) + θ (V z) (φ z) := by
  rw [FirstOrder.apply_apply, FirstOrder.symbol_eq_sum_symbolVec b]
  simp only [symbolVec_superOp, _root_.smul_apply, ← smul_sum, neg_smul _ (Finset.sum _ _),
    superOp_potential]

variable {θ V V'}

/-- The part of order one and the part of order zero. -/
theorem superOp_apply_eq_add (φ : Z → S) (z : Z) :
    (superOp θ E V).apply φ z = (superOp θ E 0).apply φ z + θ (V z) (φ z) := by
  rw [superOp_apply _ _ _ (stdOrthonormalBasis ℝ Z), superOp_apply _ _ _ (stdOrthonormalBasis ℝ Z)]
  simp

theorem superOp_apply_add {φ ψ : Z → S} {z : Z} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) :
    (superOp θ E V).apply (fun y => φ y + ψ y) z =
      (superOp θ E V).apply φ z + (superOp θ E V).apply ψ z := by
  rw [FirstOrder.apply_apply, FirstOrder.apply_apply, FirstOrder.apply_apply,
    fderiv_fun_add hφ hψ, map_add, map_add]
  abel

omit [FiniteDimensional ℝ Z] in
/-- The derivative of `θ(n) φ`, for functions `n` and `φ`. -/
theorem HasFDerivAt.cliffordRep_apply [FiniteDimensional ℝ Θ] (θ : Θ →ₗ[ℝ] S →L[ℂ] S) {n : Z → Θ}
    {n' : Z →L[ℝ] Θ} {φ : Z → S} {φ' : Z →L[ℝ] S} {z : Z} (hn : HasFDerivAt n n' z)
    (hφ : HasFDerivAt φ φ' z) :
    HasFDerivAt (fun y => θ (n y) (φ y))
      ((θ (n z)).restrictScalars ℝ ∘L φ' +
        (LinearMap.toContinuousLinearMap (((ContinuousLinearMap.apply ℂ S (φ z)).restrictScalars
          ℝ).toLinearMap ∘ₗ θ)) ∘L n') z := by
  let Θ' : Θ →L[ℝ] S →L[ℝ] S := LinearMap.toContinuousLinearMap
    ((ContinuousLinearMap.restrictScalarsₗ ℂ S S ℝ ℝ) ∘ₗ θ)
  exact (Θ'.hasFDerivAt.comp z hn).clm_apply hφ

omit [FiniteDimensional ℝ Z] in
theorem fderiv_cliffordRep_apply [FiniteDimensional ℝ Θ] (θ : Θ →ₗ[ℝ] S →L[ℂ] S) {n : Z → Θ}
    {φ : Z → S} {z : Z} (hn : DifferentiableAt ℝ n z) (hφ : DifferentiableAt ℝ φ z) (v : Z) :
    fderiv ℝ (fun y => θ (n y) (φ y)) z v =
      θ (n z) (fderiv ℝ φ z v) + θ (fderiv ℝ n z v) (φ z) := by
  rw [(HasFDerivAt.cliffordRep_apply θ hn.hasFDerivAt hφ.hasFDerivAt).fderiv]
  rfl

/-- The bilinear of the fermions with a map that is given on an orthonormal basis of `Z`. -/
theorem cliffordBilin_comp_adjoint [FiniteDimensional ℝ Θ] (θ : Θ →ₗ[ℝ] S →L[ℂ] S)
    (E F : Z →L[ℝ] Θ) (b : OrthonormalBasis ι ℝ Z) :
    cliffordBilin θ (F ∘L adjoint E) = ∑ j, θ (E (b j)) * θ (F (b j)) := by
  set f := stdOrthonormalBasis ℝ Θ
  have h1 (i) : θ (F (adjoint E (f i))) = ∑ j, ⟪f i, E (b j)⟫_ℝ • θ (F (b j)) := by
    conv_lhs => rw [← b.sum_repr (adjoint E (f i)), map_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm]
  have h2 (j) : θ (E (b j)) = ∑ i, ⟪f i, E (b j)⟫_ℝ • θ (f i) := by
    conv_lhs => rw [← f.sum_repr (E (b j)), map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, f.repr_apply_apply]
  rw [cliffordBilin_eq_sum θ _ f]
  simp only [ContinuousLinearMap.comp_apply, h1, h2, mul_sum, sum_mul, mul_smul_comm,
    smul_mul_assoc]
  exact sum_comm

/-! ### The anticommutator -/

section anticomm

variable [FiniteDimensional ℝ Θ] {φ : Z → S} {z : Z}

/-- The anticommutator with the operator `θ(n)`. It needs only one derivative of `φ`. -/
theorem superOp_anticomm_mul (hθ : IsCliffordRep θ) {n : Z → Θ} (hφ : DifferentiableAt ℝ φ z)
    (hn : DifferentiableAt ℝ n z) :
    (superOp θ E V).apply (fun y => θ (n y) (φ y)) z + θ (n z) ((superOp θ E V).apply φ z) =
      -(Complex.I • fderiv ℝ φ z (adjoint E (n z))) -
      Complex.I • cliffordBilin θ (fderiv ℝ n z ∘L adjoint E) (φ z) + ⟪V z, n z⟫_ℝ • φ z := by
  set b := stdOrthonormalBasis ℝ Z
  have h1 : fderiv ℝ φ z (adjoint E (n z)) = ∑ j, ⟪E (b j), n z⟫_ℝ • fderiv ℝ φ z (b j) := by
    conv_lhs => rw [← b.sum_repr (adjoint E (n z)), map_sum]
    exact sum_congr rfl fun j _ => by
      rw [map_smul, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [superOp_apply _ _ _ b, superOp_apply _ _ _ b, cliffordBilin_comp_adjoint θ _ _ b, h1,
    ← hθ.anticomm_apply (V z)]
  simp only [fderiv_cliffordRep_apply θ hn hφ, map_add, map_neg, map_smul, map_sum,
    sum_add_distrib, ← hθ.anticomm_apply (E _), _root_.sum_apply, smul_add]
  have h2 (j) : (θ (E (b j)) * θ (fderiv ℝ n z (b j))) (φ z) =
    θ (E (b j)) (θ (fderiv ℝ n z (b j)) (φ z)) := rfl
  simp only [h2]
  abel

omit [FiniteDimensional ℝ Θ] in
/-- The anticommutator of the parts of order one. -/
theorem superOp_anticomm_zero (hθ : IsCliffordRep θ) (hφ : ContDiffAt ℝ 2 φ z)
    (b : OrthonormalBasis ι ℝ Z) :
    (superOp θ E 0).apply ((superOp θ E' 0).apply φ) z +
      (superOp θ E' 0).apply ((superOp θ E 0).apply φ) z =
    -∑ i, ∑ j, ⟪E (b i), E' (b j)⟫_ℝ • fderiv ℝ (fderiv ℝ φ) z (b i) (b j) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 (E E' : Z →L[ℝ] Θ) : (superOp θ E 0).apply ((superOp θ E' 0).apply φ) z =
      -∑ i, ∑ j, θ (E (b i)) (θ (E' (b j)) (fderiv ℝ (fderiv ℝ φ) z (b i) (b j))) := by
    have h3 : (superOp θ E' 0).apply φ =
        fun y => -(Complex.I • ∑ j, θ (E' (b j)) (fderiv ℝ φ y (b j))) := by
      funext y
      rw [superOp_apply _ _ _ b]
      simp
    have h4 (j) : HasFDerivAt (fun y => θ (E' (b j)) (fderiv ℝ φ y (b j)))
        ((θ (E' (b j))).restrictScalars ℝ ∘L (fderiv ℝ (fderiv ℝ φ) z).flip (b j)) z :=
      ((θ (E' (b j))).restrictScalars ℝ).hasFDerivAt.comp z
        (((ContinuousLinearMap.apply ℝ S (b j)).hasFDerivAt).comp z h1.hasFDerivAt)
    have h5 (v : Z) : fderiv ℝ ((superOp θ E' 0).apply φ) z v =
        -(Complex.I • ∑ j, θ (E' (b j)) (fderiv ℝ (fderiv ℝ φ) z v (b j))) := by
      rw [h3, ((HasFDerivAt.fun_sum fun j _ => h4 j).fun_const_smul Complex.I).fun_neg.fderiv]
      simp [_root_.sum_apply]
    rw [superOp_apply _ _ _ b]
    simp only [h5, map_neg, map_smul, map_sum, sum_neg_distrib, ← smul_sum, smul_neg, neg_neg,
      smul_smul, Complex.I_mul_I, Pi.zero_apply, map_zero, _root_.zero_apply, add_zero, neg_smul,
      one_smul]
  have hs (i j) : fderiv ℝ (fderiv ℝ φ) z (b i) (b j) = fderiv ℝ (fderiv ℝ φ) z (b j) (b i) :=
    (hφ.isSymmSndFDerivAt (by simp)).eq _ _
  rw [h2, h2, ← neg_add]
  congr 1
  conv_lhs => enter [2]; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs j i, hθ.anticomm_apply]

omit [FiniteDimensional ℝ Θ] in
/-- The part of order one of a function of class `C²` is differentiable. -/
theorem differentiableAt_superOp_zero_apply (hφ : ContDiffAt ℝ 2 φ z) :
    DifferentiableAt ℝ ((superOp θ E 0).apply φ) z := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : (superOp θ E 0).apply φ = fun y => (superOp θ E 0).symbol (fderiv ℝ φ y) := by
    funext y
    simp [FirstOrder.apply_apply]
  rw [h2]
  exact ((superOp θ E 0).symbol.restrictScalars ℝ).differentiableAt.comp z h1

/-- **The anticommutator of two supercharges** `θ(E p + V)` and `θ(E' p + V')`. -/
theorem superOp_anticomm (hθ : IsCliffordRep θ) (hφ : ContDiffAt ℝ 2 φ z)
    (hV : DifferentiableAt ℝ V z) (hV' : DifferentiableAt ℝ V' z) (b : OrthonormalBasis ι ℝ Z) :
    (superOp θ E V).apply ((superOp θ E' V').apply φ) z +
      (superOp θ E' V').apply ((superOp θ E V).apply φ) z =
    -(∑ i, ∑ j, ⟪E (b i), E' (b j)⟫_ℝ • fderiv ℝ (fderiv ℝ φ) z (b i) (b j)) -
      Complex.I • fderiv ℝ φ z (adjoint E (V' z) + adjoint E' (V z)) -
      Complex.I • cliffordBilin θ (fderiv ℝ V' z ∘L adjoint E + fderiv ℝ V z ∘L adjoint E') (φ z) +
      ⟪V z, V' z⟫_ℝ • φ z := by
  have h0 : DifferentiableAt ℝ φ z := hφ.differentiableAt two_ne_zero
  have h1 {V V' : Z → Θ} (E E' : Z →L[ℝ] Θ) (hV' : DifferentiableAt ℝ V' z) :
      (superOp θ E V).apply ((superOp θ E' V').apply φ) z =
        (superOp θ E 0).apply ((superOp θ E' 0).apply φ) z +
          θ (V z) ((superOp θ E' 0).apply φ z) +
          (superOp θ E 0).apply (fun y => θ (V' y) (φ y)) z + θ (V z) (θ (V' z) (φ z)) := by
    have h2 : (superOp θ E' V').apply φ =
        fun y => (superOp θ E' 0).apply φ y + θ (V' y) (φ y) := by
      funext y
      exact superOp_apply_eq_add _ _ _
    rw [h2, superOp_apply_add _ (differentiableAt_superOp_zero_apply _ hφ)
      (HasFDerivAt.cliffordRep_apply θ hV'.hasFDerivAt h0.hasFDerivAt).differentiableAt,
      superOp_apply_eq_add _ ((superOp θ E' 0).apply φ),
      superOp_apply_eq_add _ (fun y => θ (V' y) (φ y))]
    abel
  have h3 := superOp_anticomm_zero E E' hθ hφ b
  have h4 := superOp_anticomm_mul (V := 0) E hθ h0 hV'
  have h5 := superOp_anticomm_mul (V := 0) E' hθ h0 hV
  rw [Pi.zero_apply, inner_zero_left, zero_smul, add_zero] at h4 h5
  rw [h1 E E' hV', h1 E' E hV, ← hθ.anticomm_apply (V z), map_add, map_add, _root_.add_apply]
  rw [← h3]
  linear_combination (norm := module) h4 + h5

/-- **The square of a supercharge** `θ(E p + V)` for an isometry `E`. -/
theorem superOp_apply_apply (hθ : IsCliffordRep θ) (hE : ∀ v, ‖E v‖ = ‖v‖) {φ : Z → S}
    (hφ : ContDiff ℝ 2 φ) (hV : DifferentiableAt ℝ V z) :
    (superOp θ E V).apply ((superOp θ E V).apply φ) z =
      -((1 / 2 : ℝ) • Δ φ z) - Complex.I • fderiv ℝ φ z (adjoint E (V z)) -
      Complex.I • cliffordBilin θ (fderiv ℝ V z ∘L adjoint E) (φ z) +
      (‖V z‖ ^ 2 / 2) • φ z := by
  classical
  set b := stdOrthonormalBasis ℝ Z
  have hE' (v w : Z) : ⟪E v, E w⟫_ℝ = ⟪v, w⟫_ℝ :=
    (LinearIsometry.mk E.toLinearMap hE).inner_map_map v w
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have h2 : ∑ i, ∑ j, ⟪E (b i), E (b j)⟫_ℝ • fderiv ℝ (fderiv ℝ φ) z (b i) (b j) = Δ φ z := by
    rw [laplacian_eq_sum_fderiv b hφ]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i (fun j _ hj => by
        rw [hE', b.inner_eq_zero hj.symm, zero_smul]) (by simp), hE',
      real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, one_smul,
      fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  have h := superOp_anticomm E E hθ hφ.contDiffAt hV hV b
  rw [h2, map_add, map_add, _root_.add_apply, real_inner_self_eq_norm_sq, ← two_smul ℝ] at h
  rw [← one_smul ℝ ((superOp θ E V).apply _ z), show (1 : ℝ) = 1 / 2 * 2 by norm_num, mul_smul, h]
  module

end anticomm

/-! ### The product rule, regularity and the formal adjoint -/

/-- The product rule for a real function `χ`. -/
theorem superOp_apply_fun_smul {χ : Z → ℝ} {φ : Z → S} {z : Z} (hχ : DifferentiableAt ℝ χ z)
    (hφ : DifferentiableAt ℝ φ z) :
    (superOp θ E V).apply (fun y => χ y • φ y) z =
      χ z • (superOp θ E V).apply φ z - Complex.I • θ (E (gradient χ z)) (φ z) := by
  rw [FirstOrder.apply_fun_smul _ hχ hφ]
  have h : (superOp θ E V).symbolAt (fderiv ℝ χ z) = (superOp θ E V).symbolVec (gradient χ z) := by
    rw [FirstOrder.symbolVec, gradient]
    congr 1
    ext v
    simp
  rw [h, symbolVec_superOp, neg_smul, _root_.neg_apply, _root_.smul_apply, sub_eq_add_neg]

variable [FiniteDimensional ℝ Θ]

theorem continuous_superOp_potential (hV : Continuous V) :
    Continuous (superOp θ E V).potential :=
  (LinearMap.toContinuousLinearMap θ).continuous.comp hV

theorem isLocallyBounded_superOp [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z)
    (hV : Continuous V) : (superOp θ E V).IsLocallyBounded μ :=
  .of_continuous _ (continuous_superOp_potential E hV)

/-- If `V` and `φ` are smooth, then so is the value of the operator. -/
theorem contDiff_superOp_apply (hV : ContDiff ℝ ∞ V) {φ : Z → S} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ ((superOp θ E V).apply φ) := by
  let Θ' : Θ →L[ℝ] S →L[ℝ] S := LinearMap.toContinuousLinearMap
    ((ContinuousLinearMap.restrictScalarsₗ ℂ S S ℝ ℝ) ∘ₗ θ)
  exact (((superOp θ E V).symbol.restrictScalars ℝ).contDiff.comp (hφ.fderiv_right (by simp))).add
    ((Θ'.contDiff.comp hV).clm_apply hφ)

omit [FiniteDimensional ℝ Θ] in
theorem hasCompactSupport_superOp_apply {φ : Z → S} (hφ : HasCompactSupport φ) :
    HasCompactSupport ((superOp θ E V).apply φ) := by
  refine hφ.mono' fun z hz => ?_
  by_contra h
  refine hz ?_
  rw [FirstOrder.apply_apply, image_eq_zero_of_notMem_tsupport h, map_zero, add_zero,
    image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_fderiv_subset ℝ h'), map_zero]

section adjoint

variable [CompleteSpace S]

omit [FiniteDimensional ℝ Θ] in
/-- The operator is its own formal adjoint. -/
theorem superOp_formalAdjoint (hθ : IsCliffordRep θ) :
    (superOp θ E V).formalAdjoint = superOp θ E V := by
  refine FirstOrder.ext_symbolAt (fun ξ => ?_) (funext fun z => (hθ.isSelfAdjoint (V z)).adjoint_eq)
  have h : ξ = innerSL ℝ ((toDual ℝ Z).symm ξ) := by
    ext v
    simp
  rw [FirstOrder.symbolAt_formalAdjoint, h]
  change -adjoint ((superOp θ E V).symbolVec _) = (superOp θ E V).symbolVec _
  rw [symbolVec_superOp, map_smulₛₗ, (hθ.isSelfAdjoint _).adjoint_eq]
  simp

/-- `∫ ⟪Q φ, ψ⟫ = ∫ ⟪φ, Q ψ⟫`. -/
theorem integral_inner_superOp_apply [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z)
    [μ.IsAddHaarMeasure] (hθ : IsCliffordRep θ) (hV : Continuous V) {φ ψ : Z → S}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ z, ⟪(superOp θ E V).apply φ z, ψ z⟫_ℂ ∂μ = ∫ z, ⟪φ z, (superOp θ E V).apply ψ z⟫_ℂ ∂μ := by
  conv_rhs => rw [← superOp_formalAdjoint E hθ]
  exact FirstOrder.integral_inner_apply (isLocallyBounded_superOp E μ hV) hφ hψ hc

/-- `∫ ‖Q φ‖² = ∫ ⟪φ, Q (Q φ)⟫`. -/
theorem integral_norm_sq_superOp_apply [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z)
    [μ.IsAddHaarMeasure] (hθ : IsCliffordRep θ) (hV : ContDiff ℝ ∞ V) {φ : Z → S}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ((∫ z, ‖(superOp θ E V).apply φ z‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∫ z, ⟪φ z, (superOp θ E V).apply ((superOp θ E V).apply φ) z⟫_ℂ ∂μ := by
  rw [← integral_inner_superOp_apply E μ hθ hV.continuous (hφ.of_le (by simp))
    ((contDiff_superOp_apply E hV hφ).of_le (by simp)) (hasCompactSupport_superOp_apply E hc),
    ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp [inner_self_eq_norm_sq_to_K]

end adjoint

/-! ### Infinitesimal rotations -/

section rotation

/-- The infinitesimal symmetry `-i (∂_{A z} + ½ ∑ e, θ(e) θ(B e))` for a linear vector field `A z`
on `Z` and a linear map `B` of `Θ`. -/
noncomputable def rotOp (θ : Θ →ₗ[ℝ] S →L[ℂ] S) (A : Z →L[ℝ] Z) (B : Θ →L[ℝ] Θ) (φ : Z → S)
    (z : Z) : S :=
  -(Complex.I • (fderiv ℝ φ z (A z) + (1 / 2 : ℝ) • cliffordBilin θ B (φ z)))

variable {A : Z →L[ℝ] Z} {B : Θ →L[ℝ] Θ}

omit [FiniteDimensional ℝ Z] in
/-- The operator commutes with a function that is constant along the vector field `A z`. -/
theorem rotOp_fun_smul {χ : Z → ℝ} {φ : Z → S} {z : Z} (hχ : DifferentiableAt ℝ χ z)
    (hφ : DifferentiableAt ℝ φ z) (h : fderiv ℝ χ z (A z) = 0) :
    rotOp θ A B (fun y => χ y • φ y) z = χ z • rotOp θ A B φ z := by
  rw [rotOp, rotOp, fderiv_fun_smul hχ hφ]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, h, zero_smul,
    add_zero, ContinuousLinearMap.map_smul_of_tower]
  module

omit [FiniteDimensional ℝ Z] in
/-- `⟪x, A x⟫ = 0` for a skew map. -/
theorem ContinuousLinearMap.inner_apply_self_of_skew [CompleteSpace Z] (hA : adjoint A = -A)
    (x : Z) : ⟪x, A x⟫_ℝ = 0 := by
  have h := ContinuousLinearMap.adjoint_inner_left A x x
  rw [hA, _root_.neg_apply, inner_neg_left, real_inner_comm] at h
  linarith

/-- `∫ ⟪R φ, ψ⟫ = ∫ ⟪φ, R ψ⟫` for the operator `R = rotOp θ A B` with skew `A` and `B`. -/
theorem integral_inner_rotOp [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z)
    [μ.IsAddHaarMeasure] (hθ : IsCliffordRep θ) (hA : adjoint A = -A) (hB : adjoint B = -B)
    {φ ψ : Z → S} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ z, ⟪rotOp θ A B φ z, ψ z⟫_ℂ ∂μ = ∫ z, ⟪φ z, rotOp θ A B ψ z⟫_ℂ ∂μ := by
  have hf : ContDiff ℝ 1 fun z => ⟪φ z, ψ z⟫_ℂ := hφ.inner ℂ hψ
  have hfc : HasCompactSupport fun z => ⟪φ z, ψ z⟫_ℂ :=
    hc.mono fun z hz h => hz (by simp only [h, inner_zero_right])
  have ht : LinearMap.trace ℝ Z A.toLinearMap = 0 := by
    rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ Z)]
    exact sum_eq_zero fun i _ => A.inner_apply_self_of_skew hA _
  have h1 := integral_fderiv_clm_apply (μ := μ) A hf hfc
  rw [ht, zero_smul, neg_zero] at h1
  have h2 (z : Z) : ⟪rotOp θ A B φ z, ψ z⟫_ℂ = ⟪φ z, rotOp θ A B ψ z⟫_ℂ +
      Complex.I * fderiv ℝ (fun z => ⟪φ z, ψ z⟫_ℂ) z (A z) := by
    have h3 := hθ.inner_cliffordBilin_left hB (φ z) (ψ z)
    have hR (x : S) : (1 / 2 : ℝ) • x = ((1 / 2 : ℝ) : ℂ) • x := (Complex.coe_smul _ x).symm
    rw [fderiv_inner_apply ℂ (hφ.differentiable one_ne_zero z) (hψ.differentiable one_ne_zero z),
      rotOp, rotOp, hR, hR]
    simp only [inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, h3, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hψ' : Continuous fun z => fderiv ℝ ψ z (A z) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply A.continuous
  have i1 : Integrable (fun z => ⟪φ z, rotOp θ A B ψ z⟫_ℂ) μ := by
    let _ : InnerProductSpace ℝ S := InnerProductSpace.complexToReal
    refine hc.integrable_of_fderiv (hφ.continuous.inner ?_) fun z h h' => by simp [rotOp, h, h']
    exact ((hψ'.add (((cliffordBilin θ B).continuous.comp hψ.continuous).const_smul
      (1 / 2 : ℝ))).const_smul Complex.I).neg
  have i2 : Integrable (fun z => fderiv ℝ (fun z => ⟪φ z, ψ z⟫_ℂ) z (A z)) μ :=
    hfc.integrable_of_fderiv ((hf.continuous_fderiv one_ne_zero).clm_apply A.continuous)
      fun z _ h' => by simp [h']
  simp only [h2]
  rw [integral_add i1 (i2.const_mul _), integral_const_mul, h1, mul_zero, add_zero]

omit [FiniteDimensional ℝ Θ] in
variable (Z) in
/-- **Cut-off functions that are invariant under all linear isometries.** Smooth functions `χ k`
with compact support and values in `[0, 1]`, equal to `1` for `‖x‖ ≤ k + 1`, equal to `0` for
`‖x‖ ≥ 2 (k + 1)`, whose derivatives are bounded by `C / (k + 1)` and vanish on the vector fields
`A x` with skew `A`, and with `χ k (U x) = χ k x` for every linear isometry `U`. -/
theorem exists_isometry_invariant_cutoff_seq :
    ∃ (χ : ℕ → Z → ℝ) (C : ℝ), (∀ k, ContDiff ℝ ∞ (χ k)) ∧
    (∀ k, HasCompactSupport (χ k)) ∧ (∀ k x, χ k x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ (k : ℕ) x, ‖x‖ ≤ k + 1 → χ k x = 1) ∧
    (∀ (k : ℕ) x, 2 * ((k : ℝ) + 1) ≤ ‖x‖ → χ k x = 0) ∧
    (∀ k x, ‖fderiv ℝ (χ k) x‖ ≤ C / (k + 1)) ∧
    (∀ k x (A : Z →L[ℝ] Z), adjoint A = -A → fderiv ℝ (χ k) x (A x) = 0) ∧
    ∀ k (U : Z ≃ₗᵢ[ℝ] Z) x, χ k (U x) = χ k x := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let g : Z → ℝ := fun x => β (‖x‖ ^ 2)
  have hg : ContDiff ℝ ∞ g := β.contDiff.comp (contDiff_norm_sq ℝ)
  have hg0 (x : Z) (hx : 2 ≤ ‖x‖) : g x = 0 := β.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
    change (2 : ℝ) ≤ _
    nlinarith)
  have hgc : HasCompactSupport g := .intro (isCompact_closedBall (0 : Z) 2) fun x hx =>
    hg0 x (by simpa using (not_le.1 fun h => hx (by simpa using h)).le)
  have hg' (x v : Z) : fderiv ℝ g x v = 2 * ⟪x, v⟫_ℝ * deriv β (‖x‖ ^ 2) := by
    have h1 : HasDerivAt β (deriv β (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
      ((β.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have h2 := HasDerivAt.comp_hasFDerivAt (h₂ := β) (f := fun x : Z => ‖x‖ ^ 2) x h1
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    change fderiv ℝ (β ∘ fun x : Z => ‖x‖ ^ 2) x v = _
    rw [h2.fderiv]
    simp
    ring
  obtain ⟨C, hC⟩ := (hg.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hgc.fderiv ℝ)
  have hk (k : ℕ) : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hn (k : ℕ) (x : Z) : ‖((k : ℝ) + 1)⁻¹ • x‖ = ‖x‖ / (k + 1) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hk k).le, div_eq_inv_mul]
  have hd (k : ℕ) (x : Z) : fderiv ℝ (fun x => g (((k : ℝ) + 1)⁻¹ • x)) x =
      ((k : ℝ) + 1)⁻¹ • fderiv ℝ g (((k : ℝ) + 1)⁻¹ • x) := by
    rw [fderiv_comp_smul]
  refine ⟨fun k x => g (((k : ℝ) + 1)⁻¹ • x), C, fun k => hg.comp (contDiff_const_smul _),
    fun k => hgc.comp_smul (inv_ne_zero (hk k).ne'), fun k x => ⟨β.nonneg, β.le_one⟩,
    fun k x hx => ?_, fun k x hx => ?_, fun k x => ?_, fun k x A hA => ?_, fun k U x => ?_⟩
  · refine β.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (by positivity), hn]
    exact pow_le_one₀ (by positivity) ((div_le_one (hk k)).2 hx)
  · refine hg0 _ ?_
    rw [hn]
    exact (le_div_iff₀ (hk k)).2 hx
  · rw [hd, norm_smul, norm_inv, Real.norm_of_nonneg (hk k).le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.2 (hk k).le)
  · rw [hd, _root_.smul_apply, hg', inner_smul_left, A.inner_apply_self_of_skew hA]
    simp
  · simp only [g, hn, U.norm_map]

omit [FiniteDimensional ℝ Θ] in
variable (Z) in
/-- **Radial cut-off functions.** Smooth functions `χ k` with compact support and values in
`[0, 1]`, equal to `1` for `‖x‖ ≤ k + 1`, equal to `0` for `‖x‖ ≥ 2 (k + 1)`, whose derivatives are
bounded by `C / (k + 1)` and vanish on the vector fields `A x` with skew `A`. -/
theorem exists_radial_cutoff_seq : ∃ (χ : ℕ → Z → ℝ) (C : ℝ), (∀ k, ContDiff ℝ ∞ (χ k)) ∧
    (∀ k, HasCompactSupport (χ k)) ∧ (∀ k x, χ k x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ (k : ℕ) x, ‖x‖ ≤ k + 1 → χ k x = 1) ∧
    (∀ (k : ℕ) x, 2 * ((k : ℝ) + 1) ≤ ‖x‖ → χ k x = 0) ∧
    (∀ k x, ‖fderiv ℝ (χ k) x‖ ≤ C / (k + 1)) ∧
    ∀ k x (A : Z →L[ℝ] Z), adjoint A = -A → fderiv ℝ (χ k) x (A x) = 0 := by
  obtain ⟨χ, C, h1, h2, h3, h4, h5, h6, h7, -⟩ := exists_isometry_invariant_cutoff_seq Z
  exact ⟨χ, C, h1, h2, h3, h4, h5, h6, h7⟩

end rotation

/-! ### Examples -/

section examples

/-- Supersymmetric quantum mechanics on the line with the superpotential `W`: for the supercharge
`Q = -i θ₀ ∂ + W θ₁` one has `Q² = ½ (-∂² + W²) - i W' θ₀ θ₁`. A representation `θ` of `ℝ²` is
`jordanWigner (Fin 2)`. -/
example {θ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {W : ℝ → ℝ}
    (hW : Differentiable ℝ W) {φ : ℝ → S} (hφ : ContDiff ℝ 2 φ) (x : ℝ)
    {Q : FirstOrder ℂ ℝ S S} (hQ : Q = superOp θ (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single 0 1)) fun x => W x • EuclideanSpace.single 1 1) :
    Q.apply (Q.apply φ) x = (1 / 2 : ℝ) • (-iteratedDeriv 2 φ x + W x ^ 2 • φ x) -
      Complex.I • deriv W x • θ (.single 0 1) (θ (.single 1 1) (φ x)) := by
  subst hQ
  set e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => .single i 1 with he
  have hd : HasFDerivAt (fun x => W x • e 1) ((fderiv ℝ W x).smulRight (e 1)) x :=
    (hW x).hasFDerivAt.smul_const (e 1)
  have h := superOp_apply_apply (z := x) (V := fun x => W x • e 1)
    (ContinuousLinearMap.toSpanSingleton ℝ (e 0)) hθ (fun v => by simp [he, norm_smul]) hφ
    hd.differentiableAt
  have h1 : adjoint (ContinuousLinearMap.toSpanSingleton ℝ (e 0)) (W x • e 1) = 0 := by
    refine ext_inner_left ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    simp [he, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
  rw [h1, map_zero, smul_zero, sub_zero, hd.fderiv, cliffordBilin_comp_adjoint θ _ _
    (OrthonormalBasis.singleton Unit ℝ), laplacian_eq_iteratedDeriv_real] at h
  have h2 : ‖W x • e 1‖ ^ 2 = W x ^ 2 := by simp [he, norm_smul]
  rw [h, h2]
  simp [he]
  module

/-- The infinitesimal rotation of the plane, on bosons and fermions, is formally self-adjoint. -/
example {θ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → S} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hJ : J = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) !![0, -1; 1, 0]) :
    ∫ z, ⟪rotOp θ J J φ z, ψ z⟫_ℂ = ∫ z, ⟪φ z, rotOp θ J J ψ z⟫_ℂ := by
  have h : adjoint J = -J := by
    rw [hJ, ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← map_neg]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  exact integral_inner_rotOp _ hθ h h hφ hψ hc

/-- A zero vector of `Q` which is cut off by a function `χ`. -/
example {χ : Z → ℝ} {φ : Z → S} {z : Z} (hχ : DifferentiableAt ℝ χ z) (hφ : DifferentiableAt ℝ φ z)
    (h : (superOp θ E V).apply φ z = 0) :
    (superOp θ E V).apply (fun y => χ y • φ y) z = -(Complex.I • θ (E (gradient χ z)) (φ z)) := by
  rw [superOp_apply_fun_smul E hχ hφ, h, smul_zero, zero_sub]

/-- The form of `Q²` is not negative. -/
example [CompleteSpace S] [MeasurableSpace Z] [BorelSpace Z]
    (hθ : IsCliffordRep θ) (hV : ContDiff ℝ ∞ V) {φ : Z → S} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    0 ≤ (∫ z, ⟪φ z, (superOp θ E V).apply ((superOp θ E V).apply φ) z⟫_ℂ).re := by
  rw [← integral_norm_sq_superOp_apply E _ hθ hV hφ hc, Complex.ofReal_re]
  positivity

/-- For every differentiable `φ` there are functions with compact support on which all rotations act
as on `φ`, up to a factor which is `1` on a large ball. -/
example {φ : Z → S} (hφ : Differentiable ℝ φ) (r : ℝ) :
    ∃ χ : Z → ℝ, HasCompactSupport χ ∧ (∀ x, ‖x‖ ≤ r → χ x = 1) ∧
      ∀ (A : Z →L[ℝ] Z) (B : Θ →L[ℝ] Θ), adjoint A = -A → ∀ z,
        rotOp θ A B (fun y => χ y • φ y) z = χ z • rotOp θ A B φ z := by
  obtain ⟨χ, C, h1, h2, -, h4, -, -, h7⟩ := exists_radial_cutoff_seq Z
  obtain ⟨k, hk⟩ := exists_nat_ge r
  exact ⟨χ k, h2 k, fun x hx => h4 k x (by linarith), fun A B hA z =>
    rotOp_fun_smul ((h1 k).differentiable (by simp) z) (hφ z) (h7 k z A hA)⟩

end examples
