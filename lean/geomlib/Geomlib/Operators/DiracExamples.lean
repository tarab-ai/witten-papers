/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.DiracHardy
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The Dirac operator of a Clifford multiplication, and the Dirac operator on `ℝ³`

A linear map `c` from a Euclidean space `E` to the operators `F → F'` gives the operator
`∑ᵢ c(bᵢ) ∂ᵢ` of first order (`FirstOrder.ofCoeff`); its symbol at the vector `v` is `c(v)`. If
`c(v) c(w) + c(w) c(v) = -2 ⟪v, w⟫` and the operators `c(v)` are skew, then it is of Dirac type
(`FirstOrder.isDiracType_ofCoeff_of_skew`).

The example is the Dirac operator `σ · ∇` on `ℝ³` with the Pauli matrices
(`FirstOrder.pauliOp`), which acts on functions with values in `ℂ²`. Its square is the Laplacian
(`FirstOrder.pauliOp_apply_apply`), and Hardy's inequality is `‖u‖ ≤ 2 ‖ |x| (σ · ∇) u ‖`
(`FirstOrder.hardy_pauliOp`).
-/

open MeasureTheory Set Filter Laplacian Module
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace
open ContinuousLinearMap (adjoint)

variable {𝕜 E F F' ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F']
  [Fintype ι]

namespace FirstOrder

/-! ### The operator with a given symbol -/

/-- The operator `∑ᵢ c(bᵢ) ∂ᵢ` for a linear map `c` from `E` to the operators `F → F'`. -/
noncomputable def ofCoeff (c : E →ₗ[ℝ] F →L[𝕜] F') (b : OrthonormalBasis ι ℝ E) :
    FirstOrder 𝕜 E F F' where
  symbol := ∑ i, c (b i) ∘L evalAt 𝕜 E F (b i)
  potential := 0

variable (c : E →ₗ[ℝ] F →L[𝕜] F') (b : OrthonormalBasis ι ℝ E)

@[simp]
theorem ofCoeff_potential : (ofCoeff c b).potential = 0 := rfl

theorem ofCoeff_apply (u : E → F) (x : E) :
    (ofCoeff c b).apply u x = ∑ i, c (b i) (fderiv ℝ u x (b i)) := by
  rw [apply_eq_of_potential_eq_zero (ofCoeff_potential c b)]
  simp [ofCoeff, sum_apply]

/-- The symbol of `∑ᵢ c(bᵢ) ∂ᵢ` at the vector `v` is `c(v)`. -/
@[simp]
theorem symbolVec_ofCoeff (v : E) : (ofCoeff c b).symbolVec v = c v := by
  ext a
  have h1 : (ofCoeff c b).symbolVec v a = ∑ i, c (b i) (⟪v, b i⟫_ℝ • a) := by
    rw [symbolVec, symbolAt_apply]
    simp [ofCoeff, sum_apply]
  conv_rhs => rw [← b.sum_repr v, map_sum, sum_apply]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [c.map_smul, b.repr_apply_apply, real_inner_comm, smul_apply,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), (c (b i)).map_smul,
    ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]

variable [CompleteSpace F] [CompleteSpace F']

theorem isDiracType_ofCoeff {κ : ℝ} (hκ : 0 < κ) (h : ∀ v w, adjoint (c v) ∘L c w +
    adjoint (c w) ∘L c v = ((2 * κ * ⟪v, w⟫_ℝ : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 F) :
    (ofCoeff c b).IsDiracType κ :=
  ⟨hκ, fun v w => by simpa only [symbolVec_ofCoeff] using h v w⟩

omit [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [CompleteSpace F'] [NormedAddCommGroup F']
  [InnerProductSpace 𝕜 F'] in
/-- The operator `∑ᵢ c(bᵢ) ∂ᵢ` for a skew Clifford multiplication `c` is of Dirac type. -/
theorem isDiracType_ofCoeff_of_skew (c : E →ₗ[ℝ] F →L[𝕜] F) (hs : ∀ v, adjoint (c v) = -c v)
    (h : ∀ v w, c v ∘L c w + c w ∘L c v =
      ((-(2 * ⟪v, w⟫_ℝ) : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 F) :
    (ofCoeff c b).IsDiracType 1 := by
  refine isDiracType_ofCoeff c b one_pos fun v w => ?_
  rw [hs, hs, ContinuousLinearMap.neg_comp, ContinuousLinearMap.neg_comp, ← neg_add, h,
    ← neg_smul, ← RCLike.ofReal_neg, neg_neg, mul_one]

/-! ### Hardy's inequality for a skew Clifford multiplication -/

/-- **Hardy's inequality for the Dirac operator** `𝒟 = ∑ᵢ c(bᵢ) ∂ᵢ` with a skew Clifford
multiplication `c`: `((n - 2) / 2) ‖u‖ ≤ ‖ |x| 𝒟 u ‖`. -/
theorem hardy_ofCoeff [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (c : E →ₗ[ℝ] F →L[𝕜] F) (hs : ∀ v, adjoint (c v) = -c v)
    (h : ∀ v w, c v ∘L c w + c w ∘L c v =
      ((-(2 * ⟪v, w⟫_ℝ) : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 F)
    {u w : Lp F 2 μ} (huw : (u, w) ∈ ((ofCoeff c b).closedOp μ).graph) :
    ENNReal.ofReal ((finrank ℝ E - 2) / 2) * eLpNorm u 2 μ ≤ eLpNorm (fun x => ‖x‖ • w x) 2 μ := by
  simpa using (isDiracType_ofCoeff_of_skew b c hs h).hardy rfl huw

/-! ### The Dirac operator on `ℝ³` -/

/-- The matrix `v₀ σ₁ + v₁ σ₂ + v₂ σ₃` with the Pauli matrices `σ₁`, `σ₂`, `σ₃`. -/
noncomputable def pauliMatrix : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := !![(v 2 : ℂ), v 0 - v 1 * Complex.I; v 0 + v 1 * Complex.I, -v 2]
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

theorem star_pauliMatrix (v : EuclideanSpace ℝ (Fin 3)) : star (pauliMatrix v) = pauliMatrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix, Matrix.star_apply]
  ring

theorem pauliMatrix_mul_add (v w : EuclideanSpace ℝ (Fin 3)) :
    pauliMatrix v * pauliMatrix w + pauliMatrix w * pauliMatrix v =
      ((2 * ⟪v, w⟫_ℝ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, Fin.sum_univ_succ, PiLp.inner_apply] <;> ring_nf <;> simp [Complex.I_sq]

/-- The matrices `σ(v)` as operators on `ℂ²`. -/
noncomputable def pauliCLM :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.restrictScalars ℝ ∘ₗ
    pauliMatrix

/-- The Dirac operator `σ · ∇ = σ₁ ∂₁ + σ₂ ∂₂ + σ₃ ∂₃` on `ℝ³`. -/
noncomputable def pauliOp :
    FirstOrder ℂ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) :=
  ofCoeff pauliCLM (EuclideanSpace.basisFun (Fin 3) ℝ)

theorem adjoint_pauliCLM (v : EuclideanSpace ℝ (Fin 3)) : adjoint (pauliCLM v) = pauliCLM v := by
  change star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauliMatrix v)) =
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauliMatrix v)
  rw [← map_star, star_pauliMatrix]

theorem pauliCLM_comp_add (v w : EuclideanSpace ℝ (Fin 3)) :
    pauliCLM v ∘L pauliCLM w + pauliCLM w ∘L pauliCLM v =
      ((2 * ⟪v, w⟫_ℝ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  have h := congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (pauliMatrix_mul_add v w)
  rw [map_add, map_mul, map_mul, map_smul, map_one] at h
  exact h

theorem isDiracType_pauliOp : pauliOp.IsDiracType 1 := by
  refine isDiracType_ofCoeff _ _ one_pos fun v w => ?_
  rw [adjoint_pauliCLM, adjoint_pauliCLM, pauliCLM_comp_add, mul_one]
  rfl

/-- The formal adjoint of `σ · ∇` is `-σ · ∇`. -/
theorem formalAdjoint_pauliOp_apply (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)) :
    pauliOp.formalAdjoint.apply φ = -pauliOp.apply φ := by
  funext x
  have h1 (v : EuclideanSpace ℝ (Fin 3)) : pauliOp.formalAdjoint.symbolVec v = -pauliCLM v := by
    have h2 : pauliOp.symbolAt (innerSL ℝ v) = pauliCLM v := symbolVec_ofCoeff _ _ v
    rw [symbolVec, symbolAt_formalAdjoint, h2, adjoint_pauliCLM]
  have h3 : pauliOp.formalAdjoint.potential = 0 := by
    funext x
    rw [formalAdjoint_potential]
    exact map_zero _
  rw [apply_eq_of_potential_eq_zero h3, Pi.neg_apply, pauliOp, ofCoeff_apply,
    ← Finset.sum_neg_distrib]
  beta_reduce
  rw [symbol_eq_sum_symbolVec (EuclideanSpace.basisFun (Fin 3) ℝ)]
  exact Finset.sum_congr rfl fun i _ => by rw [← pauliOp, h1, neg_apply]

/-- **The square of the Dirac operator on `ℝ³` is the Laplacian**: `(σ · ∇)² = Δ`. -/
theorem pauliOp_apply_apply {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)}
    (hφ : ContDiff ℝ 2 φ) : pauliOp.apply (pauliOp.apply φ) = Δ φ := by
  have h := isDiracType_pauliOp.formalAdjoint_apply_apply rfl hφ
  rw [formalAdjoint_pauliOp_apply, neg_inj, RCLike.ofReal_one, one_smul] at h
  exact h

variable {μ : Measure (EuclideanSpace ℝ (Fin 3))} [μ.IsAddHaarMeasure]

/-- **Hardy's inequality for the Dirac operator on `ℝ³`**: `‖u‖ ≤ 2 ‖ |x| (σ · ∇) u ‖`. -/
theorem hardy_pauliOp {u w : Lp (EuclideanSpace ℂ (Fin 2)) 2 μ}
    (huw : (u, w) ∈ (pauliOp.closedOp μ).graph) :
    eLpNorm u 2 μ ≤ 2 * eLpNorm (fun x => ‖x‖ • w x) 2 μ := by
  have h := isDiracType_pauliOp.hardy rfl huw
  rw [finrank_euclideanSpace_fin, Real.sqrt_one, mul_one] at h
  have h1 : (((3 : ℕ) : ℝ) - 2) / 2 = 2⁻¹ := by norm_num
  rw [h1, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at h
  calc eLpNorm u 2 μ = 2 * (2⁻¹ * eLpNorm u 2 μ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl h

/-- The domain of the Dirac operator on `ℝ³` is dense, so there are many functions `u` in
`hardy_pauliOp`. -/
theorem dense_domain_pauliOp :
    Dense ((pauliOp.closedOp μ).domain : Set (Lp (EuclideanSpace ℂ (Fin 2)) 2 μ)) :=
  dense_domain_closedOp (.of_continuous _ continuous_const)

/-- The skew form `c = i σ` of the Clifford multiplication satisfies the hypotheses of
`isDiracType_ofCoeff_of_skew` and `hardy_ofCoeff`. -/
theorem exists_skew_clifford :
    ∃ c : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      (∀ v, adjoint (c v) = -c v) ∧ ∀ v w, c v ∘L c w + c w ∘L c v =
        ((-(2 * ⟪v, w⟫_ℝ) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  refine ⟨(LinearMap.lsmul ℂ _ Complex.I).restrictScalars ℝ ∘ₗ pauliCLM, fun v => ?_,
    fun v w => ?_⟩
  · change adjoint (Complex.I • pauliCLM v) = -(Complex.I • pauliCLM v)
    rw [map_smulₛₗ, adjoint_pauliCLM, Complex.conj_I, neg_smul]
  · change (Complex.I • pauliCLM v) ∘L (Complex.I • pauliCLM w) +
      (Complex.I • pauliCLM w) ∘L (Complex.I • pauliCLM v) = _
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
      Complex.I_mul_I]
    rw [← smul_add, pauliCLM_comp_add, smul_smul, Complex.ofReal_neg, neg_one_mul]

end FirstOrder
