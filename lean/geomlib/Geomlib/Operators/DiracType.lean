/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.FirstOrderEstimates
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Operators of Dirac type and the Weitzenböck formula

Let `E` be a Euclidean space. An operator `D` of first order with the symbol `σ` is of Dirac type if
`σ(v)† σ(w) + σ(w)† σ(v) = 2 κ ⟪v, w⟫` for all vectors `v`, `w`, with a constant `κ > 0`. (Vectors
are identified with covectors by the inner product.)

## Main statements

* `FirstOrder.IsDiracType.integral_norm_sq_symbol`: `∫ |σ(φ')|² = κ ∫ ∑ᵢ |∂ᵢ φ|²`.
* `FirstOrder.IsDiracType.isElliptic`: operators of Dirac type are elliptic.
* `FirstOrder.IsDiracType.integral_norm_sq_apply`: the Weitzenböck formula
  `∫ |D φ|² = κ ∫ ∑ᵢ |∂ᵢ φ|² + ∫ |V φ|² - ∫ re ⟪φ, ∑ᵢ σᵢ† (∂ᵢ V) φ⟫`, if `σ(v)† V` is symmetric.
* `FirstOrder.IsDiracType.hasCompactEmbedding_closedOp`: confinement by the terms of order zero.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace
open ContinuousLinearMap (adjoint)

variable {𝕜 E F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F] [CompleteSpace F']

namespace FirstOrder

/-- The symbol at the covector `⟪v, ·⟫`. -/
noncomputable def symbolVec (D : FirstOrder 𝕜 E F F') (v : E) : F →L[𝕜] F' :=
  D.symbolAt (innerSL ℝ v)

/-- The operator `D` is of Dirac type with the constant `κ`. -/
structure IsDiracType (D : FirstOrder 𝕜 E F F') (κ : ℝ) : Prop where
  pos : 0 < κ
  adjoint_comp_add : ∀ v w : E, adjoint (D.symbolVec v) ∘L D.symbolVec w +
    adjoint (D.symbolVec w) ∘L D.symbolVec v =
      ((2 * κ * ⟪v, w⟫_ℝ : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 F

variable {D : FirstOrder 𝕜 E F F'} {κ : ℝ}

theorem IsDiracType.inner_add_inner (h : D.IsDiracType κ) (v w : E) (a b : F) :
    ⟪D.symbolVec v a, D.symbolVec w b⟫_𝕜 + ⟪D.symbolVec w a, D.symbolVec v b⟫_𝕜 =
      ((2 * κ * ⟪v, w⟫_ℝ : ℝ) : 𝕜) * ⟪a, b⟫_𝕜 := by
  have h1 := congrArg (fun T : F →L[𝕜] F => ⟪a, T b⟫_𝕜) (h.adjoint_comp_add v w)
  simpa only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.id_apply, inner_smul_right]
    using h1

/-- For an operator of Dirac type the symbol at a unit vector is `√κ` times an isometry. -/
theorem IsDiracType.norm_symbolVec_sq (h : D.IsDiracType κ) (v : E) (a : F) :
    ‖D.symbolVec v a‖ ^ 2 = κ * ‖v‖ ^ 2 * ‖a‖ ^ 2 := by
  have h1 := h.inner_add_inner v v a a
  rw [real_inner_self_eq_norm_sq] at h1
  simp only [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖D.symbolVec v a‖ ^ 2 + ‖D.symbolVec v a‖ ^ 2 = 2 * κ * ‖v‖ ^ 2 * ‖a‖ ^ 2 := by
    exact_mod_cast h1
  linarith

/-- For an operator of Dirac type `|σ(ξ) a|² = κ |ξ|² |a|²`, with the dual norm of `ξ`. -/
theorem IsDiracType.norm_symbolAt_sq [CompleteSpace E] (h : D.IsDiracType κ) (ξ : E →L[ℝ] ℝ)
    (a : F) : ‖D.symbolAt ξ a‖ ^ 2 = κ * ‖ξ‖ ^ 2 * ‖a‖ ^ 2 := by
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective ξ
  rw [LinearIsometryEquiv.norm_map]
  exact h.norm_symbolVec_sq v a

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)

omit [CompleteSpace F] [CompleteSpace F'] in
/-- The symbol in terms of an orthonormal basis. -/
theorem symbol_eq_sum_symbolVec (D : FirstOrder 𝕜 E F F') (T : E →L[ℝ] F) :
    D.symbol T = ∑ i, D.symbolVec (b i) (T (b i)) := by
  have := b.toBasis.finiteDimensional_of_finite
  rw [D.symbol_eq_sum b.toBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : coordCLM b.toBasis i = innerSL ℝ (b i) := by
    ext x
    rw [coordCLM_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
    rfl
  rw [h1, b.coe_toBasis]
  rfl

omit [CompleteSpace F] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] in
/-- The operator norm of a linear map is at most its Hilbert-Schmidt norm. -/
theorem norm_sq_le_sum_norm_sq (T : E →L[ℝ] F) : ‖T‖ ^ 2 ≤ ∑ i, ‖T (b i)‖ ^ 2 := by
  have h : ‖T‖ ≤ √(∑ i, ‖T (b i)‖ ^ 2) := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
    calc ‖T x‖ = ‖∑ i, ⟪b i, x⟫_ℝ • T (b i)‖ := by
          conv_lhs => rw [← b.sum_repr x, map_sum]
          simp only [map_smul, b.repr_apply_apply]
      _ ≤ ∑ i, ‖T (b i)‖ * |⟪b i, x⟫_ℝ| := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
      _ ≤ √(∑ i, ‖T (b i)‖ ^ 2) * √(∑ i, |⟪b i, x⟫_ℝ| ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = √(∑ i, ‖T (b i)‖ ^ 2) * ‖x‖ := by
          congr 1
          rw [← Real.sqrt_sq (norm_nonneg x), ← b.sum_sq_norm_inner_right x]
          rfl
  calc ‖T‖ ^ 2 ≤ √(∑ i, ‖T (b i)‖ ^ 2) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (by positivity)

section integrals

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F']

omit [CompleteSpace F'] in
/-- Two integrations by parts: `∫ ⟪S ∂ᵥφ, T ∂_wφ⟫ = ∫ ⟪S ∂_wφ, T ∂ᵥφ⟫` for constant linear maps. -/
theorem integral_inner_fderiv_comm (S T : F →L[𝕜] F') {φ : E → F} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (v w : E) :
    ∫ x, ⟪S (fderiv ℝ φ x v), T (fderiv ℝ φ x w)⟫_𝕜 ∂μ =
      ∫ x, ⟪S (fderiv ℝ φ x w), T (fderiv ℝ φ x v)⟫_𝕜 ∂μ := by
  let B : F →L[ℝ] F →L[ℝ] 𝕜 :=
    ((innerBilin 𝕜 F' ∘L S.restrictScalars ℝ).flip ∘L T.restrictScalars ℝ).flip
  have hd (v : E) : ContDiff ℝ 1 fun x => fderiv ℝ φ x v :=
    (hφ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have h1 (v w : E) : ∫ x, ⟪S (fderiv ℝ φ x v), T (fderiv ℝ φ x w)⟫_𝕜 ∂μ =
      -∫ x, ⟪S (fderiv ℝ (fun x => fderiv ℝ φ x v) x w), T (φ x)⟫_𝕜 ∂μ :=
    (HasWeakFDeriv.of_contDiff (hd v)).integral_bilin_fderiv B (hφ.of_le (by simp)) hφc
      (subset_univ _) w
  have h2 (x v w : E) : fderiv ℝ (fun x => fderiv ℝ φ x v) x w = fderiv ℝ (fderiv ℝ φ) x w v := by
    have h3 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hφ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
    rw [fderiv_clm_apply h3 (differentiableAt_const v)]
    simp
  have h3 (x v w : E) : fderiv ℝ (fderiv ℝ φ) x v w = fderiv ℝ (fderiv ℝ φ) x w v :=
    (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
  rw [h1 v w, h1 w v]
  simp only [h2]
  simp only [h3 _ w v]

omit [CompleteSpace F] [FiniteDimensional ℝ E] in
private theorem memLp_fderiv_apply {φ : E → F} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (v : E) : MemLp (fun x => fderiv ℝ φ x v) 2 μ :=
  ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    ((hφc.fderiv ℝ).comp_left (g := fun T : E →L[ℝ] F => T v) rfl)

/-- For an operator of Dirac type with the symbol `σ`: `∫ |σ(φ')|² = κ ∫ ∑ᵢ |∂ᵢ φ|²`. -/
theorem IsDiracType.integral_norm_sq_symbol (h : D.IsDiracType κ) {φ : E → F}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, ‖D.symbol (fderiv ℝ φ x)‖ ^ 2 ∂μ = κ * ∫ x, ∑ i, ‖fderiv ℝ φ x (b i)‖ ^ 2 ∂μ := by
  classical
  set c := fun i => D.symbolVec (b i)
  have hm (i j) : MemLp (fun x => c i (fderiv ℝ φ x (b j))) 2 μ :=
    (c i).comp_memLp' (memLp_fderiv_apply hφ hφc (b j))
  have hi (i j k l) :
      Integrable (fun x => ⟪c i (fderiv ℝ φ x (b j)), c k (fderiv ℝ φ x (b l))⟫_𝕜) μ :=
    MemLp.integrable_inner 𝕜 (hm i j) (hm k l)
  have e1 (x : E) : ((‖D.symbol (fderiv ℝ φ x)‖ ^ 2 : ℝ) : 𝕜) =
      ∑ i, ∑ j, ⟪c i (fderiv ℝ φ x (b i)), c j (fderiv ℝ φ x (b j))⟫_𝕜 := by
    push_cast
    rw [← inner_self_eq_norm_sq_to_K, D.symbol_eq_sum_symbolVec b, sum_inner]
    exact Finset.sum_congr rfl fun i _ => inner_sum _ _ _
  have e2 : ∫ x, ((‖D.symbol (fderiv ℝ φ x)‖ ^ 2 : ℝ) : 𝕜) ∂μ =
      ∑ i, ∑ j, ∫ x, ⟪c i (fderiv ℝ φ x (b i)), c j (fderiv ℝ φ x (b j))⟫_𝕜 ∂μ := by
    simp only [e1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i i j j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i i j j
  have e3 : ∫ x, ((‖D.symbol (fderiv ℝ φ x)‖ ^ 2 : ℝ) : 𝕜) ∂μ =
      ∑ i, ∑ j, ∫ x, ⟪c j (fderiv ℝ φ x (b i)), c i (fderiv ℝ φ x (b j))⟫_𝕜 ∂μ := by
    rw [e2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact integral_inner_fderiv_comm (c j) (c i) hφ hφc (b j) (b i)
  have e4 (i j) : ∫ x, ⟪c i (fderiv ℝ φ x (b i)), c j (fderiv ℝ φ x (b j))⟫_𝕜 ∂μ +
      ∫ x, ⟪c j (fderiv ℝ φ x (b i)), c i (fderiv ℝ φ x (b j))⟫_𝕜 ∂μ =
        if i = j then ((2 * κ * ∫ x, ‖fderiv ℝ φ x (b i)‖ ^ 2 ∂μ : ℝ) : 𝕜) else 0 := by
    rw [← integral_add (hi i i j j) (hi j i i j)]
    simp only [c, h.inner_add_inner, b.inner_eq_ite]
    split_ifs with hij
    · subst hij
      simp only [mul_one, inner_self_eq_norm_sq_to_K]
      rw [integral_const_mul, RCLike.ofReal_mul (2 * κ), ← integral_ofReal]
      push_cast
      rfl
    · simp
  have e5 : (2 : 𝕜) * ((∫ x, ‖D.symbol (fderiv ℝ φ x)‖ ^ 2 ∂μ : ℝ) : 𝕜) =
      2 * ((κ * ∫ x, ∑ i, ‖fderiv ℝ φ x (b i)‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
    rw [two_mul, ← integral_ofReal]
    nth_rw 1 [e2]
    rw [e3, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, e4, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [integral_finsetSum _ fun i _ => (memLp_fderiv_apply hφ hφc (b i)).integrable_norm_pow
      two_ne_zero, Finset.mul_sum]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact_mod_cast mul_left_cancel₀ two_ne_zero e5

/-- Operators of Dirac type are elliptic. -/
theorem IsDiracType.isElliptic (h : D.IsDiracType κ) : D.IsElliptic (√κ)⁻¹.toNNReal μ := by
  intro φ hφ hφc
  set b := stdOrthonormalBasis ℝ E
  have m1 : MemLp (fderiv ℝ φ) 2 μ :=
    (hφ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hφc.fderiv ℝ)
  have m2 : MemLp (fun x => D.symbol (fderiv ℝ φ x)) 2 μ := D.symbol.comp_memLp' m1
  have hκ : 0 < √κ := Real.sqrt_pos.2 h.pos
  have h1 : κ * (eLpNorm (fderiv ℝ φ) 2 μ).toReal ^ 2 ≤
      (eLpNorm (fun x => D.symbol (fderiv ℝ φ x)) 2 μ).toReal ^ 2 := by
    rw [← m1.integral_norm_sq_eq, ← m2.integral_norm_sq_eq, h.integral_norm_sq_symbol b hφ hφc]
    refine mul_le_mul_of_nonneg_left ?_ h.pos.le
    refine integral_mono (m1.integrable_norm_pow two_ne_zero) (integrable_finsetSum _ fun i _ =>
      (memLp_fderiv_apply hφ hφc (b i)).integrable_norm_pow two_ne_zero) fun x => ?_
    exact norm_sq_le_sum_norm_sq b _
  have h2 : √κ * (eLpNorm (fderiv ℝ φ) 2 μ).toReal ≤
      (eLpNorm (fun x => D.symbol (fderiv ℝ φ x)) 2 μ).toReal := by
    refine le_of_sq_le_sq ?_ ENNReal.toReal_nonneg
    rwa [mul_pow, Real.sq_sqrt h.pos.le]
  rw [← ENNReal.toReal_le_toReal m1.eLpNorm_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top m2.eLpNorm_ne_top), ENNReal.toReal_mul,
    ENNReal.coe_toReal, Real.coe_toNNReal _ (inv_nonneg.2 hκ.le)]
  exact (le_inv_mul_iff₀ hκ).2 h2

/-- **Weitzenböck formula.** Let `D` be of Dirac type with the symbol `σ` and a potential `V` of
class `C¹` such that `σ(v)† V(x) = V(x)† σ(v)` for all `v` and `x`. Then
`∫ |D φ|² = κ ∫ ∑ᵢ |∂ᵢ φ|² + ∫ |V φ|² - ∫ re ⟪φ, ∑ᵢ σ(bᵢ)† (∂ᵢ V) φ⟫`. -/
theorem IsDiracType.integral_norm_sq_apply (h : D.IsDiracType κ) (hV : ContDiff ℝ 1 D.potential)
    (hs : ∀ v x, adjoint (D.symbolVec v) ∘L D.potential x =
      adjoint (D.potential x) ∘L D.symbolVec v) {φ : E → F} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, ‖D.apply φ x‖ ^ 2 ∂μ = κ * ∫ x, ∑ i, ‖fderiv ℝ φ x (b i)‖ ^ 2 ∂μ +
      ∫ x, ‖D.potential x (φ x)‖ ^ 2 ∂μ -
      ∫ x, RCLike.re ⟪φ x, ∑ i, adjoint (D.symbolVec (b i))
        (fderiv ℝ D.potential x (b i) (φ x))⟫_𝕜 ∂μ := by
  have hD : D.IsLocallyBounded μ := IsLocallyBounded.of_continuous D hV.continuous
  set c := fun i => D.symbolVec (b i)
  -- the function `V φ` and its derivative
  let R := ContinuousLinearMap.restrictScalarsL 𝕜 F F' ℝ ℝ
  have hη : ContDiff ℝ 1 fun x => D.potential x (φ x) :=
    (R.contDiff.comp hV).clm_apply (hφ.of_le (by simp))
  have hηc : HasCompactSupport fun x => D.potential x (φ x) :=
    hφc.mono fun x hx h0 => hx (by simp [h0])
  have hη' (x v : E) : fderiv ℝ (fun x => D.potential x (φ x)) x v =
      fderiv ℝ D.potential x v (φ x) + D.potential x (fderiv ℝ φ x v) := by
    have h1 : HasFDerivAt (fun x => R (D.potential x)) (R ∘L fderiv ℝ D.potential x) x :=
      R.hasFDerivAt.comp x (hV.differentiable one_ne_zero x).hasFDerivAt
    have h2 := h1.clm_apply (hφ.differentiable (by simp) x).hasFDerivAt
    have h3 := congrArg (fun T : E →L[ℝ] F' => T v) h2.fderiv
    refine h3.trans ?_
    rw [add_comm]
    rfl
  -- square integrability
  have m1 (i) : MemLp (fun x => c i (fderiv ℝ φ x (b i))) 2 μ :=
    (c i).comp_memLp' (memLp_fderiv_apply hφ hφc (b i))
  have m2 : MemLp (fun x => D.potential x (φ x)) 2 μ :=
    hη.continuous.memLp_of_hasCompactSupport hηc
  have m3 (i) : MemLp (fun x => c i (φ x)) 2 μ :=
    (c i).comp_memLp' (hφ.continuous.memLp_of_hasCompactSupport hφc)
  have m4 (i) : MemLp (fun x => fderiv ℝ D.potential x (b i) (φ x)) 2 μ := by
    refine Continuous.memLp_of_hasCompactSupport ?_ (hφc.mono fun x hx h0 => hx (by simp [h0]))
    exact ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply hφ.continuous
  have m5 : MemLp (fun x => D.symbol (fderiv ℝ φ x)) 2 μ :=
    D.symbol.comp_memLp' ((hφ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (hφc.fderiv ℝ))
  -- the mixed terms
  have key (i) : ∫ x, ⟪c i (fderiv ℝ φ x (b i)), D.potential x (φ x)⟫_𝕜 ∂μ +
      ∫ x, ⟪D.potential x (φ x), c i (fderiv ℝ φ x (b i))⟫_𝕜 ∂μ =
        -∫ x, ⟪φ x, adjoint (c i) (fderiv ℝ D.potential x (b i) (φ x))⟫_𝕜 ∂μ := by
    have h1 : ∫ x, ⟪c i (φ x), fderiv ℝ (fun x => D.potential x (φ x)) x (b i)⟫_𝕜 ∂μ =
        -∫ x, ⟪c i (fderiv ℝ φ x (b i)), D.potential x (φ x)⟫_𝕜 ∂μ :=
      (HasWeakFDeriv.of_contDiff (hφ.of_le (by simp))).integral_bilin_fderiv
        (innerBilin 𝕜 F' ∘L (c i).restrictScalars ℝ) hη hηc (subset_univ _) (b i)
    have h2 (x : E) : ⟪c i (φ x), fderiv ℝ (fun x => D.potential x (φ x)) x (b i)⟫_𝕜 =
        ⟪φ x, adjoint (c i) (fderiv ℝ D.potential x (b i) (φ x))⟫_𝕜 +
          ⟪D.potential x (φ x), c i (fderiv ℝ φ x (b i))⟫_𝕜 := by
      have h3 := congrArg (fun T : F →L[𝕜] F => ⟪φ x, T (fderiv ℝ φ x (b i))⟫_𝕜) (hs (b i) x)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] at h3
      rw [hη', inner_add_right, ContinuousLinearMap.adjoint_inner_right]
      exact congrArg _ h3
    simp only [h2] at h1
    rw [integral_add _ (MemLp.integrable_inner 𝕜 m2 (m1 i))] at h1
    · rw [← neg_eq_iff_eq_neg] at h1
      rw [← h1]
      ring
    · simp only [ContinuousLinearMap.adjoint_inner_right]
      exact MemLp.integrable_inner 𝕜 (m3 i) (m4 i)
  have i1 (i) := MemLp.integrable_inner 𝕜 (m1 i) m2
  have i2 (i) : Integrable (fun x => ⟪φ x, adjoint (c i)
      (fderiv ℝ D.potential x (b i) (φ x))⟫_𝕜) μ := by
    simp only [ContinuousLinearMap.adjoint_inner_right]
    exact MemLp.integrable_inner 𝕜 (m3 i) (m4 i)
  have key' (i) : 2 * ∫ x, RCLike.re ⟪c i (fderiv ℝ φ x (b i)), D.potential x (φ x)⟫_𝕜 ∂μ =
      -∫ x, RCLike.re ⟪φ x, adjoint (c i) (fderiv ℝ D.potential x (b i) (φ x))⟫_𝕜 ∂μ := by
    have h1 := congrArg RCLike.re (key i)
    rw [map_add, map_neg, ← integral_re (i1 i), ← integral_re (i2 i),
      ← integral_re (MemLp.integrable_inner 𝕜 m2 (m1 i))] at h1
    simp only [inner_re_symm (𝕜 := 𝕜) (D.potential _ (φ _))] at h1
    rw [← h1, two_mul]
  -- the square of the sum
  have e1 (x : E) : ‖D.apply φ x‖ ^ 2 = ‖D.symbol (fderiv ℝ φ x)‖ ^ 2 +
      ∑ i, 2 * RCLike.re ⟪c i (fderiv ℝ φ x (b i)), D.potential x (φ x)⟫_𝕜 +
        ‖D.potential x (φ x)‖ ^ 2 := by
    rw [apply_apply, norm_add_sq (𝕜 := 𝕜), ← Finset.mul_sum, ← map_sum, ← sum_inner,
      D.symbol_eq_sum_symbolVec b]
  have i3 (i) : Integrable (fun x => 2 *
      RCLike.re ⟪c i (fderiv ℝ φ x (b i)), D.potential x (φ x)⟫_𝕜) μ := ((i1 i).re).const_mul 2
  have i4 : Integrable (fun x => ‖D.symbol (fderiv ℝ φ x)‖ ^ 2) μ :=
    m5.integrable_norm_pow two_ne_zero
  have i5 : Integrable (fun x => ∑ i, 2 *
      RCLike.re ⟪c i (fderiv ℝ φ x (b i)), D.potential x (φ x)⟫_𝕜) μ :=
    integrable_finsetSum _ fun i _ => i3 i
  have i6 : Integrable (fun x => ‖D.symbol (fderiv ℝ φ x)‖ ^ 2 + ∑ i, 2 *
      RCLike.re ⟪c i (fderiv ℝ φ x (b i)), D.potential x (φ x)⟫_𝕜) μ := i4.add i5
  simp only [e1, inner_sum, map_sum]
  rw [integral_add i6 (m2.integrable_norm_pow two_ne_zero), integral_add i4 i5,
    integral_finsetSum _ fun i _ => i3 i, integral_finsetSum _ fun i _ => (i2 i).re,
    h.integral_norm_sq_symbol b hφ hφc]
  simp only [integral_const_mul, key', Finset.sum_neg_distrib]
  ring

private theorem IsDiracType.hasCompactEmbedding_closedOp_aux [FiniteDimensional 𝕜 F]
    (h : D.IsDiracType κ)
    (hV : ContDiff ℝ 1 D.potential) (hs : ∀ v x, adjoint (D.symbolVec v) ∘L D.potential x =
      adjoint (D.potential x) ∘L D.symbolVec v) {W : E → ℝ} (hW : Tendsto W (cocompact E) atTop)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, -C ≤ W x)
    (hb : ∀ x v, W x * ‖v‖ ^ 2 ≤ ‖D.potential x v‖ ^ 2 - RCLike.re ⟪v, ∑ i,
      adjoint (D.symbolVec (b i)) (fderiv ℝ D.potential x (b i) v)⟫_𝕜) :
    (D.closedOp μ).HasCompactEmbedding := by
  have hD : D.IsLocallyBounded μ := IsLocallyBounded.of_continuous D hV.continuous
  refine h.isElliptic.hasCompactEmbedding_closedOp hD hW (max 1 C.toNNReal) fun φ hφ hφc => ?_
  have hf := h.integral_norm_sq_apply (μ := μ) b hV hs hφ hφc
  have m1 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφc
  have m2 : MemLp (D.apply φ) 2 μ := hD.memLp_apply (hφ.of_le (by simp)) hφc 2
  have c1 : Continuous fun x => ∑ i, adjoint (D.symbolVec (b i))
      (fderiv ℝ D.potential x (b i) (φ x)) :=
    continuous_finsetSum _ fun i _ => (adjoint (D.symbolVec (b i))).continuous.comp
      (((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply hφ.continuous)
  have i1 : Integrable (fun x => ‖D.potential x (φ x)‖ ^ 2) μ :=
    ((hD.memLp_potential hφc.isCompact m1 fun x hx =>
      image_eq_zero_of_notMem_tsupport hx).integrable_norm_pow two_ne_zero :)
  have i2 : Integrable (fun x => RCLike.re ⟪φ x, ∑ i, adjoint (D.symbolVec (b i))
      (fderiv ℝ D.potential x (b i) (φ x))⟫_𝕜) μ :=
    (RCLike.continuous_re.comp (hφ.continuous.inner c1)).integrable_of_hasCompactSupport
      (hφc.mono fun x hx h0 => hx (by simp [h0]))
  have i3 : Integrable (fun x => C * ‖φ x‖ ^ 2) μ :=
    (m1.integrable_norm_pow two_ne_zero).const_mul C
  have i4 : Integrable (fun x => ‖D.potential x (φ x)‖ ^ 2 - RCLike.re ⟪φ x, ∑ i,
      adjoint (D.symbolVec (b i)) (fderiv ℝ D.potential x (b i) (φ x))⟫_𝕜) μ := i1.sub i2
  set g : E → ℝ := fun x => ‖D.potential x (φ x)‖ ^ 2 - RCLike.re ⟪φ x, ∑ i,
      adjoint (D.symbolVec (b i)) (fderiv ℝ D.potential x (b i) (φ x))⟫_𝕜 + C * ‖φ x‖ ^ 2 with hg
  have ig : Integrable g μ := i4.add i3
  -- the real inequality
  have h1 : ∫ x, g x ∂μ ≤ ∫ x, ‖D.apply φ x‖ ^ 2 ∂μ + C * ∫ x, ‖φ x‖ ^ 2 ∂μ := by
    rw [hg, integral_add i4 i3, integral_sub i1 i2, integral_const_mul, hf]
    have h2 : 0 ≤ κ * ∫ x, ∑ i, ‖fderiv ℝ φ x (b i)‖ ^ 2 ∂μ :=
      mul_nonneg h.pos.le (integral_nonneg fun x => by positivity)
    linarith
  have h3 (x : E) : (W x + C) * ‖φ x‖ ^ 2 ≤ g x := by
    rw [add_mul]
    exact add_le_add (hb x (φ x)) le_rfl
  have h4 (x : E) : 0 ≤ (W x + C) * ‖φ x‖ ^ 2 :=
    mul_nonneg (by linarith [hC x]) (by positivity)
  calc ∫⁻ x, ENNReal.ofReal (W x) * ‖φ x‖ₑ ^ 2 ∂μ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul' (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ (h3 x))
        gcongr
        linarith
    _ = ENNReal.ofReal (∫ x, g x ∂μ) := (ofReal_integral_eq_lintegral_ofReal ig
        (Eventually.of_forall fun x => (h4 x).trans (h3 x))).symm
    _ ≤ ENNReal.ofReal (max 1 C * ((eLpNorm φ 2 μ).toReal ^ 2 +
        (eLpNorm (D.apply φ) 2 μ).toReal ^ 2)) := by
      refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
      rw [m1.integral_norm_sq_eq, m2.integral_norm_sq_eq, mul_add, add_comm]
      gcongr
      · exact le_max_right _ _
      · exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal m1.eLpNorm_ne_top, ENNReal.ofReal_toReal m2.eLpNorm_ne_top]
      congr 1
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      push_cast
      rw [Real.coe_toNNReal _ hC0]

/-- **Confinement** for an operator of Dirac type: if the terms of order zero in the Weitzenböck
formula are at least `W |v|²` for a function `W` which tends to infinity, then the closed operator
has compact embedding. -/
theorem IsDiracType.hasCompactEmbedding_closedOp [FiniteDimensional 𝕜 F] (h : D.IsDiracType κ)
    (hV : ContDiff ℝ 1 D.potential) (hs : ∀ v x, adjoint (D.symbolVec v) ∘L D.potential x =
      adjoint (D.potential x) ∘L D.symbolVec v) {W : E → ℝ} (hW : Tendsto W (cocompact E) atTop)
    (hb : ∀ x v, W x * ‖v‖ ^ 2 ≤ ‖D.potential x v‖ ^ 2 - RCLike.re ⟪v, ∑ i,
      adjoint (D.symbolVec (b i)) (fderiv ℝ D.potential x (b i) v)⟫_𝕜) :
    (D.closedOp μ).HasCompactEmbedding := by
  -- outside a compact set `W` is not negative, and on it the terms of order zero are bounded below
  set B : E → F →L[𝕜] F := fun x => ∑ i, adjoint (D.symbolVec (b i)) ∘L
    (fderiv ℝ D.potential x (b i)) with hB
  have hBc : Continuous B := continuous_finsetSum _ fun i _ =>
    continuous_const.clm_comp ((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  obtain ⟨K, hK, hKW⟩ := mem_cocompact.1 (hW.eventually_ge_atTop 0)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hBc.continuousOn
  refine h.hasCompactEmbedding_closedOp_aux b hV hs (W := fun x => max (W x) (-max C 0))
    (tendsto_atTop_mono (fun x => le_max_left _ _) hW) (le_max_right C 0)
    (fun x => le_max_right _ _) fun x v => ?_
  rcases le_total (-max C 0) (W x) with h1 | h1
  · simpa only [max_eq_left h1] using hb x v
  simp only [max_eq_right h1]
  by_cases hx : x ∈ K
  · have h2 : RCLike.re ⟪v, B x v⟫_𝕜 ≤ max C 0 * ‖v‖ ^ 2 :=
      calc _ ≤ ‖v‖ * ‖B x v‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖v‖ * (max C 0 * ‖v‖) := by
          gcongr
          exact (B x).le_of_opNorm_le ((hC x hx).trans (le_max_left _ _)) v
        _ = _ := by ring
    have h3 : B x v = ∑ i, adjoint (D.symbolVec (b i)) (fderiv ℝ D.potential x (b i) v) := by
      simp [hB]
    rw [← h3]
    nlinarith [sq_nonneg ‖D.potential x v‖]
  · have h2 : 0 ≤ W x := hKW hx
    rw [show -max C 0 = W x from le_antisymm (by linarith [le_max_right C 0]) h1]
    exact hb x v

end integrals

end FirstOrder
