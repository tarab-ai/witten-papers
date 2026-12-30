/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.DiracLaplacian
import Geomlib.Operators.FirstOrderDirichlet
import Geomlib.Operators.Localisation
import Geomlib.Sobolev.Hardy

/-!
# Hardy's inequality for operators of Dirac type

Let `D = ∑ᵢ c(bᵢ) ∂ᵢ` be an operator of Dirac type with the constant `κ` on a Euclidean space of
dimension `n`, without a potential. Then

`((n - 2) / 2) √κ ‖u‖ ≤ ‖ |x| D u ‖`.

The constant is the constant for the gradient, although `|D u|` can be much smaller than `|∇ u|` at
a point.

## The proof

For a smooth function `u` with compact support there is the identity

`∫ |x|² |D u|² = ∫ |∇ (c(x) u)|²`.

Both sides are `-∫ ⟪u, κ |x|² Δ u + 2 c(x)† D u⟫`: for the left side this is Green's formula with
`D† D = -κ Δ`, for the right side it is Green's formula with `Δ (c(x) u) = c(x) Δ u + 2 D u` and
`c(x)† c(x) = κ |x|²`. Now `|c(x) u| = √κ |x| |u|`, and Hardy's inequality for the function `c(x) u`
gives the result. No condition at the origin is necessary, and no spherical harmonics.

## Main statements

* `FirstOrder.IsDiracType.integral_norm_sq_smul_apply`: the identity.
* `FirstOrder.IsDiracType.hardy_testFunction`, `FirstOrder.IsDiracType.hardy`: **the inequality**,
  for test functions and for the closed operator in `L²`.

## References

* Adimurthi, K. Tintarev, *Hardy inequalities for weighted Dirac operator*, arXiv:0812.2778. The
  proof there uses the spectrum of the spherical part of `D`.
-/

open MeasureTheory Set Filter Laplacian Module
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace
open ContinuousLinearMap (adjoint)

variable {𝕜 E F F' ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F']
  [CompleteSpace F] [CompleteSpace F'] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] (b : OrthonormalBasis ι ℝ E) {μ : Measure E} [μ.IsAddHaarMeasure]

namespace FirstOrder

variable {D : FirstOrder 𝕜 E F F'} {κ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ F']
  [IsScalarTower ℝ 𝕜 F'] in
/-- `c(x)† c(x) = κ |x|²`. -/
theorem IsDiracType.inner_symbolVec_symbolVec (h : D.IsDiracType κ) (v : E) (a a' : F) :
    ⟪D.symbolVec v a, D.symbolVec v a'⟫_𝕜 = ((κ * ‖v‖ ^ 2 : ℝ) : 𝕜) * ⟪a, a'⟫_𝕜 := by
  have h1 := h.inner_add_inner v v a a'
  rw [real_inner_self_eq_norm_sq, ← two_mul, mul_assoc 2, RCLike.ofReal_mul 2, mul_assoc,
    RCLike.ofReal_ofNat] at h1
  exact mul_left_cancel₀ two_ne_zero h1

/-- `∫ ∑ᵢ |∂ᵢ g|² = -∫ ⟪g, Δ g⟫` for a smooth function with compact support. -/
theorem integral_sum_norm_sq_fderiv {g : E → F} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ((∫ x, ∑ i, ‖fderiv ℝ g x (b i)‖ ^ 2 ∂μ : ℝ) : 𝕜) = -∫ x, ⟪g x, Δ g x⟫_𝕜 ∂μ := by
  have hD := isLocallyBounded_grad (𝕜 := 𝕜) (F := F) b μ
  have hV : (grad 𝕜 F b).potential = 0 := rfl
  have h1 := integral_inner_apply hD (hg.of_le (by simp)) (φ := g)
    ((contDiff_apply_of_potential_eq_zero hV hg).of_le (by simp))
    (hgc.of_isClosed_subset (isClosed_tsupport _) (tsupport_apply_subset g))
  rw [(isDiracType_grad b).formalAdjoint_apply_apply hV (hg.of_le (by simp))] at h1
  rw [← integral_ofReal, ← integral_neg]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    (h1.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)))
  · beta_reduce
    rw [inner_self_eq_norm_sq_to_K, apply_eq_of_potential_eq_zero hV, ← RCLike.ofReal_pow,
      norm_sq_grad_symbol]
  · simp only [RCLike.ofReal_one, one_smul, Pi.neg_apply, inner_neg_right]

/-- **The identity** `∫ |x|² |D φ|² = ∫ |∇ (c(x) φ)|²` for an operator `D` of Dirac type with the
symbol `c`, and a smooth function `φ` with compact support. -/
theorem IsDiracType.integral_norm_sq_smul_apply (h : D.IsDiracType κ) (hV : D.potential = 0)
    {φ : E → F} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, ‖‖x‖ • D.apply φ x‖ ^ 2 ∂μ =
      ∫ x, ∑ i, ‖fderiv ℝ (fun x => D.symbolVec x (φ x)) x (b i)‖ ^ 2 ∂μ := by
  have hD : D.IsLocallyBounded μ := .of_continuous D (hV ▸ continuous_const)
  have hg : ContDiff ℝ ∞ fun x => D.symbolVec x (φ x) := contDiff_symbolVec_apply hφ
  have hgc : HasCompactSupport fun x => D.symbolVec x (φ x) :=
    hφc.mono fun x hx h0 => hx (by simp [h0])
  have hDφ := contDiff_apply_of_potential_eq_zero hV hφ
  have hDφc : HasCompactSupport (D.apply φ) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) (tsupport_apply_subset φ)
  have hψ : ContDiff ℝ ∞ fun x => ‖x‖ ^ 2 • D.apply φ x := (contDiff_norm_sq ℝ).smul hDφ
  -- the formal adjoint of `D`, applied to `|x|² D φ`
  have h1 (x : E) : D.formalAdjoint.apply (fun x => ‖x‖ ^ 2 • D.apply φ x) x =
      -((κ * ‖x‖ ^ 2 : ℝ) : 𝕜) • Δ φ x - (2 : 𝕜) • adjoint (D.symbolVec x) (D.apply φ x) := by
    have h2 : D.formalAdjoint.symbolAt (fderiv ℝ (fun x : E => ‖x‖ ^ 2) x) =
        -((2 : 𝕜) • adjoint (D.symbolVec x)) := by
      rw [fderiv_norm_sq_apply, ← Nat.cast_smul_eq_nsmul ℝ, symbolAt_smul, symbolAt_formalAdjoint,
        smul_neg, symbolVec]
      push_cast
      rfl
    rw [apply_fun_smul _ ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero x)
      (hDφ.differentiable (by simp) x), h.formalAdjoint_apply_apply hV (hφ.of_le (by simp)), h2,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), Pi.neg_apply, Pi.smul_apply, neg_apply, smul_apply,
      smul_neg, smul_smul, neg_smul, ← sub_eq_add_neg]
    push_cast
    rw [mul_comm (κ : 𝕜)]
  have h3 := integral_inner_apply hD (hφ.of_le (by simp)) (hψ.of_le (by simp))
    (hDφc.smul_left (f := fun x => ‖x‖ ^ 2))
  have h4 := integral_sum_norm_sq_fderiv (𝕜 := 𝕜) (μ := μ) b hg hgc
  have h5 : ((∫ x, ‖‖x‖ • D.apply φ x‖ ^ 2 ∂μ : ℝ) : 𝕜) =
      ((∫ x, ∑ i, ‖fderiv ℝ (fun x => D.symbolVec x (φ x)) x (b i)‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
    rw [h4, ← integral_ofReal, ← integral_neg]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
      (h3.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)))
    · beta_reduce
      rw [norm_smul, norm_norm, mul_pow, RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_right,
        inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    · beta_reduce
      rw [h1, laplacian_symbolVec_apply hV (hφ.of_le (by simp)), inner_sub_right, inner_smul_right,
        inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_add_right,
        h.inner_symbolVec_symbolVec, ← Nat.cast_smul_eq_nsmul 𝕜, inner_smul_right]
      push_cast
      ring
  exact_mod_cast h5

/-- **Hardy's inequality for operators of Dirac type**, for test functions. -/
theorem IsDiracType.hardy_testFunction (h : D.IsDiracType κ) (hV : D.potential = 0)
    {φ : E → F} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ENNReal.ofReal ((finrank ℝ E - 2) / 2 * √κ) * eLpNorm φ 2 μ ≤
      eLpNorm (fun x => ‖x‖ • D.apply φ x) 2 μ := by
  rcases le_or_gt (finrank ℝ E) 2 with hn | hn
  · have h0 : ((finrank ℝ E : ℝ) - 2) / 2 * √κ ≤ 0 := by
      have : (finrank ℝ E : ℝ) ≤ 2 := by exact_mod_cast hn
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    rw [ENNReal.ofReal_of_nonpos h0, zero_mul]
    exact zero_le
  have hn' : (0 : ℝ) < finrank ℝ E - 2 := sub_pos.2 (by exact_mod_cast hn)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have := Module.punctured_nhds_neBot ℝ E 0
  set b := stdOrthonormalBasis ℝ E
  set g : E → F' := fun x => D.symbolVec x (φ x) with hgdef
  have hD : D.IsLocallyBounded μ := .of_continuous D (hV ▸ continuous_const)
  have hg : ContDiff ℝ ∞ g := contDiff_symbolVec_apply hφ
  have hgc : HasCompactSupport g := hφc.mono fun x hx h0 => hx (by simp [hgdef, h0])
  have hDφ := contDiff_apply_of_potential_eq_zero hV hφ
  have hDφc : HasCompactSupport (D.apply φ) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) (tsupport_apply_subset φ)
  have m1 : MemLp (fderiv ℝ g) 2 μ :=
    (hg.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hgc.fderiv ℝ)
  have m2 : MemLp (fun x => ‖x‖ • D.apply φ x) 2 μ :=
    (continuous_norm.smul hDφ.continuous).memLp_of_hasCompactSupport
      (hDφc.smul_left (f := fun x => ‖x‖))
  -- the derivative of `g`
  have h1 : eLpNorm (fderiv ℝ g) 2 μ ≤ eLpNorm (fun x => ‖x‖ • D.apply φ x) 2 μ := by
    rw [← ENNReal.toReal_le_toReal m1.eLpNorm_ne_top m2.eLpNorm_ne_top]
    refine le_of_sq_le_sq ?_ ENNReal.toReal_nonneg
    rw [← m1.integral_norm_sq_eq, ← m2.integral_norm_sq_eq, h.integral_norm_sq_smul_apply b hV hφ
      hφc]
    refine integral_mono (m1.integrable_norm_pow two_ne_zero) (integrable_finsetSum _ fun i _ => ?_)
      fun x => norm_sq_le_sum_norm_sq b _
    exact (((hg.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hgc.fderiv ℝ).comp_left (g := fun T : E →L[ℝ] F' => T (b i)) rfl)).integrable_norm_pow
        two_ne_zero
  -- Hardy's inequality for `g`
  let _ := InnerProductSpace.restrictReal 𝕜 F'
  have h2 := (MemH1.of_contDiff (μ := μ) (hg.of_le (by simp)) hgc).hardy hn
  have h3 : eLpNorm (fun x => ‖x‖⁻¹ • g x) 2 μ = ENNReal.ofReal √κ * eLpNorm φ 2 μ := by
    have h4 : ∀ᵐ x ∂μ, ‖‖x‖⁻¹ • g x‖ = ‖√κ • φ x‖ := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := μ) (0 : E))] with x hx
      have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      have h5 : ‖g x‖ = √κ * ‖x‖ * ‖φ x‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
        rw [h.norm_symbolVec_sq, mul_pow, mul_pow, Real.sq_sqrt h.pos.le]
      rw [norm_smul, norm_smul, norm_inv, norm_norm, h5, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      field_simp
    have m3 : AEStronglyMeasurable (fun x => ‖x‖⁻¹ • g x) μ :=
      (measurable_norm.inv.aestronglyMeasurable).smul hg.continuous.aestronglyMeasurable
    rw [eLpNorm_congr_norm_ae m3 (hφ.continuous.const_smul _).aestronglyMeasurable h4]
    refine (eLpNorm_const_smul √κ φ 2 μ).trans ?_
    rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
  rw [h3] at h2
  calc _ = ENNReal.ofReal ((finrank ℝ E - 2) / 2) * (ENNReal.ofReal √κ * eLpNorm φ 2 μ) := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ ENNReal.ofReal ((finrank ℝ E - 2) / 2) * (ENNReal.ofReal (2 / (finrank ℝ E - 2)) *
        eLpNorm (fun x => ‖x‖ • D.apply φ x) 2 μ) :=
        mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl h1))
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have h5 : ((finrank ℝ E : ℝ) - 2) / 2 * (2 / (finrank ℝ E - 2)) = 1 := by field_simp
        rw [h5, ENNReal.ofReal_one, one_mul]

/-- The inequality for the function `χ u`, where `χ` is smooth with compact support. -/
private theorem IsDiracType.hardy_smul (h : D.IsDiracType κ) (hV : D.potential = 0) {u : Lp F 2 μ}
    {w : Lp F' 2 μ} (huw : (u, w) ∈ (D.closedOp μ).graph) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) :
    ENNReal.ofReal ((finrank ℝ E - 2) / 2 * √κ) * eLpNorm (fun x => χ x • u x) 2 μ ≤
      eLpNorm (fun x => ‖x‖ • (χ x • w x + D.symbolAt (fderiv ℝ χ x) (u x))) 2 μ := by
  have hD : D.IsLocallyBounded μ := .of_continuous D (hV ▸ continuous_const)
  set C := ENNReal.ofReal ((finrank ℝ E - 2) / 2 * √κ) with hC
  have m1 : MemLp χ ∞ μ := hχ.continuous.memLp_top_of_hasCompactSupport hχc μ
  have m2 : MemLp (fun x => ‖x‖ * χ x) ∞ μ :=
    (continuous_norm.mul hχ.continuous).memLp_top_of_hasCompactSupport hχc.mul_left μ
  have hs1 : Continuous fun x => D.symbolAt (fderiv ℝ χ x) :=
    D.continuous_symbolAt.comp (hχ.continuous_fderiv (by simp))
  have hs2 : Continuous fun x : E => ((‖x‖ : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.comp continuous_norm
  have hs : Continuous fun x => ((‖x‖ : ℝ) : 𝕜) • D.symbolAt (fderiv ℝ χ x) := hs2.smul hs1
  have m3 : MemLp (fun x => ((‖x‖ : ℝ) : 𝕜) • D.symbolAt (fderiv ℝ χ x)) ∞ μ :=
    hs.memLp_top_of_hasCompactSupport
      ((hχc.fderiv ℝ).mono fun x hx h0 => hx (by simp [h0])) μ
  let S : Lp F 2 μ × Lp F' 2 μ → Lp F' 2 μ := fun p => smulLp 𝕜 _ m2 p.2 + multLp _ m3 p.1
  have hS (u : Lp F 2 μ) (w : Lp F' 2 μ) : S (u, w) =ᵐ[μ]
      fun x => ‖x‖ • (χ x • w x + D.symbolAt (fderiv ℝ χ x) (u x)) := by
    filter_upwards [Lp.coeFn_add (smulLp 𝕜 _ m2 w) (multLp _ m3 u), coeFn_smulLp 𝕜 m2 w,
      coeFn_multLp m3 u] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, smul_add, smul_smul, smul_apply,
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have key : C * ‖smulLp 𝕜 χ m1 u‖ₑ ≤ ‖S (u, w)‖ₑ := by
    refine closedOp_induction hD (P := fun u w => C * ‖smulLp 𝕜 χ m1 u‖ₑ ≤ ‖S (u, w)‖ₑ) ?_
      (fun u w φ hφ hφc h1 h2 => ?_) huw
    · have hSc : Continuous S := by fun_prop
      refine isClosed_le ?_ hSc.eNorm
      exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
        ((smulLp 𝕜 χ m1).continuous.comp continuous_fst).eNorm
    · have h3 := h.hardy_testFunction (μ := μ) hV (hχ.smul hφ) hφc.smul_left
      rw [Lp.eNorm_def, Lp.eNorm_def]
      refine (Eq.trans_le ?_ h3).trans_eq ?_
      · refine congrArg _ (eLpNorm_congr_ae ((coeFn_smulLp 𝕜 m1 u).trans ?_))
        filter_upwards [h1] with x hx
        rw [hx]
        rfl
      · refine eLpNorm_congr_ae (EventuallyEq.trans ?_ (hS u w).symm)
        filter_upwards [h1, h2] with x hx hx'
        rw [hx, hx']
        exact congrArg _ (D.apply_fun_smul (hχ.differentiable (by simp) x)
          (hφ.differentiable (by simp) x))
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae (coeFn_smulLp 𝕜 m1 u),
    eLpNorm_congr_ae (hS u w)] at key
  exact key

/-- **Hardy's inequality for operators of Dirac type**: `((n - 2) / 2) √κ ‖u‖ ≤ ‖ |x| D u ‖` for
every element `u` of the domain of the closed operator in `L²`. The right side can be infinite. -/
theorem IsDiracType.hardy (h : D.IsDiracType κ) (hV : D.potential = 0) {u : Lp F 2 μ}
    {w : Lp F' 2 μ} (huw : (u, w) ∈ (D.closedOp μ).graph) :
    ENNReal.ofReal ((finrank ℝ E - 2) / 2 * √κ) * eLpNorm u 2 μ ≤
      eLpNorm (fun x => ‖x‖ • w x) 2 μ := by
  set C := ENNReal.ofReal ((finrank ℝ E - 2) / 2 * √κ) with hC
  obtain ⟨χ, A, hχ, hχc, hχ1, hχe, hχ0, hχd⟩ := exists_cutoff_seq E
  have hχb (k : ℕ) (x : E) : ‖χ k x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχ1 k x).1]
    exact (hχ1 k x).2
  have hχm (k : ℕ) : AEStronglyMeasurable (χ k) μ := (hχ k).continuous.aestronglyMeasurable
  have m1 (k : ℕ) := (Lp.memLp u).smul_of_norm_le_one (hχm k) (hχb k)
  have t1 := (Lp.memLp u).tendsto_eLpNorm_smul_sub two_ne_zero ENNReal.ofNat_ne_top hχm hχb
    (tendsto_cutoff hχe)
  -- the terms with the derivatives of the cut-off functions
  set r : ℕ → E → F' := fun k x => ‖x‖ • D.symbolAt (fderiv ℝ (χ k) x) (u x) with hr
  have hrm (k : ℕ) : AEStronglyMeasurable (r k) μ :=
    continuous_norm.aestronglyMeasurable.smul
      (((hχ k).continuous_fderiv (by simp)).aestronglyMeasurable.symbolAt D
        (Lp.aestronglyMeasurable u))
  have t2 : Tendsto (fun k => eLpNorm (r k) 2 μ) atTop (𝓝 0) := by
    have h1 := tendsto_eLpNorm_sub_of_dominated (ν := μ) (p := 2) two_ne_zero ENNReal.ofNat_ne_top
      (f := r) (g := 0) (b := fun x => ‖D.symbol‖ * (3 * A) * ‖u x‖) hrm
      ((Lp.memLp u).norm.const_mul _) (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · simpa only [sub_zero] using h1
    · have h2 : ‖x‖ * ‖fderiv ℝ (χ k) x‖ ≤ 3 * A :=
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
          (mul_norm_fderiv_cutoff_le hχ0 hχd k x)
      calc ‖r k x‖ ≤ ‖x‖ * (‖D.symbol‖ * ‖fderiv ℝ (χ k) x‖ * ‖u x‖) := by
            rw [hr, norm_smul, norm_norm]
            gcongr
            exact D.norm_symbolAt_apply_le _ _
        _ = ‖D.symbol‖ * (‖x‖ * ‖fderiv ℝ (χ k) x‖) * ‖u x‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (norm_nonneg _)
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have h3 : ‖x‖ < k + 1 := hN.trans_lt (lt_of_le_of_lt (Nat.cast_le.2 hk) (lt_add_one _))
      simp [hr, fderiv_cutoff_eq_zero hχe h3]
  have t3 : Tendsto (fun k => eLpNorm (fun x => ‖x‖ • w x) 2 μ + (eLpNorm (r k) 2 μ +
      C * eLpNorm ((fun x => χ k x • u x) - (u : E → F)) 2 μ)) atTop
        (𝓝 (eLpNorm (fun x => ‖x‖ • w x) 2 μ)) := by
    have h1 := t2.add (ENNReal.Tendsto.const_mul (a := C) t1 (Or.inr ENNReal.ofReal_ne_top))
    rw [mul_zero, add_zero] at h1
    simpa using tendsto_const_nhds.add h1
  refine ge_of_tendsto' t3 fun k => ?_
  have h1 := h.hardy_smul hV huw (hχ k) (hχc k)
  have hwm : AEStronglyMeasurable (fun x => ‖x‖ • χ k x • w x) μ :=
    continuous_norm.aestronglyMeasurable.smul ((hχm k).smul (Lp.aestronglyMeasurable w))
  have h2 : eLpNorm (fun x => ‖x‖ • (χ k x • w x + D.symbolAt (fderiv ℝ (χ k) x) (u x))) 2 μ ≤
      eLpNorm (fun x => ‖x‖ • w x) 2 μ + eLpNorm (r k) 2 μ := by
    simp only [smul_add]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
    refine eLpNorm_mono_ae hwm (Eventually.of_forall fun x => ?_)
    rw [smul_comm, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχb k x)
  have h3 : eLpNorm u 2 μ ≤ eLpNorm (fun x => χ k x • u x) 2 μ +
      eLpNorm ((fun x => χ k x • u x) - (u : E → F)) 2 μ := by
    have h4 : (u : E → F) = (fun x => χ k x • u x) - ((fun x => χ k x • u x) - (u : E → F)) := by
      abel
    nth_rw 1 [h4]
    exact eLpNorm_sub_le one_le_two
  calc C * eLpNorm u 2 μ ≤ C * (eLpNorm (fun x => χ k x • u x) 2 μ +
        eLpNorm ((fun x => χ k x • u x) - (u : E → F)) 2 μ) := mul_le_mul' le_rfl h3
    _ = C * eLpNorm (fun x => χ k x • u x) 2 μ +
        C * eLpNorm ((fun x => χ k x • u x) - (u : E → F)) 2 μ := mul_add _ _ _
    _ ≤ (eLpNorm (fun x => ‖x‖ • w x) 2 μ + eLpNorm (r k) 2 μ) +
        C * eLpNorm ((fun x => χ k x • u x) - (u : E → F)) 2 μ := add_le_add (h1.trans h2) le_rfl
    _ = _ := add_assoc _ _ _

end FirstOrder
