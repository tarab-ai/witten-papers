/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.WeakSeq
import Geomlib.Operators.MultiplicationLp
import Geomlib.Sobolev.MemH1
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Rellich's theorem

Let `u k` be a sequence in `L²(E; F)`, `F` finite-dimensional, which converges weakly to `u₀`. If on
an open set `U` the functions have weak derivatives which are bounded in `L²` on compact sets, then
`u k → u₀` in `L²` on every compact subset of `U`.

The proof uses mollification: `‖β ⋆ u - u‖ ≤ r ‖u'‖` for a bump function of radius `r`, uniformly in
the sequence, and for fixed `β` the functions `β ⋆ u k` converge at every point.

## Main results

* `MemH1.eLpNorm_translate_sub_le`: `‖u(· - t) - u‖ ≤ ‖t‖ ‖u'‖` in `L²`.
* `MemH1.eLpNorm_mollify_sub_le`: `‖β ⋆ u - u‖ ≤ r ‖u'‖`.
* `tendsto_eLpNorm_restrict_of_weaklyTendsto`: **Rellich's theorem** for weakly convergent
  sequences.
* `exists_subseq_tendsto_eLpNorm_restrict`: bounded sequences have a subsequence which converges in
  `L²` on compact sets.
* `tendsto_of_weaklyTendsto_of_tight`: convergence in `L²(E)` if there is no loss of mass at
  infinity.
* `exists_eLpNorm_compl_closedBall_le`: a potential which tends to infinity prevents the loss of
  mass.
* `MemH1.exists_of_eLpNorm_le`: a limit in `L²` of functions with bounded gradients is in `H¹`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 5.7.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Translations -/

section translation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The difference of a function of class `C¹` and its translate, in `L²`. -/
private theorem lintegral_translate_sub_sq_le {φ : E → F} (hφ : ContDiff ℝ 1 φ) (t : E) :
    ∫⁻ x, ‖φ (x - t) - φ x‖ₑ ^ 2 ∂μ ≤ ‖t‖ₑ ^ 2 * ∫⁻ x, ‖fderiv ℝ φ x‖ₑ ^ 2 ∂μ := by
  set ν : Measure ℝ := volume.restrict (Ioc 0 1) with hν
  have hν1 : ν univ = 1 := by simp [hν]
  have hprob : IsProbabilityMeasure ν := ⟨hν1⟩
  have hdφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hg (x : E) : Continuous fun s : ℝ => fderiv ℝ φ (x - s • t) t := by fun_prop
  -- the fundamental theorem of calculus on the segment
  have h1 (x : E) : φ (x - t) - φ x = -∫ s, fderiv ℝ φ (x - s • t) t ∂ν := by
    have h2 (s : ℝ) : HasDerivAt (fun s : ℝ => φ (x - s • t)) (-fderiv ℝ φ (x - s • t) t) s := by
      have h3 : HasDerivAt (fun s : ℝ => x - s • t) (-t) s := by
        simpa using ((hasDerivAt_id s).smul_const t).const_sub x
      rw [← _root_.map_neg]
      exact (hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h3
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun s _ => h2 s) ((hg x).neg.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_neg] at h4
    simpa using h4.symm
  have h5 (x : E) : ‖φ (x - t) - φ x‖ₑ ^ 2 ≤ ∫⁻ s, ‖t‖ₑ ^ 2 * ‖fderiv ℝ φ (x - s • t)‖ₑ ^ 2 ∂ν := by
    have h6 : AEStronglyMeasurable (fun s : ℝ => fderiv ℝ φ (x - s • t) t) ν :=
      (hg x).aestronglyMeasurable
    rw [h1, eNorm_neg]
    calc ‖∫ s, fderiv ℝ φ (x - s • t) t ∂ν‖ₑ ^ 2
        ≤ eLpNorm (fun s : ℝ => fderiv ℝ φ (x - s • t) t) 1 ν ^ 2 := by
          rw [eLpNorm_one_eq_lintegral_eNorm h6]
          gcongr
          exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ eLpNorm (fun s : ℝ => fderiv ℝ φ (x - s • t) t) 2 ν ^ 2 := by
          gcongr
          exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
      _ = ∫⁻ s, ‖fderiv ℝ φ (x - s • t) t‖ₑ ^ 2 ∂ν := eLpNorm_two_sq h6
      _ ≤ _ := by
          refine lintegral_mono fun s => ?_
          rw [← mul_pow, mul_comm]
          gcongr
          exact ContinuousLinearMap.le_opENorm _ _
  have hm : AEMeasurable (Function.uncurry fun (x : E) (s : ℝ) =>
      ‖t‖ₑ ^ 2 * ‖fderiv ℝ φ (x - s • t)‖ₑ ^ 2) (μ.prod ν) := by
    have h7 : Continuous (Function.uncurry fun (x : E) (s : ℝ) =>
        ‖t‖ₑ ^ 2 * ‖fderiv ℝ φ (x - s • t)‖ₑ ^ 2) := by
      refine ENNReal.continuous_const_mul (by simp) |>.comp ?_
      exact ((ENNReal.continuous_pow 2).comp continuous_eNorm).comp
        (hdφ.comp (continuous_fst.sub (continuous_snd.smul continuous_const)))
    exact h7.aemeasurable
  calc ∫⁻ x, ‖φ (x - t) - φ x‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ x, ∫⁻ s, ‖t‖ₑ ^ 2 * ‖fderiv ℝ φ (x - s • t)‖ₑ ^ 2 ∂ν ∂μ := lintegral_mono h5
    _ = ∫⁻ s, ∫⁻ x, ‖t‖ₑ ^ 2 * ‖fderiv ℝ φ (x - s • t)‖ₑ ^ 2 ∂μ ∂ν := lintegral_lintegral_swap hm
    _ = ∫⁻ _, ‖t‖ₑ ^ 2 * ∫⁻ x, ‖fderiv ℝ φ x‖ₑ ^ 2 ∂μ ∂ν := by
        refine lintegral_congr fun s => ?_
        rw [lintegral_const_mul' _ _ (by simp)]
        congr 1
        exact lintegral_sub_right_eq_self (fun x => ‖fderiv ℝ φ x‖ₑ ^ 2) (s • t)
    _ = ‖t‖ₑ ^ 2 * ∫⁻ x, ‖fderiv ℝ φ x‖ₑ ^ 2 ∂μ := by rw [lintegral_const, hν1, mul_one]

variable {u : E → F} {u' : E → E →L[ℝ] F}

/-- **Translations of a function in `H¹`**: `‖u(· - t) - u‖ ≤ ‖t‖ ‖u'‖` in `L²`. -/
theorem MemH1.eLpNorm_translate_sub_le (h : MemH1 u u' μ) (t : E) :
    eLpNorm (fun x => u (x - t) - u x) 2 μ ≤ ‖t‖ₑ * eLpNorm u' 2 μ := by
  obtain ⟨φ, hφ, hφc, hl, hl'⟩ := h.exists_testFunction_seq
  have mφ (k : ℕ) : MemH1 (φ k) (fderiv ℝ (φ k)) μ := .of_contDiff ((hφ k).of_le (by simp)) (hφc k)
  have hmp : MeasurePreserving (fun x : E => x - t) μ μ := measurePreserving_sub_right μ t
  have hφt (k : ℕ) : eLpNorm (fun x => φ k (x - t) - φ k x) 2 μ ≤
      ‖t‖ₑ * eLpNorm (fderiv ℝ (φ k)) 2 μ := by
    have h1 : ContDiff ℝ 1 (φ k) := (hφ k).of_le (by simp)
    have h2 : AEStronglyMeasurable (fun x => φ k (x - t) - φ k x) μ :=
      ((h1.continuous.comp (continuous_sub_right t)).sub h1.continuous).aestronglyMeasurable
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, eLpNorm_two_sq h2,
      eLpNorm_two_sq (mφ k).memLp_deriv.aestronglyMeasurable]
    exact lintegral_translate_sub_sq_le h1 t
  have hb (k : ℕ) : eLpNorm (fun x => u (x - t) - u x) 2 μ ≤ eLpNorm (φ k - u) 2 μ +
      ‖t‖ₑ * (eLpNorm (fderiv ℝ (φ k) - u') 2 μ + eLpNorm u' 2 μ) + eLpNorm (φ k - u) 2 μ := by
    have h1 : (fun x => u (x - t) - u x) = -((φ k - u) ∘ fun x => x - t) +
        (fun x => φ k (x - t) - φ k x) + (φ k - u) := by
      funext x
      simp only [Pi.add_apply, Pi.neg_apply, Function.comp_apply, Pi.sub_apply]
      abel
    rw [h1]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add_left ((eLpNorm_add_le
      one_le_two).trans (add_le_add ?_ ((hφt k).trans ?_))) _)
    · rw [eLpNorm_neg, eLpNorm_comp_measurePreserving
        ((mφ k).memLp.sub h.memLp).aestronglyMeasurable hmp]
    · gcongr
      calc eLpNorm (fderiv ℝ (φ k)) 2 μ = eLpNorm (fderiv ℝ (φ k) - u' + u') 2 μ := by
            rw [sub_add_cancel]
        _ ≤ _ := eLpNorm_add_le one_le_two
  have hlim := (hl.add (ENNReal.Tendsto.const_mul (a := ‖t‖ₑ) (hl'.add_const (eLpNorm u' 2 μ))
    (Or.inr eNorm_ne_top))).add hl
  rw [zero_add, zero_add, add_zero] at hlim
  exact ge_of_tendsto' hlim hb

/-- The distance of a function in `H¹` from its mollification is at most the radius of the bump
function times the norm of the derivative. -/
theorem MemH1.eLpNorm_mollify_sub_le (h : MemH1 u u' μ) (β : ContDiffBump (0 : E)) :
    eLpNorm (β.mollify μ u - u) 2 μ ≤ ENNReal.ofReal β.rOut * eLpNorm u' 2 μ := by
  refine β.eLpNorm_convolution_sub_le one_le_two ENNReal.ofNat_ne_top h.memLp fun t ht =>
    (h.eLpNorm_translate_sub_le t).trans ?_
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.1 ht).le

end translation

/-! ### Rellich's theorem -/

section rellich

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The value of the mollification at a point, as a continuous linear map on `L²`. -/
private theorem exists_clm_mollify (β : ContDiffBump (0 : E)) : ∃ (A : E → Lp F 2 μ →L[𝕜] F)
    (C : ℝ), (∀ x u, A x u = β.mollify μ u x) ∧ ∀ x u, ‖A x u‖ ≤ C * ‖u‖ := by
  have := FiniteDimensional.completeSpace 𝕜 F
  have hβ : MemLp (fun t => (β.normed μ t : 𝕜)) 2 μ :=
    (RCLike.continuous_ofReal.comp β.continuous_normed).memLp_of_hasCompactSupport
      (β.hasCompactSupport_normed.comp_left RCLike.ofReal_zero)
  have hmp (x : E) : MeasurePreserving (fun t : E => x - t) μ μ :=
    Measure.measurePreserving_sub_left μ x
  have hβx (x : E) : MemLp (fun t => (β.normed μ (x - t) : 𝕜)) 2 μ :=
    hβ.comp_measurePreserving (hmp x)
  refine ⟨fun x => (ContinuousLinearMap.lsmul 𝕜 𝕜).lpPairing μ 2 2 ((hβx x).toLp _),
    ‖(ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] F →L[𝕜] F)‖ *
      (eLpNorm (fun t => (β.normed μ t : 𝕜)) 2 μ).toReal, fun x u => ?_, fun x u => ?_⟩
  · rw [ContinuousLinearMap.lpPairing_eq_integral, ContDiffBump.mollify_apply']
    refine integral_congr_ae ?_
    filter_upwards [(hβx x).coeFn_toLp] with t ht
    rw [ht, ContinuousLinearMap.lsmul_apply, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
  · refine (ContinuousLinearMap.norm_lpPairing_apply_apply_le _ _ _).trans_eq ?_
    rw [Lp.norm_toLp]
    congr 3
    exact eLpNorm_comp_measurePreserving hβ.aestronglyMeasurable (hmp x)

/-- Rellich's theorem for sequences in `H¹` with a common bound of the derivatives. -/
private theorem tendsto_eLpNorm_restrict_of_memH1 {v : ℕ → Lp F 2 μ} {v₀ : Lp F 2 μ}
    {v' : ℕ → E → E →L[ℝ] F} (hv : ∀ k, MemH1 (v k) (v' k) μ) {C : ℝ≥0}
    (hC : ∀ k, eLpNorm (v' k) 2 μ ≤ C)
    (hw : ∀ y, Tendsto (fun k => ⟪y, v k⟫_𝕜) atTop (𝓝 ⟪y, v₀⟫_𝕜)) {K : Set E}
    (hK : IsCompact K) :
    Tendsto (fun k => eLpNorm (v k - v₀ : E → F) 2 (μ.restrict K)) atTop (𝓝 0) := by
  have := FiniteDimensional.completeSpace 𝕜 F
  have hfin : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  -- the choice of the bump function
  obtain ⟨β, -, -, hβ⟩ := ContDiffBump.exists_seq (V := E) one_pos
  have h1 : Tendsto (fun j => ENNReal.ofReal (β j).rOut * C) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hβ)
      (Or.inr (ENNReal.coe_ne_top (r := C)))
  have h2 := ContDiffBump.tendsto_eLpNorm_mollify_sub (μ := μ) hβ one_le_two ENNReal.ofNat_ne_top
    (Lp.memLp v₀)
  obtain ⟨j, hj1, hj2⟩ := ((h1.eventually (ge_mem_nhds hε3)).and
    (h2.eventually (ge_mem_nhds hε3))).exists
  -- convergence of the mollifications
  obtain ⟨A, D, hA, hAD⟩ := exists_clm_mollify (𝕜 := 𝕜) (F := F) (μ := μ) (β j)
  obtain ⟨M, hM⟩ := exists_norm_le_of_weaklyTendsto hw
  have hcont (w : Lp F 2 μ) : Continuous ((β j).mollify μ w) :=
    ((β j).contDiff_mollify ((Lp.memLp w).locallyIntegrable one_le_two)).continuous
  have h3 : Tendsto (fun k => eLpNorm ((β j).mollify μ (v k) - (β j).mollify μ v₀) 2
      (μ.restrict K)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_dominated two_ne_zero ENNReal.ofNat_ne_top
      (b := fun _ => |D| * M) (fun k => (hcont _).aestronglyMeasurable) (memLp_const _)
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [← hA]
      refine (hAD x _).trans (mul_le_mul (le_abs_self D) (hM k) (norm_nonneg _) (abs_nonneg _))
    · have hc : IsCompactOperator (A x) := by
        have : ProperSpace F := FiniteDimensional.proper 𝕜 F
        exact isCompactOperator_of_locallyCompactSpace_dom (A x)
      simpa only [hA] using hc.tendsto_of_weaklyTendsto hw
  filter_upwards [h3.eventually (ge_mem_nhds hε3)] with k hk
  have h4 : (v k - v₀ : E → F) = -((β j).mollify μ (v k) - (v k : E → F)) +
      ((β j).mollify μ (v k) - (β j).mollify μ v₀) + ((β j).mollify μ v₀ - (v₀ : E → F)) := by
    abel
  rw [h4]
  calc _ ≤ eLpNorm ((β j).mollify μ (v k) - (v k : E → F)) 2 μ + ε / 3 + ε / 3 := by
        refine (eLpNorm_add_le one_le_two).trans (add_le_add ((eLpNorm_add_le
          one_le_two).trans (add_le_add ?_ hk))
          ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hj2))
        rw [eLpNorm_neg]
        exact eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        refine ((hv k).eLpNorm_mollify_sub_le (β j)).trans (le_trans ?_ hj1)
        gcongr
        exact hC k
    _ = ε := ENNReal.add_thirds ε

variable {U : Set E} {u : ℕ → Lp F 2 μ} {u₀ : Lp F 2 μ} {u' : ℕ → E → E →L[ℝ] F}

/-- **Rellich's theorem**: let `u k` converge weakly to `u₀` in `L²(E; F)`, `F` finite-dimensional.
If on the open set `U` the functions `u k` have weak derivatives whose `L²` norms on every compact
subset of `U` are bounded, then `u k → u₀` in `L²` on every compact subset of `U`. -/
theorem tendsto_eLpNorm_restrict_of_weaklyTendsto (hU : IsOpen U)
    (hu : ∀ k, HasWeakFDeriv U (u k) (u' k) μ)
    (hb : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ k, eLpNorm (u' k) 2 (μ.restrict K) ≤ C)
    (hw : ∀ y, Tendsto (fun k => ⟪y, u k⟫_𝕜) atTop (𝓝 ⟪y, u₀⟫_𝕜)) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    Tendsto (fun k => eLpNorm (u k - u₀ : E → F) 2 (μ.restrict K)) atTop (𝓝 0) := by
  have := FiniteDimensional.completeSpace 𝕜 F
  obtain ⟨χ, hχ, hχK, hχ1⟩ := exists_isTestFunction_eq_one hK hU hKU
  set L := tsupport χ
  have hL : IsCompact L := hχ.hasCompactSupport.isCompact
  have hχb (x : E) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχ1 x).1]
    exact (hχ1 x).2
  obtain ⟨B, hB⟩ := (hχ.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχ.hasCompactSupport.fderiv ℝ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨C, hC⟩ := hb L hχ.tsupport_subset hL
  obtain ⟨M, hM⟩ := exists_norm_le_of_weaklyTendsto hw
  -- multiplication by the cut-off function
  obtain ⟨A, hAe⟩ : ∃ A : Lp F 2 μ →L[𝕜] Lp F 2 μ, ∀ w, A w =ᵐ[μ] fun x => χ x • w x := by
    have hA : MemLp (fun x => χ x • ContinuousLinearMap.id 𝕜 F) ∞ μ := by
      refine memLp_top_of_bound (hχ.contDiff.continuous.smul
        continuous_const).aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχb x)).trans ContinuousLinearMap.norm_id_le
    exact ⟨multLp _ hA, fun w => coeFn_multLp hA w⟩
  have hm' (k : ℕ) : AEStronglyMeasurable (u' k) (μ.restrict L) :=
    ((hu k).locallyIntegrableOn_deriv.integrableOn_compact_subset
      hχ.tsupport_subset hL).aestronglyMeasurable
  -- the derivatives of the products
  have hD1m (k : ℕ) : AEStronglyMeasurable (fun x => (fderiv ℝ χ x).smulRight (u k x)) μ :=
    (StrongDual.smulRightL ℝ E F).aestronglyMeasurable_comp₂
      (hχ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hD1 (k : ℕ) : eLpNorm (fun x => (fderiv ℝ χ x).smulRight (u k x)) 2 μ ≤
      ENNReal.ofReal B * ENNReal.ofReal M := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := u k) (c := B) (hD1m k)
      (Eventually.of_forall fun x => ?_) 2).trans ?_
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
    · rw [← Lp.eNorm_def, ← ofReal_norm]
      gcongr
      exact hM k
  have hzero (k : ℕ) (x : E) (hx : x ∉ L) : χ x • u' k x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hD2 (k : ℕ) : eLpNorm (fun x => χ x • u' k x) 2 μ ≤ C := by
    rw [← eLpNorm_restrict_eq_of_support_subset (s := L)
      (HasWeakExtDeriv.integrable_smul (hu k).locallyIntegrableOn_deriv hχ).aestronglyMeasurable
      (fun x hx => by_contra fun h => hx (hzero k x h))]
    refine (eLpNorm_mono_ae (hχ.contDiff.continuous.aestronglyMeasurable.smul (hm' k))
      (Eventually.of_forall fun x => ?_)).trans (hC k)
    change ‖χ x • u' k x‖ ≤ _
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχb x)
  have hD (k : ℕ) : eLpNorm (fun x => (fderiv ℝ χ x).smulRight (u k x) + χ x • u' k x) 2 μ ≤
      (B.toNNReal * M.toNNReal + C : ℝ≥0) := by
    push_cast
    exact (eLpNorm_add_le one_le_two).trans (add_le_add (hD1 k) (hD2 k))
  have hH (k : ℕ) : MemH1 (A (u k))
      (fun x => (fderiv ℝ χ x).smulRight (u k x) + χ x • u' k x) μ :=
    ⟨((hu k).testFunction_smul hχ).congr_ae ((hAe (u k)).mono fun x hx _ => hx.symm)
      (Eventually.of_forall fun x _ => rfl), Lp.memLp _,
      (memLp_iff_eLpNorm_of_pos two_pos).2 ((hD k).trans_lt ENNReal.coe_lt_top)⟩
  have hlim := tendsto_eLpNorm_restrict_of_memH1 hH hD (A.weaklyTendsto hw) hK
  refine hlim.congr fun k => eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (hAe (u k)), ae_restrict_of_ae (hAe u₀),
    ae_restrict_mem hK.measurableSet] with x h1 h2 hx
  simp only [Pi.sub_apply, h1, h2, hχK x hx, one_smul]

/-- **Compactness**: a bounded sequence in `L²(E; F)`, `F` finite-dimensional, whose weak
derivatives on `U` are bounded in `L²` on compact subsets of `U`, has a subsequence which converges
weakly in `L²(E; F)`, and in `L²` on every compact subset of `U`. -/
theorem exists_subseq_tendsto_eLpNorm_restrict (hU : IsOpen U)
    (hu : ∀ k, HasWeakFDeriv U (u k) (u' k) μ)
    (hb : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ k, eLpNorm (u' k) 2 (μ.restrict K) ≤ C) {M : ℝ}
    (hM : ∀ k, ‖u k‖ ≤ M) :
    ∃ (u₀ : Lp F 2 μ) (n : ℕ → ℕ), StrictMono n ∧ ‖u₀‖ ≤ M ∧
      (∀ y, Tendsto (fun k => ⟪y, u (n k)⟫_𝕜) atTop (𝓝 ⟪y, u₀⟫_𝕜)) ∧
      ∀ K ⊆ U, IsCompact K →
        Tendsto (fun k => eLpNorm (u (n k) - u₀ : E → F) 2 (μ.restrict K)) atTop (𝓝 0) := by
  have := FiniteDimensional.completeSpace 𝕜 F
  obtain ⟨u₀, n, hn, h0, hw⟩ := exists_subseq_weaklyTendsto (𝕜 := 𝕜) hM
  exact ⟨u₀, n, hn, h0, hw, fun K hKU hK => tendsto_eLpNorm_restrict_of_weaklyTendsto hU
    (fun k => hu (n k)) (fun K hKU hK => (hb K hKU hK).imp fun C hC k => hC (n k)) hw hK hKU⟩

end rellich

/-! ### No loss of mass at infinity -/

section tight

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The mass of a fixed function in `L^p` outside large balls tends to zero. -/
theorem MeasureTheory.MemLp.tendsto_eLpNorm_compl_closedBall {F : Type*} [NormedAddCommGroup F]
    {f : E → F} {p : ℝ≥0∞} (hf : MemLp f p μ) (hp : p ≠ 0) (hp' : p ≠ ∞) :
    Tendsto (fun k : ℕ => eLpNorm f p (μ.restrict (closedBall 0 k)ᶜ)) atTop (𝓝 0) := by
  have hm (k : ℕ) : MeasurableSet (closedBall (0 : E) k)ᶜ := measurableSet_closedBall.compl
  have h1 := tendsto_eLpNorm_sub_of_dominated (ν := μ) hp hp' (g := fun _ => (0 : F))
    (f := fun k : ℕ => (closedBall (0 : E) k)ᶜ.indicator f) (b := fun x => ‖f x‖)
    (fun k => hf.aestronglyMeasurable.indicator (hm k)) hf.norm
    (fun k => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
    (Eventually.of_forall fun x => ?_)
  · refine h1.congr fun k => ?_
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (hm k).nullMeasurableSet]
    congr 1
    funext x
    simp
  · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have h2 : x ∈ closedBall (0 : E) k := by
      rw [mem_closedBall_zero_iff]
      exact hN.trans (by exact_mod_cast hk)
    exact (indicator_of_notMem (not_not.2 h2) f).symm

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- If the functions `u k` converge to `u₀` in `L²` on every ball, and have uniformly small mass
outside large balls, then they converge in `L²(E; F)`. -/
theorem tendsto_of_tendsto_restrict_of_tight {F : Type*} [NormedAddCommGroup F] {ι : Type*}
    {l : Filter ι} {u : ι → Lp F 2 μ} {u₀ : Lp F 2 μ}
    (h : ∀ R : ℝ, Tendsto (fun k => eLpNorm (u k - u₀ : E → F) 2 (μ.restrict (closedBall 0 R))) l
      (𝓝 0))
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ k in l,
      eLpNorm (u k) 2 (μ.restrict (closedBall 0 R)ᶜ) ≤ ε) : Tendsto u l (𝓝 u₀) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm', ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨R, hR⟩ := ht _ hε3
  obtain ⟨N, hN, hRN⟩ := (((Lp.memLp u₀).tendsto_eLpNorm_compl_closedBall two_ne_zero
    ENNReal.ofNat_ne_top).eventually (ge_mem_nhds hε3)).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop R) |>.exists
  have hsub : (closedBall (0 : E) N)ᶜ ⊆ (closedBall 0 R)ᶜ :=
    compl_subset_compl.2 (closedBall_subset_closedBall hRN)
  filter_upwards [hR, (h N).eventually (ge_mem_nhds hε3)] with k h1 h2
  have hm : MeasurableSet (closedBall (0 : E) N) := measurableSet_closedBall
  have hf : AEStronglyMeasurable (u k - u₀ : E → F) μ :=
    (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
  have h3 : (u k - u₀ : E → F) = (closedBall (0 : E) N).indicator (u k - u₀ : E → F) +
      (closedBall (0 : E) N)ᶜ.indicator (u k - u₀ : E → F) := (indicator_self_add_compl _ _).symm
  rw [h3, ← ENNReal.add_thirds ε, add_assoc]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · rwa [eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet]
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hm.compl.nullMeasurableSet]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add ((eLpNorm_mono_measure _
      (Measure.restrict_mono hsub le_rfl)).trans h1) hN)

/-- **Rellich's theorem on the whole space**: a weakly convergent sequence in `L²(E; F)` whose
derivatives are bounded in `L²` on every compact set, and whose mass outside large balls is
uniformly small, converges in `L²(E; F)`. -/
theorem tendsto_of_weaklyTendsto_of_tight {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]
    {u : ℕ → Lp F 2 μ} {u₀ : Lp F 2 μ} {u' : ℕ → E → E →L[ℝ] F}
    (hu : ∀ k, HasWeakFDeriv univ (u k) (u' k) μ)
    (hb : ∀ K, IsCompact K → ∃ C : ℝ≥0, ∀ k, eLpNorm (u' k) 2 (μ.restrict K) ≤ C)
    (hw : ∀ y, Tendsto (fun k => ⟪y, u k⟫_𝕜) atTop (𝓝 ⟪y, u₀⟫_𝕜))
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ k in atTop,
      eLpNorm (u k) 2 (μ.restrict (closedBall 0 R)ᶜ) ≤ ε) : Tendsto u atTop (𝓝 u₀) := by
  have := FiniteDimensional.proper_real E
  exact tendsto_of_tendsto_restrict_of_tight (fun R => tendsto_eLpNorm_restrict_of_weaklyTendsto
    isOpen_univ hu (fun K _ => hb K) hw (isCompact_closedBall 0 R) (subset_univ _)) ht

omit [μ.IsAddHaarMeasure] in
/-- A potential `W` which tends to infinity prevents the loss of mass at infinity: if
`∫ W |u|² ≤ C`, then the `L²` norm of `u` outside a ball, which depends only on `W`, `C` and `ε`, is
at most `ε`. In the integral only the positive part of `W` counts. -/
theorem exists_eLpNorm_compl_closedBall_le {W : E → ℝ} (hW : Tendsto W (cocompact E) atTop)
    (C : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ R : ℝ, ∀ {F : Type*} [NormedAddCommGroup F] {u : E → F},
      AEStronglyMeasurable u μ → ∫⁻ x, ENNReal.ofReal (W x) * ‖u x‖ₑ ^ 2 ∂μ ≤ C →
        eLpNorm u 2 (μ.restrict (closedBall 0 R)ᶜ) ≤ ε := by
  have := FiniteDimensional.proper_real E
  wlog hεt : ε ≠ ∞ generalizing ε
  · obtain rfl : ε = ∞ := not_not.1 hεt
    exact ⟨0, fun _ _ => le_top⟩
  have hδ : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  set Λ : ℝ := (C + 1) / ε.toReal ^ 2
  have hΛ : 0 < Λ := by positivity
  obtain ⟨K, hK, hKW⟩ := mem_cocompact.1 (hW.eventually_ge_atTop Λ)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨R, fun {F} _ {u} hu hC => ?_⟩
  set S : Set E := (closedBall 0 R)ᶜ
  have hS : MeasurableSet S := measurableSet_closedBall.compl
  have h1 : ENNReal.ofReal Λ * eLpNorm u 2 (μ.restrict S) ^ 2 ≤ C := by
    rw [eLpNorm_two_sq hu.restrict, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (setLIntegral_mono' hS fun x hx => ?_)
      ((setLIntegral_le_lintegral S _).trans hC)
    gcongr
    exact hKW fun h => hx (hR h)
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, ← ENNReal.ofReal_toReal hεt,
    ← ENNReal.ofReal_pow hδ.le]
  have h2 : ENNReal.ofReal Λ * ENNReal.ofReal (ε.toReal ^ 2) = C + 1 := by
    rw [← ENNReal.ofReal_mul hΛ.le, div_mul_cancel₀ _ (by positivity),
      ENNReal.ofReal_add C.coe_nonneg zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hΛ).ne' ENNReal.ofReal_ne_top, h2]
  exact h1.trans le_self_add

end tight

/-! ### Bounded gradients -/

section bounded

private theorem integrable_smul_aux {α F : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : α → ℝ} {g : α → F} (hψ : MemLp ψ 2 ν)
    (hg : MemLp g 2 ν) : Integrable (fun x => ψ x • g x) ν := by
  have h : MemLp (ψ • g) 1 ν := hψ.smul hg
  exact memLp_one_iff_integrable.1 h

/-- A limit in `L²` of functions with bounded gradients in `L²` belongs to `H¹`. -/
theorem MemH1.exists_of_eLpNorm_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {w : E → F} (hw : MemLp w 2 μ) {φ : ℕ → E → F} {φ' : ℕ → E → E →L[ℝ] F}
    (hφ : ∀ k, MemH1 (φ k) (φ' k) μ) (hlim : Tendsto (fun k => eLpNorm (φ k - w) 2 μ) atTop (𝓝 0))
    {M : ℝ≥0} (hM : ∀ k, eLpNorm (φ' k) 2 μ ≤ M) : ∃ w', MemH1 w w' μ := by
  -- the weak derivative in the direction `e`
  have key (e : E) : ∃ v : E → F, MemLp v 2 μ ∧ ∀ ψ : E → ℝ, IsTestFunction univ ψ →
      ∫ x, ψ x • v x ∂μ = -∫ x, fderiv ℝ ψ x e • w x ∂μ := by
    have he (k : ℕ) : MemLp (fun x => φ' k x e) 2 μ := (hφ k).memLp_deriv.clm_apply_const e
    have hb (k : ℕ) : ‖(he k).toLp _‖ ≤ ‖e‖ * M := by
      rw [Lp.norm_toLp]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_coe_nnreal]
      refine le_trans ?_ (mul_le_mul_right (hM k) (ENNReal.ofReal ‖e‖))
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := φ' k) (c := ‖e‖₊)
        (he k).aestronglyMeasurable (Eventually.of_forall fun x => ?_) 2).trans_eq ?_
      · rw [mul_comm]
        exact (φ' k x).le_opNNNorm e
      · rw [ENNReal.smul_def, smul_eq_mul, ofReal_norm]
        rfl
    obtain ⟨v, n, hn, -, hv⟩ := exists_subseq_weaklyTendsto (𝕜 := ℝ) hb
    refine ⟨v, Lp.memLp v, fun ψ hψ => ext_inner_left ℝ fun c => ?_⟩
    have hψc (c : F) : MemLp (fun x => ψ x • c) 2 μ :=
      (hψ.contDiff.continuous.smul continuous_const).memLp_of_hasCompactSupport
        hψ.hasCompactSupport.smul_right
    have hψ2 : MemLp ψ 2 μ :=
      hψ.contDiff.continuous.memLp_of_hasCompactSupport hψ.hasCompactSupport
    have hdψ : MemLp (fun x => fderiv ℝ ψ x e) 2 μ :=
      ((hψ.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const).memLp_of_hasCompactSupport (hψ.hasCompactSupport.fderiv_apply ℝ e)
    have h1 {g : E → F} (hg : MemLp g 2 μ) :
        ⟪(hψc c).toLp _, hg.toLp g⟫_ℝ = ⟪c, ∫ x, ψ x • g x ∂μ⟫_ℝ := by
      rw [L2.inner_def, ← integral_inner (integrable_smul_aux hψ2 hg)]
      refine integral_congr_ae ?_
      filter_upwards [(hψc c).coeFn_toLp, hg.coeFn_toLp] with x h1 h2
      rw [h1, h2, real_inner_smul_left, real_inner_smul_right]
    have h2 (k : ℕ) : ∫ x, ψ x • φ' k x e ∂μ = -∫ x, fderiv ℝ ψ x e • φ k x ∂μ :=
      (hasWeakFDeriv_iff_apply.1 (hφ k).hasWeakFDeriv).2.2.2 ψ hψ e
    have h3 := tendsto_integral_bilin_of_tendsto_eLpNorm_two (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun _ : ℕ => hdψ) hdψ (fun k => (hφ k).memLp) hw (by simp) hlim
    have h4 : Tendsto (fun k => ⟪c, -∫ x, fderiv ℝ ψ x e • φ (n k) x ∂μ⟫_ℝ) atTop
        (𝓝 ⟪c, -∫ x, fderiv ℝ ψ x e • w x ∂μ⟫_ℝ) :=
      tendsto_const_nhds.inner (h3.comp hn.tendsto_atTop).neg
    have h5 := hv ((hψc c).toLp _)
    simp only [h1, h2] at h5
    have h6 := h1 (Lp.memLp v)
    rw [Lp.toLp_coeFn] at h6
    rw [h6] at h5
    exact tendsto_nhds_unique h5 h4
  choose v hv hψv using key
  let b := Module.finBasis ℝ E
  let T (i) : F →L[ℝ] E →L[ℝ] F :=
    StrongDual.smulRightL ℝ E F (LinearMap.toContinuousLinearMap (b.coord i))
  have hT : MemLp (fun x => ∑ i, T i (v (b i) x)) 2 μ :=
    memLp_finsetSum _ fun i _ => (T i).comp_memLp' (hv (b i))
  refine ⟨fun x => ∑ i, T i (v (b i) x), hasWeakFDeriv_iff_apply.2 ⟨isOpen_univ,
    (hw.locallyIntegrable one_le_two).locallyIntegrableOn _,
    (hT.locallyIntegrable one_le_two).locallyIntegrableOn _, fun ψ hψ e => ?_⟩, hw, hT⟩
  have hψ2 : MemLp ψ 2 μ := hψ.contDiff.continuous.memLp_of_hasCompactSupport hψ.hasCompactSupport
  have hdψ (e : E) : MemLp (fun x => fderiv ℝ ψ x e) 2 μ :=
    ((hψ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport (hψ.hasCompactSupport.fderiv_apply ℝ e)
  have h1 (x : E) : ψ x • (∑ i, T i (v (b i) x)) e = ∑ i, b.repr e i • (ψ x • v (b i) x) := by
    rw [sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have h2 (x : E) : fderiv ℝ ψ x e • w x = ∑ i, b.repr e i • (fderiv ℝ ψ x (b i) • w x) := by
    conv_lhs => rw [← b.sum_repr e]
    rw [map_sum, Finset.sum_smul]
    simp only [map_smul, smul_assoc]
  simp only [h1, h2]
  have i1 (i) : Integrable (fun x => b.repr e i • (ψ x • v (b i) x)) μ :=
    (integrable_smul_aux hψ2 (hv (b i))).smul _
  have i2 (i) : Integrable (fun x => b.repr e i • (fderiv ℝ ψ x (b i) • w x)) μ :=
    (integrable_smul_aux (hdψ (b i)) hw).smul _
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul, integral_smul, hψv _ ψ hψ, smul_neg]

end bounded
