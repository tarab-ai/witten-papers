/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.KernelL2
import Geomlib.Hodge.VariableSymbol
import Geomlib.Operators.LineOperator
import Geomlib.Sobolev.Iterated
import Geomlib.Sobolev.Rellich

/-!
# Regularity of weak solutions of elliptic systems of first order

Let `P` be a linear differential operator of first order with variable coefficients, elliptic on an
open set `Ω`. We prove that a weak solution `u ∈ L²_loc` of `P u = f` has one derivative more than
`f`, and that it is smooth if `f` and the coefficients are.

The first step is K. O. Friedrichs' method: for the mollifications `w_β` of a localised solution `w`
the commutator `P w_β - (P w)_β` is bounded in `L²`, uniformly in the radius of the bump function
`β`, because the factor `x - y` from the difference `aᵢ(x) - aᵢ(y)` of the coefficients compensates
the derivative of `β`. The estimate `‖∇φ‖ ≤ C (‖P φ‖ + ‖φ‖)` then bounds the gradients of the
mollifications, and a weak limit of them is the weak derivative of `w`. The next steps are an
induction, in which the derivatives of `u` solve equations of the same form, and Sobolev's embedding
theorem.

## Main statements

* `VariableFirstOrder.IsWeakSolution.memHkLoc_one`: the first derivatives; the symbol has to be of
  class `C¹` only.
* `VariableFirstOrder.IsWeakSolution.memHkLoc_succ`: `f ∈ H^k_loc` implies `u ∈ H^{k+1}_loc`.
* `VariableFirstOrder.IsWeakSolution.exists_contDiffOn`: **regularity**: if `f` is smooth, then `u`
  is almost everywhere equal to a smooth function.
* `FirstOrder.IsElliptic.exists_contDiff_of_mem_graph`: the same for the closed operator in `L²` of
  an elliptic operator with constant symbol.

## Examples

* `VariableFirstOrder.shear a`: the operator `∂u/∂x + i a(x) ∂u/∂y` on the plane, `a > 0`. All weak
  solutions of the homogeneous equation are smooth, and there are solutions which are not constant.
* `VariableFirstOrder.partialRe`: the operator `∂/∂x` on the plane is not elliptic, and `|y|` is a
  weak solution of `∂u/∂x = 0` which is not smooth.

## References

* K. O. Friedrichs, *The identity of weak and strong extensions of differential operators*,
  Trans. Amer. Math. Soc. 55 (1944), 132-151.
-/

open MeasureTheory Set Filter Metric Module
open scoped Topology ENNReal NNReal InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace VariableFirstOrder

variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {P Q : VariableFirstOrder E F F'}
  {w : E → F} {g : E → F'}

/-! ### The commutator with mollifications -/

/-- The equation for the mollification `w_β` of a weak solution of `Q w = g` on the whole space:
`Q w_β - g_β` is a commutator of order zero. -/
private theorem apply_mollify [CompleteSpace F] [CompleteSpace F'] (h : Q.IsWeakSolution univ w g μ)
    (hS : ContDiff ℝ 1 Q.symbol) (hb : Continuous Q.potential) (β : ContDiffBump (0 : E)) (x : E) :
    Q.apply (β.mollify μ w) x = β.mollify μ g x +
      ∫ y, (Q.symbol x - Q.symbol y) ((fderiv ℝ (β.normed μ) (x - y)).smulRight (w y)) ∂μ +
      Q.potential x (β.mollify μ w x) -
      β.mollify μ (fun y => Q.potential y (w y) - Q.divSymbol y (w y)) x := by
  have hw : LocallyIntegrable w μ := locallyIntegrableOn_univ.1 h.locallyIntegrableOn
  have hη : ContDiff ℝ ∞ (β.normed μ) := β.contDiff_normed
  have hη' : Continuous fun y => fderiv ℝ (β.normed μ) (x - y) :=
    (hη.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)
  have hηc : HasCompactSupport fun y => fderiv ℝ (β.normed μ) (x - y) :=
    (β.hasCompactSupport_normed.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)
  have hφ : IsTestFunction univ fun y => β.normed μ (x - y) :=
    ⟨hη.comp (contDiff_const.sub contDiff_id),
      β.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x), subset_univ _⟩
  have hdS : Continuous Q.divSymbol := by
    rw [← continuousOn_univ]
    exact Q.continuousOn_divSymbol isOpen_univ hS.contDiffOn
  -- integrability
  have i1 : Integrable (fun y => (fderiv ℝ (β.normed μ) (x - y)).smulRight (w y)) μ :=
    h.locallyIntegrableOn.integrable_bilin (StrongDual.smulRightL ℝ E F) hη' hηc (subset_univ _)
  have i2 : Integrable (fun y => Q.symbol y ((fderiv ℝ (β.normed μ) (x - y)).smulRight (w y)))
      μ := by
    have h1 : Continuous fun y => Q.symbol y ∘L
        StrongDual.smulRightL ℝ E F (fderiv ℝ (β.normed μ) (x - y)) :=
      hS.continuous.clm_comp ((StrongDual.smulRightL ℝ E F).continuous.comp hη')
    refine h.locallyIntegrableOn.integrable_bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] F')) h1
      (hηc.mono fun y hy h0 => hy ?_) (subset_univ _)
    simp only [h0, map_zero, ContinuousLinearMap.comp_zero]
  have i3 : Integrable (fun y => β.normed μ (x - y) • (Q.potential y (w y) - Q.divSymbol y (w y)))
      μ :=
    h.locallyIntegrableOn.integrable_bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] F'))
      (hφ.contDiff.continuous.smul (hb.sub hdS)) hφ.hasCompactSupport.smul_right (subset_univ _)
  -- the derivative of the mollification
  have h1 : fderiv ℝ (β.mollify μ w) x =
      ∫ y, (fderiv ℝ (β.normed μ) (x - y)).smulRight (w y) ∂μ := by
    ext v
    rw [β.fderiv_mollify_apply hw, ContinuousLinearMap.integral_apply i1]
    rfl
  -- the weak equation with the test function `y ↦ η (x - y)`
  have h2 := h.integral_smul_eq _ hφ
  have h3 (y : E) : Q.symbolAt y (fderiv ℝ (fun y => β.normed μ (x - y)) y) (w y) =
      -Q.symbol y ((fderiv ℝ (β.normed μ) (x - y)).smulRight (w y)) := by
    rw [fderiv_comp_const_sub (hη.differentiable (by simp)), symbolAt_apply, ← map_neg]
    congr 1
    ext v
    simp
  simp only [h3, sub_neg_eq_add] at h2
  rw [integral_add i3 i2, ← β.mollify_apply', ← β.mollify_apply'] at h2
  simp only [sub_apply]
  rw [integral_sub ((Q.symbol x).integrable_comp i1) i2, (Q.symbol x).integral_comp_comm i1, ← h1,
    apply_apply, h2]
  abel

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private theorem eLpNorm_field_apply_le {A : E → F →L[ℝ] F'}
    (hA : AEStronglyMeasurable (fun x => A x (w x)) μ) {M : ℝ≥0} (hM : ∀ x, ‖A x‖₊ ≤ M) :
    eLpNorm (fun x => A x (w x)) 2 μ ≤ M * eLpNorm w 2 μ :=
  (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hA (Eventually.of_forall fun x =>
    ((A x).le_opNNNorm _).trans (by gcongr; exact hM x)) 2).trans_eq
      (by rw [ENNReal.smul_def, smul_eq_mul])

/-- **Friedrichs' lemma**, in the form of a bound: if `w ∈ L²` is a weak solution of `Q w = g` on
the whole space with `g ∈ L²`, and if the coefficients of `Q` have compact support, then `Q w_β` is
bounded in `L²` for all mollifications `w_β` of `w` with bump functions of the same shape. -/
private theorem exists_eLpNorm_apply_mollify_le [CompleteSpace F] [CompleteSpace F']
    (h : Q.IsWeakSolution univ w g μ) (hS : ContDiff ℝ 1 Q.symbol)
    (hSc : HasCompactSupport Q.symbol) (hb : Continuous Q.potential)
    (hbc : HasCompactSupport Q.potential) (hw : MemLp w 2 μ) (hg : MemLp g 2 μ) :
    ∃ C : ℝ≥0, ∀ β : ContDiffBump (0 : E), β.rOut = 2 * β.rIn →
      eLpNorm (Q.apply (β.mollify μ w)) 2 μ ≤ C := by
  have hdS : Continuous Q.divSymbol := by
    rw [← continuousOn_univ]
    exact Q.continuousOn_divSymbol isOpen_univ hS.contDiffOn
  have hdSc : HasCompactSupport Q.divSymbol :=
    (hSc.fderiv ℝ).mono fun x hx h0 => hx (Q.divSymbol_eq_zero h0)
  obtain ⟨Λ, hΛ⟩ := hS.lipschitzWith_of_hasCompactSupport hSc one_ne_zero
  obtain ⟨M, hM⟩ := ContDiffBump.exists_lintegral_mul_fderiv_normed_le (E := E) μ
  obtain ⟨B, hB⟩ := hbc.exists_bound_of_continuous hb
  obtain ⟨B', hB'⟩ := (hbc.sub hdSc).exists_bound_of_continuous (hb.sub hdS)
  have hw' : LocallyIntegrable w μ := hw.locallyIntegrable one_le_two
  have hg' : LocallyIntegrable g μ := hg.locallyIntegrable one_le_two
  set k : E → F' := fun y => Q.potential y (w y) - Q.divSymbol y (w y) with hk
  have hk2 : MemLp k 2 μ := by
    refine hw.of_le_mul (c := B') ?_ (Eventually.of_forall fun x => ?_)
    · exact ContinuousLinearMap.aestronglyMeasurable_comp₂ (ContinuousLinearMap.id ℝ (F →L[ℝ] F'))
        ((hb.sub hdS).stronglyMeasurable_of_hasCompactSupport
          (hbc.sub hdSc)).aestronglyMeasurable
        hw.aestronglyMeasurable
    · exact ((Q.potential x - Q.divSymbol x).le_opNorm _).trans (by gcongr; exact hB' x)
  -- the bound
  let N : ℝ≥0∞ := eLpNorm g 2 μ + (Λ * M * eLpNorm w 2 μ + B.toNNReal * eLpNorm w 2 μ) +
    eLpNorm k 2 μ
  have hN : N ≠ ⊤ := by
    simp only [N]
    finiteness [hw.eLpNorm_ne_top, hg.eLpNorm_ne_top, hk2.eLpNorm_ne_top]
  refine ⟨N.toNNReal, fun β hβ => ?_⟩
  rw [ENNReal.coe_toNNReal hN]
  have h1 := apply_mollify h hS hb β
  set c : E → F' := fun x => ∫ y, (Q.symbol x - Q.symbol y)
    ((fderiv ℝ (β.normed μ) (x - y)).smulRight (w y)) ∂μ with hc
  have hwβ : ContDiff ℝ ∞ (β.mollify μ w) := β.contDiff_mollify hw'
  have hQ : Continuous (Q.apply (β.mollify μ w)) :=
    (hS.continuous.clm_apply (hwβ.continuous_fderiv (by simp))).add
      (hb.clm_apply hwβ.continuous)
  have hcm : Continuous c := by
    have h2 : c = fun x => Q.apply (β.mollify μ w) x - β.mollify μ g x -
        Q.potential x (β.mollify μ w x) + β.mollify μ k x := by
      funext x
      rw [h1]
      abel
    rw [h2]
    exact ((hQ.sub (β.contDiff_mollify hg').continuous).sub (hb.clm_apply hwβ.continuous)).add
      (β.contDiff_mollify (hk2.locallyIntegrable one_le_two)).continuous
  -- the commutator with the symbol
  have h2 : eLpNorm c 2 μ ≤ Λ * M * eLpNorm w 2 μ := by
    have h3 (x : E) : ‖c x‖ₑ ≤
        ∫⁻ t, Λ * (‖t‖ₑ * ‖fderiv ℝ (β.normed μ) t‖ₑ) * ‖w (x - t)‖ₑ ∂μ := by
      rw [← lintegral_sub_left_eq_self _ x]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
      rw [sub_sub_cancel, mul_assoc, mul_assoc, ← mul_assoc]
      refine ((Q.symbol x - Q.symbol y).le_opENorm _).trans (mul_le_mul' ?_ ?_)
      · rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub]
        exact hΛ x y
      · rw [← ofReal_norm, ContinuousLinearMap.norm_smulRight_apply,
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    refine (eLpNorm_two_le_of_eNorm_le_lintegral ?_ hw.aestronglyMeasurable
      hcm.aestronglyMeasurable h3).trans ?_
    · exact (measurable_id.eNorm.mul ((β.contDiff_normed (n := 1)).continuous_fderiv
        one_ne_zero).measurable.eNorm).const_mul _
    · gcongr
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      gcongr
      exact hM β hβ
  have h3 : eLpNorm (fun x => Q.potential x (β.mollify μ w x)) 2 μ ≤
      B.toNNReal * eLpNorm w 2 μ := by
    refine le_trans ?_ (mul_le_mul_right (β.eLpNorm_mollify_le one_le_two ENNReal.ofNat_ne_top w) _)
    exact eLpNorm_field_apply_le (hb.clm_apply hwβ.continuous).aestronglyMeasurable fun x =>
      NNReal.le_toNNReal_of_coe_le (hB x)
  have h4 : Q.apply (β.mollify μ w) = β.mollify μ g + (c + fun x =>
      Q.potential x (β.mollify μ w x)) - β.mollify μ k := by
    funext x
    rw [h1]
    change _ = β.mollify μ g x + (c x + _) - β.mollify μ k x
    rw [← add_assoc]
  rw [h4]
  refine (eLpNorm_sub_le one_le_two).trans (add_le_add ((eLpNorm_add_le one_le_two).trans
    (add_le_add ?_ ((eLpNorm_add_le one_le_two).trans (add_le_add h2 h3)))) ?_)
  · exact β.eLpNorm_mollify_le one_le_two ENNReal.ofNat_ne_top g
  · exact β.eLpNorm_mollify_le one_le_two ENNReal.ofNat_ne_top k

/-! ### First derivatives -/

namespace IsWeakSolution

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {P : VariableFirstOrder E F F'}
  {Ω : Set E} {u : E → F} {f : E → F'}

/-- **First derivatives.** Let `P` be elliptic on `Ω`, with a symbol of class `C¹` and a continuous
potential. Then every weak solution `u ∈ L²_loc` of `P u = f` with `f ∈ L²_loc` has weak derivatives
in `L²_loc`. -/
theorem memHkLoc_one (h : P.IsWeakSolution Ω u f μ) (hS : ContDiffOn ℝ 1 P.symbol Ω)
    (hb : ContinuousOn P.potential Ω) (hP : P.IsEllipticOn Ω μ) (hu : LocMemLpOn u 2 μ Ω)
    (hf : LocMemLpOn f 2 μ Ω) : MemHkLoc μ Ω 1 u := by
  have := FiniteDimensional.proper_real E
  have hΩ := h.isOpen
  refine MemHkLoc.of_locally hΩ fun x₀ hx₀ => ?_
  obtain ⟨U, hU, hxU, C, hC⟩ := hP x₀ hx₀
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hU.inter hΩ).mem_nhds ⟨hxU, hx₀⟩)
  -- the cut-off functions
  obtain ⟨χ, hχ, hχ1, -⟩ := exists_isTestFunction_eq_one (isCompact_closedBall x₀ (r / 4))
    (isOpen_ball (x := x₀) (ε := r / 2)) (closedBall_subset_ball (by linarith))
  obtain ⟨χ₂, hχ₂, hχ₂1, -⟩ := exists_isTestFunction_eq_one (isCompact_closedBall x₀ r)
    (hU.inter hΩ) hrU
  have hχ₂Ω : IsTestFunction Ω χ₂ :=
    ⟨hχ₂.contDiff, hχ₂.hasCompactSupport, hχ₂.tsupport_subset.trans inter_subset_right⟩
  have hbr : ball x₀ (r / 2) ⊆ ball x₀ r := ball_subset_ball (by linarith)
  have hχΩ : IsTestFunction Ω χ := ⟨hχ.contDiff, hχ.hasCompactSupport,
    (hχ.tsupport_subset.trans (hbr.trans ball_subset_closedBall)).trans
      (hrU.trans inter_subset_right)⟩
  let Q : VariableFirstOrder E F F' :=
    ⟨fun x => χ₂ x • P.symbol x, fun x => χ₂ x • P.potential x⟩
  have hQS : EqOn Q.symbol P.symbol (ball x₀ r) := fun x hx => by
    change χ₂ x • P.symbol x = _
    rw [hχ₂1 x (ball_subset_closedBall hx), one_smul]
  have hQb : EqOn Q.potential P.potential (ball x₀ r) := fun x hx => by
    change χ₂ x • P.potential x = _
    rw [hχ₂1 x (ball_subset_closedBall hx), one_smul]
  have hQ := h.testFunction_smul hS hb hχΩ isOpen_ball (hχ.tsupport_subset.trans hbr) hQS hQb
  set w : E → F := fun x => χ x • u x with hw
  set g : E → F' := fun x => χ x • f x + P.symbolAt x (fderiv ℝ χ x) (u x) with hg
  have hw2 : MemLp w 2 μ := by
    refine (hu.clm_apply (M := fun x => χ x • ContinuousLinearMap.id ℝ F)
      (hχ.contDiff.continuous.smul continuous_const).continuousOn).memLp hχ.hasCompactSupport
      hχΩ.tsupport_subset fun x hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hg2 : MemLp g 2 μ := by
    refine ((hf.clm_apply (M := fun x => χ x • ContinuousLinearMap.id ℝ F')
      (hχ.contDiff.continuous.smul continuous_const).continuousOn).add
      (hu.clm_apply (P.continuousOn_symbolAt hS.continuousOn
        (hχ.contDiff.continuous_fderiv (by simp)).continuousOn))).memLp hχ.hasCompactSupport
      hχΩ.tsupport_subset fun x hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_apply_mollify_le hQ (hχ₂Ω.contDiff_smul hΩ (n := 1) hS)
    hχ₂.hasCompactSupport.smul_right (contDiff_zero.1 (hχ₂Ω.contDiff_smul hΩ (n := 0)
      (contDiffOn_zero.2 hb))) hχ₂.hasCompactSupport.smul_right hw2 hg2
  -- the mollifications
  have hpos (k : ℕ) : 0 < r / 8 / (k + 1) := by positivity
  let β (k : ℕ) : ContDiffBump (0 : E) := ⟨r / 8 / (k + 1), 2 * (r / 8 / (k + 1)), hpos k,
    by linarith [hpos k]⟩
  have hβ1 (k : ℕ) : (β k).rOut ≤ r / 4 := by
    have : r / 8 / (k + 1) ≤ r / 8 := div_le_self (by positivity) (by simp)
    change 2 * (r / 8 / (k + 1)) ≤ r / 4
    linarith
  have hβ : Tendsto (fun k => (β k).rOut) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_div_atTop_nhds_zero_nat (r / 8)).comp
      (tendsto_add_atTop_nat 1)).const_mul 2
    rw [mul_zero] at h1
    refine h1.congr fun k => ?_
    simp [β]
  let φ (k : ℕ) : E → F := (β k).mollify μ w
  have hφ (k : ℕ) : ContDiff ℝ ∞ (φ k) :=
    (β k).contDiff_mollify (hw2.locallyIntegrable one_le_two)
  have hwt : tsupport w ⊆ ball x₀ (r / 2) :=
    (tsupport_smul_subset_left χ u).trans hχ.tsupport_subset
  have hφt (k : ℕ) : tsupport (φ k) ⊆ ball x₀ r := by
    refine ((β k).tsupport_mollify_subset w).trans ((cthickening_mono (hβ1 k) _).trans
      ((cthickening_subset_of_subset _ hwt).trans ?_))
    rw [cthickening_ball (by positivity) (by positivity)]
    exact closedBall_subset_ball (by linarith)
  have hφc (k : ℕ) : HasCompactSupport (φ k) :=
    (isCompact_closedBall x₀ r).of_isClosed_subset (isClosed_tsupport _)
      ((hφt k).trans ball_subset_closedBall)
  have hPQ (k : ℕ) : P.apply (φ k) = Q.apply (φ k) := by
    funext x
    rw [apply_apply, apply_apply]
    by_cases hx : x ∈ ball x₀ r
    · rw [hQS hx, hQb hx]
    · have hx' : x ∉ tsupport (φ k) := fun h1 => hx (hφt k h1)
      simp [image_eq_zero_of_notMem_tsupport hx', fderiv_of_notMem_tsupport ℝ hx']
  have hgrad (k : ℕ) : eLpNorm (fderiv ℝ (φ k)) 2 μ ≤
      ((C * (C₁ + (eLpNorm w 2 μ).toNNReal) : ℝ≥0) : ℝ≥0∞) := by
    refine (hC (φ k) (hφ k) (hφc k) ((hφt k).trans (ball_subset_closedBall.trans
      (hrU.trans inter_subset_left)))).trans ?_
    push_cast
    rw [ENNReal.coe_toNNReal hw2.eLpNorm_ne_top, hPQ]
    gcongr
    · exact hC₁ (β k) rfl
    · exact (β k).eLpNorm_mollify_le one_le_two ENNReal.ofNat_ne_top w
  obtain ⟨w', hw'⟩ := MemH1.exists_of_eLpNorm_le hw2
    (fun k => MemH1.of_contDiff ((hφ k).of_le (by simp)) (hφc k))
    (ContDiffBump.tendsto_eLpNorm_mollify_sub hβ one_le_two ENNReal.ofNat_ne_top hw2) hgrad
  have hBo : IsOpen (ball x₀ (r / 4)) := isOpen_ball
  refine ⟨ball x₀ (r / 4), mem_ball_self (by positivity), hBo, ?_⟩
  have h1 : MemHkLoc μ (ball x₀ (r / 4)) 1 w := ⟨hw2.locMemLpOn _, w',
    hw'.hasWeakFDeriv.mono (subset_univ _) hBo, fun e =>
      (hw'.memLp_deriv.clm_apply_const e).locMemLpOn _⟩
  refine h1.congr_ae (Eventually.of_forall fun x hx => ?_)
  rw [hw]
  dsimp only
  rw [hχ1 x (ball_subset_closedBall hx), one_smul]

/-! ### All derivatives -/

/-- **Regularity in the spaces `H^k`.** Let `P` have smooth coefficients and be elliptic on `Ω`. If
`u ∈ L²_loc` is a weak solution of `P u = f` with `f ∈ H^k_loc`, then `u ∈ H^{k+1}_loc`. -/
theorem memHkLoc_succ {k : ℕ} (h : P.IsWeakSolution Ω u f μ) (hPs : P.IsSmoothOn Ω)
    (hP : P.IsEllipticOn Ω μ) (hu : LocMemLpOn u 2 μ Ω) (hf : MemHkLoc μ Ω k f) :
    MemHkLoc μ Ω (k + 1) u := by
  have hΩ := h.isOpen
  induction k generalizing u f with
  | zero => exact h.memHkLoc_one (hPs.symbol.of_le (by simp)) hPs.potential.continuousOn hP hu hf
  | succ k ih =>
    have h1 : MemHkLoc μ Ω (k + 1) u := ih h hu hf.of_succ
    have h1' := h1.of_succ
    obtain ⟨-, u', hu', h2⟩ := h1
    obtain ⟨-, f', hf', h3⟩ := hf
    refine ⟨hu, u', hu', fun e => ?_⟩
    have h4 : MemHkLoc μ Ω k (fun x => f' x e - fderiv ℝ P.symbol x e (u' x) -
        fderiv ℝ P.potential x e (u x)) :=
      ((h3 e).sub ((MemHkLoc.of_apply hΩ h2).clm_apply hΩ
        ((hPs.symbol.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const))).sub
          (h1'.clm_apply hΩ
            ((hPs.potential.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const))
    exact ih (h.fderiv_apply (hPs.symbol.of_le (by simp)) (hPs.potential.of_le (by simp)) hu' hf' e
      (h4.locMemLpOn.locallyIntegrableOn one_le_two hΩ)) (h2 e).locMemLpOn h4

/-- **Regularity of weak solutions.** Let `P` have smooth coefficients and be elliptic on `Ω`, and
let `f` be smooth on `Ω`. Then every weak solution `u ∈ L²_loc` of `P u = f` is almost everywhere
equal to a smooth function, and this function solves the equation at every point. -/
theorem exists_contDiffOn (h : P.IsWeakSolution Ω u f μ) (hPs : P.IsSmoothOn Ω)
    (hP : P.IsEllipticOn Ω μ) (hu : LocMemLpOn u 2 μ Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    ∃ v : E → F, ContDiffOn ℝ ∞ v Ω ∧ (∀ᵐ x ∂μ, x ∈ Ω → u x = v x) ∧
      ∀ x ∈ Ω, P.apply v x = f x := by
  have hΩ := h.isOpen
  obtain ⟨v, hv, huv⟩ := MemHkLoc.exists_smooth (μ := μ) (u := u) hΩ fun k => by
    cases k with
    | zero => exact hu
    | succ k => exact h.memHkLoc_succ hPs hP hu (.of_contDiffOn hΩ hf k)
  refine ⟨v, hv, huv, ?_⟩
  have h1 : P.IsWeakSolution Ω v f μ := h.congr_ae huv (Eventually.of_forall fun _ _ => rfl)
  have h2 := h1.ae_eq_right (of_contDiffOn hΩ (hv.of_le (by simp)) (hPs.symbol.of_le (by simp))
    hPs.potential.continuousOn)
  have h3 : ContinuousOn (P.apply v) Ω :=
    (hPs.symbol.continuousOn.clm_apply ((hv.continuousOn_fderiv_of_isOpen hΩ (by simp)))).add
      (hPs.potential.continuousOn.clm_apply hv.continuousOn)
  refine fun x hx => (Measure.eqOn_open_of_ae_eq (μ := μ) ?_ hΩ hf.continuousOn h3 hx).symm
  exact (ae_restrict_iff' hΩ.measurableSet).2 h2

/-- **Regularity** for the equation `P u = B u + f` with a smooth term `B` of order zero. -/
theorem exists_contDiffOn_of_add {B : E → F →L[ℝ] F'}
    (h : P.IsWeakSolution Ω u (fun x => B x (u x) + f x) μ) (hPs : P.IsSmoothOn Ω)
    (hP : P.IsEllipticOn Ω μ) (hB : ContDiffOn ℝ ∞ B Ω) (hu : LocMemLpOn u 2 μ Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) : ∃ v : E → F, ContDiffOn ℝ ∞ v Ω ∧
      (∀ᵐ x ∂μ, x ∈ Ω → u x = v x) ∧ ∀ x ∈ Ω, P.apply v x = B x (v x) + f x := by
  have h1 : (P.addPotential fun x => -B x).IsWeakSolution Ω u f μ := by
    refine (isWeakSolution_addPotential_iff (hPs.symbol.of_le (by simp))
      hPs.potential.continuousOn hB.neg.continuousOn h.locallyIntegrableOn h.isOpen).2 ?_
    simpa only [neg_apply, sub_neg_eq_add, add_comm] using h
  obtain ⟨v, hv, huv, hPv⟩ := h1.exists_contDiffOn (hPs.addPotential hB.neg)
    (hP.addPotential h.isOpen hB.neg.continuousOn) hu hf
  refine ⟨v, hv, huv, fun x hx => ?_⟩
  rw [← hPv x hx]
  change P.symbol x _ + P.potential x _ =
    B x _ + (P.symbol x _ + (P.potential x _ + -B x _))
  abel

end IsWeakSolution

/-! ### Operators with constant symbol -/

/-- **If `D u = f` in `L²` and `f` is smooth, then `u` is smooth**, for the closed operator of an
elliptic operator `D` with constant symbol and smooth potential. -/
theorem _root_.FirstOrder.IsElliptic.exists_contDiff_of_mem_graph {F F' : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] {D : FirstOrder ℝ E F F'} {K : ℝ≥0}
    (h : D.IsElliptic K μ) (hb : ContDiff ℝ ∞ D.potential) {u : Lp F 2 μ} {w : Lp F' 2 μ}
    (huw : (u, w) ∈ (D.closedOp μ).graph) {f : E → F'} (hf : ContDiff ℝ ∞ f) (hw : w =ᵐ[μ] f) :
    ∃ v : E → F, ContDiff ℝ ∞ v ∧ u =ᵐ[μ] v ∧ D.apply v = f := by
  have h1 : D.toVariable.IsWeakSolution univ u f μ :=
    ((FirstOrder.mem_graph_closedOp_iff_isWeakSolution hb.continuous).1 huw).congr_ae
      (Eventually.of_forall fun _ _ => rfl) (hw.mono fun _ hx _ => hx)
  have h2 : D.toVariable.IsSmoothOn univ := ⟨contDiffOn_const, hb.contDiffOn⟩
  obtain ⟨v, hv, huv, hPv⟩ := h1.exists_contDiffOn h2
    (isEllipticOn_of_ellipticAt isOpen_univ h2.symbol.continuousOn hb.continuous.continuousOn
      fun _ _ => ⟨K, h⟩) ((Lp.memLp u).locMemLpOn _) hf.contDiffOn
  exact ⟨v, contDiffOn_univ.1 hv, huv.mono fun _ hx => hx (mem_univ _),
    funext fun x => hPv x (mem_univ x)⟩

/-- An example: the zero vectors of `d/dx + tanh x` are smooth solutions of `v' + tanh x v = 0`. The
space of these vectors has the dimension one, see `FirstOrder.finrank_ker_lineOp`. -/
example {u : Lp ℝ 2 (volume : Measure ℝ)}
    (hu : u ∈ ((FirstOrder.lineOp 1 Real.tanh).closedOp volume).ker) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ u =ᵐ[volume] v ∧ ∀ x, deriv v x + Real.tanh x * v x = 0 := by
  obtain ⟨v, hv, huv, h⟩ := (FirstOrder.isElliptic_lineOp one_ne_zero
    Real.tanh).exists_contDiff_of_mem_graph (FirstOrder.contDiff_tanh.smul contDiff_const)
      (LinearPMap.mem_ker_iff_mem_graph.1 hu) contDiff_const (Lp.coeFn_zero ℝ 2 volume)
  refine ⟨v, hv, huv, fun x => ?_⟩
  have h1 := congrFun h x
  rwa [FirstOrder.lineOp_apply, one_mul] at h1

/-! ### Example: an elliptic operator with variable coefficients -/

section shear

/-- The operator `u ↦ ∂u/∂x + i a(x) ∂u/∂y` for functions on the plane, with a real function `a`. -/
noncomputable def shear (a : ℝ → ℝ) : VariableFirstOrder ℂ ℂ ℂ where
  symbol z := ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) +
    a z.re • (ContinuousLinearMap.mul ℝ ℂ Complex.I ∘L ContinuousLinearMap.apply ℝ ℂ Complex.I)
  potential := 0

variable {a : ℝ → ℝ}

theorem shear_apply (u : ℂ → ℂ) (z : ℂ) :
    (shear a).apply u z = fderiv ℝ u z 1 + a z.re * (Complex.I * fderiv ℝ u z Complex.I) := by
  rw [apply_apply]
  simp [shear]

theorem symbolAt_shear (z ξ v : ℂ) :
    (shear a).symbolAt z (innerSL ℝ ξ) v = (ξ.re + a z.re * ξ.im * Complex.I) * v := by
  rw [symbolAt_apply]
  simp [shear, Complex.inner]
  ring

theorem isSmoothOn_shear (ha : ContDiff ℝ ∞ a) : (shear a).IsSmoothOn univ :=
  ⟨(contDiff_const.add ((ha.comp Complex.reCLM.contDiff).smul contDiff_const)).contDiffOn,
    contDiffOn_const⟩

/-- For positive `a` the operator is elliptic. -/
theorem isEllipticOn_shear (ha : ContDiff ℝ ∞ a) (h : ∀ x, 0 < a x) :
    (shear a).IsEllipticOn univ volume := by
  refine isEllipticOn_of_ellipticAt isOpen_univ (isSmoothOn_shear ha).symbol.continuousOn
    (isSmoothOn_shear ha).potential.continuousOn fun z _ => EllipticAt.of_injective fun ξ hξ => ?_
  have h1 : (ξ.re + a z.re * ξ.im * Complex.I : ℂ) ≠ 0 := by
    intro h0
    have h2 := congr_arg Complex.re h0
    have h3 := congr_arg Complex.im h0
    simp at h2 h3
    exact hξ (Complex.ext h2 (h3.resolve_left (h _).ne'))
  intro v w hvw
  rw [symbolAt_shear, symbolAt_shear] at hvw
  exact mul_left_cancel₀ h1 hvw

/-- All weak solutions of `∂u/∂x + i a(x) ∂u/∂y = f` in `L²_loc` are smooth if `f` is. -/
theorem exists_contDiffOn_of_shear (ha : ContDiff ℝ ∞ a) (h : ∀ x, 0 < a x) {Ω : Set ℂ}
    {u f : ℂ → ℂ} (hu : (shear a).IsWeakSolution Ω u f volume) (hu2 : LocMemLpOn u 2 volume Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) : ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v Ω ∧
      (∀ᵐ z, z ∈ Ω → u z = v z) ∧ ∀ z ∈ Ω, (shear a).apply v z = f z :=
  hu.exists_contDiffOn ((isSmoothOn_shear ha).mono (subset_univ _))
    ((isEllipticOn_shear ha h).mono (subset_univ _)) hu2 hf

/-- The same for the equation `∂u/∂x + i a(x) ∂u/∂y = b u + f` with a smooth function `b`. -/
theorem exists_contDiffOn_of_shear_add (ha : ContDiff ℝ ∞ a) (h : ∀ x, 0 < a x) {Ω : Set ℂ}
    {u f b : ℂ → ℂ} (hb : ContDiffOn ℝ ∞ b Ω)
    (hu : (shear a).IsWeakSolution Ω u (fun z => b z * u z + f z) volume)
    (hu2 : LocMemLpOn u 2 volume Ω) (hf : ContDiffOn ℝ ∞ f Ω) : ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v Ω ∧
      (∀ᵐ z, z ∈ Ω → u z = v z) ∧ ∀ z ∈ Ω, (shear a).apply v z = b z * v z + f z :=
  IsWeakSolution.exists_contDiffOn_of_add (B := fun z => ContinuousLinearMap.mul ℝ ℂ (b z)) hu
    ((isSmoothOn_shear ha).mono (subset_univ _)) ((isEllipticOn_shear ha h).mono (subset_univ _))
    ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn hb) hu2 hf

/-- An example with a term of order zero: `u = exp y` solves `∂u/∂x + i a(x) ∂u/∂y = i a(x) u`. -/
theorem isWeakSolution_shear_exp (ha : ContDiff ℝ ∞ a) : (shear a).IsWeakSolution univ
    (fun z : ℂ => (Real.exp z.im : ℂ)) (fun z => Complex.I * a z.re * Real.exp z.im + 0)
      volume := by
  have hd (z : ℂ) : HasFDerivAt (fun z : ℂ => (Real.exp z.im : ℂ))
      (Complex.ofRealCLM ∘L (Real.exp z.im • Complex.imCLM)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (Complex.imCLM.hasFDerivAt.exp)
  have hu : ContDiff ℝ 1 fun z : ℂ => (Real.exp z.im : ℂ) :=
    Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff.exp
  refine (IsWeakSolution.of_contDiffOn isOpen_univ hu.contDiffOn
    ((isSmoothOn_shear ha).symbol.of_le (by simp))
    (isSmoothOn_shear ha).potential.continuousOn).congr_ae
    (Eventually.of_forall fun _ _ => rfl) (Eventually.of_forall fun z _ => ?_)
  rw [shear_apply, (hd z).fderiv]
  simp
  ring

/-- For `a = 1 + x²` the function `y - i (x + x³/3)`, which is not constant, is a weak solution of
the homogeneous equation; so the hypotheses of the theorem hold for a function which is not
trivial. -/
theorem isWeakSolution_shear : (shear fun x => 1 + x ^ 2).IsWeakSolution univ
    (fun z : ℂ => z.im - Complex.I * (z.re + z.re ^ 3 / 3)) (fun _ => 0) volume := by
  set u : ℂ → ℂ := fun z => z.im - Complex.I * (z.re + z.re ^ 3 / 3)
  let R : ℂ →L[ℝ] ℂ := Complex.ofRealCLM ∘L Complex.reCLM
  let S : ℂ →L[ℝ] ℂ := Complex.ofRealCLM ∘L Complex.imCLM
  have hu : ContDiff ℝ 1 u := S.contDiff.sub
    (contDiff_const.mul (R.contDiff.add ((R.contDiff.pow 3).div_const 3)))
  have hd (z : ℂ) := (S.hasFDerivAt (x := z)).sub (((R.hasFDerivAt (x := z)).add
    (((R.hasFDerivAt (x := z)).pow 3).mul_const (3 : ℂ)⁻¹)).const_mul Complex.I)
  have ha : ContDiff ℝ ∞ fun x : ℝ => 1 + x ^ 2 := by fun_prop
  refine (IsWeakSolution.of_contDiffOn isOpen_univ hu.contDiffOn
    ((isSmoothOn_shear ha).symbol.of_le (by simp))
    (isSmoothOn_shear ha).potential.continuousOn).congr_ae
    (Eventually.of_forall fun _ _ => rfl) (Eventually.of_forall fun z _ => ?_)
  have h1 := (hd z).fderiv
  have h2 : fderiv ℝ u z = _ := h1
  rw [shear_apply, h2]
  simp [R, S]
  ring

end shear

/-! ### Example: an operator which is not elliptic -/

section partialRe

/-- The operator `∂/∂x` for real functions on the plane. -/
noncomputable def partialRe : VariableFirstOrder ℂ ℝ ℝ where
  symbol _ := ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)
  potential := 0

theorem isSmoothOn_partialRe : partialRe.IsSmoothOn univ := ⟨contDiffOn_const, contDiffOn_const⟩

/-- The function `|y|` is a weak solution of `∂u/∂x = 0`. -/
theorem isWeakSolution_partialRe :
    partialRe.IsWeakSolution univ (fun z : ℂ => |z.im|) (fun _ => 0) volume := by
  have h1 : HasWeakFDeriv univ (fun z : ℂ => z.im) (fun _ => Complex.imCLM) volume := by
    have h2 := HasWeakFDeriv.of_contDiff (μ := volume) (Complex.imCLM.contDiff (n := 1))
    rwa [show fderiv ℝ Complex.imCLM = fun _ => Complex.imCLM from
      funext fun _ => Complex.imCLM.fderiv] at h2
  refine IsWeakSolution.of_hasWeakFDeriv h1.norm contDiffOn_const continuousOn_const
    ((locallyIntegrable_const 0).locallyIntegrableOn _) (Eventually.of_forall fun z _ => ?_)
  simp [applyWith, partialRe]

/-- The function `|y|` is not almost everywhere equal to a smooth function. -/
theorem not_exists_contDiff_abs_im :
    ¬∃ v : ℂ → ℝ, ContDiff ℝ ∞ v ∧ ∀ᵐ z : ℂ, |z.im| = v z := by
  rintro ⟨v, hv, h⟩
  have h1 : (fun z : ℂ => |z.im|) = v :=
    Continuous.ae_eq_iff_eq volume (by fun_prop) hv.continuous |>.1 h
  refine not_differentiableAt_abs_zero ?_
  have h2 : (abs : ℝ → ℝ) = fun t : ℝ => v (t • Complex.I) := by
    rw [← h1]
    simp
  rw [h2]
  exact ((hv.differentiable (by simp)).comp (differentiable_id.smul_const _)) 0

/-- So `∂/∂x` is not elliptic on the plane, and the hypothesis of ellipticity in the theorem on
regularity cannot be left out. -/
theorem not_isEllipticOn_partialRe : ¬partialRe.IsEllipticOn univ volume := fun h => by
  obtain ⟨v, hv, huv, -⟩ := isWeakSolution_partialRe.exists_contDiffOn isSmoothOn_partialRe h
    (.of_continuousOn (by fun_prop)) contDiffOn_const
  exact not_exists_contDiff_abs_im ⟨v, contDiffOn_univ.1 hv, huv.mono fun _ hz => hz (mem_univ _)⟩

end partialRe

end VariableFirstOrder
