/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Regularity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# Interior estimates

Let `P` be a linear differential operator of first order with smooth coefficients, elliptic on an
open set `Ω`. For a compact set `K ⊆ Ω` and every `j` there is a constant `C` with
`sup_K ‖D^j v‖ ≤ C ‖v‖_{L²(Ω)}` for all solutions `v` of `P v = 0` on `Ω`.

The estimate is a consequence of regularity alone, by the theorem of Banach and Steinhaus. The
solutions form a closed subspace `S` of `L²(Ω)`. The value of a solution at a point is the limit of
the values of its mollifications, so it is a continuous linear function on `S`; the derivatives are
limits of difference quotients, so they are continuous linear functions as well; and these functions
are bounded, uniformly on `K`, since every single solution has bounded derivatives on `K`. The proof
gives no value for `C`.

## Main statements

* `exists_norm_iteratedFDeriv_le`: a Banach space of smooth functions on which the evaluations at
  the points are continuous.
* `exists_eNorm_iteratedFDeriv_le_of_isClosed`: a closed subspace of `L²(Ω)` which consists of
  smooth functions.
* `VariableFirstOrder.isClosed_setOf_isWeakSolution`: the pairs `(u, f)` in `L²(Ω)` with `P u = f`
  weakly form a closed set.
* `VariableFirstOrder.exists_eNorm_iteratedFDeriv_le`: **interior estimates** for elliptic systems.
* `DifferentiableOn.exists_eNorm_iteratedFDeriv_le`: an example, the holomorphic functions.
-/

open MeasureTheory Set Filter Metric Module
open scoped Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Banach spaces of smooth functions -/

section BanachSpace

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E}
  {v : X → E → F}

/-- Let the elements `u` of a Banach space define smooth functions `v u` on `Ω`. If the values of
`v u` at the points of `Ω` are continuous linear functions of `u`, then so are the derivatives. -/
theorem exists_clm_eq_iteratedFDeriv (hΩ : IsOpen Ω) (hv : ∀ u, ContDiffOn ℝ ∞ (v u) Ω)
    (h : ∀ x ∈ Ω, ∃ T : X →L[ℝ] F, ∀ u, T u = v u x) (j : ℕ) :
    ∀ x ∈ Ω, ∀ m : Fin j → E, ∃ T : X →L[ℝ] F, ∀ u, T u = iteratedFDeriv ℝ j (v u) x m := by
  induction j with
  | zero =>
    intro x hx m
    simpa using h x hx
  | succ j ih =>
    intro x hx m
    choose! T hT using ih
    let y (n : ℕ) : E := x + (n : ℝ)⁻¹ • m 0
    have hy : Tendsto y atTop (𝓝 x) := by
      have h1 := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const
        (m 0)
      simpa [y] using h1.const_add x
    let g (n : ℕ) : X →L[ℝ] F := (n : ℝ) • (T (y n) (Fin.tail m) - T x (Fin.tail m))
    refine ⟨continuousLinearMapOfTendsto (l := atTop) g
      (f := fun u => iteratedFDeriv ℝ (j + 1) (v u) x m) (tendsto_pi_nhds.2 fun u => ?_),
      fun u => rfl⟩
    have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ j (v u)) x :=
      ((hv u).contDiffAt (hΩ.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top j)
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) • (iteratedFDeriv ℝ j (v u) (y n) -
        iteratedFDeriv ℝ j (v u) x)) atTop (𝓝 (fderiv ℝ (iteratedFDeriv ℝ j (v u)) x (m 0))) :=
      h1.hasFDerivAt.lim (m 0) (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))
    have h3 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) F
      (Fin.tail m)).continuous.tendsto _).comp h2
    rw [iteratedFDeriv_succ_apply_left]
    refine h3.congr' ?_
    filter_upwards [hy.eventually (hΩ.mem_nhds hx)] with n hn
    change (n : ℝ) • (iteratedFDeriv ℝ j (v u) (y n) (Fin.tail m) -
      iteratedFDeriv ℝ j (v u) x (Fin.tail m)) = (n : ℝ) • (T (y n) (Fin.tail m) u -
        T x (Fin.tail m) u)
    rw [hT _ hn, hT _ hx]

/-- **Estimates for the derivatives in a Banach space of smooth functions**, uniformly on compact
sets. -/
theorem exists_norm_iteratedFDeriv_le (hΩ : IsOpen Ω) (hv : ∀ u, ContDiffOn ℝ ∞ (v u) Ω)
    (h : ∀ x ∈ Ω, ∃ T : X →L[ℝ] F, ∀ u, T u = v u x) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (j : ℕ) : ∃ C : ℝ≥0, ∀ u, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (v u) x‖ ≤ C * ‖u‖ := by
  choose! T hT using exists_clm_eq_iteratedFDeriv hΩ hv h j
  obtain ⟨C, hC⟩ := banach_steinhaus
    (g := fun p : K × (Fin j → E) => (∏ i, ‖p.2 i‖)⁻¹ • T p.1 p.2) fun u => by
      have h1 : ContinuousOn (iteratedFDeriv ℝ j (v u)) K := fun x hx =>
        (((hv u).contDiffAt (hΩ.mem_nhds (hKΩ hx))).continuousAt_iteratedFDeriv
          (by exact_mod_cast le_top)).continuousWithinAt
      obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn h1
      refine ⟨c, fun ⟨⟨x, hx⟩, m⟩ => ?_⟩
      have h2 := (iteratedFDeriv ℝ j (v u) x).le_opNorm m
      have h3 : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
      rw [_root_.smul_apply, hT x (hKΩ hx), norm_smul, norm_inv, Real.norm_of_nonneg h3]
      refine le_trans ?_ (hc x hx)
      rcases h3.eq_or_lt with h4 | h4
      · rw [← h4, inv_zero, zero_mul]
        exact norm_nonneg _
      · rwa [inv_mul_le_iff₀ h4, mul_comm]
  refine ⟨C.toNNReal, fun u x hx => ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    fun m => ?_⟩
  have h3 : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  rcases h3.eq_or_lt with h4 | h4
  · refine ((iteratedFDeriv ℝ j (v u) x).le_opNorm m).trans ?_
    rw [← h4, mul_zero, mul_zero]
  · have h5 := ((T x m).le_opNorm u)
    have h6 := hC (⟨x, hx⟩, m)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h3, inv_mul_le_iff₀ h4] at h6
    rw [← hT x (hKΩ hx)]
    calc ‖T x m u‖ ≤ ‖T x m‖ * ‖u‖ := h5
      _ ≤ ((∏ i, ‖m i‖) * C.toNNReal) * ‖u‖ := by
        gcongr
        exact h6.trans (mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal C) h3)
      _ = C.toNNReal * ‖u‖ * ∏ i, ‖m i‖ := by ring

end BanachSpace

/-! ### Closed subspaces of `L²` which consist of smooth functions -/

variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {Ω : Set E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem MeasureTheory.MemLp.locMemLpOn_of_restrict {p : ℝ≥0∞} {u : E → F}
    (h : MemLp u p (μ.restrict Ω)) : LocMemLpOn u p μ Ω :=
  fun _ hK _ => h.mono_measure (Measure.restrict_mono hK le_rfl)

/-- The integral `∫ A(x) u(x)` with a continuous field `A` of linear maps with compact support in
`Ω`, as a continuous linear function of `u ∈ L²(Ω)`. -/
theorem exists_clm_eq_integral_clm_apply [NormedSpace ℝ F] {A : E → F →L[ℝ] F'}
    (hA : ContinuousOn A Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (h0 : ∀ x ∉ K, A x = 0) :
    ∃ T : Lp F 2 (μ.restrict Ω) →L[ℝ] F', ∀ u, T u = ∫ x, A x (u x) ∂μ := by
  have := FiniteDimensional.proper_real E
  have h1 : MemLp A 2 (μ.restrict Ω) :=
    ((LocMemLpOn.of_continuousOn hA).memLp hK hKΩ h0).restrict Ω
  refine ⟨(ContinuousLinearMap.id ℝ (F →L[ℝ] F')).lpPairing (μ.restrict Ω) 2 2 h1.toLp,
    fun u => ?_⟩
  have h2 : ∫ x in Ω, A x (u x) ∂μ = ∫ x, A x (u x) ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [h0 x fun h => hx (hKΩ h), _root_.zero_apply]
  rw [ContinuousLinearMap.lpPairing_eq_integral, ← h2]
  refine integral_congr_ae (h1.coeFn_toLp.mono fun x hx => ?_)
  simp only [hx, ContinuousLinearMap.id_apply]

/-- In a closed subspace of `L²(Ω)` which consists of continuous functions, the values at the points
of `Ω` are continuous linear functions. -/
theorem exists_clm_eq_eval [InnerProductSpace ℝ F] [CompleteSpace F] (hΩ : IsOpen Ω)
    {S : Submodule ℝ (Lp F 2 (μ.restrict Ω))} (hS : IsClosed (S : Set (Lp F 2 (μ.restrict Ω))))
    {v : S → E → F} (hv : ∀ u, ContinuousOn (v u) Ω) (huv : ∀ u : S, u =ᵐ[μ.restrict Ω] v u) {x : E}
    (hx : x ∈ Ω) : ∃ T : S →L[ℝ] F, ∀ u, T u = v u x := by
  have := FiniteDimensional.proper_real E
  have := hS.completeSpace_coe
  obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx)
  let β (n : ℕ) : ContDiffBump (0 : E) := ⟨r / (n + 1) / 2, r / (n + 1), by positivity,
    half_lt_self (by positivity)⟩
  have hβ : Tendsto (fun n => (β n).rOut) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
    simpa [β, div_eq_mul_inv] using h1
  have hβr (n : ℕ) : (β n).rOut ≤ r := div_le_self hr.le (by linarith [n.cast_nonneg (α := ℝ)])
  have h0 (n : ℕ) (t : E) (ht : t ∉ closedBall x r) : (β n).normed μ (x - t) = 0 := by
    rw [← Function.notMem_support, (β n).support_normed_eq, mem_ball_zero_iff, not_lt,
      ← dist_eq_norm, dist_comm]
    exact (hβr n).trans (not_le.1 ht).le
  have h1 (n : ℕ) : ∃ T : Lp F 2 (μ.restrict Ω) →L[ℝ] F, ∀ u, T u =
      ∫ t, ((β n).normed μ (x - t) • ContinuousLinearMap.id ℝ F) (u t) ∂μ :=
    exists_clm_eq_integral_clm_apply (Continuous.continuousOn
      (((β n).continuous_normed.comp (continuous_const.sub continuous_id)).smul continuous_const))
      (isCompact_closedBall x r) hrΩ fun t ht => by rw [h0 n t ht, zero_smul]
  choose T hT using h1
  refine ⟨continuousLinearMapOfTendsto (l := atTop) (fun n => T n ∘L S.subtypeL)
    (f := fun u => v u x) (tendsto_pi_nhds.2 fun u => ?_), fun u => rfl⟩
  have h2 (n : ℕ) : (T n ∘L S.subtypeL) u = (β n).mollify μ (Ω.indicator (v u)) x := by
    rw [ContinuousLinearMap.comp_apply, hT, ContDiffBump.mollify_apply']
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).1 (huv u)] with t ht
    by_cases h3 : t ∈ Ω
    · simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, indicator_of_mem h3]
      exact congrArg _ (ht h3)
    · simp only [h0 n t fun h => h3 (hrΩ h), zero_smul, _root_.zero_apply]
  simp only [h2]
  have h3 : ContinuousAt (Ω.indicator (v u)) x :=
    ((hv u).continuousAt (hΩ.mem_nhds hx)).congr
      (by filter_upwards [hΩ.mem_nhds hx] with t ht using (indicator_of_mem ht _).symm)
  have h4 := ContDiffBump.convolution_tendsto_right (μ := μ) (φ := β)
    (g := fun _ => Ω.indicator (v u)) (k := fun _ => x) hβ (Eventually.of_forall fun _ =>
      (aestronglyMeasurable_indicator_iff hΩ.measurableSet).2
        ((hv u).aestronglyMeasurable hΩ.measurableSet))
    (h3.tendsto.comp tendsto_snd) tendsto_const_nhds
  rwa [indicator_of_mem hx] at h4

/-- **Regularity implies interior estimates.** Let `S` be a closed subspace of `L²(Ω)` which
consists of smooth functions. For a compact set `K ⊆ Ω` the derivatives of order `j` are bounded on
`K` by a multiple of the norm in `L²(Ω)`. -/
theorem exists_eNorm_iteratedFDeriv_le_of_isClosed [InnerProductSpace ℝ F] [CompleteSpace F]
    (hΩ : IsOpen Ω) {S : Submodule ℝ (Lp F 2 (μ.restrict Ω))}
    (hS : IsClosed (S : Set (Lp F 2 (μ.restrict Ω))))
    (h : ∀ u ∈ S, ∃ v : E → F, ContDiffOn ℝ ∞ v Ω ∧ u =ᵐ[μ.restrict Ω] v) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (j : ℕ) : ∃ C : ℝ≥0, ∀ (v : E → F)
      (hv : MemLp v 2 (μ.restrict Ω)), ContDiffOn ℝ ∞ v Ω → hv.toLp ∈ S →
        ∀ x ∈ K, ‖iteratedFDeriv ℝ j v x‖ₑ ≤ C * eLpNorm v 2 (μ.restrict Ω) := by
  have := hS.completeSpace_coe
  choose w hw huw using fun u : S => h u u.2
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le hΩ hw
    (fun x hx => exists_clm_eq_eval hΩ hS (fun u => (hw u).continuousOn) huw hx) hK hKΩ j
  refine ⟨C, fun v hv hvs hvS x hx => ?_⟩
  have h1 : EqOn v (w ⟨hv.toLp, hvS⟩) Ω :=
    Measure.eqOn_open_of_ae_eq (hv.coeFn_toLp.symm.trans (huw ⟨hv.toLp, hvS⟩)) hΩ
      hvs.continuousOn (hw _).continuousOn
  have h2 : v =ᶠ[𝓝 x] w ⟨hv.toLp, hvS⟩ := by
    filter_upwards [hΩ.mem_nhds (hKΩ hx)] with t ht using h1 ht
  have h3 := hC ⟨hv.toLp, hvS⟩ x hx
  rw [← (EventuallyEq.iteratedFDeriv ℝ h2 j).eq_of_nhds] at h3
  rw [← Lp.eNorm_toLp hv, ← ofReal_norm, ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h3).trans_eq ?_
  exact (ENNReal.ofReal_mul C.coe_nonneg).trans (congrArg (· * _) ENNReal.ofReal_coe_nnreal)

/-! ### Weak solutions in `L²(Ω)` -/

namespace VariableFirstOrder

variable [NormedSpace ℝ F] {P : VariableFirstOrder E F F'}

namespace IsWeakSolution

variable {u v : E → F} {f g : E → F'}

omit [CompleteSpace F'] in
theorem add (h : P.IsWeakSolution Ω u f μ) (h' : P.IsWeakSolution Ω v g μ)
    (hS : ContDiffOn ℝ 1 P.symbol Ω) (hb : ContinuousOn P.potential Ω) :
    P.IsWeakSolution Ω (fun x => u x + v x) (fun x => f x + g x) μ := by
  refine ⟨h.isOpen, h.locallyIntegrableOn.add h'.locallyIntegrableOn,
    h.locallyIntegrableOn_right.add h'.locallyIntegrableOn_right, fun φ hφ => ?_⟩
  simp only [smul_add]
  rw [integral_add (HasWeakExtDeriv.integrable_smul h.locallyIntegrableOn_right hφ)
    (HasWeakExtDeriv.integrable_smul h'.locallyIntegrableOn_right hφ), h.integral_smul_eq φ hφ,
    h'.integral_smul_eq φ hφ, ← integral_add
      (integrable_test h.isOpen hS hb h.locallyIntegrableOn hφ)
      (integrable_test h.isOpen hS hb h'.locallyIntegrableOn hφ)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [_root_.map_add, smul_sub, smul_add]
  abel

omit [BorelSpace E] [CompleteSpace F'] in
theorem const_smul (h : P.IsWeakSolution Ω u f μ) (c : ℝ) :
    P.IsWeakSolution Ω (fun x => c • u x) (fun x => c • f x) μ := by
  refine ⟨h.isOpen, h.locallyIntegrableOn.smul c, h.locallyIntegrableOn_right.smul c,
    fun φ hφ => ?_⟩
  simp only [_root_.map_smul, smul_comm _ c, ← smul_sub, integral_smul]
  rw [h.integral_smul_eq φ hφ]

end IsWeakSolution

/-- **Weak equations are preserved by limits in `L²`**: the pairs `(u, f)` with `P u = f` weakly on
`Ω` form a closed subset of `L²(Ω) × L²(Ω)`. -/
theorem isClosed_setOf_isWeakSolution (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 1 P.symbol Ω)
    (hb : ContinuousOn P.potential Ω) :
    IsClosed {p : Lp F 2 (μ.restrict Ω) × Lp F' 2 (μ.restrict Ω) |
      P.IsWeakSolution Ω p.1 p.2 μ} := by
  have h1 (φ : {φ : E → ℝ // IsTestFunction Ω φ}) : ∃ (T : Lp F 2 (μ.restrict Ω) →L[ℝ] F')
      (R : Lp F' 2 (μ.restrict Ω) →L[ℝ] F'), (∀ u, T u = ∫ x, (φ.1 x • (P.potential x (u x) -
        P.divSymbol x (u x)) - P.symbolAt x (fderiv ℝ φ.1 x) (u x)) ∂μ) ∧
          ∀ f, R f = ∫ x, φ.1 x • f x ∂μ := by
    obtain ⟨φ, hφ⟩ := φ
    obtain ⟨T, hT⟩ := exists_clm_eq_integral_clm_apply (μ := μ)
      (A := fun x => φ x • (P.potential x - P.divSymbol x) - P.symbolAt x (fderiv ℝ φ x))
      ((hφ.contDiff.continuous.continuousOn.smul (hb.sub (P.continuousOn_divSymbol hΩ hS))).sub
        (P.continuousOn_symbolAt hS.continuousOn
          (hφ.contDiff.continuous_fderiv (by simp)).continuousOn))
      hφ.hasCompactSupport hφ.tsupport_subset fun x hx => by
        have h2 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
          fun h3 => hx (tsupport_fderiv_subset ℝ h3)
        simp [h2, image_eq_zero_of_notMem_tsupport hx]
    obtain ⟨R, hR⟩ := exists_clm_eq_integral_clm_apply (μ := μ)
      (A := fun x => φ x • ContinuousLinearMap.id ℝ F')
      (hφ.contDiff.continuous.smul continuous_const).continuousOn hφ.hasCompactSupport
      hφ.tsupport_subset fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
    exact ⟨T, R, hT, hR⟩
  choose T R hT hR using h1
  have h2 : {p : Lp F 2 (μ.restrict Ω) × Lp F' 2 (μ.restrict Ω) |
      P.IsWeakSolution Ω p.1 p.2 μ} = ⋂ φ, {p | R φ p.2 = T φ p.1} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, hT, hR]
    refine ⟨fun h φ => h.integral_smul_eq φ.1 φ.2, fun h => ⟨hΩ, ?_, ?_, fun φ hφ => h ⟨φ, hφ⟩⟩⟩
    · exact (Lp.memLp p.1).locMemLpOn_of_restrict.locallyIntegrableOn one_le_two hΩ
    · exact (Lp.memLp p.2).locMemLpOn_of_restrict.locallyIntegrableOn one_le_two hΩ
  rw [h2]
  exact isClosed_iInter fun φ => isClosed_eq ((R φ).continuous.comp continuous_snd)
    ((T φ).continuous.comp continuous_fst)

end VariableFirstOrder

/-- **Interior estimates.** Let `P` have smooth coefficients and be elliptic on `Ω`. For a compact
set `K ⊆ Ω` and every `j` there is a constant `C` such that `‖D^j v‖ ≤ C ‖v‖_{L²(Ω)}` on `K` for all
smooth solutions `v` of `P v = 0` on `Ω`. If `v` is not in `L²(Ω)`, the right side is infinite. -/
theorem VariableFirstOrder.exists_eNorm_iteratedFDeriv_le [InnerProductSpace ℝ F] [CompleteSpace F]
    {P : VariableFirstOrder E F F'} (hΩ : IsOpen Ω) (hPs : P.IsSmoothOn Ω)
    (hP : P.IsEllipticOn Ω μ) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (j : ℕ) :
    ∃ C : ℝ≥0, ∀ v : E → F, ContDiffOn ℝ ∞ v Ω → (∀ x ∈ Ω, P.apply v x = 0) →
      ∀ x ∈ K, ‖iteratedFDeriv ℝ j v x‖ₑ ≤ C * eLpNorm v 2 (μ.restrict Ω) := by
  have hS := hPs.symbol.of_le (m := 1) (by simp)
  have hb := hPs.potential.continuousOn
  have hv0 (u : Lp F 2 (μ.restrict Ω)) {v : E → F} (h : u =ᵐ[μ.restrict Ω] v) :
      ∀ᵐ x ∂μ, x ∈ Ω → u x = v x := (ae_restrict_iff' hΩ.measurableSet).1 h
  -- the space of the weak solutions in `L²(Ω)`
  let S : Submodule ℝ (Lp F 2 (μ.restrict Ω)) :=
    { carrier := {u | P.IsWeakSolution Ω u (fun _ => 0) μ}
      add_mem' := fun {u v} hu hv => (hu.add hv hS hb).congr_ae
        ((hv0 _ (Lp.coeFn_add u v)).mono fun x hx hxΩ => (hx hxΩ).symm)
        (Eventually.of_forall fun x _ => add_zero _)
      zero_mem' := (IsWeakSolution.of_contDiffOn (u := fun _ => (0 : F)) hΩ contDiffOn_const hS
        hb).congr_ae
        ((hv0 _ (Lp.coeFn_zero F 2 _)).mono fun x hx hxΩ => (hx hxΩ).symm)
        (Eventually.of_forall fun x _ => by simp [apply_apply])
      smul_mem' := fun c u hu => (hu.const_smul c).congr_ae
        ((hv0 _ (Lp.coeFn_smul c u)).mono fun x hx hxΩ => (hx hxΩ).symm)
        (Eventually.of_forall fun x _ => smul_zero _) }
  have hS' : IsClosed (S : Set (Lp F 2 (μ.restrict Ω))) := by
    have h1 : (S : Set (Lp F 2 (μ.restrict Ω))) = (fun u => (u, 0)) ⁻¹'
        {p : Lp F 2 (μ.restrict Ω) × Lp F' 2 (μ.restrict Ω) |
          P.IsWeakSolution Ω p.1 p.2 μ} := by
      have h2 := (ae_restrict_iff' hΩ.measurableSet).1 (Lp.coeFn_zero F' 2 (μ.restrict Ω))
      ext u
      exact ⟨fun h => h.congr_ae (Eventually.of_forall fun _ _ => rfl)
        (h2.mono fun x hx hxΩ => (hx hxΩ).symm), fun h => h.congr_ae
          (Eventually.of_forall fun _ _ => rfl) (h2.mono fun x hx hxΩ => hx hxΩ)⟩
    rw [h1]
    exact (isClosed_setOf_isWeakSolution hΩ hS hb).preimage (Continuous.prodMk_left _)
  obtain ⟨C, hC⟩ := exists_eNorm_iteratedFDeriv_le_of_isClosed hΩ hS' (fun u hu => by
    obtain ⟨v, hv, huv, -⟩ := IsWeakSolution.exists_contDiffOn hu hPs hP
      (Lp.memLp u).locMemLpOn_of_restrict contDiffOn_const
    exact ⟨v, hv, (ae_restrict_iff' hΩ.measurableSet).2 huv⟩) hK hKΩ j
  refine ⟨C + 1, fun v hv hPv x hx => ?_⟩
  by_cases h2 : MemLp v 2 (μ.restrict Ω)
  · refine (hC v h2 hv ?_ x hx).trans (by gcongr; exact le_self_add)
    exact ((IsWeakSolution.of_contDiffOn hΩ (hv.of_le (by simp)) hS hb).congr_ae
      ((hv0 _ h2.coeFn_toLp).mono fun x hx hxΩ => (hx hxΩ).symm)
      (Eventually.of_forall fun x hx => hPv x hx) : P.IsWeakSolution Ω h2.toLp (fun _ => 0) μ)
  · have h3 : eLpNorm v 2 (μ.restrict Ω) = ⊤ := by
      by_contra h4
      exact h2 ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 h4))
    rw [h3, ENNReal.mul_top (by simp)]
    exact le_top

/-- An example: for the holomorphic functions on `Ω` the real derivatives of every order are bounded
on `K` by a multiple of the norm in `L²(Ω)`, since `∂v/∂x + i ∂v/∂y = 0` is an elliptic equation. -/
theorem DifferentiableOn.exists_eNorm_iteratedFDeriv_le {Ω K : Set ℂ} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (j : ℕ) : ∃ C : ℝ≥0, ∀ v : ℂ → ℂ, DifferentiableOn ℂ v Ω →
      ∀ z ∈ K, ‖iteratedFDeriv ℝ j v z‖ₑ ≤ C * eLpNorm v 2 (volume.restrict Ω) := by
  have h1 : ContDiff ℝ ∞ fun _ : ℝ => (1 : ℝ) := contDiff_const
  obtain ⟨C, hC⟩ := VariableFirstOrder.exists_eNorm_iteratedFDeriv_le (μ := volume) hΩ
    ((VariableFirstOrder.isSmoothOn_shear h1).mono (subset_univ Ω))
    ((VariableFirstOrder.isEllipticOn_shear h1 fun _ => one_pos).mono (subset_univ Ω)) hK hKΩ j
  refine ⟨C, fun v hv z hz => hC v ((hv.contDiffOn hΩ).restrict_scalars ℝ) (fun w hw => ?_) z hz⟩
  have h2 := (hv.differentiableAt (hΩ.mem_nhds hw)).hasFDerivAt.restrictScalars ℝ
  have h3 : fderiv ℂ v w Complex.I = Complex.I * fderiv ℂ v w 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [VariableFirstOrder.shear_apply, h2.fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars', h3]
  rw [Complex.ofReal_one, one_mul, ← mul_assoc, Complex.I_mul_I]
  ring
