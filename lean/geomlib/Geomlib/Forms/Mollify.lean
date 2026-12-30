/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.Mollify
import Geomlib.Forms.Closed
import Geomlib.Forms.Rules

/-!
# Mollification and the weak exterior derivative

* `LipschitzWith.exists_testFunction_seq`: a Lipschitz function `φ` with compact support in an open
  set `U` is the limit of test functions `φ_k` on `U`, with `φ_k → φ` everywhere, `dφ_k → dφ` almost
  everywhere, and with uniform bounds.
* `HasWeakExtDeriv.extDeriv_mollify`: mollification commutes with the exterior derivative.
* `HasWeakExtDeriv.testFunction_smul`: a form on `U` times a test function on `U` has a weak
  derivative on the whole space, and both are integrable.
-/

open MeasureTheory Set Filter Metric
open ContinuousAlternatingMap (oneWedge oneWedgeL smul_oneWedge sum_oneWedge alternatizeUncurryFin)
open scoped Topology NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Approximation of a Lipschitz function with compact support in `U` by test functions.** -/
theorem LipschitzWith.exists_testFunction_seq {U : Set E} {φ : E → ℝ} {C : ℝ≥0} (μ : Measure E)
    [μ.IsAddHaarMeasure] (hφ : LipschitzWith C φ) (hc : HasCompactSupport φ) (hU : IsOpen U)
    (hsub : tsupport φ ⊆ U) :
    ∃ (ψ : ℕ → E → ℝ) (K : Set E) (B : ℝ), IsCompact K ∧ K ⊆ U ∧ (∀ k, IsTestFunction U (ψ k)) ∧
      (∀ k, tsupport (ψ k) ⊆ K) ∧ (∀ k x, ‖ψ k x‖ ≤ B) ∧ (∀ k x, ‖fderiv ℝ (ψ k) x‖ ≤ C) ∧
      (∀ x, Tendsto (fun k => ψ k x) atTop (𝓝 (φ x))) ∧
      ∀ᵐ x ∂μ, Tendsto (fun k => fderiv ℝ (ψ k) x) atTop (𝓝 (fderiv ℝ φ x)) := by
  have := FiniteDimensional.proper_real E
  obtain ⟨δ, hδ, hδU⟩ := hc.isCompact.exists_cthickening_subset_open hU hsub
  have hpos : ∀ k : ℕ, 0 < δ / (k + 1) := fun k => by positivity
  let β : ℕ → ContDiffBump (0 : E) := fun k =>
    ⟨δ / (k + 1) / 2, δ / (k + 1), half_pos (hpos k), half_lt_self (hpos k)⟩
  have hle : ∀ k, (β k).rOut ≤ δ := fun k => div_le_self hδ.le (by simp)
  have hlim : Tendsto (fun k => (β k).rOut) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat δ |>.comp (tendsto_add_atTop_nat 1) |>.congr fun k => by
      simp [β]
  have hts : ∀ k, tsupport ((β k).mollify μ φ) ⊆ cthickening δ (tsupport φ) := fun k =>
    ((β k).tsupport_mollify_subset φ).trans (cthickening_mono (hle k) _)
  have hKc : IsCompact (cthickening δ (tsupport φ)) := hc.isCompact.cthickening
  obtain ⟨B, hB⟩ := hφ.continuous.bounded_above_of_compact_support hc
  refine ⟨fun k => (β k).mollify μ φ, cthickening δ (tsupport φ), B + C * δ, hKc, hδU,
    fun k => ⟨(β k).contDiff_mollify hφ.continuous.locallyIntegrable,
      hKc.of_isClosed_subset (isClosed_tsupport _) (hts k), (hts k).trans hδU⟩, hts,
    fun k x => ?_, fun k x => norm_fderiv_le_of_lipschitz ℝ (hφ.mollify _),
    fun x => ContDiffBump.convolution_tendsto_right_of_continuous hlim hφ.continuous x, ?_⟩
  · have h1 := hφ.dist_mollify_le (μ := μ) (β k) x
    rw [dist_eq_norm] at h1
    calc ‖(β k).mollify μ φ x‖ = ‖φ x + ((β k).mollify μ φ x - φ x)‖ := by congr 1; ring
      _ ≤ ‖φ x‖ + ‖(β k).mollify μ φ x - φ x‖ := norm_add_le _ _
      _ ≤ B + C * δ := add_le_add (hB x) (h1.trans (mul_le_mul_of_nonneg_left (hle k) C.2))
  · let b := Module.finBasis ℝ E
    have hae : ∀ i, ∀ᵐ x ∂μ,
        Tendsto (fun k => (β k).mollify μ (fun y => lineDeriv ℝ φ y (b i)) x) atTop
          (𝓝 (lineDeriv ℝ φ x (b i))) := fun i =>
      ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hlim
        (Eventually.of_forall fun k => by simp only [β]; linarith)
        (LipschitzWith.locallyIntegrable_lineDeriv hφ (b i))
    filter_upwards [ae_all_iff.2 hae, hφ.ae_differentiableAt (μ := μ)] with x hx hdx
    have hsum := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      (hx i).smul_const (LinearMap.toContinuousLinearMap (b.coord i))
    rw [(fderiv ℝ φ x).eq_sum_coord b]
    refine (hsum.congr fun k => ?_).trans_eq ?_
    · rw [(fderiv ℝ ((β k).mollify μ φ) x).eq_sum_coord b]
      exact Finset.sum_congr rfl fun i _ => by rw [hφ.fderiv_mollify_apply]
    · exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [hdx.lineDeriv_eq_fderiv])

variable {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The bump function, reflected and moved to the point `x`, is a test function. -/
theorem ContDiffBump.isTestFunction_comp_sub (β : ContDiffBump (0 : E)) (x : E) :
    IsTestFunction univ fun t => β.normed μ (x - t) where
  contDiff := β.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  hasCompactSupport := β.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
  tsupport_subset := subset_univ _

namespace HasWeakExtDeriv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {U : Set E}
  {ω : E → E [⋀^Fin n]→L[ℝ] F} {η : E → E [⋀^Fin (n + 1)]→L[ℝ] F}

/-- **Mollification commutes with the exterior derivative.** -/
theorem extDeriv_mollify [CompleteSpace F] (h : HasWeakExtDeriv univ ω η μ)
    (β : ContDiffBump (0 : E)) (x : E) :
    extDeriv (β.mollify μ ω) x = β.mollify μ η x := by
  have hω : LocallyIntegrable ω μ := locallyIntegrableOn_univ.1 h.locallyIntegrableOn
  have hβd : Differentiable ℝ (β.normed μ) :=
    (β.contDiff_normed (n := 1)).differentiable one_ne_zero
  have hT := β.isTestFunction_comp_sub (μ := μ) x
  let b := Module.finBasis ℝ E
  let L := fun i => oneWedgeL E F n (LinearMap.toContinuousLinearMap (b.coord i))
  have hI : ∀ i, Integrable (fun t => fderiv ℝ (β.normed μ) (x - t) (b i) • ω t) μ := by
    intro i
    have h1 := integrable_smul h.locallyIntegrableOn (hT.fderiv_apply (b i))
    refine h1.neg.congr (Eventually.of_forall fun t => ?_)
    change -(fderiv ℝ (fun s => β.normed μ (x - s)) t (b i) • ω t) = _
    rw [fderiv_comp_const_sub hβd, _root_.neg_apply, neg_smul, neg_neg]
  calc extDeriv (β.mollify μ ω) x
      = ∑ i, L i (∫ t, fderiv ℝ (β.normed μ) (x - t) (b i) • ω t ∂μ) := by
        change alternatizeUncurryFin (fderiv ℝ (β.mollify μ ω) x) = _
        rw [ContinuousAlternatingMap.alternatizeUncurryFin_eq_sum_oneWedge b]
        exact Finset.sum_congr rfl fun i _ => by rw [β.fderiv_mollify_apply hω]; rfl
    _ = ∫ t, ∑ i, L i (fderiv ℝ (β.normed μ) (x - t) (b i) • ω t) ∂μ := by
        rw [integral_finsetSum _ fun i _ => (L i).integrable_comp (hI i)]
        exact Finset.sum_congr rfl fun i _ => ((L i).integral_comp_comm (hI i)).symm
    _ = ∫ t, oneWedge (fderiv ℝ (β.normed μ) (x - t)) (ω t) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        change _ = oneWedge (fderiv ℝ (β.normed μ) (x - t)) (ω t)
        conv_rhs => rw [(fderiv ℝ (β.normed μ) (x - t)).eq_sum_coord b, sum_oneWedge]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_oneWedge]
        exact (L i).map_smul _ _
    _ = β.mollify μ η x := by
        rw [β.mollify_apply', h.integral_smul_eq _ hT, ← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        change _ = -oneWedge (fderiv ℝ (fun s => β.normed μ (x - s)) t) (ω t)
        rw [fderiv_comp_const_sub hβd, ← neg_one_smul ℝ (fderiv ℝ (β.normed μ) (x - t)),
          smul_oneWedge, neg_one_smul, neg_neg]

/-- A form on `U` times a test function on `U` has a weak derivative on the whole space, and both
are integrable. -/
theorem testFunction_smul (h : HasWeakExtDeriv U ω η μ) {χ : E → ℝ} (hχ : IsTestFunction U χ) :
    HasWeakExtDeriv univ (fun x => χ x • ω x)
        (fun x => oneWedge (fderiv ℝ χ x) (ω x) + χ x • η x) μ ∧
      Integrable (fun x => χ x • ω x) μ ∧
      Integrable (fun x => oneWedge (fderiv ℝ χ x) (ω x) + χ x • η x) μ := by
  refine ⟨of_locally isOpen_univ fun x _ => ?_, integrable_smul h.locallyIntegrableOn hχ,
    (integrable_oneWedge h.locallyIntegrableOn hχ).add
      (integrable_smul h.locallyIntegrableOn_deriv hχ)⟩
  by_cases hx : x ∈ tsupport χ
  · exact ⟨U, hχ.tsupport_subset hx, h.smooth_smul hχ.contDiff⟩
  · refine ⟨(tsupport χ)ᶜ, hx, (zero (isClosed_tsupport χ).isOpen_compl).congr
      (fun y hy => ?_) fun y hy => ?_⟩
    · simp only [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    · simp only [image_eq_zero_of_notMem_tsupport hy, zero_smul, add_zero,
        image_eq_zero_of_notMem_tsupport fun hh => hy (tsupport_fderiv_subset ℝ hh),
        ContinuousAlternatingMap.zero_oneWedge]

end HasWeakExtDeriv
