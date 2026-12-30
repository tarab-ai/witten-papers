/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.MollifyL1
import Geomlib.Forms.Closed
import Geomlib.Forms.Mollify
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Integration by parts against vector-valued forms

The definition of the weak exterior derivative tests with functions. Here we test with forms `a`
with values in `F`: let `B` and `B'` be continuous bilinear maps, on forms of the degrees
`(l + 1, k)` and `(l, k + 1)`, with `B (ℓ ∧ a) c = ε • B' a (ℓ ∧ c)` for all linear forms `ℓ`. Then
`∫ B (da) v = -ε • ∫ B' a η`, if `η` is the weak exterior derivative of `v` and `a` is smooth with
compact support (`HasWeakExtDeriv.integral_bilin_extDeriv`).
-/

open MeasureTheory Set Filter Module
open ContinuousAlternatingMap (oneWedge oneWedgeL oneWedgeL_apply)
open scoped Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E F G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {k l : ℕ}
  {B : (E [⋀^Fin (l + 1)]→L[ℝ] F) →L[ℝ] (E [⋀^Fin k]→L[ℝ] G) →L[ℝ] W}
  {B' : (E [⋀^Fin l]→L[ℝ] F) →L[ℝ] (E [⋀^Fin (k + 1)]→L[ℝ] G) →L[ℝ] W} {ε : ℝ}
  {a : E → E [⋀^Fin l]→L[ℝ] F}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tsupport_extDeriv_subset (a : E → E [⋀^Fin l]→L[ℝ] F) :
    tsupport (extDeriv a) ⊆ tsupport a := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport a)
  by_contra hcon
  refine hx ?_
  rw [extDeriv, image_eq_zero_of_notMem_tsupport fun hx' => hcon (tsupport_fderiv_subset ℝ hx')]
  exact _root_.map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F)

/-- The formula for two forms of class `C^1`. -/
theorem integral_bilin_extDeriv_of_contDiff
    (hB : ∀ (ℓ : E →L[ℝ] ℝ) (a : E [⋀^Fin l]→L[ℝ] F) (c : E [⋀^Fin k]→L[ℝ] G),
      B (oneWedge ℓ a) c = ε • B' a (oneWedge ℓ c))
    (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a) {v : E → E [⋀^Fin k]→L[ℝ] G}
    (hv : ContDiff ℝ 1 v) :
    ∫ x, B (extDeriv a x) (v x) ∂μ = -(ε • ∫ x, B' (a x) (extDeriv v x) ∂μ) := by
  let b := finBasis ℝ E
  let f : Fin (finrank ℝ E) → E →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  -- the bilinear map `(a, c) ↦ B' a (bᵢ^* ∧ c)`
  let T : Fin (finrank ℝ E) → (E [⋀^Fin l]→L[ℝ] F) →L[ℝ] (E [⋀^Fin k]→L[ℝ] G) →L[ℝ] W :=
    fun i => (ContinuousLinearMap.compL ℝ _ _ _).flip (oneWedgeL E G k (f i)) ∘L B'
  have hT : ∀ i a c, T i a c = B' a (oneWedge (f i) c) := fun i a c => rfl
  have hda : ∀ v, Continuous fun x => fderiv ℝ a x v := fun v =>
    (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdv : ∀ w, Continuous fun x => fderiv ℝ v x w := fun w =>
    (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have e1 : ∀ x, B (extDeriv a x) (v x) = ε • ∑ i, T i (fderiv ℝ a x (b i)) (v x) := fun x => by
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_eq_sum_oneWedge b,
      _root_.map_sum, _root_.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => hB _ _ _
  have e2 : ∀ x, B' (a x) (extDeriv v x) = ∑ i, T i (a x) (fderiv ℝ v x (b i)) := fun x => by
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_eq_sum_oneWedge b,
      _root_.map_sum]
    exact Finset.sum_congr rfl fun i _ => rfl
  have hi : ∀ (i : Fin (finrank ℝ E)) {g : E → E [⋀^Fin l]→L[ℝ] F} {w : E → E [⋀^Fin k]→L[ℝ] G},
      Continuous g → HasCompactSupport g → Continuous w →
        Integrable (fun x => T i (g x) (w x)) μ := fun i g w hg hgc hw =>
    (hw.locallyIntegrable.locallyIntegrableOn univ).integrable_bilin (T i) hg hgc (subset_univ _)
  have hac' : ∀ v, HasCompactSupport fun x => fderiv ℝ a x v := fun v => hac.fderiv_apply ℝ v
  simp only [e1, e2]
  rw [integral_smul, integral_finsetSum _ fun i _ => hi i (hda _) (hac' _) hv.continuous,
    integral_finsetSum _ fun i _ => hi i ha.continuous hac (hdv _), ← smul_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg (ε • ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (hi i (hda _) (hac' _) hv.continuous) (hi i ha.continuous hac (hdv _))
    (hi i ha.continuous hac hv.continuous) (fun x _ => ha.differentiable one_ne_zero x)
    fun x _ => hv.differentiable one_ne_zero x

/-- **Integration by parts against vector-valued forms.** -/
theorem HasWeakExtDeriv.integral_bilin_extDeriv [CompleteSpace G]
    {v : E → E [⋀^Fin k]→L[ℝ] G} {η : E → E [⋀^Fin (k + 1)]→L[ℝ] G}
    (h : HasWeakExtDeriv U v η μ)
    (hB : ∀ (ℓ : E →L[ℝ] ℝ) (a : E [⋀^Fin l]→L[ℝ] F) (c : E [⋀^Fin k]→L[ℝ] G),
      B (oneWedge ℓ a) c = ε • B' a (oneWedge ℓ c))
    (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a) (haU : tsupport a ⊆ U) :
    ∫ x, B (extDeriv a x) (v x) ∂μ = -(ε • ∫ x, B' (a x) (η x) ∂μ) := by
  have := FiniteDimensional.proper_real E
  -- a cut-off function which is `1` on the support of `a`
  obtain ⟨χ, hχ, hχ1, hχr⟩ : ∃ χ : E → ℝ, IsTestFunction U χ ∧ (∀ x ∈ tsupport a, χ x = 1) ∧
      ∀ x, χ x ≤ 1 := by
    obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hac.isCompact h.isOpen haU
    obtain ⟨χ, hχ, hχr, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
      isOpen_interior.isClosed_compl (isClosed_tsupport a) (disjoint_compl_left_iff_subset.2 hKL)
    have hsub : tsupport χ ⊆ L := closure_minimal (fun x hx => interior_subset (by
      by_contra hcon
      exact hx ((hχ0 x).1 hcon))) hL.isClosed
    exact ⟨χ, ⟨hχ, hL.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hLU⟩,
      fun x hx => (hχ1 x).1 hx, fun x => (hχr ⟨x, rfl⟩).2⟩
  have hχd : ∀ x ∈ tsupport a, fderiv ℝ χ x = 0 := fun x hx =>
    IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y => (hχr y).trans_eq (hχ1 x hx).symm)
  obtain ⟨hw, hi1, hi2⟩ := h.testFunction_smul hχ
  set v₁ : E → E [⋀^Fin k]→L[ℝ] G := fun x => χ x • v x
  set η₁ : E → E [⋀^Fin (k + 1)]→L[ℝ] G := fun x => oneWedge (fderiv ℝ χ x) (v x) + χ x • η x
  have hda : tsupport (extDeriv a) ⊆ tsupport a := tsupport_extDeriv_subset a
  have hdac : Continuous (extDeriv a) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F).continuous.comp
      (ha.continuous_fderiv one_ne_zero)
  have hdas : HasCompactSupport (extDeriv a) := hac.of_isClosed_subset (isClosed_tsupport _) hda
  have e1 : ∫ x, B (extDeriv a x) (v x) ∂μ = ∫ x, B (extDeriv a x) (v₁ x) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport a
    · simp only [v₁, hχ1 x hx, one_smul]
    · simp only [image_eq_zero_of_notMem_tsupport fun hx' => hx (hda hx'), _root_.map_zero,
        _root_.zero_apply]
  have e2 : ∫ x, B' (a x) (η x) ∂μ = ∫ x, B' (a x) (η₁ x) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport a
    · simp only [η₁, hχ1 x hx, hχd x hx, one_smul, ContinuousAlternatingMap.zero_oneWedge,
        zero_add]
    · simp only [image_eq_zero_of_notMem_tsupport hx, _root_.map_zero, _root_.zero_apply]
  -- the formula for the mollifications, and the limit
  let β : ℕ → ContDiffBump (0 : E) := fun k =>
    ⟨1 / (k + 1 : ℝ) / 2, 1 / (k + 1 : ℝ), by positivity, half_lt_self (by positivity)⟩
  have hβ : Tendsto (fun k => (β k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have key : ∀ {m : ℕ} {u : E → E [⋀^Fin m]→L[ℝ] G}, Integrable u μ →
      (∀ j, LocallyIntegrableOn ((β j).mollify μ u) univ μ) ∧ ∀ K ⊆ univ, IsCompact K →
        Tendsto (fun j => ∫⁻ x in K, ‖(β j).mollify μ u x - u x‖ₑ ∂μ) atTop (𝓝 0) := by
    refine fun {m u} hu => ⟨fun j => ((β j).contDiff_mollify
      hu.locallyIntegrable).continuous.locallyIntegrable.locallyIntegrableOn univ, fun K _ _ => ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ContDiffBump.tendsto_lintegral_mollify_sub hβ hu) (fun _ => zero_le)
        fun j => setLIntegral_le_lintegral _ _
  have h1 := tendsto_integral_bilin B hdac hdas (subset_univ _) (key hi1).1
    hw.locallyIntegrableOn (key hi1).2
  have h2 := tendsto_integral_bilin B' ha.continuous hac (subset_univ _) (key hi2).1
    hw.locallyIntegrableOn_deriv (key hi2).2
  rw [e1, e2]
  refine tendsto_nhds_unique h1 ((h2.const_smul ε).neg.congr fun j => ?_)
  rw [integral_bilin_extDeriv_of_contDiff hB ha hac
    (((β j).contDiff_mollify hi1.locallyIntegrable).of_le (by simp))]
  simp only [hw.extDeriv_mollify (β j)]
