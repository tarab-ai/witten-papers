/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Lipschitz
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Trace

/-!
# Partial integration with a Lipschitz function

For a Lipschitz function `φ` with compact support in the open set `O` and a vector field `η` of
class `C^1` on `O`, `∫_O dφ(η) = -∫_O φ tr dη`. No boundary and no regularity of `O` occur, because
the support of `φ` is compact.

## Main statements

* `exists_lipschitzWith_of_tsupport_subset`: a function that is locally Lipschitz on `O`, with
  compact support in `O`, is Lipschitz.
* `LipschitzWith.integral_fderiv_apply_eq`: the partial integration.
-/

open Set Filter MeasureTheory Module
open scoped Topology NNReal Manifold

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {O : Set E} {φ : E → ℝ}

/-- A test function on `O` that is `1` near a compact subset of `O`. -/
theorem IsCompact.exists_isTestFunction_eq_one {K : Set E} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) : ∃ χ : E → ℝ, IsTestFunction O χ ∧ ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  have := FiniteDimensional.proper_real E
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨χ, h1, h2, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E) (n := ⊤) hK.isClosed hKL
  have h4 : tsupport χ ⊆ L := closure_minimal (fun x hx => by_contra fun h => hx (h2 x h))
    hL.isClosed
  exact ⟨χ, ⟨χ.contMDiff.contDiff, hL.of_isClosed_subset (isClosed_tsupport _) h4, h4.trans hLO⟩,
    h1⟩

/-- **A locally Lipschitz function with compact support in an open set is Lipschitz.** Outside of
the open set the function is `0`. -/
theorem exists_lipschitzWith_of_tsupport_subset (hO : IsOpen O) (hφ : LocallyLipschitzOn O φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ O) : ∃ C, LipschitzWith C φ := by
  obtain ⟨χ, h1, h2⟩ := hc.isCompact.exists_isTestFunction_eq_one hO hs
  obtain ⟨C, hC⟩ := h1.exists_lipschitzWith_mul hO hφ
  refine ⟨C, ?_⟩
  convert hC using 1
  funext x
  by_cases hx : x ∈ tsupport φ
  · rw [h2.self_of_nhdsSet x hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- A vector field of class `C^1` on `O`, changed outside of a neighbourhood of a compact set `K`
to a field of class `C^1` with compact support on the whole space. -/
private theorem exists_contDiff_eventuallyEq {K : Set E} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) {η : E → E} (hη : ContDiffOn ℝ 1 η O) :
    ∃ ζ : E → E, ContDiff ℝ 1 ζ ∧ HasCompactSupport ζ ∧ ∀ x ∈ K, ζ =ᶠ[𝓝 x] η := by
  obtain ⟨χ, h1, h2⟩ := hK.exists_isTestFunction_eq_one hO hKO
  refine ⟨fun x => χ x • η x, ?_, h1.hasCompactSupport.smul_right, fun x hx => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ O
    · exact ((h1.contDiff.of_le (by simp)).contDiffAt).smul (hη.contDiffAt (hO.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (h1.tsupport_subset h)]
        with y hy
      rw [hy, Pi.zero_apply, zero_smul]
  · filter_upwards [eventually_nhdsSet_iff_forall.1 h2 x hx] with y hy
    rw [hy, one_smul]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_eq_zero_of_notMem_tsupport {x : E} (hx : x ∉ tsupport φ) :
    fderiv ℝ φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)

/-- The derivative of a Lipschitz function with compact support, applied to a continuous vector
field, is integrable. -/
theorem LipschitzWith.integrableOn_fderiv_apply {C : ℝ≥0} (hφ : LipschitzWith C φ)
    (hc : HasCompactSupport φ) (hO : IsOpen O) (hs : tsupport φ ⊆ O) {η : E → E}
    (hη : ContinuousOn η O) : IntegrableOn (fun y => fderiv ℝ φ y (η y)) O μ := by
  have h0 : ∀ y ∉ tsupport φ, fderiv ℝ φ y (η y) = 0 := fun y hy => by
    rw [fderiv_eq_zero_of_notMem_tsupport hy, _root_.zero_apply]
  obtain ⟨B, hB⟩ := hc.isCompact.exists_bound_of_continuousOn (hη.mono hs)
  have hK : MeasurableSet (tsupport φ) := (isClosed_tsupport _).measurableSet
  have h1 : IntegrableOn (fun y => fderiv ℝ φ y (η y)) (tsupport φ) μ := by
    refine Integrable.mono' (g := fun _ => C * B)
      (integrableOn_const hc.isCompact.measure_lt_top.ne) ?_ ?_
    · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((measurable_fderiv ℝ φ).aestronglyMeasurable.prodMk
          ((hη.mono hs).aestronglyMeasurable hK))
    · filter_upwards [ae_restrict_mem hK] with y hy
      exact (ContinuousLinearMap.le_of_opNorm_le _ (norm_fderiv_le_of_lipschitz ℝ hφ) _).trans
        (by gcongr; exact hB y hy)
  exact h1.of_forall_sdiff_eq_zero hO.measurableSet fun y hy => h0 y hy.2

/-- **Partial integration**: `∫ dφ(η) = -∫ φ tr dη` for a Lipschitz function `φ` with compact
support in the open set `O` and a vector field `η` of class `C^1` on `O`. -/
theorem LipschitzWith.integral_fderiv_apply_eq {C : ℝ≥0} (hφ : LipschitzWith C φ)
    (hc : HasCompactSupport φ) (hO : IsOpen O) (hs : tsupport φ ⊆ O) {η : E → E}
    (hη : ContDiffOn ℝ 1 η O) :
    ∫ y in O, fderiv ℝ φ y (η y) ∂μ =
      -∫ y in O, φ y * LinearMap.trace ℝ E (fderiv ℝ η y) ∂μ := by
  obtain ⟨ζ, h1, h2, h3⟩ := exists_contDiff_eventuallyEq hc.isCompact hO hs hη
  -- replace `η` by a field with compact support on the whole space
  have e1 : ∫ y in O, fderiv ℝ φ y (η y) ∂μ = ∫ y, fderiv ℝ φ y (ζ y) ∂μ := by
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) fun y hy => ?_)
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ tsupport φ
      · simp only [(h3 y hy).self_of_nhds]
      · simp [fderiv_eq_zero_of_notMem_tsupport hy]
    · rw [fderiv_eq_zero_of_notMem_tsupport fun h => hy (hs h), _root_.zero_apply]
  have e2 : ∫ y in O, φ y * LinearMap.trace ℝ E (fderiv ℝ η y) ∂μ =
      ∫ y, φ y * LinearMap.trace ℝ E (fderiv ℝ ζ y) ∂μ := by
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) fun y hy => ?_)
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ tsupport φ
      · simp only [(h3 y hy).fderiv_eq]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hs h), zero_mul]
  rw [e1, e2]
  -- the coordinates of the field
  set b := finBasis ℝ E
  let c : Fin (finrank ℝ E) → E →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  have hcζ : ∀ i, ContDiff ℝ 1 fun y => c i (ζ y) := fun i => (c i).contDiff.comp h1
  have hcc : ∀ i, HasCompactSupport fun y => c i (ζ y) := fun i =>
    h2.comp_left (g := c i) (map_zero _)
  have hd : Differentiable ℝ ζ := h1.differentiable one_ne_zero
  have key : ∀ i, ∫ y, fderiv ℝ φ y (b i) * c i (ζ y) ∂μ =
      -∫ y, φ y * c i (fderiv ℝ ζ y (b i)) ∂μ := by
    intro i
    obtain ⟨D, hD⟩ := (hcζ i).lipschitzWith_of_hasCompactSupport (hcc i) one_ne_zero
    have h4 := integral_lineDeriv_mul_eq (μ := μ) hφ hD (hcc i) (b i)
    have h5 : ∫ y, lineDeriv ℝ φ y (b i) * c i (ζ y) ∂μ =
        ∫ y, fderiv ℝ φ y (b i) * c i (ζ y) ∂μ :=
      integral_congr_ae (hφ.ae_differentiableAt.mono fun y hy => by
        simp only [hy.lineDeriv_eq_fderiv])
    rw [← h5, h4, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h6 : HasFDerivAt (fun y => c i (ζ y)) (c i ∘L fderiv ℝ ζ y) y :=
      (c i).hasFDerivAt.comp y (hd y).hasFDerivAt
    simp only
    rw [h6.differentiableAt.lineDeriv_eq_fderiv, h6.fderiv, map_neg,
      ContinuousLinearMap.comp_apply]
    ring
  have h7 : ∀ y, fderiv ℝ φ y (ζ y) = ∑ i, fderiv ℝ φ y (b i) * c i (ζ y) := fun y => by
    conv_lhs => rw [← b.sum_repr (ζ y), map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
  have h8 : ∀ y, φ y * LinearMap.trace ℝ E (fderiv ℝ ζ y) =
      ∑ i, φ y * c i (fderiv ℝ ζ y (b i)) := fun y => by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    rfl
  simp only [h7, h8]
  have hint1 : ∀ i, Integrable (fun y => fderiv ℝ φ y (b i) * c i (ζ y)) μ := fun i => by
    have := (hφ.integrableOn_fderiv_apply μ hc isOpen_univ (subset_univ _)
      (η := fun y => c i (ζ y) • b i) ((hcζ i).continuous.smul continuous_const).continuousOn)
    rw [integrableOn_univ] at this
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only
    rw [map_smul, smul_eq_mul, mul_comm]
  have hint2 : ∀ i, Integrable (fun y => φ y * c i (fderiv ℝ ζ y (b i))) μ := fun i =>
    (hφ.continuous.mul ((c i).continuous.comp ((h1.continuous_fderiv one_ne_zero).clm_apply
      continuous_const))).integrable_of_hasCompactSupport hc.mul_right
  rw [integral_finsetSum _ fun i _ => hint1 i, integral_finsetSum _ fun i _ => hint2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => key i
