/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sobolev.WeakFDeriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Closed sets of codimension two are removable for weak derivatives

Let `S` be a closed set such that the tube of radius `ε` around `S` has, inside every compact set,
measure at most `C ε²` (`HasQuadraticTubes S μ`). If `u` is square integrable on compact sets, `u'`
is locally integrable, and `u'` is the weak derivative of `u` outside `S`, then it is the weak
derivative everywhere (`HasWeakFDeriv.of_diff`, `HasWeakFDeriv.of_compl`).

Linear subspaces of codimension at least two have quadratic tubes
(`Submodule.hasQuadraticTubes`), and so have finite unions of sets with this property. For
codimension one the statement is false: a step function has derivative zero outside one point.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [MeasurableSpace E]

/-! ### Sets with small tubes -/

/-- Inside every compact set the tube of radius `ε ≤ 1` around `S` has measure at most `C ε²`. This
holds for submanifolds of codimension at least two. -/
def HasQuadraticTubes (S : Set E) (μ : Measure E) : Prop :=
  ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    μ (K ∩ thickening ε S) ≤ C * ENNReal.ofReal (ε ^ 2)

namespace HasQuadraticTubes

variable {S T : Set E} {μ : Measure E}

omit [NormedSpace ℝ E] in
theorem empty : HasQuadraticTubes (∅ : Set E) μ := fun _ _ => ⟨0, fun ε _ _ => by simp⟩

omit [NormedSpace ℝ E] in
theorem mono (h : HasQuadraticTubes T μ) (hST : S ⊆ T) : HasQuadraticTubes S μ := fun K hK =>
  (h K hK).imp fun _ hC ε h0 h1 => (measure_mono (inter_subset_inter_right _
    (thickening_subset_of_subset ε hST))).trans (hC ε h0 h1)

omit [NormedSpace ℝ E] in
theorem union (hS : HasQuadraticTubes S μ) (hT : HasQuadraticTubes T μ) :
    HasQuadraticTubes (S ∪ T) μ := by
  intro K hK
  obtain ⟨C, hC⟩ := hS K hK
  obtain ⟨C', hC'⟩ := hT K hK
  refine ⟨C + C', fun ε h0 h1 => ?_⟩
  rw [thickening_union, inter_union_distrib_left, ENNReal.coe_add, add_mul]
  exact (measure_union_le _ _).trans (add_le_add (hC ε h0 h1) (hC' ε h0 h1))

omit [NormedSpace ℝ E] in
theorem biUnion {ι : Type*} {s : Set ι} (hs : s.Finite) {S : ι → Set E}
    (h : ∀ i ∈ s, HasQuadraticTubes (S i) μ) : HasQuadraticTubes (⋃ i ∈ s, S i) μ := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using empty
  | insert _ _ ih =>
    rw [biUnion_insert]
    exact (h _ (mem_insert _ _)).union (ih fun i hi => h i (mem_insert_of_mem _ hi))

omit [NormedSpace ℝ E] in
/-- A set with quadratic tubes has measure zero in every compact set. -/
theorem measure_inter_eq_zero (h : HasQuadraticTubes S μ) {K : Set E} (hK : IsCompact K) :
    μ (K ∩ S) = 0 := by
  obtain ⟨C, hC⟩ := h K hK
  have h1 : Tendsto (fun k : ℕ => (C : ℝ≥0∞) * ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ 2)) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h2) (Or.inr ENNReal.coe_ne_top)
  refine le_antisymm (ge_of_tendsto' h1 fun k => ?_) zero_le
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  refine (measure_mono (inter_subset_inter_right _ (self_subset_thickening hk S))).trans
    (hC _ hk ?_)
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

omit [NormedSpace ℝ E] in
/-- Translations of sets with quadratic tubes. -/
theorem vadd [BorelSpace E] [μ.IsAddLeftInvariant] (h : HasQuadraticTubes S μ) (a : E) :
    HasQuadraticTubes ((fun x => a + x) '' S) μ := by
  intro K hK
  obtain ⟨C, hC⟩ := h ((fun x => a + x) ⁻¹' K)
    ((Homeomorph.addLeft a).isCompact_preimage.2 hK)
  refine ⟨C, fun ε h0 h1 => ?_⟩
  rw [← measure_preimage_add μ a]
  have h2 : (fun x => a + x) ⁻¹' (K ∩ thickening ε ((fun x => a + x) '' S)) ⊆
      (fun x => a + x) ⁻¹' K ∩ thickening ε S := by
    rintro x ⟨hxK, hx⟩
    obtain ⟨y, ⟨z, hz, rfl⟩, hxy⟩ := mem_thickening_iff.1 hx
    exact ⟨hxK, mem_thickening_iff.2 ⟨z, hz, by simpa using hxy⟩⟩
  exact (measure_mono h2).trans (hC ε h0 h1)

end HasQuadraticTubes

/-- Linear subspaces of codimension at least two have quadratic tubes. -/
theorem Submodule.hasQuadraticTubes [BorelSpace E] [FiniteDimensional ℝ E] (V : Submodule ℝ E)
    (hV : 2 ≤ Module.finrank ℝ (E ⧸ V)) (μ : Measure E) [μ.IsAddHaarMeasure] :
    HasQuadraticTubes (V : Set E) μ := by
  intro K hK
  obtain ⟨W, hW⟩ := V.exists_isCompl
  have hWd : 2 ≤ Module.finrank ℝ W := hV.trans (V.quotientEquivOfIsCompl W hW).finrank_eq.le
  let e : (V × W) ≃L[ℝ] E := (V.prodEquivOfIsCompl W hW).toContinuousLinearEquiv
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set A := ‖(e.symm : E →L[ℝ] V × W)‖
  have hA (x : E) : ‖e.symm x‖ ≤ A * ‖x‖ := (e.symm : E →L[ℝ] V × W).le_opNorm x
  set M : Set E := e '' closedBall 0 (A * max R 1)
  have hM : μ M < ∞ := ((isCompact_closedBall _ _).image e.continuous).measure_lt_top
  refine ⟨(μ M).toNNReal, fun ε h0 h1 => ?_⟩
  -- the linear map which multiplies the directions of `W` by `ε`
  let f : V × W →ₗ[ℝ] V × W := LinearMap.prodMap LinearMap.id (ε • LinearMap.id)
  let g : E →ₗ[ℝ] E := (e.toLinearEquiv : V × W →ₗ[ℝ] E) ∘ₗ f ∘ₗ
    (e.toLinearEquiv.symm : E →ₗ[ℝ] V × W)
  have hdet : LinearMap.det g = ε ^ Module.finrank ℝ W := by
    rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul,
      LinearMap.det_id, mul_one]
  have hsub : K ∩ thickening ε (V : Set E) ⊆ g '' M := by
    rintro x ⟨hxK, hxV⟩
    obtain ⟨v, hv, hxv⟩ := mem_thickening_iff.1 hxV
    have h2 : (e.symm v).2 = 0 := (V.prodEquivOfIsCompl_symm_apply_snd_eq_zero W hW).2 hv
    have h3 : ‖(e.symm x).2‖ ≤ A * ε := by
      have h4 : (e.symm x).2 = (e.symm (x - v)).2 := by
        rw [_root_.map_sub, Prod.snd_sub, h2, sub_zero]
      rw [h4]
      refine (norm_snd_le _).trans ((hA _).trans ?_)
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hxv.le (norm_nonneg _)
    refine ⟨e ((e.symm x).1, ε⁻¹ • (e.symm x).2), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      constructor
      · exact (norm_fst_le (e.symm x)).trans ((hA x).trans (mul_le_mul_of_nonneg_left
          ((hR x hxK).trans (le_max_left _ _)) (norm_nonneg _)))
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le]
        calc ε⁻¹ * ‖(e.symm x).2‖ ≤ ε⁻¹ * (A * ε) :=
              mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 h0.le)
          _ = A * 1 := by field_simp
          _ ≤ A * max R 1 := mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
    · change e (f (e.symm (e ((e.symm x).1, ε⁻¹ • (e.symm x).2)))) = x
      rw [e.symm_apply_apply]
      change e ((e.symm x).1, ε • ε⁻¹ • (e.symm x).2) = x
      rw [smul_inv_smul₀ h0.ne']
      exact e.apply_symm_apply x
  refine (measure_mono hsub).trans ?_
  rw [Measure.addHaar_image_linearMap, hdet, ENNReal.coe_toNNReal hM.ne, mul_comm]
  gcongr
  rw [abs_of_nonneg (pow_nonneg h0.le _)]
  exact pow_le_pow_of_le_one h0.le h1 hWd

/-! ### Removable sets -/

namespace HasWeakFDeriv

variable [BorelSpace E] [FiniteDimensional ℝ E] {S U : Set E} {u : E → F} {u' : E → E →L[ℝ] F}
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The cut-off function of the tube of radius `ε` around `S`: zero at distance at most `ε`, one at
distance at least `2 ε`. -/
private noncomputable def tubeCut (S : Set E) (ε : ℝ) (x : E) : ℝ :=
  min (max (infDist x S / ε - 1) 0) 1

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem lipschitzWith_tubeCut (S : Set E) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal ε⁻¹) (tubeCut S ε) := by
  refine LipschitzWith.min_const (LipschitzWith.max_const (LipschitzWith.of_dist_le_mul
    fun x y => ?_) 0) 1
  have h1 := (lipschitz_infDist_pt S).dist_le_mul x y
  rw [NNReal.coe_one, one_mul] at h1
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hε.le), Real.dist_eq,
    show infDist x S / ε - 1 - (infDist y S / ε - 1) = ε⁻¹ * (infDist x S - infDist y S) by ring,
    abs_mul, abs_of_pos (inv_pos.2 hε)]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hε.le)

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem tubeCut_mem (S : Set E) (ε : ℝ) (x : E) : 0 ≤ tubeCut S ε x ∧ tubeCut S ε x ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem tubeCut_eq_zero {ε : ℝ} (hε : 0 < ε) {x : E} (h : infDist x S ≤ ε) :
    tubeCut S ε x = 0 := by
  have h1 : infDist x S / ε - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hε]
    exact h
  rw [tubeCut, max_eq_right h1, min_eq_left zero_le_one]

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem tubeCut_eq_one {ε : ℝ} (hε : 0 < ε) {x : E} (h : 2 * ε ≤ infDist x S) :
    tubeCut S ε x = 1 := by
  have h1 : 1 ≤ infDist x S / ε - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hε]
    linarith
  rw [tubeCut, min_eq_right (h1.trans (le_max_left _ _))]

/-- **Removable sets**: a closed set with quadratic tubes is removable for the weak derivative of a
function which is square integrable on compact sets, if the derivative outside the set is locally
integrable. -/
theorem of_diff (h : HasWeakFDeriv (U \ S) u u' μ) (hU : IsOpen U) (hS : IsClosed S)
    (hT : HasQuadraticTubes S μ) (hu : ∀ K ⊆ U, IsCompact K → MemLp u 2 (μ.restrict K))
    (hu' : LocallyIntegrableOn u' U μ) : HasWeakFDeriv U u u' μ := by
  have := FiniteDimensional.proper_real E
  rcases S.eq_empty_or_nonempty with rfl | hSn
  · simpa using h
  have hul : LocallyIntegrableOn u U μ := by
    rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro K hKU hK
    have hfin : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact (hu K hKU hK).integrable one_le_two
  refine hasWeakFDeriv_iff.2 ⟨hU, hul, hu', fun φ hφ => ?_⟩
  set K := tsupport φ
  have hK : IsCompact K := hφ.hasCompactSupport.isCompact
  set ν := μ.restrict K with hν
  have hfin : IsFiniteMeasure ν := ⟨by simpa [hν] using hK.measure_lt_top⟩
  have huν : MemLp u 2 ν := hu K hφ.tsupport_subset hK
  have huν1 : Integrable u ν := huν.integrable one_le_two
  have huν' : Integrable u' ν := hu'.integrableOn_compact_subset hφ.tsupport_subset hK
  obtain ⟨B, hB⟩ := hφ.contDiff.continuous.bounded_above_of_compact_support hφ.hasCompactSupport
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hdφ : Continuous (fderiv ℝ φ) := hφ.contDiff.continuous_fderiv (by simp)
  have I1 : Integrable (fun x => (fderiv ℝ φ x).smulRight (u x)) ν :=
    (hul.integrable_smulRight hφ).restrict
  -- the cut-off functions
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) / 3
  have hε (k : ℕ) : 0 < ε k := by positivity
  have hε1 (k : ℕ) : 3 * ε k ≤ 1 := by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    change 3 * (1 / ((k : ℝ) + 1) / 3) ≤ 1
    linarith
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 3
    rwa [zero_div] at h1
  set ρ : ℕ → E → ℝ := fun k => tubeCut S (ε k)
  have hρL (k : ℕ) : LipschitzWith (Real.toNNReal (ε k)⁻¹) (ρ k) := lipschitzWith_tubeCut S (hε k)
  have hρ1 (k : ℕ) (x : E) : ‖ρ k x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (tubeCut_mem S _ x).1]
    exact (tubeCut_mem S _ x).2
  have hρ (x : E) (hx : x ∉ S) : ∀ᶠ k in atTop, ρ k x = 1 := by
    have h1 : 0 < infDist x S := (hS.notMem_iff_infDist_pos hSn).1 hx
    filter_upwards [hε0.eventually (gt_mem_nhds (half_pos h1))] with k hk
    exact tubeCut_eq_one (hε k) (by linarith)
  -- the tubes
  set T : ℕ → Set E := fun k => thickening (3 * ε k) S
  have hTm (k : ℕ) : MeasurableSet (T k) := isOpen_thickening.measurableSet
  obtain ⟨C, hC⟩ := hT K hK
  have hTν (k : ℕ) : ν (T k) ≤ C * ENNReal.ofReal ((3 * ε k) ^ 2) := by
    rw [hν, Measure.restrict_apply (hTm k), inter_comm]
    exact hC _ (by have := hε k; positivity) (hε1 k)
  have hT0 : Tendsto (fun k => ν (T k)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => (3 * ε k) ^ 2) atTop (𝓝 0) := by
      simpa using (hε0.const_mul 3).pow 2
    have h3 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h2)
      (Or.inr (ENNReal.coe_ne_top (r := C)))
    rw [ENNReal.ofReal_zero, mul_zero] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) hTν
  have hSν : ∀ᵐ x ∂ν, x ∉ S := by
    rw [ae_iff, hν, Measure.restrict_apply (by simpa using hS.measurableSet), inter_comm]
    simpa using hT.measure_inter_eq_zero hK
  have hdρ (k : ℕ) (x : E) (hx : x ∉ T k) : fderiv ℝ (ρ k) x = 0 := by
    have h1 : 3 * ε k ≤ infDist x S := by
      rw [← not_lt]
      exact fun h2 => hx ((mem_thickening_iff_infDist_lt hSn).2 h2)
    have h2 : ρ k =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(continuous_infDist_pt S).continuousAt.eventually
        (lt_mem_nhds (show 2 * ε k < infDist x S by linarith [hε k]))] with y hy
      exact tubeCut_eq_one (hε k) hy.le
    rw [h2.fderiv_eq]
    exact fderiv_const_apply _
  -- the three integrals
  have L1 : Tendsto (fun k => ∫ x, (φ x * ρ k x) • u' x ∂ν) atTop (𝓝 (∫ x, φ x • u' x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => B * ‖u' x‖)
      (fun k => ((hφ.contDiff.continuous.mul (hρL k).continuous).aestronglyMeasurable).smul
        huν'.aestronglyMeasurable) (huν'.norm.const_mul B)
      (fun k => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_smul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa using mul_le_mul (hB x) (hρ1 k x) (norm_nonneg _) hB0
    · filter_upwards [hSν] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hρ x hx] with k hk
      rw [hk, mul_one]
  have L2 : Tendsto (fun k => ∫ x, ρ k x • (fderiv ℝ φ x).smulRight (u x) ∂ν) atTop
      (𝓝 (∫ x, (fderiv ℝ φ x).smulRight (u x) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖(fderiv ℝ φ x).smulRight (u x)‖)
      (fun k => (hρL k).continuous.aestronglyMeasurable.smul I1.aestronglyMeasurable) I1.norm
      (fun k => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hρ1 k x)
    · filter_upwards [hSν] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hρ x hx] with k hk
      rw [hk, one_smul]
  have hNb (k : ℕ) (x : E) : ‖φ x • (fderiv ℝ (ρ k) x).smulRight (u x)‖ ≤
      B * (ε k)⁻¹ * ‖u x‖ := by
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul (hB x) ?_ (norm_nonneg _) hB0) (norm_nonneg _)
    refine (norm_fderiv_le_of_lipschitz ℝ (hρL k)).trans_eq ?_
    exact Real.coe_toNNReal _ (inv_nonneg.2 (hε k).le)
  have I3 (k : ℕ) : Integrable (fun x => φ x • (fderiv ℝ (ρ k) x).smulRight (u x)) ν := by
    refine Integrable.mono' (huν1.norm.const_mul (B * (ε k)⁻¹)) ?_
      (Eventually.of_forall (hNb k))
    exact hφ.contDiff.continuous.aestronglyMeasurable.smul
      ((StrongDual.smulRightL ℝ E F).aestronglyMeasurable_comp₂
        (measurable_fderiv ℝ (ρ k)).aestronglyMeasurable huν.aestronglyMeasurable)
  have L3 : Tendsto (fun k => ∫ x, φ x • (fderiv ℝ (ρ k) x).smulRight (u x) ∂ν) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_eNorm_tendsto_zero]
    have h0 : Tendsto (fun k => eLpNorm u 2 (ν.restrict (T k))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((huν.tendsto_eLpNorm_restrict_zero one_le_two ENNReal.ofNat_ne_top).comp hT0)
        (fun _ => zero_le) fun k => le_iSup₂ (f := fun (s : Set E) (_ : ν s ≤ ν (T k)) =>
          eLpNorm u 2 (ν.restrict s)) (T k) le_rfl
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (3 * B) * (C : ℝ≥0∞) ^ (1 / 2 : ℝ)) h0
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)))
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun k => ?_
    calc ‖∫ x, φ x • (fderiv ℝ (ρ k) x).smulRight (u x) ∂ν‖ₑ
        ≤ ∫⁻ x, ‖φ x • (fderiv ℝ (ρ k) x).smulRight (u x)‖ₑ ∂ν :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x, (T k).indicator (fun x => ENNReal.ofReal (B * (ε k)⁻¹) * ‖u x‖ₑ) x ∂ν := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ T k
          · rw [indicator_of_mem hx, ← ofReal_norm, ← ofReal_norm (u x),
              ← ENNReal.ofReal_mul (mul_nonneg hB0 (inv_nonneg.2 (hε k).le))]
            exact ENNReal.ofReal_le_ofReal (hNb k x)
          · have h2 : φ x • (fderiv ℝ (ρ k) x).smulRight (u x) = 0 := by
              rw [hdρ k x hx]
              ext v
              simp
            rw [h2, eNorm_zero]
            exact zero_le
      _ = ENNReal.ofReal (B * (ε k)⁻¹) * eLpNorm u 1 (ν.restrict (T k)) := by
          rw [lintegral_indicator (hTm k), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            eLpNorm_one_eq_lintegral_eNorm huν.aestronglyMeasurable.restrict]
      _ ≤ ENNReal.ofReal (B * (ε k)⁻¹) * (eLpNorm u 2 (ν.restrict (T k)) *
            ((C : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal (3 * ε k))) := by
          gcongr
          refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
            huν.aestronglyMeasurable.restrict).trans ?_
          gcongr
          rw [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofNat,
            show (1 / 1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
          refine (ENNReal.rpow_le_rpow (hTν k) (by norm_num)).trans_eq ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq (by have := hε k; positivity)]
      _ = ENNReal.ofReal (3 * B) * (C : ℝ≥0∞) ^ (1 / 2 : ℝ) *
            eLpNorm u 2 (ν.restrict (T k)) := by
          have h2 : ENNReal.ofReal (3 * B) =
              ENNReal.ofReal (B * (ε k)⁻¹) * ENNReal.ofReal (3 * ε k) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hB0 (inv_nonneg.2 (hε k).le))]
            congr 1
            field_simp [(hε k).ne']
          rw [h2]
          ring
  -- the equation for the cut-off functions
  have hoff {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G)
      (hf : ∀ x ∉ K, f x = 0) : ∫ x, f x ∂ν = ∫ x, f x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hf
  have hφ0 (x : E) (hx : x ∉ K) : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hdφ0 (x : E) (hx : x ∉ K) : fderiv ℝ φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h1 => hx (tsupport_fderiv_subset ℝ h1)
  have key (k : ℕ) : ∫ x, (φ x * ρ k x) • u' x ∂ν =
      -(∫ x, ρ k x • (fderiv ℝ φ x).smulRight (u x) ∂ν +
        ∫ x, φ x • (fderiv ℝ (ρ k) x).smulRight (u x) ∂ν) := by
    obtain ⟨c, hc⟩ := hφ.exists_lipschitzWith_mul hU (hρL k).locallyLipschitz.locallyLipschitzOn
    have hsub : tsupport (fun x => φ x * ρ k x) ⊆ U \ S := by
      refine fun x hx => ⟨hφ.tsupport_subset (tsupport_mul_subset_left hx), fun hxS => ?_⟩
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
      filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening (hε k) S hxS)] with y hy
      change φ y * ρ k y = 0
      rw [show ρ k y = 0 from
        tubeCut_eq_zero (hε k) ((mem_thickening_iff_infDist_lt hSn).1 hy).le, mul_zero]
    have h1 := h.integral_lipschitz hc hφ.hasCompactSupport.mul_right hsub
    have I2 : Integrable (fun x => ρ k x • (fderiv ℝ φ x).smulRight (u x)) ν :=
      I1.mono ((hρL k).continuous.aestronglyMeasurable.smul I1.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hρ1 k x))
    rw [hoff _ fun x hx => by rw [hφ0 x hx, zero_mul, zero_smul], h1, ← integral_add I2 (I3 k),
      hoff _ fun x hx => by rw [hφ0 x hx, hdφ0 x hx, zero_smul, add_zero]; ext v; simp]
    refine congrArg Neg.neg (integral_congr_ae ?_)
    filter_upwards [(hρL k).ae_differentiableAt (μ := μ)] with x hx
    rw [fderiv_fun_mul (hφ.contDiff.differentiable (by simp) x) hx]
    ext v
    simp [add_smul, smul_smul, add_comm]
  have hfinal := tendsto_nhds_unique L1 (((L2.add L3).neg).congr fun k => (key k).symm)
  rw [add_zero, hoff _ fun x hx => by rw [hφ0 x hx, zero_smul],
    hoff _ fun x hx => by rw [hdφ0 x hx]; ext v; simp] at hfinal
  exact hfinal

/-- Removable sets, on the whole space. -/
theorem of_compl (h : HasWeakFDeriv Sᶜ u u' μ) (hS : IsClosed S) (hT : HasQuadraticTubes S μ)
    (hu : ∀ K, IsCompact K → MemLp u 2 (μ.restrict K)) (hu' : LocallyIntegrable u' μ) :
    HasWeakFDeriv univ u u' μ :=
  of_diff (compl_eq_univ_sdiff S ▸ h) isOpen_univ hS hT (fun K _ hK => hu K hK)
    (locallyIntegrableOn_univ.2 hu')

end HasWeakFDeriv

section examples

/-- On the line a point does not have quadratic tubes: its tube of radius `ε` has length `2 ε`. And
indeed the step function has derivative zero outside this point, but not on the line. -/
example : ¬ HasQuadraticTubes ({0} : Set ℝ) volume := by
  intro h
  obtain ⟨C, hC⟩ := h (closedBall 0 1) (isCompact_closedBall _ _)
  set ε : ℝ := 1 / (C + 1)
  have h0 : 0 < ε := by positivity
  have h1 : ε ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [NNReal.coe_nonneg C]
  have h2 := hC ε h0 h1
  rw [thickening_singleton, inter_eq_right.2 ((ball_subset_ball h1).trans ball_subset_closedBall),
    Real.volume_ball, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h3 : (C : ℝ) * ε ≤ 1 := by
    change (C : ℝ) * (1 / (C + 1)) ≤ 1
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  nlinarith

/-- In dimension at least two the function `x / ‖x‖`, which has no continuous extension to the
origin, is weakly differentiable on the whole space. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (hE : 2 ≤ Module.finrank ℝ E) :
    HasWeakFDeriv univ (fun x : E => ‖x‖⁻¹ • x) (fderiv ℝ fun x : E => ‖x‖⁻¹ • x) volume := by
  have := FiniteDimensional.completeSpace ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by lia)
  have hS : HasQuadraticTubes ({0} : Set E) volume := by
    have h1 := Submodule.hasQuadraticTubes (⊥ : Submodule ℝ E)
      (hE.trans_eq (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq.symm) volume
    simpa using h1
  have hc {x : E} (hx : x ≠ 0) : ContDiffAt ℝ 1 (fun x : E => ‖x‖⁻¹ • x) x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id
  refine (HasWeakFDeriv.of_contDiffOn (isOpen_compl_singleton (x := (0 : E)))
    fun x hx => (hc hx).contDiffWithinAt).of_compl isClosed_singleton hS (fun K hK => ?_) ?_
  · have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    refine MemLp.of_bound (C := 1) ?_ (Eventually.of_forall fun x => ?_)
    · exact (measurable_norm.inv.smul measurable_id).aestronglyMeasurable
    · rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
  · have h1 : LocallyIntegrable (fun x : E => 2 * ‖x‖⁻¹) volume := by
      refine fun x => ⟨ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds (by simp), Integrable.const_mul ?_ 2⟩
      refine (integrableOn_fun_norm_addHaar volume (f := fun t => t⁻¹)).2 ?_
      have h2 : IntegrableOn (fun t : ℝ => t ^ (Module.finrank ℝ E - 2)) (Ioo 0 (‖x‖ + 1)) :=
        ((continuous_pow _).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioo
      have h3 : Module.finrank ℝ E - 1 = Module.finrank ℝ E - 2 + 1 := by lia
      simp only [smul_eq_mul]
      rw [h3, pow_succ, mul_assoc, mul_inv_cancel₀ ht.1.ne', mul_one]
    refine h1.mono (measurable_fderiv ℝ _).aestronglyMeasurable ?_
    filter_upwards [show ∀ᵐ x : E, x ≠ 0 by simp [ae_iff]] with x hx
    have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hd : DifferentiableAt ℝ (fun x : E => ‖x‖) x :=
      (contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero
    have hi : HasFDerivAt (fun x : E => ‖x‖⁻¹) (-(‖x‖ ^ 2)⁻¹ • fderiv ℝ (fun x : E => ‖x‖) x) x :=
      (hasDerivAt_inv hx0).comp_hasFDerivAt x hd.hasFDerivAt
    have hu : HasFDerivAt (fun x : E => ‖x‖⁻¹ • x) _ x := hi.smul (hasFDerivAt_id x)
    rw [hu.fderiv]
    refine (norm_add_le _ _).trans ?_
    have h4 : ‖fderiv ℝ (fun x : E => ‖x‖) x‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (lipschitzWith_one_norm (E := E))
    have h5 : ‖‖x‖⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤ ‖x‖⁻¹ := by
      rw [norm_smul, norm_inv, norm_norm]
      exact mul_le_of_le_one_right (inv_nonneg.2 (norm_nonneg x)) ContinuousLinearMap.norm_id_le
    have h6 : ‖(-(‖x‖ ^ 2)⁻¹ • fderiv ℝ (fun x : E => ‖x‖) x).smulRight x‖ ≤ ‖x‖⁻¹ := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_neg, norm_inv, norm_pow,
        norm_norm]
      calc (‖x‖ ^ 2)⁻¹ * ‖fderiv ℝ (fun x : E => ‖x‖) x‖ * ‖x‖ ≤ (‖x‖ ^ 2)⁻¹ * 1 * ‖x‖ := by gcongr
        _ = ‖x‖⁻¹ := by field_simp
    rw [norm_mul, norm_inv, norm_norm, Real.norm_ofNat, two_mul]
    exact add_le_add h5 h6

end examples
