/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sobolev.WeakFDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The chain rule for weak derivatives, and the norm of a function

Let `u` have the weak derivative `u'` on the open set `U`.

## Main results

* `HasWeakFDeriv.comp_contDiff`: for `f` of class `C¹` with bounded derivative, `f ∘ u` has the weak
  derivative `x ↦ Df(u x) ∘ u' x`.
* `HasWeakFDeriv.norm`: for values in an inner product space, `‖u‖` has the weak derivative
  `⟪u, u' ·⟫ / ‖u‖`, which is zero where `u` is zero.
* `HasWeakFDeriv.exists_norm`: in particular `‖u‖` has a weak derivative which is bounded by `‖u'‖`
  at every point; here the scalars of the inner product may be real or complex.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Lemmas 7.5
  and 7.6 (real functions).
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal

/-- The real inner product `re ⟪x, y⟫` on an inner product space over `ℝ` or `ℂ` which already
carries the structure of a real normed space, compatible with the scalars `𝕜`. Mathlib's
`InnerProductSpace.rclikeToReal` defines the real structure by restriction of scalars; here the
given one is kept. Not an instance. -/
abbrev InnerProductSpace.restrictReal (𝕜 F : Type*) [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [i : NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] :
    InnerProductSpace ℝ F where
  __ := i
  inner x y := RCLike.re (inner 𝕜 x y)
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := 𝕜) x
  conj_inner_symm x y := by
    change RCLike.re (inner 𝕜 y x) = RCLike.re (inner 𝕜 x y)
    exact inner_re_symm (𝕜 := 𝕜) y x
  add_left x y z := by
    change RCLike.re (inner 𝕜 (x + y) z) = RCLike.re (inner 𝕜 x z) + RCLike.re (inner 𝕜 y z)
    rw [inner_add_left, _root_.map_add]
  smul_left x y r := by
    change RCLike.re (inner 𝕜 (r • x) y) = r * RCLike.re (inner 𝕜 x y)
    rw [← algebraMap_smul 𝕜 r x, inner_smul_left]
    simp

/-- The inner product `⟪x, y⟫` over `𝕜 = ℝ` or `ℂ` as a continuous map, bilinear over `ℝ`. -/
noncomputable def innerBilin (𝕜 F : Type*) [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] : F →L[ℝ] F →L[ℝ] 𝕜 :=
  (isBoundedBilinearMap_inner (𝕜 := 𝕜) (E := F)).toContinuousLinearMap

@[simp]
theorem innerBilin_apply {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] (x y : F) : innerBilin 𝕜 F x y = inner 𝕜 x y := rfl

/-- The linear form `⟪v, T ·⟫ / ‖v‖`, zero for `v = 0`, has at most the norm of `T`. -/
theorem norm_inv_smul_innerSL_comp_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (v : F) (T : E →L[ℝ] F) :
    ‖‖v‖⁻¹ • (innerSL ℝ v ∘L T)‖ ≤ ‖T‖ := by
  rw [norm_smul, norm_inv, norm_norm]
  calc ‖v‖⁻¹ * ‖innerSL ℝ v ∘L T‖ ≤ ‖v‖⁻¹ * (‖v‖ * ‖T‖) := by
        gcongr
        simpa using ContinuousLinearMap.opNorm_comp_le (innerSL ℝ v) T
    _ = (‖v‖⁻¹ * ‖v‖) * ‖T‖ := (mul_assoc _ _ _).symm
    _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right inv_mul_le_one (norm_nonneg _)
    _ = ‖T‖ := one_mul _

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {U : Set E} {u : E → F} {u' : E → E →L[ℝ] F} {μ : Measure E}
  [μ.IsAddHaarMeasure]

namespace HasWeakFDeriv

section comp

variable [CompleteSpace F] [CompleteSpace G]

/-- The chain rule for an integrable function with integrable derivative on the whole space. -/
private theorem comp_contDiff_of_integrable (h : HasWeakFDeriv univ u u' μ) (hu : Integrable u μ)
    (hu' : Integrable u' μ) {f : F → G} (hf : ContDiff ℝ 1 f) {C : ℝ}
    (hC : ∀ v, ‖fderiv ℝ f v‖ ≤ C) :
    HasWeakFDeriv univ (fun x => f (u x)) (fun x => fderiv ℝ f (u x) ∘L u' x) μ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hfl (v w : F) : ‖f v - f w‖ ≤ C * ‖v - w‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hC x) (mem_univ w) (mem_univ v)
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨β, -, hβ2, hβ⟩ := ContDiffBump.exists_seq (V := E) one_pos
  set w : ℕ → E → F := fun k => (β k).mollify μ u
  set w' : ℕ → E → E →L[ℝ] F := fun k => (β k).mollify μ u'
  have hw (k : ℕ) : ContDiff ℝ 1 (w k) := ((β k).contDiff_mollify hu.locallyIntegrable).of_le
    (by simp)
  have hwd (k : ℕ) : fderiv ℝ (w k) = w' k := h.fderiv_mollify (β k)
  have hw'c (k : ℕ) : Continuous (w' k) := hwd k ▸ (hw k).continuous_fderiv one_ne_zero
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := μ) hβ
    (Eventually.of_forall hβ2) hu.locallyIntegrable
  have hL := ContDiffBump.tendsto_eLpNorm_mollify_sub (μ := μ) hβ le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 hu)
  have hL' := ContDiffBump.tendsto_eLpNorm_mollify_sub (μ := μ) hβ le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 hu')
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0) := tendsto_const_nhds
  have hfk (k : ℕ) : HasWeakFDeriv univ (fun x => f (w k x)) (fun x => fderiv ℝ f (w k x) ∘L w' k x)
      μ := by
    refine (of_contDiff (hf.comp (hw k))).congr (fun x _ => rfl) fun x _ => ?_
    rw [fderiv_comp x (hf.differentiable one_ne_zero _) ((hw k).differentiable one_ne_zero x), hwd]
  have hm (g : E → F) (hg : AEStronglyMeasurable g μ) (g' : E → E →L[ℝ] F)
      (hg' : AEStronglyMeasurable g' μ) :
      AEStronglyMeasurable (fun x => fderiv ℝ f (g x) ∘L g' x) μ :=
    (ContinuousLinearMap.compL ℝ E F G).aestronglyMeasurable_comp₂
      (hdf.comp_aestronglyMeasurable hg) hg'
  refine of_tendsto_eLpNorm (l := atTop) le_rfl hfk (fun K _ _ => ?_) fun K _ _ => ?_
  · have h1 : Tendsto (fun k => ENNReal.ofReal C * eLpNorm (w k - u) 1 μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hL (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hzero h1 (fun _ => zero_le) fun k => ?_
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (Eventually.of_forall fun x => hfl _ _) 1)
    exact ((hf.continuous.comp (hw k).continuous).aestronglyMeasurable).sub
      (hf.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  · have h1 : Tendsto (fun k => ENNReal.ofReal C * eLpNorm (w' k - u') 1 μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hL' (Or.inr ENNReal.ofReal_ne_top)
    have h2 : Tendsto (fun k => eLpNorm ((fun x => fderiv ℝ f (w k x) ∘L u' x) -
        fun x => fderiv ℝ f (u x) ∘L u' x) 1 μ) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_sub_of_dominated one_ne_zero ENNReal.one_ne_top
        (b := fun x => C * ‖u' x‖)
        (fun k => hm _ (hw k).continuous.aestronglyMeasurable _ hu'.aestronglyMeasurable)
        (memLp_one_iff_integrable.2 (hu'.norm.const_mul C))
        (fun k => Eventually.of_forall fun x => ?_) ?_
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
      · filter_upwards [hlim] with x hx
        exact ((ContinuousLinearMap.compL ℝ E F G).flip (u' x)).continuous.tendsto _ |>.comp
          ((hdf.tendsto (u x)).comp hx)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hzero h3 (fun _ => zero_le) fun k => ?_
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have h4 : (fun x => fderiv ℝ f (w k x) ∘L w' k x) - (fun x => fderiv ℝ f (u x) ∘L u' x) =
        (fun x => fderiv ℝ f (w k x) ∘L (w' k - u') x) +
          ((fun x => fderiv ℝ f (w k x) ∘L u' x) - fun x => fderiv ℝ f (u x) ∘L u' x) := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, ContinuousLinearMap.comp_sub]
      abel
    rw [h4]
    refine (eLpNorm_add_le le_rfl).trans (add_le_add_left ?_ _)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (Eventually.of_forall fun x => ?_) 1
    · exact hm _ (hw k).continuous.aestronglyMeasurable _
        ((hw'c k).aestronglyMeasurable.sub hu'.aestronglyMeasurable)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

/-- **Chain rule**: for `f` of class `C¹` with bounded derivative the function `f ∘ u` has the weak
derivative `x ↦ Df(u x) ∘ u' x`. -/
theorem comp_contDiff (h : HasWeakFDeriv U u u' μ) {f : F → G} (hf : ContDiff ℝ 1 f) {C : ℝ}
    (hC : ∀ v, ‖fderiv ℝ f v‖ ≤ C) :
    HasWeakFDeriv U (fun x => f (u x)) (fun x => fderiv ℝ f (u x) ∘L u' x) μ := by
  refine of_locally h.isOpen fun x₀ hx₀ => ?_
  obtain ⟨r, hr, -, g, g', hg, hgi, hgi', hgu, hgu'⟩ := h.exists_integrable_eqOn_ball hx₀
  refine ⟨ball x₀ r, mem_ball_self hr, ((hg.comp_contDiff_of_integrable hgi hgi' hf hC).mono
    (subset_univ _) isOpen_ball).congr (fun x hx => ?_) fun x hx => ?_⟩
  · simp only [hgu hx]
  · simp only [hgu hx, hgu' hx]

end comp

section norm

variable [CompleteSpace F]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- The regularised norm `√(‖v‖² + ε²)` lies between `‖v‖` and `‖v‖ + ε`. -/
private theorem sqrt_norm_sq_add_mem (v : F) {ε : ℝ} (hε : 0 < ε) :
    ‖v‖ ≤ √(‖v‖ ^ 2 + ε ^ 2) ∧ √(‖v‖ ^ 2 + ε ^ 2) ≤ ‖v‖ + ε := by
  constructor
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))
  · rw [Real.sqrt_le_left (add_nonneg (norm_nonneg v) hε.le)]
    nlinarith [norm_nonneg v]

/-- **The norm of a function**: for values in a real inner product space, `‖u‖` has the weak
derivative `⟪u, u' ·⟫ / ‖u‖`. By the convention `0⁻¹ = 0` this is zero where `u` is zero. -/
theorem norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {u : E → F} {u' : E → E →L[ℝ] F} (h : HasWeakFDeriv U u u' μ) :
    HasWeakFDeriv U (fun x => ‖u x‖) (fun x => ‖u x‖⁻¹ • (innerSL ℝ (u x) ∘L u' x)) μ := by
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := Nat.one_div_pos_of_nat
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set f : ℕ → F → ℝ := fun k v => √(‖v‖ ^ 2 + ε k ^ 2)
  have hpos (k : ℕ) (v : F) : 0 < ‖v‖ ^ 2 + ε k ^ 2 := by have := hε k; positivity
  have hf (k : ℕ) : ContDiff ℝ 1 (f k) :=
    ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun v => (hpos k v).ne'
  have hdf (k : ℕ) (v : F) : fderiv ℝ (f k) v = (f k v)⁻¹ • innerSL ℝ v := by
    have h1 : HasFDerivAt (fun v : F => ‖v‖ ^ 2 + ε k ^ 2) (2 • innerSL ℝ v) v :=
      (hasStrictFDerivAt_norm_sq v).hasFDerivAt.add_const _
    rw [(h1.sqrt (hpos k v).ne').fderiv, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    have h2 : f k v ≠ 0 := (Real.sqrt_pos.2 (hpos k v)).ne'
    change 1 / (2 * f k v) * ((2 : ℕ) : ℝ) = (f k v)⁻¹
    push_cast
    field_simp
  have hinv (k : ℕ) (v : F) : (f k v)⁻¹ * ‖v‖ ≤ 1 := by
    rw [inv_mul_le_one₀ (Real.sqrt_pos.2 (hpos k v))]
    exact (sqrt_norm_sq_add_mem v (hε k)).1
  have hC (k : ℕ) (v : F) : ‖fderiv ℝ (f k) v‖ ≤ 1 := by
    rw [hdf, norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact hinv k v
  refine of_tendsto_eLpNorm (l := atTop) le_rfl (fun k => h.comp_contDiff (hf k) (hC k))
    (fun K hKU hK => ?_) fun K hKU hK => ?_
  · have hfin : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    have huK : IntegrableOn u K μ := h.locallyIntegrableOn.integrableOn_compact_subset hKU hK
    refine tendsto_eLpNorm_sub_of_dominated one_ne_zero ENNReal.one_ne_top
        (b := fun x => ‖u x‖ + 1)
      (fun k => (hf k).continuous.comp_aestronglyMeasurable huK.aestronglyMeasurable)
      (memLp_one_iff_integrable.2 (huK.norm.add (integrable_const 1)))
      (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine (sqrt_norm_sq_add_mem _ (hε k)).2.trans (add_le_add_right ?_ _)
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := ‖u x‖)).add hε0)
        (fun k => (sqrt_norm_sq_add_mem (u x) (hε k)).1)
        fun k => (sqrt_norm_sq_add_mem (u x) (hε k)).2
  · have huK : IntegrableOn u K μ := h.locallyIntegrableOn.integrableOn_compact_subset hKU hK
    have huK' : IntegrableOn u' K μ :=
      h.locallyIntegrableOn_deriv.integrableOn_compact_subset hKU hK
    refine tendsto_eLpNorm_sub_of_dominated one_ne_zero ENNReal.one_ne_top
        (b := fun x => ‖u' x‖) (fun k => ?_)
      (memLp_one_iff_integrable.2 huK'.norm)
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact (ContinuousLinearMap.compL ℝ E F ℝ).aestronglyMeasurable_comp₂
        (((hf k).continuous_fderiv one_ne_zero).comp_aestronglyMeasurable huK.aestronglyMeasurable)
        huK'.aestronglyMeasurable
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      simpa using mul_le_mul_of_nonneg_right (hC k (u x)) (norm_nonneg (u' x))
    · simp only [hdf, ContinuousLinearMap.smul_comp]
      rcases eq_or_ne (u x) 0 with h0 | h0
      · simp [h0]
      · refine Tendsto.smul_const ?_ _
        refine Tendsto.inv₀ ?_ (norm_ne_zero_iff.2 h0)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using (tendsto_const_nhds (x := ‖u x‖)).add hε0)
          (fun k => (sqrt_norm_sq_add_mem (u x) (hε k)).1)
          fun k => (sqrt_norm_sq_add_mem (u x) (hε k)).2

/-- The weak derivative of the norm of a function with values in an inner product space over `ℝ` or
`ℂ`: it is `w ↦ re ⟪u, u' w⟫ / ‖u‖`, and at every point it is bounded by `‖u'‖`. -/
theorem exists_norm (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    (h : HasWeakFDeriv U u u' μ) : ∃ g' : E → E →L[ℝ] ℝ, HasWeakFDeriv U (fun x => ‖u x‖) g' μ ∧
      (∀ x, ‖g' x‖ ≤ ‖u' x‖) ∧ ∀ x w, g' x w = ‖u x‖⁻¹ * RCLike.re (inner 𝕜 (u x) (u' x w)) := by
  let _ := InnerProductSpace.restrictReal 𝕜 F
  exact ⟨_, h.norm, fun x => norm_inv_smul_innerSL_comp_le _ _, fun x w => rfl⟩

end norm

end HasWeakFDeriv

/-- On a Euclidean space the function `‖x‖` has the weak derivative `⟪x, ·⟫ / ‖x‖`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] :
    HasWeakFDeriv univ (fun x : E => ‖x‖) (fun x => ‖x‖⁻¹ • innerSL ℝ x) volume := by
  have := FiniteDimensional.completeSpace ℝ E
  have h : HasWeakFDeriv univ (fun x : E => x) (fun _ => ContinuousLinearMap.id ℝ E) volume :=
    (HasWeakFDeriv.of_contDiff contDiff_id).congr (fun x _ => rfl) fun x _ => fderiv_id
  exact h.norm
