/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.Distance

/-!
# Cut-off functions with small derivative on a complete manifold

`IsCutoff I K ε χ` says that `χ` is a locally Lipschitz function with compact support and values in
`[0, 1]` that is `1` on `K` and whose derivative has norm at most `ε` everywhere.
`HasSmallCutoffs I M` says that such functions exist for every compact set `K` and every `ε > 0`.
This is the only consequence of completeness that the theorems on differential forms in this
directory use.

## Main statements

* `hasSmallCutoffs_of_completeSpace`: a manifold that is complete for its Riemannian distance has
  small cut-offs. It need not be connected.
* `hasSmallCutoffs_of_mlocallyLipschitzOn`: so has a manifold with a locally Lipschitz function
  with bounded derivative and compact sublevel sets; `hasSmallCutoffs_of_exhaustion` is the case of
  a function of class `C^1`.
* `hasSmallCutoffs_of_compactSpace`: so has a compact manifold.
* `Real.clampCutoff a b`: the piecewise linear function on the line that is `1` up to `a` and `0`
  from `b` on; `norm_mvfderiv_clampCutoff_comp_le`: the derivative of its composition with a
  function.
* `norm_mvfderiv_comp_le`: `‖d(f ∘ ρ)‖ ≤ L ‖dρ‖` for a function `f` with the Lipschitz constant `L`.
-/

open Set Filter Manifold Bundle Metric
open scoped Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Composition with a Lipschitz function -/

/-- If `f` has the Lipschitz constant `L` and `f ∘ ρ` and `ρ` are differentiable at `y`, then
`‖d(f ∘ ρ) u‖ ≤ L ‖dρ u‖`. The function `f` need not be differentiable at `ρ y`. -/
theorem LipschitzWith.norm_fderiv_comp_apply_le {V W G : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : W → G} {L : ℝ≥0} (hf : LipschitzWith L f) {ρ : V → W} {y : V}
    (hρ : DifferentiableAt ℝ ρ y) (hd : DifferentiableAt ℝ (f ∘ ρ) y) (u : V) :
    ‖fderiv ℝ (f ∘ ρ) y u‖ ≤ L * ‖fderiv ℝ ρ y u‖ := by
  have h1 := (hd.hasFDerivAt.hasLineDerivAt u).tendsto_slope_zero.norm
  have h2 := ((hρ.hasFDerivAt.hasLineDerivAt u).tendsto_slope_zero.norm).const_mul (L : ℝ)
  refine le_of_tendsto_of_tendsto' h1 h2 fun t => ?_
  rw [norm_smul, norm_smul, mul_left_comm]
  gcongr
  exact hf.norm_sub_le _ _

namespace Real

/-- The function on the line that is `1` on `(-∞, a]`, `0` on `[b, ∞)` and linear between. -/
noncomputable def clampCutoff (a b s : ℝ) : ℝ := max 0 (min 1 ((b - s) / (b - a)))

variable {a b : ℝ}

theorem clampCutoff_nonneg (a b s : ℝ) : 0 ≤ clampCutoff a b s := le_max_left _ _

theorem clampCutoff_le_one (a b s : ℝ) : clampCutoff a b s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem clampCutoff_of_le (hab : a < b) {s : ℝ} (hs : s ≤ a) : clampCutoff a b s = 1 := by
  have h : 1 ≤ (b - s) / (b - a) := (one_le_div (sub_pos.2 hab)).2 (by linarith)
  rw [clampCutoff, min_eq_left h, max_eq_right zero_le_one]

theorem clampCutoff_of_ge (hab : a < b) {s : ℝ} (hs : b ≤ s) : clampCutoff a b s = 0 := by
  have h : (b - s) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hab).le
  exact max_eq_left ((min_le_right _ _).trans h)

theorem lipschitzWith_clampCutoff (hab : a < b) :
    LipschitzWith (Real.toNNReal (1 / (b - a))) (clampCutoff a b) := by
  have h1 : LipschitzWith (Real.toNNReal (1 / (b - a))) fun s : ℝ => (b - s) / (b - a) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    have h2 : 0 < 1 / (b - a) := one_div_pos.2 (sub_pos.2 hab)
    rw [Real.coe_toNNReal _ h2.le, Real.dist_eq, Real.dist_eq,
      show (b - s) / (b - a) - (b - t) / (b - a) = 1 / (b - a) * (t - s) by ring, abs_mul,
      abs_of_pos h2, abs_sub_comm]
  exact (h1.const_min 1).const_max 0

end Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*}

section topological

variable [TopologicalSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- **Composition with a Lipschitz function**: `‖d(f ∘ ρ)‖ ≤ L ‖dρ‖` at every point where `ρ` is
differentiable. The function `f` need not be differentiable. -/
theorem LipschitzWith.norm_mvfderiv_comp_le [IsManifold I ∞ M] [BoundarylessManifold I M]
    {W G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : W → G} {L : ℝ≥0} (hf : LipschitzWith L f) {ρ : M → W} {x : M}
    (hρ : MDifferentiableAt I 𝓘(ℝ, W) ρ x) :
    ‖mvfderiv I (f ∘ ρ) x‖ ≤ L * ‖mvfderiv I ρ x‖ := by
  set e := interiorChartAt I x with he0
  have hx : x ∈ e.source := mem_interiorChartAt_source x
  have he : IsSmoothChart I e := isSmoothChart_interiorChartAt x
  by_cases hd : DifferentiableAt ℝ (f ∘ ρ ∘ e.symm) (e x)
  swap
  · rw [mvfderiv_eq_fderiv_comp he (f ∘ ρ) hx, Function.comp_assoc,
      fderiv_zero_of_not_differentiableAt hd, ContinuousLinearMap.zero_comp, norm_zero]
    positivity
  have h1 : DifferentiableAt ℝ (ρ ∘ e.symm) (e x) := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    refine MDifferentiableAt.comp (I' := I) (e x) ?_ (he.mdifferentiableAt_symm (e.map_source hx))
    rwa [e.left_inv hx]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h2 := hf.norm_fderiv_comp_apply_le h1 hd (he.mfderivEquiv hx v)
  rw [mvfderiv_eq_fderiv_comp he (f ∘ ρ) hx, Function.comp_assoc, mul_assoc]
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  refine le_trans (le_of_eq ?_) ((mvfderiv I ρ x).le_opNorm v)
  rw [mvfderiv_eq_fderiv_comp he ρ hx]
  rfl

/-- The derivative of a cut-off function `Real.clampCutoff a b ∘ ρ`. -/
theorem norm_mvfderiv_clampCutoff_comp_le [IsManifold I ∞ M] [BoundarylessManifold I M] {a b : ℝ}
    (hab : a < b) {ρ : M → ℝ} {x : M} (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x) :
    ‖mvfderiv I (Real.clampCutoff a b ∘ ρ) x‖ ≤ ‖mvfderiv I ρ x‖ / (b - a) := by
  have h := (Real.lipschitzWith_clampCutoff hab).norm_mvfderiv_comp_le hρ
  rwa [Real.coe_toNNReal _ (one_div_pos.2 (sub_pos.2 hab)).le, one_div_mul_eq_div] at h

/-- The estimate for the derivative of `Real.clampCutoff a b ∘ ρ` at a point where `ρ` is only
continuous. If `ρ` is not differentiable at `x`, then both derivatives are `0` by convention: the
composition has an extremum at `x` or is not differentiable there either. -/
theorem norm_mvfderiv_clampCutoff_comp_le_of_continuousAt [IsManifold I ∞ M]
    [BoundarylessManifold I M] {a b : ℝ} (hab : a < b) {ρ : M → ℝ} {x : M}
    (hρ : ContinuousAt ρ x) :
    ‖mvfderiv I (Real.clampCutoff a b ∘ ρ) x‖ ≤ ‖mvfderiv I ρ x‖ / (b - a) := by
  by_cases hd : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x
  · exact norm_mvfderiv_clampCutoff_comp_le hab hd
  suffices h : mvfderiv I (Real.clampCutoff a b ∘ ρ) x = 0 by
    rw [h, norm_zero]
    exact div_nonneg (norm_nonneg _) (sub_pos.2 hab).le
  rcases le_or_gt (ρ x) a with h1 | h1
  · refine IsLocalExtr.mvfderiv_eq_zero (Or.inr (Eventually.of_forall fun y => ?_))
    simp only [Function.comp_apply, Real.clampCutoff_of_le hab h1]
    exact Real.clampCutoff_le_one _ _ _
  rcases le_or_gt b (ρ x) with h2 | h2
  · refine IsLocalExtr.mvfderiv_eq_zero (Or.inl (Eventually.of_forall fun y => ?_))
    simp only [Function.comp_apply, Real.clampCutoff_of_ge hab h2]
    exact Real.clampCutoff_nonneg _ _ _
  -- between `a` and `b` the function `ρ` is an affine function of the composition
  have h3 : ¬MDifferentiableAt I 𝓘(ℝ, ℝ) (Real.clampCutoff a b ∘ ρ) x := fun h => hd <| by
    have h4 : DifferentiableAt ℝ (fun s : ℝ => b - (b - a) * s) (Real.clampCutoff a b (ρ x)) := by
      fun_prop
    refine (h4.mdifferentiableAt.comp x h).congr_of_eventuallyEq ?_
    filter_upwards [hρ.eventually (Ioo_mem_nhds h1 h2)] with y hy
    have h5 : 0 < b - a := sub_pos.2 hab
    have h6 : (b - ρ y) / (b - a) ≤ 1 := (div_le_one h5).2 (by linarith [hy.1])
    have h7 : 0 ≤ (b - ρ y) / (b - a) := div_nonneg (by linarith [hy.2]) h5.le
    simp only [Function.comp_apply, Real.clampCutoff, min_eq_right h6, max_eq_right h7]
    rw [mul_div_cancel₀ _ h5.ne', sub_sub_cancel]
  rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt h3]
  exact ContinuousLinearMap.comp_zero _

variable (I) in
/-- `χ` is a **cut-off function** for the set `K` with bound `ε`: it is locally Lipschitz, has
compact support and values in `[0, 1]`, is `1` on `K`, and its derivative has norm at most `ε`
everywhere. -/
structure IsCutoff (K : Set M) (ε : ℝ) (χ : M → ℝ) : Prop where
  mlocallyLipschitzOn : MLocallyLipschitzOn I univ χ
  hasCompactSupport : HasCompactSupport χ
  nonneg : ∀ x, 0 ≤ χ x
  le_one : ∀ x, χ x ≤ 1
  eq_one : ∀ x ∈ K, χ x = 1
  norm_mvfderiv_le : ∀ x, ‖mvfderiv I χ x‖ ≤ ε

namespace IsCutoff

variable {K : Set M} {ε : ℝ} {χ : M → ℝ}

theorem norm_le_one (h : IsCutoff I K ε χ) (x : M) : ‖χ x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (h.nonneg x)]
  exact h.le_one x

theorem mono (h : IsCutoff I K ε χ) {K' : Set M} {ε' : ℝ} (hK : K' ⊆ K) (hε : ε ≤ ε') :
    IsCutoff I K' ε' χ :=
  { h with
    eq_one := fun x hx => h.eq_one x (hK hx)
    norm_mvfderiv_le := fun x => (h.norm_mvfderiv_le x).trans hε }

/-- The derivative vanishes at the interior points of `K`. -/
theorem mvfderiv_eq_zero [IsManifold I ∞ M] [BoundarylessManifold I M] (h : IsCutoff I K ε χ)
    {x : M} (hx : K ∈ 𝓝 x) : mvfderiv I χ x = 0 :=
  IsLocalExtr.mvfderiv_eq_zero (Or.inr (by
    filter_upwards [hx] with y _
    rw [h.eq_one x (mem_of_mem_nhds hx)]
    exact h.le_one y))

end IsCutoff

variable (I M) in
/-- **Small cut-offs.** For every compact set `K` and every `ε > 0` there is a cut-off function for
`K` whose derivative has norm at most `ε` everywhere. Complete manifolds have this property:
`hasSmallCutoffs_of_completeSpace`.

The converse is true, but it is not proved here: a locally Lipschitz function `χ` with `‖dχ‖ ≤ ε`
has the Lipschitz constant `ε` for the Riemannian distance, so if `χ` is `1` at `x` and has compact
support, then the balls around `x` of radius less than `1 / ε` have compact closure. Small cut-offs
are therefore another way to say that the manifold is complete, without a distance. -/
def HasSmallCutoffs : Prop :=
  ∀ K : Set M, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ χ : M → ℝ, IsCutoff I K ε χ

/-- A compact manifold has small cut-offs: the function `1`. -/
theorem hasSmallCutoffs_of_compactSpace [CompactSpace M] : HasSmallCutoffs I M := by
  refine fun K _ ε hε => ⟨fun _ => 1, MLocallyLipschitzOn.const 1,
    HasCompactSupport.of_compactSpace _, fun _ => zero_le_one, fun _ => le_rfl, fun _ _ => rfl,
    fun x => ?_⟩
  rw [mvfderiv_const, norm_zero]
  exact hε.le

/-- **Small cut-offs from an exhaustion function**: a locally Lipschitz function with bounded
derivative and compact sublevel sets. The bound is asked at every point; where the function is not
differentiable the derivative is `0` by convention. -/
theorem hasSmallCutoffs_of_mlocallyLipschitzOn [IsManifold I ∞ M] [BoundarylessManifold I M]
    {ρ : M → ℝ} (hρ : MLocallyLipschitzOn I univ ρ) {C : ℝ} (hC : ∀ x, ‖mvfderiv I ρ x‖ ≤ C)
    (hc : ∀ R : ℝ, IsCompact {x | ρ x ≤ R}) : HasSmallCutoffs I M := by
  intro K hK ε hε
  have hρc : Continuous ρ := continuousOn_univ.1 hρ.continuousOn
  obtain ⟨R, hR⟩ := hK.bddAbove_image hρc.continuousOn
  let d : ℝ := (|C| + 1) / ε
  have hd : 0 < d := by positivity
  have hRd : R < R + d := by linarith
  refine ⟨Real.clampCutoff R (R + d) ∘ ρ, ?_, ?_, fun x => Real.clampCutoff_nonneg _ _ _,
    fun x => Real.clampCutoff_le_one _ _ _, fun x hx =>
      Real.clampCutoff_of_le hRd (hR (mem_image_of_mem ρ hx)), fun x => ?_⟩
  · exact MLocallyLipschitzOn.comp (Real.lipschitzWith_clampCutoff hRd).locallyLipschitz hρ
  · refine HasCompactSupport.intro' (hc (R + d))
      (isClosed_le hρc continuous_const) fun x hx => ?_
    exact Real.clampCutoff_of_ge hRd (not_le.1 hx).le
  · refine (norm_mvfderiv_clampCutoff_comp_le_of_continuousAt hRd hρc.continuousAt).trans ?_
    rw [add_sub_cancel_left, div_le_iff₀ hd, show ε * d = |C| + 1 by simp only [d]; field_simp]
    linarith [hC x, le_abs_self C]

/-- **Small cut-offs from an exhaustion function** of class `C^1` with bounded derivative and
compact sublevel sets. -/
theorem hasSmallCutoffs_of_exhaustion [IsManifold I ∞ M] [BoundarylessManifold I M] {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) 1 ρ) {C : ℝ} (hC : ∀ x, ‖mvfderiv I ρ x‖ ≤ C)
    (hc : ∀ R : ℝ, IsCompact {x | ρ x ≤ R}) : HasSmallCutoffs I M :=
  hasSmallCutoffs_of_mlocallyLipschitzOn (.of_contMDiffOn isOpen_univ hρ.contMDiffOn) hC hc

end topological

/-! ### Complete manifolds -/

/-- Two finite extended numbers that differ by at most `d` in both directions have distance at most
`d`. -/
theorem ENNReal.edist_toReal_le {s t d : ℝ≥0∞} (hs : s ≠ ⊤) (ht : t ≠ ⊤) (h1 : s ≤ t + d)
    (h2 : t ≤ s + d) : edist s.toReal t.toReal ≤ d := by
  rcases eq_or_ne d ⊤ with rfl | hd
  · exact le_top
  rw [edist_dist, ← ENNReal.ofReal_toReal hd]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add',
    ← ENNReal.toReal_add ht hd, ← ENNReal.toReal_add hs hd]
  exact ⟨ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ht, hd⟩) h1,
    ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hs, hd⟩) h2⟩

/-- The distance from a set, cut off at the finite value `R`, is a real function with the Lipschitz
constant `1`. -/
theorem lipschitzWith_toReal_min_infEDist {X : Type*} [PseudoEMetricSpace X] (K : Set X)
    {R : ℝ≥0∞} (hR : R ≠ ⊤) : LipschitzWith 1 fun x => (min (infEDist x K) R).toReal := by
  have h1 : ∀ x y : X, min (infEDist x K) R ≤ min (infEDist y K) R + edist x y := fun x y => by
    rw [← min_add_add_right]
    exact min_le_min infEDist_le_infEDist_add_edist le_self_add
  refine LipschitzWith.of_edist_le fun x y => ENNReal.edist_toReal_le
    (ne_top_of_le_ne_top hR (min_le_right _ _)) (ne_top_of_le_ne_top hR (min_le_right _ _))
    (h1 x y) ?_
  rw [edist_comm]
  exact h1 y x

section complete

variable [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- **A complete manifold has small cut-offs.** Complete means `CompleteSpace M` for the extended
distance on `M`, which by `IsRiemannianManifold I M` is the infimum of the lengths of `C^1` paths
between two points for the given metric on the tangent spaces. The manifold need not be connected:
points in different components have distance `∞`. If `M` has no distance given, use
`hasSmallCutoffs_of_completeSpace_ofRiemannianMetric`. -/
theorem hasSmallCutoffs_of_completeSpace [BoundarylessManifold I M] [CompleteSpace M] :
    HasSmallCutoffs I M := by
  intro K hK ε hε
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let R : ℝ≥0∞ := ENNReal.ofReal (1 / ε)
  have hR : R ≠ ⊤ := ENNReal.ofReal_ne_top
  have hR' : R.toReal = 1 / ε := ENNReal.toReal_ofReal (by positivity)
  let δ : M → ℝ := fun x => (min (infEDist x K) R).toReal
  have hδ : LipschitzWith 1 δ := lipschitzWith_toReal_min_infEDist K hR
  have hδ1 : ∀ x, ε * δ x ≤ 1 := fun x => by
    have h := ENNReal.toReal_mono hR (min_le_right (infEDist x K) R)
    rw [hR'] at h
    calc ε * δ x ≤ ε * (1 / ε) := mul_le_mul_of_nonneg_left h hε.le
      _ = 1 := by field_simp
  have hχ : LipschitzWith ε.toNNReal fun x => 1 - ε * δ x := by
    have h : LipschitzWith ε.toNNReal fun s : ℝ => 1 - ε * s := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      rw [Real.coe_toNNReal _ hε.le, Real.dist_eq, Real.dist_eq,
        show 1 - ε * s - (1 - ε * t) = ε * (t - s) by ring, abs_mul, abs_of_pos hε, abs_sub_comm]
    have h2 := h.comp hδ
    rwa [mul_one] at h2
  refine ⟨fun x => 1 - ε * δ x, ?_, ?_, fun x => sub_nonneg.2 (hδ1 x), fun x => ?_, fun x hx => ?_,
    fun x => ?_⟩
  · exact (hχ.locallyLipschitz.locallyLipschitzOn (s := univ)).mlocallyLipschitzOn
  · refine HasCompactSupport.intro'
      ((IsRiemannianManifold.hasIntermediatePoints I M).isCompact_infEDist_le hK hR)
      (isClosed_le continuous_infEDist continuous_const) fun x hx => ?_
    have h : δ x = 1 / ε := by
      simp only [δ]
      rw [min_eq_right (not_le.1 hx).le, hR']
    rw [h, mul_one_div_cancel hε.ne', sub_self]
  · have : 0 ≤ ε * δ x := mul_nonneg hε.le ENNReal.toReal_nonneg
    linarith
  · simp [δ, infEDist_zero_of_mem hx]
  · exact (hχ.norm_mvfderiv_le x).trans_eq (Real.coe_toNNReal _ hε.le)

omit [FiniteDimensional ℝ E] in
/-- The distance from a point has a derivative of norm at most `1`, if all distances are finite. -/
theorem norm_mvfderiv_dist_le {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [BoundarylessManifold I M] (x₀ x : M) : ‖mvfderiv I (fun y => dist y x₀) x‖ ≤ 1 :=
  (LipschitzWith.dist_left x₀).norm_mvfderiv_le x

end complete

/-- **A complete manifold has small cut-offs**, for a manifold without a given distance: complete
means here complete for Mathlib's `PseudoEMetricSpace.ofRiemannianMetric I M`, the Riemannian
distance of the metric on the tangent spaces. -/
theorem hasSmallCutoffs_of_completeSpace_ofRiemannianMetric [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [BoundarylessManifold I M]
    [RegularSpace M]
    (h : @CompleteSpace M (PseudoEMetricSpace.ofRiemannianMetric I M).toUniformSpace) :
    HasSmallCutoffs I M := by
  let _ : PseudoEMetricSpace M := .ofRiemannianMetric I M
  exact hasSmallCutoffs_of_completeSpace
