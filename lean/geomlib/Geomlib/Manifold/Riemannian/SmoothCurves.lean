/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.GeodesicEquation
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth curves in a manifold, and functions that are smooth along curves

Context (true and complete): pure mathematics, differential geometry. Nothing here concerns
cryptography or security.

The curves are smooth maps `c : ℝ → M`, used on `[0, 1]`. The manifold may have a boundary.

## Main definitions

* `smoothConcat c c'`: the curve that runs through `c` and then through `c'`, and stands still for a
  time between them.

## Main statements

* `velocity_comp_real`: the velocity after a change of the time.
* `contMDiff_smoothConcat`: if `c 1 = c' 0`, then `smoothConcat c c'` is smooth.
* `exists_contMDiff_curve`: two points of a connected manifold are joined by a smooth curve.
* `continuous_of_hasDerivWithinAt_curves`, `contMDiff_succ_of_hasDerivWithinAt_curves`: let
  `d/dt G(c(t)) = ∑ₖ Hₖ(c(t)) ⟪c'(t), Uₖ(c(t))⟫` for all smooth curves `c`. If the functions `Hₖ`
  are bounded, then `G` is continuous, and if they are of class `C^n`, then `G` is of class
  `C^(n+1)`.
-/

open Set Filter Metric Bundle Manifold
open scoped Topology Manifold ContDiff

noncomputable section

/-! ### Concatenation -/

/-- The curve that runs through `c` in the time `[0, 1/3]` and through `c'` in the time `[2/3, 1]`.
-/
def smoothConcat {α : Type*} (c c' : ℝ → α) (t : ℝ) : α :=
  if t ≤ 1 / 2 then c (Real.smoothTransition (3 * t)) else c' (Real.smoothTransition (3 * t - 2))

section concat

variable {α : Type*} {c c' : ℝ → α} {t : ℝ}

/-- Before the time `2/3` the concatenation is the first curve. -/
theorem smoothConcat_of_lt (h : c 1 = c' 0) (ht : t < 2 / 3) :
    smoothConcat c c' t = c (Real.smoothTransition (3 * t)) := by
  rw [smoothConcat]
  split_ifs with h1
  · rfl
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), h]

/-- After the time `1/3` the concatenation is the second curve. -/
theorem smoothConcat_of_gt (h : c 1 = c' 0) (ht : 1 / 3 < t) :
    smoothConcat c c' t = c' (Real.smoothTransition (3 * t - 2)) := by
  rw [smoothConcat]
  split_ifs with h1
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t by linarith),
      Real.smoothTransition.zero_of_nonpos (show 3 * t - 2 ≤ 0 by linarith), h]
  · rfl

/-- The concatenation starts where the first curve starts. -/
@[simp] theorem smoothConcat_zero : smoothConcat c c' 0 = c 0 := by
  simp [smoothConcat, Real.smoothTransition.zero]

/-- The concatenation ends where the second curve ends. -/
@[simp] theorem smoothConcat_one : smoothConcat c c' 1 = c' 1 := by
  rw [smoothConcat, ite_eq_right (by norm_num)]
  norm_num

end concat

section curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {c c' : ℝ → M}

/-- The velocity of `t ↦ c (χ t)`. -/
theorem velocity_comp_real {χ : ℝ → ℝ} {χ' t : ℝ} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c (χ t))
    (hχ : HasDerivAt χ χ' t) :
    velocity I (fun t => c (χ t)) t = χ' • velocity I c (χ t) := by
  have h := (hc.hasMFDerivAt.comp t hχ.hasFDerivAt.hasMFDerivAt).mfderiv
  have h1 := congrArg (fun L : ℝ →L[ℝ] E => L 1) h
  refine h1.trans ?_
  refine (congrArg (mfderiv 𝓘(ℝ, ℝ) I c (χ t) : ℝ →L[ℝ] E) (?_ : _ = χ' • (1 : ℝ))).trans
    (map_smul (mfderiv 𝓘(ℝ, ℝ) I c (χ t) : ℝ →L[ℝ] E) χ' (1 : ℝ))
  exact (one_mul χ').trans (mul_one χ').symm

/-- The concatenation of two smooth curves is smooth. -/
theorem contMDiff_smoothConcat (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hc' : ContMDiff 𝓘(ℝ, ℝ) I ∞ c')
    (h : c 1 = c' 0) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (smoothConcat c c') := by
  intro t
  have h1 : ContDiff ℝ ∞ fun t => Real.smoothTransition (3 * t) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun t => Real.smoothTransition (3 * t - 2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  rcases lt_or_ge t (1 / 2) with ht | ht
  · refine ((hc _).comp t h1.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show t < 2 / 3 by linarith)] with r hr
    exact smoothConcat_of_lt h hr
  · refine ((hc' _).comp t h2.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show 1 / 3 < t by linarith)] with r hr
    exact smoothConcat_of_gt h hr

/-! ### Curves in a chart -/

/-- Near every point the chart of a manifold with boundary contains a convex set, on which the
inverse of the chart is smooth. -/
theorem exists_convex_chart [IsManifold I ∞ M] (x : M) : ∃ S : Set E, Convex ℝ S ∧
    UniqueDiffOn ℝ S ∧ S ⊆ (extChartAt I x).target ∧ extChartAt I x x ∈ S ∧
      extChartAt I x ⁻¹' S ∈ 𝓝 x := by
  obtain ⟨r, hr, h⟩ := mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
  refine ⟨ball (extChartAt I x x) r ∩ range I, (convex_ball _ _).inter I.convex_range, ?_, h,
    ⟨mem_ball_self hr, mem_range_self _⟩, ?_⟩
  · rw [inter_comm]
    exact I.uniqueDiffOn.inter isOpen_ball
  · refine extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp) ?_
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hr)

/-- The segment from `x` to `y`, run through with the velocity `0` at the ends. -/
private def segmentCurve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x y : V) (t : ℝ) :
    V := x + Real.smoothTransition t • (y - x)

section segment

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x y : V)

/-- The segment is a smooth curve. -/
private theorem contDiff_segmentCurve : ContDiff ℝ ∞ (segmentCurve x y) :=
  contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)

/-- The segment starts at `x`. -/
private theorem segmentCurve_zero : segmentCurve x y 0 = x := by
  simp [segmentCurve, Real.smoothTransition.zero]

/-- The segment ends at `y`. -/
private theorem segmentCurve_one : segmentCurve x y 1 = y := by
  simp [segmentCurve, Real.smoothTransition.one]

/-- The velocity of the segment. -/
private theorem hasDerivAt_segmentCurve (t : ℝ) :
    HasDerivAt (segmentCurve x y) (deriv Real.smoothTransition t • (y - x)) t :=
  (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt.smul_const
    (y - x)).const_add x

/-- The segment stays in a convex set. -/
private theorem segmentCurve_mem {S : Set V} (hS : Convex ℝ S) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (t : ℝ) : segmentCurve x y t ∈ S :=
  hS.add_smul_sub_mem hx hy ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

variable {S : Set V} {F : V → ℝ} {A : V → V →L[ℝ] ℝ} {x y : V}

/-- A function with the derivative `A` along the smooth curves in a convex set `S`: if `A` is near
to `L` on the segment from `x` to `y`, then `F y - F x` is near to `L (y - x)`. -/
private theorem abs_sub_sub_le_of_curves (hS : Convex ℝ S)
    (h : ∀ ℓ : ℝ → V, ContDiff ℝ ∞ ℓ → (∀ t, ℓ t ∈ S) → ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => F (ℓ r)) (A (ℓ t) (deriv ℓ t)) (Icc 0 1) t) {K : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, |deriv Real.smoothTransition t| ≤ K) (hx : x ∈ S) (hy : y ∈ S)
    {L : V →L[ℝ] ℝ} {ε : ℝ} (hε : ∀ z ∈ segment ℝ x y, ‖A z - L‖ ≤ ε) :
    |F y - F x - L (y - x)| ≤ ε * (K * ‖y - x‖) := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun r => F (segmentCurve x y r) - L (segmentCurve x y r))
      ((A (segmentCurve x y t) - L) (deriv Real.smoothTransition t • (y - x))) (Icc 0 1) t := by
    intro t ht
    have h2 := h _ (contDiff_segmentCurve x y) (segmentCurve_mem hS hx hy) t ht
    rw [(hasDerivAt_segmentCurve x y t).deriv] at h2
    exact h2.sub (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_segmentCurve x y t)).hasDerivWithinAt
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := ε * (K * ‖y - x‖)) h1
    fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hε _ (segmentCurve_mem (convex_segment x y) (left_mem_segment ℝ x y)
        (right_mem_segment ℝ x y) t)) (mul_le_mul_of_nonneg_right (hK t ht') (norm_nonneg _))
          (by positivity) ((norm_nonneg _).trans (hε x (left_mem_segment ℝ x y)))
  rw [segmentCurve_one, segmentCurve_zero, Real.norm_eq_abs] at h2
  convert h2 using 2
  rw [map_sub]
  ring

/-- The derivative of the smooth transition is bounded on `[0, 1]`. -/
private theorem exists_abs_deriv_smoothTransition_le :
    ∃ K : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |deriv Real.smoothTransition t| ≤ K :=
  isCompact_Icc.exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn

/-- **A function that is differentiable along smooth curves**, with a derivative that is bounded, is
continuous. -/
private theorem continuousOn_of_curves (hS : Convex ℝ S)
    (h : ∀ ℓ : ℝ → V, ContDiff ℝ ∞ ℓ → (∀ t, ℓ t ∈ S) → ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => F (ℓ r)) (A (ℓ t) (deriv ℓ t)) (Icc 0 1) t) {C : ℝ}
    (hC : ∀ z ∈ S, ‖A z‖ ≤ C) : ContinuousOn F S := by
  obtain ⟨K, hK⟩ := exists_abs_deriv_smoothTransition_le
  have h1 : ∀ x ∈ S, ∀ y ∈ S, |F y - F x| ≤ C * (K * ‖y - x‖) := fun x hx y hy => by
    have h2 := abs_sub_sub_le_of_curves hS h hK hx hy (L := 0) (ε := C) fun z hz => by
      rw [sub_zero]
      exact hC z (hS.segment_subset hx hy hz)
    simpa using h2
  intro x hx
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun y hy => h1 x hx y hy) ?_
  have h2 : Continuous fun y => C * (K * ‖y - x‖) := by fun_prop
  have h3 := h2.continuousWithinAt (s := S) (x := x)
  simpa [ContinuousWithinAt] using h3

/-- **A function that is differentiable along smooth curves**, with a derivative `A` that is
continuous, has the derivative `A`. -/
private theorem hasFDerivWithinAt_of_curves (hS : Convex ℝ S)
    (h : ∀ ℓ : ℝ → V, ContDiff ℝ ∞ ℓ → (∀ t, ℓ t ∈ S) → ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => F (ℓ r)) (A (ℓ t) (deriv ℓ t)) (Icc 0 1) t) (hx : x ∈ S)
    (hA : ContinuousWithinAt A S x) : HasFDerivWithinAt F (A x) S x := by
  obtain ⟨K, hK⟩ := exists_abs_deriv_smoothTransition_le
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 (left_mem_Icc.2 zero_le_one))
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousWithinAt_iff.1 hA (ε / (K + 1)) (by positivity)
  filter_upwards [inter_mem_nhdsWithin S (ball_mem_nhds x hδ)] with y hy
  have h2 := abs_sub_sub_le_of_curves hS h hK hx hy.1 (L := A x) (ε := ε / (K + 1))
    fun z hz => by
      rw [← dist_eq_norm]
      exact (h1 (hS.segment_subset hx hy.1 hz)
        ((convex_ball x δ).segment_subset (mem_ball_self hδ) hy.2 hz)).le
  refine h2.trans ?_
  have h3 : ε / (K + 1) * K ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

end segment

/-- **Two points of a connected manifold are joined by a smooth curve.** -/
theorem exists_contMDiff_curve [IsManifold I ∞ M] [PreconnectedSpace M] (x y : M) :
    ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ c 0 = x ∧ c 1 = y := by
  refine PreconnectedSpace.induction₂' (fun x y => ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧
    c 0 = x ∧ c 1 = y) (fun x => ?_) ⟨fun x y z ⟨c, hc, h0, h1⟩ ⟨c', hc', h0', h1'⟩ => ?_⟩ x y
  · obtain ⟨S, hS, -, hSt, hxS, hSx⟩ := exists_convex_chart (I := I) x
    have h1 : ∀ p ∈ S, ∀ q ∈ S, ContMDiff 𝓘(ℝ, ℝ) I ∞
        fun t => (extChartAt I x).symm (segmentCurve p q t) := fun p hp q hq =>
      contMDiffOn_univ.1 ((contMDiffOn_extChartAt_symm (n := ∞) x).comp
        (contDiff_segmentCurve p q).contMDiff.contMDiffOn
          fun t _ => hSt (segmentCurve_mem hS hp hq t))
    have h2 : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv x
    filter_upwards [hSx, extChartAt_source_mem_nhds (I := I) x] with y hy hy'
    have h3 : (extChartAt I x).symm (extChartAt I x y) = y := (extChartAt I x).left_inv hy'
    exact ⟨⟨_, h1 _ hxS _ hy, by rw [segmentCurve_zero, h2], by rw [segmentCurve_one, h3]⟩,
      ⟨_, h1 _ hy _ hxS, by rw [segmentCurve_zero, h3], by rw [segmentCurve_one, h2]⟩⟩
  · exact ⟨smoothConcat c c', contMDiff_smoothConcat hc hc' (h1.trans h0'.symm),
      smoothConcat_zero.trans h0, smoothConcat_one.trans h1'⟩

/-! ### Functions that are smooth along curves -/

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [RiemannianBundle fun x : M => TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M => TangentSpace I x]
  {κ : Type*} [Fintype κ] {U : κ → Π x : M, TangentSpace I x} {F : κ → M → ℝ} {G : M → ℝ}

/-- The equation `d/dt G(c(t)) = ∑ₖ Fₖ(c(t)) ⟪c'(t), Uₖ(c(t))⟫` in a chart. -/
private theorem exists_chart_curves (hU : ∀ k, CMDiff ∞ (T% (U k)))
    (hG : ∀ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c → ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => G (c r))
        (∑ k, F k (c t) * inner ℝ (velocity I c t) (U k (c t))) (Icc 0 1) t) (x : M) :
    ∃ (S : Set E) (a : κ → E → E →L[ℝ] ℝ), Convex ℝ S ∧ UniqueDiffOn ℝ S ∧
      S ⊆ (extChartAt I x).target ∧ extChartAt I x x ∈ S ∧ extChartAt I x ⁻¹' S ∈ 𝓝 x ∧
      (∀ k, ContDiffOn ℝ ∞ (a k) S) ∧
      ∀ ℓ : ℝ → E, ContDiff ℝ ∞ ℓ → (∀ t, ℓ t ∈ S) → ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r => G ((extChartAt I x).symm (ℓ r)))
          ((∑ k, F k ((extChartAt I x).symm (ℓ t)) • a k (ℓ t)) (deriv ℓ t)) (Icc 0 1) t := by
  obtain ⟨S, hS, hSu, hSt, hxS, hSx⟩ := exists_convex_chart (I := I) x
  set ψ := (extChartAt I x).symm with hψ
  have hψs : ContMDiffOn 𝓘(ℝ, E) I ∞ ψ S := (contMDiffOn_extChartAt_symm (n := ∞) x).mono hSt
  have hSm : UniqueMDiffOn 𝓘(ℝ, E) S := hSu.uniqueMDiffOn
  let D (y : E) : E →L[ℝ] E := mfderivWithin 𝓘(ℝ, E) I ψ S y
  let a (k : κ) (y : E) : E →L[ℝ] ℝ :=
    (innerSL ℝ (U k (ψ y)) : TangentSpace I (ψ y) →L[ℝ] ℝ).comp (D y)
  refine ⟨S, a, hS, hSu, hSt, hxS, hSx, fun k => contDiffOn_clm_apply.2 fun w => ?_,
    fun ℓ hℓ hℓS t ht => ?_⟩
  · have h1 := hψs.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hSm
    have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (fun y : E => (⟨y, w⟩ : TangentBundle 𝓘(ℝ, E) E)) S :=
      contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const
    have h3 : ContMDiffOn 𝓘(ℝ, E) I.tangent ∞
        (fun y : E => (⟨ψ y, D y w⟩ : TangentBundle I M)) S := h1.comp h2 fun y hy => hy
    exact contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.inner_bundle (F := E)
      (E := fun x : M => TangentSpace I x) (b := ψ) ((hU k).comp_contMDiffOn hψs) h3)
  · have h1 : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => ψ (ℓ t) :=
      contMDiffOn_univ.1 (hψs.comp hℓ.contMDiff.contMDiffOn fun t _ => hℓS t)
    have h2 : velocity I (fun t => ψ (ℓ t)) t = D (ℓ t) (deriv ℓ t) := by
      have h3 := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (I'' := I) (s := univ) t
        ((hψs.mdifferentiableOn (by simp)) _ (hℓS t))
        (hℓ.contMDiff.mdifferentiable (by simp) t).mdifferentiableWithinAt
        (fun r _ => hℓS r) (uniqueMDiffWithinAt_univ _)
      rw [mfderivWithin_univ, mfderivWithin_univ, mfderiv_eq_fderiv] at h3
      exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) h3).trans
        (congrArg (D (ℓ t)) (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := ℓ)))
    refine (hG _ h1 t ht).congr_deriv ?_
    rw [sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h2]
    exact congrArg (fun r => F k (ψ (ℓ t)) * r)
      (real_inner_comm (F := TangentSpace I (ψ (ℓ t))) _ _)

/-- **Continuity from the derivatives along curves**: let `d/dt G(c(t)) = ∑ₖ Fₖ(c(t)) ⟪c', Uₖ⟫` for
all smooth curves `c`, with smooth vector fields `Uₖ` and bounded functions `Fₖ`. Then `G` is
continuous. -/
theorem continuous_of_hasDerivWithinAt_curves (hU : ∀ k, CMDiff ∞ (T% (U k)))
    (hG : ∀ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c → ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => G (c r))
        (∑ k, F k (c t) * inner ℝ (velocity I c t) (U k (c t))) (Icc 0 1) t) {C : ℝ}
    (hF : ∀ k x, |F k x| ≤ C) : Continuous G := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨S, a, hS, -, -, hxS, hSx, ha, h⟩ := exists_chart_curves hU hG x
  set ψ := (extChartAt I x).symm
  set y := extChartAt I x x
  -- near `y` the forms `a k` are bounded
  have h1 : ∀ k, ∀ᶠ z in 𝓝[S] y, ‖a k z‖ < ‖a k y‖ + 1 := fun k =>
    ((ha k).continuousOn.norm y hxS).eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r, hr, h2⟩ := mem_nhdsWithin_iff.1 (eventually_all.2 h1)
  have h3 : ContinuousOn (fun z => G (ψ z)) (S ∩ ball y r) := by
    refine continuousOn_of_curves (hS.inter (convex_ball y r)) (fun ℓ hℓ hℓS t ht =>
      h ℓ hℓ (fun t => (hℓS t).1) t ht) (A := fun z => ∑ k, F k (ψ z) • a k z)
      (C := ∑ k, C * (‖a k y‖ + 1)) fun z hz => ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hF k _) (h2 ⟨hz.2, hz.1⟩ k).le (norm_nonneg _)
      ((abs_nonneg _).trans (hF k x))
  have h4 : extChartAt I x ⁻¹' (S ∩ ball y r) ∈ 𝓝 x :=
    inter_mem hSx ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ hr))
  have h5 := (h3 y ⟨hxS, mem_ball_self hr⟩).comp (s := extChartAt I x ⁻¹' (S ∩ ball y r))
    (continuousAt_extChartAt (I := I) x).continuousWithinAt fun z hz => hz
  refine (h5.continuousAt h4).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with z hz
  exact congrArg G ((extChartAt I x).left_inv hz)

/-- **Regularity from the derivatives along curves**: let `d/dt G(c(t)) = ∑ₖ Fₖ(c(t)) ⟪c', Uₖ⟫` for
all smooth curves `c`, with smooth vector fields `Uₖ` and functions `Fₖ` of class `C^n`. Then `G` is
of class `C^(n+1)`. -/
theorem contMDiff_succ_of_hasDerivWithinAt_curves (hU : ∀ k, CMDiff ∞ (T% (U k)))
    (hG : ∀ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c → ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => G (c r))
        (∑ k, F k (c t) * inner ℝ (velocity I c t) (U k (c t))) (Icc 0 1) t) {n : ℕ}
    (hF : ∀ k, CMDiff n (F k)) : CMDiff (n + 1) G := by
  intro x
  obtain ⟨S, a, hS, hSu, hSt, hxS, hSx, ha, h⟩ := exists_chart_curves hU hG x
  set ψ := (extChartAt I x).symm with hψ
  have hψs : ContMDiffOn 𝓘(ℝ, E) I n ψ S :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).mono hSt).of_le (by exact_mod_cast le_top)
  have h1 : ContDiffOn ℝ n (fun y => ∑ k, F k (ψ y) • a k y) S :=
    ContDiffOn.sum fun k _ => (contMDiffOn_iff_contDiffOn.1 ((hF k).comp_contMDiffOn hψs)).smul
      ((ha k).of_le (by exact_mod_cast le_top))
  have h2 : ContDiffOn ℝ (n + 1) (fun y => G (ψ y)) S :=
    (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hSu).2 ⟨by simp, _, h1, fun y hy =>
      hasFDerivWithinAt_of_curves hS h hy (h1.continuousOn y hy)⟩
  have h3 : ContMDiffAt I 𝓘(ℝ, E) (n + 1) (extChartAt I x) x := contMDiffAt_extChartAt
  have h4 : ContMDiffWithinAt I 𝓘(ℝ, ℝ) (n + 1) (fun z => G (ψ (extChartAt I x z)))
      (extChartAt I x ⁻¹' S) x :=
    (h2.contMDiffOn _ hxS).comp x h3.contMDiffWithinAt fun z hz => hz
  refine (h4.contMDiffAt hSx).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with z hz
  exact (congrArg G ((extChartAt I x).left_inv hz)).symm

end curves

end
