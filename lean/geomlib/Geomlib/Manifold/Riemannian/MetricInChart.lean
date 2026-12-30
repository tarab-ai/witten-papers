/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.FormInChart
import Geomlib.Manifold.Riemannian.FormInner
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# A Riemannian metric in a chart

A Riemannian metric on `M` is given in Mathlib by the classes
`RiemannianBundle (fun x : M => TangentSpace I x)` and, if it is continuous,
`IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)`.

## Main statements

* `metricInChart I e y u w = ⟪D_y u, D_y w⟫`, where `D_y` is the derivative of `e.symm` at `y`: the
  coefficients of the metric in the chart `e`.
* `continuousOn_metricInChart`: they are continuous.
* `metricInChart_transition`: the change of the chart.
* `exists_norm_chartDerivSymm_comparison`: on compact subsets of the chart the norm of `E` and the
  norm of the metric are comparable.
* `exists_formNorm_comparison`: the same for differential forms.
-/

open Set Filter
open scoped Manifold Topology

/-- On a compact set a continuous family of positive definite bilinear forms is comparable with the
square of the norm. -/
theorem IsCompact.exists_bilin_comparison {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set X}
    (hK : IsCompact K) {g : X → E →L[ℝ] E →L[ℝ] ℝ} (hg : ContinuousOn g K)
    (hpos : ∀ y ∈ K, ∀ u, u ≠ 0 → 0 < g y u u) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ u, g y u u ≤ C * ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 ≤ C * g y u u := by
  have := FiniteDimensional.proper_real E
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (E := E →L[ℝ] E →L[ℝ] ℝ) hg
  -- the reciprocal of `g y u u` on the unit sphere
  have hcs : ContinuousOn (fun p : X × E => (g p.1 p.2 p.2)⁻¹)
      (K ×ˢ Metric.sphere (0 : E) 1) := by
    refine ContinuousOn.inv₀ ?_ fun p hp => (hpos p.1 hp.1 p.2 ?_).ne'
    · have h1 : ContinuousOn (fun p : X × E => g p.1) (K ×ˢ Metric.sphere (0 : E) 1) :=
        hg.comp continuousOn_fst fun p hp => hp.1
      exact (h1.clm_apply continuousOn_snd).clm_apply continuousOn_snd
    · exact ne_zero_of_mem_unit_sphere (⟨p.2, hp.2⟩ : Metric.sphere (0 : E) 1)
  obtain ⟨B, hB⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hcs
  refine ⟨|A| + |B| + 1, by positivity, fun y hy u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hpu := hpos y hy u hu
  constructor
  · calc g y u u ≤ ‖g y u u‖ := le_abs_self _
      _ ≤ ‖g y‖ * ‖u‖ * ‖u‖ := (g y).le_opNorm₂ u u
      _ ≤ (|A| + |B| + 1) * ‖u‖ * ‖u‖ := by
        gcongr
        linarith [hA y hy, le_abs_self A, abs_nonneg B]
      _ = _ := by ring
  · have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    have hs : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu']
    have h1 := (le_abs_self _).trans (hB (y, ‖u‖⁻¹ • u) ⟨hy, hs⟩)
    simp only [map_smul, _root_.smul_apply, smul_eq_mul] at h1
    have h2 : (‖u‖⁻¹ * (‖u‖⁻¹ * g y u u))⁻¹ = ‖u‖ ^ 2 / g y u u := by field_simp
    rw [h2, div_le_iff₀ hpu] at h1
    refine h1.trans ?_
    gcongr
    linarith [le_abs_self B, abs_nonneg A]

/-- The norm `formNorm` of an alternating map and the operator norm of its composition with an
invertible linear map `D` are comparable, with constants that depend on `D` only through its bounds
from above and below. -/
theorem formNorm_comparison_of_bijective {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} {D : E →L[ℝ] V} (hD : Function.Bijective D) {C : ℝ} (hC : 0 < C)
    (h : ∀ u, ‖D u‖ ≤ C * ‖u‖ ∧ ‖u‖ ≤ C * ‖D u‖) (α : V [⋀^Fin n]→L[ℝ] F) :
    ‖α.compContinuousLinearMap D‖ ≤
        √((n.factorial : ℝ) * (Module.finrank ℝ V : ℝ) ^ n) * C ^ n * formNorm α ∧
      formNorm α ≤ √((n.factorial : ℝ)⁻¹ * (Module.finrank ℝ V : ℝ) ^ n) * C ^ n *
        ‖α.compContinuousLinearMap D‖ := by
  have h1 : ‖α.compContinuousLinearMap D‖ ≤ ‖α‖ * C ^ n := by
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
    calc ‖α fun i => D (v i)‖ ≤ ‖α‖ * ∏ i, ‖D (v i)‖ := α.le_opNorm _
      _ ≤ ‖α‖ * ∏ i, C * ‖v i‖ := by
        gcongr with i _
        exact (h _).1
      _ = _ := by simp [Finset.prod_mul_distrib, mul_assoc]
  have h2 : ‖α‖ ≤ ‖α.compContinuousLinearMap D‖ * C ^ n := by
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
    choose w hw using fun i => hD.surjective (v i)
    have h3 : α v = α.compContinuousLinearMap D w := congrArg α (funext fun i => (hw i).symm)
    calc ‖α v‖ = ‖α.compContinuousLinearMap D w‖ := by rw [h3]
      _ ≤ ‖α.compContinuousLinearMap D‖ * ∏ i, ‖w i‖ :=
        ContinuousAlternatingMap.le_opNorm _ _
      _ ≤ ‖α.compContinuousLinearMap D‖ * ∏ i, C * ‖v i‖ := by
        gcongr with i _
        rw [← hw i]
        exact (h _).2
      _ = _ := by simp [Finset.prod_mul_distrib, mul_assoc]
  constructor
  · calc _ ≤ ‖α‖ * C ^ n := h1
      _ ≤ √((n.factorial : ℝ) * (Module.finrank ℝ V : ℝ) ^ n) * formNorm α * C ^ n := by
        gcongr
        exact norm_le_mul_formNorm α
      _ = _ := by ring
  · have h4 : formNorm α ≤ √((n.factorial : ℝ)⁻¹ * (Module.finrank ℝ V : ℝ) ^ n) * ‖α‖ := by
      refine (sq_le_sq₀ (formNorm_nonneg _) (by positivity)).1 ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact formNorm_le α
    calc _ ≤ _ := h4
      _ ≤ √((n.factorial : ℝ)⁻¹ * (Module.finrank ℝ V : ℝ) ^ n) *
          (‖α.compContinuousLinearMap D‖ * C ^ n) := by gcongr
      _ = _ := by ring

open Bundle

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e e' : OpenPartialHomeomorph M E}

/-- The coordinate vector field of a smooth chart for the vector `u` is continuous. -/
theorem IsSmoothChart.continuousOn_chartDerivSymm [IsManifold I ∞ M] (he : IsSmoothChart I e)
    (u : E) : ContinuousOn
      (fun y => (⟨e.symm y, chartDerivSymm I e y u⟩ : TangentBundle I M)) e.target := by
  have := IsManifold.of_le (I := I) (M := M) (m := 1) (n := ∞) (by simp)
  have h := (he.contMDiffOn_symm.of_le (m := 1) (by simp)).continuousOn_tangentMapWithin (by simp)
    e.open_target.uniqueMDiffOn
  have h2 : ContinuousOn (fun y : E => (⟨y, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u⟩ :
      TangentBundle 𝓘(ℝ, E) E)) e.target := by
    apply Continuous.continuousOn
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  refine (h.comp h2 fun y hy => hy).congr fun y hy => ?_
  simp only [Function.comp, tangentMapWithin, chartDerivSymm]
  rw [mfderivWithin_of_isOpen e.open_target hy]
  rfl

variable [RiemannianBundle (fun x : M => TangentSpace I x)]

variable (I) in
/-- **The metric in the chart `e`** at the point `y`: the bilinear form
`(u, w) ↦ ⟪D_y u, D_y w⟫` on `E`, where `D_y` is the derivative of `e.symm` at `y`. -/
noncomputable def metricInChart (e : OpenPartialHomeomorph M E) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ (E := TangentSpace I (e.symm y))).bilinearComp (chartDerivSymm I e y)
    (chartDerivSymm I e y)

theorem metricInChart_apply (e : OpenPartialHomeomorph M E) (y u w : E) :
    metricInChart I e y u w = inner ℝ (chartDerivSymm I e y u) (chartDerivSymm I e y w) := rfl

theorem metricInChart_self (e : OpenPartialHomeomorph M E) (y u : E) :
    metricInChart I e y u u = ‖chartDerivSymm I e y u‖ ^ 2 :=
  real_inner_self_eq_norm_sq (F := TangentSpace I (e.symm y)) _

theorem metricInChart_comm (e : OpenPartialHomeomorph M E) (y u w : E) :
    metricInChart I e y u w = metricInChart I e y w u :=
  real_inner_comm (F := TangentSpace I (e.symm y)) _ _

theorem metricInChart_pos (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target) {u : E}
    (hu : u ≠ 0) : 0 < metricInChart I e y u u := by
  rw [metricInChart_self]
  have h : chartDerivSymm I e y u ≠ 0 := fun h => hu <|
    (he.bijective_chartDerivSymm hy).injective (h.trans (map_zero _).symm)
  positivity

/-- The inner product at a point of `M`, evaluated at vectors of `E`, depends on the point only. -/
theorem TangentSpace.inner_congr_point {p q : M} (h : p = q) (u w : E) :
    inner ℝ (E := TangentSpace I p) u w = inner ℝ (E := TangentSpace I q) u w := by
  subst h
  rfl

/-- The metric in the chart at the point `e x`, by vectors in the tangent space at `x`. -/
theorem metricInChart_apply_chart (he : IsSmoothChart I e) {x : M} (hx : x ∈ e.source) (u w : E) :
    metricInChart I e (e x) u w =
      inner ℝ ((he.mfderivEquiv hx).symm u) ((he.mfderivEquiv hx).symm w) :=
  TangentSpace.inner_congr_point (I := I) (e.left_inv hx) (chartDerivSymm I e (e x) u : E)
    (chartDerivSymm I e (e x) w : E)

/-- **The change of the chart**: `g'_y(u, w) = g_{T y}(DT_y u, DT_y w)` for the transition map
`T`. -/
theorem metricInChart_transition (he : IsSmoothChart I e) (he' : IsSmoothChart I e') {y : E}
    (hy : y ∈ chartSet e' e.source) (u w : E) :
    metricInChart I e' y u w = metricInChart I e ((e ∘ e'.symm) y)
      (fderiv ℝ (e ∘ e'.symm) y u) (fderiv ℝ (e ∘ e'.symm) y w) := by
  rw [metricInChart_apply, metricInChart_apply]
  refine (TangentSpace.inner_congr_point (I := I) (e.left_inv hy.2).symm
    (chartDerivSymm I e' y u : E) (chartDerivSymm I e' y w : E)).trans ?_
  exact congrArg₂ (inner ℝ (E := TangentSpace I (e.symm ((e ∘ e'.symm) y))))
    (chartDerivSymm_transition he he' hy u) (chartDerivSymm_transition he he' hy w)

variable [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem continuousOn_metricInChart_apply (he : IsSmoothChart I e) (u w : E) :
    ContinuousOn (fun y => metricInChart I e y u w) e.target := by
  have := IsManifold.of_le (I := I) (M := M) (m := 1) (n := ∞) (by simp)
  exact ContinuousOn.inner_bundle (F := E) (E := fun x : M => TangentSpace I x) (b := e.symm)
    (he.continuousOn_chartDerivSymm u) (he.continuousOn_chartDerivSymm w)

variable [FiniteDimensional ℝ E]

/-- **The metric is continuous in every smooth chart.** -/
theorem continuousOn_metricInChart (he : IsSmoothChart I e) :
    ContinuousOn (metricInChart I e) e.target :=
  continuousOn_clm_apply.2 fun u => continuousOn_clm_apply.2 fun w =>
    continuousOn_metricInChart_apply he u w

/-- **Comparison of the norms.** On a compact subset of a smooth chart the norm of `E` and the norm
of the metric are comparable. -/
theorem exists_norm_chartDerivSymm_comparison (he : IsSmoothChart I e) {K : Set E}
    (hK : IsCompact K) (hKe : K ⊆ e.target) : ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ u : E,
      ‖chartDerivSymm I e y u‖ ≤ C * ‖u‖ ∧ ‖u‖ ≤ C * ‖chartDerivSymm I e y u‖ := by
  obtain ⟨C, hC, h⟩ := hK.exists_bilin_comparison ((continuousOn_metricInChart he).mono hKe)
    fun y hy u hu => metricInChart_pos he (hKe hy) hu
  have key : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ C * b ^ 2 → a ≤ √C * b := by
    intro a b ha hb h
    refine (sq_le_sq₀ ha (by positivity)).1 ?_
    rwa [mul_pow, Real.sq_sqrt hC.le]
  refine ⟨√C, by positivity, fun y hy u => ?_⟩
  have h1 := h y hy u
  rw [metricInChart_self] at h1
  exact ⟨key (norm_nonneg _) (norm_nonneg _) h1.1, key (norm_nonneg _) (norm_nonneg _) h1.2⟩

/-- **Comparison of the norms of differential forms.** On a compact subset of a smooth chart the
norm `formNorm` of a form and the operator norm of its expression in the chart are comparable, with
a constant that does not depend on the form. -/
theorem exists_formNorm_comparison (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
    (he : IsSmoothChart I e) {K : Set E} (hK : IsCompact K) (hKe : K ⊆ e.target) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
      ‖formInChart I e ω y‖ ≤ C * formNorm (ω (e.symm y)) ∧
        formNorm (ω (e.symm y)) ≤ C * ‖formInChart I e ω y‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_chartDerivSymm_comparison he hK hKe
  let d : ℝ := Module.finrank ℝ E
  let A : ℝ := √((n.factorial : ℝ) * d ^ n) * C ^ n
  let B : ℝ := √((n.factorial : ℝ)⁻¹ * d ^ n) * C ^ n
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨A + B + 1, by positivity, fun y hy ω => ?_⟩
  obtain ⟨h1, h2⟩ := formNorm_comparison_of_bijective (V := TangentSpace I (e.symm y))
    (he.bijective_chartDerivSymm (hKe hy)) hC (h y hy) (ω (e.symm y))
  have h3 : A ≤ A + B + 1 := by linarith
  have h4 : B ≤ A + B + 1 := by linarith
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right h3 (formNorm_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))⟩
