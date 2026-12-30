/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.Space
import Geomlib.Manifold.WeakFDeriv
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Comparison of the spaces of forms with Mathlib's `Lp`

## Main statements

* `LpForm.functionIsometry`: forms of degree 0 on a manifold are functions, and the space `LpForm`
  of forms of degree 0 is Mathlib's space `Lp F p μ`.
* `LpForm.euclideanIsometry`: on a Euclidean space `V`, a form is a function on `V` with values in
  the alternating maps, and `LpForm` is Mathlib's space `Lp (FormFibre V F n) p μ`; in particular
  for the measure `volume`.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Forms of degree 0 -/

section functions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p : ℝ≥0∞} {μ : Measure M}

omit [MeasurableSpace M] in
/-- The norm of a function as a form of degree 0. -/
@[simp]
theorem formNorm_mzeroForm (u : M → F) (x : M) : formNorm (mzeroForm I u x) = ‖u x‖ := by
  rw [formNorm_of_isEmpty]
  rfl

variable [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem aestronglyMeasurableForm_mzeroForm_iff {u : M → F} :
    AEStronglyMeasurableForm I (mzeroForm I u) μ ↔ AEStronglyMeasurable u μ := by
  have key : ∀ e : OpenPartialHomeomorph M E,
      AEStronglyMeasurable (fun x => formInChart I e (mzeroForm I u) (e x)) (μ.restrict e.source) ↔
        AEStronglyMeasurable u (μ.restrict e.source) := by
    intro e
    rw [← (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E F
      (Fin 0)).isometry.isEmbedding.aestronglyMeasurable_comp_iff]
    refine aestronglyMeasurable_congr ?_
    filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx
    rw [formInChart_mzeroForm, zeroForm, Function.comp_apply, e.left_inv hx]
    rfl
  refine ⟨fun h => ?_, fun h e _ => (key e).2 h.restrict⟩
  obtain ⟨t, ht, hcov⟩ := exists_countable_cover_interiorChartAt I (M := M)
  have := ht.to_subtype
  have h0 : μ = μ.restrict (⋃ x : t, (interiorChartAt I (x : M)).source) := by
    rw [iUnion_coe_set, hcov, Measure.restrict_univ]
  rw [h0, aestronglyMeasurable_iUnion_iff]
  exact fun x => (key _).1 (h _ (isSmoothChart_interiorChartAt (x : M)))

theorem memLpForm_mzeroForm_iff {u : M → F} : MemLpForm I (mzeroForm I u) p μ ↔ MemLp u p μ := by
  constructor
  · intro h
    refine (memLp_norm_iff (aestronglyMeasurableForm_mzeroForm_iff.1 h.aestronglyMeasurable)).1 ?_
    simpa only [formNorm_mzeroForm] using h.memLp_formNorm
  · intro h
    refine ⟨aestronglyMeasurableForm_mzeroForm_iff.2 h.aestronglyMeasurable, ?_⟩
    simpa only [formNorm_mzeroForm] using h.norm

variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [Fact (1 ≤ p)]

variable (I F p μ) in
/-- **The space `LpForm` in degree 0 is Mathlib's space `Lp` of functions.** The function `f`
corresponds to the form `mzeroForm I f`. -/
noncomputable def LpForm.functionIsometry (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] : Lp F p μ ≃ₗᵢ[𝕜] LpForm I F 0 p μ :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun f => (memLpForm_mzeroForm_iff.2 (Lp.memLp f)).toLp
      map_add' := fun f g => by
        rw [← LpForm.toLp_add, MemLpForm.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [mzeroForm, hx]
        rfl
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← LpForm.toLp_const_smul, MemLpForm.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [mzeroForm, hx]
        rfl
      norm_map' := fun f => by
        refine (LpForm.norm_toLp (memLpForm_mzeroForm_iff.2 (Lp.memLp f))).trans ?_
        simp only [formNorm_mzeroForm]
        rw [eLpNorm_norm _ (Lp.aestronglyMeasurable f), Lp.norm_def] }
    fun u => by
      obtain ⟨f, hf⟩ := mzeroForm_surjective (I := I) (u : ∀ x : M, _)
      have h : MemLp f p μ := memLpForm_mzeroForm_iff.1 (hf ▸ u.memLpForm)
      refine ⟨h.toLp f, (LpForm.toLp_eq_iff _).2 ?_⟩
      filter_upwards [h.coeFn_toLp] with x hx
      rw [mzeroForm, hx, ← hf]
      rfl

theorem LpForm.coeFn_functionIsometry (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (f : Lp F p μ) :
    ∀ᵐ x ∂μ, functionIsometry I F p μ 𝕜 f x = mzeroForm I f x :=
  coeFn_toLp (memLpForm_mzeroForm_iff.2 (Lp.memLp f))

end functions

/-! ### Forms on a Euclidean space -/

section euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {p : ℝ≥0∞}

/-- The metric of a Euclidean space is continuous. -/
instance : IsContinuousRiemannianBundle V (fun x : V => TangentSpace 𝓘(ℝ, V) x) := by
  obtain ⟨g, hg, h⟩ := (inferInstance :
    IsContMDiffRiemannianBundle 𝓘(ℝ, V) 0 V (fun x : V => TangentSpace 𝓘(ℝ, V) x)).exists_contMDiff
  exact ⟨g, hg.continuous, h⟩

/-- The tangent space of a Euclidean space `V` at `x`, with the metric of Mathlib, is isometric to
`V` by the identity. -/
noncomputable def tangentSpaceIsometry (x : V) : TangentSpace 𝓘(ℝ, V) x ≃ₗᵢ[ℝ] V :=
  ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toLinearEquiv, fun _ =>
    norm_tangentSpace_vectorSpace.symm⟩

/-- The norm of a form at the point `x`, computed in the tangent space, is its norm on `V`. -/
theorem formNorm_tangentSpace (ω : V → V [⋀^Fin n]→L[ℝ] F) (x : V) :
    formNorm (V := TangentSpace 𝓘(ℝ, V) x) (ω x) = ‖(FormFibre.equivL V F n).symm (ω x)‖ :=
  (formNorm_comp_linearIsometryEquiv ℝ (tangentSpaceIsometry x) (ω x)).trans
    (FormFibre.norm_eq_formNorm _).symm

/-- The inner product of two forms at the point `x`, computed in the tangent space, is the inner
product on `V`. -/
theorem formInner_tangentSpace {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] (ω η : V → V [⋀^Fin n]→L[ℝ] F) (x : V) :
    formInner 𝕜 (V := TangentSpace 𝓘(ℝ, V) x) (ω x) (η x) =
      inner 𝕜 ((FormFibre.equivL V F n).symm (ω x)) ((FormFibre.equivL V F n).symm (η x)) :=
  formInner_comp_linearIsometryEquiv (tangentSpaceIsometry x) (ω x) (η x)

/-- On a Euclidean space the value of a form on the vectors `w i` is bounded by the norm of the
form. -/
theorem norm_apply_le_formNorm_tangentSpace (ω : V → V [⋀^Fin n]→L[ℝ] F) (w : Fin n → V) (x : V) :
    ‖ω x w‖ ≤ formNorm (V := TangentSpace 𝓘(ℝ, V) x) (ω x) * ∏ i, ‖w i‖ := by
  rw [formNorm_tangentSpace, FormFibre.norm_eq_formNorm]
  exact norm_apply_le_formNorm ℝ (ω x) w

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V}

/-- **On a Euclidean space** a form is in `L^p` if and only if it is as a function with values in
the alternating maps. -/
theorem memLpForm_iff_memLp {ω : V → V [⋀^Fin n]→L[ℝ] F} :
    MemLpForm 𝓘(ℝ, V) ω p μ ↔ MemLp (fun x => (FormFibre.equivL V F n).symm (ω x)) p μ := by
  have h1 : AEStronglyMeasurableForm 𝓘(ℝ, V) ω μ ↔
      AEStronglyMeasurable (fun x => (FormFibre.equivL V F n).symm (ω x)) μ := by
    rw [aestronglyMeasurableForm_iff]
    exact (FormFibre.equivL V F n).symm.toHomeomorph.isEmbedding.aestronglyMeasurable_comp_iff.symm
  constructor
  · intro h
    refine (memLp_norm_iff (h1.1 h.aestronglyMeasurable)).1 ?_
    simpa only [formNorm_tangentSpace] using h.memLp_formNorm
  · intro h
    refine ⟨h1.2 h.aestronglyMeasurable, ?_⟩
    simpa only [formNorm_tangentSpace] using h.norm

/-- On a Euclidean space, for a finite measure, the value of a form in `L^p` on fixed vectors is
integrable. -/
theorem MemLpForm.integrable_apply [IsFiniteMeasure μ] {ω : V → V [⋀^Fin n]→L[ℝ] F}
    (h : MemLpForm 𝓘(ℝ, V) ω p μ) (hp : 1 ≤ p) (w : Fin n → V) :
    Integrable (fun x => ω x w) μ := by
  have h1 := memLpForm_iff_memLp.1 h
  exact ((ContinuousAlternatingMap.apply ℝ V F w).comp
    (FormFibre.equivL V F n).toContinuousLinearMap).integrable_comp (h1.integrable hp)

variable [Fact (1 ≤ p)]

variable (V F n p μ) in
/-- **On a Euclidean space the space `LpForm` is Mathlib's space `Lp`** of functions with values in
the alternating maps, for every measure and in particular for `volume`. -/
noncomputable def LpForm.euclideanIsometry (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] : LpForm 𝓘(ℝ, V) F n p μ ≃ₗᵢ[𝕜] Lp (FormFibre V F n) p μ :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun u => (memLpForm_iff_memLp.1 u.memLpForm).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [LpForm.coeFn_add u v] with x hx
        rw [hx]
        rfl
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [LpForm.coeFn_smul c u] with x hx
        rw [hx]
        rfl
      norm_map' := fun u => by
        have h := memLpForm_iff_memLp.1 u.memLpForm
        refine (Lp.norm_toLp _ h).trans ?_
        rw [← eLpNorm_norm _ h.aestronglyMeasurable, LpForm.norm_def]
        exact congrArg (fun f => (eLpNorm f p μ).toReal)
          (funext fun x => (formNorm_tangentSpace u x).symm) }
    fun f => by
      have h : MemLpForm 𝓘(ℝ, V) (fun x => FormFibre.equivL V F n (f x)) p μ :=
        memLpForm_iff_memLp.2 (Lp.memLp f)
      refine ⟨h.toLp, Lp.ext ((memLpForm_iff_memLp.1 h.toLp.memLpForm).coeFn_toLp.trans ?_)⟩
      filter_upwards [LpForm.coeFn_toLp h] with x hx
      rw [hx]
      rfl

/-- The isometry does not change the form. -/
theorem LpForm.coeFn_euclideanIsometry (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (u : LpForm 𝓘(ℝ, V) F n p μ) :
    ∀ᵐ x ∂μ, FormFibre.equivL V F n (euclideanIsometry V F n p μ 𝕜 u x) = u x :=
  (memLpForm_iff_memLp.1 u.memLpForm).coeFn_toLp

/-- On a Euclidean space, for a finite measure, the integral of the value of a form on fixed vectors
is a continuous function on `L^p`. -/
theorem LpForm.continuous_integral_apply [IsFiniteMeasure μ] (w : Fin n → V) :
    Continuous fun v : LpForm 𝓘(ℝ, V) F n p μ => ∫ x, (v x : V [⋀^Fin n]→L[ℝ] F) w ∂μ := by
  have hp : 1 ≤ p := Fact.out
  let A : FormFibre V F n →L[ℝ] F := (ContinuousAlternatingMap.apply ℝ V F w).comp
    (FormFibre.equivL V F n).toContinuousLinearMap
  have h1 : Continuous fun f : Lp (FormFibre V F n) p μ => ∫ x, A (f x) ∂μ := by
    refine continuous_iff_continuousAt.2 fun f => tendsto_integral_of_L1' _
      (Eventually.of_forall fun g => A.integrable_comp ((Lp.memLp g).integrable hp)) ?_
    have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun g : Lp (FormFibre V F n) p μ => g) f).1
      (tendsto_id (x := 𝓝 f))
    have hc : ‖A‖₊ * μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ⊤ := by
      refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg ?_
        (measure_ne_top _ _))
      rw [ENNReal.toReal_one, div_one, sub_nonneg]
      rcases eq_or_ne p ⊤ with rfl | hp'
      · simp
      · rw [one_div]
        exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp' hp)
    have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr hc)
    rw [mul_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun g => ?_
    have h4 : eLpNorm ((fun x => A (g x)) - fun x => A (f x)) 1 μ ≤
        ‖A‖₊ * eLpNorm (⇑g - ⇑f) 1 μ := by
      refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        ((A.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)).sub
          (A.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)))
        (Eventually.of_forall fun x => ?_) 1
      rw [Pi.sub_apply, Pi.sub_apply, ← map_sub]
      exact A.le_opNNNorm _
    refine h4.trans ?_
    rw [mul_assoc, mul_comm (μ univ ^ _)]
    gcongr
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
      ((Lp.aestronglyMeasurable g).sub (Lp.aestronglyMeasurable f))
  refine (h1.comp (euclideanIsometry V F n p μ ℝ).continuous).congr fun v => ?_
  refine integral_congr_ae ?_
  filter_upwards [coeFn_euclideanIsometry ℝ v] with x hx
  exact congrArg (fun a : V [⋀^Fin n]→L[ℝ] F => a w) hx

/-- The case of the measure `volume` and `p = 2`. -/
noncomputable example :
    LpForm 𝓘(ℝ, V) F n 2 (volume : Measure V) ≃ₗᵢ[ℝ]
      Lp (FormFibre V F n) 2 (volume : Measure V) :=
  LpForm.euclideanIsometry V F n 2 volume ℝ

end euclidean
