/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.ExtDeriv
import Geomlib.Manifold.Riemannian.Frame
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# Measurable differential forms

`AEStronglyMeasurableForm I ω μ` says that the form `ω` on `M` is almost everywhere strongly
measurable for the measure `μ`: in every smooth chart. With a measurable orthonormal frame `L` the
form becomes the function `L.inFrame ω` with values in a fixed space, and `ω` is measurable if and
only if this function is.

## Main statements

* `AEStronglyMeasurableForm.of_charts`: countably many charts which cover almost all of `M` are
  enough.
* `aestronglyMeasurableForm_iff`: on a vector space this is `AEStronglyMeasurable`.
* `aestronglyMeasurableForm_iff_inFrame`: the description by a measurable frame.
* `norm_inFrame`, `inner_inFrame`: the frame preserves norms and inner products; hence
  `AEStronglyMeasurableForm.formNorm`, `AEStronglyMeasurableForm.formInner`.
* `ContMDiffFormOn.continuousOn_formInner`, `ContMDiffFormOn.continuousOn_formNorm`: for continuous
  forms the inner product and the norm are continuous functions.
* `AEStronglyMeasurableForm.oneWedge_mvfderiv`, `AEStronglyMeasurableForm.curryLeft_mvfderiv`:
  `dχ ∧ ω` and the contraction of `ω` with the gradient of `χ` are measurable for every function
  `χ`.
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Composition with linear maps that depend on a point -/

section composition

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The composition `α ∘ A` depends continuously on the alternating map `α` and the linear map
`A`. -/
theorem ContinuousAlternatingMap.continuous_compContinuousLinearMap_prod :
    Continuous fun p : (E [⋀^Fin n]→L[ℝ] F) × (E' →L[ℝ] E) =>
      p.1.compContinuousLinearMap p.2 :=
  continuous_iff_continuousAt.2 fun p =>
    (ContinuousAlternatingMap.hasStrictFDerivAt_compContinuousLinearMap
      p).hasFDerivAt.continuousAt

/-- The inverse of a measurable family of invertible linear maps is measurable. -/
theorem Measurable.clm_inverse [CompleteSpace E] {X : Type*} [MeasurableSpace X]
    {f : X → E →L[ℝ] E'} (hf : Measurable f)
    (h : ∀ x, (f x).IsInvertible) :
    Measurable fun x => ContinuousLinearMap.inverse (f x) := by
  intro S hS
  have h1 : ContinuousOn (ContinuousLinearMap.inverse : (E →L[ℝ] E') → E' →L[ℝ] E)
      {T | T.IsInvertible} := by
    rintro _ ⟨T, rfl⟩
    exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) T).continuousAt.continuousWithinAt
  convert hf (ContinuousOn.measurableSet_inter_preimage h1
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.measurableSet hS) using 1
  ext x
  exact ⟨fun hx => ⟨h x, hx⟩, fun hx => hx.2⟩

end composition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] {n : ℕ}
  {e : OpenPartialHomeomorph M E} {μ ν : Measure M}
  {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

variable (I) in
/-- **The form `ω` is almost everywhere strongly measurable** for the measure `μ`: in every smooth
chart. This is meant for smooth manifolds without boundary. -/
def AEStronglyMeasurableForm (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (μ : Measure M) :
    Prop :=
  ∀ e : OpenPartialHomeomorph M E, IsSmoothChart I e →
    AEStronglyMeasurable (fun x => formInChart I e ω (e x)) (μ.restrict e.source)

namespace AEStronglyMeasurableForm

theorem mono_ac (h : AEStronglyMeasurableForm I ω μ) (hν : ν ≪ μ) :
    AEStronglyMeasurableForm I ω ν :=
  fun e he => (h e he).mono_ac (hν.restrict _)

theorem mono_measure (h : AEStronglyMeasurableForm I ω μ) (hν : ν ≤ μ) :
    AEStronglyMeasurableForm I ω ν := h.mono_ac (Measure.absolutelyContinuous_of_le hν)

theorem restrict (h : AEStronglyMeasurableForm I ω μ) (s : Set M) :
    AEStronglyMeasurableForm I ω (μ.restrict s) := h.mono_measure Measure.restrict_le_self

theorem zero (μ : Measure M) :
    AEStronglyMeasurableForm I (fun x => (0 : TangentSpace I x [⋀^Fin n]→L[ℝ] F)) μ :=
  fun e _ => (aestronglyMeasurable_const (b := (0 : E [⋀^Fin n]→L[ℝ] F)) :
    AEStronglyMeasurable (fun _ : M => (0 : E [⋀^Fin n]→L[ℝ] F)) (μ.restrict e.source))

theorem add (h : AEStronglyMeasurableForm I ω μ) (h' : AEStronglyMeasurableForm I ω' μ) :
    AEStronglyMeasurableForm I (fun x => ω x + ω' x) μ := fun e he => (h e he).add (h' e he)

theorem neg (h : AEStronglyMeasurableForm I ω μ) :
    AEStronglyMeasurableForm I (fun x => -ω x) μ := fun e he => (h e he).neg

theorem sub (h : AEStronglyMeasurableForm I ω μ) (h' : AEStronglyMeasurableForm I ω' μ) :
    AEStronglyMeasurableForm I (fun x => ω x - ω' x) μ := fun e he => (h e he).sub (h' e he)

/-- The scalars may be real numbers, or complex numbers if `F` is a complex vector space. -/
theorem const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (h : AEStronglyMeasurableForm I ω μ) (c : 𝕜) :
    AEStronglyMeasurableForm I (fun x => c • ω x) μ := fun e he => (h e he).const_smul c

variable [BorelSpace M]

theorem congr_ae (h : AEStronglyMeasurableForm I ω μ) (h' : ∀ᵐ x ∂μ, ω x = ω' x) :
    AEStronglyMeasurableForm I ω' μ := by
  refine fun e he => (h e he).congr ?_
  filter_upwards [ae_restrict_mem e.open_source.measurableSet, ae_restrict_of_ae h'] with x hx hx'
  exact (formInChart_apply_chart_inj he hx).2 hx'

/-- The product with a measurable function. -/
theorem smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (h : AEStronglyMeasurableForm I ω μ) {χ : M → 𝕜} (hχ : AEStronglyMeasurable χ μ) :
    AEStronglyMeasurableForm I (fun x => χ x • ω x) μ := by
  refine fun e he => (hχ.restrict.smul (h e he)).congr ?_
  filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx
  rw [formInChart_smul, e.left_inv hx]
  rfl

/-- A form that is set to zero outside a measurable set. -/
theorem piecewise_zero (h : AEStronglyMeasurableForm I ω μ) {s : Set M} [∀ x, Decidable (x ∈ s)]
    (hs : MeasurableSet s) : AEStronglyMeasurableForm I (fun x => if x ∈ s then ω x else 0) μ := by
  have h1 : AEStronglyMeasurable (s.indicator fun _ => (1 : ℝ)) μ :=
    aestronglyMeasurable_const.indicator hs
  refine (h.smul h1).congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx]

/-- **Pointwise limits** almost everywhere of a sequence of measurable forms are measurable. The
limit is taken in one of the equivalent norms of the alternating maps at the point. -/
theorem of_tendsto_ae {ω : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {ω₀ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : ∀ i, AEStronglyMeasurableForm I (ω i) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => ω i x) atTop (𝓝 (ω₀ x))) :
    AEStronglyMeasurableForm I ω₀ μ := by
  refine fun e he => aestronglyMeasurable_of_tendsto_ae atTop (fun i => h i e he) ?_
  filter_upwards [ae_restrict_mem e.open_source.measurableSet, ae_restrict_of_ae hlim] with x hx hx'
  simp only [formInChart_apply_chart he hx]
  exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM
    ((he.mfderivEquiv hx).symm : E →L[ℝ] TangentSpace I x)).continuous.tendsto _).comp hx'

/-- **The product `dχ ∧ ω` is measurable**, for every real function `χ`. It need not be
differentiable: `mvfderiv I χ` is zero where the derivative does not exist. -/
theorem oneWedge_mvfderiv [FiniteDimensional ℝ E] (h : AEStronglyMeasurableForm I ω μ)
    (χ : M → ℝ) : AEStronglyMeasurableForm I (fun x => oneWedge (mvfderiv I χ x) (ω x)) μ := by
  borelize E
  intro e he
  have h1 : AEStronglyMeasurable (fun x => fderiv ℝ (χ ∘ e.symm) (e x)) (μ.restrict e.source) :=
    ((measurable_fderiv ℝ (χ ∘ e.symm)).comp_aemeasurable
      (e.aemeasurable_restrict μ)).aestronglyMeasurable
  refine ((ContinuousAlternatingMap.oneWedgeL E F n).aestronglyMeasurable_comp₂ h1
    (h e he)).congr ?_
  filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx
  rw [ContinuousAlternatingMap.oneWedgeL_apply, formInChart_oneWedge,
    ← fderiv_comp_chart_symm he χ (e.map_source hx)]

/-- **Countably many charts are enough**, if they cover almost all of `M`. -/
theorem of_charts [FiniteDimensional ℝ E] {ι : Type*} [Countable ι]
    {g : ι → OpenPartialHomeomorph M E} (hg : ∀ i, IsSmoothChart I (g i))
    (hcov : ∀ᵐ x ∂μ, ∃ i, x ∈ (g i).source)
    (h : ∀ i, AEStronglyMeasurable (fun x => formInChart I (g i) ω (g i x))
      (μ.restrict (g i).source)) : AEStronglyMeasurableForm I ω μ := by
  borelize E
  intro e he
  have h1 : μ.restrict (⋃ i, e.source ∩ (g i).source) = μ.restrict e.source := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [hcov] with x hx
    rw [← inter_iUnion]
    exact and_iff_left (mem_iUnion.2 hx)
  rw [← h1, aestronglyMeasurable_iUnion_iff]
  intro i
  have h2 : AEStronglyMeasurable (fun x => fderiv ℝ (g i ∘ e.symm) (e x))
      (μ.restrict (e.source ∩ (g i).source)) :=
    ((measurable_fderiv ℝ (g i ∘ e.symm)).comp_aemeasurable
      ((e.aemeasurable_restrict μ).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl))).aestronglyMeasurable
  refine (ContinuousAlternatingMap.continuous_compContinuousLinearMap_prod.comp_aestronglyMeasurable
    (((h i).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).prodMk h2)).congr ?_
  filter_upwards [ae_restrict_mem (e.open_source.inter (g i).open_source).measurableSet] with x hx
  rw [formInChart_eq_formPullback (hg i) he ω (mem_chartSet_of_mem hx.1 hx.2), formPullback,
    Function.comp_apply (f := g i), e.left_inv hx.1]

/-- A continuous form is measurable for every measure. -/
theorem of_contMDiffFormOn [SecondCountableTopology M] (h : ContMDiffFormOn I 0 ω univ)
    (μ : Measure M) : AEStronglyMeasurableForm I ω μ := by
  intro e he
  have h1 := contDiffOn_zero.1 (h e he)
  rw [chartSet_univ] at h1
  exact (h1.comp e.continuousOn e.mapsTo).aestronglyMeasurable e.open_source.measurableSet

end AEStronglyMeasurableForm

/-- **On a vector space** the notion is Mathlib's `AEStronglyMeasurable`. -/
theorem aestronglyMeasurableForm_iff [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ω : E → E [⋀^Fin n]→L[ℝ] F} {μ : Measure E} :
    AEStronglyMeasurableForm 𝓘(ℝ, E) ω μ ↔ AEStronglyMeasurable ω μ := by
  constructor
  · intro h
    have h1 := h _ IsSmoothChart.refl
    rw [formInChart_refl] at h1
    simpa using h1
  · intro h
    refine AEStronglyMeasurableForm.of_charts (ι := Unit) (fun _ => IsSmoothChart.refl)
      (Eventually.of_forall fun x => ⟨(), mem_univ x⟩) fun _ => ?_
    rw [formInChart_refl]
    simpa using h

/-! ### Forms as functions, by a measurable frame -/

section frame

variable [RiemannianBundle (fun x : M => TangentSpace I x)]

namespace MeasurableFrame

/-- **The form `ω` in the frame `L`**: a function on `M` with values in the alternating maps of the
Euclidean space, with their inner product. -/
noncomputable def inFrame (L : MeasurableFrame I M)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (x : M) :
    FormFibre (EuclideanSpace ℝ (Fin (finrank ℝ E))) F n :=
  (ω x).compContinuousLinearMap ((L.iso x).toContinuousLinearEquiv :
    EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I x)

/-- The form with the expression `f` in the frame `L`. -/
noncomputable def ofFrame (L : MeasurableFrame I M)
    (f : M → FormFibre (EuclideanSpace ℝ (Fin (finrank ℝ E))) F n) (x : M) :
    TangentSpace I x [⋀^Fin n]→L[ℝ] F :=
  ContinuousAlternatingMap.compContinuousLinearMap (f x)
    ((L.iso x).symm.toContinuousLinearEquiv :
      TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))

variable (L : MeasurableFrame I M)

@[simp]
theorem inFrame_ofFrame (f : M → FormFibre (EuclideanSpace ℝ (Fin (finrank ℝ E))) F n) :
    L.inFrame (L.ofFrame f) = f := by
  funext x
  let α : EuclideanSpace ℝ (Fin (finrank ℝ E)) [⋀^Fin n]→L[ℝ] F := f x
  exact ContinuousAlternatingMap.ext fun v =>
    congrArg α (funext fun i => (L.iso x).symm_apply_apply (v i))

@[simp]
theorem ofFrame_inFrame (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    L.ofFrame (L.inFrame ω) = ω := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact congrArg (ω x) (funext fun i => (L.iso x).apply_symm_apply (v i))

theorem inFrame_injective :
    Function.Injective (L.inFrame : (∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) → _) :=
  Function.LeftInverse.injective (L.ofFrame_inFrame)

/-- The form in the frame, by its expression in a chart. -/
theorem inFrame_eq_formInChart (he : IsSmoothChart I e)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) {x : M} (hx : x ∈ e.source) :
    L.inFrame ω x = (formInChart I e ω (e x)).compContinuousLinearMap
      ((he.mfderivEquiv hx : TangentSpace I x →L[ℝ] E) ∘L ((L.iso x).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I x)) := by
  rw [formInChart_apply_chart he hx]
  exact ContinuousAlternatingMap.ext fun v => congrArg (ω x) (funext fun i =>
    ((he.mfderivEquiv hx).symm_apply_apply (L.iso x (v i))).symm)

/-- The expression of a form in a chart, by the form in the frame. -/
theorem formInChart_eq_inFrame (he : IsSmoothChart I e)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) {x : M} (hx : x ∈ e.source) :
    formInChart I e ω (e x) = ContinuousAlternatingMap.compContinuousLinearMap (L.inFrame ω x)
      (ContinuousLinearMap.inverse
        ((he.mfderivEquiv hx : TangentSpace I x →L[ℝ] E) ∘L ((L.iso x).toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I x))) := by
  have h1 : ContinuousLinearMap.inverse
      ((he.mfderivEquiv hx : TangentSpace I x →L[ℝ] E) ∘L ((L.iso x).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I x)) =
      ((L.iso x).toContinuousLinearEquiv.trans (he.mfderivEquiv hx)).symm :=
    ContinuousLinearMap.inverse_equiv ((L.iso x).toContinuousLinearEquiv.trans (he.mfderivEquiv hx))
  rw [h1, formInChart_apply_chart he hx]
  exact ContinuousAlternatingMap.ext fun v => congrArg (ω x) (funext fun i =>
    ((L.iso x).apply_symm_apply ((he.mfderivEquiv hx).symm (v i))).symm)

end MeasurableFrame

variable (L : MeasurableFrame I M)

section measurable

variable {L} [FiniteDimensional ℝ E] [BorelSpace M]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A function on the source of a chart, as a function on the subtype. -/
private theorem aestronglyMeasurable_restrict_source_iff {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph M E) (f : M → Y) :
    AEStronglyMeasurable f (μ.restrict e.source) ↔
      AEStronglyMeasurable (fun x : e.source => f x) (μ.comap ((↑) : e.source → M)) := by
  rw [← map_comap_subtypeVal e.open_source.measurableSet,
    (MeasurableEmbedding.subtypeVal e.open_source.measurableSet).aestronglyMeasurable_map_iff]
  rfl

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]

/-- **A form is measurable if and only if it is measurable in a measurable frame.** -/
theorem aestronglyMeasurableForm_iff_inFrame (L : MeasurableFrame I M) :
    AEStronglyMeasurableForm I ω μ ↔ AEStronglyMeasurable (L.inFrame ω) μ := by
  have hE : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) := inferInstance
  let i := FormFibre.equivL (EuclideanSpace ℝ (Fin (finrank ℝ E))) F n
  constructor
  · intro h
    obtain ⟨t, ht, hcov⟩ := exists_countable_cover_interiorChartAt I (M := M)
    have := ht.to_subtype
    have h0 : μ = μ.restrict (⋃ x : t, (interiorChartAt I (x : M)).source) := by
      rw [iUnion_coe_set, hcov, Measure.restrict_univ]
    rw [h0, aestronglyMeasurable_iUnion_iff]
    intro x
    have he := isSmoothChart_interiorChartAt (I := I) (x : M)
    set e := interiorChartAt I (x : M)
    rw [aestronglyMeasurable_restrict_source_iff]
    have h1 := (aestronglyMeasurable_restrict_source_iff e _).1 (h e he)
    have h2 := (L.measurable_inChart e he).stronglyMeasurable.aestronglyMeasurable
      (μ := μ.comap ((↑) : e.source → M))
    refine (i.symm.continuous.comp_aestronglyMeasurable
      (ContinuousAlternatingMap.continuous_compContinuousLinearMap_prod.comp_aestronglyMeasurable
        (h1.prodMk h2))).congr (Eventually.of_forall fun x => ?_)
    exact (L.inFrame_eq_formInChart he ω x.2).symm
  · intro h e he
    rw [aestronglyMeasurable_restrict_source_iff]
    have h1 := (aestronglyMeasurable_restrict_source_iff e _).1
      (i.continuous.comp_aestronglyMeasurable (h.restrict (s := e.source)))
    have h2 := ((L.measurable_inChart e he).clm_inverse fun x =>
      ⟨(L.iso x).toContinuousLinearEquiv.trans (he.mfderivEquiv x.2), rfl⟩)
        |>.stronglyMeasurable.aestronglyMeasurable (μ := μ.comap ((↑) : e.source → M))
    refine (ContinuousAlternatingMap.continuous_compContinuousLinearMap_prod
      |>.comp_aestronglyMeasurable (h1.prodMk h2)).congr (Eventually.of_forall fun x => ?_)
    exact (L.formInChart_eq_inFrame he ω x.2).symm

end measurable

section inner

variable (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional ℝ E]

include 𝕜 in
/-- **The frame preserves the norm.** -/
theorem MeasurableFrame.norm_inFrame (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (x : M) :
    ‖L.inFrame ω x‖ = formNorm (ω x) :=
  (FormFibre.norm_eq_formNorm _).trans (formNorm_comp_linearIsometryEquiv 𝕜 (L.iso x) (ω x))

/-- **The frame preserves the inner product.** -/
theorem MeasurableFrame.inner_inFrame (ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (x : M) :
    inner 𝕜 (L.inFrame ω x) (L.inFrame ω' x) = formInner 𝕜 (ω x) (ω' x) :=
  formInner_comp_linearIsometryEquiv (L.iso x) _ _

section continuity

omit [MeasurableSpace M]

/-- The inner product of two forms at a point, by the orthonormal frame of a chart. -/
theorem formInner_eq_chartFrame (he : IsSmoothChart I e)
    (ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) {x : M} (hx : x ∈ e.source) :
    formInner 𝕜 (ω x) (ω' x) =
      formInner 𝕜 ((formInChart I e ω (e x)).compContinuousLinearMap (chartFrame I e (e x)))
        ((formInChart I e ω' (e x)).compContinuousLinearMap (chartFrame I e (e x))) := by
  rw [← formInner_comp_linearIsometryEquiv (chartFrameIso he hx), formInChart_apply_chart he hx,
    formInChart_apply_chart he hx]
  rfl

variable [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [BoundarylessManifold I M] {U : Set M}

/-- **The inner product of two continuous forms is continuous.** -/
theorem ContMDiffFormOn.continuousOn_formInner (hU : IsOpen U) (h : ContMDiffFormOn I 0 ω U)
    (h' : ContMDiffFormOn I 0 ω' U) :
    ContinuousOn (fun x => _root_.formInner 𝕜 (ω x) (ω' x)) U := by
  let Φ : (E [⋀^Fin n]→L[ℝ] F) × (EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) →
      FormFibre (EuclideanSpace ℝ (Fin (finrank ℝ E))) F n := fun p =>
    (FormFibre.equivL _ F n).symm (p.1.compContinuousLinearMap p.2)
  have hΦ : Continuous Φ := (FormFibre.equivL _ F n).symm.continuous.comp
    ContinuousAlternatingMap.continuous_compContinuousLinearMap_prod
  intro x hx
  have hxe := mem_interiorChartAt_source (I := I) x
  have he := isSmoothChart_interiorChartAt (I := I) x
  set e := interiorChartAt I x
  have key : ∀ {η : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}, ContMDiffFormOn I 0 η U →
      ContinuousAt (fun x => Φ (formInChart I e η (e x), chartFrame I e (e x))) x := by
    intro η hη
    have h1 : ContinuousAt (fun x => formInChart I e η (e x)) x :=
      ContinuousAt.comp (hη.contDiffAt hU he hxe hx).continuousAt (e.continuousAt hxe)
    have h2 : ContinuousAt (chartFrame I e) (e x) :=
      (continuousOn_chartFrame he).continuousAt (e.open_target.mem_nhds (e.map_source hxe))
    have h3 : ContinuousAt (fun x => chartFrame I e (e x)) x :=
      ContinuousAt.comp (g := chartFrame I e) h2 (e.continuousAt hxe)
    exact ContinuousAt.comp (g := Φ) hΦ.continuousAt (h1.prodMk h3)
  refine ((ContinuousAt.inner (𝕜 := 𝕜) (key h) (key h')).congr ?_).continuousWithinAt
  filter_upwards [e.open_source.mem_nhds hxe] with z hz
  exact (formInner_eq_chartFrame 𝕜 he ω ω' hz).symm

include 𝕜 in
/-- **The norm of a continuous form is continuous.** -/
theorem ContMDiffFormOn.continuousOn_formNorm (hU : IsOpen U) (h : ContMDiffFormOn I 0 ω U) :
    ContinuousOn (fun x => _root_.formNorm (ω x)) U := by
  refine ((h.continuousOn_formInner 𝕜 hU h).norm.sqrt).congr fun x _ => ?_
  dsimp only
  rw [formInner_self]
  simp [formNorm_nonneg, Real.sqrt_sq]

end continuity

variable [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] in
/-- The contraction of a measurable form with the gradient of a real function `χ` is measurable. -/
theorem AEStronglyMeasurableForm.curryLeft_mvfderiv
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (h : AEStronglyMeasurableForm I ω μ)
    (χ : M → ℝ) : AEStronglyMeasurableForm I
      (fun x => (ω x).curryLeft (oneFormSharp (mvfderiv I χ x))) μ := by
  obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ
  let i := FormFibre.equivL (EuclideanSpace ℝ (Fin (finrank ℝ E))) F (n + 1)
  let i' := FormFibre.equivL (EuclideanSpace ℝ (Fin (finrank ℝ E))) F n
  -- the coefficients of `dχ` in the frame
  have h1 : ∀ k, AEStronglyMeasurable (fun x => mvfderiv I χ x (L.iso x (b k))) μ := fun k => by
    have h2 : AEStronglyMeasurableForm I (fun x : M => oneWedge (mvfderiv I χ x)
        (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (1 : ℝ))) μ := by
      refine AEStronglyMeasurableForm.oneWedge_mvfderiv ?_ χ
      intro e he
      refine (aestronglyMeasurable_const (b := ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
        (1 : ℝ))).congr (Eventually.of_forall fun x => ?_)
      exact ContinuousAlternatingMap.ext fun v => rfl
    have h3 := (aestronglyMeasurableForm_iff_inFrame L).1 h2
    let i1 := FormFibre.equivL (EuclideanSpace ℝ (Fin (finrank ℝ E))) ℝ 1
    let A := ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) ℝ ![b k]
    refine (A.continuous.comp_aestronglyMeasurable
      (i1.continuous.comp_aestronglyMeasurable h3)).congr (Eventually.of_forall fun x => ?_)
    have h5 := DFunLike.congr_fun (ContinuousAlternatingMap.curryLeft_oneWedge_zero
      (mvfderiv I χ x) (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0)
        (1 : ℝ)) (L.iso x (b k))) ![]
    refine Eq.trans ?_ (h5.trans (mul_one _))
    refine congrArg (oneWedge (mvfderiv I χ x)
      (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (1 : ℝ))) ?_
    funext j
    exact Fin.cases rfl (fun j => j.elim0) j
  refine (aestronglyMeasurableForm_iff_inFrame L).2 ?_
  have h4 := i.continuous.comp_aestronglyMeasurable ((aestronglyMeasurableForm_iff_inFrame L).1 h)
  have h6 : AEStronglyMeasurable (fun x => ∑ k, mvfderiv I χ x (L.iso x (b k)) •
      (i (L.inFrame ω x)).curryLeft (b k)) μ := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => (h1 k).smul ?_
    exact (((ContinuousLinearMap.apply ℝ _ (b k)).comp (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ)).toContinuousLinearMap).continuous.comp_aestronglyMeasurable h4)
  refine (i'.symm.continuous.comp_aestronglyMeasurable h6).congr
    (Eventually.of_forall fun x => ?_)
  have h7 := (b.map (L.iso x)).sum_smul_eq_of_forall_inner
    fun w => (inner_oneFormSharp (mvfderiv I χ x) w).symm
  refine ContinuousAlternatingMap.ext fun v => ?_
  change _ = (ω x).curryLeft (oneFormSharp (mvfderiv I χ x)) fun j => L.iso x (v j)
  rw [← h7, map_sum]
  simp only [map_smul]
  change (∑ k, mvfderiv I χ x (L.iso x (b k)) • (i (L.inFrame ω x)).curryLeft (b k)) v = _
  rw [_root_.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h8 : ((i (L.inFrame ω x)).curryLeft (b k)) v =
      ((ω x).curryLeft (L.iso x (b k))) fun j => L.iso x (v j) :=
    congrArg (ω x) (funext fun j => Fin.cases rfl (fun j => rfl) j)
  rw [_root_.smul_apply, _root_.smul_apply, h8]
  rfl

include 𝕜 in
/-- **The pointwise norm of a measurable form is measurable.** -/
theorem AEStronglyMeasurableForm.formNorm (h : AEStronglyMeasurableForm I ω μ) :
    AEStronglyMeasurable (fun x => _root_.formNorm (ω x)) μ := by
  obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
  simp only [← L.norm_inFrame 𝕜]
  exact ((aestronglyMeasurableForm_iff_inFrame L).1 h).norm

/-- **The pointwise inner product of measurable forms is measurable.** -/
theorem AEStronglyMeasurableForm.formInner (h : AEStronglyMeasurableForm I ω μ)
    (h' : AEStronglyMeasurableForm I ω' μ) :
    AEStronglyMeasurable (fun x => _root_.formInner 𝕜 (ω x) (ω' x)) μ := by
  obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
  simp only [← L.inner_inFrame 𝕜]
  exact ((aestronglyMeasurableForm_iff_inFrame L).1 h).inner
    ((aestronglyMeasurableForm_iff_inFrame L).1 h')

end inner

end frame
