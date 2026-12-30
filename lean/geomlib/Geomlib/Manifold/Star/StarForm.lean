/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Star.Orientation
import Geomlib.Manifold.L2.Local

/-!
# The star operator on forms

Let `M` be a Riemannian manifold with an orientation `o`. For a form `ω` of degree `k` the form
`formStar o h ω` of degree `l`, where `l + k = dim M`, is `*(ω x)` at the point `x`.

## Main statements

* `ContMDiffFormOn.formStar`: if the metric and `ω` are of class `C^k`, then so is `*ω`.
* `AEStronglyMeasurableForm.formStar`, `MemLpForm.formStar`: measurability and `L^p`.
* `ContMDiffFormOn.locMemLpFormOn`: continuous forms are locally in every space `L^p`.
* `LpForm.hodgeStar`: the star operator is a linear isometry of `L^p` forms of degree `k` onto `L^p`
  forms of degree `l`.
-/

open Set Filter MeasureTheory Module Bundle LpForm
open scoped Manifold Topology ENNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] {k l : ℕ} {O U : Set M}
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}

/-! ### Values in a normed space -/

section normed

variable [NormedSpace ℝ F] {ω : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F}

/-- **The star operator on forms**, from degree `k` to degree `l`, where `l + k = dim M`. -/
noncomputable def formStar (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (h : l + k = finrank ℝ E) (ω : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F) (x : M) :
    TangentSpace I x [⋀^Fin l]→L[ℝ] F := hodgeStar (o x) h (ω x)

theorem formStar_formStar (h : l + k = finrank ℝ E) (h' : k + l = finrank ℝ E) (x : M) :
    formStar o h' (formStar o h ω) x = (-1 : ℝ) ^ (k * l) • ω x := hodgeStar_hodgeStar _ _ _ _ _

theorem formStar_eq_zero_iff (h : l + k = finrank ℝ E) (x : M) :
    formStar o h ω x = 0 ↔ ω x = 0 :=
  ⟨fun h' => hodgeStar_injective (o x) h (h'.trans (hodgeStar_zero _ h).symm), fun h' =>
    (congrArg (hodgeStar (o x) h) h').trans (hodgeStar_zero _ h)⟩

variable {e : OpenPartialHomeomorph M E}

/-- The expression of a form in a chart, in the orthonormal frame of the chart. -/
theorem formInChart_comp_chartFrame {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    (he : IsSmoothChart I e) (α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] G) {x : M}
    (hx : x ∈ e.source) :
    (formInChart I e α (e x)).compContinuousLinearMap (chartFrame I e (e x)) =
      (α x).compContinuousLinearMap (chartFrameIso he hx :
        EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I x) := by
  rw [formInChart_apply_chart he hx]
  refine ContinuousAlternatingMap.ext fun v => congrArg (α x) (funext fun i => ?_)
  exact (congrArg (he.mfderivEquiv hx).symm (mfderivEquiv_chartFrameIso he hx (v i))).symm.trans
    ((he.mfderivEquiv hx).symm_apply_apply _)

/-- **The star operator in a chart**, in the orthonormal frame of the chart. -/
theorem formInChart_formStar_comp_chartFrame (he : IsSmoothChart I e) (h : l + k = finrank ℝ E)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F) {y : E} (hy : y ∈ e.target) :
    (formInChart I e (formStar o h ω) y).compContinuousLinearMap (chartFrame I e y) =
      formContract k ((formInChart I e ω y).compContinuousLinearMap (chartFrame I e y))
        (degCast h.symm ((formInChart I e (riemannianVolumeForm o) y).compContinuousLinearMap
          (chartFrame I e y))) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ e.source, e x = y := ⟨e.symm y, e.map_target hy, e.right_inv hy⟩
  rw [formInChart_comp_chartFrame he _ hx, formInChart_comp_chartFrame he _ hx,
    formInChart_comp_chartFrame he _ hx]
  exact hodgeStar_comp_linearIsometryEquiv (o x) (chartFrameIso he hx) h (ω x)

theorem isInvertible_chartFrame (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target) :
    (chartFrame I e y).IsInvertible := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ e.source, e x = y := ⟨e.symm y, e.map_target hy, e.right_inv hy⟩
  exact ⟨(chartFrameIso he hx).toContinuousLinearEquiv.trans (he.mfderivEquiv hx),
    ContinuousLinearMap.ext fun u => mfderivEquiv_chartFrameIso he hx u⟩

/-- **If the metric and `ω` are of class `C^r`, then so is `*ω`.** -/
theorem ContMDiffFormOn.formStar [IsManifold I ∞ M] [BoundarylessManifold I M] {r : WithTop ℕ∞}
    (h : ContMDiffFormOn I r ω U) (ho : IsOrientationOn I o U)
    (hr : r ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) (hg : IsContDiffMetric I M r) (hkl : l + k = finrank ℝ E) :
    ContMDiffFormOn I r (formStar o hkl ω) U := by
  intro e he
  have hsub : chartSet e U ⊆ e.target := chartSet_subset_target e U
  have hA : ContDiffOn ℝ r (chartFrame I e) (chartSet e U) :=
    (contDiffOn_chartFrame he (hg e he)).mono hsub
  have hA' : ContDiffOn ℝ r (fun y => ContinuousLinearMap.inverse (chartFrame I e y))
      (chartSet e U) := by
    intro y hy
    obtain ⟨T, hT⟩ := isInvertible_chartFrame he (hsub hy)
    have h1 := contDiffAt_map_inverse (𝕜 := ℝ) (n := r) T
    rw [hT] at h1
    exact h1.comp_contDiffWithinAt y (hA y hy)
  have h1 := (h e he).alternating_compContinuousLinearMap hA
  have h2 := (contDiff_degCast hkl.symm).comp_contDiffOn
    ((ho.contMDiffFormOn_riemannianVolumeForm hr hg e he).alternating_compContinuousLinearMap hA)
  have h3 := (contDiff_formContract (V := EuclideanSpace ℝ (Fin (finrank ℝ E))) (F := F) (l := l)
    k).comp_contDiffOn (h1.prodMk h2)
  refine (h3.alternating_compContinuousLinearMap hA').congr fun y hy => ?_
  refine Eq.trans ?_ (congrArg (fun α => ContinuousAlternatingMap.compContinuousLinearMap α
    (ContinuousLinearMap.inverse (chartFrame I e y)))
      (formInChart_formStar_comp_chartFrame he hkl ω (hsub hy)))
  obtain ⟨T, hT⟩ := isInvertible_chartFrame he (hsub hy)
  rw [← hT, ContinuousLinearMap.inverse_equiv]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine congrArg _ (funext fun i => ?_)
  simp

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)] in
/-- A form which is continuous on the open set `O` is measurable for every measure that is
concentrated on `O`. -/
theorem AEStronglyMeasurableForm.of_contMDiffFormOn_of_measure_compl {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} [SecondCountableTopology M]
    {α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] G} (h : ContMDiffFormOn I 0 α O)
    (hO : IsOpen O) (h0 : μ Oᶜ = 0) : AEStronglyMeasurableForm I α μ := by
  intro e he
  have h1 : μ.restrict e.source = μ.restrict (e.source ∩ O) :=
    Measure.restrict_congr_set <| eventuallyEqSet_iff.2 <|
      (ae_iff.2 h0 : ∀ᵐ x ∂μ, x ∈ O).mono fun x hx => ⟨fun hxe => ⟨hxe, hx⟩, fun hxe => hxe.1⟩
  rw [h1]
  exact ((contDiffOn_zero.1 (h e he)).comp (e.continuousOn.mono inter_subset_left)
    fun x hx => mem_chartSet_of_mem hx.1 hx.2).aestronglyMeasurable
      (e.open_source.inter hO).measurableSet

/-- **If `ω` is measurable, then so is `*ω`**, for every measure concentrated on the open set on
which the orientation is given. -/
theorem AEStronglyMeasurableForm.formStar [IsManifold I ∞ M] [BoundarylessManifold I M]
    [SecondCountableTopology M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (hω : AEStronglyMeasurableForm I ω μ)
    (ho : IsOrientationOn I o O) (h0 : μ Oᶜ = 0) (h : l + k = finrank ℝ E) :
    AEStronglyMeasurableForm I (formStar o h ω) μ := by
  obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
  have hv : AEStronglyMeasurableForm I (riemannianVolumeForm o) μ :=
    .of_contMDiffFormOn_of_measure_compl
      (ho.contMDiffFormOn_riemannianVolumeForm (by simp) isContDiffMetric_zero) ho.isOpen h0
  rw [aestronglyMeasurableForm_iff_inFrame L] at hω hv ⊢
  let V := EuclideanSpace ℝ (Fin (finrank ℝ E))
  have h1 : Continuous fun q : FormFibre V F k × FormFibre V ℝ (finrank ℝ E) =>
      (FormFibre.equivL V F l).symm (formContract (l := l) k (FormFibre.equivL V F k q.1)
        (degCast h.symm (FormFibre.equivL V ℝ _ q.2))) :=
    (FormFibre.equivL V F l).symm.continuous.comp <|
      (contDiff_formContract (r := 0) k).continuous.comp <|
        ((FormFibre.equivL V F k).continuous.comp continuous_fst).prodMk
          ((contDiff_degCast (r := 0) h.symm).continuous.comp
            ((FormFibre.equivL V ℝ _).continuous.comp continuous_snd))
  refine (h1.comp_aestronglyMeasurable (hω.prodMk hv)).congr (Eventually.of_forall fun x => ?_)
  exact (hodgeStar_comp_linearIsometryEquiv (o x) (L.iso x) h (ω x)).symm

end normed

/-! ### Values in an inner product space -/

section inner

variable [InnerProductSpace ℝ F] {ω : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F}

theorem formNorm_formStar (h : l + k = finrank ℝ E) (x : M) :
    formNorm (formStar o h ω x) = formNorm (ω x) := formNorm_hodgeStar (o x) ℝ h (ω x)

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {p : ℝ≥0∞}

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- A continuous form on an open set is locally in every space `L^p`. -/
theorem ContMDiffFormOn.locMemLpFormOn [T2Space M] [IsFiniteMeasureOnCompacts μ]
    (h : ContMDiffFormOn I 0 ω O) (hO : IsOpen O) (p : ℝ≥0∞) : LocMemLpFormOn I ω p μ O := by
  intro K hK hKc
  have h0 : (μ.restrict K) Oᶜ = 0 := by
    rw [Measure.restrict_apply' hKc.measurableSet, (disjoint_compl_left_iff_subset.2 hK).inter_eq,
      measure_empty]
  have h1 := AEStronglyMeasurableForm.of_contMDiffFormOn_of_measure_compl h hO h0
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn ((h.continuousOn_formNorm ℝ hO).mono hK)
  exact ⟨h1, .of_bound (h1.formNorm ℝ) C (ae_restrict_of_forall_mem hKc.measurableSet hC)⟩

/-- On a compact manifold a continuous form is in every space `L^p`. -/
theorem ContMDiffFormOn.memLpForm_of_compactSpace [T2Space M] [CompactSpace M]
    [IsFiniteMeasureOnCompacts μ] (h : ContMDiffFormOn I 0 ω univ) (p : ℝ≥0∞) : MemLpForm I ω p μ :=
  (h.locMemLpFormOn isOpen_univ p).memLpForm isCompact_univ (subset_univ _)
    (Eventually.of_forall fun x hx => (hx (mem_univ x)).elim)

theorem MemLpForm.formStar (hω : MemLpForm I ω p μ) (ho : IsOrientationOn I o O)
    (h0 : μ Oᶜ = 0) (h : l + k = finrank ℝ E) : MemLpForm I (formStar o h ω) p μ :=
  ⟨hω.aestronglyMeasurable.formStar ho h0 h, by
    simpa only [formNorm_formStar h] using hω.memLp_formNorm⟩

theorem LocMemLpFormOn.formStar (hω : LocMemLpFormOn I ω p μ O) (ho : IsOrientationOn I o O)
    [T2Space M] (h : l + k = finrank ℝ E) : LocMemLpFormOn I (formStar o h ω) p μ O :=
  fun K hK hKc => (hω K hK hKc).formStar ho (by
    rw [Measure.restrict_apply' hKc.measurableSet,
      (disjoint_compl_left_iff_subset.2 hK).inter_eq, measure_empty]) h

variable [Fact (1 ≤ p)] (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- **The star operator on `L^p` forms**, a linear isometry of the forms of degree `k` onto the
forms of degree `l`. The orientation is given on an open set `O` that carries the measure. -/
noncomputable def LpForm.hodgeStar (ho : IsOrientationOn I o O) (h0 : μ Oᶜ = 0)
    (h : l + k = finrank ℝ E) : LpForm I F k p μ ≃ₗᵢ[𝕜] LpForm I F l p μ :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun u => (u.memLpForm.formStar ho h0 h).toLp
      map_add' := fun u v => by
        refine (toLp_eq_iff _).2 ?_
        filter_upwards [coeFn_add (u.memLpForm.formStar ho h0 h).toLp
          (v.memLpForm.formStar ho h0 h).toLp, coeFn_toLp (u.memLpForm.formStar ho h0 h),
          coeFn_toLp (v.memLpForm.formStar ho h0 h), coeFn_add u v] with x h1 h2 h3 h4
        rw [h1, h2, h3, _root_.formStar, h4]
        exact hodgeStar_add _ _ _ _
      map_smul' := fun c u => by
        refine (toLp_eq_iff _).2 ?_
        filter_upwards [coeFn_smul c (u.memLpForm.formStar ho h0 h).toLp,
          coeFn_toLp (u.memLpForm.formStar ho h0 h), coeFn_smul c u] with x h1 h2 h3
        rw [RingHom.id_apply, h1, h2, _root_.formStar, h3]
        exact hodgeStar_smul _ _ _ _
      norm_map' := fun u => by
        refine (norm_toLp _).trans ?_
        simp only [formNorm_formStar]
        exact (norm_def u).symm }
    fun w => by
      have h' : k + l = finrank ℝ E := (add_comm k l).trans h
      refine ⟨((w.memLpForm.formStar ho h0 h').const_smul ((-1 : ℝ) ^ (k * l))).toLp,
        (toLp_eq_iff _).2 ?_⟩
      filter_upwards [coeFn_toLp ((w.memLpForm.formStar ho h0 h').const_smul
        ((-1 : ℝ) ^ (k * l)))] with x hx
      rw [_root_.formStar, hx, hodgeStar_smul, _root_.formStar, mul_comm k l]
      exact smul_hodgeStar_hodgeStar (o x) h' h _

variable {𝕜}

theorem LpForm.coeFn_hodgeStar (ho : IsOrientationOn I o O) (h0 : μ Oᶜ = 0)
    (h : l + k = finrank ℝ E) (u : LpForm I F k p μ) :
    ∀ᵐ x ∂μ, LpForm.hodgeStar 𝕜 ho h0 h u x = formStar o h u x := coeFn_toLp _

theorem LpForm.hodgeStar_toLp (ho : IsOrientationOn I o O) (h0 : μ Oᶜ = 0)
    (h : l + k = finrank ℝ E) (hω : MemLpForm I ω p μ) :
    LpForm.hodgeStar 𝕜 ho h0 h hω.toLp = (hω.formStar ho h0 h).toLp := by
  refine (toLp_eq_iff _).2 ?_
  filter_upwards [coeFn_toLp hω, coeFn_toLp (hω.formStar ho h0 h)] with x h1 h2
  rw [h2, _root_.formStar, h1]
  rfl

/-- `** = (-1)^(k * l)` on `L^p` forms. -/
theorem LpForm.hodgeStar_hodgeStar (ho : IsOrientationOn I o O) (h0 : μ Oᶜ = 0)
    (h : l + k = finrank ℝ E) (h' : k + l = finrank ℝ E) (u : LpForm I F k p μ) :
    LpForm.hodgeStar 𝕜 ho h0 h' (LpForm.hodgeStar 𝕜 ho h0 h u) = (-1 : ℝ) ^ (k * l) • u := by
  conv_lhs => rw [← toLp_coeFn u, hodgeStar_toLp, hodgeStar_toLp]
  refine (toLp_eq_iff _).2 ?_
  filter_upwards [coeFn_smul ((-1 : ℝ) ^ (k * l)) u] with x hx
  rw [hx]
  exact formStar_formStar h h' x

end inner
