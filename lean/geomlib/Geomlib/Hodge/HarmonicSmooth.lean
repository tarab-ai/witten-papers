/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Compact
import Geomlib.Hodge.FormSystem
import Geomlib.Hodge.Smooth
import Geomlib.Manifold.Complete.Gaffney
import Geomlib.Manifold.Star.CodiffChart

/-!
# Harmonic forms are smooth

Let `M` be a Riemannian manifold with a smooth metric and let `ω` be a form of positive degree which
is locally in `L²` on an open set `O`. If `dω = η` and `δω = ζ` weakly on `O`, with smooth forms `η`
and `ζ`, then `ω` is almost everywhere equal to a form which is smooth on `O`. In particular the
harmonic forms in `L²` are smooth, and on a compact manifold every class of the cohomology contains
a smooth harmonic form.

In a chart the two equations are the elliptic system of `Geomlib.Hodge.FormSystem`, by
`mhasWeakCodiff_iff_inLinearChart`. In degree zero, where `δω` does not occur, the theorem is
`MHasWeakExtDeriv.exists_contMDiffFormOn_ae_eq`; there the metric need not be smooth.

## Main statements

* `MHasWeakExtDeriv.exists_contMDiffFormOn_of_codiff`: **regularity** of `dω = η`, `δω = ζ`.
* `MHasWeakExtDeriv.memHkLoc_formInLinearChart_succ`: the same in the spaces `H^k`, in a chart.
* `exists_contMDiffFormOn_of_formInLinearChart`: smoothness can be seen in charts.
* `LpForm.exists_contMDiffFormOn_of_mem_harmonic`, `LpForm.exists_contMDiffFormOn_of_harmonic_succ`:
  harmonic forms in `L²` are smooth. The manifold need not be compact or complete. On an open set
  `O ≠ M` the definition of `LpForm.harmonic` contains a boundary condition, and the first theorem
  is the more general one. The converse is `LpForm.toLp_mem_harmonic_succ`.
* `MHasWeakExtDeriv.exists_harmonic_sub`, `ContMDiffFormOn.exists_harmonic_add_mextDeriv`: on a
  compact manifold a closed form is the sum of a smooth harmonic form and an exact form.
-/

open MeasureTheory Set Filter Module Bundle
open scoped Manifold Topology

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {O : Set M}
  {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
  {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F}
  {ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

/-! ### In a chart -/

section chart

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : OpenPartialHomeomorph M E}

omit [FiniteDimensional ℝ F] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- The equation `dω = η` for the expressions on the Euclidean space `V`. -/
theorem MHasWeakExtDeriv.inLinearChart [CompleteSpace F]
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv I O ω η)
    (he : IsSmoothChart I e) (A : V ≃L[ℝ] E) :
    HasWeakExtDeriv (A ⁻¹' chartSet e O) (formInLinearChart I e A ω) (formInLinearChart I e A η)
      volume := by
  rw [formInLinearChart_eq_formPullback, formInLinearChart_eq_formPullback]
  refine (h.inChart e he).pullback ((isOpen_chartSet e h.isOpen).preimage A.continuous)
    A.contDiff.contDiffOn (fun y hy => hy) fun x _ => ?_
  rw [A.fderiv]
  exact A.bijective

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [MeasurableSpace V] [BorelSpace V] [IsManifold I ∞ M]
  [FiniteDimensional ℝ V] [BoundarylessManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem contDiffOn_weight (hg : IsContDiffMetric I M ∞) (he : IsSmoothChart I e)
    (A : V ≃L[ℝ] E) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun y => chartDensity I e (A y) • formGram I F n e A (A y))
      (A ⁻¹' chartSet e O) := by
  have hm : MapsTo A (A ⁻¹' chartSet e O) e.target := fun y hy => hy.1
  exact ((hg.contDiffOn_chartDensity he).comp A.contDiff.contDiffOn hm).smul
    ((hg.contDiffOn_formGram he).comp A.contDiff.contDiffOn hm)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [MeasurableSpace V] [BorelSpace V] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem weight_pos (he : IsSmoothChart I e) (A : V ≃L[ℝ] E) (y : V)
    (hy : y ∈ A ⁻¹' chartSet e O) (a : V [⋀^Fin n]→L[ℝ] F) (ha : a ≠ 0) :
    0 < formInner ℝ a ((chartDensity I e (A y) • formGram I F n e A (A y)) a) := by
  change 0 < formInner ℝ a (chartDensity I e (A y) • formGram I F n e A (A y) a)
  rw [formInner_smul_right (𝕜 := ℝ)]
  exact mul_pos (chartDensity_pos he hy.1) (formGram_pos (𝕜 := ℝ) he hy.1 ha)

/-- Regularity of `dω = η`, `δω = ζ` in a chart, for the expression on a Euclidean space `V`. -/
theorem MHasWeakExtDeriv.exists_contDiffOn_formInLinearChart (h1 : MHasWeakExtDeriv I O ω η)
    (h2 : MHasWeakCodiff I O (riemannianVolume I M) ω ζ) (hg : IsContDiffMetric I M ∞)
    (hω : LocMemLpFormOn I ω 2 (riemannianVolume I M) O) (hη : ContMDiffFormOn I ∞ η O)
    (hζ : ContMDiffFormOn I ∞ ζ O) (he : IsSmoothChart I e) (hOe : O ⊆ e.source) (A : V ≃L[ℝ] E) :
    ∃ v : V → V [⋀^Fin (n + 1)]→L[ℝ] F, ContDiffOn ℝ ∞ v (A ⁻¹' chartSet e O) ∧
      ∀ᵐ y, y ∈ A ⁻¹' chartSet e O → formInLinearChart I e A ω y = v y := by
  have := FiniteDimensional.completeSpace ℝ F
  exact (h1.inLinearChart he A).exists_contDiffOn_of_codiff
    ((mhasWeakCodiff_iff_inLinearChart he A h1.isOpen hOe).1 h2) (contDiffOn_weight hg he A _)
    (weight_pos he A) (hω.locMemLpOn_formInLinearChart two_ne_zero h1.isOpen he A)
    (hη.contDiffOn_formInLinearChart he) (hζ.contDiffOn_weightedFormInChart hg he)

/-- Regularity of `dω = η`, `δω = ζ` in a chart, in the spaces `H^k`: if the expressions of `η` and
`ζ` are locally in `H^k`, that of `ω` is locally in `H^{k+1}`. -/
theorem MHasWeakExtDeriv.memHkLoc_formInLinearChart_succ {k : ℕ} (h1 : MHasWeakExtDeriv I O ω η)
    (h2 : MHasWeakCodiff I O (riemannianVolume I M) ω ζ) (hg : IsContDiffMetric I M ∞)
    (hω : LocMemLpFormOn I ω 2 (riemannianVolume I M) O) (he : IsSmoothChart I e)
    (hOe : O ⊆ e.source) (A : V ≃L[ℝ] E)
    (hη : MemHkLoc volume (A ⁻¹' chartSet e O) k (formInLinearChart I e A η))
    (hζ : MemHkLoc volume (A ⁻¹' chartSet e O) k (formInLinearChart I e A ζ)) :
    MemHkLoc volume (A ⁻¹' chartSet e O) (k + 1) (formInLinearChart I e A ω) := by
  have := FiniteDimensional.completeSpace ℝ F
  have hD := (isOpen_chartSet e h1.isOpen).preimage A.continuous
  exact (h1.inLinearChart he A).memHkLoc_succ_of_codiff
    ((mhasWeakCodiff_iff_inLinearChart he A h1.isOpen hOe).1 h2) (contDiffOn_weight hg he A _)
    (weight_pos he A) (hω.locMemLpOn_formInLinearChart two_ne_zero h1.isOpen he A) hη
    (hζ.clm_apply hD (contDiffOn_weight hg he A n))

omit [T2Space M] in
/-- **Smoothness can be seen in charts.** Let `ω` be a form on the open set `O` whose expression on
the Euclidean space `V`, in every smooth chart, is almost everywhere equal to a smooth form. Then
`ω` is almost everywhere equal to a form which is smooth on `O`. It is enough to consider open sets
`U` which lie in the domain of the chart. -/
theorem exists_contMDiffFormOn_of_formInLinearChart
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} {μ : Measure M} (hμ : IsLocallyHaarOn I O μ)
    (A : V ≃L[ℝ] E) (h : ∀ (e : OpenPartialHomeomorph M E) (U : Set M), IsSmoothChart I e →
      IsOpen U → U ⊆ O → U ⊆ e.source → ∃ v : V → V [⋀^Fin n]→L[ℝ] F,
        ContDiffOn ℝ ∞ v (A ⁻¹' chartSet e U) ∧
          ∀ᵐ y, y ∈ A ⁻¹' chartSet e U → formInLinearChart I e A ω y = v y) :
    ∃ s : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, ContMDiffFormOn I ∞ s O ∧
      ∀ᵐ x ∂μ, x ∈ O → ω x = s x := by
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨s, hs, hωs, -⟩ := exists_contMDiffFormOn_of_locally hμ subset_rfl fun x hx => by
    let e := interiorChartAt I x
    have he : IsSmoothChart I e := isSmoothChart_interiorChartAt x
    let U := O ∩ e.source
    have hU : IsOpen U := hμ.isOpen.inter e.open_source
    have hUO : U ⊆ O := inter_subset_left
    obtain ⟨v, hv, hv'⟩ := h e U he hU hUO inter_subset_right
    -- the expression on `E`
    let w : E → E [⋀^Fin n]→L[ℝ] F := formPullback A.symm v
    have hw : ContDiffOn ℝ ∞ w (chartSet e U) :=
      hv.formPullback (isOpen_chartSet e hU) A.symm.contDiff.contDiffOn (s := ∞) (by simp)
        fun y hy => by simpa using hy
    have hw' : ∀ᵐ y ∂(Measure.addHaar : Measure E), y ∈ chartSet e U →
        formInChart I e ω y = w y := by
      have : ((volume : Measure V).map A).IsAddHaarMeasure := A.isAddHaarMeasure_map _
      have hA : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
      rw [Measure.isAddLeftInvariant_eq_smul (Measure.addHaar : Measure E) (volume.map A)]
      refine Measure.ae_smul_measure (hA.ae_map_iff.2 (hv'.mono fun y hy hyU => ?_)) _
      have h3 := hy hyU
      change formInChart I e ω (A y) =
        (v (A.symm (A y))).compContinuousLinearMap (fderiv ℝ A.symm (A y))
      rw [A.symm_apply_apply, ← h3, A.symm.fderiv, formInLinearChart]
      ext u
      simp [Function.comp_def]
    refine ⟨U, hU, ⟨hx, mem_interiorChartAt_source x⟩, hUO, ofChart I e w, ?_, ?_⟩
    · refine .of_charts le_rfl fun y hy => ⟨e, he, hy.2, ?_⟩
      have hy' : e y ∈ chartSet e U := mem_chartSet_of_mem hy.2 hy
      refine (hw.contDiffAt ((isOpen_chartSet e hU).mem_nhds hy')).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_chartSet e hU).mem_nhds hy'] with z hz
      exact formInChart_ofChart he w hz.1
    · have h3 := (hμ.ae_chart_iff he (P := fun x => x ∈ U → ω x = ofChart I e w x)).2 ?_
      · filter_upwards [h3] with y hy hyU using hy hyU.2 hyU
      · filter_upwards [hw'] with y hy hyt hyU
        have h4 := hy ⟨hyt.1, hyU⟩
        rw [← ofChart_formInChart he ω (e.map_target hyt.1), ofChart_of_mem he _
          (e.map_target hyt.1), ofChart_of_mem he _ (e.map_target hyt.1), e.right_inv hyt.1, h4]
  exact ⟨s, hs, hωs⟩

end chart

/-! ### The theorem -/

/-- **Regularity for forms.** Let the metric be smooth and let `dω = η`, `δω = ζ` weakly on `O`,
where `ω` is locally in `L²` and `η`, `ζ` are smooth on `O`. Then `ω` is almost everywhere equal to
a form `s` which is smooth on `O`, and `ds = η`, `δs = ζ` there in the classical sense. -/
theorem MHasWeakExtDeriv.exists_contMDiffFormOn_of_codiff (h1 : MHasWeakExtDeriv I O ω η)
    (h2 : MHasWeakCodiff I O (riemannianVolume I M) ω ζ) (hg : IsContDiffMetric I M ∞)
    (hω : LocMemLpFormOn I ω 2 (riemannianVolume I M) O) (hη : ContMDiffFormOn I ∞ η O)
    (hζ : ContMDiffFormOn I ∞ ζ O) :
    ∃ s : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F, ContMDiffFormOn I ∞ s O ∧
      (∀ᵐ x ∂riemannianVolume I M, x ∈ O → ω x = s x) ∧ (∀ x ∈ O, mextDeriv I s x = η x) ∧
        ∀ x ∈ O, mcodiff I s x = ζ x := by
  have := FiniteDimensional.completeSpace ℝ F
  have hO := h1.isOpen
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  obtain ⟨s, hs, hωs⟩ := exists_contMDiffFormOn_of_formInLinearChart
    (hμ.restrict hO (subset_univ O)) toEuclidean.symm fun e U he hU hUO hUe =>
      (h1.mono hUO hU).exists_contDiffOn_formInLinearChart (h2.mono hU hUO) hg (hω.mono hUO)
        (hη.mono hUO) (hζ.mono hUO) he hUe _
  replace hωs := ((ae_restrict_iff' hO.measurableSet).1 hωs).mono fun x hx hxO => hx hxO hxO
  have h3 : ContMDiffFormOn I 1 s O := hs.of_le (by simp)
  have hr {P : M → Prop} (hP : ∀ x, P x) : ∀ᵐ x ∂riemannianVolume I M, x ∈ O → P x :=
    Eventually.of_forall fun x _ => hP x
  exact ⟨s, hs, hωs,
    (h1.congr_ae hμ (subset_univ O) hωs (hr fun _ => rfl)).mextDeriv_eqOn hμ (subset_univ O) h3
      (hη.of_le (by simp)),
    fun x hx => ((h2.congr_ae hωs (hr fun _ => rfl)).eqOn_mcodiff h3 (hζ.of_le (by simp))
      (hg.of_le (by simp)) x hx).symm⟩

/-! ### Harmonic forms in `L²` -/

namespace LpForm

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

omit [FiniteDimensional ℝ F] [T2Space M] in
private theorem mhasWeakExtDeriv_of_mem_ker [CompleteSpace F] {μ : Measure M}
    (hμ : IsLocallyHaarOn I O μ) {h : LpForm I F n 2 μ} (h1 : h ∈ (extDeriv I F n 2 μ O 𝕜).ker) :
    MHasWeakExtDeriv I O h fun _ => 0 := by
  have h2 : (h, (0 : LpForm I F (n + 1) 2 μ)) ∈ (extDeriv I F n 2 μ O 𝕜).graph :=
    LinearPMap.mem_ker_iff_mem_graph.1 h1
  have h3 := (mem_graph_extDeriv_iff hμ).1 h2
  exact h3.congr_ae hμ subset_rfl (Eventually.of_forall fun _ _ => rfl)
    (coeFn_zero.mono fun _ hx _ => hx)

omit [FiniteDimensional ℝ F] in
private theorem mhasWeakCodiff_of_mem_ker [CompleteSpace F] {μ : Measure M}
    (hμ : IsLocallyHaarOn I O μ) {h : LpForm I F (n + 1) 2 μ}
    (h1 : h ∈ (codiff I F n μ O 𝕜).ker) : MHasWeakCodiff I O μ h fun _ => 0 := by
  have h2 : (h, (0 : LpForm I F n 2 μ)) ∈ (codiff I F n μ O 𝕜).graph :=
    LinearPMap.mem_ker_iff_mem_graph.1 h1
  have h3 := mhasWeakCodiff_of_mem_graph hμ h2
  exact h3.congr_ae (Eventually.of_forall fun _ _ => rfl) (coeFn_zero.mono fun _ hx _ => hx)

/-- **Harmonic forms are smooth**, in positive degree. Let the metric be smooth. If `h ∈ L²(O)` with
`dh = 0` and `δh = 0`, then `h` is almost everywhere equal to a form `s` which is smooth on `O`,
with `ds = 0` and `δs = 0`. The manifold need not be compact or complete. For `O = M` the hypothesis
on the measure is `Measure.restrict_univ`, otherwise `rfl`.

For `O ≠ M` the forms in `harmonic` satisfy a boundary condition; see the documentation there. The
theorem for all forms with `dh = 0` and `δh = 0` weakly on `O` is
`MHasWeakExtDeriv.exists_contMDiffFormOn_of_codiff`. -/
theorem exists_contMDiffFormOn_of_harmonic_succ {μ : Measure M} (hg : IsContDiffMetric I M ∞)
    (hO : IsOpen O) (hv : (riemannianVolume I M).restrict O = μ) {h : LpForm I F (n + 1) 2 μ}
    (h1 : h ∈ harmonic I F μ O 𝕜 (n + 1)) :
    ∃ s : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F, ContMDiffFormOn I ∞ s O ∧
      (∀ᵐ x ∂riemannianVolume I M, x ∈ O → h x = s x) ∧ (∀ x ∈ O, mextDeriv I s x = 0) ∧
        ∀ x ∈ O, mcodiff I s x = 0 := by
  subst hv
  have := FiniteDimensional.completeSpace ℝ F
  have hμ := (isLocallyHaarOn_riemannianVolume (I := I) (M := M)).restrict hO (subset_univ O)
  exact (mhasWeakExtDeriv_of_mem_ker hμ h1.1).exists_contMDiffFormOn_of_codiff
    (mhasWeakCodiff_restrict_iff.1 (mhasWeakCodiff_of_mem_ker hμ h1.2)) hg
    (locMemLpFormOn_restrict_iff.1 (h.memLpForm.locMemLpFormOn O)) .zero .zero

/-- **Harmonic forms are smooth**, in every degree. For `O ≠ M` the forms in `harmonic` satisfy a
boundary condition; the theorem without it is `MHasWeakExtDeriv.exists_contMDiffFormOn_of_codiff`,
and `MHasWeakExtDeriv.exists_contMDiffFormOn_ae_eq` in degree 0. -/
theorem exists_contMDiffFormOn_of_mem_harmonic {μ : Measure M} (hg : IsContDiffMetric I M ∞)
    (hO : IsOpen O) (hv : (riemannianVolume I M).restrict O = μ) :
    ∀ {n : ℕ} {h : LpForm I F n 2 μ}, h ∈ harmonic I F μ O 𝕜 n →
      ∃ s : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, ContMDiffFormOn I ∞ s O ∧
        (∀ᵐ x ∂riemannianVolume I M, x ∈ O → h x = s x) ∧ ∀ x ∈ O, mextDeriv I s x = 0
  | 0, h, h1 => by
    subst hv
    have := FiniteDimensional.completeSpace ℝ F
    have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
    have h2 := mhasWeakExtDeriv_of_mem_ker (hμ.restrict hO (subset_univ O)) h1
    obtain ⟨s, hs, h3, -⟩ := h2.exists_contMDiffFormOn_ae_eq hμ (subset_univ O) .zero
    exact ⟨s, hs, h3, (h2.congr_ae hμ (subset_univ O) h3 (Eventually.of_forall fun _ _ =>
      rfl)).mextDeriv_eqOn hμ (subset_univ O) (hs.of_le (by simp)) .zero⟩
  | _ + 1, _, h1 =>
    let ⟨s, hs, h2, h3, _⟩ := exists_contMDiffFormOn_of_harmonic_succ hg hO hv h1
    ⟨s, hs, h2, h3⟩

omit [FiniteDimensional ℝ F] in
/-- The converse, for `O = M`, if `M` is complete or compact (`HasSmallCutoffs`): a form `ω ∈ L²` of
class `C^1` with `dω = 0` and `δω = 0` is harmonic in the sense of the closed operators. -/
theorem toLp_mem_harmonic_succ [CompleteSpace F] (hM : HasSmallCutoffs I M)
    (hg : IsContDiffMetric I M 1) (hω : ContMDiffFormOn I 1 ω univ)
    (h2 : MemLpForm I ω 2 (riemannianVolume I M)) (hd : ∀ x, mextDeriv I ω x = 0)
    (hδ : ∀ x, mcodiff I ω x = 0) :
    h2.toLp ∈ harmonic I F (riemannianVolume I M) univ 𝕜 (n + 1) := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  constructor
  · exact LinearPMap.mem_ker_iff_mem_graph.2 (toLp_mem_graph_extDeriv hμ
      ((MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ hω).congr (fun _ _ => rfl)
        fun x _ => hd x) h2 .zero)
  · exact LinearPMap.mem_ker_iff_mem_graph.2 ((mem_graph_codiff_iff_of_hasSmallCutoffs hM hμ).2
      ((hω.mhasWeakCodiff_mcodiff isOpen_univ hg).congr_ae
        ((coeFn_toLp h2).mono fun _ hx _ => hx.symm)
        (coeFn_zero.mono fun x hx _ => (hδ x).trans hx.symm)))

end LpForm

/-! ### Compact manifolds -/

variable [CompactSpace M]

/-- **Every class contains a smooth harmonic form.** Let `M` be compact with a smooth metric, and
let `ω` be a form in `L²` of positive degree with `dω = 0` weakly. Then `ω = s + dv`, where `s` is
smooth with `ds = 0` and `δs = 0`, and `v ∈ L²`. The form `s` is unique; for smooth `ω` this is
`DeRhamCohomology.existsUnique_harmonic`. -/
theorem MHasWeakExtDeriv.exists_harmonic_sub (hω : MHasWeakExtDeriv I univ ω fun _ => 0)
    (hg : IsContDiffMetric I M ∞) (h2 : MemLpForm I ω 2 (riemannianVolume I M)) :
    ∃ (s : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F)
      (v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F), ContMDiffFormOn I ∞ s univ ∧
      (∀ x, mextDeriv I s x = 0) ∧ (∀ x, mcodiff I s x = 0) ∧
        MemLpForm I v 2 (riemannianVolume I M) ∧ MHasWeakExtDeriv I univ v fun x => ω x - s x := by
  have := FiniteDimensional.completeSpace ℝ F
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have h3 : h2.toLp ∈ (LpForm.extDeriv I F (n + 1) 2 (riemannianVolume I M) univ ℝ).ker :=
    LinearPMap.mem_ker_iff_mem_graph.2 (LpForm.toLp_mem_graph_extDeriv hμ hω h2 .zero)
  obtain ⟨⟨h, hh⟩, h4⟩ := (LpForm.harmonicEquiv (𝕜 := ℝ) hμ
    (LpForm.isClosed_range_extDeriv hμ n)).surjective (Submodule.Quotient.mk ⟨_, h3⟩)
  obtain ⟨y, hy⟩ : h2.toLp - h ∈
      (LpForm.extDeriv I F n 2 (riemannianVolume I M) univ ℝ).toFun.range :=
    (Submodule.Quotient.eq (Submodule.comap _ _)).1 h4.symm
  obtain ⟨s, hs, h5, h6, h7⟩ := (LpForm.mhasWeakExtDeriv_of_mem_ker hμ hh.1)
    |>.exists_contMDiffFormOn_of_codiff (LpForm.mhasWeakCodiff_of_mem_ker hμ hh.2) hg
      (h.memLpForm.locMemLpFormOn univ) .zero .zero
  refine ⟨s, y.1, hs, fun x => h6 x (mem_univ x), fun x => h7 x (mem_univ x), y.1.memLpForm, ?_⟩
  refine ((LpForm.mem_graph_extDeriv_iff hμ).1 (LinearPMap.mem_graph _ y)).congr_ae hμ subset_rfl
    (Eventually.of_forall fun _ _ => rfl) ?_
  rw [show LpForm.extDeriv I F n 2 (riemannianVolume I M) univ ℝ y = h2.toLp - h from hy]
  filter_upwards [LpForm.coeFn_sub h2.toLp h, LpForm.coeFn_toLp h2, h5] with x h8 h9 h10 _
  rw [h8, h9, h10 (mem_univ x)]

/-- **The theorem of Hodge** for smooth forms: on a compact manifold with a smooth metric every
smooth closed form of positive degree is `s + dv`, with smooth forms `s` and `v`, where `ds = 0` and
`δs = 0`. -/
theorem ContMDiffFormOn.exists_harmonic_add_mextDeriv (hω : ContMDiffFormOn I ∞ ω univ)
    (h0 : ∀ x, _root_.mextDeriv I ω x = 0) (hg : IsContDiffMetric I M ∞) :
    ∃ (s : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F)
      (v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F), ContMDiffFormOn I ∞ s univ ∧
      (∀ x, _root_.mextDeriv I s x = 0) ∧ (∀ x, _root_.mcodiff I s x = 0) ∧
        ContMDiffFormOn I ∞ v univ ∧ ∀ x, ω x = s x + _root_.mextDeriv I v x := by
  have := FiniteDimensional.completeSpace ℝ F
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have h1 : MHasWeakExtDeriv I univ ω fun _ => 0 :=
    (MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ (hω.of_le (by simp))).congr
      (fun _ _ => rfl) fun x _ => h0 x
  obtain ⟨s, v, hs, h2, h3, -, h4⟩ := h1.exists_harmonic_sub hg
    ((hω.of_le (by simp)).memLpForm_of_compactSpace 2)
  obtain ⟨w, hw, h5⟩ := h4.exists_contMDiffFormOn_mextDeriv_eq hμ subset_rfl (hω.sub hs)
  exact ⟨s, w, hs, h2, h3, hw, fun x => by rw [h5 x (mem_univ x), add_sub_cancel]⟩
