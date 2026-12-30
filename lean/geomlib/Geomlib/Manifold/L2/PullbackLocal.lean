/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.PullbackLp
import Geomlib.Manifold.L2.Friedrichs

/-!
# The pullback of forms in `L^p` under local diffeomorphisms

A local diffeomorphism need not preserve the metric or the measure, and it may take a value many
times. Still the pullback of forms is bounded in `L^p` on compact sets, so it maps `L^p_loc` to
`L^p_loc`.

* `IsLocallyHaarOn.exists_eLpNorm_formInChart_mpullbackForm_le`: the estimate in one chart, for maps
  between manifolds of different dimensions, if they map a given measure in the chart to a measure
  with a bounded density.
* `IsLocallyHaarOn.exists_eLpNorm_le_of_charts`: from estimates in charts to compact subsets of `M`.
* `IsLocallyHaarOn.exists_eLpNorm_mpullbackForm_le`: the estimate for local diffeomorphisms.
* `LocMemLpFormOn.mpullbackForm`: the pullback maps `L^p_loc` to `L^p_loc`.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The restriction of a measure to a set in the source of a chart, in the chart. -/
theorem OpenPartialHomeomorph.chartMeasure_restrict {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : OpenPartialHomeomorph X Y) (μ : Measure X) {B : Set Y} (hB : MeasurableSet B) :
    e.chartMeasure (μ.restrict (e.source ∩ e ⁻¹' B)) = (e.chartMeasure μ).restrict B := by
  have hm : MeasurableSet (e.source ∩ e ⁻¹' B) :=
    e.continuousOn.measurableSet_inter_preimage e.open_source.measurableSet hB
  ext s hs
  rw [e.chartMeasure_apply hs, Measure.restrict_apply' hm, Measure.restrict_apply hs,
    e.chartMeasure_apply (hs.inter hB), preimage_inter, ← inter_inter_distrib_left]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [SecondCountableTopology N] [MeasurableSpace N]
  [BorelSpace N] [RiemannianBundle (fun x : N => TangentSpace J x)]
  [IsContinuousRiemannianBundle E' (fun x : N => TangentSpace J x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p : ℝ≥0∞} {ν : Measure N}
  {V O : Set N} {U : Set M} {f : M → N}

omit [RiemannianBundle (fun x : N => TangentSpace J x)] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [SecondCountableTopology N]
  [IsContinuousRiemannianBundle E' (fun x : N => TangentSpace J x)] in
/-- The expression of a measurable form in a chart is measurable for Haar measure. -/
theorem AEStronglyMeasurableForm.formInChart (hν : IsLocallyHaarOn J O ν)
    {g : OpenPartialHomeomorph N E'} (hg : IsSmoothChart J g) {B : Set E'} (hB : IsCompact B)
    (hBO : B ⊆ chartSet g O) {n : ℕ} {v : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F}
    (hv : AEStronglyMeasurableForm J v (ν.restrict (g.source ∩ g ⁻¹' B))) :
    AEStronglyMeasurable (formInChart J g v) (Measure.addHaar.restrict B) := by
  have h1 := (g.aestronglyMeasurable_chartMeasure_iff _ _).2 (hv g hg)
  rw [g.chartMeasure_restrict ν hB.measurableSet] at h1
  obtain ⟨D, -, h2⟩ := hν.comparable g hg B hBO hB
  exact h1.mono_ac
    ((Measure.absolutelyContinuous_of_le h2).trans Measure.smul_absolutelyContinuous)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun x : N => TangentSpace J x)]
  [IsContinuousRiemannianBundle E' (fun x : N => TangentSpace J x)] in
/-- If the derivative of `f` is bijective at a point, then so is the one of its expression in
charts. -/
theorem IsSmoothChart.bijective_fderiv_comp {e : OpenPartialHomeomorph M E}
    {g : OpenPartialHomeomorph N E'} (he : IsSmoothChart I e) (hg : IsSmoothChart J g) {y : E}
    (hy : y ∈ e.target) (hf : MDifferentiableAt I J f (e.symm y)) (hfy : f (e.symm y) ∈ g.source)
    (hbij : Function.Bijective (mfderiv I J f (e.symm y))) :
    Function.Bijective (fderiv ℝ (g ∘ f ∘ e.symm) y) := by
  have d1 := he.mdifferentiableAt_symm hy
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (g ∘ f ∘ e.symm) y =
      (mfderiv J 𝓘(ℝ, E') g (f (e.symm y))).comp
        ((mfderiv I J f (e.symm y)).comp (mfderiv 𝓘(ℝ, E) I e.symm y)) := by
    rw [← mfderiv_comp y hf d1]
    exact mfderiv_comp y (hg.mdifferentiableAt hfy) (hf.comp y d1)
  have h2 : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (g ∘ f ∘ e.symm) y) := by
    rw [h1]
    exact (hg.mdifferentiable.mfderiv_bijective hfy).comp
      (hbij.comp (he.mdifferentiable.symm.mfderiv_bijective hy))
  rw [mfderiv_eq_fderiv] at h2
  exact h2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun x : N => TangentSpace J x)]
  [IsContinuousRiemannianBundle E' (fun x : N => TangentSpace J x)] in
/-- The expression of a map of class `C¹` in charts is of class `C¹`. -/
theorem IsSmoothChart.contDiffAt_comp {e : OpenPartialHomeomorph M E}
    {g : OpenPartialHomeomorph N E'} (he : IsSmoothChart I e) (hg : IsSmoothChart J g) {y : E}
    (hy : y ∈ e.target) (hf : ContMDiffAt I J 1 f (e.symm y)) (hfy : f (e.symm y) ∈ g.source) :
    ContDiffAt ℝ 1 (g ∘ f ∘ e.symm) y :=
  contMDiffAt_iff_contDiffAt.1 (((hg.contMDiffOn.contMDiffAt
    (g.open_source.mem_nhds hfy)).of_le (by simp)).comp y (hf.comp y
      ((he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hy)).of_le (by simp))))

namespace IsLocallyHaarOn

/-- **The pullback is bounded in `L^p` in a chart** `e` of `M`, on a compact set `K`, for a map `f :
M → N` of class `C¹`. Here `ρ` is a measure in the chart, and it is assumed that `f`, in charts,
maps `ρ` near each point of `K` to a measure with a bounded density. The norm of the form `v` is
taken over a compact set `L`, and neither `L` nor the constant depends on `v`. -/
theorem exists_eLpNorm_formInChart_mpullbackForm_le (hν : IsLocallyHaarOn J O ν) (hV : IsOpen V)
    (hVO : V ⊆ O) {e : OpenPartialHomeomorph M E} (he : IsSmoothChart I e) (hU : IsOpen U)
    (hf : ContMDiffOn I J 1 f U) (hfV : MapsTo f U V) {ρ : Measure E} {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ chartSet e U)
    (hρ : ∀ y ∈ K, ∀ g : OpenPartialHomeomorph N E', IsSmoothChart J g →
      f (e.symm y) ∈ g.source → HasLocalImageBound (g ∘ f ∘ e.symm) ρ Measure.addHaar y)
    (hp : 1 ≤ p) (n : ℕ) :
    ∃ L ⊆ V, IsCompact L ∧ ∃ C : ℝ≥0, ∀ v : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F,
      AEStronglyMeasurableForm J v (ν.restrict L) →
        AEStronglyMeasurable (formInChart I e (mpullbackForm I J f v)) (ρ.restrict K) ∧
          eLpNorm (formInChart I e (mpullbackForm I J f v)) p (ρ.restrict K) ≤
            C * eLpNorm (fun x => formNorm (v x)) p (ν.restrict L) := by
  have := FiniteDimensional.proper_real E'
  refine hK.induction_on (p := fun S => ∃ L ⊆ V, IsCompact L ∧ ∃ C : ℝ≥0,
    ∀ v : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F, AEStronglyMeasurableForm J v (ν.restrict L) →
      AEStronglyMeasurable (formInChart I e (mpullbackForm I J f v)) (ρ.restrict S) ∧
        eLpNorm (formInChart I e (mpullbackForm I J f v)) p (ρ.restrict S) ≤
          C * eLpNorm (fun x => formNorm (v x)) p (ν.restrict L)) ?_ ?_ ?_ fun y hy => ?_
  · exact ⟨∅, empty_subset _, isCompact_empty, 0, fun v _ => by simp⟩
  · rintro S S' hS ⟨L, hLV, hL, C, h⟩
    have h1 : ρ.restrict S ≤ ρ.restrict S' := Measure.restrict_mono hS le_rfl
    exact ⟨L, hLV, hL, C, fun v hv => ⟨(h v hv).1.mono_measure h1,
      (eLpNorm_mono_measure _ h1).trans (h v hv).2⟩⟩
  · rintro S S' ⟨L, hLV, hL, C, h⟩ ⟨L', hLV', hL', C', h'⟩
    refine ⟨L ∪ L', union_subset hLV hLV', hL.union hL', C + C', fun v hv => ?_⟩
    have h1 : ν.restrict L ≤ ν.restrict (L ∪ L') := Measure.restrict_mono subset_union_left le_rfl
    have h2 : ν.restrict L' ≤ ν.restrict (L ∪ L') :=
      Measure.restrict_mono subset_union_right le_rfl
    obtain ⟨h3, h4⟩ := h v (hv.mono_measure h1)
    obtain ⟨h5, h6⟩ := h' v (hv.mono_measure h2)
    refine ⟨(h3.add_measure h5).mono_measure (Measure.restrict_union_le S S'),
      (eLpNorm_restrict_union_le hp h3 h5).trans ?_⟩
    rw [ENNReal.coe_add, add_mul]
    gcongr
    · exact h4.trans (by gcongr)
    · exact h6.trans (by gcongr)
  · let g := interiorChartAt J (f (e.symm y))
    have hg : IsSmoothChart J g := isSmoothChart_interiorChartAt _
    have hyg : f (e.symm y) ∈ g.source := mem_interiorChartAt_source _
    have hyU := hKU hy
    have hS : IsOpen (chartSet e (U ∩ f ⁻¹' g.source)) :=
      isOpen_chartSet e (hf.continuousOn.isOpen_inter_preimage hU g.open_source)
    obtain ⟨B, hB, hBV, hBc⟩ := local_compact_nhds ((isOpen_chartSet g hV).mem_nhds
      (mem_chartSet_of_mem hyg (hfV hyU.2)))
    obtain ⟨C₁, S, hSy, hSU, hSc, h1, h2, h3⟩ := hρ y hy g hg hyg _
      (hS.mem_nhds ⟨hyU.1, hyU.2, hyg⟩) B hB
    obtain ⟨C₂, h4⟩ := exists_eLpNorm_formPullback_le (F := F) hSc h1 h2 h3 n p
    have hBO : B ⊆ chartSet g O := hBV.trans (chartSet_mono g hVO)
    obtain ⟨C₃, -, h5⟩ := hν.exists_eLpNorm_formInChart_le (F := F) (n := n) hg hBc hBO p
    refine ⟨S, mem_nhdsWithin_of_mem_nhds hSy, _, source_inter_preimage_subset hBV,
      g.isCompact_source_inter_preimage hBc (hBV.trans (chartSet_subset_target g V)), C₂ * C₃,
      fun v hv => ?_⟩
    obtain ⟨h6, h7⟩ := h4 _ (hv.formInChart hν hg hBc hBO)
    have h8 : formPullback (g ∘ f ∘ e.symm) (formInChart J g v) =ᵐ[ρ.restrict S]
        formInChart I e (mpullbackForm I J f v) :=
      (ae_restrict_mem hSc.measurableSet).mono fun z hz =>
        (formInChart_mpullbackForm he hg v (hSU hz).1 ((hf.contMDiffAt (hU.mem_nhds
          (hSU hz).2.1)).mdifferentiableAt one_ne_zero) (hSU hz).2.2).symm
    refine ⟨h6.congr h8, ?_⟩
    rw [← eLpNorm_congr_ae h8, ENNReal.coe_mul, mul_assoc]
    exact h7.trans (by gcongr; exact (h5 v hv).1)

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {μ : Measure M} {O' : Set M}

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [SecondCountableTopology N] [BorelSpace N]
  [IsContinuousRiemannianBundle E' (fun x : N => TangentSpace J x)] in
/-- **From charts to compact subsets of `M`.** Let `A` map forms on `N` to forms on `M`. If `A` is
bounded in `L^p` on the compact subsets of one chart near every point of `U`, then it is on every
compact subset of `U`. -/
theorem exists_eLpNorm_le_of_charts [FiniteDimensional ℝ E'] (hμ : IsLocallyHaarOn I O' μ)
    (hU : IsOpen U) (hUO : U ⊆ O') (hp : 1 ≤ p) {n m : ℕ}
    {A : (∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F) → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F}
    (h : ∀ x ∈ U, ∃ e : OpenPartialHomeomorph M E, IsSmoothChart I e ∧ x ∈ e.source ∧
      ∀ B ⊆ chartSet e U, IsCompact B → ∃ L ⊆ V, IsCompact L ∧ ∃ C : ℝ≥0,
        ∀ v : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F,
          AEStronglyMeasurableForm J v (ν.restrict L) →
            AEStronglyMeasurable (formInChart I e (A v)) (Measure.addHaar.restrict B) ∧
              eLpNorm (formInChart I e (A v)) p (Measure.addHaar.restrict B) ≤
                C * eLpNorm (fun x => formNorm (v x)) p (ν.restrict L))
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ L ⊆ V, IsCompact L ∧ ∃ C : ℝ≥0, ∀ v : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F,
      AEStronglyMeasurableForm J v (ν.restrict L) →
        AEStronglyMeasurableForm I (A v) (μ.restrict K) ∧
        eLpNorm (fun x => formNorm (A v x)) p (μ.restrict K) ≤
          C * eLpNorm (fun x => formNorm (v x)) p (ν.restrict L) := by
  have := FiniteDimensional.proper_real E
  refine hK.induction_on (p := fun S => ∃ L ⊆ V, IsCompact L ∧ ∃ C : ℝ≥0,
    ∀ v : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F, AEStronglyMeasurableForm J v (ν.restrict L) →
      AEStronglyMeasurableForm I (A v) (μ.restrict S) ∧
        eLpNorm (fun x => formNorm (A v x)) p (μ.restrict S) ≤
          C * eLpNorm (fun x => formNorm (v x)) p (ν.restrict L)) ?_ ?_ ?_ fun x hx => ?_
  · exact ⟨∅, empty_subset _, isCompact_empty, 0, fun v _ => by simp [AEStronglyMeasurableForm]⟩
  · rintro S S' hS ⟨L, hLV, hL, C, h⟩
    have h1 : μ.restrict S ≤ μ.restrict S' := Measure.restrict_mono hS le_rfl
    exact ⟨L, hLV, hL, C, fun v hv => ⟨(h v hv).1.mono_measure h1,
      (eLpNorm_mono_measure _ h1).trans (h v hv).2⟩⟩
  · rintro S S' ⟨L, hLV, hL, C, h⟩ ⟨L', hLV', hL', C', h'⟩
    refine ⟨L ∪ L', union_subset hLV hLV', hL.union hL', C + C', fun v hv => ?_⟩
    have h1 : ν.restrict L ≤ ν.restrict (L ∪ L') := Measure.restrict_mono subset_union_left le_rfl
    have h2 : ν.restrict L' ≤ ν.restrict (L ∪ L') :=
      Measure.restrict_mono subset_union_right le_rfl
    obtain ⟨h3, h4⟩ := h v (hv.mono_measure h1)
    obtain ⟨h5, h6⟩ := h' v (hv.mono_measure h2)
    refine ⟨AEStronglyMeasurableForm.mono_measure (fun e he => ?_)
      (Measure.restrict_union_le S S'),
        (eLpNorm_restrict_union_le hp (h3.formNorm ℝ) (h5.formNorm ℝ)).trans ?_⟩
    · rw [Measure.restrict_add]
      exact (h3 e he).add_measure (h5 e he)
    rw [ENNReal.coe_add, add_mul]
    gcongr
    · exact h4.trans (by gcongr)
    · exact h6.trans (by gcongr)
  · obtain ⟨e, he, hxe, h1⟩ := h x (hKU hx)
    have hy : e x ∈ chartSet e U := mem_chartSet_of_mem hxe (hKU hx)
    obtain ⟨B, hB, hBU, hBc⟩ := local_compact_nhds ((isOpen_chartSet e hU).mem_nhds hy)
    obtain ⟨L, hLV, hL, C, h2⟩ := h1 B hBU hBc
    have hBO : B ⊆ chartSet e O' := hBU.trans (chartSet_mono e hUO)
    obtain ⟨C', -, h3⟩ := hμ.exists_eLpNorm_formInChart_le (F := F) (n := m) he hBc hBO p
    refine ⟨e.source ∩ e ⁻¹' B, mem_nhdsWithin_of_mem_nhds (inter_mem (e.open_source.mem_nhds hxe)
      ((e.continuousAt hxe).preimage_mem_nhds hB)), L, hLV, hL, C' * C, fun v hv => ?_⟩
    obtain ⟨h4, h5⟩ := h2 v hv
    have h6 : AEStronglyMeasurableForm I (A v) (μ.restrict (e.source ∩ e ⁻¹' B)) := by
      refine .of_charts (ι := Unit) (g := fun _ => e) (fun _ => he) ((ae_restrict_mem
        (e.continuousOn.measurableSet_inter_preimage e.open_source.measurableSet
          hBc.measurableSet)).mono fun x hx => ⟨(), hx.1⟩) fun _ => ?_
      refine (e.aestronglyMeasurable_chartMeasure_iff _ _).1 ?_
      rw [e.chartMeasure_restrict μ hBc.measurableSet]
      obtain ⟨D, h6, -⟩ := hμ.comparable e he _ hBO hBc
      exact h4.mono_ac
        ((Measure.absolutelyContinuous_of_le h6).trans Measure.smul_absolutelyContinuous)
    refine ⟨h6, (h3 _ h6).2.trans ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr

/-- **The pullback under a local diffeomorphism is bounded in `L^p`** on every compact set `K`. The
map `f` need not be injective, and it need not preserve the metric or the measure. -/
theorem exists_eLpNorm_mpullbackForm_le (hν : IsLocallyHaarOn J O ν) (hV : IsOpen V) (hVO : V ⊆ O)
    (hμ : IsLocallyHaarOn I O' μ) (hU : IsOpen U) (hUO : U ⊆ O') (hf : ContMDiffOn I J 1 f U)
    (hfV : MapsTo f U V) (hbij : ∀ x ∈ U, Function.Bijective (mfderiv I J f x)) (hp : 1 ≤ p)
    (n : ℕ) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ L ⊆ V, IsCompact L ∧ ∃ C : ℝ≥0, ∀ v : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F,
      AEStronglyMeasurableForm J v (ν.restrict L) →
        AEStronglyMeasurableForm I (mpullbackForm I J f v) (μ.restrict K) ∧
          eLpNorm (fun x => formNorm (mpullbackForm I J f v x)) p (μ.restrict K) ≤
            C * eLpNorm (fun x => formNorm (v x)) p (ν.restrict L) := by
  refine hμ.exists_eLpNorm_le_of_charts hU hUO hp (fun x _ => ⟨interiorChartAt I x,
    isSmoothChart_interiorChartAt x, mem_interiorChartAt_source x, fun B hBU hB => ?_⟩) hK hKU
  have he : IsSmoothChart I (interiorChartAt I x) := isSmoothChart_interiorChartAt x
  refine hν.exists_eLpNorm_formInChart_mpullbackForm_le hV hVO he hU hf hfV hB hBU
    (fun y hy g hg hyg => ?_) hp n
  have h1 := hf.contMDiffAt (hU.mem_nhds (hBU hy).2)
  exact (he.contDiffAt_comp hg (hBU hy).1 h1 hyg).hasLocalImageBound (he.bijective_fderiv_comp hg
    (hBU hy).1 (h1.mdifferentiableAt one_ne_zero) hyg (hbij _ (hBU hy).2)) _ _

end IsLocallyHaarOn

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {μ : Measure M} {O' : Set M}

/-- **The pullback under a local diffeomorphism maps `L^p_loc` to `L^p_loc`.** -/
theorem LocMemLpFormOn.mpullbackForm {n : ℕ} {u : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F}
    (hu : LocMemLpFormOn J u p ν V) (hν : IsLocallyHaarOn J O ν) (hV : IsOpen V) (hVO : V ⊆ O)
    (hμ : IsLocallyHaarOn I O' μ) (hU : IsOpen U) (hUO : U ⊆ O') (hf : ContMDiffOn I J 1 f U)
    (hfV : MapsTo f U V) (hbij : ∀ x ∈ U, Function.Bijective (mfderiv I J f x)) (hp : 1 ≤ p) :
    LocMemLpFormOn I (_root_.mpullbackForm I J f u) p μ U := by
  intro K hKU hK
  obtain ⟨L, hLV, hL, C, h⟩ := hν.exists_eLpNorm_mpullbackForm_le (F := F) hV hVO hμ hU hUO hf hfV
    hbij hp n hK hKU
  have h1 := hu L hLV hL
  obtain ⟨h2, h3⟩ := h u h1.aestronglyMeasurable
  exact ⟨h2, (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 (h3.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top h1.memLp_formNorm.eLpNorm_lt_top))⟩
