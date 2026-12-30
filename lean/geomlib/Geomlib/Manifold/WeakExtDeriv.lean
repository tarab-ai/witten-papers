/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.FormInChart

/-!
# The weak exterior derivative on a manifold

`MHasWeakExtDeriv I U ω η` says that `dω = η` in the sense of distributions on the open set
`U ⊆ M`: in every smooth chart. The manifold carries no metric, no measure and no orientation.

## Main statements

* `MHasWeakExtDeriv.of_charts`: it is enough to know this near every point in one chart.
* `mhasWeakExtDeriv_iff`: on a vector space the notion is the one of `HasWeakExtDeriv`.
* `MHasWeakExtDeriv.mono`, `.add`, `.const_smul`, `.weak_dd`, `.of_locally`: the rules.
* `MHasWeakExtDeriv.unique`: uniqueness almost everywhere, in charts.
* `MHasWeakExtDeriv.pullback`: `d(f^* ω) = f^* dω` for a local diffeomorphism `f`.
-/

open Set Filter MeasureTheory
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*}
  [TopologicalSpace H] {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- `dω = η` in the sense of distributions on the open set `U ⊆ M`, in every smooth chart.

The notion is meant for smooth manifolds without boundary, `[IsManifold I ∞ M]` and
`[BoundarylessManifold I M]`. The definition does not assume this, but it speaks of smooth charts
only. On a manifold with boundary these see only the interior, so nothing is said about the
boundary; and if `M` is not a smooth manifold for `I`, there may be no smooth chart at all, and then
the statement holds for trivial reasons. `MHasWeakExtDeriv.of_locally` and
`MHasWeakExtDeriv.pullback` assume both properties. -/
structure MHasWeakExtDeriv (I : ModelWithCorners ℝ E H) (U : Set M)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)
    (η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F) : Prop where
  isOpen : IsOpen U
  inChart : ∀ e : OpenPartialHomeomorph M E, IsSmoothChart I e →
    HasWeakExtDeriv (chartSet e U) (formInChart I e ω) (formInChart I e η) Measure.addHaar

namespace MHasWeakExtDeriv

variable {I : ModelWithCorners ℝ E H} {U V : Set M}
  {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
  {η η' : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}

theorem mono (h : MHasWeakExtDeriv I U ω η) (hVU : V ⊆ U) (hV : IsOpen V) :
    MHasWeakExtDeriv I V ω η :=
  ⟨hV, fun e he => (h.inChart e he).mono (chartSet_mono e hVU) (isOpen_chartSet e hV)⟩

theorem zero (hU : IsOpen U) :
    MHasWeakExtDeriv I U (fun x => (0 : TangentSpace I x [⋀^Fin n]→L[ℝ] F)) fun _ => 0 :=
  ⟨hU, fun e _ => HasWeakExtDeriv.zero (isOpen_chartSet e hU)⟩

theorem add (h : MHasWeakExtDeriv I U ω η) (h' : MHasWeakExtDeriv I U ω' η') :
    MHasWeakExtDeriv I U (fun x => ω x + ω' x) (fun x => η x + η' x) :=
  ⟨h.isOpen, fun e he => (h.inChart e he).add (h'.inChart e he)⟩

theorem sum {ι : Type*} (s : Finset ι) {ω : ι → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {η : ι → ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hU : IsOpen U)
    (h : ∀ i ∈ s, MHasWeakExtDeriv I U (ω i) (η i)) :
    MHasWeakExtDeriv I U (fun x => ∑ i ∈ s, ω i x) (fun x => ∑ i ∈ s, η i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero hU
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The scalars may be real numbers, or complex numbers if `F` is a complex vector space. -/
theorem const_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜)
    (h : MHasWeakExtDeriv I U ω η) :
    MHasWeakExtDeriv I U (fun x => c • ω x) (fun x => c • η x) :=
  ⟨h.isOpen, fun e he => (h.inChart e he).const_smul c⟩

theorem neg (h : MHasWeakExtDeriv I U ω η) :
    MHasWeakExtDeriv I U (fun x => -ω x) (fun x => -η x) :=
  ⟨h.isOpen, fun e he => (h.inChart e he).neg⟩

theorem sub (h : MHasWeakExtDeriv I U ω η) (h' : MHasWeakExtDeriv I U ω' η') :
    MHasWeakExtDeriv I U (fun x => ω x - ω' x) (fun x => η x - η' x) :=
  ⟨h.isOpen, fun e he => (h.inChart e he).sub (h'.inChart e he)⟩

/-- Changes outside `U` do not matter. -/
theorem congr (h : MHasWeakExtDeriv I U ω η) (h1 : ∀ x ∈ U, ω x = ω' x)
    (h2 : ∀ x ∈ U, η x = η' x) : MHasWeakExtDeriv I U ω' η' :=
  ⟨h.isOpen, fun e he => (h.inChart e he).congr
    (fun y hy => by simp only [formInChart, h1 _ hy.2])
    fun y hy => by simp only [formInChart, h2 _ hy.2]⟩

variable [CompleteSpace F]

/-- **`d d = 0`** on a manifold. -/
theorem weak_dd (h : MHasWeakExtDeriv I U ω η) : MHasWeakExtDeriv I U η fun _ => 0 :=
  ⟨h.isOpen, fun e he => (h.inChart e he).weak_dd⟩

/-- The weak exterior derivative is unique almost everywhere, in every smooth chart. -/
theorem unique (h : MHasWeakExtDeriv I U ω η) (h' : MHasWeakExtDeriv I U ω η')
    {e : OpenPartialHomeomorph M E} (he : IsSmoothChart I e) :
    ∀ᵐ y ∂(Measure.addHaar : Measure E), y ∈ chartSet e U →
      formInChart I e η y = formInChart I e η' y :=
  (h.inChart e he).unique (h'.inChart e he)

/-- **It is enough to know `dω = η` near every point in one chart.** -/
theorem of_charts (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ e : OpenPartialHomeomorph M E, IsSmoothChart I e ∧ x ∈ e.source ∧
      ∃ V, IsOpen V ∧ x ∈ V ∧
        HasWeakExtDeriv (chartSet e V) (formInChart I e ω) (formInChart I e η)
          Measure.addHaar) :
    MHasWeakExtDeriv I U ω η := by
  refine ⟨hU, fun e' he' => HasWeakExtDeriv.of_locally (isOpen_chartSet e' hU) fun y hy => ?_⟩
  obtain ⟨e, he, hxe, V, hV, hxV, hh⟩ := h (e'.symm y) hy.2
  have hO : IsOpen (chartSet e' (e.source ∩ V)) := isOpen_chartSet e' (e.open_source.inter hV)
  have hsub : chartSet e' (e.source ∩ V) ⊆ chartSet e' e.source :=
    chartSet_mono e' inter_subset_left
  refine ⟨chartSet e' (e.source ∩ V), ⟨hy.1, hxe, hxV⟩, ?_⟩
  exact (hh.pullback hO (((he.contDiffOn_transition he').mono hsub).of_le (by simp))
    (mapsTo_transition V) fun z hz => he.bijective_fderiv_transition he' (hsub hz)).congr
      (fun z hz => (formInChart_eq_formPullback he he' ω (hsub hz)).symm)
      fun z hz => (formInChart_eq_formPullback he he' η (hsub hz)).symm

/-- **Gluing** on a manifold. -/
theorem of_locally [IsManifold I ∞ M] [BoundarylessManifold I M] (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ V, x ∈ V ∧ MHasWeakExtDeriv I V ω η) : MHasWeakExtDeriv I U ω η :=
  of_charts hU fun x hx =>
    let ⟨V, hxV, hh⟩ := h x hx
    ⟨interiorChartAt I x, isSmoothChart_interiorChartAt x, mem_interiorChartAt_source x, V,
      hh.isOpen, hxV, hh.inChart _ (isSmoothChart_interiorChartAt x)⟩

section pullback

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {V : Set N} {ω : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F}
  {η : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F}

/-- **Pullback under a local diffeomorphism.** If `dω = η` on `V ⊆ N`, and `f : M → N` is of class
`C^1` on the open set `U`, with bijective derivative and with values in `V`, then
`d(f^* ω) = f^* η` on `U`. -/
theorem pullback (h : MHasWeakExtDeriv J V ω η) {f : M → N} (hU : IsOpen U)
    (hf : ContMDiffOn I J 1 f U) (hmaps : MapsTo f U V)
    (hbij : ∀ x ∈ U, Function.Bijective (mfderiv I J f x)) :
    MHasWeakExtDeriv I U (mpullbackForm I J f ω) (mpullbackForm I J f η) := by
  refine of_charts hU fun x hx => ?_
  let e := interiorChartAt I x
  let g := interiorChartAt J (f x)
  have he : IsSmoothChart I e := isSmoothChart_interiorChartAt x
  have hg : IsSmoothChart J g := isSmoothChart_interiorChartAt (f x)
  -- the neighbourhood of `x` on which both charts are defined
  have hW : IsOpen (U ∩ f ⁻¹' g.source) := hf.continuousOn.isOpen_inter_preimage hU g.open_source
  refine ⟨e, he, mem_interiorChartAt_source x, _, hW, ⟨hx, mem_interiorChartAt_source (f x)⟩, ?_⟩
  have hO : IsOpen (chartSet e (U ∩ f ⁻¹' g.source)) := isOpen_chartSet e hW
  have hsm : ContDiffOn ℝ 1 (g ∘ f ∘ e.symm) (chartSet e (U ∩ f ⁻¹' g.source)) :=
    contMDiffOn_iff_contDiffOn.1 ((hg.contMDiffOn.of_le (by simp)).comp
      (hf.comp ((he.contMDiffOn_symm.of_le (by simp)).mono inter_subset_left)
        fun y hy => hy.2.1) fun y hy => hy.2.2)
  have hfd : ∀ y ∈ chartSet e (U ∩ f ⁻¹' g.source), MDifferentiableAt I J f (e.symm y) :=
    fun y hy => (hf.contMDiffAt (hU.mem_nhds hy.2.1)).mdifferentiableAt one_ne_zero
  have hform : ∀ {m : ℕ} (α : ∀ x : N, TangentSpace J x [⋀^Fin m]→L[ℝ] F),
      EqOn (formPullback (g ∘ f ∘ e.symm) (formInChart J g α))
        (formInChart I e (mpullbackForm I J f α)) (chartSet e (U ∩ f ⁻¹' g.source)) :=
    fun α y hy => (formInChart_mpullbackForm he hg α hy.1 (hfd y hy) hy.2.2).symm
  refine ((h.inChart g hg).pullback hO hsm
    (fun y hy => mem_chartSet_of_mem hy.2.2 (hmaps hy.2.1)) fun y hy => ?_).congr
      (hform ω) (hform η)
  -- the derivative is a composition of three bijective maps
  have d1 := he.mdifferentiableAt_symm hy.1
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (g ∘ f ∘ e.symm) y =
      (mfderiv J 𝓘(ℝ, E') g (f (e.symm y))).comp
        ((mfderiv I J f (e.symm y)).comp (mfderiv 𝓘(ℝ, E) I e.symm y)) := by
    rw [← mfderiv_comp y (hfd y hy) d1]
    exact mfderiv_comp y (hg.mdifferentiableAt hy.2.2) ((hfd y hy).comp y d1)
  have h2 : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (g ∘ f ∘ e.symm) y) := by
    rw [h1]
    exact (hg.mdifferentiable.mfderiv_bijective hy.2.2).comp
      ((hbij _ hy.2.1).comp (he.mdifferentiable.symm.mfderiv_bijective hy.1))
  rw [mfderiv_eq_fderiv] at h2
  exact h2

/-- **Diffeomorphisms.** If `dω = η` on `V ⊆ N` and `f : M → N` is a diffeomorphism, then
`d(f^* ω) = f^* η` on the preimage of `V`. -/
theorem pullback_diffeomorph (h : MHasWeakExtDeriv J V ω η) (f : M ≃ₘ^∞⟮I, J⟯ N) :
    MHasWeakExtDeriv I (f ⁻¹' V) (mpullbackForm I J f ω) (mpullbackForm I J f η) :=
  h.pullback (h.isOpen.preimage f.continuous) (f.contMDiff.contMDiffOn.of_le (by simp))
    (mapsTo_preimage _ _) fun x _ => (f.mfderivToContinuousLinearEquiv (by simp) x).bijective

end pullback

end MHasWeakExtDeriv

/-- On a vector space the weak exterior derivative of a manifold is the one of `HasWeakExtDeriv`,
for every Haar measure. -/
theorem mhasWeakExtDeriv_iff [CompleteSpace F] {U : Set E} {ω : E → E [⋀^Fin n]→L[ℝ] F}
    {η : E → E [⋀^Fin (n + 1)]→L[ℝ] F} (μ : Measure E) [μ.IsAddHaarMeasure] :
    MHasWeakExtDeriv 𝓘(ℝ, E) U ω η ↔ HasWeakExtDeriv U ω η μ := by
  have := FiniteDimensional.proper_real E
  constructor
  · intro h
    have h1 := h.inChart _ IsSmoothChart.refl
    rw [chartSet_refl, formInChart_refl, formInChart_refl] at h1
    exact h1.change_haar μ
  · intro h
    refine MHasWeakExtDeriv.of_charts h.isOpen fun x hx =>
      ⟨_, IsSmoothChart.refl, mem_univ x, U, h.isOpen, hx, ?_⟩
    rw [chartSet_refl, formInChart_refl, formInChart_refl]
    exact h.change_haar _
