/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Lipschitz
import Geomlib.Manifold.WeakExtDeriv

/-!
# Locally Lipschitz functions on a manifold and the product rule

`MLocallyLipschitzOn I U χ` says that `χ` is locally Lipschitz on `U ⊆ M` in every smooth chart. No
distance on `M` is needed. The derivative of `χ` is Mathlib's `mvfderiv I χ x`; it is `0` at the
points where `χ` is not differentiable, and these are almost no points.

## Main statements

* `MLocallyLipschitzOn.of_charts`: one chart near every point is enough.
* `MLocallyLipschitzOn.of_contMDiffOn`: functions of class `C^1` are locally Lipschitz.
* `MLocallyLipschitzOn.ae_mdifferentiableAt`: Rademacher's theorem, in charts.
* `IsLocalExtr.mvfderiv_eq_zero`: the derivative vanishes at a local extremum.
* `MHasWeakExtDeriv.lipschitz_smul`: the product rule `d(χ ω) = dχ ∧ ω + χ dω`.
* `MHasWeakExtDeriv.oneWedge_mvfderiv`: `d(dχ ∧ ω) = -dχ ∧ dω`.
-/

open Set Filter MeasureTheory
open ContinuousAlternatingMap (oneWedge oneWedge_zero)
open scoped Manifold Topology NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Locally Lipschitz functions between metric spaces -/

section metric

variable {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]
  {s : Set X} {t : Set Y} {f : X → Y}

theorem LocallyLipschitzOn.comp {g : Y → Z} (hg : LocallyLipschitzOn t g)
    (hf : LocallyLipschitzOn s f) (h : MapsTo f s t) : LocallyLipschitzOn s (g ∘ f) := by
  intro x hx
  obtain ⟨K, a, ha, hfa⟩ := hf hx
  obtain ⟨L, b, hb, hgb⟩ := hg (h hx)
  have h1 : Tendsto f (𝓝[s] x) (𝓝[t] f x) := (hf.continuousOn x hx).tendsto_nhdsWithin h
  exact ⟨L * K, a ∩ f ⁻¹' b, inter_mem ha (h1 hb),
    hgb.comp (hfa.mono inter_subset_left) fun y hy => hy.2⟩

theorem LocallyLipschitz.comp_locallyLipschitzOn {g : Y → Z} (hg : LocallyLipschitz g)
    (hf : LocallyLipschitzOn s f) : LocallyLipschitzOn s (g ∘ f) :=
  (locallyLipschitzOn_univ.2 hg).comp hf (mapsTo_univ _ _)

theorem LocallyLipschitzOn.prodMk {g : X → Z} (hf : LocallyLipschitzOn s f)
    (hg : LocallyLipschitzOn s g) : LocallyLipschitzOn s fun x => (f x, g x) := by
  intro x hx
  obtain ⟨K, a, ha, hfa⟩ := hf hx
  obtain ⟨L, b, hb, hgb⟩ := hg hx
  exact ⟨max K L, a ∩ b, inter_mem ha hb,
    (hfa.mono inter_subset_left).prodMk (hgb.mono inter_subset_right)⟩

end metric

/-- A function of class `C^1` on an open set is locally Lipschitz. -/
theorem ContDiffOn.locallyLipschitzOn_of_isOpen {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {s : Set V}
    (hf : ContDiffOn ℝ 1 f s) (hs : IsOpen s) : LocallyLipschitzOn s f := by
  intro x hx
  obtain ⟨K, t, ht, h⟩ := (hf.contDiffAt (hs.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : OpenPartialHomeomorph M E} {U V : Set M} {x : M}

section metric

variable {G G' : Type*} [PseudoEMetricSpace G] [PseudoEMetricSpace G'] {χ : M → G}

variable (I) in
/-- The function `χ` is locally Lipschitz on `U ⊆ M`: in every smooth chart it is. This is meant for
smooth manifolds without boundary. -/
def MLocallyLipschitzOn (U : Set M) (χ : M → G) : Prop :=
  ∀ e : OpenPartialHomeomorph M E, IsSmoothChart I e →
    LocallyLipschitzOn (chartSet e U) (χ ∘ e.symm)

namespace MLocallyLipschitzOn

theorem mono (h : MLocallyLipschitzOn I U χ) (hVU : V ⊆ U) : MLocallyLipschitzOn I V χ :=
  fun e he => (h e he).mono (chartSet_mono e hVU)

theorem const (c : G) : MLocallyLipschitzOn I U fun _ : M => c :=
  fun _ _ => (LocallyLipschitz.const c).locallyLipschitzOn

/-- Composition with a locally Lipschitz function. -/
theorem comp {g : G → G'} (hg : LocallyLipschitz g) (h : MLocallyLipschitzOn I U χ) :
    MLocallyLipschitzOn I U (g ∘ χ) :=
  fun e he => hg.comp_locallyLipschitzOn (h e he)

theorem prodMk {ψ : M → G'} (h : MLocallyLipschitzOn I U χ) (h' : MLocallyLipschitzOn I U ψ) :
    MLocallyLipschitzOn I U fun x => (χ x, ψ x) :=
  fun e he => (h e he).prodMk (h' e he)

/-- **One chart near every point is enough.** -/
theorem of_charts (h : ∀ x ∈ U, ∃ e : OpenPartialHomeomorph M E, IsSmoothChart I e ∧
    x ∈ e.source ∧ ∃ K : ℝ≥0, ∃ t ∈ 𝓝 (e x), LipschitzOnWith K (χ ∘ e.symm) t) :
    MLocallyLipschitzOn I U χ := by
  intro e' he' y hy
  obtain ⟨e, he, hx, K, t, ht, hK⟩ := h (e'.symm y) hy.2
  have hO := (isOpen_chartSet e' e.open_source).mem_nhds (show y ∈ chartSet e' e.source from
    ⟨hy.1, hx⟩)
  have hT : ContDiffAt ℝ 1 (e ∘ e'.symm) y :=
    ((he.contDiffOn_transition he').contDiffAt hO).of_le (by simp)
  obtain ⟨L, s, hs, hL⟩ := hT.exists_lipschitzOnWith
  refine ⟨K * L, s ∩ chartSet e' e.source ∩ (e ∘ e'.symm) ⁻¹' t, mem_nhdsWithin_of_mem_nhds
    (inter_mem (inter_mem hs hO) (hT.continuousAt.preimage_mem_nhds ht)), ?_⟩
  have h1 : LipschitzOnWith (K * L) ((χ ∘ e.symm) ∘ (e ∘ e'.symm))
      (s ∩ chartSet e' e.source ∩ (e ∘ e'.symm) ⁻¹' t) :=
    hK.comp (hL.mono (inter_subset_left.trans inter_subset_left)) fun z hz => hz.2
  have h2 : EqOn (χ ∘ e'.symm) ((χ ∘ e.symm) ∘ (e ∘ e'.symm)) (chartSet e' e.source) :=
    fun z hz => by simp only [Function.comp_apply, e.left_inv hz.2]
  intro z hz w hw
  rw [h2 hz.1.2, h2 hw.1.2]
  exact h1 hz hw

theorem continuousOn [IsManifold I ∞ M] [BoundarylessManifold I M]
    (h : MLocallyLipschitzOn I U χ) : ContinuousOn χ U := by
  intro x hx
  have hx' := mem_interiorChartAt_source (I := I) x
  have h1 := (h _ (isSmoothChart_interiorChartAt x)).continuousOn
  set e := interiorChartAt I x
  have h2 : ContinuousOn ((χ ∘ e.symm) ∘ e) (e.source ∩ U) :=
    h1.comp (e.continuousOn.mono inter_subset_left) fun z hz => mem_chartSet_of_mem hz.1 hz.2
  have h3 : ContinuousOn χ (e.source ∩ U) :=
    h2.congr fun z hz => by simp only [Function.comp_apply, e.left_inv hz.1]
  exact (h3 x ⟨hx', hx⟩).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx')) self_mem_nhdsWithin)

end MLocallyLipschitzOn

/-- On a vector space the notion is the usual one. -/
theorem mlocallyLipschitzOn_iff {U : Set E} (hU : IsOpen U) {χ : E → G} :
    MLocallyLipschitzOn 𝓘(ℝ, E) U χ ↔ LocallyLipschitzOn U χ := by
  constructor
  · intro h
    have h1 := h _ IsSmoothChart.refl
    rwa [chartSet_refl] at h1
  · intro h
    refine MLocallyLipschitzOn.of_charts fun x hx => ⟨_, IsSmoothChart.refl, mem_univ x, ?_⟩
    obtain ⟨K, t, ht, hK⟩ := h hx
    rw [hU.nhdsWithin_eq hx] at ht
    exact ⟨K, t, ht, hK⟩

end metric

/-! ### Rules -/

section normed

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {χ χ' : M → G}

namespace MLocallyLipschitzOn

/-- Functions of class `C^1` are locally Lipschitz. -/
theorem of_contMDiffOn (hU : IsOpen U) (h : ContMDiffOn I 𝓘(ℝ, G) 1 χ U) :
    MLocallyLipschitzOn I U χ := fun e he =>
  (contMDiffOn_iff_contDiffOn.1 (h.comp
    ((he.contMDiffOn_symm.of_le (by simp)).mono inter_subset_left)
      fun _ hy => hy.2)).locallyLipschitzOn_of_isOpen (isOpen_chartSet e hU)

theorem add (h : MLocallyLipschitzOn I U χ) (h' : MLocallyLipschitzOn I U χ') :
    MLocallyLipschitzOn I U fun x => χ x + χ' x :=
  comp (g := fun p : G × G => p.1 + p.2) (contDiff_add (𝕜 := ℝ)).locallyLipschitz (h.prodMk h')

theorem neg (h : MLocallyLipschitzOn I U χ) : MLocallyLipschitzOn I U fun x => -χ x :=
  comp (g := fun p : G => -p) (contDiff_neg (𝕜 := ℝ)).locallyLipschitz h

theorem sub (h : MLocallyLipschitzOn I U χ) (h' : MLocallyLipschitzOn I U χ') :
    MLocallyLipschitzOn I U fun x => χ x - χ' x := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem smul {ψ : M → ℝ} (h : MLocallyLipschitzOn I U ψ) (h' : MLocallyLipschitzOn I U χ) :
    MLocallyLipschitzOn I U fun x => ψ x • χ x :=
  comp (g := fun p : ℝ × G => p.1 • p.2) (contDiff_smul (𝕜 := ℝ)).locallyLipschitz (h.prodMk h')

theorem mul {χ χ' : M → ℝ} (h : MLocallyLipschitzOn I U χ) (h' : MLocallyLipschitzOn I U χ') :
    MLocallyLipschitzOn I U fun x => χ x * χ' x := h.smul h'

theorem max {χ χ' : M → ℝ} (h : MLocallyLipschitzOn I U χ) (h' : MLocallyLipschitzOn I U χ') :
    MLocallyLipschitzOn I U fun x => max (χ x) (χ' x) :=
  comp (g := fun p : ℝ × ℝ => Max.max p.1 p.2) lipschitzWith_max.locallyLipschitz (h.prodMk h')

theorem min {χ χ' : M → ℝ} (h : MLocallyLipschitzOn I U χ) (h' : MLocallyLipschitzOn I U χ') :
    MLocallyLipschitzOn I U fun x => min (χ x) (χ' x) :=
  comp (g := fun p : ℝ × ℝ => Min.min p.1 p.2) lipschitzWith_min.locallyLipschitz (h.prodMk h')

end MLocallyLipschitzOn

end normed

/-! ### The derivative -/

/-- **The derivative vanishes at a local extremum**, without any hypothesis on the function. -/
theorem IsLocalExtr.mvfderiv_eq_zero [IsManifold I ∞ M] [BoundarylessManifold I M] {χ : M → ℝ}
    (h : IsLocalExtr χ x) : mvfderiv I χ x = 0 := by
  have hx := mem_interiorChartAt_source (I := I) x
  have he := isSmoothChart_interiorChartAt (I := I) x
  rw [mvfderiv_eq_fderiv_comp he χ hx]
  set e := interiorChartAt I x
  have h1 : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto
  have h2 : IsLocalExtr (χ ∘ e.symm) (e x) := by
    have h3 : IsExtrFilter χ (𝓝 x) (e.symm (e x)) := by rwa [e.left_inv hx]
    exact h3.comp_of_tendsto h1
  rw [h2.fderiv_eq_zero]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {χ : M → ℝ}

/-- **Rademacher's theorem** in a chart: a locally Lipschitz function is differentiable at almost
every point. -/
theorem MLocallyLipschitzOn.ae_mdifferentiableAt (hχ : MLocallyLipschitzOn I U χ) (hU : IsOpen U)
    (he : IsSmoothChart I e) :
    ∀ᵐ y ∂(Measure.addHaar : Measure E), y ∈ chartSet e U →
      MDifferentiableAt I 𝓘(ℝ, ℝ) χ (e.symm y) := by
  filter_upwards [(hχ e he).ae_differentiableAt (isOpen_chartSet e hU)] with y hy hyU
  exact (mdifferentiableAt_iff_comp_chart_symm he χ hyU.1).2 (hy hyU)

namespace MHasWeakExtDeriv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
  {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
  {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}

/-- **Product rule** `d(χ ω) = dχ ∧ ω + χ dω` for a locally Lipschitz function `χ` on a
manifold. -/
theorem lipschitz_smul (h : MHasWeakExtDeriv I U ω η) (hχ : MLocallyLipschitzOn I U χ) :
    MHasWeakExtDeriv I U (fun x => χ x • ω x)
      (fun x => oneWedge (mvfderiv I χ x) (ω x) + χ x • η x) := by
  refine ⟨h.isOpen, fun e he => ((h.inChart e he).lipschitz_smul (hχ e he)).congr
    (fun _ _ => rfl) fun y hy => ?_⟩
  dsimp only
  rw [fderiv_comp_chart_symm he χ hy.1, formInChart_add, Pi.add_apply, formInChart_oneWedge,
    formInChart_smul]
  rfl

/-- **`d(dχ ∧ ω) = -dχ ∧ dω`** for a locally Lipschitz function `χ`. -/
theorem oneWedge_mvfderiv [CompleteSpace F] (h : MHasWeakExtDeriv I U ω η)
    (hχ : MLocallyLipschitzOn I U χ) :
    MHasWeakExtDeriv I U (fun x => oneWedge (mvfderiv I χ x) (ω x))
      (fun x => -oneWedge (mvfderiv I χ x) (η x)) :=
  ((h.lipschitz_smul hχ).weak_dd.sub (h.weak_dd.lipschitz_smul hχ)).congr
    (fun x _ => by simp) (fun x _ => by simp)

end MHasWeakExtDeriv
