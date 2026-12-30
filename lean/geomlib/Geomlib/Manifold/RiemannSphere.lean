/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.ComplexCurve
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The Riemann sphere

The Riemann sphere is `OnePoint ℂ`, the set `ℂ ∪ {∞}` with the topology of the one-point
compactification. By the instances of Mathlib it is compact, connected and a Hausdorff space.
Mathlib v4.37.1 has no charts on it. We define here **the structure of a complex curve on
`OnePoint ℂ`**, as a global instance, with the two charts `z` on `ℂ` and `w = 1 / z` on the
complement of `0`. (The sphere `Metric.sphere` of Mathlib is a real analytic manifold; Mathlib has
no complex structure on it.)

## Main definitions

* `RiemannSphere.inversion`: the homeomorphism `z ↦ 1 / z`, with `0 ↦ ∞` and `∞ ↦ 0`.
* `RiemannSphere.chartZero`, `RiemannSphere.chartInfty`: the two charts.

## Main results

* `RiemannSphere.contMDiff_iff`: a map on the sphere is of class `C^n` if and only if it is so in
  the coordinates `z` and `w`. `RiemannSphere.contMDiff_inversion`: the inversion is holomorphic.
* `RiemannSphere.formInChart_chartInfty`: `g dz` is `-g(1 / w) / w² dw`.
* `RiemannSurface.IsHolomorphicOneForm.eq_zero_of_onePoint`: **there is no holomorphic 1-form on the
  Riemann sphere except zero.**
-/

open Set Filter Topology OnePoint
open RiemannSurface
open scoped Manifold

namespace RiemannSphere

/-! ### The inversion -/

/-- The map `z ↦ 1 / z`, with `0 ↦ ∞` and `∞ ↦ 0`. -/
private noncomputable def invMap (p : OnePoint ℂ) : OnePoint ℂ :=
  open Classical in p.elim (0 : ℂ) fun z => if z = 0 then ∞ else (z⁻¹ : ℂ)

private theorem invMap_coe {z : ℂ} (hz : z ≠ 0) : invMap z = (z⁻¹ : ℂ) := ite_eq_right hz

private theorem invMap_zero : invMap (0 : ℂ) = ∞ := ite_eq_left rfl

private theorem invMap_invMap (p : OnePoint ℂ) : invMap (invMap p) = p := by
  induction p using OnePoint.rec with
  | infty => exact invMap_zero
  | coe z =>
    obtain rfl | hz := eq_or_ne z 0
    · rw [invMap_zero]
      rfl
    · rw [invMap_coe hz, invMap_coe (inv_ne_zero hz), inv_inv]

private theorem continuous_invMap : Continuous invMap := by
  have h0 : coclosedCompact ℂ = Bornology.cobounded ℂ := by
    rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]
  refine continuous_iff_continuousAt.2 fun p => ?_
  induction p using OnePoint.rec with
  | infty =>
    rw [continuousAt_infty', h0]
    refine ((continuous_coe.tendsto (0 : ℂ)).comp tendsto_inv₀_cobounded).congr' ?_
    filter_upwards [Bornology.isBounded_def.1 (Bornology.isBounded_singleton (x := (0 : ℂ)))]
      with z hz
    exact (invMap_coe hz).symm
  | coe z =>
    rw [continuousAt_coe]
    obtain rfl | hz := eq_or_ne z 0
    · rw [continuousAt_iff_punctured_nhds, Function.comp_apply, invMap_zero]
      refine ((h0 ▸ tendsto_coe_infty).comp tendsto_inv₀_nhdsNE_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (invMap_coe hz).symm
    · have h1 : ContinuousAt (fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ)) z :=
        continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact (invMap_coe hw).symm

/-- **The inversion** `z ↦ 1 / z` of the Riemann sphere, with `0 ↦ ∞` and `∞ ↦ 0`. -/
noncomputable def inversion : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := invMap
  invFun := invMap
  left_inv := invMap_invMap
  right_inv := invMap_invMap
  continuous_toFun := continuous_invMap
  continuous_invFun := continuous_invMap

theorem inversion_symm : inversion.symm = inversion := rfl

theorem inversion_inversion (p : OnePoint ℂ) : inversion (inversion p) = p := invMap_invMap p

theorem inversion_infty : inversion ∞ = (0 : ℂ) := rfl

theorem inversion_zero : inversion (0 : ℂ) = ∞ := invMap_zero

theorem inversion_coe {z : ℂ} (hz : z ≠ 0) : inversion z = (z⁻¹ : ℂ) := invMap_coe hz

/-! ### The two charts -/

/-- The coordinate `z`, on `ℂ`. -/
noncomputable def chartZero : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  (isOpenEmbedding_coe.toOpenPartialHomeomorph (OnePoint.some : ℂ → OnePoint ℂ)).symm

/-- The coordinate `w = 1 / z`, on the complement of `0`. -/
noncomputable def chartInfty : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  inversion.toOpenPartialHomeomorph.trans chartZero

theorem chartZero_source : chartZero.source = {∞}ᶜ := by
  rw [compl_infty]
  exact image_univ

theorem chartZero_target : chartZero.target = univ := rfl

theorem chartZero_symm_apply (z : ℂ) : chartZero.symm z = z := rfl

theorem chartZero_coe (z : ℂ) : chartZero z = z := chartZero.right_inv (mem_univ z)

theorem coe_mem_chartZero_source (z : ℂ) : (z : OnePoint ℂ) ∈ chartZero.source := by
  rw [chartZero_source]
  exact coe_ne_infty z

theorem chartInfty_target : chartInfty.target = univ := by
  ext w
  simp [chartInfty, chartZero_target]

theorem chartInfty_symm_apply (w : ℂ) : chartInfty.symm w = inversion w := rfl

theorem chartInfty_source : chartInfty.source = {((0 : ℂ) : OnePoint ℂ)}ᶜ := by
  ext p
  have h1 : p ∈ chartInfty.source ↔ inversion p ∈ chartZero.source := by
    simp [chartInfty]
  rw [h1, chartZero_source, mem_compl_iff, mem_compl_iff, mem_singleton_iff, mem_singleton_iff,
    not_iff_not]
  exact ⟨fun h => by rw [← inversion_inversion p, h, inversion_infty],
    fun h => by rw [h, inversion_zero]⟩

theorem chartInfty_infty : chartInfty ∞ = 0 := chartZero_coe 0

theorem chartInfty_coe {z : ℂ} (hz : z ≠ 0) : chartInfty z = z⁻¹ :=
  (congrArg chartZero (inversion_coe hz)).trans (chartZero_coe _)

theorem infty_mem_chartInfty_source : ∞ ∈ chartInfty.source := by
  rw [chartInfty_source]
  exact infty_ne_coe 0

/-- **The Riemann sphere as a complex curve**: the space `ℂ ∪ {∞}` with the two charts `z` and
`1 / z`. -/
noncomputable instance instChartedSpace : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := {chartZero, chartInfty}
  chartAt p := p.elim chartInfty fun _ => chartZero
  mem_chart_source p := by
    induction p using OnePoint.rec with
    | infty => exact infty_mem_chartInfty_source
    | coe z => exact coe_mem_chartZero_source z
  chart_mem_atlas p := by
    induction p using OnePoint.rec with
    | infty => exact .inr rfl
    | coe z => exact .inl rfl

theorem atlas_eq : atlas ℂ (OnePoint ℂ) = {chartZero, chartInfty} := rfl

theorem chartAt_coe (z : ℂ) : chartAt ℂ (z : OnePoint ℂ) = chartZero := rfl

theorem chartAt_infty : chartAt ℂ (∞ : OnePoint ℂ) = chartInfty := rfl

/-- The changes of the charts are `z ↦ 1 / z`, on the complement of `0`. -/
instance instIsManifold (n : WithTop ℕ∞) : IsManifold 𝓘(ℂ, ℂ) n (OnePoint ℂ) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ]
  obtain rfl | rfl := he <;> obtain rfl | rfl := he'
  · exact contDiffOn_id.congr fun z _ => chartZero_coe z
  · refine ContDiffOn.congr (f := fun z => z⁻¹) (fun z hz => ?_) fun z hz => ?_
    all_goals
      have h : z ≠ 0 := by
        have h1 : (z : OnePoint ℂ) ∈ chartInfty.source := hz.2
        rw [chartInfty_source] at h1
        exact fun h => h1 (congrArg _ h)
    · exact (contDiffAt_inv ℂ h).contDiffWithinAt
    · exact chartInfty_coe h
  · refine ContDiffOn.congr (f := fun z => z⁻¹) (fun z hz => ?_) fun z hz => ?_
    all_goals
      have h : z ≠ 0 := by
        have h1 : inversion z ∈ chartZero.source := hz.2
        rw [chartZero_source] at h1
        exact fun h => h1 (h ▸ inversion_zero)
    · exact (contDiffAt_inv ℂ h).contDiffWithinAt
    · exact (congrArg chartZero (inversion_coe h)).trans (chartZero_coe _)
  · exact contDiffOn_id.congr fun w hw => chartInfty.right_inv hw.1

example : CompactSpace (OnePoint ℂ) := inferInstance

example : T2Space (OnePoint ℂ) := inferInstance

example : ConnectedSpace (OnePoint ℂ) := inferInstance

/-! ### Maps in the two coordinates -/

section contMDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ] {n : WithTop ℕ∞}
  [IsManifold 𝓘(𝕜, ℂ) n (OnePoint ℂ)]

variable (𝕜 n) in
/-- The inclusion `ℂ → ℂ ∪ {∞}` is of class `C^n`, in the real and in the complex sense. -/
theorem contMDiff_coe : ContMDiff 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) n (OnePoint.some : ℂ → OnePoint ℂ) :=
  contMDiffOn_univ.1 (contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (.inl rfl) : chartZero ∈ IsManifold.maximalAtlas _ n _))

variable (𝕜 n) in
/-- The coordinate `w = 1 / z` as a map `ℂ → ℂ ∪ {∞}` is of class `C^n`. -/
theorem contMDiff_inversion_coe : ContMDiff 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) n fun w : ℂ => inversion w := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (.inr rfl) : chartInfty ∈ IsManifold.maximalAtlas 𝓘(𝕜, ℂ) n _)
  rw [chartInfty_target] at h
  exact contMDiffOn_univ.1 h

/-- **A map on the Riemann sphere** is of class `C^n` if and only if it is so in the coordinates `z`
and `w = 1 / z`. -/
theorem contMDiff_iff {E H N : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} [TopologicalSpace N] [ChartedSpace H N] {f : OnePoint ℂ → N} :
    ContMDiff 𝓘(𝕜, ℂ) I n f ↔ ContMDiff 𝓘(𝕜, ℂ) I n (fun z : ℂ => f z) ∧
      ContMDiff 𝓘(𝕜, ℂ) I n fun w : ℂ => f (inversion w) := by
  refine ⟨fun h => ⟨h.comp (contMDiff_coe 𝕜 n), h.comp (contMDiff_inversion_coe 𝕜 n)⟩,
    fun ⟨h0, h1⟩ p => ?_⟩
  induction p using OnePoint.rec with
  | infty =>
    have h2 : ContMDiffAt 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) n chartInfty ∞ := contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (.inr rfl)) infty_mem_chartInfty_source
    refine ((h1 (chartInfty ∞)).comp ∞ h2).congr_of_eventuallyEq (eventually_of_mem
      (chartInfty.open_source.mem_nhds infty_mem_chartInfty_source) fun p hp => ?_)
    exact congrArg f (chartInfty.left_inv hp).symm
  | coe z =>
    have h2 : ContMDiffAt 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) n chartZero (z : OnePoint ℂ) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (.inl rfl))
        (coe_mem_chartZero_source z)
    refine ((h0 (chartZero z)).comp (z : OnePoint ℂ) h2).congr_of_eventuallyEq (eventually_of_mem
      (chartZero.open_source.mem_nhds (coe_mem_chartZero_source z)) fun p hp => ?_)
    exact congrArg f (chartZero.left_inv hp).symm

variable (𝕜 n) in
/-- The inversion is of class `C^n`, in the real and in the complex sense. -/
theorem contMDiff_inversion : ContMDiff 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) n inversion := by
  refine contMDiff_iff.2 ⟨contMDiff_inversion_coe 𝕜 n, ?_⟩
  simp only [inversion_inversion]
  exact contMDiff_coe 𝕜 n

end contMDiff

/-! ### Holomorphic 1-forms -/

variable {ω : ∀ p : OnePoint ℂ, TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℂ}

/-- **The change of the coordinate of a 1-form.** Since `dz = -dw / w²`, a form that is `a dz` at
the point `z = 1 / w` is `-a / w² dw` there. -/
theorem formInChart_chartInfty {a w : ℂ} (hw : w ≠ 0)
    (h : formInChart 𝓘(ℝ, ℂ) chartZero ω w⁻¹ = a • dz) :
    formInChart 𝓘(ℝ, ℂ) chartInfty ω w = (-(w ^ 2)⁻¹ * a) • dz := by
  have h0 : IsSmoothChart 𝓘(ℝ, ℂ) chartZero := isSmoothChart_chartAt ((0 : ℂ) : OnePoint ℂ)
  have h1 : IsSmoothChart 𝓘(ℝ, ℂ) chartInfty := isSmoothChart_chartAt (∞ : OnePoint ℂ)
  have h2 {v : ℂ} (hv : v ≠ 0) : (chartZero ∘ chartInfty.symm) v = v⁻¹ :=
    (congrArg chartZero (inversion_coe hv)).trans (chartZero_coe _)
  have h3 : HasFDerivAt (𝕜 := ℝ) (chartZero ∘ chartInfty.symm)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(w ^ 2)⁻¹)).restrictScalars ℝ) w :=
    ((hasDerivAt_inv hw).hasFDerivAt.restrictScalars ℝ).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ne.mem_nhds hw) fun v hv => h2 hv)
  have hw' : w ∈ chartSet chartInfty chartZero.source := by
    refine ⟨by rw [chartInfty_target]; exact mem_univ w, ?_⟩
    change inversion w ∈ chartZero.source
    rw [inversion_coe hw]
    exact coe_mem_chartZero_source _
  rw [formInChart_eq_formPullback h0 h1 ω hw']
  ext v
  rw [formPullback_apply, h2 hw, h, h3.fderiv]
  simp only [_root_.smul_apply, dz_apply, smul_eq_mul]
  change a * (v 0 * -(w ^ 2)⁻¹) = _
  ring

/-- **There is no holomorphic 1-form on the Riemann sphere except zero.** In the coordinate `z` the
form is `g dz` with an entire function `g`. In the coordinate `w` it is `k dw`, so
`g(z) = -k(1 / z) / z²`. This tends to zero for `z → ∞`, and `g = 0` by the theorem of Liouville. -/
theorem _root_.RiemannSurface.IsHolomorphicOneForm.eq_zero_of_onePoint
    (h : IsHolomorphicOneForm ω) : ω = 0 := by
  obtain ⟨g, hg, h1⟩ := h chartZero (.inl rfl)
  obtain ⟨k, hk, h2⟩ := h chartInfty (.inr rfl)
  rw [chartZero_target, differentiableOn_univ] at hg
  rw [chartInfty_target, differentiableOn_univ] at hk
  have h3 {w : ℂ} (hw : w ≠ 0) : k w = -(w ^ 2)⁻¹ * g w⁻¹ := by
    have h4 := (h2 w (by rw [chartInfty_target]; exact mem_univ w)).symm.trans
      (formInChart_chartInfty hw (h1 _ (mem_univ _)))
    simpa using DFunLike.congr_fun h4 ![1]
  have h4 {z : ℂ} (hz : z ≠ 0) : g z = -(z⁻¹ ^ 2 * k z⁻¹) := by
    rw [h3 (inv_ne_zero hz), inv_inv]
    field_simp
  -- `g` tends to zero for `z → ∞`
  have h5 : Tendsto g (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    have h6 : Tendsto (fun w : ℂ => -(w ^ 2 * k w)) (𝓝 0) (𝓝 0) := by
      have h7 : Continuous fun w : ℂ => -(w ^ 2 * k w) :=
        ((continuous_pow 2).mul hk.continuous).neg
      simpa using h7.tendsto 0
    refine (h6.comp tendsto_inv₀_cobounded).congr' ?_
    filter_upwards [Bornology.isBounded_def.1 (Bornology.isBounded_singleton (x := (0 : ℂ)))]
      with z hz
    exact (h4 hz).symm
  have h6 (z : ℂ) : g z = 0 := hg.apply_eq_of_tendsto_cocompact z h5
  have h7 : k 0 = 0 := by
    refine tendsto_nhds_unique (l := 𝓝[≠] (0 : ℂ))
      (hk.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [h3 hw, h6, mul_zero]
  funext p
  induction p using OnePoint.rec with
  | infty =>
    refine (formInChart_apply_chart_eq_zero (isSmoothChart_chartAt (∞ : OnePoint ℂ))
      infty_mem_chartInfty_source).1 ?_
    refine (h2 _ (chartInfty.map_source infty_mem_chartInfty_source)).trans ?_
    rw [chartInfty_infty, h7, zero_smul]
  | coe z =>
    refine (formInChart_apply_chart_eq_zero (isSmoothChart_chartAt (z : OnePoint ℂ))
      (coe_mem_chartZero_source z)).1 ?_
    refine (h1 _ (mem_univ _)).trans ?_
    rw [h6, zero_smul]

end RiemannSphere
