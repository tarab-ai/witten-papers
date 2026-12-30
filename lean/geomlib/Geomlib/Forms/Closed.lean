/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Weak

/-!
# The weak exterior derivative is a closed operator

* `HasWeakExtDeriv.congr_ae`: changes on null sets do not matter.
* `HasWeakExtDeriv.of_tendsto_integral`: limits for weak convergence, that is, for convergence of
  the integrals against test functions.
* `HasWeakExtDeriv.of_tendsto_eLpNorm`: if `ω_k → ω` and `dω_k → η` in `L^p` on every compact subset
  of `U`, `1 ≤ p`, then `dω = η`. Nothing is assumed on `ω` and `η`.
-/

open MeasureTheory Set Filter
open ContinuousAlternatingMap (oneWedge oneWedgeL)
open scoped Topology ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {U : Set E} {μ : Measure E}

/-- Integrals against a continuous function with compact support in `U` are continuous for
convergence in `L^1` on compact subsets of `U`. -/
theorem tendsto_integral_bilin [OpensMeasurableSpace E] {G H W ι : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (B : G →L[ℝ] H →L[ℝ] W) {l : Filter ι} {g : E → G} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) {f : ι → E → H} {f₀ : E → H}
    (hf : ∀ i, LocallyIntegrableOn (f i) U μ) (hf₀ : LocallyIntegrableOn f₀ U μ)
    (hlim : ∀ K ⊆ U, IsCompact K →
      Tendsto (fun i => ∫⁻ x in K, ‖f i x - f₀ x‖ₑ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, B (g x) (f i x) ∂μ) l (𝓝 (∫ x, B (g x) (f₀ x) ∂μ)) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  refine tendsto_integral_of_L1 _ (hf₀.integrable_bilin B hg hgc hgU).aestronglyMeasurable
    (Eventually.of_forall fun i => (hf i).integrable_bilin B hg hgc hgU) ?_
  have h0 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (‖B‖ * C))
    (hlim _ hgU hgc.isCompact) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    fun i => ?_
  change ∫⁻ x, ‖B (g x) (f i x) - B (g x) (f₀ x)‖ₑ ∂μ ≤ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator (isClosed_tsupport g).measurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ tsupport g
  · rw [indicator_of_mem hx, ← _root_.map_sub, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul' (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((B.le_opNorm₂ _ _).trans ?_)
    gcongr
    exact hC x
  · simp [image_eq_zero_of_notMem_tsupport hx]

variable [IsFiniteMeasureOnCompacts μ] {G ι : Type*} [NormedAddCommGroup G]
  {p : ℝ≥0∞} {l : Filter ι} {f : ι → E → G} {f₀ : E → G}

/-- A limit in `L^p` on compact sets of locally integrable functions is locally integrable. The
limit need not be assumed to be measurable: `eLpNorm` is `∞` for functions that are not almost
everywhere strongly measurable. -/
theorem locallyIntegrableOn_of_tendsto_eLpNorm [LocallyCompactSpace E] [l.NeBot]
    (hU : IsOpen U) (hp : 1 ≤ p) (hf : ∀ i, LocallyIntegrableOn (f i) U μ)
    (h : ∀ K ⊆ U, IsCompact K →
      Tendsto (fun i => eLpNorm (f i - f₀) p (μ.restrict K)) l (𝓝 0)) :
    LocallyIntegrableOn f₀ U μ := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have hfin : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  obtain ⟨i, hi⟩ := ((h K hKU hK).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have h2 : MemLp (f i - f₀) 1 (μ.restrict K) :=
    MemLp.mono_exponent ((memLp_iff_eLpNorm_of_ne_zero hp0).2 hi) hp
  have h3 := ((hf i).integrableOn_compact_subset hKU hK).sub (memLp_one_iff_integrable.1 h2)
  exact h3.congr (Eventually.of_forall fun x => by simp)

/-- Convergence in `L^p` on compact sets implies convergence in `L^1` on compact sets, `1 ≤ p`. -/
theorem tendsto_setLIntegral_of_tendsto_eLpNorm (hp : 1 ≤ p)
    (hf : ∀ i, LocallyIntegrableOn (f i) U μ) (hf₀ : LocallyIntegrableOn f₀ U μ) {K : Set E}
    (hKU : K ⊆ U) (hK : IsCompact K)
    (h : Tendsto (fun i => eLpNorm (f i - f₀) p (μ.restrict K)) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x in K, ‖f i x - f₀ x‖ₑ ∂μ) l (𝓝 0) := by
  have hfin : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hc : (μ.restrict K) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    · rw [sub_nonneg, ENNReal.toReal_one, div_one]
      exact div_le_one_of_le₀ ((ENNReal.toReal_mono hpt hp).trans' (by simp))
        ENNReal.toReal_nonneg
  have h0 := ENNReal.Tendsto.mul_const h (Or.inr hc)
  rw [zero_mul] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    fun i => ?_
  have hm : AEStronglyMeasurable (f i - f₀) (μ.restrict K) :=
    ((hf i).integrableOn_compact_subset hKU hK).aestronglyMeasurable.sub
      (hf₀.integrableOn_compact_subset hKU hK).aestronglyMeasurable
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hm
  rwa [eLpNorm_one_eq_lintegral_eNorm] at h1

end MeasureTheory

namespace HasWeakExtDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ} [MeasurableSpace E] {U : Set E} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The zero form. -/
theorem zero (hU : IsOpen U) :
    HasWeakExtDeriv U (fun _ => (0 : E [⋀^Fin n]→L[ℝ] F)) (fun _ => 0) μ where
  isOpen := hU
  locallyIntegrableOn := (integrable_zero E (E [⋀^Fin n]→L[ℝ] F) μ).integrableOn.locallyIntegrableOn
  locallyIntegrableOn_deriv :=
    (integrable_zero E (E [⋀^Fin (n + 1)]→L[ℝ] F) μ).integrableOn.locallyIntegrableOn
  integral_smul_eq φ _ := by simp

/-- Changes on null sets do not matter. -/
theorem congr_ae [OpensMeasurableSpace E] {ω ω' : E → E [⋀^Fin n]→L[ℝ] F}
    {η η' : E → E [⋀^Fin (n + 1)]→L[ℝ] F} (h : HasWeakExtDeriv U ω η μ)
    (h1 : ∀ᵐ x ∂μ, x ∈ U → ω x = ω' x) (h2 : ∀ᵐ x ∂μ, x ∈ U → η x = η' x) :
    HasWeakExtDeriv U ω' η' μ := by
  have hl : ∀ {G : Type _} [NormedAddCommGroup G] {f g : E → G}, LocallyIntegrableOn f U μ →
      (∀ᵐ x ∂μ, x ∈ U → f x = g x) → LocallyIntegrableOn g U μ := by
    intro G _ f g hf hfg x hx
    obtain ⟨s, hs, hfs⟩ := hf x hx
    rw [h.isOpen.nhdsWithin_eq hx] at hs
    obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.1 (inter_mem hs (h.isOpen.mem_nhds hx))
    refine ⟨t, mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hxt), ?_⟩
    refine (hfs.mono_set fun y hy => (hts hy).1).congr ?_
    filter_upwards [ae_restrict_mem ht.measurableSet, ae_restrict_of_ae hfg] with y hy h3
    exact h3 (hts hy).2
  refine ⟨h.isOpen, hl h.locallyIntegrableOn h1, hl h.locallyIntegrableOn_deriv h2,
    fun φ hφ => ?_⟩
  have e1 : ∫ x, φ x • η' x ∂μ = ∫ x, φ x • η x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h2] with x hx
    by_cases hxU : x ∈ U
    · change φ x • η' x = φ x • η x
      rw [hx hxU]
    · simp [image_eq_zero_of_notMem_tsupport fun hh => hxU (hφ.tsupport_subset hh)]
  have e2 : ∫ x, oneWedge (fderiv ℝ φ x) (ω' x) ∂μ = ∫ x, oneWedge (fderiv ℝ φ x) (ω x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h1] with x hx
    by_cases hxU : x ∈ U
    · change oneWedge _ (ω' x) = oneWedge _ (ω x)
      rw [hx hxU]
    · simp [image_eq_zero_of_notMem_tsupport fun hh =>
        hxU (hφ.tsupport_subset (tsupport_fderiv_subset ℝ hh))]
  rw [e1, e2, h.integral_smul_eq φ hφ]

/-- The weak exterior derivative on `U` depends only on the values on `U`. -/
theorem congr [OpensMeasurableSpace E] {ω ω' : E → E [⋀^Fin n]→L[ℝ] F}
    {η η' : E → E [⋀^Fin (n + 1)]→L[ℝ] F} (h : HasWeakExtDeriv U ω η μ) (h1 : EqOn ω ω' U)
    (h2 : EqOn η η' U) : HasWeakExtDeriv U ω' η' μ :=
  h.congr_ae (Eventually.of_forall h1) (Eventually.of_forall h2)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {ω : ι → E → E [⋀^Fin n]→L[ℝ] F}
  {η : ι → E → E [⋀^Fin (n + 1)]→L[ℝ] F} {ω₀ : E → E [⋀^Fin n]→L[ℝ] F}
  {η₀ : E → E [⋀^Fin (n + 1)]→L[ℝ] F}

/-- **The weak exterior derivative is closed** for weak convergence: it is enough that the integrals
against test functions converge. -/
theorem of_tendsto_integral (h : ∀ i, HasWeakExtDeriv U (ω i) (η i) μ)
    (hω₀ : LocallyIntegrableOn ω₀ U μ) (hη₀ : LocallyIntegrableOn η₀ U μ)
    (hω : ∀ φ : E → ℝ, IsTestFunction U φ →
      Tendsto (fun i => ∫ x, oneWedge (fderiv ℝ φ x) (ω i x) ∂μ) l
        (𝓝 (∫ x, oneWedge (fderiv ℝ φ x) (ω₀ x) ∂μ)))
    (hη : ∀ φ : E → ℝ, IsTestFunction U φ →
      Tendsto (fun i => ∫ x, φ x • η i x ∂μ) l (𝓝 (∫ x, φ x • η₀ x ∂μ))) :
    HasWeakExtDeriv U ω₀ η₀ μ where
  isOpen := (h (nonempty_of_neBot l).some).isOpen
  locallyIntegrableOn := hω₀
  locallyIntegrableOn_deriv := hη₀
  integral_smul_eq φ hφ :=
    tendsto_nhds_unique (hη φ hφ)
      ((hω φ hφ).neg.congr fun i => ((h i).integral_smul_eq φ hφ).symm)

/-- **The weak exterior derivative is closed**, for convergence in `L^p` on compact subsets,
`1 ≤ p`. Nothing is assumed on the limits `ω₀` and `η₀`. -/
theorem of_tendsto_eLpNorm [FiniteDimensional ℝ E] [OpensMeasurableSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : ∀ i, HasWeakExtDeriv U (ω i) (η i) μ)
    (hω : ∀ K ⊆ U, IsCompact K →
      Tendsto (fun i => eLpNorm (ω i - ω₀) p (μ.restrict K)) l (𝓝 0))
    (hη : ∀ K ⊆ U, IsCompact K →
      Tendsto (fun i => eLpNorm (η i - η₀) p (μ.restrict K)) l (𝓝 0)) :
    HasWeakExtDeriv U ω₀ η₀ μ := by
  have := FiniteDimensional.proper_real E
  have hU : IsOpen U := (h (nonempty_of_neBot l).some).isOpen
  have h1 := fun i => (h i).locallyIntegrableOn
  have h2 := fun i => (h i).locallyIntegrableOn_deriv
  have hω₀ := locallyIntegrableOn_of_tendsto_eLpNorm hU hp h1 hω
  have hη₀ := locallyIntegrableOn_of_tendsto_eLpNorm hU hp h2 hη
  refine of_tendsto_integral (l := l) h hω₀ hη₀ (fun φ hφ => ?_) fun φ hφ => ?_
  · exact tendsto_integral_bilin (oneWedgeL E F n) (hφ.contDiff.continuous_fderiv (by simp))
      (hφ.hasCompactSupport.fderiv ℝ) ((tsupport_fderiv_subset ℝ).trans hφ.tsupport_subset) h1 hω₀
      fun K hKU hK => tendsto_setLIntegral_of_tendsto_eLpNorm hp h1 hω₀ hKU hK (hω K hKU hK)
  · exact tendsto_integral_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hφ.contDiff.continuous
      hφ.hasCompactSupport hφ.tsupport_subset h2 hη₀
      fun K hKU hK => tendsto_setLIntegral_of_tendsto_eLpNorm hp h2 hη₀ hKU hK (hη K hKU hK)

end HasWeakExtDeriv
