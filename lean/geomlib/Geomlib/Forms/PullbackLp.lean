/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.FibreIntegral
import Geomlib.Manifold.LocallyHaar

/-!
# Pullbacks and integrals over `[0, 1]` in `L^p`

Let `T` be a map between vector spaces, and let the image under `T` of the measure `ρ` be at most a
constant times the measure `σ`. Then the pullback of forms under `T` is bounded in `L^p`, with a
constant that does not depend on the form.

* `HasLocalImageBound T ρ σ y`: near `y` the map `T` is of class `C¹`, and the image of `ρ` is at
  most a constant times `σ`.
* `ContDiffAt.hasLocalImageBound`: this holds for Haar measures, if the derivative of `T` at `y` is
  bijective.
* `ContDiffAt.hasLocalImageBound_prod`: it holds for a family `T : ℝ × E → E'` of such maps.
* `exists_eLpNorm_formPullback_le`: the bound for the pullback of forms.
* `eLpNorm_integral_prod_le`: the `L^p` norm of a mean is at most the `L^p` norm on the product,
  `1 ≤ p < ∞`.
* `exists_eLpNorm_fibreIntegral_le`: the integral of a form over `t ∈ [0, 1]` is bounded in `L^p`,
  `1 ≤ p < ∞`; `fibreIntegral_sub_ae`: it is linear on integrable forms, almost everywhere.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

section measure

/-- **Near the point `y` the map `T` is of class `C¹`, and the image of the measure `ρ` under `T` is
at most a constant times `σ`**: this holds on a compact neighbourhood of `y`, which may be chosen in
a given one; and only the measure `σ` near `T y` is needed. -/
def HasLocalImageBound {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] (T : X → E) (ρ : Measure X)
    (σ : Measure E) (y : X) : Prop :=
  ∀ A ∈ 𝓝 y, ∀ B ∈ 𝓝 (T y), ∃ C : ℝ≥0, ∃ K ∈ 𝓝 y, K ⊆ A ∧ IsCompact K ∧ ContinuousOn T K ∧
    ContinuousOn (fderiv ℝ T) K ∧ (ρ.restrict K).map T ≤ C • σ.restrict B

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The image of Haar measure under a local diffeomorphism of a vector space. -/
private theorem ContDiffAt.exists_map_addHaar_le {T : E → E} {y : E} (hT : ContDiffAt ℝ 1 T y)
    (hbij : Function.Bijective (fderiv ℝ T y)) (μ : Measure E) [μ.IsAddHaarMeasure] {A B : Set E}
    (hA : A ∈ 𝓝 y) (hB : B ∈ 𝓝 (T y)) :
    ∃ C : ℝ≥0, ∃ K ∈ 𝓝 y, K ⊆ A ∧ IsCompact K ∧ ContinuousOn T K ∧
      ContinuousOn (fderiv ℝ T) K ∧ (μ.restrict K).map T ≤ C • μ.restrict B := by
  have := FiniteDimensional.proper_real E
  obtain ⟨C, N, hN, hC⟩ := hT.exists_addHaar_image_le hbij μ
  obtain ⟨u, hu, hTu⟩ := hT.contDiffOn le_rfl (by simp)
  let L : E ≃L[ℝ] E := .ofBijective (fderiv ℝ T y) (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2)
  have hL : HasFDerivAt T (L : E →L[ℝ] E) y := (hT.differentiableAt one_ne_zero).hasFDerivAt
  let P := hT.toOpenPartialHomeomorph T hL one_ne_zero
  obtain ⟨K, hK, hKS, hKc⟩ := local_compact_nhds (inter_mem (inter_mem hA hN)
    (inter_mem (inter_mem (interior_mem_nhds.2 hu)
      (P.open_source.mem_nhds (hT.mem_toOpenPartialHomeomorph_source hL one_ne_zero)))
        (hT.continuousAt.preimage_mem_nhds hB)))
  have hTi : ContDiffOn ℝ 1 T (interior u) := hTu.mono interior_subset
  have hKi : K ⊆ interior u := fun z hz => (hKS hz).2.1.1
  have hTK := hTi.continuousOn.mono hKi
  refine ⟨C, K, hK, fun z hz => (hKS hz).1.1, hKc, hTK,
    (hTi.continuousOn_fderiv_of_isOpen isOpen_interior le_rfl).mono hKi, Measure.le_iff.2
      fun s hs => ?_⟩
  rw [Measure.map_apply_of_aemeasurable (hTK.aemeasurable hKc.measurableSet) hs,
    Measure.restrict_apply' hKc.measurableSet, inter_comm]
  refine ((hC (K ∩ T ⁻¹' s) (fun z hz => (hKS hz.1).1.2) (hTK.measurableSet_inter_preimage
    hKc.measurableSet hs) (P.injOn.mono fun z hz => (hKS hz.1).2.1.2)).2).trans ?_
  change _ ≤ (C : ℝ≥0∞) * μ.restrict B s
  rw [Measure.restrict_apply hs]
  gcongr
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨hz.2, (hKS hz.1).2.2⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

/-- **The image of Haar measure under a local diffeomorphism** is locally at most a constant times
Haar measure. -/
theorem ContDiffAt.hasLocalImageBound {T : E → E'} {y : E} (hT : ContDiffAt ℝ 1 T y)
    (hbij : Function.Bijective (fderiv ℝ T y)) (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure E') [ν.IsAddHaarMeasure] : HasLocalImageBound T μ ν y := by
  intro A hA B hB
  let L : E ≃L[ℝ] E' := .ofBijective (fderiv ℝ T y) (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2)
  have hT1 : ContDiffAt ℝ 1 (L.symm ∘ T) y := L.symm.contDiff.contDiffAt.comp y hT
  have h1 (z : E) : fderiv ℝ (L.symm ∘ T) z = (L.symm : E' →L[ℝ] E).comp (fderiv ℝ T z) :=
    L.symm.comp_fderiv
  have h2 (z : E) : fderiv ℝ T z = (L : E →L[ℝ] E').comp (fderiv ℝ (L.symm ∘ T) z) := by
    ext v
    simp [h1]
  have h3 : T = L ∘ (L.symm ∘ T) := funext fun z => (L.apply_symm_apply _).symm
  obtain ⟨C, K, hK, hKA, hKc, h4, h5, h6⟩ := hT1.exists_map_addHaar_le
    (by rw [h1]; exact L.symm.bijective.comp hbij) μ hA
    (B := L ⁻¹' B) (L.continuous.continuousAt.preimage_mem_nhds (by simpa using hB))
  have hLm : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have : (μ.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  obtain ⟨D, h7, -⟩ := ComparableOn.of_isAddHaar (μ.map L) ν B
  refine ⟨C * D, K, hK, hKA, hKc, h3 ▸ L.continuous.comp_continuousOn h4, ?_, ?_⟩
  · simp only [funext h2]
    exact continuousOn_const.clm_comp h5
  · calc (μ.restrict K).map T = ((μ.restrict K).map (L.symm ∘ T)).map L := by
          rw [AEMeasurable.map_map_of_aemeasurable hLm.measurable.aemeasurable
            (h4.aemeasurable hKc.measurableSet), ← h3]
      _ ≤ (C • μ.restrict (L ⁻¹' B)).map L := Measure.map_mono h6 hLm.measurable
      _ = C • (μ.map L).restrict B := by
          rw [Measure.map_smul _ hLm.measurable.aemeasurable, hLm.restrict_map]
      _ ≤ C • D • ν.restrict B := by gcongr
      _ = _ := (mul_smul _ _ _).symm

/-- **The same for a family of local diffeomorphisms**: if the derivative of `y ↦ T (t, y)` is
bijective at one point, then near this point the image of `dt dμ` under `T` is at most a constant
times Haar measure. -/
theorem ContDiffAt.hasLocalImageBound_prod {T : ℝ × E → E'} {q : ℝ × E} (hT : ContDiffAt ℝ 1 T q)
    (hbij : Function.Bijective (fderiv ℝ (fun y => T (q.1, y)) q.2)) (μ : Measure E)
    [μ.IsAddHaarMeasure] (ν : Measure E') [ν.IsAddHaarMeasure] :
    HasLocalImageBound T (volume.prod μ) ν q := by
  intro A hA B hB
  have := FiniteDimensional.proper_real E
  have := FiniteDimensional.proper_real E'
  let P (r : ℝ × E) : ℝ × E' := (r.1, T r)
  have hP : ContDiffAt ℝ 1 P q := contDiffAt_fst.prodMk hT
  have hTd : HasFDerivAt T (fderiv ℝ T q) q := (hT.differentiableAt one_ne_zero).hasFDerivAt
  have hPd : fderiv ℝ P q = (ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ T q) :=
    (hasFDerivAt_fst.prodMk hTd).fderiv
  have h1 : fderiv ℝ (fun y => T (q.1, y)) q.2 = (fderiv ℝ T q).comp (.inr ℝ ℝ E) :=
    (hTd.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
  have hb : Function.Bijective (fderiv ℝ P q) := by
    rw [hPd]
    rw [h1] at hbij
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h2 : v.1 = 0 := congrArg Prod.fst hv
      have h3 : fderiv ℝ T q v = 0 := congrArg Prod.snd hv
      have h4 : v = ContinuousLinearMap.inr ℝ ℝ E v.2 := Prod.ext h2 rfl
      rw [h4] at h3 ⊢
      rw [(injective_iff_map_eq_zero _).1 hbij.1 v.2 h3, map_zero]
    · intro w
      obtain ⟨v, hv⟩ := hbij.2 (w.2 - fderiv ℝ T q (w.1, 0))
      refine ⟨(w.1, v), Prod.ext rfl ?_⟩
      have h2 : ((w.1, v) : ℝ × E) = (w.1, 0) + ContinuousLinearMap.inr ℝ ℝ E v := by simp
      change fderiv ℝ T q (w.1, v) = w.2
      rw [h2, map_add]
      exact add_eq_of_eq_sub' hv
  obtain ⟨u, hu, hTu⟩ := hT.contDiffOn le_rfl (by simp)
  obtain ⟨C, K, hK, hKS, hKc, h2, -, h4⟩ := hP.hasLocalImageBound hb (volume.prod μ)
    (volume.prod ν) _ (inter_mem hA (interior_mem_nhds.2 hu)) _
      (prod_mem_nhds (Icc_mem_nhds (sub_one_lt q.1) (lt_add_one q.1)) hB)
  let J := Icc (q.1 - 1) (q.1 + 1)
  refine ⟨C * 2, K, hK, fun r hr => (hKS hr).1, hKc, continuous_snd.comp_continuousOn h2,
    ((hTu.mono interior_subset).continuousOn_fderiv_of_isOpen isOpen_interior le_rfl).mono
      fun r hr => (hKS hr).2, ?_⟩
  calc (((volume : Measure ℝ).prod μ).restrict K).map T
      = ((((volume : Measure ℝ).prod μ).restrict K).map P).map Prod.snd :=
        (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
          (h2.aemeasurable hKc.measurableSet)).symm
    _ ≤ (C • ((volume : Measure ℝ).prod ν).restrict (J ×ˢ B)).map Prod.snd :=
        Measure.map_mono h4 measurable_snd
    _ = (C * 2) • ν.restrict B := by
        rw [← Measure.prod_restrict, Measure.map_smul, Measure.map_snd_prod, mul_smul,
          Measure.restrict_apply_univ, Real.volume_Icc]
        · norm_num
          rfl
        · exact measurable_snd.aemeasurable

end measure

section pullback

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The pullback of forms is bounded in `L^p`** on a compact set `K`, if the image of the measure
on `K` is at most a constant times the measure `σ`. The constant does not depend on the form. -/
theorem exists_eLpNorm_formPullback_le {T : X → E} {K : Set X} (hK : IsCompact K)
    (hT : ContinuousOn T K) (hT' : ContinuousOn (fderiv ℝ T) K) {ρ : Measure X} {σ : Measure E}
    {C : ℝ≥0} (hC : (ρ.restrict K).map T ≤ C • σ) (n : ℕ) (p : ℝ≥0∞) :
    ∃ C' : ℝ≥0, ∀ w : E → E [⋀^Fin n]→L[ℝ] F, AEStronglyMeasurable w σ →
      AEStronglyMeasurable (formPullback T w) (ρ.restrict K) ∧
        eLpNorm (formPullback T w) p (ρ.restrict K) ≤ C' * eLpNorm w p σ := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hT'
  have hm := hT.aemeasurable (μ := ρ) hK.measurableSet
  have hC1 : (ρ.restrict K).map T ≤ (C : ℝ≥0∞) • σ := hC
  let A' : ℝ≥0 := A.toNNReal ^ n
  refine ⟨A' * (C ^ (1 / p).toReal), fun w hw => ?_⟩
  have hw1 : AEStronglyMeasurable w ((ρ.restrict K).map T) :=
    (hw.smul_measure (C : ℝ≥0∞)).mono_measure hC1
  have h1 : AEStronglyMeasurable (w ∘ T) (ρ.restrict K) := hw1.comp_aemeasurable hm
  have hcont : Continuous fun q : (E [⋀^Fin n]→L[ℝ] F) × (X →L[ℝ] E) =>
      q.1.compContinuousLinearMap q.2 :=
    continuous_iff_continuousAt.2 fun q =>
      (ContinuousAlternatingMap.hasStrictFDerivAt_compContinuousLinearMap
        q).hasFDerivAt.continuousAt
  have h2 : AEStronglyMeasurable (formPullback T w) (ρ.restrict K) :=
    hcont.comp_aestronglyMeasurable (h1.prodMk (hT'.aestronglyMeasurable hK.measurableSet))
  refine ⟨h2, ?_⟩
  calc eLpNorm (formPullback T w) p (ρ.restrict K)
      ≤ A' • eLpNorm (w ∘ T) p (ρ.restrict K) := by
        refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul h2
          ((ae_restrict_mem hK.measurableSet).mono fun x hx => ?_) p
        refine NNReal.coe_le_coe.1
          ((ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_)
        rw [Fintype.card_fin, mul_comm]
        change _ ≤ ((A.toNNReal ^ n : ℝ≥0) : ℝ) * _
        push_cast
        gcongr
        · exact (hA x hx).trans (Real.le_coe_toNNReal A)
        · exact le_rfl
    _ ≤ A' • ((C : ℝ≥0∞) ^ (1 / p).toReal • eLpNorm w p σ) := by
        rw [← eLpNorm_map_measure hw1 hm]
        gcongr
        exact (eLpNorm_mono_measure w hC1).trans (eLpNorm_smul_measure_le _ w p σ)
    _ = _ := by
        rw [ENNReal.smul_def, smul_eq_mul, smul_eq_mul, ← mul_assoc, ENNReal.coe_mul,
          ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg]

end pullback

section mean

variable {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [SFinite ν]
  {p : ℝ≥0∞}

/-- **The `L^p` norm of a mean** is at most the `L^p` norm on the product. -/
theorem eLpNorm_integral_prod_le (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f : X × Y → G}
    (hf : AEStronglyMeasurable f (μ.prod ν)) :
    eLpNorm (fun y => ∫ x, f (x, y) ∂μ) p ν ≤ eLpNorm f p (μ.prod ν) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hm : AEStronglyMeasurable (fun y => ∫ x, f (x, y) ∂μ) ν := hf.prod_swap.integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hf,
    lintegral_prod_symm _ (hf.eNorm.pow_const _)]
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
  filter_upwards [hf.prod_swap.prodMk_left] with y hy
  have hy : AEStronglyMeasurable (fun x => f (x, y)) μ := hy
  calc ‖∫ x, f (x, y) ∂μ‖ₑ ^ p.toReal ≤ (eLpNorm (fun x => f (x, y)) p μ) ^ p.toReal := by
        gcongr
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        rw [← eLpNorm_one_eq_lintegral_eNorm hy]
        exact eLpNorm_le_eLpNorm_of_exponent_le hp
    _ = _ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hy, ← ENNReal.rpow_mul,
          one_div_mul_cancel hr.ne', ENNReal.rpow_one]

omit [NormedSpace ℝ G] in
/-- If all slices of a function on the product have an `L^p` norm of at most `C`, then the function
does. -/
theorem eLpNorm_prod_le_of_forall_slice (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f : X × Y → G} {C : ℝ≥0∞}
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (h : ∀ᵐ x ∂μ, eLpNorm (fun y => f (x, y)) p ν ≤ C) : eLpNorm f p (μ.prod ν) ≤ C := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hf, lintegral_prod _ (hf.eNorm.pow_const _),
    one_div, ENNReal.rpow_inv_le_iff hr]
  calc ∫⁻ x, ∫⁻ y, ‖f (x, y)‖ₑ ^ p.toReal ∂ν ∂μ ≤ ∫⁻ _, C ^ p.toReal ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [h, hf.prodMk_left] with x hx hm
        rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hm, one_div,
          ENNReal.rpow_inv_le_iff hr] at hx
    _ = C ^ p.toReal := by simp

end mean

section fibre

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}

/-- **The integral of a form over `t ∈ [0, 1]` is bounded in `L^p`**, with a constant that does not
depend on the form. -/
theorem exists_eLpNorm_fibreIntegral_le (hp : 1 ≤ p) (hp' : p ≠ ⊤) (n : ℕ) (μ : Measure E)
    [SFinite μ] : ∃ C : ℝ≥0, ∀ (β : ℝ × E → (ℝ × E) [⋀^Fin (n + 1)]→L[ℝ] F) (B : Set E),
      AEStronglyMeasurable β ((volume.prod μ).restrict (Icc 0 1 ×ˢ B)) →
        AEStronglyMeasurable (fibreIntegral β) (μ.restrict B) ∧
          eLpNorm (fibreIntegral β) p (μ.restrict B) ≤
            C * eLpNorm β p ((volume.prod μ).restrict (Icc 0 1 ×ˢ B)) := by
  refine ⟨‖fibreCLM E F n‖₊, fun β B hβ => ?_⟩
  rw [← Measure.prod_restrict] at hβ ⊢
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) := ⟨by simp⟩
  have h1 : AEStronglyMeasurable (fun q => fibreCLM E F n (β q))
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod (μ.restrict B)) :=
    (fibreCLM E F n).continuous.comp_aestronglyMeasurable hβ
  refine ⟨h1.prod_swap.integral_prod_right', (eLpNorm_integral_prod_le hp hp' h1).trans ?_⟩
  rw [← smul_eq_mul, ← ENNReal.smul_def]
  exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul h1
    (.of_forall fun q => (fibreCLM E F n).le_opNNNorm _) p

/-- The integral over `t ∈ [0, 1]` of the difference of two integrable forms, almost everywhere. -/
theorem fibreIntegral_sub_ae {n : ℕ} {μ : Measure E} [SFinite μ]
    {β γ : ℝ × E → (ℝ × E) [⋀^Fin (n + 1)]→L[ℝ] F} {B : Set E}
    (hβ : Integrable β ((volume.prod μ).restrict (Icc 0 1 ×ˢ B)))
    (hγ : Integrable γ ((volume.prod μ).restrict (Icc 0 1 ×ˢ B))) :
    fibreIntegral (β - γ) =ᵐ[μ.restrict B] fibreIntegral β - fibreIntegral γ := by
  rw [← Measure.prod_restrict] at hβ hγ
  filter_upwards [((fibreCLM E F n).integrable_comp hβ).prod_left_ae,
    ((fibreCLM E F n).integrable_comp hγ).prod_left_ae] with y h1 h2
  refine Eq.trans ?_ (integral_sub h1 h2)
  exact integral_congr_ae (.of_forall fun t => map_sub (fibreCLM E F n) _ _)

end fibre

/-- The `L^p` norm on a union of two sets. -/
theorem eLpNorm_restrict_union_le {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    {ρ : Measure X} {f : X → G} {S S' : Set X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : AEStronglyMeasurable f (ρ.restrict S)) (h' : AEStronglyMeasurable f (ρ.restrict S')) :
    eLpNorm f p (ρ.restrict (S ∪ S')) ≤
      eLpNorm f p (ρ.restrict S) + eLpNorm f p (ρ.restrict S') := by
  refine (eLpNorm_mono_measure f (Measure.restrict_union_le S S')).trans ?_
  have h1 := h.add_measure h'
  obtain rfl | hp' := eq_or_ne p ⊤
  · rw [eLpNorm_exponent_top h, eLpNorm_exponent_top h', eLpNorm_exponent_top h1,
      eLpNormEssSup_add_measure]
    exact max_le_add_of_nonneg zero_le zero_le
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hr : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono hp' hp
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' h,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' h',
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' h1, lintegral_add_measure]
    exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity)
      ((div_le_one (zero_lt_one.trans_le hr)).2 hr)
