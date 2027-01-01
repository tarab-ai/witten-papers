/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.DivergenceLipschitz
import Geomlib.Manifold.LipschitzApprox
import Geomlib.Manifold.Riemannian.Divergence
import Geomlib.Manifold.Riemannian.HausdorffVolume
import Geomlib.Manifold.Riemannian.SecondCountable

/-!
# The divergence theorem and Green's formula

For a vector field `X` of class `C^1` on a Riemannian manifold and a locally Lipschitz function `φ`
with compact support, `∫ dφ(X) = -∫ φ div X`. With `X = grad f` this is Green's formula
`∫ φ Δf = -∫ ⟪grad φ, grad f⟫`. The manifold need not be compact or complete.

## Main statements

* `integral_mvfderiv_apply_eq_neg_integral_mul_divAt`: the divergence theorem.
* `integral_mul_laplaceAt_riemannianVolume`: Green's formula for the Riemannian volume.
* `integral_mul_laplaceAt`: Green's formula for the volume that is defined by the distance.
* `integral_laplaceAt`: `∫ Δf = 0` on a compact manifold.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section divergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]
  {e : OpenPartialHomeomorph M E} {φ : M → ℝ} {X : ∀ x : M, TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [IsContMDiffRiemannianBundle I 1 E fun x : M => TangentSpace I x] in
private theorem mvfderiv_eq_zero_of_notMem_tsupport {x : M} (hx : x ∉ tsupport φ) :
    mvfderiv I φ x = 0 := by
  rw [mvfderiv, (notMem_tsupport_iff_eventuallyEq.1 hx).mfderiv_eq]
  exact mvfderiv_const (0 : ℝ)

/-- The divergence theorem for a function with support in one chart, with the integrability of both
sides. -/
private theorem divergence_of_chart (he : IsSmoothChart I e) (hφ : MLocallyLipschitzOn I univ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ e.source)
    (hX : ContMDiff I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I M))) :
    Integrable (fun x => mvfderiv I φ x (X x)) (riemannianVolume I M) ∧
      Integrable (fun x => φ x * divAt I X x) (riemannianVolume I M) ∧
      ∫ x, mvfderiv I φ x (X x) ∂riemannianVolume I M =
        -∫ x, φ x * divAt I X x ∂riemannianVolume I M := by
  have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
  -- the function and the vector field in the chart
  set u : E → ℝ := e.target.indicator (φ ∘ e.symm) with hu
  have hut : ∀ y ∈ e.target, u =ᶠ[𝓝 y] φ ∘ e.symm := fun y hy => by
    filter_upwards [e.open_target.mem_nhds hy] with z hz using indicator_of_mem hz _
  have husub := e.tsupport_indicator_comp_symm_subset hc hs
  have huc : HasCompactSupport u := (hc.isCompact.image_of_continuousOn
    (e.continuousOn.mono hs)).of_isClosed_subset (isClosed_tsupport _) husub
  have hus : tsupport u ⊆ e.target := husub.trans (by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hs hx))
  obtain ⟨C, hC⟩ : ∃ C, LipschitzWith C u := by
    refine exists_lipschitzWith_of_tsupport_subset e.open_target ?_ huc hus
    have h1 := hφ e he
    rw [chartSet_univ] at h1
    intro y hy
    obtain ⟨K, t, ht, hK⟩ := h1 hy
    refine ⟨K, t ∩ e.target, inter_mem ht self_mem_nhdsWithin, fun p hp q hq => ?_⟩
    rw [hu, indicator_of_mem hp.2, indicator_of_mem hq.2]
    exact hK hp.1 hq.1
  set η : E → E := fun y => chartDensity I e y • fieldInChart I e X y with hη
  have hηc : ContDiffOn ℝ 1 η e.target :=
    ((isContDiffMetric_of_isContMDiffRiemannianBundle (by simp)).contDiffOn_chartDensity he).smul
      (hX.contDiffOn_fieldInChart he (by simp))
  have e1 : ∀ y ∈ e.target, chartDensity I e y • mvfderiv I φ (e.symm y) (X (e.symm y)) =
      fderiv ℝ u y (η y) := fun y hy => by
    rw [(hut y hy).fderiv_eq, hη, map_smul, fderiv_comp_chart_symm he φ hy,
      ContinuousLinearMap.comp_apply, he.chartDerivSymm_fieldInChart X hy]
  have e2 : ∀ y ∈ e.target, chartDensity I e y • (φ (e.symm y) * divAt I X (e.symm y)) =
      u y * LinearMap.trace ℝ E (fderiv ℝ η y).toLinearMap := fun y hy => by
    rw [hη, he.trace_fderiv_smul_fieldInChart hy hX, (hut y hy).self_of_nhds, smul_eq_mul,
      Function.comp_apply]
    ring
  -- both sides vanish outside of the chart
  have z1 : ∀ x ∉ e.source, mvfderiv I φ x (X x) = 0 := fun x hx => by
    rw [mvfderiv_eq_zero_of_notMem_tsupport fun h => hx (hs h)]
    rfl
  have z2 : ∀ x ∉ e.source, φ x * divAt I X x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), zero_mul]
  have hm : MeasurableSet e.target := e.open_target.measurableSet
  refine ⟨?_, ?_, ?_⟩
  · refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1
      ((integrableOn_riemannianVolume_iff he _).2 ((integrableOn_congr_fun e1 hm).2
        (hC.integrableOn_fderiv_apply _ huc e.open_target hus hηc.continuousOn)))
    exact by_contra fun h => hx (z1 x h)
  · refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1
      ((integrableOn_riemannianVolume_iff he _).2 ((integrableOn_congr_fun e2 hm).2 ?_))
    · exact by_contra fun h => hx (z2 x h)
    · have h1 : ContinuousOn (fun y => u y * LinearMap.trace ℝ E (fderiv ℝ η y).toLinearMap)
          e.target := by
        refine hC.continuous.continuousOn.mul ?_
        have h2 : Continuous fun L : E →L[ℝ] E => LinearMap.trace ℝ E L.toLinearMap :=
          ((LinearMap.trace ℝ E).comp
            (ContinuousLinearMap.coeLM ℝ : (E →L[ℝ] E) →ₗ[ℝ] _)).continuous_of_finiteDimensional
        exact h2.comp_continuousOn (hηc.continuousOn_fderiv_of_isOpen e.open_target le_rfl)
      refine ((h1.mono hus).integrableOn_compact huc.isCompact).of_forall_sdiff_eq_zero hm
        fun y hy => ?_
      rw [image_eq_zero_of_notMem_tsupport hy.2, zero_mul]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z1,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero z2, setIntegral_riemannianVolume he,
      setIntegral_riemannianVolume he, setIntegral_congr_fun hm e1, setIntegral_congr_fun hm e2]
    exact hC.integral_fderiv_apply_eq _ huc e.open_target hus hηc

variable [T2Space M]

/-- The divergence theorem, with the integrability of both sides. -/
private theorem divergence_aux (hφ : MLocallyLipschitzOn I univ φ) (hc : HasCompactSupport φ)
    (hX : ContMDiff I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I M))) :
    Integrable (fun x => mvfderiv I φ x (X x)) (riemannianVolume I M) ∧
      Integrable (fun x => φ x * divAt I X x) (riemannianVolume I M) ∧
      ∫ x, mvfderiv I φ x (X x) ∂riemannianVolume I M =
        -∫ x, φ x * divAt I X x ∂riemannianVolume I M := by
  have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨t, ψ, h1, h2, h3, -, -, h4⟩ :=
    hc.isCompact.exists_smooth_partition (I := I) isOpen_univ (subset_univ _)
  have h5 : ∀ i, MLocallyLipschitzOn I univ fun x => ψ i x * φ x := fun i =>
    (MLocallyLipschitzOn.of_contMDiffOn isOpen_univ
      ((h1 i).of_le (by simp)).contMDiffOn).mul hφ
  have key := fun i : t => divergence_of_chart (isSmoothChart_interiorChartAt (I := I) (i : M))
    (h5 i) (h2 i).mul_right (tsupport_mul_subset_left.trans ((h3 i).trans inter_subset_left)) hX
  have hsum : ∀ x, ∑ i, ψ i x * φ x = φ x := fun x => by
    by_cases hx : x ∈ tsupport φ
    · rw [← Finset.sum_mul, h4.self_of_nhdsSet x hx, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have e1 : ∀ᵐ x ∂riemannianVolume I M, ∑ i, mvfderiv I (fun x => ψ i x * φ x) x (X x) =
      mvfderiv I φ x (X x) := by
    filter_upwards [isLocallyHaarOn_riemannianVolume.ae_mdifferentiableAt isOpen_univ hφ]
      with x hx
    have h6 := (mvfderiv_finsetSum (I := I) Finset.univ (f := fun i x => ψ i x * φ x)
      fun i _ => ((h1 i).mdifferentiable (by simp) x).mul (hx (mem_univ x))).2
    rw [show (fun x => ∑ i, ψ i x * φ x) = φ from funext hsum] at h6
    rw [h6, _root_.sum_apply]
  have e2 : ∀ x, ∑ i, ψ i x * φ x * divAt I X x = φ x * divAt I X x := fun x => by
    rw [← Finset.sum_mul, hsum]
  refine ⟨(integrable_finsetSum _ fun i _ => (key i).1).congr e1,
    (integrable_finsetSum _ fun i _ => (key i).2.1).congr (Eventually.of_forall e2), ?_⟩
  rw [← integral_congr_ae e1, ← integral_congr_ae (Eventually.of_forall e2),
    integral_finsetSum _ fun i _ => (key i).1, integral_finsetSum _ fun i _ => (key i).2.1,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (key i).2.2

/-- The derivative of a locally Lipschitz function with compact support, applied to a vector field
of class `C^1`, is integrable. -/
theorem integrable_mvfderiv_apply (hφ : MLocallyLipschitzOn I univ φ) (hc : HasCompactSupport φ)
    (hX : ContMDiff I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I M))) :
    Integrable (fun x => mvfderiv I φ x (X x)) (riemannianVolume I M) :=
  (divergence_aux hφ hc hX).1

theorem integrable_mul_divAt (hφ : MLocallyLipschitzOn I univ φ) (hc : HasCompactSupport φ)
    (hX : ContMDiff I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I M))) :
    Integrable (fun x => φ x * divAt I X x) (riemannianVolume I M) :=
  (divergence_aux hφ hc hX).2.1

/-- **The divergence theorem**: `∫ dφ(X) = -∫ φ div X` for a locally Lipschitz function `φ` with
compact support and a vector field `X` of class `C^1`. -/
theorem integral_mvfderiv_apply_eq_neg_integral_mul_divAt (hφ : MLocallyLipschitzOn I univ φ)
    (hc : HasCompactSupport φ)
    (hX : ContMDiff I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I M))) :
    ∫ x, mvfderiv I φ x (X x) ∂riemannianVolume I M =
      -∫ x, φ x * divAt I X x ∂riemannianVolume I M :=
  (divergence_aux hφ hc hX).2.2

variable {f : M → ℝ}

/-- **Green's formula** for a smooth function `f` and a locally Lipschitz function `φ` with compact
support, with the Riemannian volume. -/
theorem integral_mul_laplaceAt_riemannianVolume (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hφ : MLocallyLipschitzOn I univ φ) (hc : HasCompactSupport φ) :
    ∫ x, φ x * laplaceAt I f x ∂riemannianVolume I M =
      -∫ x, mvfderiv I φ x (gradAt I f x) ∂riemannianVolume I M := by
  rw [integral_mvfderiv_apply_eq_neg_integral_mul_divAt hφ hc
    ((isContDiffMetric_of_isContMDiffRiemannianBundle (by simp)).contMDiff_gradAt hf (by simp)),
    neg_neg]
  rfl

/-- The product of a locally Lipschitz function with compact support and a Laplacian is
integrable. -/
theorem integrable_mul_laplaceAt_riemannianVolume (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hφ : MLocallyLipschitzOn I univ φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => φ x * laplaceAt I f x) (riemannianVolume I M) :=
  integrable_mul_divAt hφ hc
    ((isContDiffMetric_of_isContMDiffRiemannianBundle (by simp)).contMDiff_gradAt hf (by simp))

end divergence

/-! ### The volume that is defined by the distance -/

section volume

open MetricMeasure

variable {n : ℕ} {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n)) fun x : M => TangentSpace (𝓡 n) x]
  [IsRiemannianManifold (𝓡 n) M] {f φ : M → ℝ}

/-- **Green's formula** for a smooth `f` and a Lipschitz function `φ` with compact support. -/
theorem integral_mul_laplaceAt (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hφ : ∃ K, LipschitzWith K φ)
    (hc : HasCompactSupport φ) :
    ∫ x, φ x * laplaceAt (𝓡 n) f x ∂vol n M =
      -∫ x, mvfderiv (𝓡 n) φ x (gradAt (𝓡 n) f x) ∂vol n M := by
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  obtain ⟨K, hK⟩ := hφ
  rw [vol_eq_riemannianVolume]
  exact integral_mul_laplaceAt_riemannianVolume hf
    hK.locallyLipschitz.locallyLipschitzOn.mlocallyLipschitzOn hc

theorem integrable_mul_laplaceAt (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hφ : ∃ K, LipschitzWith K φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => φ x * laplaceAt (𝓡 n) f x) (vol n M) := by
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  obtain ⟨K, hK⟩ := hφ
  rw [vol_eq_riemannianVolume]
  exact integrable_mul_laplaceAt_riemannianVolume hf
    hK.locallyLipschitz.locallyLipschitzOn.mlocallyLipschitzOn hc

/-- **The integral of a Laplacian over a compact manifold is `0`.** -/
theorem integral_laplaceAt [CompactSpace M] (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    ∫ x, laplaceAt (𝓡 n) f x ∂vol n M = 0 := by
  have h := integral_mul_laplaceAt (φ := fun _ : M => (1 : ℝ)) hf ⟨0, LipschitzWith.const 1⟩
    (HasCompactSupport.of_compactSpace _)
  have h1 : ∀ x : M, mvfderiv (𝓡 n) (fun _ : M => (1 : ℝ)) x = 0 := fun x => mvfderiv_const 1
  simpa [h1] using h

end volume
