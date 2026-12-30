/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Star.StarForm

/-!
# Change of variables, and independence of the metric

Let `f : M → N` be a diffeomorphism between two Riemannian manifolds that respects the orientations.
It need not respect the metrics. Then `∫_M ⟨f^* ω, *f^* ψ⟩ dvol = ∫_N ⟨ω, *ψ⟩ dvol` for all forms
`ω` and `ψ` of complementary degrees, and `∫_M *(f^* η) dvol = ∫_N *η dvol` for the forms `η` of the
highest degree. For `M = N` as manifolds, with two metrics, and the identity `f` this says that the
integrals do not depend on the metric. So they are the integrals of the forms of the highest degree
`± ω ∧ ψ` and `η`, which need no metric.

## Main statements

* `riemannianVolume_eq_map_withDensity`: the volume of `N` is the image of `|s| dvol`, where
  `f^* vol = s vol`.
* `integral_formInner_formStar_mpullbackForm`, `integral_formStar_mpullbackForm`: **the change of
  variables.**
* `integral_formInner_formStar_eq_of_metrics`, `integral_formStar_eq_of_metrics`: **independence of
  the metric.**
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [RiemannianBundle (fun x : N => TangentSpace J x)]
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  {o' : ∀ x : N, Orientation ℝ (TangentSpace J x) (Fin (finrank ℝ E))}
  {e : OpenPartialHomeomorph M E} {f : M ≃ₘ^∞⟮I, J⟯ N} {s : M → ℝ}

/-! ### The volume -/

/-- The square root of the determinant of the metric in a chart, for vectors `b i`, is the absolute
value of the volume form, for every choice of the orientations of the tangent spaces. -/
theorem gramDensity_metricInChart_eq_abs
    (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) (y : E)
    (b : Fin (finrank ℝ E) → E) : (metricInChart I e y).gramDensity b =
      |formInChart I e (riemannianVolumeForm o) y b| := by
  obtain ⟨c⟩ := nonempty_orthonormalBasis_fin (TangentSpace I (e.symm y)) (finrank ℝ E)
  have h1 := volForm_sq_eq_det (o (e.symm y)) c fun i => chartDerivSymm I e y (b i)
  rw [ContinuousLinearMap.gramDensity, ← Real.sqrt_sq_eq_abs]
  exact congrArg Real.sqrt h1.symm

/-- The density of the volume in a chart is the absolute value of the volume form. -/
theorem chartDensity_eq_abs
    (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) (y : E) :
    chartDensity I e y = |formInChart I e (riemannianVolumeForm o) y (finBasis ℝ E)| :=
  gramDensity_metricInChart_eq_abs o y _

omit [FiniteDimensional ℝ E] [RiemannianBundle fun x : M => TangentSpace I x]
  [RiemannianBundle fun x : N => TangentSpace J x] in
/-- In the chart `g ∘ f` of `M` and the chart `g` of `N` the pullback under `f` is the identity. -/
theorem formInChart_mpullbackForm_compDiffeomorphL {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} {g : OpenPartialHomeomorph N E} (hg : IsSmoothChart J g)
    (ω : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F) {y : E} (hy : y ∈ g.target) :
    formInChart I (g.compDiffeomorphL f (.refl ℝ E)) (mpullbackForm I J f ω) y =
      formInChart J g ω y := by
  have he := hg.compDiffeomorphL f (.refl ℝ E)
  have hy' : y ∈ (g.compDiffeomorphL f (.refl ℝ E)).target := mem_target_compDiffeomorphL.2 hy
  have h1 : g ∘ f ∘ (g.compDiffeomorphL f (.refl ℝ E)).symm =ᶠ[𝓝 y] id :=
    eventually_of_mem ((g.compDiffeomorphL f (.refl ℝ E)).open_target.mem_nhds hy')
      fun z hz => comp_compDiffeomorphL_symm hz
  rw [formInChart_mpullbackForm he hg ω hy' (f.mdifferentiable (by simp) _)
    (by simpa [compDiffeomorphL_symm_apply] using g.map_target hy), formPullback, h1.fderiv_eq,
    h1.eq_of_nhds, fderiv_id]
  rfl

/-- The densities of the volumes of `N` and `M` in corresponding charts. -/
theorem chartDensity_eq_abs_mul {g : OpenPartialHomeomorph N E} (hg : IsSmoothChart J g)
    (hs : ∀ x, mpullbackForm I J f (riemannianVolumeForm o') x = s x • riemannianVolumeForm o x)
    {y : E} (hy : y ∈ g.target) : chartDensity J g y =
      |s ((g.compDiffeomorphL f (.refl ℝ E)).symm y)| *
        chartDensity I (g.compDiffeomorphL f (.refl ℝ E)) y := by
  rw [chartDensity_eq_abs o', chartDensity_eq_abs o, ← abs_mul,
    ← formInChart_mpullbackForm_compDiffeomorphL (f := f) hg _ hy]
  congr 1
  rw [formInChart_apply, formInChart_apply, hs]
  rfl

/-- The pullback of the volume form is a multiple of the volume form. -/
theorem exists_mpullbackForm_riemannianVolumeForm_eq (f : M ≃ₘ^∞⟮I, J⟯ N)
    (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (o' : ∀ x : N, Orientation ℝ (TangentSpace J x) (Fin (finrank ℝ E))) : ∃ s : M → ℝ,
      ∀ x, mpullbackForm I J f (riemannianVolumeForm o') x = s x • riemannianVolumeForm o x := by
  refine ⟨fun x => formStar o (zero_add _) (mpullbackForm I J f (riemannianVolumeForm o')) x 0,
    fun x => ?_⟩
  ext w
  refine (eq_volForm_smul (o x) (zero_add _) _ w).trans ?_
  rw [_root_.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

/-- The multiple is positive where `f` respects the orientation. -/
theorem pos_of_map_orientation_eq
    (hs : ∀ x, mpullbackForm I J f (riemannianVolumeForm o') x = s x • riemannianVolumeForm o x)
    {x : M} (hf : Orientation.map (Fin (finrank ℝ E))
      (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (o x) = o' (f x)) :
    0 < s x := by
  let L : TangentSpace I x ≃ₗ[ℝ] TangentSpace J (f x) :=
    (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  let v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := finBasis ℝ E
  have h1 : volForm (o' (f x)) (v.map L) = s x * volForm (o x) v :=
    DFunLike.congr_fun (hs x) (⇑v)
  have h2 := volForm_orientation_pos v
  have h3 := volForm_orientation_pos (v.map L)
  rw [Basis.orientation_map] at h3
  rcases Orientation.eq_or_eq_neg v.orientation (o x) (Nat.card_fin _) with h4 | h4
  · rw [h4] at h2 h3
    rw [hf, h1] at h3
    exact pos_of_mul_pos_left h3 h2.le
  · rw [h4] at h2 h3
    have h5 : Orientation.map (Fin (finrank ℝ E)) L (-o x) = -o' (f x) := by
      rw [Orientation.map_neg, hf]
    rw [h5, volForm_neg, _root_.neg_apply, h1] at h3
    rw [volForm_neg, _root_.neg_apply] at h2
    nlinarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [MeasurableSpace N] [BorelSpace N] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [SecondCountableTopology N] [IsContinuousRiemannianBundle E (fun x : N => TangentSpace J x)]

/-- **The volume of `N` is the image of `|s| dvol`** under the diffeomorphism `f : M → N`, where
`f^* vol = s vol`. The orientations are arbitrary here. -/
theorem riemannianVolume_eq_map_withDensity
    (hs : ∀ x, mpullbackForm I J f (riemannianVolumeForm o') x = s x • riemannianVolumeForm o x) :
    riemannianVolume J N =
      ((riemannianVolume I M).withDensity fun x => ENNReal.ofReal |s x|).map f := by
  refine (eq_riemannianVolume_of_charts fun x => ⟨_, isSmoothChart_interiorChartAt x,
    mem_interiorChartAt_source x, ?_⟩).symm
  have hg := isSmoothChart_interiorChartAt (I := J) x
  set g := interiorChartAt J x
  let e := g.compDiffeomorphL f (.refl ℝ E)
  have he : IsSmoothChart I e := hg.compDiffeomorphL f (.refl ℝ E)
  ext S hS
  have hS' : MeasurableSet (S ∩ g.source) := hS.inter g.open_source.measurableSet
  have hfS : MeasurableSet (f ⁻¹' (S ∩ g.source)) := f.continuous.measurable hS'
  have hsub : f ⁻¹' (S ∩ g.source) ⊆ e.source := fun x hx => mem_source_compDiffeomorphL.2 hx.2
  have h1 : ∫⁻ x in e.source, (f ⁻¹' (S ∩ g.source)).indicator
      (fun x => ENNReal.ofReal |s x|) x ∂riemannianVolume I M =
        ∫⁻ x in f ⁻¹' (S ∩ g.source), ENNReal.ofReal |s x| ∂riemannianVolume I M := by
    rw [lintegral_indicator hfS, Measure.restrict_restrict hfS, inter_eq_left.2 hsub]
  have h2 : ∫⁻ x in g.source, S.indicator 1 x ∂riemannianVolume J N = chartVolume J g S := by
    rw [lintegral_indicator_one hS, riemannianVolume_restrict_source hg]
  rw [Measure.restrict_apply hS, Measure.map_apply f.continuous.measurable hS',
    withDensity_apply _ hfS, ← h1, ← h2, setLIntegral_riemannianVolume he,
    setLIntegral_riemannianVolume hg]
  have h3 : e.target = g.target := by
    ext y
    exact mem_target_compDiffeomorphL
  rw [h3]
  refine setLIntegral_congr_fun g.open_target.measurableSet fun y hy => ?_
  have h4 : f (e.symm y) = g.symm y := by simp [e, compDiffeomorphL_symm_apply]
  have h5 : e.symm y ∈ f ⁻¹' (S ∩ g.source) ↔ g.symm y ∈ S := by
    rw [mem_preimage, h4]
    exact and_iff_left (g.map_target hy)
  rw [chartDensity_eq_abs_mul hg hs hy, ENNReal.ofReal_mul (abs_nonneg _)]
  by_cases h6 : g.symm y ∈ S
  · rw [indicator_of_mem h6, indicator_of_mem (h5.2 h6), Pi.one_apply, mul_one, mul_comm]
  · rw [indicator_of_notMem h6, indicator_of_notMem fun h => h6 (h5.1 h), mul_zero, mul_zero]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] in
private theorem continuous_abs_factor
    (hs : ∀ x, mpullbackForm I J f (riemannianVolumeForm o') x = s x • riemannianVolumeForm o x) :
    Continuous fun x => |s x| := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hg := isSmoothChart_interiorChartAt (I := J) (f x)
  have hx := mem_interiorChartAt_source (I := J) (f x)
  set g := interiorChartAt J (f x)
  let e := g.compDiffeomorphL f (.refl ℝ E)
  have he : IsSmoothChart I e := hg.compDiffeomorphL f (.refl ℝ E)
  have hxe : x ∈ e.source := mem_source_compDiffeomorphL.2 hx
  have h1 : ContinuousAt (fun x => chartDensity J g (e x) / chartDensity I e (e x)) x := by
    have h2 : ContinuousAt (chartDensity J g) (e x) :=
      (continuousOn_chartDensity hg).continuousAt (g.open_target.mem_nhds (g.map_source hx))
    have h3 : ContinuousAt (chartDensity I e) (e x) :=
      (continuousOn_chartDensity he).continuousAt (e.open_target.mem_nhds (e.map_source hxe))
    exact (h2.comp (e.continuousAt hxe)).div (h3.comp (e.continuousAt hxe))
      (chartDensity_pos he (e.map_source hxe)).ne'
  refine h1.congr (eventually_of_mem (e.open_source.mem_nhds hxe) fun y hy => ?_)
  have h2 := chartDensity_eq_abs_mul hg hs (y := e y) (g.map_source
    (mem_source_compDiffeomorphL.1 hy))
  dsimp only
  rw [h2]
  change |s (e.symm (e y))| * chartDensity I e (e y) / chartDensity I e (e y) = |s y|
  rw [e.left_inv hy, mul_div_cancel_right₀ _ (chartDensity_pos he (e.map_source hy)).ne']

/-- **The change of variables** for functions: `∫_N G dvol = ∫_M |s| (G ∘ f) dvol`, where
`f^* vol = s vol`. -/
theorem integral_riemannianVolume_eq_integral_smul {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G]
    (hs : ∀ x, mpullbackForm I J f (riemannianVolumeForm o') x = s x • riemannianVolumeForm o x)
    (u : N → G) : ∫ y, u y ∂riemannianVolume J N =
      ∫ x, |s x| • u (f x) ∂riemannianVolume I M := by
  rw [riemannianVolume_eq_map_withDensity hs]
  refine (f.toHomeomorph.measurableEmbedding.integral_map _).trans ?_
  have hm : Measurable fun x => ENNReal.ofReal |s x| :=
    ENNReal.measurable_ofReal.comp (continuous_abs_factor hs).measurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

/-! ### Integrals of forms -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- **The change of variables for the pairing of two forms** under a diffeomorphism `f` that
respects the orientation where `ψ ≠ 0`: `∫_M ⟨f^* ω, *f^* ψ⟩ dvol = ∫_N ⟨ω, *ψ⟩ dvol`. The metrics
of `M` and `N` are arbitrary. Nothing is assumed on the forms. -/
theorem integral_formInner_formStar_mpullbackForm (h : k + l = finrank ℝ E)
    (ω : ∀ x : N, TangentSpace J x [⋀^Fin k]→L[ℝ] F)
    {ψ : ∀ x : N, TangentSpace J x [⋀^Fin l]→L[ℝ] F}
    (hf : ∀ x, ψ (f x) ≠ 0 → Orientation.map (Fin (finrank ℝ E))
      (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (o x) = o' (f x)) :
    ∫ x, formInner 𝕜 (mpullbackForm I J f ω x) (formStar o h (mpullbackForm I J f ψ) x)
      ∂riemannianVolume I M = ∫ y, formInner 𝕜 (ω y) (formStar o' h ψ y) ∂riemannianVolume J N := by
  obtain ⟨s, hs⟩ := exists_mpullbackForm_riemannianVolumeForm_eq f o o'
  rw [integral_riemannianVolume_eq_integral_smul hs]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h1 := formInner_comp_hodgeStar_comp (𝕜 := 𝕜) (o := o' (f x)) (o' := o x) (hs x) k h (ω (f x))
    (ψ (f x))
  refine h1.trans ?_
  dsimp only
  by_cases h2 : ψ (f x) = 0
  · have h3 : formStar o' h ψ (f x) = 0 := (formStar_eq_zero_iff h _).2 h2
    have h4 : hodgeStar (o' (f x)) h (ψ (f x)) = 0 := h3
    rw [h3, h4, formInner_zero_right, mul_zero, smul_zero]
  · rw [abs_of_pos (pos_of_map_orientation_eq hs (hf x h2)), RCLike.real_smul_eq_coe_mul]
    rfl

/-- **The change of variables for a form `ψ` of the highest degree**: `∫_M *(f^* ψ) dvol =
∫_N *ψ dvol`, if `f` respects the orientation where `ψ ≠ 0`. -/
theorem integral_formStar_mpullbackForm (h : 0 + l = finrank ℝ E)
    {ψ : ∀ x : N, TangentSpace J x [⋀^Fin l]→L[ℝ] F}
    (hf : ∀ x, ψ (f x) ≠ 0 → Orientation.map (Fin (finrank ℝ E))
      (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (o x) = o' (f x)) :
    ∫ x, formStar o h (mpullbackForm I J f ψ) x 0 ∂riemannianVolume I M =
      ∫ y, formStar o' h ψ y 0 ∂riemannianVolume J N := by
  obtain rfl : l = finrank ℝ E := by omega
  obtain ⟨s, hs⟩ := exists_mpullbackForm_riemannianVolumeForm_eq f o o'
  rw [integral_riemannianVolume_eq_integral_smul hs]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  obtain ⟨b⟩ := nonempty_orthonormalBasis_fin (TangentSpace I x) (finrank ℝ E)
  let L : TangentSpace I x →L[ℝ] TangentSpace J (f x) := mfderiv I J f x
  have h1 : volForm (o' (f x)) (fun i => L (b i)) = s x * volForm (o x) b :=
    DFunLike.congr_fun (hs x) (⇑b)
  have h2 : ψ (f x) (fun i => L (b i)) =
      volForm (o' (f x)) (fun i => L (b i)) • formStar o' h ψ (f x) 0 :=
    eq_volForm_smul (o' (f x)) h (ψ (f x)) _
  have h3 : formStar o h (mpullbackForm I J f ψ) x 0 =
      volForm (o x) b • ψ (f x) (fun i => L (b i)) :=
    hodgeStar_top_apply (o x) h _ b 0
  have h4 := volForm_apply_sq (o x) b
  dsimp only
  rw [h3, h2, h1, smul_smul, show volForm (o x) b * (s x * volForm (o x) b) =
    s x * (volForm (o x) b * volForm (o x) b) by ring, h4, mul_one]
  by_cases h5 : ψ (f x) = 0
  · have h6 : formStar o' h ψ (f x) = 0 := (formStar_eq_zero_iff h _).2 h5
    rw [h6, _root_.zero_apply, smul_zero, smul_zero]
  · rw [abs_of_pos (pos_of_map_orientation_eq hs (hf x h5))]

/-! ### Two metrics on one manifold -/

section metrics

omit [RiemannianBundle fun x : M => TangentSpace I x]
  [IsContinuousRiemannianBundle E fun x : M => TangentSpace I x]
  [RiemannianBundle fun x : N => TangentSpace J x]
  [IsContinuousRiemannianBundle E fun x : N => TangentSpace J x]

/-- The change of variables where the metrics are not instances, so that `M = N` is possible. -/
private theorem integral_formInner_formStar_of_metrics
    {gM : RiemannianBundle fun x : M => TangentSpace I x}
    {gN : RiemannianBundle fun x : N => TangentSpace J x}
    (hM : IsContinuousRiemannianBundle E fun x : M => TangentSpace I x)
    (hN : IsContinuousRiemannianBundle E fun x : N => TangentSpace J x) (h : k + l = finrank ℝ E)
    {ω : ∀ x : N, TangentSpace J x [⋀^Fin k]→L[ℝ] F}
    {ω' : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F}
    {ψ : ∀ x : N, TangentSpace J x [⋀^Fin l]→L[ℝ] F}
    {ψ' : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F} (hω : mpullbackForm I J f ω = ω')
    (hψ : mpullbackForm I J f ψ = ψ') (hf : ∀ x, Orientation.map (Fin (finrank ℝ E))
      (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (o x) = o' (f x)) :
    ∫ x, formInner 𝕜 (ω' x) (formStar o h ψ' x) ∂riemannianVolume I M =
      ∫ y, formInner 𝕜 (ω y) (formStar o' h ψ y) ∂riemannianVolume J N := by
  subst hω hψ
  exact integral_formInner_formStar_mpullbackForm h ω fun x _ => hf x

private theorem integral_formStar_of_metrics
    {gM : RiemannianBundle fun x : M => TangentSpace I x}
    {gN : RiemannianBundle fun x : N => TangentSpace J x}
    (hM : IsContinuousRiemannianBundle E fun x : M => TangentSpace I x)
    (hN : IsContinuousRiemannianBundle E fun x : N => TangentSpace J x) (h : 0 + l = finrank ℝ E)
    {ψ : ∀ x : N, TangentSpace J x [⋀^Fin l]→L[ℝ] F}
    {ψ' : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F}
    (hψ : mpullbackForm I J f ψ = ψ') (hf : ∀ x, Orientation.map (Fin (finrank ℝ E))
      (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (o x) = o' (f x)) :
    ∫ x, formStar o h ψ' x 0 ∂riemannianVolume I M =
      ∫ y, formStar o' h ψ y 0 ∂riemannianVolume J N := by
  subst hψ
  exact integral_formStar_mpullbackForm h fun x _ => hf x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] in
private theorem map_orientation_refl
    (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) (x : M) :
    Orientation.map (Fin (finrank ℝ E)) ((Diffeomorph.refl I M ∞).mfderivToContinuousLinearEquiv
      (by simp) x).toLinearEquiv (o x) = o x := by
  have h : ((Diffeomorph.refl I M ∞).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
      LinearEquiv.refl ℝ (TangentSpace I x) :=
    LinearEquiv.ext fun v => congrArg (fun A : E →L[ℝ] E => A v) (mfderiv_id (I := I) (x := x))
  refine (congrArg (fun A => Orientation.map (Fin (finrank ℝ E)) A (o x)) h).trans ?_
  exact DFunLike.congr_fun (Orientation.map_refl (R := ℝ) (M := TangentSpace I x) _) (o x)

/-- **The pairing of two forms does not depend on the metric**: `∫ ⟨ω, *ψ⟩ dvol` is the same number
for any two continuous metrics `g` and `g'`. It is `± ∫ ω ∧ ψ`, with a conjugation on `ω`. -/
theorem integral_formInner_formStar_eq_of_metrics (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] (g g' : RiemannianMetric fun x : M => TangentSpace I x)
    (hg : letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g⟩
      IsContinuousRiemannianBundle E fun x : M => TangentSpace I x)
    (hg' : letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g'⟩
      IsContinuousRiemannianBundle E fun x : M => TangentSpace I x)
    (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (h : k + l = finrank ℝ E) (ω : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] F)
    (ψ : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F) :
    (letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g⟩
      ∫ x, formInner 𝕜 (ω x) (formStar o h ψ x) ∂riemannianVolume I M) =
    (letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g'⟩
      ∫ x, formInner 𝕜 (ω x) (formStar o h ψ x) ∂riemannianVolume I M) :=
  integral_formInner_formStar_of_metrics (f := Diffeomorph.refl I M ∞) hg hg' h
    (mpullbackForm_id ω) (mpullbackForm_id ψ) (map_orientation_refl o)

/-- **The integral of a form of the highest degree does not depend on the metric.** -/
theorem integral_formStar_eq_of_metrics (g g' : RiemannianMetric fun x : M => TangentSpace I x)
    (hg : letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g⟩
      IsContinuousRiemannianBundle E fun x : M => TangentSpace I x)
    (hg' : letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g'⟩
      IsContinuousRiemannianBundle E fun x : M => TangentSpace I x)
    (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (h : 0 + l = finrank ℝ E) (ψ : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] F) :
    (letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g⟩
      ∫ x, formStar o h ψ x 0 ∂riemannianVolume I M) =
    (letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g'⟩
      ∫ x, formStar o h ψ x 0 ∂riemannianVolume I M) :=
  integral_formStar_of_metrics (f := Diffeomorph.refl I M ∞) hg hg' h (mpullbackForm_id ψ)
    (map_orientation_refl o)

end metrics
