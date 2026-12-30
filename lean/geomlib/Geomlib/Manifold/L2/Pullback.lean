/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.ExtDeriv
import Geomlib.Manifold.Riemannian.Volume

/-!
# Isometries and the spaces `L^p` of forms

Let `f : M → N` be a diffeomorphism of Riemannian manifolds that preserves the metric. The pullback
of forms preserves the pointwise norm. So it is an isometry from `L^p(N, ν)` onto `L^p(M, μ)`, if
`f` maps the measure `μ` to `ν`. This is true for the Riemannian volumes. The isometry commutes with
the exterior derivative.

## Main statements

* `mpullbackForm_comp`: the pullback under a composition.
* `AEStronglyMeasurableForm.mpullbackForm`: pullbacks under diffeomorphisms are measurable.
* `formNorm_mpullbackForm`, `formInner_mpullbackForm`: isometries preserve norm and inner product.
* `LpForm.pullback`: the isometry of the spaces `L^p`; `LpForm.pullbackVolume` for the volumes.
* `LpForm.mem_graph_extDeriv_pullback_iff`: it commutes with the exterior derivative.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-! ### Pullback under compositions -/

/-- **The pullback under a composition**: `(g ∘ f)^* = f^* g^*`. -/
theorem mpullbackForm_comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H'' P] {g : N → P} {f : M → N}
    (hg : MDifferentiable J K g) (hf : MDifferentiable I J f)
    (ω : ∀ x : P, TangentSpace K x [⋀^Fin n]→L[ℝ] F) :
    mpullbackForm I K (g ∘ f) ω = mpullbackForm I J f (mpullbackForm J K g ω) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  change ω (g (f x)) (fun i => mfderiv I K (g ∘ f) x (v i)) =
    ω (g (f x)) fun i => mfderiv J K g (f x) (mfderiv I J f x (v i))
  rw [mfderiv_comp x (hg (f x)) (hf x)]
  rfl

theorem mpullbackForm_symm_apply (f : M ≃ₘ^∞⟮I, J⟯ N)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) :
    mpullbackForm I J f (mpullbackForm J I f.symm ω) = ω := by
  rw [← mpullbackForm_comp (f.symm.mdifferentiable (by simp)) (f.mdifferentiable (by simp)),
    show f.symm ∘ f = id from funext f.symm_apply_apply, mpullbackForm_id]

theorem mpullbackForm_apply_symm (f : M ≃ₘ^∞⟮I, J⟯ N)
    (ω : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F) :
    mpullbackForm J I f.symm (mpullbackForm I J f ω) = ω := by
  rw [← mpullbackForm_comp (f.mdifferentiable (by simp)) (f.symm.mdifferentiable (by simp)),
    show f ∘ f.symm = id from funext f.apply_symm_apply, mpullbackForm_id]

/-! ### Measurability -/

section measurable

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]

/-- If a diffeomorphism maps the measure `μ` to `ν`, its inverse maps `ν` to `μ`. -/
theorem Diffeomorph.map_symm_eq {f : M ≃ₘ^∞⟮I, J⟯ N} {μ : Measure M} {ν : Measure N}
    (hν : μ.map f = ν) : ν.map f.symm = μ := by
  rw [← hν, Measure.map_map f.symm.continuous.measurable f.continuous.measurable,
    show f.symm ∘ f = id from funext f.symm_apply_apply, Measure.map_id]

variable [FiniteDimensional ℝ E] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [SecondCountableTopology N]

/-- **The pullback of a measurable form** under a diffeomorphism is measurable. -/
theorem AEStronglyMeasurableForm.mpullbackForm {ω : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F}
    {μ : Measure M} (f : M ≃ₘ^∞⟮I, J⟯ N) (h : AEStronglyMeasurableForm J ω (μ.map f)) :
    AEStronglyMeasurableForm I (mpullbackForm I J f ω) μ := by
  obtain ⟨t, ht, hcov⟩ := exists_countable_cover_interiorChartAt J (M := N)
  have := ht.to_subtype
  let L : N → E' ≃L[ℝ] E := fun x => (f.mfderivToContinuousLinearEquiv (by simp) (f.symm x)).symm
  refine AEStronglyMeasurableForm.of_charts (ι := t)
    (g := fun x => (interiorChartAt J (x : N)).compDiffeomorphL f (L x))
    (fun x => (isSmoothChart_interiorChartAt _).compDiffeomorphL f _)
    (Eventually.of_forall fun x => ?_) fun x => ?_
  · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (hcov.ge (mem_univ (f x)))
    exact ⟨⟨i, hi⟩, mem_source_compDiffeomorphL.2 hx⟩
  have hg := isSmoothChart_interiorChartAt (I := J) (x : N)
  set g := interiorChartAt J (x : N)
  have he := hg.compDiffeomorphL f (L x)
  set e := g.compDiffeomorphL f (L x)
  have h1 : AEStronglyMeasurable (fun z => formInChart J g ω (g (f z))) (μ.restrict e.source) := by
    have h2 := h g hg
    rw [Measure.restrict_map f.continuous.measurable g.open_source.measurableSet] at h2
    have h3 : f ⁻¹' g.source = e.source :=
      Set.ext fun z => (mem_source_compDiffeomorphL (g := g) (f := f) (L := L x)).symm
    rw [h3] at h2
    exact h2.comp_measurable f.continuous.measurable
  let A : E →L[ℝ] E' := (L x).symm
  refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM A).continuous
    |>.comp_aestronglyMeasurable h1).congr ?_
  filter_upwards [ae_restrict_mem e.open_source.measurableSet] with z hz
  have hy := e.map_source hz
  have h4 : (g ∘ f ∘ e.symm) (e z) = g (f z) := by simp [e.left_inv hz]
  have h5 : fderiv ℝ (g ∘ f ∘ e.symm) (e z) = A := by
    have h6 : g ∘ f ∘ e.symm =ᶠ[𝓝 (e z)] (L x).symm := by
      filter_upwards [e.open_target.mem_nhds hy] with y hy using comp_compDiffeomorphL_symm hy
    rw [h6.fderiv_eq]
    exact (L x).symm.fderiv
  rw [formInChart_mpullbackForm he hg ω hy (f.mdifferentiable (by simp) _)
    (by rw [e.left_inv hz]; exact mem_source_compDiffeomorphL.1 hz)]
  rw [formPullback, h4, h5]
  rfl

end measurable

/-! ### Isometries -/

section isometry

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [RiemannianBundle (fun x : N => TangentSpace J x)]

/-- The derivative of a diffeomorphism that preserves the metric, as an isometry of the tangent
spaces. -/
noncomputable def Diffeomorph.mfderivIsometry (f : M ≃ₘ^∞⟮I, J⟯ N)
    (hf : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ = ‖v‖) (x : M) :
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace J (f x) :=
  ⟨(f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv, hf x⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {f : M ≃ₘ^∞⟮I, J⟯ N}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The inverse of a diffeomorphism that preserves the metric preserves the metric. -/
theorem norm_mfderiv_symm (hf : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ = ‖v‖) (y : N)
    (w : TangentSpace J y) : ‖mfderiv J I f.symm y w‖ = ‖w‖ := by
  obtain ⟨x, rfl⟩ := f.surjective y
  obtain ⟨v, rfl⟩ := (f.mfderivIsometry hf x).surjective w
  have h1 : ∀ g : M → M, g = id → ‖mfderiv I I g x v‖ = ‖v‖ := by
    rintro _ rfl
    rw [mfderiv_id]
    rfl
  have h2 := h1 (f.symm ∘ f) (funext f.symm_apply_apply)
  rw [mfderiv_comp x (f.symm.mdifferentiable (by simp) (f x)) (f.mdifferentiable (by simp) x)] at h2
  exact h2.trans ((f.mfderivIsometry hf x).norm_map v).symm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  {ω η : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F}

/-- **A diffeomorphism that preserves the metric preserves the norm of forms.** -/
theorem formNorm_mpullbackForm
    (hf : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ = ‖v‖) (x : M) :
    formNorm (mpullbackForm I J f ω x) = formNorm (ω (f x)) :=
  formNorm_comp_linearIsometryEquiv ℝ (f.mfderivIsometry hf x) (ω (f x))

/-- **A diffeomorphism that preserves the metric preserves the inner product of forms.** -/
theorem formInner_mpullbackForm {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    (hf : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ = ‖v‖) (x : M) :
    formInner 𝕜 (mpullbackForm I J f ω x) (mpullbackForm I J f η x) =
      formInner 𝕜 (ω (f x)) (η (f x)) :=
  formInner_comp_linearIsometryEquiv (f.mfderivIsometry hf x) (ω (f x)) (η (f x))

variable [IsManifold I ∞ M] [IsManifold J ∞ N] [BoundarylessManifold I M]
  [BoundarylessManifold J N] [SecondCountableTopology M]
  [SecondCountableTopology N] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E' (fun x : N => TangentSpace J x)]
  {p : ℝ≥0∞} {μ : Measure M} {ν : Measure N}

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E' (fun x : N => TangentSpace J x)] in
/-- The pullback of a form in `L^p` under an isometry. -/
theorem MemLpForm.mpullbackForm (h : MemLpForm J ω p ν)
    (hf : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ = ‖v‖) (hν : μ.map f = ν) :
    MemLpForm I (_root_.mpullbackForm I J f ω) p μ := by
  subst hν
  refine ⟨h.aestronglyMeasurable.mpullbackForm f, ?_⟩
  simp only [formNorm_mpullbackForm hf]
  exact (memLp_map_measure_iff h.memLp_formNorm.aestronglyMeasurable
    f.continuous.measurable.aemeasurable).1 h.memLp_formNorm

variable [Fact (1 ≤ p)] (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- **The pullback of forms in `L^p`** under a diffeomorphism `f` that preserves the metric and maps
the measure `μ` to `ν`: an isometry. -/
noncomputable def LpForm.pullback (f : M ≃ₘ^∞⟮I, J⟯ N)
    (hf : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ = ‖v‖) (hν : μ.map f = ν) :
    LpForm J F n p ν ≃ₗᵢ[𝕜] LpForm I F n p μ :=
  have hm : MeasurePreserving f μ ν := ⟨f.continuous.measurable, hν⟩
  have hq := hm.quasiMeasurePreserving
  LinearIsometryEquiv.ofSurjective
    { toFun := fun u => (u.memLpForm.mpullbackForm hf hν).toLp
      map_add' := fun u v => by
        refine (toLp_eq_iff _).2 ?_
        filter_upwards [coeFn_add (u.memLpForm.mpullbackForm hf hν).toLp
            (v.memLpForm.mpullbackForm hf hν).toLp, coeFn_toLp (u.memLpForm.mpullbackForm hf hν),
          coeFn_toLp (v.memLpForm.mpullbackForm hf hν),
          hq.ae (coeFn_add u v)] with x h1 h2 h3 h4
        rw [h1, h2, h3, mpullbackForm, h4]
        rfl
      map_smul' := fun c u => by
        refine (toLp_eq_iff _).2 ?_
        filter_upwards [coeFn_smul c (u.memLpForm.mpullbackForm hf hν).toLp,
          coeFn_toLp (u.memLpForm.mpullbackForm hf hν),
          hq.ae (coeFn_smul c u)] with x h1 h2 h3
        rw [RingHom.id_apply, h1, h2, mpullbackForm, h3]
        rfl
      norm_map' := fun u => by
        refine (norm_toLp _).trans ?_
        simp only [formNorm_mpullbackForm hf]
        rw [norm_def]
        exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
          (g := fun y => formNorm (u y)) u.memLpForm.memLp_formNorm.aestronglyMeasurable hm) }
    fun w => by
      refine ⟨(w.memLpForm.mpullbackForm (norm_mfderiv_symm hf) (Diffeomorph.map_symm_eq hν)).toLp,
        (toLp_eq_iff _).2 ?_⟩
      filter_upwards [hq.ae (coeFn_toLp (w.memLpForm.mpullbackForm (norm_mfderiv_symm hf)
        (Diffeomorph.map_symm_eq hν)))] with x hx
      rw [mpullbackForm, hx]
      exact congrFun (mpullbackForm_symm_apply f w) x

theorem LpForm.coeFn_pullback
    (hf : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ = ‖v‖) (hν : μ.map f = ν)
    (u : LpForm J F n p ν) : ∀ᵐ x ∂μ, pullback 𝕜 f hf hν u x = mpullbackForm I J f u x :=
  coeFn_toLp _

theorem LpForm.pullback_toLp
    (hf : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ = ‖v‖) (hν : μ.map f = ν)
    (h : MemLpForm J ω p ν) :
    pullback 𝕜 f hf hν h.toLp = (h.mpullbackForm hf hν).toLp := by
  refine (toLp_eq_iff _).2 ?_
  filter_upwards [(MeasurePreserving.mk f.continuous.measurable hν).quasiMeasurePreserving.ae
    (coeFn_toLp h), coeFn_toLp (h.mpullbackForm hf hν)] with x h1 h2
  rw [h2, mpullbackForm, h1]
  rfl

/-- The inverse isometry is the pullback under the inverse diffeomorphism. -/
theorem LpForm.pullback_symm
    (hf : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ = ‖v‖) (hν : μ.map f = ν)
    (u : LpForm I F n p μ) : (pullback 𝕜 f hf hν).symm u =
      pullback 𝕜 f.symm (norm_mfderiv_symm hf) (Diffeomorph.map_symm_eq hν) u := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  conv_rhs => rw [← toLp_coeFn u, pullback_toLp, pullback_toLp]
  refine ((toLp_eq_iff _).2 (Eventually.of_forall fun x => ?_)).symm
  exact congrFun (mpullbackForm_symm_apply f u) x

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

/-- **The pullback of forms in `L^p` under an isometry**, for the Riemannian volumes. -/
noncomputable def LpForm.pullbackVolume (f : M ≃ₘ^∞⟮I, J⟯ N)
    (hf : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ = ‖v‖) :
    LpForm J F n p (riemannianVolume J N) ≃ₗᵢ[𝕜] LpForm I F n p (riemannianVolume I M) :=
  pullback 𝕜 f hf (map_riemannianVolume f hf)

/-- **The pullback under an isometry commutes with the exterior derivative.** -/
theorem LpForm.mem_graph_extDeriv_pullback_iff [CompleteSpace F] {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {O : Set N} (hμ : IsLocallyHaarOn I (f ⁻¹' O) μ)
    (hν' : IsLocallyHaarOn J O ν)
    (hf : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ = ‖v‖) (hν : μ.map f = ν)
    {u : LpForm J F n p ν} {v : LpForm J F (n + 1) p ν} :
    (pullback 𝕜 f hf hν u, pullback 𝕜 f hf hν v) ∈ (extDeriv I F n p μ (f ⁻¹' O) 𝕜).graph ↔
      (u, v) ∈ (extDeriv J F n p ν O 𝕜).graph := by
  rw [mem_graph_extDeriv_iff hμ, mem_graph_extDeriv_iff hν']
  constructor
  · intro h
    have h1 := (h.congr_ae hμ subset_rfl ((coeFn_pullback 𝕜 hf hν u).mono fun x hx _ => hx)
      ((coeFn_pullback 𝕜 hf hν v).mono fun x hx _ => hx)).pullback_diffeomorph f.symm
    have h2 : f.symm ⁻¹' (f ⁻¹' O) = O := by
      rw [← preimage_comp, show f ∘ f.symm = id from funext f.apply_symm_apply, preimage_id]
    rwa [mpullbackForm_apply_symm, mpullbackForm_apply_symm, h2] at h1
  · intro h
    exact (h.pullback_diffeomorph f).congr_ae hμ subset_rfl
      ((coeFn_pullback 𝕜 hf hν u).mono fun x hx _ => hx.symm)
      ((coeFn_pullback 𝕜 hf hν v).mono fun x hx _ => hx.symm)

end isometry
