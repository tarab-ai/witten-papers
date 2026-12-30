/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.WedgeProd
import Geomlib.Manifold.L2.Product
import Geomlib.Manifold.Wedge

/-!
# Pullbacks and wedge products of forms on a product of manifolds

Let `η` be a form on `N` and `u` a form on `M`. This file has the forms `pr₁^* η` and `pr₂^* u` on
`N × M` and their wedge product, for measurable forms, and it computes their components.

## Main results

* `AEStronglyMeasurableForm.mpullbackForm_fst`, `AEStronglyMeasurableForm.mpullbackForm_snd`,
  `AEStronglyMeasurableForm.mwedge`: these forms are measurable.
* `formBidegree_mpullbackForm_fst`: the component of bidegree `(n, 0)` of `pr₁^* κ` is `κ`.
* `formBidegree_mwedge`: **the component of bidegree `(q, p)` of `pr₁^* η ∧ pr₂^* u` is
  `η(b) u(a)`**, with the constant 1 and without a sign.
* `ae_eq_of_formBidegree`: two measurable forms on `N × M` are equal almost everywhere, if their
  components are.
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (wedge wedgeL)
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Two measurable functions on a product are equal almost everywhere, if this is true on almost
every fibre. -/
private theorem ae_eq_prod_of_ae_ae {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Z] [TopologicalSpace.MetrizableSpace Z] {ν : Measure X} {μ : Measure Y}
    [SFinite μ] {f f' : X × Y → Z}
    (hf : AEStronglyMeasurable f (ν.prod μ)) (hf' : AEStronglyMeasurable f' (ν.prod μ))
    (h : ∀ᵐ y ∂ν, ∀ᵐ m ∂μ, f (y, m) = f' (y, m)) : f =ᵐ[ν.prod μ] f' := by
  have h1 : ∀ᵐ z ∂ν.prod μ, hf.mk f z = hf'.mk f' z := by
    refine (Measure.ae_prod_iff_ae_ae
      (hf.stronglyMeasurable_mk.measurableSet_eq_fun hf'.stronglyMeasurable_mk)).2 ?_
    filter_upwards [h, Measure.ae_ae_of_ae_prod hf.ae_eq_mk, Measure.ae_ae_of_ae_prod hf'.ae_eq_mk]
      with y h1 h2 h3
    filter_upwards [h1, h2, h3] with m h1 h2 h3
    rw [← h2, h1, h3]
  exact hf.ae_eq_mk.trans (EventuallyEq.trans h1 hf'.ae_eq_mk.symm)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n p q p' q' : ℕ}

/-! ### The components -/

theorem mpullbackForm_fst_apply (κ : ∀ y : N, TangentSpace J y [⋀^Fin n]→L[ℝ] F) (z : N × M) :
    mpullbackForm (J.prod I) J Prod.fst κ z = ContinuousAlternatingMap.compContinuousLinearMap
      (κ z.1 : E' [⋀^Fin n]→L[ℝ] F) (ContinuousLinearMap.fst ℝ E' E) := by
  rw [mpullbackForm, mfderiv_fst]
  rfl

theorem mpullbackForm_snd_apply (u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (z : N × M) :
    mpullbackForm (J.prod I) I Prod.snd u z = ContinuousAlternatingMap.compContinuousLinearMap
      (u z.2 : E [⋀^Fin n]→L[ℝ] F) (ContinuousLinearMap.snd ℝ E' E) := by
  rw [mpullbackForm, mfderiv_snd]
  rfl

/-- The expression of `pr₁^* κ` in a product of charts. -/
theorem formInChart_mpullbackForm_fst {g : OpenPartialHomeomorph N E'}
    {e : OpenPartialHomeomorph M E} (hg : IsSmoothChart J g) (he : IsSmoothChart I e)
    (κ : ∀ y : N, TangentSpace J y [⋀^Fin n]→L[ℝ] F) {z : E' × E} (hz : z ∈ (g.prod e).target) :
    formInChart (J.prod I) (g.prod e) (mpullbackForm (J.prod I) J Prod.fst κ) z =
      (formInChart J g κ z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E' E) := by
  ext v
  rw [formInChart_apply, mpullbackForm_fst_apply]
  exact congrArg (κ (g.symm z.1)) (funext fun i => congrArg Prod.fst
    (hg.chartDerivSymm_prod he hz (v i)))

/-- The expression of `pr₂^* u` in a product of charts. -/
theorem formInChart_mpullbackForm_snd {g : OpenPartialHomeomorph N E'}
    {e : OpenPartialHomeomorph M E} (hg : IsSmoothChart J g) (he : IsSmoothChart I e)
    (u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) {z : E' × E} (hz : z ∈ (g.prod e).target) :
    formInChart (J.prod I) (g.prod e) (mpullbackForm (J.prod I) I Prod.snd u) z =
      (formInChart I e u z.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E' E) := by
  ext v
  rw [formInChart_apply, mpullbackForm_snd_apply]
  exact congrArg (u (e.symm z.2)) (funext fun i => congrArg Prod.snd
    (hg.chartDerivSymm_prod he hz (v i)))

section bidegree

variable [RiemannianBundle (fun y : N => TangentSpace J y)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

theorem formBidegree_eq_prodTuple (h : q + p = n)
    (ω : ∀ z : N × M, TangentSpace (J.prod I) z [⋀^Fin n]→L[ℝ] F) (y : N) (x : M)
    (b : Fin q → TangentSpace J y) (a : Fin p → TangentSpace I x) : formBidegree h ω y x b a =
      (ω (y, x) : (E' × E) [⋀^Fin n]→L[ℝ] F) (prodTuple (E' := E') (E := E) h b a) := rfl

/-- **The component of bidegree `(n, 0)` of `pr₁^* κ`** is `κ`. -/
theorem formBidegree_mpullbackForm_fst (κ : ∀ y : N, TangentSpace J y [⋀^Fin n]→L[ℝ] F) (y : N)
    (x : M) (b : Fin n → TangentSpace J y) (a : Fin 0 → TangentSpace I x) :
    formBidegree (add_zero n) (mpullbackForm (J.prod I) J Prod.fst κ) y x b a = κ y b := by
  rw [formBidegree_eq_prodTuple, mpullbackForm_fst_apply]
  refine congrArg (κ y) (funext fun i => ?_)
  exact congrArg Prod.fst (Fin.append_left (fun i => ((b i, 0) : E' × E))
    (fun i => ((0, a i) : E' × E)) i)

/-- The other components of `pr₁^* κ` are zero. -/
theorem formBidegree_mpullbackForm_fst_of_ne (h : q + p = n) (hp : p ≠ 0)
    (κ : ∀ y : N, TangentSpace J y [⋀^Fin n]→L[ℝ] F) (y : N) (x : M) :
    formBidegree h (mpullbackForm (J.prod I) J Prod.fst κ) y x = 0 := by
  ext b a
  rw [formBidegree_eq_prodTuple, mpullbackForm_fst_apply]
  exact ContinuousAlternatingMap.compContinuousLinearMap_fst_prodTuple h hp (κ y) b a

section wedge

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  (η : ∀ y : N, TangentSpace J y [⋀^Fin q]→L[ℝ] 𝕜) (u : ∀ x : M, TangentSpace I x [⋀^Fin p]→L[ℝ] F)

/-- **The component of bidegree `(q, p)` of `pr₁^* η ∧ pr₂^* u`** is `η(b) u(a)`. -/
theorem formBidegree_mwedge (y : N) (x : M) (b : Fin q → TangentSpace J y) :
    formBidegree (add_comm q p) (mwedge (mpullbackForm (J.prod I) J Prod.fst η)
      (mpullbackForm (J.prod I) I Prod.snd u)) y x b = η y b • u x := by
  ext a
  rw [formBidegree_eq_prodTuple, mwedge, mpullbackForm_fst_apply, mpullbackForm_snd_apply]
  exact ContinuousAlternatingMap.wedge_fst_snd_prodTuple (E' := E') (E := E) _ (η y) (u x) b a

/-- The other components are zero. -/
theorem formBidegree_mwedge_of_ne (h : q' + p' = p + q) (hq : q' ≠ q) (y : N) (x : M) :
    formBidegree h (mwedge (mpullbackForm (J.prod I) J Prod.fst η)
      (mpullbackForm (J.prod I) I Prod.snd u)) y x = 0 := by
  ext b a
  rw [formBidegree_eq_prodTuple, mwedge, mpullbackForm_fst_apply, mpullbackForm_snd_apply]
  exact ContinuousAlternatingMap.wedge_fst_snd_prodTuple_of_ne (E' := E') (E := E) h hq (η y) (u x)
    b a

end wedge

end bidegree

/-! ### Measurable forms -/

variable [MeasurableSpace M] {μ : Measure M}

/-- The wedge product of measurable forms is measurable. -/
theorem AEStronglyMeasurableForm.mwedge {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] [IsScalarTower ℝ 𝕜 F] {η : ∀ x : M, TangentSpace I x [⋀^Fin p]→L[ℝ] 𝕜}
    {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hη : AEStronglyMeasurableForm I η μ)
    (hu : AEStronglyMeasurableForm I u μ) : AEStronglyMeasurableForm I (_root_.mwedge η u) μ :=
  fun e he => ((wedgeL E F n 𝕜 p).aestronglyMeasurable_comp₂ (hη e he) (hu e he)).congr
    (Eventually.of_forall fun x => (formInChart_mwedge e η u (e x)).symm)

variable [BorelSpace M] [MeasurableSpace N] [BorelSpace N] {ν : Measure N}
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [FiniteDimensional ℝ E]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [SecondCountableTopology N] [FiniteDimensional ℝ E']

/-- Countably many products of charts are enough. -/
private theorem AEStronglyMeasurableForm.of_prod_charts {τ : Measure (N × M)}
    {ω : ∀ z : N × M, TangentSpace (J.prod I) z [⋀^Fin n]→L[ℝ] F}
    (h : ∀ (g : OpenPartialHomeomorph N E') (e : OpenPartialHomeomorph M E), IsSmoothChart J g →
      IsSmoothChart I e → AEStronglyMeasurable
        (fun z => formInChart (J.prod I) (g.prod e) ω ((g.prod e) z))
        (τ.restrict (g.source ×ˢ e.source))) : AEStronglyMeasurableForm (J.prod I) ω τ := by
  obtain ⟨t, ht, hcov⟩ := exists_countable_cover_interiorChartAt J (M := N)
  obtain ⟨t', ht', hcov'⟩ := exists_countable_cover_interiorChartAt I (M := M)
  have := ht.to_subtype
  have := ht'.to_subtype
  refine AEStronglyMeasurableForm.of_charts (ι := t × t')
    (g := fun x => (interiorChartAt J (x.1 : N)).prod (interiorChartAt I (x.2 : M)))
    (fun x => (isSmoothChart_interiorChartAt _).prod (isSmoothChart_interiorChartAt _))
    (Eventually.of_forall fun z => ?_)
    fun x => h _ _ (isSmoothChart_interiorChartAt _) (isSmoothChart_interiorChartAt _)
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (hcov.ge (mem_univ z.1))
  obtain ⟨i', hi', hx'⟩ := mem_iUnion₂.1 (hcov'.ge (mem_univ z.2))
  exact ⟨⟨⟨i, hi⟩, ⟨i', hi'⟩⟩, hx, hx'⟩

/-- The form `pr₁^* κ` is measurable. -/
theorem AEStronglyMeasurableForm.mpullbackForm_fst [SFinite ν] [SFinite μ]
    {κ : ∀ y : N, TangentSpace J y [⋀^Fin n]→L[ℝ] F} (hκ : AEStronglyMeasurableForm J κ ν) :
    AEStronglyMeasurableForm (J.prod I) (mpullbackForm (J.prod I) J Prod.fst κ) (ν.prod μ) := by
  refine .of_prod_charts fun g e hg he => ?_
  rw [← Measure.prod_restrict]
  refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.fst ℝ E' E)).continuous.comp_aestronglyMeasurable
      (hκ g hg).comp_fst).congr ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (g.open_source.prod e.open_source).measurableSet] with z hz
  exact (formInChart_mpullbackForm_fst hg he κ ((g.prod e).map_source hz)).symm

/-- The form `pr₂^* u` is measurable. -/
theorem AEStronglyMeasurableForm.mpullbackForm_snd [SFinite ν] [SFinite μ]
    {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hu : AEStronglyMeasurableForm I u μ) :
    AEStronglyMeasurableForm (J.prod I) (mpullbackForm (J.prod I) I Prod.snd u) (ν.prod μ) := by
  refine .of_prod_charts fun g e hg he => ?_
  rw [← Measure.prod_restrict]
  refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.snd ℝ E' E)).continuous.comp_aestronglyMeasurable
      (hu e he).comp_snd).congr ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (g.open_source.prod e.open_source).measurableSet] with z hz
  exact (formInChart_mpullbackForm_snd hg he u ((g.prod e).map_source hz)).symm

omit [FiniteDimensional ℝ E] in
/-- **Two measurable forms on `N × M` are equal almost everywhere, if their components are.** The
exceptional set of `M` may depend on the point of `N` and on the vectors at this point. -/
theorem ae_eq_of_formBidegree [RiemannianBundle (fun y : N => TangentSpace J y)]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [SFinite ν] [SFinite μ]
    {ω ω' : ∀ z : N × M, TangentSpace (J.prod I) z [⋀^Fin n]→L[ℝ] F}
    (hω : AEStronglyMeasurableForm (J.prod I) ω (ν.prod μ))
    (hω' : AEStronglyMeasurableForm (J.prod I) ω' (ν.prod μ))
    (h : ∀ q p (h : q + p = n), ∀ᵐ y ∂ν, ∀ b : Fin q → TangentSpace J y, ∀ᵐ m ∂μ,
      formBidegree h ω y m b = formBidegree h ω' y m b) : ∀ᵐ z ∂ν.prod μ, ω z = ω' z := by
  -- on almost every fibre
  have h1 : ∀ᵐ y ∂ν, ∀ᵐ m ∂μ, ω (y, m) = ω' (y, m) := by
    have h2 : ∀ᵐ y ∂ν, ∀ q p (h : q + p = n), ∀ b : Fin q → TangentSpace J y, ∀ᵐ m ∂μ,
        formBidegree h ω y m b = formBidegree h ω' y m b := by
      simp only [ae_all_iff]
      exact h
    filter_upwards [h2] with y h2
    let β := finBasis ℝ E'
    have h3 : ∀ᵐ m ∂μ, ∀ q p (h : q + p = n) (v : Fin q → Fin (finrank ℝ E')),
        formBidegree h ω y m (fun i => (β (v i) : E')) =
          formBidegree h ω' y m fun i => (β (v i) : E') := by
      simp only [ae_all_iff]
      exact fun q p h v => h2 q p h _
    filter_upwards [h3] with m h3
    refine ext_prodTuple (E' := E') (E := E) fun q p h b a => ?_
    have h4 := β.ext_alternating (f := (formBidegree h ω y m).toAlternatingMap)
      (g := (formBidegree h ω' y m).toAlternatingMap) fun v _ => h3 q p h v
    exact congrArg (fun T : E' [⋀^Fin q]→ₗ[ℝ] TangentSpace I m [⋀^Fin p]→L[ℝ] F => T b a) h4
  -- in the charts
  obtain ⟨t, ht, hcov⟩ := exists_countable_cover_interiorChartAt J (M := N)
  obtain ⟨t', ht', hcov'⟩ := exists_countable_cover_interiorChartAt I (M := M)
  have := ht.to_subtype
  have := ht'.to_subtype
  let U : t × t' → Set (N × M) := fun x =>
    (interiorChartAt J (x.1 : N)).source ×ˢ (interiorChartAt I (x.2 : M)).source
  have hU : ⋃ x, U x = univ := eq_univ_of_forall fun z => by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (hcov.ge (mem_univ z.1))
    obtain ⟨i', hi', hx'⟩ := mem_iUnion₂.1 (hcov'.ge (mem_univ z.2))
    exact mem_iUnion.2 ⟨⟨⟨i, hi⟩, ⟨i', hi'⟩⟩, hx, hx'⟩
  rw [← Measure.restrict_univ (μ := ν.prod μ), ← hU, ae_restrict_iUnion_iff]
  intro x
  have hg := isSmoothChart_interiorChartAt (I := J) (x.1 : N)
  have he := isSmoothChart_interiorChartAt (I := I) (x.2 : M)
  set g := interiorChartAt J (x.1 : N)
  set e := interiorChartAt I (x.2 : M)
  have h2 := hω _ (hg.prod he)
  have h3 := hω' _ (hg.prod he)
  change AEStronglyMeasurable _ ((ν.prod μ).restrict (g.source ×ˢ e.source)) at h2 h3
  rw [← Measure.prod_restrict] at h2 h3
  have h4 := ae_eq_prod_of_ae_ae h2 h3 (ae_restrict_of_ae h1 |>.mp
    ((ae_restrict_mem g.open_source.measurableSet).mono fun y hy hy' => (ae_restrict_of_ae hy').mp
      ((ae_restrict_mem e.open_source.measurableSet).mono fun m hm hm' =>
        (formInChart_apply_chart_inj (hg.prod he) (x := (y, m)) ⟨hy, hm⟩).2 hm')))
  rw [Measure.prod_restrict] at h4
  filter_upwards [h4, ae_restrict_mem (g.open_source.prod e.open_source).measurableSet] with z h4 hz
  exact (formInChart_apply_chart_inj (hg.prod he) hz).1 h4
