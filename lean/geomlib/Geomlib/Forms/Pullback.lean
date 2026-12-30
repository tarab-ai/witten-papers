/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.MollifyL1
import Geomlib.Forms.Mollify
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Pullback of weak exterior derivatives

`formPullback f ω` is the pullback of a differential form under a map between normed spaces.

`HasWeakExtDeriv.pullback`: if `dω = η` weakly on `V` and `f` is a map of class
`C^1` from the open set `U` to `V` with invertible derivative, then `d(f^* ω) = f^* η` weakly on
`U`. So the weak exterior derivative does not depend on coordinates. The map need not be injective,
and its domain and target may be different vector spaces. For a map of class `C^1` whose inverse is
Lipschitz the derivative is invertible: `bijective_fderiv_of_forall_dist_le`.

The proof for smooth forms approximates the map by smooth maps, together with its derivative. For
general forms the form is approximated by smooth forms.
-/

open MeasureTheory Set Filter Metric
open ContinuousAlternatingMap (oneWedge compContinuousLinearMapCLM)
open scoped Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E E' E'' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ}

/-- The pullback `f^* ω` of a differential form under a map between normed spaces:
`(f^* ω)_x (v₁, …, vₙ) = ω_{f x} (df_x v₁, …, df_x vₙ)`. -/
noncomputable def formPullback (f : E → E') (ω : E' → E' [⋀^Fin n]→L[ℝ] F) (x : E) :
    E [⋀^Fin n]→L[ℝ] F :=
  (ω (f x)).compContinuousLinearMap (fderiv ℝ f x)

theorem formPullback_apply (f : E → E') (ω : E' → E' [⋀^Fin n]→L[ℝ] F) (x : E) (v : Fin n → E) :
    formPullback f ω x v = ω (f x) fun i => fderiv ℝ f x (v i) := rfl

theorem formPullback_id (ω : E → E [⋀^Fin n]→L[ℝ] F) : formPullback id ω = ω := by
  funext x
  ext v
  simp [formPullback_apply]

/-- `(g ∘ f)^* = f^* g^*`, at every point where the chain rule holds. -/
theorem formPullback_comp {g : E' → E''} {f : E → E'} {x : E} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) (ω : E'' → E'' [⋀^Fin n]→L[ℝ] F) :
    formPullback (g ∘ f) ω x = formPullback f (formPullback g ω) x := by
  ext v
  simp only [formPullback_apply, fderiv_comp x hg hf]
  rfl

theorem formPullback_oneWedge (f : E → E') (ℓ : E' → E' →L[ℝ] ℝ) (ω : E' → E' [⋀^Fin n]→L[ℝ] F)
    (x : E) :
    formPullback f (fun y => oneWedge (ℓ y) (ω y)) x =
      oneWedge (ℓ (f x) ∘L fderiv ℝ f x) (formPullback f ω x) :=
  ContinuousAlternatingMap.oneWedge_compContinuousLinearMap _ _ _

/-- The map that composes alternating maps with a linear map `L` depends smoothly on `L`, in the
norm of the operators. -/
theorem contDiff_compContinuousLinearMapCLM {r : WithTop ℕ∞} : ContDiff ℝ r fun L : E →L[ℝ] E' =>
    (ContinuousAlternatingMap.compContinuousLinearMapCLM L :
      (E' [⋀^Fin n]→L[ℝ] F) →L[ℝ] E [⋀^Fin n]→L[ℝ] F) := by
  let A := ContinuousMultilinearMap.alternatizationL (𝕜 := ℝ) (E := E) (F := F) (ι := Fin n)
  let J := (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E') (F := F)
    (ι := Fin n)).toContinuousLinearMap
  let T := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin n => E) (fun _ : Fin n => E') F
  have h1 : ContDiff ℝ r fun L : E →L[ℝ] E' => T fun _ => L :=
    (ContinuousMultilinearMap.contDiff T).comp (contDiff_pi.2 fun _ => contDiff_id)
  have h2 : ContDiff ℝ r fun L : E →L[ℝ] E' => (n.factorial : ℝ)⁻¹ • (A ∘L (T fun _ => L) ∘L J) :=
    (contDiff_const.clm_comp (h1.clm_comp contDiff_const)).const_smul _
  convert h2 using 2 with L
  ext ω v
  have h5 : A (T (fun _ => L) (J ω)) v = ∑ _σ : Equiv.Perm (Fin n), ω (L ∘ v) := by
    rw [ContinuousMultilinearMap.alternatizationL_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change Equiv.Perm.sign σ • ω ((L ∘ v) ∘ σ) = _
    have h6 : ω ((L ∘ v) ∘ σ) = Equiv.Perm.sign σ • ω (L ∘ v) :=
      ω.toAlternatingMap.map_perm (L ∘ v) σ
    rw [h6, smul_smul, Int.units_mul_self, one_smul]
  change ω (L ∘ v) = (n.factorial : ℝ)⁻¹ • A (T (fun _ => L) (J ω)) v
  rw [h5, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- Composition of an alternating map with linear maps is smooth in both arguments. -/
theorem ContDiffWithinAt.alternating_compContinuousLinearMap {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {r : WithTop ℕ∞} {s : Set X} {x₀ : X}
    {ω : X → E' [⋀^Fin n]→L[ℝ] F} {g : X → E →L[ℝ] E'} (hω : ContDiffWithinAt ℝ r ω s x₀)
    (hg : ContDiffWithinAt ℝ r g s x₀) :
    ContDiffWithinAt ℝ r (fun x => (ω x).compContinuousLinearMap (g x)) s x₀ :=
  ((contDiff_compContinuousLinearMapCLM (F := F) (n := n)).contDiffAt.comp_contDiffWithinAt x₀
    hg).clm_apply hω

/-- Composition of an alternating map with linear maps is smooth in both arguments. -/
theorem ContDiffOn.alternating_compContinuousLinearMap {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {r : WithTop ℕ∞} {s : Set X} {ω : X → E' [⋀^Fin n]→L[ℝ] F}
    {g : X → E →L[ℝ] E'} (hω : ContDiffOn ℝ r ω s) (hg : ContDiffOn ℝ r g s) :
    ContDiffOn ℝ r (fun x => (ω x).compContinuousLinearMap (g x)) s :=
  fun x hx => (hω x hx).alternating_compContinuousLinearMap (hg x hx)

/-- The pullback of a `C^r` form under a `C^(r+1)` map is `C^r`. -/
theorem ContDiffOn.formPullback {U : Set E} {V : Set E'} {f : E → E'}
    {ω : E' → E' [⋀^Fin n]→L[ℝ] F} {r s : WithTop ℕ∞} (hω : ContDiffOn ℝ r ω V) (hU : IsOpen U)
    (hf : ContDiffOn ℝ s f U) (hrs : r + 1 ≤ s) (hmaps : MapsTo f U V) :
    ContDiffOn ℝ r (formPullback f ω) U :=
  (hω.comp (hf.of_le (le_self_add.trans hrs)) hmaps).alternating_compContinuousLinearMap
    (hf.fderiv_of_isOpen hU hrs)

/-- The pullback of a form of class `C^r` at a point under a map of class `C^(r+1)`. -/
theorem ContDiffAt.formPullback {f : E → E'} {ω : E' → E' [⋀^Fin n]→L[ℝ] F} {x : E}
    {r s : WithTop ℕ∞} (hω : ContDiffAt ℝ r ω (f x)) (hf : ContDiffAt ℝ s f x) (hrs : r + 1 ≤ s) :
    ContDiffAt ℝ r (formPullback f ω) x := by
  have h1 : ContDiffAt ℝ r (fderiv ℝ f) x := hf.fderiv_right hrs
  have h2 : ContDiffWithinAt ℝ r (ω ∘ f) univ x :=
    (hω.comp x (hf.of_le (le_self_add.trans hrs))).contDiffWithinAt
  exact contDiffWithinAt_univ.1
    (h2.alternating_compContinuousLinearMap (h1.contDiffWithinAt (s := univ)))

/-- The pullback of a form that is differentiable at a point. -/
theorem DifferentiableAt.formPullback {f : E → E'} {ω : E' → E' [⋀^Fin n]→L[ℝ] F} {x : E}
    (hω : DifferentiableAt ℝ ω (f x)) (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (formPullback f ω) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 := (ContinuousAlternatingMap.hasStrictFDerivAt_compContinuousLinearMap
    (ω (f x), fderiv ℝ f x)).hasFDerivAt.differentiableAt
  exact h2.comp x ((hω.comp x (hf.differentiableAt two_ne_zero)).prodMk h1)

/-- The exterior derivative commutes with pullback, stated for `formPullback`. -/
theorem extDeriv_formPullback {f : E → E'} {ω : E' → E' [⋀^Fin n]→L[ℝ] F} {x : E}
    (hω : DifferentiableAt ℝ ω (f x)) (hf : ContDiffAt ℝ 2 f x) :
    extDeriv (formPullback f ω) x = formPullback f (extDeriv ω) x :=
  extDeriv_pullback (r := 2) hω hf (by simp)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {U : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {f : E → E}

/-- Change of variables as an inequality: on a compact set the integral of `u ∘ f` is at most a
constant times the integral of `u` over the image. -/
private theorem exists_setLIntegral_comp_le (μ : Measure E) [μ.IsAddHaarMeasure] (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hinj : InjOn f U) (hdet : ∀ x ∈ U, (fderiv ℝ f x).det ≠ 0)
    {K : Set E} (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : E → ℝ≥0∞, ∫⁻ x in K, u (f x) ∂μ ≤ C * ∫⁻ y in f '' K, u y ∂μ := by
  have hdc : ContinuousOn (fun x => |(fderiv ℝ f x).det|) K :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)).abs
  obtain ⟨c, hc, hcK⟩ :=
    hK.exists_forall_le' hdc (a := 0) fun x hx => abs_pos.2 (hdet x (hKU hx))
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  refine ⟨(ENNReal.ofReal c)⁻¹, ENNReal.inv_ne_top.2 hc0, fun u => ?_⟩
  have hd : ∀ x ∈ K, HasFDerivWithinAt f (fderiv ℝ f x) K x := fun x hx =>
    ((hf.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hKU hx))).hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hK.measurableSet hd (hinj.mono hKU),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hc0)]
  refine setLIntegral_mono' hK.measurableSet fun x hx => ?_
  rw [← mul_assoc]
  refine le_mul_of_one_le_left zero_le ?_
  calc (1 : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c :=
        (ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by gcongr; exact hcK x hx

/-- The same for the pullback of forms. -/
private theorem exists_setLIntegral_formPullback_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hinj : InjOn f U) (hdet : ∀ x ∈ U, (fderiv ℝ f x).det ≠ 0)
    {K : Set E} (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : E → E [⋀^Fin n]→L[ℝ] F,
      ∫⁻ x in K, ‖formPullback f u x‖ₑ ∂μ ≤ C * ∫⁻ y in f '' K, ‖u y‖ₑ ∂μ := by
  obtain ⟨C, hC, hCu⟩ := exists_setLIntegral_comp_le μ hU hf hinj hdet hKU hK
  obtain ⟨M, hM⟩ :=
    hK.exists_bound_of_continuousOn ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  refine ⟨ENNReal.ofReal (|M| ^ n) * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun u => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (hCu fun y => ‖u y‖ₑ) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hK.measurableSet fun x hx => ?_
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal
    ((ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_)
  rw [Fintype.card_fin, mul_comm]
  gcongr
  exact (hM x hx).trans (le_abs_self M)

/-- The pullback of a locally integrable form is locally integrable. -/
private theorem locallyIntegrableOn_formPullback {V : Set E} {ω : E → E [⋀^Fin n]→L[ℝ] F}
    (hω : LocallyIntegrableOn ω V μ) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hmaps : MapsTo f U V) (hinj : InjOn f U) (hdet : ∀ x ∈ U, (fderiv ℝ f x).det ≠ 0) :
    LocallyIntegrableOn (formPullback f ω) U μ := by
  have := FiniteDimensional.proper_real E
  intro x hx
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  set K := closedBall x r
  have hK : IsCompact K := isCompact_closedBall x r
  refine ⟨K, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr), ?_⟩
  have hfK : ContinuousOn f K := hf.continuousOn.mono hrU
  have hint : IntegrableOn ω (f '' K) μ :=
    hω.integrableOn_compact_subset (hmaps.mono_left hrU).image_subset (hK.image_of_continuousOn hfK)
  obtain ⟨C, hC, hCu⟩ := exists_setLIntegral_comp_le μ hU hf hinj hdet hrU hK
  obtain ⟨C', hC', hCu'⟩ := exists_setLIntegral_formPullback_le μ F n hU hf hinj hdet hrU hK
  have hfm : AEMeasurable f (μ.restrict K) := hfK.aemeasurable hK.measurableSet
  have hac : Measure.map f (μ.restrict K) ≪ μ.restrict (f '' K) := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    rw [Measure.map_apply_of_aemeasurable hfm hs]
    have h1 := hCu (s.indicator fun _ => 1)
    rw [lintegral_indicator hs, setLIntegral_const, one_mul, hs0, mul_zero, nonpos_iff_eq_zero]
      at h1
    rw [← h1, ← lintegral_indicator_one₀ (hfm.nullMeasurable hs)]
    rfl
  have hm1 : AEStronglyMeasurable (fun x => ω (f x)) (μ.restrict K) :=
    (hint.aestronglyMeasurable.mono_ac hac).comp_aemeasurable hfm
  have hm2 : AEStronglyMeasurable (fderiv ℝ f) (μ.restrict K) :=
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hrU).aestronglyMeasurable hK.measurableSet
  have hcont : Continuous fun p : (E [⋀^Fin n]→L[ℝ] F) × (E →L[ℝ] E) =>
      p.1.compContinuousLinearMap p.2 :=
    continuous_iff_continuousAt.2 fun p =>
      (ContinuousAlternatingMap.hasStrictFDerivAt_compContinuousLinearMap
        p).hasFDerivAt.continuousAt
  refine ⟨hcont.comp_aestronglyMeasurable (hm1.prodMk hm2), ?_⟩
  exact (hCu' ω).trans_lt (ENNReal.mul_lt_top hC'.lt_top hint.2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- If `‖v - w‖ ≤ K ‖f v - f w‖` on the open set `U`, then the derivative of `f` is injective. -/
theorem injective_fderiv_of_forall_dist_le {f : E → E'} {K : ℝ} (hU : IsOpen U)
    (hK : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ K * dist (f x) (f y)) {x : E} (hx : x ∈ U)
    (hf : DifferentiableAt ℝ f x) : Function.Injective (fderiv ℝ f x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • v) - f x)) (𝓝[≠] 0) (𝓝 0) := by
    have h2 := (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
    rwa [hv] at h2
  have h3 : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) := by
    have h4 : Continuous fun t : ℝ => x + t • v := by fun_prop
    simpa using (h4.tendsto 0).mono_left nhdsWithin_le_nhds
  have h5 : ‖v‖ ≤ K * 0 := by
    have h6 := (h1.norm.const_mul K)
    rw [norm_zero] at h6
    refine le_of_tendsto_of_tendsto tendsto_const_nhds h6 ?_
    filter_upwards [h3 (hU.mem_nhds hx), self_mem_nhdsWithin] with t ht ht0
    have h7 := hK _ ht x hx
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul] at h7
    have h8 : 0 < ‖t‖ := norm_pos_iff.2 ht0
    rw [norm_smul, norm_inv, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ h8, mul_comm]
    exact h7
  rw [mul_zero] at h5
  exact norm_le_zero_iff.1 h5

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The derivative of a map with a Lipschitz inverse is invertible**, if the dimensions are the
same. -/
theorem bijective_fderiv_of_forall_dist_le [FiniteDimensional ℝ E'] {f : E → E'} {K : ℝ}
    (hd : Module.finrank ℝ E = Module.finrank ℝ E') (hU : IsOpen U)
    (hK : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ K * dist (f x) (f y)) {x : E} (hx : x ∈ U)
    (hf : DifferentiableAt ℝ f x) : Function.Bijective (fderiv ℝ f x) := by
  have h1 := injective_fderiv_of_forall_dist_le hU hK hx hf
  exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (fderiv ℝ f x : E →ₗ[ℝ] E'))).1 h1⟩

/-- The mollifications of a continuous function with compact support are bounded by one constant and
converge pointwise. -/
private theorem mollify_bounded_and_tendsto {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {g : E → G} (hg : Continuous g) (hgc : HasCompactSupport g)
    {β : ℕ → ContDiffBump (0 : E)} (hβ : Tendsto (fun k => (β k).rOut) atTop (𝓝 0)) :
    (∃ C, ∀ k x, ‖(β k).mollify μ g x‖ ≤ C) ∧
      ∀ x, Tendsto (fun k => (β k).mollify μ g x) atTop (𝓝 (g x)) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  refine ⟨⟨C + C + C, fun k x => ?_⟩, fun x =>
    ContDiffBump.convolution_tendsto_right_of_continuous hβ hg x⟩
  have h1 : dist ((β k).mollify μ g x) (g x) ≤ C + C :=
    ContDiffBump.dist_normed_convolution_le hg.aestronglyMeasurable fun y _ =>
      (dist_le_norm_add_norm _ _).trans (add_le_add (hC y) (hC x))
  rw [dist_eq_norm] at h1
  have h2 := norm_add_le ((β k).mollify μ g x - g x) (g x)
  rw [sub_add_cancel] at h2
  exact h2.trans (add_le_add h1 (hC x))

/-- The derivative of the mollification of a function of class `C^1` with compact support is the
mollification of the derivative. -/
private theorem fderiv_mollify_of_contDiff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → G} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (β : ContDiffBump (0 : E)) :
    fderiv ℝ (β.mollify μ g) = β.mollify μ (fderiv ℝ g) := by
  funext x
  rw [ContDiffBump.mollify, (hgc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    β.continuous_normed.locallyIntegrable hg x).fderiv]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  ext v
  rfl

namespace HasWeakExtDeriv

/-- The pullback theorem for smooth forms and maps of class `C^2`. -/
private theorem formPullback_smooth_two [CompleteSpace F] {ω : E → E [⋀^Fin n]→L[ℝ] F}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hω : ContDiff ℝ 1 ω) :
    HasWeakExtDeriv U (formPullback f ω) (formPullback f (extDeriv ω)) μ := by
  have h1 : ContDiffOn ℝ 1 (formPullback f ω) U :=
    hω.contDiffOn.formPullback hU hf (by norm_num) (mapsTo_univ _ _)
  refine (of_contDiffOn hU h1).congr (fun x _ => rfl) fun x hx => ?_
  exact extDeriv_formPullback (hω.differentiable one_ne_zero _) (hf.contDiffAt (hU.mem_nhds hx))

/-- The pullback theorem for smooth forms and maps of class `C^1` with compact support: the map is
the limit of smooth maps, together with its derivative. -/
private theorem formPullback_smooth_of_hasCompactSupport [CompleteSpace F]
    {ω : E → E [⋀^Fin n]→L[ℝ] F} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hω : ContDiff ℝ 1 ω) :
    HasWeakExtDeriv univ (formPullback f ω) (formPullback f (extDeriv ω)) μ := by
  have := FiniteDimensional.proper_real E
  have := FiniteDimensional.completeSpace ℝ E
  have hdω : Continuous (extDeriv ω) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F).continuous.comp
      (hω.continuous_fderiv one_ne_zero)
  have hdf := hf.continuous_fderiv one_ne_zero
  let β : ℕ → ContDiffBump (0 : E) := fun k =>
    ⟨1 / (k + 1 : ℝ) / 2, 1 / (k + 1 : ℝ), by positivity, half_lt_self (by positivity)⟩
  have hβ : Tendsto (fun k => (β k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨⟨A, hA⟩, hlim⟩ := mollify_bounded_and_tendsto (μ := μ) hf.continuous hfc hβ
  obtain ⟨⟨B, hB⟩, hlim'⟩ := mollify_bounded_and_tendsto (μ := μ) hdf (hfc.fderiv ℝ) hβ
  have hs : ∀ k, ContDiff ℝ ∞ ((β k).mollify μ f) := fun k =>
    (β k).contDiff_mollify hf.continuous.locallyIntegrable
  have hd : ∀ k, fderiv ℝ ((β k).mollify μ f) = (β k).mollify μ (fderiv ℝ f) := fun k =>
    fderiv_mollify_of_contDiff hf hfc (β k)
  -- the pullbacks of a continuous form are bounded by one constant and converge pointwise
  have hcomp : ∀ {m : ℕ}, Continuous fun p : (E [⋀^Fin m]→L[ℝ] F) × (E →L[ℝ] E) =>
      p.1.compContinuousLinearMap p.2 := fun {m} => continuous_iff_continuousAt.2 fun p =>
    (ContinuousAlternatingMap.hasStrictFDerivAt_compContinuousLinearMap
      p).hasFDerivAt.continuousAt
  have key : ∀ {m : ℕ} {u : E → E [⋀^Fin m]→L[ℝ] F}, Continuous u →
      Continuous (formPullback f u) ∧ (∀ k, Continuous (formPullback ((β k).mollify μ f) u)) ∧
        (∃ C, ∀ k x, ‖formPullback ((β k).mollify μ f) u x‖ ≤ C) ∧
          ∀ x, Tendsto (fun k => formPullback ((β k).mollify μ f) u x) atTop
            (𝓝 (formPullback f u x)) := by
    intro m u hu
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) A).exists_bound_of_continuousOn hu.continuousOn
    refine ⟨hcomp.comp ((hu.comp hf.continuous).prodMk hdf), fun k => hcomp.comp
      ((hu.comp (hs k).continuous).prodMk ((hs k).continuous_fderiv (by simp))),
      ⟨|C| * |B| ^ m, fun k x => ?_⟩, fun x => ?_⟩
    · refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Fintype.card_fin, hd k]
      gcongr
      · exact (hC _ (mem_closedBall_zero_iff.2 (hA k x))).trans (le_abs_self C)
      · exact (hB k x).trans (le_abs_self B)
    · refine (hcomp.tendsto (u (f x), fderiv ℝ f x)).comp
        (((hu.tendsto _).comp (hlim x)).prodMk_nhds ?_)
      exact (hlim' x).congr fun k => (congrFun (hd k) x).symm
  obtain ⟨c1, c2, ⟨C, hC⟩, c3⟩ := key hω.continuous
  obtain ⟨d1, d2, ⟨D, hD⟩, d3⟩ := key hdω
  refine ⟨isOpen_univ, c1.locallyIntegrable.locallyIntegrableOn _,
    d1.locallyIntegrable.locallyIntegrableOn _, fun φ hφ => ?_⟩
  have hφd : Continuous (fderiv ℝ φ) := hφ.contDiff.continuous_fderiv (by simp)
  have h1 : Tendsto (fun k => ∫ x, φ x • formPullback ((β k).mollify μ f) (extDeriv ω) x ∂μ) atTop
      (𝓝 (∫ x, φ x • formPullback f (extDeriv ω) x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖ * D)
      (fun k => (hφ.contDiff.continuous.smul (d2 k)).aestronglyMeasurable)
      ((hφ.contDiff.continuous.norm.integrable_of_hasCompactSupport
        hφ.hasCompactSupport.norm).mul_const D) (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => (d3 x).const_smul (φ x))
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hD k x) (norm_nonneg _)
  let T := ContinuousAlternatingMap.oneWedgeL E F n
  have h2 : Tendsto (fun k => ∫ x, oneWedge (fderiv ℝ φ x)
      (formPullback ((β k).mollify μ f) ω x) ∂μ) atTop
        (𝓝 (∫ x, oneWedge (fderiv ℝ φ x) (formPullback f ω x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖T‖ * ‖fderiv ℝ φ x‖ * C)
      (fun k => (T.continuous₂.comp (hφd.prodMk (c2 k))).aestronglyMeasurable)
      (((hφd.norm.integrable_of_hasCompactSupport
        (hφ.hasCompactSupport.fderiv ℝ).norm).const_mul _).mul_const C)
      (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ((T (fderiv ℝ φ x)).continuous.tendsto _).comp (c3 x))
    exact (T.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hC k x) (by positivity))
  refine tendsto_nhds_unique h1 (h2.neg.congr fun k => ?_)
  exact ((formPullback_smooth_two (μ := μ) isOpen_univ ((hs k).of_le (by simp)).contDiffOn
    hω).integral_smul_eq φ hφ).symm

/-- The pullback theorem for smooth forms and maps of class `C^1`. -/
private theorem formPullback_smooth [CompleteSpace F] {ω : E → E [⋀^Fin n]→L[ℝ] F}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hω : ContDiff ℝ 1 ω) :
    HasWeakExtDeriv U (formPullback f ω) (formPullback f (extDeriv ω)) μ := by
  refine of_locally hU fun x₀ hx₀ => ?_
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
  let χ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχ : tsupport χ ⊆ U := by rwa [χ.tsupport_eq]
  -- the map is multiplied with a cut-off function
  have hg : ContDiff ℝ 1 fun x => χ x • f x := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport χ
    · exact χ.contDiff.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hχ hx)))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
  have h1 := formPullback_smooth_of_hasCompactSupport (μ := μ) hg χ.hasCompactSupport.smul_right hω
  have h2 : ∀ x ∈ ball x₀ (r / 2), (fun x => χ x • f x) =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]
  have h3 : ∀ {m : ℕ} (u : E → E [⋀^Fin m]→L[ℝ] F),
      EqOn (formPullback (fun x => χ x • f x) u) (formPullback f u) (ball x₀ (r / 2)) := by
    intro m u x hx
    rw [formPullback, formPullback, (h2 x hx).fderiv_eq, (h2 x hx).eq_of_nhds]
  exact ⟨_, mem_ball_self (half_pos hr),
    (h1.mono (subset_univ _) isOpen_ball).congr (h3 ω) (h3 (extDeriv ω))⟩

/-- The pullback theorem for injective maps of a space into itself, proved by smoothing. -/
private theorem pullback_of_injOn [CompleteSpace F] {V : Set E} {ω : E → E [⋀^Fin n]→L[ℝ] F}
    {η : E → E [⋀^Fin (n + 1)]→L[ℝ] F} (h : HasWeakExtDeriv V ω η μ) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hmaps : MapsTo f U V) (hinj : InjOn f U)
    (hdet : ∀ x ∈ U, (fderiv ℝ f x).det ≠ 0) :
    HasWeakExtDeriv U (formPullback f ω) (formPullback f η) μ := by
  have := FiniteDimensional.proper_real E
  refine of_locally hU fun x₀ hx₀ => ?_
  -- a cut-off function near `f x₀`
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds (hmaps hx₀))
  let χ : ContDiffBump (f x₀) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχ : IsTestFunction V χ :=
    ⟨χ.contDiff, χ.hasCompactSupport, by rw [χ.tsupport_eq]; exact hrV⟩
  obtain ⟨hW, hi1, hi2⟩ := h.testFunction_smul hχ
  set ω' : E → E [⋀^Fin n]→L[ℝ] F := fun x => χ x • ω x
  set η' : E → E [⋀^Fin (n + 1)]→L[ℝ] F := fun x => oneWedge (fderiv ℝ χ x) (ω x) + χ x • η x
  -- the theorem for the form with the cut-off, by smoothing
  have hmain : HasWeakExtDeriv U (formPullback f ω') (formPullback f η') μ := by
    let β : ℕ → ContDiffBump (0 : E) := fun k =>
      ⟨1 / (k + 1 : ℝ) / 2, 1 / (k + 1 : ℝ), by positivity, half_lt_self (by positivity)⟩
    have hβ : Tendsto (fun k => (β k).rOut) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have key : ∀ {m : ℕ} {u : E → E [⋀^Fin m]→L[ℝ] F}, Integrable u μ → ∀ K ⊆ U, IsCompact K →
        Tendsto (fun k => eLpNorm (formPullback f ((β k).mollify μ u) - formPullback f u) 1
          (μ.restrict K)) atTop (𝓝 0) := by
      intro m u hu K hKU hK
      obtain ⟨C, hC, hCu⟩ := exists_setLIntegral_formPullback_le μ F m hU hf hinj hdet hKU hK
      have h0 := ENNReal.Tendsto.const_mul (a := C)
        (ContDiffBump.tendsto_lintegral_mollify_sub hβ hu) (Or.inr hC)
      rw [mul_zero] at h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
        fun k => ?_
      have hl : ∀ {v : E → E [⋀^Fin m]→L[ℝ] F}, LocallyIntegrable v μ →
          AEStronglyMeasurable (formPullback f v) (μ.restrict K) := fun hv =>
        ((locallyIntegrableOn_formPullback (hv.locallyIntegrableOn univ) hU hf (mapsTo_univ _ _)
          hinj hdet).integrableOn_compact_subset hKU hK).aestronglyMeasurable
      have hs : LocallyIntegrable ((β k).mollify μ u) μ :=
        ((β k).contDiff_mollify hu.locallyIntegrable).continuous.locallyIntegrable
      rw [eLpNorm_one_eq_lintegral_eNorm ((hl hs).sub (hl hu.locallyIntegrable))]
      have h1 := hCu (fun y => (β k).mollify μ u y - u y)
      refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
        (h1.trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _))
      congr 1
    refine of_tendsto_eLpNorm (l := atTop) (p := 1) le_rfl
      (ω := fun k => formPullback f ((β k).mollify μ ω'))
      (η := fun k => formPullback f ((β k).mollify μ η')) (fun k => ?_) (key hi1) (key hi2)
    have h1 : ContDiff ℝ 1 ((β k).mollify μ ω') :=
      ((β k).contDiff_mollify hi1.locallyIntegrable).of_le (by simp)
    have h2 := formPullback_smooth (μ := μ) hU hf h1
    rwa [funext (hW.extDeriv_mollify (β k))] at h2
  -- near `x₀` the cut-off function is 1
  have hO : IsOpen (U ∩ f ⁻¹' ball (f x₀) (r / 2)) :=
    hf.continuousOn.isOpen_inter_preimage hU isOpen_ball
  refine ⟨U ∩ f ⁻¹' ball (f x₀) (r / 2), ⟨hx₀, mem_ball_self (half_pos hr)⟩, ?_⟩
  have h1 : ∀ y ∈ ball (f x₀) (r / 2), χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  have h2 : ∀ y ∈ ball (f x₀) (r / 2), fderiv ℝ χ y = 0 := fun y hy => by
    have : (χ : E → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using h1 z hz
    rw [this.fderiv_eq, fderiv_fun_const]
  refine (hmain.mono inter_subset_left hO).congr (fun x hx => ?_) fun x hx => ?_
  · simp only [formPullback, ω', h1 _ hx.2, one_smul]
  · simp only [formPullback, η', h1 _ hx.2, h2 _ hx.2, one_smul,
      ContinuousAlternatingMap.zero_oneWedge, zero_add]

/-- The pullback theorem for maps of a space into itself. By the inverse function theorem the map is
injective near every point. -/
private theorem pullback_self [CompleteSpace F] {V : Set E} {ω : E → E [⋀^Fin n]→L[ℝ] F}
    {η : E → E [⋀^Fin (n + 1)]→L[ℝ] F} (h : HasWeakExtDeriv V ω η μ) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hmaps : MapsTo f U V) (hdet : ∀ x ∈ U, (fderiv ℝ f x).det ≠ 0) :
    HasWeakExtDeriv U (formPullback f ω) (formPullback f η) μ := by
  have := FiniteDimensional.completeSpace ℝ E
  refine of_locally hU fun x hx => ?_
  have hc : ContDiffAt ℝ 1 f x := hf.contDiffAt (hU.mem_nhds hx)
  let A : E ≃L[ℝ] E := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero (hdet x hx)
  have hA : HasFDerivAt f (A : E →L[ℝ] E) x := (hc.differentiableAt (by simp)).hasFDerivAt
  let e := hc.toOpenPartialHomeomorph f hA (by simp)
  have hex : x ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hA (by simp)
  exact ⟨e.source ∩ U, ⟨hex, hx⟩, h.pullback_of_injOn (e.open_source.inter hU)
    (hf.mono inter_subset_right) (hmaps.mono_left inter_subset_right)
    (fun a ha b hb hab => e.injOn ha.1 hb.1 hab) fun y hy => hdet y hy.2⟩

variable [MeasurableSpace E'] [BorelSpace E'] [CompleteSpace F]

omit [FiniteDimensional ℝ E] in
/-- The pullback theorem for linear isomorphisms. -/
private theorem pullback_equiv (L : E ≃L[ℝ] E') {V : Set E'} {ω : E' → E' [⋀^Fin n]→L[ℝ] F}
    {η : E' → E' [⋀^Fin (n + 1)]→L[ℝ] F} (h : HasWeakExtDeriv V ω η (μ.map L)) :
    HasWeakExtDeriv (L ⁻¹' V) (formPullback L ω) (formPullback L η) μ := by
  have hme : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hp : ∀ {m : ℕ} (u : E' → E' [⋀^Fin m]→L[ℝ] F) (x : E), formPullback L u x =
      compContinuousLinearMapCLM (L : E →L[ℝ] E') (u (L x)) := by
    intro m u x
    rw [formPullback, L.fderiv]
    rfl
  have hl : ∀ {m : ℕ} {u : E' → E' [⋀^Fin m]→L[ℝ] F}, LocallyIntegrableOn u V (μ.map L) →
      LocallyIntegrableOn (formPullback L u) (L ⁻¹' V) μ := by
    intro m u hu x hx
    obtain ⟨s, hs, hi⟩ := hu (L x) hx
    refine ⟨L ⁻¹' s, ?_, ?_⟩
    · exact (L.continuous.continuousWithinAt (s := L ⁻¹' V)).tendsto_nhdsWithin
        (mapsTo_preimage _ _) hs
    · have h1 := (hme.integrableOn_map_iff).1 hi
      refine ((compContinuousLinearMapCLM (L : E →L[ℝ] E')).integrable_comp h1).congr
        (Eventually.of_forall fun y => (hp u y).symm)
  refine ⟨h.isOpen.preimage L.continuous, hl h.locallyIntegrableOn,
    hl h.locallyIntegrableOn_deriv, fun φ hφ => ?_⟩
  -- the test function on `E'`
  have hψ : IsTestFunction V (φ ∘ L.symm) := by
    refine ⟨hφ.contDiff.comp L.symm.contDiff,
      hφ.hasCompactSupport.comp_homeomorph L.symm.toHomeomorph, ?_⟩
    have h1 : tsupport (φ ∘ L.symm) = L.symm ⁻¹' tsupport φ :=
      tsupport_comp_eq_preimage φ L.symm.toHomeomorph
    rw [h1]
    intro y hy
    simpa using hφ.tsupport_subset hy
  have hd : ∀ x, fderiv ℝ φ x = fderiv ℝ (φ ∘ L.symm) (L x) ∘L (L : E →L[ℝ] E') := by
    intro x
    have h1 : φ = (φ ∘ L.symm) ∘ L := by
      funext y
      simp
    conv_lhs => rw [h1]
    rw [fderiv_comp x (hψ.contDiff.differentiable (by simp) _) L.differentiableAt, L.fderiv]
  have e := congrArg (compContinuousLinearMapCLM (L : E →L[ℝ] E')) (h.integral_smul_eq _ hψ)
  rw [_root_.map_neg, ← ContinuousLinearMap.integral_comp_comm _
      (integrable_smul h.locallyIntegrableOn_deriv hψ), ← ContinuousLinearMap.integral_comp_comm _
      (integrable_oneWedge h.locallyIntegrableOn hψ), hme.integral_map, hme.integral_map] at e
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    (e.trans (congrArg _ (integral_congr_ae (Eventually.of_forall fun x => ?_))))
  · change φ x • formPullback L η x = _
    simp [hp]
  · change _ = oneWedge (fderiv ℝ φ x) (formPullback L ω x)
    rw [hd x, hp]
    exact ContinuousAlternatingMap.oneWedge_compContinuousLinearMap _ _ _

/-- **The weak exterior derivative commutes with pullback**: `d(f^* ω) = f^* dω` for a map `f` of
class `C^1` with invertible derivative. The map need not be injective. -/
theorem pullback [FiniteDimensional ℝ E'] {ν : Measure E'}
    [ν.IsAddHaarMeasure] {V : Set E'} {ω : E' → E' [⋀^Fin n]→L[ℝ] F}
    {η : E' → E' [⋀^Fin (n + 1)]→L[ℝ] F}
    (h : HasWeakExtDeriv V ω η ν) {f : E → E'} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hmaps : MapsTo f U V) (hbij : ∀ x ∈ U, Function.Bijective (fderiv ℝ f x)) :
    HasWeakExtDeriv U (formPullback f ω) (formPullback f η) μ := by
  have := FiniteDimensional.proper_real E
  have := FiniteDimensional.proper_real E'
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact (zero isOpen_empty).congr (fun x hx => hx.elim) fun x hx => hx.elim
  let L : E ≃L[ℝ] E' :=
    (LinearEquiv.ofBijective (fderiv ℝ f x₀ : E →ₗ[ℝ] E') (hbij x₀ hx₀)).toContinuousLinearEquiv
  have hd : ∀ x ∈ U, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  -- the map `g = L⁻¹ ∘ f` of `E` into itself
  have hg : ContDiffOn ℝ 1 (L.symm ∘ f) U := L.symm.contDiff.comp_contDiffOn hf
  have hgd : ∀ x ∈ U, fderiv ℝ (L.symm ∘ f) x = (L.symm : E' →L[ℝ] E) ∘L fderiv ℝ f x :=
    fun x hx => by rw [fderiv_comp x L.symm.differentiableAt (hd x hx), L.symm.fderiv]
  have hdet : ∀ x ∈ U, (fderiv ℝ (L.symm ∘ f) x).det ≠ 0 := by
    intro x hx h0
    have h1 := LinearMap.bot_lt_ker_of_det_eq_zero h0
    refine h1.ne' (LinearMap.ker_eq_bot.2 ?_)
    rw [hgd x hx]
    exact L.symm.injective.comp (hbij x hx).1
  have hp : ∀ {m : ℕ} (u : E' → E' [⋀^Fin m]→L[ℝ] F),
      EqOn (formPullback (L.symm ∘ f) (formPullback L u)) (formPullback f u) U := by
    intro m u x hx
    rw [← formPullback_comp L.differentiableAt (L.symm.differentiableAt.comp x (hd x hx))]
    have h1 : (L ∘ L.symm ∘ f) = f := by
      funext y
      simp
    rw [h1]
  exact (((h.change_haar (μ.map L)).pullback_equiv L).pullback_self hU hg
    (fun x hx => by simpa using hmaps hx) hdet).congr (hp ω) (hp η)

end HasWeakExtDeriv
