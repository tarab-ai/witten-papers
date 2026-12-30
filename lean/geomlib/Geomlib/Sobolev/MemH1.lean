/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sobolev.ChainRule
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Holder

/-!
# The Sobolev space `H¹` on the whole space

`MemH1 u u' μ` says that `u : E → F` is in `L²`, and has the weak derivative `u'`, which is in `L²`
as well.

## Main results

* `MemH1.exists_testFunction_seq`: **smooth functions with compact support are dense in `H¹`.**
* `HasWeakFDeriv.integral_bilin_fderiv`: integration by parts against a function of class `C¹` with
  compact support.
* `MemH1.integral_bilin_deriv`, `MemH1.integral_inner_deriv`: integration by parts,
  `∫ ⟪u' w, v⟫ = - ∫ ⟪u, v' w⟫`.
* `MemH1.norm`: if `u` is in `H¹` then `‖u‖` is in `H¹`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 5.3.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The integral `∫ B(f, g)` is continuous in `f` and `g` for convergence in `L²`. -/
theorem MeasureTheory.tendsto_integral_bilin_of_tendsto_eLpNorm_two {α ι F G H : Type*}
    [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (B : F →L[ℝ] G →L[ℝ] H) {l : Filter ι} {f : ι → α → F} {f₀ : α → F}
    {g : ι → α → G} {g₀ : α → G} (hf : ∀ i, MemLp (f i) 2 ν) (hf₀ : MemLp f₀ 2 ν)
    (hg : ∀ i, MemLp (g i) 2 ν) (hg₀ : MemLp g₀ 2 ν)
    (hfl : Tendsto (fun i => eLpNorm (f i - f₀) 2 ν) l (𝓝 0))
    (hgl : Tendsto (fun i => eLpNorm (g i - g₀) 2 ν) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, B (f i x) (g i x) ∂ν) l (𝓝 (∫ x, B (f₀ x) (g₀ x) ∂ν)) := by
  have key {f : α → F} {g : α → G} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
      B.lpPairing ν 2 2 (hf.toLp f) (hg.toLp g) = ∫ x, B (f x) (g x) ∂ν := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hx'
    rw [hx, hx']
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀).2 hfl
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg g₀ hg₀).2 hgl
  have h3 := ((B.lpPairing ν 2 2).continuous₂.tendsto _).comp (h1.prodMk_nhds h2)
  refine Tendsto.congr (fun i => key (hf i) (hg i)) ?_
  rw [← key hf₀ hg₀]
  exact h3

section evaluation

variable {α ι E F : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}

/-- The value of an `L^p` field of linear maps at a fixed vector is in `L^p`. -/
theorem MeasureTheory.MemLp.clm_apply_const {f : α → E →L[ℝ] F} (hf : MemLp f p ν) (w : E) :
    MemLp (fun x => f x w) p ν :=
  (ContinuousLinearMap.apply ℝ F w).comp_memLp' hf

/-- Evaluation at a fixed vector is continuous in `L^p`. -/
theorem MeasureTheory.tendsto_eLpNorm_clm_apply_const (w : E) {l : Filter ι}
    {f : ι → α → E →L[ℝ] F} {f₀ : α → E →L[ℝ] F} (hf : ∀ i, MemLp (f i) p ν) (hf₀ : MemLp f₀ p ν)
    (h : Tendsto (fun i => eLpNorm (f i - f₀) p ν) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm ((fun x => f i x w) - fun x => f₀ x w) p ν) l (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖w‖) h (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun i => eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (Eventually.of_forall fun x => ?_) p
  · exact ((hf i).aestronglyMeasurable.sub
      hf₀.aestronglyMeasurable).apply_continuousLinearMap w
  · rw [mul_comm]
    exact (f i x - f₀ x).le_opNorm w

end evaluation

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace E]

/-! ### Cut-off functions -/

/-- For a compact subset `K` of an open set `U` there is a test function of `U` with values in
`[0, 1]` which is equal to `1` on `K`. -/
theorem exists_isTestFunction_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, IsTestFunction U χ ∧ (∀ x ∈ K, χ x = 1) ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  have := FiniteDimensional.proper_real E
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ, hχ1, hχ0, hχK⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    isOpen_interior.isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 hKL)
  have hsub : tsupport χ ⊆ L := closure_minimal (fun x hx => interior_subset (by
    by_contra hcon
    exact hx ((hχ0 x).1 hcon))) hL.isClosed
  exact ⟨χ, ⟨hχ, hL.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hLU⟩,
    fun x hx => (hχK x).1 hx, fun x => hχ1 ⟨x, rfl⟩⟩

/-- A sequence of smooth cut-off functions with compact support: they are equal to `1` on larger and
larger balls, take values in `[0, 1]`, and their derivatives tend to zero uniformly. -/
theorem exists_cutoff_seq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ (χ : ℕ → E → ℝ) (C : ℝ), (∀ k, ContDiff ℝ ∞ (χ k)) ∧
      (∀ k, HasCompactSupport (χ k)) ∧ (∀ k x, χ k x ∈ Icc (0 : ℝ) 1) ∧
      (∀ (k : ℕ) x, ‖x‖ ≤ k + 1 → χ k x = 1) ∧
      (∀ (k : ℕ) x, 2 * ((k : ℝ) + 1) ≤ ‖x‖ → χ k x = 0) ∧
      ∀ k x, ‖fderiv ℝ (χ k) x‖ ≤ C / (k + 1) := by
  let β : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := (β.contDiff (n := 1)).continuous_fderiv one_ne_zero
    |>.bounded_above_of_compact_support (β.hasCompactSupport.fderiv ℝ)
  have hk (k : ℕ) : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hn (k : ℕ) (x : E) : ‖((k : ℝ) + 1)⁻¹ • x‖ = ‖x‖ / (k + 1) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hk k).le, div_eq_inv_mul]
  refine ⟨fun k x => β (((k : ℝ) + 1)⁻¹ • x), C, fun k => ?_, fun k => ?_,
    fun k x => ⟨β.nonneg, β.le_one⟩, fun k x hx => ?_, fun k x hx => ?_, fun k x => ?_⟩
  · exact β.contDiff.comp (contDiff_const_smul _)
  · exact β.hasCompactSupport.comp_smul (inv_ne_zero (hk k).ne')
  · refine β.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, hn]
    exact (div_le_one (hk k)).2 hx
  · refine β.zero_of_le_dist ?_
    rw [dist_zero_right, hn]
    exact (le_div_iff₀ (hk k)).2 hx
  · have h1 : HasFDerivAt (fun x : E => β (((k : ℝ) + 1)⁻¹ • x))
        (fderiv ℝ β (((k : ℝ) + 1)⁻¹ • x) ∘L (((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
      ((β.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp x
        ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul _)
    rw [h1.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul, norm_inv,
      Real.norm_of_nonneg (hk k).le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.2 (hk k).le)

/-- Cut-off functions which are equal to `1` on larger and larger balls converge to `1`. -/
theorem tendsto_cutoff {E : Type*} [NormedAddCommGroup E] {χ : ℕ → E → ℝ}
    (h : ∀ (k : ℕ) x, ‖x‖ ≤ k + 1 → χ k x = 1) (x : E) :
    Tendsto (fun k => χ k x) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  refine (h k x (hN.trans ?_)).symm
  exact (Nat.cast_le.2 hk).trans (le_add_of_nonneg_right zero_le_one)

/-- For cut-off functions as in `exists_cutoff_seq` the derivatives vanish on larger and larger
balls. -/
theorem fderiv_cutoff_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : ℕ → E → ℝ} (h : ∀ (k : ℕ) x, ‖x‖ ≤ k + 1 → χ k x = 1) {k : ℕ} {x : E}
    (hx : ‖x‖ < k + 1) : fderiv ℝ (χ k) x = 0 := by
  have h1 : χ k =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact h k y (le_of_lt hy)
  rw [h1.fderiv_eq]
  exact fderiv_const_apply _

/-- For cut-off functions as in `exists_cutoff_seq` the derivatives are at most `3 C / (1 + ‖x‖)`,
uniformly in `k`. -/
theorem mul_norm_fderiv_cutoff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : ℕ → E → ℝ} {C : ℝ} (h0 : ∀ (k : ℕ) x, 2 * ((k : ℝ) + 1) ≤ ‖x‖ → χ k x = 0)
    (hC : ∀ k x, ‖fderiv ℝ (χ k) x‖ ≤ C / (k + 1)) (k : ℕ) (x : E) :
    (1 + ‖x‖) * ‖fderiv ℝ (χ k) x‖ ≤ 3 * C := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 0)
  rcases lt_or_ge (2 * ((k : ℝ) + 1)) ‖x‖ with h1 | h1
  · have h2 : χ k =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h1)] with y hy
      exact h0 k y (le_of_lt hy)
    have h3 : fderiv ℝ (χ k) x = 0 := by
      rw [h2.fderiv_eq]
      exact fderiv_const_apply _
    rw [h3, norm_zero, mul_zero]
    positivity
  · calc (1 + ‖x‖) * ‖fderiv ℝ (χ k) x‖ ≤ (3 * (k + 1)) * (C / (k + 1)) := by
          gcongr
          · linarith
          · exact hC k x
      _ = 3 * C := by field_simp

/-! ### Integration by parts for weak derivatives -/

/-- **Integration by parts against a function of class `C¹` with compact support**, for a function
`u` with weak derivative `u'` on `U` and a continuous bilinear map `B`. -/
theorem HasWeakFDeriv.integral_bilin_fderiv [BorelSpace E] [FiniteDimensional ℝ E]
    [CompleteSpace F] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure E}
    [μ.IsAddHaarMeasure] {U : Set E} {u : E → F} {u' : E → E →L[ℝ] F} (h : HasWeakFDeriv U u u' μ)
    (B : F →L[ℝ] G →L[ℝ] H) {η : E → G} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηU : tsupport η ⊆ U) (w : E) :
    ∫ x, B (u x) (fderiv ℝ η x w) ∂μ = -∫ x, B (u' x w) (η x) ∂μ := by
  have := FiniteDimensional.proper_real E
  -- a cut-off function which is equal to one near the support of `η`
  obtain ⟨L, hL, hηL, hLU⟩ := exists_compact_between hηc.isCompact h.isOpen hηU
  obtain ⟨χ, hχ, hχL, -⟩ := exists_isTestFunction_eq_one hL h.isOpen hLU
  have hg := h.testFunction_smul hχ
  obtain ⟨hgi, hgi'⟩ := h.integrable_testFunction_smul hχ
  set g := fun x => χ x • u x
  set g' := fun x => (fderiv ℝ χ x).smulRight (u x) + χ x • u' x
  have hgu (x : E) (hx : x ∈ tsupport η) : g x = u x ∧ g' x = u' x := by
    have h1 : χ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [isOpen_interior.mem_nhds (hηL hx)] with y hy using hχL y (interior_subset hy)
    have h2 : fderiv ℝ χ x = 0 := by
      rw [h1.fderiv_eq]
      exact fderiv_const_apply _
    refine ⟨?_, ?_⟩
    · change χ x • u x = u x
      rw [h1.self_of_nhds, one_smul]
    · change (fderiv ℝ χ x).smulRight (u x) + χ x • u' x = u' x
      rw [h1.self_of_nhds, one_smul, h2]
      ext v
      simp
  have hηd : Continuous fun x => fderiv ℝ η x w :=
    (hη.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hηdc : HasCompactSupport fun x => fderiv ℝ η x w :=
    (hηc.fderiv ℝ).comp_left (g := fun T : E →L[ℝ] G => T w) rfl
  have hη0 (x : E) (hx : x ∉ tsupport η) : η x = 0 ∧ fderiv ℝ η x w = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hx, by
      rw [image_eq_zero_of_notMem_tsupport fun h1 => hx (tsupport_fderiv_subset ℝ h1)]
      rfl⟩
  have e1 : ∫ x, B (u x) (fderiv ℝ η x w) ∂μ = ∫ x, B (g x) (fderiv ℝ η x w) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport η
    · simp only [(hgu x hx).1]
    · simp only [(hη0 x hx).2, _root_.map_zero]
  have e2 : ∫ x, B (u' x w) (η x) ∂μ = ∫ x, B (g' x w) (η x) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport η
    · simp only [(hgu x hx).2]
    · simp only [(hη0 x hx).1, _root_.map_zero]
  rw [e1, e2]
  -- mollify
  obtain ⟨β, -, -, hβ⟩ := ContDiffBump.exists_seq (V := E) one_pos
  have hsm (k : ℕ) : ContDiff ℝ 1 ((β k).mollify μ g) :=
    ((β k).contDiff_mollify hgi.locallyIntegrable).of_le (by simp)

  have L1 := tendsto_integral_bilin (U := univ) (μ := μ) B.flip hηd hηdc (subset_univ _)
    (fun k => (hsm k).continuous.locallyIntegrable.locallyIntegrableOn univ)
    (hgi.locallyIntegrable.locallyIntegrableOn univ) fun K _ _ =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ContDiffBump.tendsto_lintegral_mollify_sub hβ hgi) (fun _ => zero_le)
        fun k => setLIntegral_le_lintegral _ _
  have hd (k : ℕ) : fderiv ℝ ((β k).mollify μ g) = (β k).mollify μ g' := hg.fderiv_mollify (β k)
  have hdc (k : ℕ) : Continuous ((β k).mollify μ g') :=
    hd k ▸ (hsm k).continuous_fderiv one_ne_zero
  have L2 := tendsto_integral_bilin (U := univ) (μ := μ)
    ((B ∘L ContinuousLinearMap.apply ℝ F w).flip) hη.continuous hηc (subset_univ _)
    (fun k => (hdc k).locallyIntegrable.locallyIntegrableOn univ)
    (hgi'.locallyIntegrable.locallyIntegrableOn univ) fun K _ _ =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ContDiffBump.tendsto_lintegral_mollify_sub hβ hgi') (fun _ => zero_le)
        fun k => setLIntegral_le_lintegral _ _
  refine tendsto_nhds_unique L1 (L2.neg.congr fun k => ?_)
  have cg := (hsm k).continuous
  have h0 : ∫ x, B ((β k).mollify μ g x) (fderiv ℝ η x w) ∂μ =
      -∫ x, B (fderiv ℝ ((β k).mollify μ g) x w) (η x) ∂μ := by
    refine integral_bilinear_fderiv_right_eq_neg_left_of_integrable ?_ ?_ ?_
      (fun x _ => (hsm k).differentiable one_ne_zero x)
      fun x _ => hη.differentiable one_ne_zero x
    · refine (B.continuous₂.comp ((((hsm k).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).prodMk hη.continuous)).integrable_of_hasCompactSupport ?_
      exact hηc.mono fun x hx h0 => hx (by simp [h0])
    · refine (B.continuous₂.comp (cg.prodMk hηd)).integrable_of_hasCompactSupport ?_
      exact hηdc.mono fun x hx h0 => hx (by
        simp [show fderiv ℝ η x w = 0 from h0])
    · refine (B.continuous₂.comp (cg.prodMk hη.continuous)).integrable_of_hasCompactSupport ?_
      exact hηc.mono fun x hx h0 => hx (by simp [h0])
  rw [hd] at h0
  exact h0.symm

omit [NormedSpace ℝ E] in
/-- A continuous bilinear map, applied to a continuous and a locally integrable function. -/
theorem MeasureTheory.LocallyIntegrableOn.bilin_continuous_left [OpensMeasurableSpace E]
    [SecondCountableTopology E] {G₁ G₂ G₃ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
    {μ : Measure E} {U : Set E} {u : E → G₂} (hu : LocallyIntegrableOn u U μ)
    (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃) {f : E → G₁} (hf : Continuous f) :
    LocallyIntegrableOn (fun x => B (f x) (u x)) U μ := by
  intro x hx
  obtain ⟨t, ht, hut⟩ := hu x hx
  set s := {y | ‖f y‖ < ‖f x‖ + 1}
  have hs : IsOpen s := isOpen_lt hf.norm continuous_const
  refine ⟨t ∩ s, inter_mem ht (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds
    (show ‖f x‖ < ‖f x‖ + 1 from lt_add_one _))), ?_⟩
  have hu' : IntegrableOn u (t ∩ s) μ := hut.mono_set inter_subset_left
  refine (hu'.norm.const_mul (‖B‖ * (‖f x‖ + 1))).mono'
    (B.aestronglyMeasurable_comp₂ hf.aestronglyMeasurable hu'.aestronglyMeasurable) ?_
  filter_upwards [ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
    (ae_restrict_mem hs.measurableSet)] with y hy
  refine (B.le_opNorm₂ _ _).trans ?_
  gcongr
  exact le_of_lt hy

/-- **The product rule** for a field `M` of linear maps of class `C¹` and a function with weak
derivative. -/
theorem HasWeakFDeriv.clm_apply [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {u : E → F} {u' : E → E →L[ℝ] F}
    (h : HasWeakFDeriv U u u' μ) {M : E → F →L[ℝ] G} (hM : ContDiff ℝ 1 M) :
    HasWeakFDeriv U (fun x => M x (u x))
      (fun x => M x ∘L u' x + (fderiv ℝ M x).flip (u x)) μ := by
  have hM' := hM.continuous_fderiv one_ne_zero
  have hF : Continuous fun x => (fderiv ℝ M x).flip :=
    (ContinuousLinearMap.flipₗᵢ ℝ E F G).continuous.comp hM'
  have l1 : LocallyIntegrableOn (fun x => M x ∘L u' x) U μ :=
    LocallyIntegrableOn.bilin_continuous_left h.locallyIntegrableOn_deriv
      (ContinuousLinearMap.compL ℝ E F G) hM.continuous
  have l2 : LocallyIntegrableOn (fun x => (fderiv ℝ M x).flip (u x)) U μ :=
    LocallyIntegrableOn.bilin_continuous_left h.locallyIntegrableOn
      (ContinuousLinearMap.id ℝ (F →L[ℝ] E →L[ℝ] G)) hF
  have l3 : LocallyIntegrableOn (fun x => M x (u x)) U μ :=
    LocallyIntegrableOn.bilin_continuous_left h.locallyIntegrableOn
      (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hM.continuous
  refine hasWeakFDeriv_iff_apply.2 ⟨h.isOpen, l3, l1.add l2, fun φ hφ w => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have h1 := h.integral_bilin_fderiv (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).flip (hφ1.smul hM)
    hφ.hasCompactSupport.smul_right ((tsupport_smul_subset_left φ M).trans hφ.tsupport_subset) w
  have h2 (x : E) : fderiv ℝ (φ • M) x w = φ x • fderiv ℝ M x w + fderiv ℝ φ x w • M x := by
    rw [fderiv_smul (hφ1.differentiable one_ne_zero x) (hM.differentiable one_ne_zero x)]
    rfl
  have i1 : Integrable (fun x => φ x • M x (u' x w)) μ :=
    (HasWeakExtDeriv.integrable_smul l1 hφ).apply_continuousLinearMap w
  have i2 : Integrable (fun x => φ x • fderiv ℝ M x w (u x)) μ :=
    (HasWeakExtDeriv.integrable_smul l2 hφ).apply_continuousLinearMap w
  have i3 : Integrable (fun x => fderiv ℝ φ x w • M x (u x)) μ :=
    (l3.integrable_smulRight hφ).apply_continuousLinearMap w
  have h3 : ∫ x, (φ x • fderiv ℝ M x w (u x) + fderiv ℝ φ x w • M x (u x)) ∂μ =
      -∫ x, φ x • M x (u' x w) ∂μ := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h1
    exact (congrArg (fun T : F →L[ℝ] G => T (u x)) (h2 x)).symm
  rw [integral_add i2 i3] at h3
  have h4 : ∫ x, φ x • (M x ∘L u' x + (fderiv ℝ M x).flip (u x)) w ∂μ =
      ∫ x, (φ x • M x (u' x w) + φ x • fderiv ℝ M x w (u x)) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => smul_add _ _ _)
  rw [h4, integral_add i1 i2, eq_neg_iff_add_eq_zero, add_assoc, h3]
  exact add_neg_cancel _

/-! ### The Sobolev space -/

/-- The function `u` belongs to the Sobolev space `H¹` of the whole space, with weak derivative
`u'`: both are in `L²`. -/
structure MemH1 (u : E → F) (u' : E → E →L[ℝ] F) (μ : Measure E) [μ.IsAddHaarMeasure] : Prop where
  /-- `u'` is the weak derivative of `u` on the whole space -/
  hasWeakFDeriv : HasWeakFDeriv univ u u' μ
  /-- `u` is square integrable -/
  memLp : MemLp u 2 μ
  /-- the derivative is square integrable -/
  memLp_deriv : MemLp u' 2 μ

namespace MemH1

variable {μ : Measure E} [μ.IsAddHaarMeasure] {u v : E → F} {u' v' : E → E →L[ℝ] F}

theorem zero : MemH1 (fun _ => (0 : F)) (fun _ => 0) μ :=
  ⟨HasWeakFDeriv.zero isOpen_univ, MemLp.zero', MemLp.zero'⟩

theorem const_smul (h : MemH1 u u' μ) (c : ℝ) :
    MemH1 (fun x => c • u x) (fun x => c • u' x) μ :=
  ⟨h.hasWeakFDeriv.const_smul c, h.memLp.const_smul c, h.memLp_deriv.const_smul c⟩

theorem neg (h : MemH1 u u' μ) : MemH1 (fun x => -u x) (fun x => -u' x) μ :=
  ⟨h.hasWeakFDeriv.neg, h.memLp.neg, h.memLp_deriv.neg⟩

variable [BorelSpace E]

theorem add (h : MemH1 u u' μ) (h' : MemH1 v v' μ) :
    MemH1 (fun x => u x + v x) (fun x => u' x + v' x) μ :=
  ⟨h.hasWeakFDeriv.add h'.hasWeakFDeriv, h.memLp.add h'.memLp, h.memLp_deriv.add h'.memLp_deriv⟩

theorem sub (h : MemH1 u u' μ) (h' : MemH1 v v' μ) :
    MemH1 (fun x => u x - v x) (fun x => u' x - v' x) μ :=
  ⟨h.hasWeakFDeriv.sub h'.hasWeakFDeriv, h.memLp.sub h'.memLp, h.memLp_deriv.sub h'.memLp_deriv⟩

theorem clm_comp [CompleteSpace F] [CompleteSpace G] (T : F →L[ℝ] G) (h : MemH1 u u' μ) :
    MemH1 (fun x => T (u x)) (fun x => T ∘L u' x) μ :=
  ⟨h.hasWeakFDeriv.clm_comp T, T.comp_memLp' h.memLp,
    (ContinuousLinearMap.compL ℝ E F G T).comp_memLp' h.memLp_deriv⟩

theorem congr_ae (h : MemH1 u u' μ) (h1 : u =ᵐ[μ] v) (h2 : u' =ᵐ[μ] v') : MemH1 v v' μ :=
  ⟨h.hasWeakFDeriv.congr_ae (h1.mono fun _ hx _ => hx) (h2.mono fun _ hx _ => hx),
    h.memLp.ae_eq h1, h.memLp_deriv.ae_eq h2⟩

variable [FiniteDimensional ℝ E]

theorem unique [CompleteSpace F] (h : MemH1 u u' μ) (h' : MemH1 u v' μ) : u' =ᵐ[μ] v' :=
  (h.hasWeakFDeriv.unique h'.hasWeakFDeriv).mono fun _ hx => hx (mem_univ _)

/-- Functions of class `C¹` with compact support belong to `H¹`. -/
theorem of_contDiff [CompleteSpace F] (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    MemH1 u (fderiv ℝ u) μ :=
  ⟨HasWeakFDeriv.of_contDiff hu, hu.continuous.memLp_of_hasCompactSupport hc,
    (hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hc.fderiv ℝ)⟩

/-- Mollification maps `H¹` to `H¹`. -/
theorem mollify [CompleteSpace F] (h : MemH1 u u' μ) (β : ContDiffBump (0 : E)) :
    MemH1 (β.mollify μ u) (β.mollify μ u') μ := by
  have hu : LocallyIntegrable u μ := locallyIntegrableOn_univ.1 h.hasWeakFDeriv.locallyIntegrableOn
  refine ⟨?_, β.memLp_mollify one_le_two ENNReal.ofNat_ne_top h.memLp,
    β.memLp_mollify one_le_two ENNReal.ofNat_ne_top h.memLp_deriv⟩
  rw [← h.hasWeakFDeriv.fderiv_mollify β]
  exact HasWeakFDeriv.of_contDiff ((β.contDiff_mollify hu).of_le (by simp))

/-- The product of a function in `H¹` and a bounded function of class `C¹` with bounded
derivative. -/
theorem contDiff_smul (h : MemH1 u u' μ) {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) {A B : ℝ}
    (hA : ∀ x, ‖χ x‖ ≤ A) (hB : ∀ x, ‖fderiv ℝ χ x‖ ≤ B) :
    MemH1 (fun x => χ x • u x) (fun x => (fderiv ℝ χ x).smulRight (u x) + χ x • u' x) μ := by
  refine ⟨h.hasWeakFDeriv.lipschitz_smul hχ.locallyLipschitz.locallyLipschitzOn, ?_,
    MemLp.add ?_ ?_⟩
  · refine h.memLp.of_le_mul (c := A) (hχ.continuous.aestronglyMeasurable.smul
      h.memLp.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)
  · refine h.memLp.of_le_mul (c := B) ((StrongDual.smulRightL ℝ E F).aestronglyMeasurable_comp₂
      (hχ.continuous_fderiv one_ne_zero).aestronglyMeasurable h.memLp.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  · refine h.memLp_deriv.of_le_mul (c := A) (hχ.continuous.aestronglyMeasurable.smul
      h.memLp_deriv.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)

/-- The product of a function in `H¹` and a bounded smooth function with bounded derivative. -/
theorem smooth_smul (h : MemH1 u u' μ) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {A B : ℝ}
    (hA : ∀ x, ‖χ x‖ ≤ A) (hB : ∀ x, ‖fderiv ℝ χ x‖ ≤ B) :
    MemH1 (fun x => χ x • u x) (fun x => (fderiv ℝ χ x).smulRight (u x) + χ x • u' x) μ :=
  h.contDiff_smul (hχ.of_le (by simp)) hA hB

/-- If `u` is in `H¹` then so is `‖u‖`; see `HasWeakFDeriv.norm` for the derivative. -/
theorem norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {u : E → F} {u' : E → E →L[ℝ] F} (h : MemH1 u u' μ) :
    MemH1 (fun x => ‖u x‖) (fun x => ‖u x‖⁻¹ • (innerSL ℝ (u x) ∘L u' x)) μ := by
  refine ⟨h.hasWeakFDeriv.norm, h.memLp.norm, h.memLp_deriv.mono ?_
    (Eventually.of_forall fun x => norm_inv_smul_innerSL_comp_le _ _)⟩
  exact (locallyIntegrableOn_univ.1
    h.hasWeakFDeriv.norm.locallyIntegrableOn_deriv).aestronglyMeasurable

end MemH1

namespace MemH1

variable [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F] {μ : Measure E}
  [μ.IsAddHaarMeasure] {u v : E → F} {u' v' : E → E →L[ℝ] F}

/-- Approximation in `H¹` up to `ε` by a smooth function with compact support. -/
theorem exists_testFunction_eLpNorm_sub_le (h : MemH1 u u' μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ φ : E → F, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ eLpNorm (φ - u) 2 μ ≤ ε ∧
      eLpNorm (fderiv ℝ φ - u') 2 μ ≤ ε := by
  obtain ⟨χ, C, hχ, hχc, hχ1, hχe, -, hdχ⟩ := exists_cutoff_seq E
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hdχ 0 0)
  have hk (k : ℕ) : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hχb (k : ℕ) (x : E) : ‖χ k x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχ1 k x).1]
    exact (hχ1 k x).2
  have hev (x : E) : ∀ᶠ k : ℕ in atTop, χ k x = 1 := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with k hk
    refine hχe k x (hN.trans ?_)
    have : (N : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hw (k : ℕ) := h.smooth_smul (hχ k) (hχb k) (hdχ k)
  -- the cut-off functions converge
  have L1 : Tendsto (fun k => eLpNorm ((fun x => χ k x • u x) - u) 2 μ) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_dominated two_ne_zero ENNReal.ofNat_ne_top
      (b := fun x => ‖u x‖) (fun k => (hw k).memLp.aestronglyMeasurable) h.memLp.norm
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχb k x)
    · exact tendsto_const_nhds.congr' ((hev x).mono fun k hk => by simp only [hk, one_smul])
  have L2 : Tendsto (fun k => eLpNorm ((fun x => (fderiv ℝ (χ k) x).smulRight (u x) +
      χ k x • u' x) - u') 2 μ) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_dominated two_ne_zero ENNReal.ofNat_ne_top
      (b := fun x => C * ‖u x‖ + ‖u' x‖) (fun k => (hw k).memLp_deriv.aestronglyMeasurable)
      ((h.memLp.norm.const_mul C).add h.memLp_deriv.norm)
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        refine mul_le_mul_of_nonneg_right ((hdχ k x).trans ?_) (norm_nonneg _)
        exact div_le_self hC0 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      · rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχb k x)
    · have h1 : Tendsto (fun k : ℕ => (fderiv ℝ (χ k) x).smulRight (u x)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k : ℕ => C / ((k : ℝ) + 1) * ‖u x‖) (fun k => ?_) ?_
        · rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_mul_of_nonneg_right (hdχ k x) (norm_nonneg _)
        · have h2 := ((tendsto_const_div_atTop_nhds_zero_nat C).comp
            (tendsto_add_atTop_nat 1)).mul_const ‖u x‖
          rw [zero_mul] at h2
          refine h2.congr fun k => ?_
          simp
      have h2 : Tendsto (fun k => χ k x • u' x) atTop (𝓝 (u' x)) :=
        tendsto_const_nhds.congr' ((hev x).mono fun k hk => by simp only [hk, one_smul])
      simpa using h1.add h2
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε
  obtain ⟨k, hk1, hk2⟩ := ((L1.eventually (ge_mem_nhds hε2)).and
    (L2.eventually (ge_mem_nhds hε2))).exists
  -- mollify
  obtain ⟨β, -, -, hβ⟩ := ContDiffBump.exists_seq (V := E) one_pos
  have hw0 := hw k
  set w := fun x => χ k x • u x
  set w' := fun x => (fderiv ℝ (χ k) x).smulRight (u x) + χ k x • u' x
  have M1 := ContDiffBump.tendsto_eLpNorm_mollify_sub (μ := μ) hβ one_le_two ENNReal.ofNat_ne_top
    hw0.memLp
  have M2 := ContDiffBump.tendsto_eLpNorm_mollify_sub (μ := μ) hβ one_le_two ENNReal.ofNat_ne_top
    hw0.memLp_deriv
  obtain ⟨j, hj1, hj2⟩ := ((M1.eventually (ge_mem_nhds hε2)).and
    (M2.eventually (ge_mem_nhds hε2))).exists
  have hcs : HasCompactSupport w := (hχc k).smul_right
  refine ⟨(β j).mollify μ w, (β j).contDiff_mollify
    (locallyIntegrableOn_univ.1 hw0.hasWeakFDeriv.locallyIntegrableOn),
    (β j).hasCompactSupport_mollify hcs, ?_, ?_⟩
  · rw [← sub_add_sub_cancel _ w u, ← ENNReal.add_halves ε]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add hj1 hk1)
  · rw [hw0.hasWeakFDeriv.fderiv_mollify, ← sub_add_sub_cancel _ w' u', ← ENNReal.add_halves ε]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add hj2 hk2)

/-- **Density**: every function in `H¹` is a limit of smooth functions with compact support, in `L²`
together with the derivatives. -/
theorem exists_testFunction_seq (h : MemH1 u u' μ) : ∃ φ : ℕ → E → F, (∀ k, ContDiff ℝ ∞ (φ k)) ∧
    (∀ k, HasCompactSupport (φ k)) ∧ Tendsto (fun k => eLpNorm (φ k - u) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fderiv ℝ (φ k) - u') 2 μ) atTop (𝓝 0) := by
  have hε (k : ℕ) : ((k : ℝ≥0∞) + 1)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.2 (by simp)
  have hlim : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    refine (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
    simp
  choose φ h1 h2 h3 h4 using fun k => h.exists_testFunction_eLpNorm_sub_le (hε k)
  exact ⟨φ, h1, h2, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) h3, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) h4⟩

/-- **Integration by parts** in `H¹`, for a bilinear map `B`: `∫ B(u, ∂_w v) = - ∫ B(∂_w u, v)`. -/
theorem integral_bilin_deriv [CompleteSpace G] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (B : F →L[ℝ] G →L[ℝ] H) (h : MemH1 u u' μ) {v : E → G}
    {v' : E → E →L[ℝ] G} (h' : MemH1 v v' μ) (w : E) :
    ∫ x, B (u x) (v' x w) ∂μ = -∫ x, B (u' x w) (v x) ∂μ := by
  obtain ⟨φ, hφ, hφc, hφl, hφl'⟩ := h.exists_testFunction_seq
  obtain ⟨ψ, hψ, hψc, hψl, hψl'⟩ := h'.exists_testFunction_seq
  have mφ (k : ℕ) : MemH1 (φ k) (fderiv ℝ (φ k)) μ := .of_contDiff ((hφ k).of_le (by simp)) (hφc k)
  have mψ (k : ℕ) : MemH1 (ψ k) (fderiv ℝ (ψ k)) μ := .of_contDiff ((hψ k).of_le (by simp)) (hψc k)
  have L1 := tendsto_integral_bilin_of_tendsto_eLpNorm_two B (fun k => (mφ k).memLp) h.memLp
    (fun k => (mψ k).memLp_deriv.clm_apply_const w) (h'.memLp_deriv.clm_apply_const w) hφl
    (tendsto_eLpNorm_clm_apply_const w (fun k => (mψ k).memLp_deriv) h'.memLp_deriv hψl')
  have L2 := tendsto_integral_bilin_of_tendsto_eLpNorm_two B
    (fun k => (mφ k).memLp_deriv.clm_apply_const w) (h.memLp_deriv.clm_apply_const w)
    (fun k => (mψ k).memLp) h'.memLp
    (tendsto_eLpNorm_clm_apply_const w (fun k => (mφ k).memLp_deriv) h.memLp_deriv hφl') hψl
  refine tendsto_nhds_unique L1 (L2.neg.congr fun k => ?_)
  have cφ := (hφ k).continuous
  have cψ := (hψ k).continuous
  have cφ' : Continuous fun x => fderiv ℝ (φ k) x w :=
    ((hφ k).continuous_fderiv (by simp)).clm_apply continuous_const
  have cψ' : Continuous fun x => fderiv ℝ (ψ k) x w :=
    ((hψ k).continuous_fderiv (by simp)).clm_apply continuous_const
  refine (integral_bilinear_fderiv_right_eq_neg_left_of_integrable ?_ ?_ ?_
    (fun x _ => (hφ k).differentiable (by simp) x)
    fun x _ => (hψ k).differentiable (by simp) x).symm
  · refine (B.continuous₂.comp (cφ'.prodMk cψ)).integrable_of_hasCompactSupport ?_
    exact (hψc k).mono fun x hx h0 => hx (by simp [h0])
  · refine (B.continuous₂.comp (cφ.prodMk cψ')).integrable_of_hasCompactSupport ?_
    exact (hφc k).mono fun x hx h0 => hx (by simp [h0])
  · refine (B.continuous₂.comp (cφ.prodMk cψ)).integrable_of_hasCompactSupport ?_
    exact (hφc k).mono fun x hx h0 => hx (by simp [h0])

/-- Integration by parts for the inner product over `ℝ` or `ℂ`. -/
theorem integral_inner_deriv (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    (h : MemH1 u u' μ) (h' : MemH1 v v' μ) (w : E) :
    ∫ x, inner 𝕜 (u x) (v' x w) ∂μ = -∫ x, inner 𝕜 (u' x w) (v x) ∂μ :=
  h.integral_bilin_deriv (innerBilin 𝕜 F) h' w

end MemH1
