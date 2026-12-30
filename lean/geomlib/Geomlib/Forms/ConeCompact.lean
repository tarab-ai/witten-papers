/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.WeakSeq
import Geomlib.Forms.ConeBound
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Count

/-!
# The cone operator maps weakly convergent sequences to convergent ones

For forms with values in a finite-dimensional space the averaged cone operator is a compact operator
in `L^p` over bounded sets. The proof needs no integral kernel: the part of the cone with
`1 - ε ≤ t ≤ 1` has a small norm, and the part with `t ≤ 1 - ε` is bounded in every point, so that
the theorem on dominated convergence applies.

## Main statements

* `tendsto_eLpNorm_coneForm_of_weaklyTendsto`: if `ω_j → 0` weakly in `L^p(L')`, `1 ≤ p < ∞`, then
  `K ω_j → 0` in `L^p(L)`, where `L` is compact and `L'` contains the join of `L` and the carrier of
  the measure.
* `tendsto_eLpNorm_coneForm_sub_of_weaklyTendsto`: the same for a weak limit `ω₀`.
* `enorm_coneFormOn_apply_le`: the bound in one point for the part with `t ≤ 1 - c`.
* `ContinuousAlternatingMap.instFiniteDimensional`: the space of alternating forms on a
  finite-dimensional space with values in a finite-dimensional space is finite-dimensional.

At the end there are two examples: the primitives of an orthonormal sequence in `L²(0, 1)` tend to
zero in `L²`, and for values in a space of infinite dimension the theorem is false.
-/

open MeasureTheory Set Filter Metric
open FormExamples (dt)
open scoped Topology ENNReal NNReal

/-- The alternating forms on a finite-dimensional space with values in a finite-dimensional space
form a finite-dimensional space. -/
instance ContinuousAlternatingMap.instFiniteDimensional {𝕜 E F ι : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] [Finite ι] :
    FiniteDimensional 𝕜 (E [⋀^ι]→L[𝕜] F) := by
  have := Fintype.ofFinite ι
  let A : E [⋀^ι]→L[𝕜] F →ₗ[𝕜] MultilinearMap (RingHom.id 𝕜) (fun _ : ι => E) F :=
    (ContinuousMultilinearMap.toMultilinearMapLinear (R' := 𝕜) (A := 𝕜)).comp
      (ContinuousAlternatingMap.toContinuousMultilinearMapLinear (R := 𝕜))
  refine FiniteDimensional.of_injective A fun α β h => ?_
  ext v
  exact congrArg (fun γ : MultilinearMap (RingHom.id 𝕜) (fun _ : ι => E) F => γ v) h

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
  {ρ : Measure E} [IsProbabilityMeasure ρ] {B L L' : Set E} {μ : Measure E} [μ.IsAddHaarMeasure]
  {S : ℝ≥0} {T : Set ℝ}

/-! ### The bound in one point -/

/-- The bound for one point, for the part of the cone with `t ≤ 1 - c`. -/
theorem isConeBound_dirac (hρ : ρ ≤ S • μ) (hT : MeasurableSet T) {c : ℝ} (hc : 0 < c)
    (hTc : ∀ t ∈ T, t ≤ 1 - c) (x : E) :
    IsConeBound (Measure.dirac x) μ ρ T {x}
      (volume T * ENNReal.ofReal (c ^ Module.finrank ℝ E)⁻¹ * S) := by
  intro g hg
  rw [Measure.restrict_eq_self_of_ae_mem (by simp [ae_dirac_eq]), lintegral_dirac]
  exact lintegral_cone_le_left μ hρ hg hT hc hTc x

/-- **The part of the cone operator with `t ≤ 1 - c` is bounded from `L^p(L')` to the bounded
functions.** -/
theorem enorm_coneFormOn_apply_le (hρ : ρ ≤ S • μ) (hT : MeasurableSet T) (hT0 : ∀ t ∈ T, 0 ≤ t)
    {c : ℝ} (hc : 0 < c) (hTc : ∀ t ∈ T, t ≤ 1 - c) (hL' : MeasurableSet L')
    (hB : ∀ᵐ y ∂ρ, y ∈ B) {x : E} (hx : ∀ y ∈ B, segment ℝ y x ⊆ L') {R : ℝ≥0}
    (hR : ∀ y ∈ B, ‖x - y‖ ≤ R) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F} (hω : AEStronglyMeasurable ω (μ.restrict L')) :
    ‖coneFormOn ρ T ω x‖ₑ ≤ R * (volume T * ENNReal.ofReal (c ^ Module.finrank ℝ E)⁻¹ * S) ^
      (1 / p.toReal) * eLpNorm ω p (μ.restrict L') := by
  have h := (isConeBound_dirac hρ hT hc hTc x).eLpNorm_coneFormOn_le hp hT
    (fun t ht => ⟨hT0 t ht, by linarith [hTc t ht]⟩) (measurableSet_singleton x) hL' hB
    (by simpa using hx) (by simpa using hR) hω
  rwa [Measure.restrict_eq_self_of_ae_mem (by simp [ae_dirac_eq]),
    eLpNorm_dirac _ _ (one_pos.trans_le hp).ne'] at h

/-- The value of `K ω` in one point, for the part of the cone with `t ≤ 1 - c`, as a continuous
linear map on `L^p(L')`. -/
private theorem exists_clm_coneFormOn (hρ : ρ ≤ S • μ) (hT : MeasurableSet T)
    (hT0 : ∀ t ∈ T, 0 ≤ t) {c : ℝ} (hc : 0 < c) (hTc : ∀ t ∈ T, t ≤ 1 - c) (hL' : IsCompact L')
    (hB : ∀ᵐ y ∂ρ, y ∈ B) {x : E} (hx : ∀ y ∈ B, segment ℝ y x ⊆ L') {R : ℝ≥0}
    (hR : ∀ y ∈ B, ‖x - y‖ ≤ R) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ Φ : Lp (E [⋀^Fin (n + 1)]→L[ℝ] F) p (μ.restrict L') →L[ℝ] E [⋀^Fin n]→L[ℝ] F,
      ∀ ω, Φ ω = coneFormOn ρ T ω x := by
  have hT1 : T ⊆ Icc 0 1 := fun t ht => ⟨hT0 t ht, by linarith [hTc t ht]⟩
  have hC := isConeBound_dirac hρ hT hc hTc x
  have hTv : volume T ≠ ⊤ := ((measure_mono hT1).trans_lt (by simp)).ne
  have hC' : volume T * ENNReal.ofReal (c ^ Module.finrank ℝ E)⁻¹ * S ≠ ⊤ := by finiteness
  have hd : (Measure.dirac x).restrict {x} = Measure.dirac x :=
    Measure.restrict_eq_self_of_ae_mem (by simp [ae_dirac_eq])
  have hfin : IsFiniteMeasure (μ.restrict L') := ⟨by simpa using hL'.measure_lt_top⟩
  have hcongr {ω ω' : E → E [⋀^Fin (n + 1)]→L[ℝ] F} (h : ω =ᵐ[μ.restrict L'] ω') :
      coneFormOn ρ T ω x = coneFormOn ρ T ω' x := by
    have h1 := ae_coneIntegrand_congr hC hT hT1 (measurableSet_singleton x) hL'.measurableSet hB
      (by simpa using hx) h
    rw [hd, ae_dirac_eq, eventually_pure] at h1
    exact integral_congr_ae h1
  have hint (ω : Lp (E [⋀^Fin (n + 1)]→L[ℝ] F) p (μ.restrict L')) :
      Integrable (coneIntegrand ω x) (ρ.prod (volume.restrict T)) := by
    have h1 := hC.ae_integrable_coneIntegrand hC' hT hT1 (measurableSet_singleton x)
      hL'.measurableSet hB (by simpa using hx) (by simpa using hR)
      ((Lp.memLp ω).integrable (Fact.out : 1 ≤ p))
    rwa [hd, ae_dirac_eq, eventually_pure] at h1
  let Φ : Lp (E [⋀^Fin (n + 1)]→L[ℝ] F) p (μ.restrict L') →ₗ[ℝ] E [⋀^Fin n]→L[ℝ] F :=
    { toFun := fun ω => coneFormOn ρ T ω x
      map_add' := fun ω ω' => by
        rw [hcongr (Lp.coeFn_add ω ω'), coneFormOn, coneFormOn, coneFormOn,
          ← integral_add (hint ω) (hint ω')]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        change q.2 ^ n • ((ω _ + ω' _).curryLeft) _ = q.2 ^ n • _ + q.2 ^ n • _
        rw [← smul_add]
        rfl
      map_smul' := fun a ω => by
        rw [hcongr (Lp.coeFn_smul a ω), coneFormOn, coneFormOn, RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        dsimp only [coneIntegrand, Pi.smul_apply]
        rw [smul_comm a]
        rfl }
  set M : ℝ≥0∞ := R * (volume T * ENNReal.ofReal (c ^ Module.finrank ℝ E)⁻¹ * S) ^
    (1 / p.toReal) with hM
  have hM' : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC')
  refine ⟨Φ.mkContinuous M.toReal fun ω => ?_, fun ω => rfl⟩
  have h1 := enorm_coneFormOn_apply_le hρ hT hT0 hc hTc hL'.measurableSet hB hx hR
    (Fact.out : 1 ≤ p) (Lp.aestronglyMeasurable ω)
  rw [← hM] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hM' (Lp.eLpNorm_ne_top ω)) h1
  rwa [toReal_eNorm, ENNReal.toReal_mul, ← Lp.norm_def] at h2

/-! ### The theorem -/

/-- In a finite-dimensional space a sequence converges to zero if all linear functionals do. -/
private theorem tendsto_zero_of_forall_clm {W ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {l : Filter ι} {w : ι → W}
    (h : ∀ Λ : W →L[ℝ] ℝ, Tendsto (fun j => Λ (w j)) l (𝓝 0)) : Tendsto w l (𝓝 0) := by
  let e : W ≃L[ℝ] (Fin (Module.finrank ℝ W) → ℝ) := (Module.finBasis ℝ W).equivFunL
  have h1 : Tendsto (fun j => e (w j)) l (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => h ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  simpa [Function.comp_def] using (e.symm.continuous.tendsto 0).comp h1

/-- The part of the theorem with `t ≤ 1 - c`, by dominated convergence. -/
private theorem tendsto_eLpNorm_coneFormOn [FiniteDimensional ℝ F] (hρ : ρ ≤ S • μ)
    (hT : MeasurableSet T) (hT0 : ∀ t ∈ T, 0 ≤ t) {c : ℝ} (hc : 0 < c) (hTc : ∀ t ∈ T, t ≤ 1 - c)
    (hL : IsCompact L) (hL' : IsCompact L') (hB : ∀ᵐ y ∂ρ, y ∈ B)
    (hLL' : ∀ x ∈ L, ∀ y ∈ B, segment ℝ y x ⊆ L') {R : ℝ≥0} (hR : ∀ x ∈ L, ∀ y ∈ B, ‖x - y‖ ≤ R)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    {ω : ℕ → Lp (E [⋀^Fin (n + 1)]→L[ℝ] F) p (μ.restrict L')}
    (hω : ∀ Λ : Lp (E [⋀^Fin (n + 1)]→L[ℝ] F) p (μ.restrict L') →L[ℝ] ℝ,
      Tendsto (fun j => Λ (ω j)) atTop (𝓝 0)) {C : ℝ≥0} (hωC : ∀ j, ‖ω j‖ₑ ≤ C)
    (hm : ∀ j, AEStronglyMeasurable (coneFormOn ρ T (ω j)) (μ.restrict L)) :
    Tendsto (fun j => eLpNorm (coneFormOn ρ T (ω j)) p (μ.restrict L)) atTop (𝓝 0) := by
  have hp : 1 ≤ p := Fact.out
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp).ne' hp'
  have hTv : volume T ≠ ⊤ := ((measure_mono (t := Icc 0 1) fun t ht =>
    ⟨hT0 t ht, by linarith [hTc t ht]⟩).trans_lt (by simp)).ne
  have hC' : volume T * ENNReal.ofReal (c ^ Module.finrank ℝ E)⁻¹ * S ≠ ⊤ := by finiteness
  set M : ℝ≥0∞ := R * (volume T * ENNReal.ofReal (c ^ Module.finrank ℝ E)⁻¹ * S) ^
    (1 / p.toReal) with hM
  have hM' : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC')
  -- convergence in every point
  have h1 : ∀ x ∈ L, Tendsto (fun j => coneFormOn ρ T (ω j) x) atTop (𝓝 0) := by
    intro x hx
    obtain ⟨Φ, hΦ⟩ := exists_clm_coneFormOn (n := n) (F := F) hρ hT hT0 hc hTc hL' hB (hLL' x hx)
      (hR x hx) (p := p)
    refine tendsto_zero_of_forall_clm fun Λ => ?_
    simpa only [ContinuousLinearMap.comp_apply, hΦ] using hω (Λ.comp Φ)
  -- the bound
  have h2 : ∀ x ∈ L, ∀ j, ‖coneFormOn ρ T (ω j) x‖ₑ ≤ M * C := fun x hx j =>
    (enorm_coneFormOn_apply_le hρ hT hT0 hc hTc hL'.measurableSet hB (hLL' x hx) (hR x hx) hp
      (Lp.aestronglyMeasurable (ω j))).trans
        (mul_le_mul_right (by simpa [Lp.eNorm_def] using hωC j) _)
  have h3 : Tendsto (fun j => ∫⁻ x in L, ‖coneFormOn ρ T (ω j) x‖ₑ ^ p.toReal ∂μ) atTop
      (𝓝 (∫⁻ _ in L, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => (M * C) ^ p.toReal)
      (fun j => (hm j).eNorm.pow_const _) (fun j => ?_) ?_ ?_
    · filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
      exact ENNReal.rpow_le_rpow (h2 x hx j) hp0.le
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le
        (ENNReal.mul_ne_top hM' ENNReal.coe_ne_top)) hL.measure_lt_top.ne
    · filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
      have h4 := ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto _).comp
        ((continuous_eNorm.tendsto _).comp (h1 x hx))
      simpa [ENNReal.zero_rpow_of_pos hp0, Function.comp_def] using h4
  have h4 := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto _).comp h3
  rw [lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)] at h4
  refine h4.congr fun j => ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (one_pos.trans_le hp).ne' hp' (hm j)]
  rfl

/-- **The averaged cone operator maps weakly convergent sequences to convergent ones**, in `L^p`,
`1 ≤ p < ∞`, for forms with values in a finite-dimensional space. The set `L'` contains the join of
`L` and the carrier `B` of the measure `ρ`. -/
theorem tendsto_eLpNorm_coneForm_of_weaklyTendsto [FiniteDimensional ℝ F] (hρ : ρ ≤ S • μ)
    (hBc : IsCompact B) (hB : ∀ᵐ y ∂ρ, y ∈ B) (hL : IsCompact L) (hL' : IsCompact L')
    (hLL' : convexJoin ℝ B L ⊆ L') {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    {ω : ℕ → Lp (E [⋀^Fin (n + 1)]→L[ℝ] F) p (μ.restrict L')}
    (hω : ∀ Λ : Lp (E [⋀^Fin (n + 1)]→L[ℝ] F) p (μ.restrict L') →L[ℝ] ℝ,
      Tendsto (fun j => Λ (ω j)) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (coneForm ρ (ω j)) p (μ.restrict L)) atTop (𝓝 0) := by
  have := FiniteDimensional.proper_real E
  have hp : 1 ≤ p := Fact.out
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp).ne' hp'
  have hfin : IsFiniteMeasure (μ.restrict L') := ⟨by simpa using hL'.measure_lt_top⟩
  have hseg : ∀ x ∈ L, ∀ y ∈ B, segment ℝ y x ⊆ L' := fun x hx y hy z hz =>
    hLL' (mem_convexJoin.2 ⟨y, hy, x, hx, hz⟩)
  obtain ⟨R, hR⟩ := (hL.prod hBc).exists_bound_of_continuousOn (f := fun q : E × E => q.1 - q.2)
    (by fun_prop)
  replace hR : ∀ x ∈ L, ∀ y ∈ B, ‖x - y‖ ≤ R.toNNReal := fun x hx y hy =>
    (hR (x, y) ⟨hx, hy⟩).trans (Real.le_coe_toNNReal R)
  generalize R.toNNReal = R at hR
  -- the sequence is bounded
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ j, ‖ω j‖ₑ ≤ C := by
    obtain ⟨C, hC⟩ := banach_steinhaus (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
      (g := fun j => NormedSpace.inclusionInDoubleDual ℝ _ (ω j)) fun Λ => by
        obtain ⟨C, hC⟩ := (hω Λ).norm.bddAbove_range
        exact ⟨C, fun j => hC ⟨j, rfl⟩⟩
    refine ⟨C.toNNReal, fun j => ?_⟩
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    exact ((NormedSpace.inclusionInDoubleDualLi ℝ).norm_map (ω j)).symm.trans_le (hC j)
  -- the estimate with a parameter `ε`
  have key : ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∃ a : ℕ → ℝ≥0∞, Tendsto a atTop (𝓝 0) ∧ ∀ j,
      eLpNorm (coneForm ρ (ω j)) p (μ.restrict L) ≤
        a j + R * (ENNReal.ofReal ε * 2 ^ Module.finrank ℝ E) ^ (1 / p.toReal) * C := by
    intro ε hε
    have hU : Icc (0 : ℝ) 1 = Icc 0 (1 - ε) ∪ Ioc (1 - ε) 1 :=
      (Icc_union_Ioc_eq_Icc (by linarith [hε.2]) (by linarith [hε.1])).symm
    have hρU : ρ.prod (volume.restrict (Icc (0 : ℝ) 1)) =
        ρ.prod (volume.restrict (Icc 0 (1 - ε))) + ρ.prod (volume.restrict (Ioc (1 - ε) 1)) := by
      have hd : Disjoint (Icc 0 (1 - ε)) (Ioc (1 - ε) 1) :=
        Set.disjoint_left.2 fun t h1 h2 => absurd h1.2 (not_le.2 h2.1)
      rw [hU, Measure.restrict_union hd measurableSet_Ioc, Measure.prod_add]
    have hC1 : IsConeBound μ μ ρ (Icc 0 (1 - ε)) L (2 ^ Module.finrank ℝ E * (1 + S * μ L)) :=
      fun g hg => (lintegral_mono fun x => lintegral_mono' (by
        rw [hρU]
        exact Measure.le_add_right le_rfl) le_rfl).trans (isConeBound_Icc hρ L g hg)
    have hC2 : IsConeBound μ μ ρ (Ioc (1 - ε) 1) L (ENNReal.ofReal ε * 2 ^ Module.finrank ℝ E) := by
      intro g hg
      refine (setLIntegral_le_lintegral _ _).trans ((lintegral_cone_le_right μ ρ hg
        measurableSet_Ioc (c := 1 / 2) (by norm_num)
          fun t ht => by linarith [ht.1, hε.2]).trans (le_of_eq ?_))
      rw [Real.volume_Ioc, one_div, inv_pow, inv_inv, ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, sub_sub_cancel]
    have hT1 : Icc 0 (1 - ε) ⊆ Icc (0 : ℝ) 1 := hU ▸ subset_union_left
    have hT2 : Ioc (1 - ε) 1 ⊆ Icc (0 : ℝ) 1 := hU ▸ subset_union_right
    have hm (j : ℕ) := aestronglyMeasurable_coneFormOn hC1 measurableSet_Icc hT1 hL.measurableSet
      hL'.measurableSet hB hseg (Lp.aestronglyMeasurable (ω j))
    refine ⟨fun j => eLpNorm (coneFormOn ρ (Icc 0 (1 - ε)) (ω j)) p (μ.restrict L), ?_, fun j => ?_⟩
    · exact tendsto_eLpNorm_coneFormOn hρ measurableSet_Icc (fun t ht => ht.1) hε.1
        (fun t ht => ht.2) hL hL' hB hseg hR hp' hω hC hm
    · have h1 : coneForm ρ (ω j) =ᵐ[μ.restrict L]
          coneFormOn ρ (Icc 0 (1 - ε)) (ω j) + coneFormOn ρ (Ioc (1 - ε) 1) (ω j) := by
        filter_upwards [ae_integrable_coneIntegrand hρ hBc hB hL (((Lp.memLp (ω j)).integrable
          hp).mono_measure (Measure.restrict_mono hLL' le_rfl))] with x hx
        rw [Pi.add_apply, coneForm, coneFormOn, coneFormOn, coneFormOn, ← integral_add_measure,
          hρU]
        · exact hx.mono_measure (by rw [hρU]; exact Measure.le_add_right le_rfl)
        · exact hx.mono_measure (by rw [hρU]; exact Measure.le_add_left le_rfl)
      rw [eLpNorm_congr_ae h1]
      refine (eLpNorm_add_le hp).trans (add_le_add le_rfl ?_)
      refine (hC2.eLpNorm_coneFormOn_le hp measurableSet_Ioc hT2 hL.measurableSet
        hL'.measurableSet hB hseg hR (Lp.aestronglyMeasurable (ω j))).trans
        (mul_le_mul_right ?_ _)
      simpa [Lp.eNorm_def] using hC j
  -- the second term tends to zero with `ε`
  have h1 : Tendsto (fun ε : ℝ => R * (ENNReal.ofReal ε * 2 ^ Module.finrank ℝ E) ^
      (1 / p.toReal) * C) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * 2 ^ Module.finrank ℝ E) (𝓝[>] 0) (𝓝 0) := by
      have h3 := ENNReal.Tendsto.mul_const (b := 2 ^ Module.finrank ℝ E)
        ((ENNReal.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))) (Or.inr (by simp))
      simpa using h3
    have h3 := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto _).comp h2
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at h3
    have h4 := ENNReal.Tendsto.mul_const (b := C) (ENNReal.Tendsto.const_mul (a := R) h3
      (Or.inr ENNReal.coe_ne_top)) (Or.inr ENNReal.coe_ne_top)
    simpa using h4
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨ε, h2, h3⟩ := ((ENNReal.tendsto_nhds_zero.1 h1 _ hδ2).and
    (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨a, ha, h4⟩ := key ε h3
  filter_upwards [ENNReal.tendsto_nhds_zero.1 ha _ hδ2] with j hj
  exact (h4 j).trans ((add_le_add hj h2).trans_eq (ENNReal.add_halves δ))

/-- **The cone operator maps weakly convergent sequences to convergent ones**: if `ω_j → ω₀` weakly
in `L^p(L')`, then `K ω_j → K ω₀` in `L^p(L)`. -/
theorem tendsto_eLpNorm_coneForm_sub_of_weaklyTendsto [FiniteDimensional ℝ F] (hρ : ρ ≤ S • μ)
    (hBc : IsCompact B) (hB : ∀ᵐ y ∂ρ, y ∈ B) (hL : IsCompact L) (hL' : IsCompact L')
    (hLL' : convexJoin ℝ B L ⊆ L') {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    {ω : ℕ → Lp (E [⋀^Fin (n + 1)]→L[ℝ] F) p (μ.restrict L')}
    {ω₀ : Lp (E [⋀^Fin (n + 1)]→L[ℝ] F) p (μ.restrict L')}
    (hω : ∀ Λ : Lp (E [⋀^Fin (n + 1)]→L[ℝ] F) p (μ.restrict L') →L[ℝ] ℝ,
      Tendsto (fun j => Λ (ω j)) atTop (𝓝 (Λ ω₀))) :
    Tendsto (fun j => eLpNorm (coneForm ρ (ω j) - coneForm ρ ω₀) p (μ.restrict L)) atTop
      (𝓝 0) := by
  have hfin : IsFiniteMeasure (μ.restrict L') := ⟨by simpa using hL'.measure_lt_top⟩
  have h1 := tendsto_eLpNorm_coneForm_of_weaklyTendsto (ω := fun j => ω j - ω₀) hρ hBc hB hL hL'
    hLL' hp' fun Λ => by simpa using (hω Λ).sub_const (Λ ω₀)
  refine h1.congr fun j => eLpNorm_congr_ae ?_
  have hi (α : Lp (E [⋀^Fin (n + 1)]→L[ℝ] F) p (μ.restrict L')) :=
    ae_integrable_coneIntegrand hρ hBc hB hL (((Lp.memLp α).integrable
      (Fact.out : 1 ≤ p)).mono_measure (Measure.restrict_mono hLL' le_rfl))
  filter_upwards [hi (ω j), hi ω₀, ae_coneIntegrand_congr (isConeBound_Icc hρ L) measurableSet_Icc
    subset_rfl hL.measurableSet hL'.measurableSet hB
    (fun x hx y hy => (segment_subset_convexJoin hy hx).trans hLL') (Lp.coeFn_sub (ω j) ω₀)]
    with x h2 h3 h4
  rw [Pi.sub_apply, ← coneForm_sub_apply h2 h3]
  exact integral_congr_ae h4

/-! ### Examples -/

/-- The uniform measure on the interval `[0, 1]`. -/
private noncomputable def unif : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

private theorem unif_le : unif ≤ (1 : ℝ≥0) • volume := by
  rw [one_smul]
  exact Measure.restrict_le_self

/-- The primitives of the members of an orthonormal sequence in `L²(0, 1)` tend to zero in `L²`. -/
example (g : ℕ → Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) (hg : Orthonormal ℝ g) :
    Tendsto (fun j => eLpNorm (coneForm unif fun t => g j t • dt) 2 (volume.restrict (Icc 0 1)))
      atTop (𝓝 0) := by
  let A := (ContinuousLinearMap.toSpanSingleton ℝ dt).compLpL 2 (volume.restrict (Icc (0 : ℝ) 1))
  have h1 : convexJoin ℝ (Icc 0 1) (Icc 0 1) ⊆ Icc (0 : ℝ) 1 := fun z hz => by
    obtain ⟨y, hy, x, hx, hz⟩ := mem_convexJoin.1 hz
    exact (convex_Icc 0 1).segment_subset hy hx hz
  have h2 := tendsto_eLpNorm_coneForm_of_weaklyTendsto unif_le isCompact_Icc
    (ae_restrict_mem measurableSet_Icc) isCompact_Icc isCompact_Icc h1 ENNReal.ofNat_ne_top
    (ω := fun j => A (g j)) fun Λ => by
      simpa [Nat.cofinite_eq_atTop] using
        weaklyTendsto_iff_forall_dual.1 hg.weaklyTendsto_zero (Λ.comp A)
  refine h2.congr fun j => eLpNorm_congr_ae ?_
  have h3 := (ContinuousLinearMap.toSpanSingleton ℝ dt).coeFn_compLpL (g j)
  exact (ae_coneIntegrand_congr (isConeBound_Icc unif_le (Icc 0 1)) measurableSet_Icc subset_rfl
    measurableSet_Icc measurableSet_Icc (ae_restrict_mem measurableSet_Icc)
    (fun x hx y hy => (convex_Icc 0 1).segment_subset hy hx) h3).mono fun x hx =>
      integral_congr_ae hx

/-- **For values in a space of infinite dimension the theorem is false.** The constant forms
`e_j dt`, with an orthonormal sequence `e_j` in a Hilbert space, converge weakly to zero in `L²`,
but the norm of `K (e_j dt) = (x - 1 / 2) e_j` in `L²` does not depend on `j` and is not zero. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {e : ℕ → H}
    (he : Orthonormal ℝ e) :
    ∃ ω : ℕ → Lp (ℝ [⋀^Fin 1]→L[ℝ] H) 2 (volume.restrict (Icc (0 : ℝ) 1)),
      (∀ Λ : Lp (ℝ [⋀^Fin 1]→L[ℝ] H) 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ,
        Tendsto (fun j => Λ (ω j)) atTop (𝓝 0)) ∧
      ¬ Tendsto (fun j => eLpNorm (coneForm unif (ω j)) 2 (volume.restrict (Icc 0 1)))
        atTop (𝓝 0) := by
  -- the constant form `v dt`
  let V : H →L[ℝ] ℝ [⋀^Fin 1]→L[ℝ] H :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ) (F := H)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.toSpanSingletonLIE ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
  have hV (v : H) (x : ℝ) : ‖(V v).curryLeft x‖ = |x| * ‖v‖ := by
    have h1 : (V v).curryLeft x = ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (x • v) := by
      ext
      rfl
    rw [h1, ContinuousAlternatingMap.norm_constOfIsEmpty, norm_smul, Real.norm_eq_abs]
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine ⟨fun j => Lp.constL 2 (volume.restrict (Icc (0 : ℝ) 1)) ℝ (V (e j)), fun Λ => ?_,
    fun h => ?_⟩
  · simpa [Nat.cofinite_eq_atTop] using weaklyTendsto_iff_forall_dual.1 he.weaklyTendsto_zero
      (Λ.comp ((Lp.constL 2 (volume.restrict (Icc (0 : ℝ) 1)) ℝ).comp V))
  · have h1 (j : ℕ) : eLpNorm (coneForm unif (Lp.constL 2 (volume.restrict (Icc (0 : ℝ) 1)) ℝ
        (V (e j)))) 2 (volume.restrict (Icc 0 1)) =
        eLpNorm (fun x : ℝ => x - 1 / 2) 2 (volume.restrict (Icc 0 1)) := by
      have hm := aestronglyMeasurable_coneFormOn (isConeBound_Icc unif_le (Icc 0 1))
        measurableSet_Icc subset_rfl measurableSet_Icc measurableSet_Icc
        (ae_restrict_mem measurableSet_Icc)
        (fun x hx y hy => (convex_Icc 0 1).segment_subset hy hx) (Lp.aestronglyMeasurable
          (Lp.constL 2 (volume.restrict (Icc (0 : ℝ) 1)) ℝ (V (e j))))
      refine eLpNorm_congr_norm_ae hm (by fun_prop) ?_
      filter_upwards [ae_coneIntegrand_congr (isConeBound_Icc unif_le (Icc 0 1)) measurableSet_Icc
        subset_rfl measurableSet_Icc measurableSet_Icc (ae_restrict_mem measurableSet_Icc)
        (fun x hx y hy => (convex_Icc 0 1).segment_subset hy hx)
        (Lp.coeFn_const 2 _ (V (e j)))] with x hx
      have h2 : ∫ y, y ∂unif = 1 / 2 := by
        rw [unif, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          integral_id]
        norm_num
      have h3 := coneForm_const (ρ := unif)
        ((continuous_id.integrableOn_Icc (a := (0 : ℝ)) (b := 1))) (V (e j)) x
      rw [h2] at h3
      have h4 : coneForm unif (Lp.constL 2 (volume.restrict (Icc (0 : ℝ) 1)) ℝ (V (e j))) x =
          coneForm unif (fun _ => V (e j)) x := integral_congr_ae hx
      rw [h4, h3, norm_smul, hV, he.1 j]
      simp
    simp only [h1] at h
    have h2 := tendsto_nhds_unique tendsto_const_nhds h
    rw [eLpNorm_eq_zero_iff two_ne_zero] at h2
    have h3 : ∀ᵐ x : ℝ ∂(volume.restrict (Icc 0 1)), x ≠ 1 / 2 :=
      ae_restrict_of_ae (by simp [ae_iff])
    have : (ae (volume.restrict (Icc (0 : ℝ) 1))).NeBot := ae_restrict_neBot.2 (by simp)
    obtain ⟨x, hx, hx'⟩ := (h2.and h3).exists
    exact hx' (sub_eq_zero.1 hx)
