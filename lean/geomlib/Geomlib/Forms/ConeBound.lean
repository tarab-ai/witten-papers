/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Cone
import Geomlib.Forms.Examples
import Geomlib.Sobolev.MemH1

/-!
# Bounds for the averaged cone operator

Let `μ` be a Haar measure on a finite-dimensional space of dimension `m`, and `ρ ≤ S • μ` a
probability measure with the compact carrier `B`. The averaged cone operator `K = coneForm ρ` is
bounded in `L^p`, `1 ≤ p ≤ ∞`. The reason is a change of variables in `z = y + t (x - y)`: for
`t ≥ 1 / 2` the point `x` is replaced by `z`, with the factor `t ^ m ≥ 2 ^ (-m)`, and for
`t ≤ 1 / 2` the point `y`, with the factor `(1 - t) ^ m`. By approximation with smooth forms the
homotopy formula holds for the weak exterior derivative.

## Main statements

* `eLpNorm_coneForm_le_of_convex`: `‖K ω‖_p ≤ R (2 ^ m (1 + S μ(D))) ^ (1 / p) ‖ω‖_p` on a convex
  set `D` of diameter at most `R`.
* `exists_eLpNorm_coneForm_le`: the bound on a compact set.
* `HasWeakExtDeriv.coneForm`: if `d ω = η` weakly on the convex open set `D`, in positive degree,
  then `d (K ω) = ω - K η` weakly on `D`.
* `HasWeakExtDeriv.ae_eq_integral_add_coneForm`: `f = ∫ f dρ + K (d f)` in degree zero.
* `HasWeakExtDeriv.exists_primitive_of_convex`, `HasWeakExtDeriv.exists_primitive_ball`: Poincaré's
  lemma for weakly closed forms, with an estimate on balls.
* `HasWeakExtDeriv.exists_ae_eq_const_of_convex`: closed functions on a convex set are constant.
* `HasWeakExtDeriv.exists_contDiff_seq`: approximation by smooth forms on a compact set.
* `IsConeBound`: the property of the measures from which the bounds follow; it is stated with an
  arbitrary measure in the variable `x`, so that it includes pointwise bounds.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
  {ρ : Measure E} [IsProbabilityMeasure ρ] {B D : Set E} {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F}

/-! ### The change of variables -/

theorem lintegral_comp_smul_add (μ : Measure E) [μ.IsAddHaarMeasure] {g : E → ℝ≥0∞}
    (hg : Measurable g) {c t : ℝ} (hc : 0 < c) (ht : c ≤ t) (a : E) :
    ∫⁻ x, g (t • x + a) ∂μ ≤ ENNReal.ofReal (c ^ Module.finrank ℝ E)⁻¹ * ∫⁻ x, g x ∂μ := by
  have ht0 : 0 < t := hc.trans_le ht
  have h1 : ∫⁻ x, g (t • x + a) ∂μ = ∫⁻ x, g (x + a) ∂(Measure.map (t • ·) μ) :=
    (lintegral_map (hg.comp (measurable_id.add_const a)) (measurable_const_smul t)).symm
  rw [h1, Measure.map_addHaar_smul μ ht0.ne', lintegral_smul_measure,
    lintegral_add_right_eq_self, smul_eq_mul, abs_of_pos (by positivity)]
  gcongr

/-- The mean over `y` and `t ≥ c`, where `x` is integrated for the Haar measure. -/
theorem lintegral_cone_le_right (μ : Measure E) [μ.IsAddHaarMeasure] (ρ : Measure E)
    [IsProbabilityMeasure ρ] {g : E → ℝ≥0∞} (hg : Measurable g) {T : Set ℝ} (hT : MeasurableSet T)
    {c : ℝ} (hc : 0 < c) (hTc : ∀ t ∈ T, c ≤ t) :
    ∫⁻ x, ∫⁻ p, g (p.1 + p.2 • (x - p.1)) ∂(ρ.prod (volume.restrict T)) ∂μ ≤
      volume T * ENNReal.ofReal (c ^ Module.finrank ℝ E)⁻¹ * ∫⁻ x, g x ∂μ := by
  have hm : Measurable (Function.uncurry fun (x : E) (p : E × ℝ) => g (p.1 + p.2 • (x - p.1))) :=
    hg.comp (by fun_prop)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h1 : ∀ᵐ p ∂(ρ.prod (volume.restrict T)), ∫⁻ x, g (p.1 + p.2 • (x - p.1)) ∂μ ≤
      ENNReal.ofReal (c ^ Module.finrank ℝ E)⁻¹ * ∫⁻ x, g x ∂μ := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hT)] with p hp
    refine (le_of_eq ?_).trans (lintegral_comp_smul_add μ hg hc (hTc _ hp) (p.1 - p.2 • p.1))
    refine lintegral_congr fun x => congrArg g ?_
    module
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const, mul_comm (_ * _), ← mul_assoc]
  gcongr
  rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, Measure.restrict_apply_univ]

/-- The mean over `y` and `t ≤ 1 - c` for one point `x`, if the measure `ρ` is at most `S • μ`. -/
theorem lintegral_cone_le_left (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : Measure E}
    [IsProbabilityMeasure ρ] {S : ℝ≥0} (hρ : ρ ≤ S • μ) {g : E → ℝ≥0∞} (hg : Measurable g)
    {T : Set ℝ} (hT : MeasurableSet T) {c : ℝ} (hc : 0 < c) (hTc : ∀ t ∈ T, t ≤ 1 - c) (x : E) :
    ∫⁻ p, g (p.1 + p.2 • (x - p.1)) ∂(ρ.prod (volume.restrict T)) ≤
      volume T * ENNReal.ofReal (c ^ Module.finrank ℝ E)⁻¹ * S * ∫⁻ x, g x ∂μ := by
  have hm : Measurable (fun p : E × ℝ => g (p.1 + p.2 • (x - p.1))) := hg.comp (by fun_prop)
  rw [lintegral_prod_symm _ hm.aemeasurable]
  have h1 : ∀ᵐ t ∂(volume.restrict T), ∫⁻ y, g (y + t • (x - y)) ∂ρ ≤
      S * (ENNReal.ofReal (c ^ Module.finrank ℝ E)⁻¹ * ∫⁻ x, g x ∂μ) := by
    filter_upwards [ae_restrict_mem hT] with t ht
    refine (lintegral_mono' hρ le_rfl).trans ?_
    rw [lintegral_smul_measure]
    refine mul_le_mul_right ((le_of_eq ?_).trans
      (lintegral_comp_smul_add μ hg hc (t := 1 - t) (by linarith [hTc t ht]) (t • x))) _
    refine lintegral_congr fun y => congrArg g ?_
    module
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact le_of_eq (by ring)

/-- **The change of variables for the whole cone.** -/
theorem lintegral_cone_le (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : Measure E}
    [IsProbabilityMeasure ρ] {S : ℝ≥0} (hρ : ρ ≤ S • μ) {g : E → ℝ≥0∞} (hg : Measurable g)
    (L : Set E) :
    ∫⁻ x in L, ∫⁻ p, g (p.1 + p.2 • (x - p.1)) ∂(ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) ∂μ ≤
      2 ^ Module.finrank ℝ E * (1 + S * μ L) * ∫⁻ x, g x ∂μ := by
  have hm : Measurable (Function.uncurry fun (x : E) (p : E × ℝ) => g (p.1 + p.2 • (x - p.1))) :=
    hg.comp (by fun_prop)
  have h1 : volume.restrict (Icc (0 : ℝ) 1) =
      volume.restrict (Ico (0 : ℝ) (1 / 2)) + volume.restrict (Icc (1 / 2 : ℝ) 1) := by
    rw [← Ico_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine Measure.restrict_union ?_ measurableSet_Icc
    exact Set.disjoint_left.2 fun t h1 h2 => absurd h1.2 (not_lt.2 h2.1)
  have h2 : ENNReal.ofReal ((1 / 2 : ℝ) ^ Module.finrank ℝ E)⁻¹ = 2 ^ Module.finrank ℝ E := by
    rw [one_div, inv_pow, inv_inv, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have h3 : volume (Ico (0 : ℝ) (1 / 2)) ≤ 1 := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  have h4 : volume (Icc (1 / 2 : ℝ) 1) ≤ 1 := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  have h5 (x : E) := lintegral_cone_le_left μ hρ hg (measurableSet_Ico (a := (0 : ℝ)) (b := 1 / 2))
    (c := 1 / 2) (by norm_num) (fun t ht => by linarith [ht.2]) x
  have h6 := lintegral_cone_le_right μ ρ hg (measurableSet_Icc (a := (1 / 2 : ℝ)) (b := 1))
    (c := 1 / 2) (by norm_num) (fun t ht => ht.1)
  rw [h2] at h5 h6
  simp only [h1, Measure.prod_add, lintegral_add_measure]
  have h7 : Measurable fun x => ∫⁻ p, g (p.1 + p.2 • (x - p.1))
      ∂(ρ.prod (volume.restrict (Ico (0 : ℝ) (1 / 2)))) := Measurable.lintegral_prod_right hm
  rw [lintegral_add_left h7]
  calc _ ≤ ∫⁻ _ in L, 1 * 2 ^ Module.finrank ℝ E * S * ∫⁻ x, g x ∂μ ∂μ +
        1 * 2 ^ Module.finrank ℝ E * ∫⁻ x, g x ∂μ := by
        refine add_le_add (lintegral_mono fun x => (h5 x).trans (by gcongr))
          ((setLIntegral_le_lintegral _ _).trans (h6.trans (by gcongr)))
    _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        ring

/-! ### Bounds in `L^p` -/

section bounds

variable {κ μ : Measure E} {T : Set ℝ} {L L' : Set E} {C : ℝ≥0∞}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem enorm_coneIntegrand_le {R : ℝ≥0} {x : E} {p : E × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1)
    (hR : ‖x - p.1‖ ≤ R) :
    ‖coneIntegrand ω x p‖ₑ ≤ R * ‖ω (p.1 + p.2 • (x - p.1))‖ₑ := by
  have h1 : ‖coneIntegrand ω x p‖ ≤ R * ‖ω (p.1 + p.2 • (x - p.1))‖ := by
    rw [coneIntegrand, norm_smul, norm_pow, Real.norm_of_nonneg hp.1]
    calc p.2 ^ n * ‖(ω (p.1 + p.2 • (x - p.1))).curryLeft (x - p.1)‖
        ≤ 1 * (‖(ω (p.1 + p.2 • (x - p.1))).curryLeft‖ * ‖x - p.1‖) :=
          mul_le_mul (pow_le_one₀ hp.1 hp.2) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            zero_le_one
      _ = ‖ω (p.1 + p.2 • (x - p.1))‖ * ‖x - p.1‖ := by
          rw [one_mul, ContinuousAlternatingMap.norm_curryLeft]
      _ ≤ _ := by rw [mul_comm]; gcongr
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul R.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem stronglyMeasurable_apply {G E' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {A : E → E' →L[ℝ] G} {X : E → E'}
    (hA : StronglyMeasurable A) (hX : StronglyMeasurable X) :
    StronglyMeasurable fun q => A q (X q) :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_stronglyMeasurable (hA.prodMk hX)

private theorem stronglyMeasurable_coneIntegrand (hω : StronglyMeasurable ω) :
    StronglyMeasurable (Function.uncurry (coneIntegrand ω)) := by
  have h1 : StronglyMeasurable fun q : E × E × ℝ => ω (q.2.1 + q.2.2 • (q.1 - q.2.1)) :=
    hω.comp_measurable (by fun_prop)
  have h2 : StronglyMeasurable fun q : E × E × ℝ => q.1 - q.2.1 :=
    Continuous.stronglyMeasurable (by fun_prop)
  have h3 : StronglyMeasurable fun q : E × E × ℝ => q.2.2 ^ n :=
    Continuous.stronglyMeasurable (by fun_prop)
  have h4 : StronglyMeasurable fun q : E × E × ℝ => (ω (q.2.1 + q.2.2 • (q.1 - q.2.1))).curryLeft :=
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := F)
      (n := n)).continuous.comp_stronglyMeasurable h1
  exact h3.smul (stronglyMeasurable_apply h4 h2)

/-- `IsConeBound κ μ ρ T L C`: the mean over `(y, t)`, `t ∈ T`, of `g (y + t (x - y))`, integrated
over `x ∈ L` for the measure `κ`, is at most `C ∫ g dμ`. Two cases are used: `κ = μ`, for bounds in
`L^p`, and the Dirac measure `κ` in one point, for pointwise bounds. -/
def IsConeBound (κ μ ρ : Measure E) (T : Set ℝ) (L : Set E) (C : ℝ≥0∞) : Prop :=
  ∀ g : E → ℝ≥0∞, Measurable g → ∫⁻ x in L, ∫⁻ p, g (p.1 + p.2 • (x - p.1))
    ∂(ρ.prod (volume.restrict T)) ∂κ ≤ C * ∫⁻ x, g x ∂μ

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure ρ] in
private theorem ae_mem_of_segment (hT : MeasurableSet T) (hT1 : T ⊆ Icc 0 1)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) (hLL' : ∀ x ∈ L, ∀ y ∈ B, segment ℝ y x ⊆ L') {x : E} (hx : x ∈ L) :
    ∀ᵐ p ∂(ρ.prod (volume.restrict T)), p.1 ∈ B ∧ p.2 ∈ T ∧ p.1 + p.2 • (x - p.1) ∈ L' := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hT)] with p h1 h2
  refine ⟨h1, h2, hLL' x hx _ h1 ?_⟩
  rw [segment_eq_image']
  exact ⟨p.2, hT1 h2, rfl⟩

/-- The integrand changes only on a null set, for almost every `x ∈ L`, if the form is changed on a
null set of `L'`. -/
theorem ae_coneIntegrand_congr (hC : IsConeBound κ μ ρ T L C) (hT : MeasurableSet T)
    (hT1 : T ⊆ Icc 0 1) (hL : MeasurableSet L) (hL' : MeasurableSet L') (hB : ∀ᵐ y ∂ρ, y ∈ B)
    (hLL' : ∀ x ∈ L, ∀ y ∈ B, segment ℝ y x ⊆ L') {ω' : E → E [⋀^Fin (n + 1)]→L[ℝ] F}
    (h : ω =ᵐ[μ.restrict L'] ω') :
    ∀ᵐ x ∂(κ.restrict L), coneIntegrand ω x =ᵐ[ρ.prod (volume.restrict T)] coneIntegrand ω' x := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null
    ((ae_restrict_iff' hL').1 h)
  have h1 := hC (N.indicator 1) (measurable_one.indicator hNm)
  rw [lintegral_indicator_one hNm, hN0, mul_zero, nonpos_iff_eq_zero, lintegral_eq_zero_iff] at h1
  swap
  · exact Measurable.lintegral_prod_right (f := fun (x : E) (p : E × ℝ) =>
      N.indicator (1 : E → ℝ≥0∞) (p.1 + p.2 • (x - p.1)))
      ((measurable_one.indicator hNm).comp (by fun_prop))
  filter_upwards [h1, ae_restrict_mem hL] with x hx hxL
  have h2 : Measurable fun p : E × ℝ => N.indicator (1 : E → ℝ≥0∞) (p.1 + p.2 • (x - p.1)) :=
    (measurable_one.indicator hNm).comp (by fun_prop)
  rw [Pi.zero_apply, lintegral_eq_zero_iff h2] at hx
  filter_upwards [hx, ae_mem_of_segment hT hT1 hB hLL' hxL] with p hp hp'
  have h2 : p.1 + p.2 • (x - p.1) ∉ N := fun h3 => by simp [h3] at hp
  have h3 : ω (p.1 + p.2 • (x - p.1)) = ω' (p.1 + p.2 • (x - p.1)) := by
    by_contra h4
    exact h2 (hN fun h5 => h4 (h5 hp'.2.2))
  rw [coneIntegrand, coneIntegrand, h3]

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure ρ] in
private theorem IsConeBound.setLIntegral_le (hC : IsConeBound κ μ ρ T L C)
    (hT : MeasurableSet T) (hT1 : T ⊆ Icc 0 1) (hL : MeasurableSet L) (hL' : MeasurableSet L')
    (hB : ∀ᵐ y ∂ρ, y ∈ B) (hLL' : ∀ x ∈ L, ∀ y ∈ B, segment ℝ y x ⊆ L') {g : E → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x in L, ∫⁻ p, g (p.1 + p.2 • (x - p.1)) ∂(ρ.prod (volume.restrict T)) ∂κ ≤
      C * ∫⁻ x in L', g x ∂μ := by
  rw [← lintegral_indicator hL']
  refine (setLIntegral_mono_ae' hL (Eventually.of_forall fun x hx => ?_)).trans
    (hC _ (hg.indicator hL'))
  refine lintegral_mono_ae ?_
  filter_upwards [ae_mem_of_segment hT hT1 hB hLL' hx] with p hp
  rw [indicator_of_mem hp.2.2]

private theorem stronglyMeasurable_coneFormOn (hω : StronglyMeasurable ω) :
    StronglyMeasurable (coneFormOn ρ T ω) :=
  StronglyMeasurable.integral_prod_right (stronglyMeasurable_coneIntegrand hω)

theorem aestronglyMeasurable_coneFormOn (hC : IsConeBound κ μ ρ T L C)
    (hT : MeasurableSet T) (hT1 : T ⊆ Icc 0 1) (hL : MeasurableSet L)
    (hL' : MeasurableSet L') (hB : ∀ᵐ y ∂ρ, y ∈ B)
    (hLL' : ∀ x ∈ L, ∀ y ∈ B, segment ℝ y x ⊆ L') (hω : AEStronglyMeasurable ω (μ.restrict L')) :
    AEStronglyMeasurable (coneFormOn ρ T ω) (κ.restrict L) := by
  obtain ⟨ω', hω', h1⟩ := hω
  refine ⟨coneFormOn ρ T ω', stronglyMeasurable_coneFormOn hω', ?_⟩
  filter_upwards [ae_coneIntegrand_congr hC hT hT1 hL hL' hB hLL' h1] with x hx
  exact integral_congr_ae hx

/-- A bound in one point, by Jensen's inequality. -/
private theorem enorm_coneFormOn_rpow_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hT : MeasurableSet T) (hT1 : T ⊆ Icc 0 1) (hB : ∀ᵐ y ∂ρ, y ∈ B) {x : E} {R : ℝ≥0}
    (hR : ∀ y ∈ B, ‖x - y‖ ≤ R) (hω : StronglyMeasurable ω) :
    ‖coneFormOn ρ T ω x‖ₑ ^ p.toReal ≤ R ^ p.toReal *
      ∫⁻ q, ‖ω (q.1 + q.2 • (x - q.1))‖ₑ ^ p.toReal ∂(ρ.prod (volume.restrict T)) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp).ne' hp'
  have h1 : (ρ.prod (volume.restrict T)) univ ≤ 1 := by
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, Measure.restrict_apply_univ]
    exact (measure_mono hT1).trans (by simp)
  have h5 : AEStronglyMeasurable (fun q : E × ℝ => ω (q.1 + q.2 • (x - q.1)))
      (ρ.prod (volume.restrict T)) :=
    (hω.comp_measurable (by fun_prop)).aestronglyMeasurable
  have h6 : ‖coneFormOn ρ T ω x‖ₑ ≤ R *
      eLpNorm (fun q : E × ℝ => ω (q.1 + q.2 • (x - q.1))) p (ρ.prod (volume.restrict T)) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    refine (lintegral_mono_ae (g := fun q : E × ℝ => R * ‖ω (q.1 + q.2 • (x - q.1))‖ₑ) ?_).trans ?_
    · filter_upwards [ae_mem_of_segment hT hT1 hB (L := {x}) (L' := univ)
        (fun _ _ _ _ => subset_univ _) rfl] with q hq
      exact enorm_coneIntegrand_le (hT1 hq.2.1) (hR _ hq.1)
    · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← eLpNorm_one_eq_lintegral_eNorm h5]
      gcongr
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp h5).trans ?_
      refine mul_le_of_le_one_right' (ENNReal.rpow_le_one h1 ?_)
      rw [ENNReal.toReal_one, one_div_one, sub_nonneg, one_div]
      exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp' hp)
  refine (ENNReal.rpow_le_rpow h6 hp0.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (one_pos.trans_le hp).ne' hp' h5, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne',
    ENNReal.rpow_one]

private theorem IsConeBound.eLpNorm_coneFormOn_le_of_ne_top (hC : IsConeBound κ μ ρ T L C)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hT : MeasurableSet T) (hT1 : T ⊆ Icc 0 1)
    (hL : MeasurableSet L) (hL' : MeasurableSet L') (hB : ∀ᵐ y ∂ρ, y ∈ B)
    (hLL' : ∀ x ∈ L, ∀ y ∈ B, segment ℝ y x ⊆ L') {R : ℝ≥0} (hR : ∀ x ∈ L, ∀ y ∈ B, ‖x - y‖ ≤ R)
    (hω : AEStronglyMeasurable ω (μ.restrict L')) :
    eLpNorm (coneFormOn ρ T ω) p (κ.restrict L) ≤
      R * C ^ (1 / p.toReal) * eLpNorm ω p (μ.restrict L') := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp).ne' hp'
  obtain ⟨ω', hω', h1⟩ := hω
  have h2 : coneFormOn ρ T ω =ᵐ[κ.restrict L] coneFormOn ρ T ω' := by
    filter_upwards [ae_coneIntegrand_congr hC hT hT1 hL hL' hB hLL' h1] with x hx
    exact integral_congr_ae hx
  rw [eLpNorm_congr_ae h2, eLpNorm_congr_ae h1]
  have h7 : ∫⁻ x in L, ‖coneFormOn ρ T ω' x‖ₑ ^ p.toReal ∂κ ≤
      R ^ p.toReal * (C * ∫⁻ x in L', ‖ω' x‖ₑ ^ p.toReal ∂μ) := by
    refine (setLIntegral_mono_ae' hL (Eventually.of_forall fun x hx =>
      enorm_coneFormOn_rpow_le hp hp' hT hT1 hB (hR x hx) hω')).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top)]
    exact mul_le_mul_right (hC.setLIntegral_le hT hT1 hL hL' hB hLL'
      (g := fun x => ‖ω' x‖ₑ ^ p.toReal) (hω'.eNorm.pow_const _)) _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (one_pos.trans_le hp).ne' hp'
    (stronglyMeasurable_coneFormOn hω').aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (one_pos.trans_le hp).ne' hp'
    hω'.aestronglyMeasurable]
  refine (ENNReal.rpow_le_rpow h7 (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _
    (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_assoc]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A bound in one point for bounded forms. -/
private theorem enorm_coneFormOn_le_of_forall (hT : MeasurableSet T) (hT1 : T ⊆ Icc 0 1)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) {x : E} {R : ℝ≥0} (hR : ∀ y ∈ B, ‖x - y‖ ≤ R) {A : ℝ≥0∞}
    (hω : ∀ z, ‖ω z‖ₑ ≤ A) : ‖coneFormOn ρ T ω x‖ₑ ≤ R * A := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    ((lintegral_mono_ae (g := fun _ => R * A) ?_).trans ?_)
  · filter_upwards [ae_mem_of_segment hT hT1 hB (L := {x}) (L' := univ)
      (fun _ _ _ _ => subset_univ _) rfl] with q hq
    exact (enorm_coneIntegrand_le (hT1 hq.2.1) (hR _ hq.1)).trans (by gcongr; exact hω _)
  · rw [lintegral_const, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      Measure.restrict_apply_univ]
    exact mul_le_of_le_one_right' ((measure_mono hT1).trans (by simp))

private theorem IsConeBound.eLpNorm_top_coneFormOn_le (hC : IsConeBound κ μ ρ T L C)
    (hT : MeasurableSet T) (hT1 : T ⊆ Icc 0 1) (hL : MeasurableSet L)
    (hL' : MeasurableSet L') (hB : ∀ᵐ y ∂ρ, y ∈ B)
    (hLL' : ∀ x ∈ L, ∀ y ∈ B, segment ℝ y x ⊆ L') {R : ℝ≥0} (hR : ∀ x ∈ L, ∀ y ∈ B, ‖x - y‖ ≤ R)
    (hω : AEStronglyMeasurable ω (μ.restrict L')) :
    eLpNorm (coneFormOn ρ T ω) ⊤ (κ.restrict L) ≤ R * eLpNorm ω ⊤ (μ.restrict L') := by
  have hm := aestronglyMeasurable_coneFormOn hC hT hT1 hL hL' hB hLL' hω
  generalize hA : eLpNorm ω ⊤ (μ.restrict L') = A
  have h1 : ω =ᵐ[μ.restrict L'] {x | ‖ω x‖ₑ ≤ A}.indicator ω := by
    have h2 := eNorm_ae_le_eLpNormEssSup ω (μ.restrict L')
    rw [← eLpNorm_exponent_top hω, hA] at h2
    filter_upwards [h2] with x hx
    exact (indicator_of_mem (s := {x | ‖ω x‖ₑ ≤ A}) hx ω).symm
  rw [eLpNorm_exponent_top hm]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_coneIntegrand_congr hC hT hT1 hL hL' hB hLL' h1, ae_restrict_mem hL]
    with x hx hxL
  rw [show coneFormOn ρ T ω x = coneFormOn ρ T ({x | ‖ω x‖ₑ ≤ A}.indicator ω) x from
    integral_congr_ae hx]
  refine enorm_coneFormOn_le_of_forall hT hT1 hB (hR x hxL) fun z => ?_
  by_cases h : z ∈ {x | ‖ω x‖ₑ ≤ A}
  · rwa [indicator_of_mem h]
  · rw [indicator_of_notMem h, eNorm_zero]
    exact zero_le

/-- **The cone operator is bounded in `L^p`**, `1 ≤ p ≤ ∞`. For `p = ∞` the power of `C` is `1`. -/
theorem IsConeBound.eLpNorm_coneFormOn_le (hC : IsConeBound κ μ ρ T L C) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hT : MeasurableSet T) (hT1 : T ⊆ Icc 0 1) (hL : MeasurableSet L)
    (hL' : MeasurableSet L') (hB : ∀ᵐ y ∂ρ, y ∈ B)
    (hLL' : ∀ x ∈ L, ∀ y ∈ B, segment ℝ y x ⊆ L') {R : ℝ≥0} (hR : ∀ x ∈ L, ∀ y ∈ B, ‖x - y‖ ≤ R)
    (hω : AEStronglyMeasurable ω (μ.restrict L')) :
    eLpNorm (coneFormOn ρ T ω) p (κ.restrict L) ≤
      R * C ^ (1 / p.toReal) * eLpNorm ω p (μ.restrict L') := by
  rcases eq_or_ne p ⊤ with rfl | hp'
  · simpa using hC.eLpNorm_top_coneFormOn_le hT hT1 hL hL' hB hLL' hR hω
  · exact hC.eLpNorm_coneFormOn_le_of_ne_top hp hp' hT hT1 hL hL' hB hLL' hR hω

/-- For an integrable form the integral which defines the cone operator converges absolutely, for
almost every point. -/
theorem IsConeBound.ae_integrable_coneIntegrand (hC : IsConeBound κ μ ρ T L C) (hC' : C ≠ ⊤)
    (hT : MeasurableSet T) (hT1 : T ⊆ Icc 0 1) (hL : MeasurableSet L) (hL' : MeasurableSet L')
    (hB : ∀ᵐ y ∂ρ, y ∈ B) (hLL' : ∀ x ∈ L, ∀ y ∈ B, segment ℝ y x ⊆ L') {R : ℝ≥0}
    (hR : ∀ x ∈ L, ∀ y ∈ B, ‖x - y‖ ≤ R) (hω : IntegrableOn ω L' μ) :
    ∀ᵐ x ∂(κ.restrict L), Integrable (coneIntegrand ω x) (ρ.prod (volume.restrict T)) := by
  obtain ⟨⟨ω', hω', h1⟩, h2⟩ := hω
  have h3 : Measurable fun x => ∫⁻ q, ‖ω' (q.1 + q.2 • (x - q.1))‖ₑ ∂(ρ.prod (volume.restrict T)) :=
    Measurable.lintegral_prod_right (f := fun (x : E) (q : E × ℝ) =>
      ‖ω' (q.1 + q.2 • (x - q.1))‖ₑ) (hω'.eNorm.comp (by fun_prop))
  have h4 : ∫⁻ x in L, ∫⁻ q, ‖ω' (q.1 + q.2 • (x - q.1))‖ₑ
      ∂(ρ.prod (volume.restrict T)) ∂κ < ⊤ := by
    refine (hC.setLIntegral_le hT hT1 hL hL' hB hLL' hω'.eNorm).trans_lt
      (ENNReal.mul_lt_top hC'.lt_top ?_)
    rw [hasFiniteIntegral_congr h1] at h2
    exact h2
  filter_upwards [ae_coneIntegrand_congr hC hT hT1 hL hL' hB hLL' h1, ae_restrict_mem hL,
    ae_lt_top h3 h4.ne] with x hx hxL hx'
  refine Integrable.congr ⟨?_, ?_⟩ hx.symm
  · exact ((stronglyMeasurable_coneIntegrand hω').comp_measurable
      measurable_prodMk_left).aestronglyMeasurable
  · refine (lintegral_mono_ae (g := fun q : E × ℝ => R * ‖ω' (q.1 + q.2 • (x - q.1))‖ₑ) ?_).trans_lt
      ?_
    · filter_upwards [ae_mem_of_segment hT hT1 hB hLL' hxL] with q hq
      exact enorm_coneIntegrand_le (hT1 hq.2.1) (hR x hxL _ hq.1)
    · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hx'

end bounds

/-! ### The cone operator on a compact set and on a bounded convex set -/

section carrier

variable {μ : Measure E} [μ.IsAddHaarMeasure] {S : ℝ≥0}

/-- The bound for the whole cone, if `ρ` has a density of at most `S` for the Haar measure `μ`. -/
theorem isConeBound_Icc (hρ : ρ ≤ S • μ) (L : Set E) :
    IsConeBound μ μ ρ (Icc 0 1) L (2 ^ Module.finrank ℝ E * (1 + S * μ L)) :=
  fun _ hg => lintegral_cone_le μ hρ hg L

/-- The cone operator maps `L^p` of a bounded convex set `D` into itself, with a norm of at most
`R (2 ^ m (1 + S μ(D))) ^ (1 / p)`, where `R` is a bound for the diameter, `m` the dimension of the
space and `S` a bound for the density of `ρ`. -/
theorem eLpNorm_coneForm_le_of_convex (hρ : ρ ≤ S • μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hD : MeasurableSet D) (hc : Convex ℝ D) (hρD : ∀ᵐ y ∂ρ, y ∈ D) {R : ℝ≥0}
    (hR : ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ R) (hω : AEStronglyMeasurable ω (μ.restrict D)) :
    eLpNorm (coneForm ρ ω) p (μ.restrict D) ≤
      R * (2 ^ Module.finrank ℝ E * (1 + S * μ D)) ^ (1 / p.toReal) *
        eLpNorm ω p (μ.restrict D) :=
  (isConeBound_Icc hρ D).eLpNorm_coneFormOn_le hp measurableSet_Icc subset_rfl hD hD hρD
    (fun _ hx _ hy => hc.segment_subset hy hx) hR hω

/-- For every compact set `L` the `L^p` norm of `K ω` on `L` is bounded by the `L^p` norm of `ω` on
the join of `L` and the carrier `B` of `ρ`. -/
theorem exists_eLpNorm_coneForm_le (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
    (hρ : ρ ≤ S • μ) (hBc : IsCompact B) (hB : ∀ᵐ y ∂ρ, y ∈ B) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {L : Set E} (hL : IsCompact L) :
    ∃ C : ℝ≥0, ∀ ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F,
      AEStronglyMeasurable ω (μ.restrict (convexJoin ℝ B L)) →
      eLpNorm (coneForm ρ ω) p (μ.restrict L) ≤
        C * eLpNorm ω p (μ.restrict (convexJoin ℝ B L)) := by
  have := FiniteDimensional.proper_real E
  obtain ⟨R, hR⟩ := (hL.prod hBc).exists_bound_of_continuousOn (f := fun q : E × E => q.1 - q.2)
    (by fun_prop)
  set C : ℝ≥0∞ := R.toNNReal * (2 ^ Module.finrank ℝ E * (1 + S * μ L)) ^ (1 / p.toReal) with hC
  have hC' : C ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_)
    refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩)
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hL.measure_lt_top.ne
  refine ⟨C.toNNReal, fun ω hω => ?_⟩
  rw [ENNReal.coe_toNNReal hC']
  exact (isConeBound_Icc hρ L).eLpNorm_coneFormOn_le hp measurableSet_Icc subset_rfl
    hL.measurableSet (hBc.convexJoin hL).measurableSet hB
    (fun x hx y hy z hz => mem_convexJoin.2 ⟨y, hy, x, hx, hz⟩)
    (fun x hx y hy => (hR (x, y) ⟨hx, hy⟩).trans (Real.le_coe_toNNReal R)) hω

omit [IsProbabilityMeasure ρ] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The cone operator of a difference, where the integrals converge. -/
theorem coneForm_sub_apply {ω' : E → E [⋀^Fin (n + 1)]→L[ℝ] F} {x : E}
    (h : Integrable (coneIntegrand ω x) (ρ.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (h' : Integrable (coneIntegrand ω' x) (ρ.prod (volume.restrict (Icc (0 : ℝ) 1)))) :
    coneForm ρ (ω - ω') x = coneForm ρ ω x - coneForm ρ ω' x := by
  rw [coneForm, coneForm, coneForm, coneFormOn, coneFormOn, coneFormOn, ← integral_sub h h']
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change p.2 ^ n • ((ω _ - ω' _).curryLeft) _ = p.2 ^ n • _ - p.2 ^ n • _
  rw [← smul_sub]
  rfl

/-- The integral which defines `K ω` converges absolutely for almost every `x ∈ L`, if `ω` is
integrable on the join of `L` and the carrier of `ρ`. -/
theorem ae_integrable_coneIntegrand (hρ : ρ ≤ S • μ) (hBc : IsCompact B) (hB : ∀ᵐ y ∂ρ, y ∈ B)
    {L : Set E} (hL : IsCompact L) (hω : IntegrableOn ω (convexJoin ℝ B L) μ) :
    ∀ᵐ x ∂(μ.restrict L),
      Integrable (coneIntegrand ω x) (ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have := FiniteDimensional.proper_real E
  obtain ⟨R, hR⟩ := (hL.prod hBc).exists_bound_of_continuousOn (f := fun q : E × E => q.1 - q.2)
    (by fun_prop)
  refine (isConeBound_Icc hρ L).ae_integrable_coneIntegrand ?_ measurableSet_Icc subset_rfl
    hL.measurableSet (hBc.convexJoin hL).measurableSet hB
    (fun x hx y hy z hz => mem_convexJoin.2 ⟨y, hy, x, hx, hz⟩)
    (fun x hx y hy => (hR (x, y) ⟨hx, hy⟩).trans (Real.le_coe_toNNReal R)) hω
  refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩)
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hL.measure_lt_top.ne

end carrier

/-! ### Approximation by smooth forms on a compact set -/

/-- A form with a weak derivative on `U` is on every compact subset of `U` the limit in `L¹` of
smooth forms on the whole space, together with the derivative. -/
theorem HasWeakExtDeriv.exists_contDiff_seq {μ : Measure E} [μ.IsAddHaarMeasure] [CompleteSpace F]
    {U M : Set E} {ω : E → E [⋀^Fin n]→L[ℝ] F} {η : E → E [⋀^Fin (n + 1)]→L[ℝ] F}
    (h : HasWeakExtDeriv U ω η μ) (hM : IsCompact M) (hMU : M ⊆ U) :
    ∃ ω' : ℕ → E → E [⋀^Fin n]→L[ℝ] F, (∀ k, ContDiff ℝ ∞ (ω' k)) ∧
      Tendsto (fun k => eLpNorm (ω' k - ω) 1 (μ.restrict M)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (extDeriv (ω' k) - η) 1 (μ.restrict M)) atTop (𝓝 0) := by
  obtain ⟨χ, hχ, hχ1, hχI⟩ := exists_isTestFunction_eq_one hM h.isOpen hMU
  obtain ⟨h1, h2, h3⟩ := h.testFunction_smul hχ
  obtain ⟨β, -, -, hβ⟩ := ContDiffBump.exists_seq (V := E) one_pos
  have hdχ (x) (hx : x ∈ M) : fderiv ℝ χ x = 0 :=
    IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y => (hχ1 x hx).symm ▸ (hχI y).2)
  refine ⟨fun k => (β k).mollify μ fun x => χ x • ω x,
    fun k => (β k).contDiff_mollify h2.locallyIntegrable, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ContDiffBump.tendsto_eLpNorm_mollify_sub hβ le_rfl ENNReal.one_ne_top
        (memLp_one_iff_integrable.2 h2)) (fun _ => zero_le) fun k => ?_
    refine (le_of_eq (eLpNorm_congr_ae ?_)).trans (eLpNorm_restrict_le _ _ _ M)
    filter_upwards [ae_restrict_mem hM.measurableSet] with x hx
    simp [hχ1 x hx]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ContDiffBump.tendsto_eLpNorm_mollify_sub hβ le_rfl ENNReal.one_ne_top
        (memLp_one_iff_integrable.2 h3)) (fun _ => zero_le) fun k => ?_
    refine (le_of_eq (eLpNorm_congr_ae ?_)).trans (eLpNorm_restrict_le _ _ _ M)
    filter_upwards [ae_restrict_mem hM.measurableSet] with x hx
    simp [hχ1 x hx, hdχ x hx, h1.extDeriv_mollify]

/-! ### The homotopy formula in the weak sense -/

section weak

variable [CompleteSpace F] {μ : Measure E} [μ.IsAddHaarMeasure] {S : ℝ≥0}

omit [CompleteSpace F] in
/-- Convergence of `K` of a sequence on a compact set. -/
private theorem tendsto_eLpNorm_coneForm_sub (hρ : ρ ≤ S • μ) (hBc : IsCompact B)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) {L M : Set E} (hL : IsCompact L) (hLM : convexJoin ℝ B L ⊆ M)
    (hω : IntegrableOn ω M μ) {ω' : ℕ → E → E [⋀^Fin (n + 1)]→L[ℝ] F}
    (hω' : ∀ k, IntegrableOn (ω' k) M μ)
    (h : Tendsto (fun k => eLpNorm (ω' k - ω) 1 (μ.restrict M)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (coneForm ρ (ω' k) - coneForm ρ ω) 1 (μ.restrict L)) atTop
      (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_coneForm_le F n hρ hBc hB le_rfl hL
  have h1 : Tendsto (fun k => C * eLpNorm (ω' k - ω) 1 (μ.restrict M)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := C)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun k => ?_
  have h2 : coneForm ρ (ω' k) - coneForm ρ ω =ᵐ[μ.restrict L] coneForm ρ (ω' k - ω) := by
    filter_upwards [ae_integrable_coneIntegrand hρ hBc hB hL ((hω' k).mono_set hLM),
      ae_integrable_coneIntegrand hρ hBc hB hL (hω.mono_set hLM)] with x h3 h4
    exact (coneForm_sub_apply h3 h4).symm
  rw [eLpNorm_congr_ae h2]
  refine (hC _ (((hω' k).sub hω).mono_set hLM).aestronglyMeasurable).trans ?_
  gcongr

/-- **The homotopy formula in the weak sense.** Let `η` be the weak exterior derivative of the form
`ω` of positive degree on the convex open set `D`, and let the probability measure `ρ` have a
bounded density and a compact carrier in `D`. Then `d (K ω) = ω - K η` on `D` in the weak sense. -/
protected theorem HasWeakExtDeriv.coneForm (hc : Convex ℝ D) (hBc : IsCompact B) (hBD : B ⊆ D)
    (hB : ∀ᵐ y ∂ρ, y ∈ B) (hρ : ρ ≤ S • μ) {η : E → E [⋀^Fin (n + 2)]→L[ℝ] F}
    (h : HasWeakExtDeriv D ω η μ) :
    HasWeakExtDeriv D (coneForm ρ ω) (fun x => ω x - coneForm ρ η x) μ := by
  have := FiniteDimensional.proper_real E
  refine .of_locally h.isOpen fun x₀ hx₀ => ?_
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hx₀)
  set L := closedBall x₀ r with hL
  have hLc : IsCompact L := isCompact_closedBall x₀ r
  set M := convexJoin ℝ B L ∪ L with hM
  have hMc : IsCompact M := (hBc.convexJoin hLc).union hLc
  have hMD : M ⊆ D := by
    refine union_subset (fun z hz => ?_) hrD
    obtain ⟨y, hy, x, hx, hz⟩ := mem_convexJoin.1 hz
    exact hc.segment_subset (hBD hy) (hrD hx) hz
  obtain ⟨ω', hω', h1, h2⟩ := h.exists_contDiff_seq hMc hMD
  have h3 (k : ℕ) : IntegrableOn (ω' k) M μ :=
    (hω' k).continuous.continuousOn.integrableOn_compact hMc
  have hd (k : ℕ) : Continuous (extDeriv (ω' k)) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F).continuous.comp
      ((hω' k).continuous_fderiv (by simp))
  have h4 (k : ℕ) : IntegrableOn (extDeriv (ω' k)) M μ :=
    (hd k).continuousOn.integrableOn_compact hMc
  have h5 := h.locallyIntegrableOn.integrableOn_compact_subset hMD hMc
  have h6 := h.locallyIntegrableOn_deriv.integrableOn_compact_subset hMD hMc
  have h7 := tendsto_eLpNorm_coneForm_sub hρ hBc hB hLc subset_union_left h5 h3 h1
  have h8 := tendsto_eLpNorm_coneForm_sub hρ hBc hB hLc subset_union_left h6 h4 h2
  refine ⟨ball x₀ r, mem_ball_self hr, .of_tendsto_eLpNorm le_rfl (l := atTop)
    (ω := fun k => coneForm ρ (ω' k))
    (η := fun k x => ω' k x - coneForm ρ (extDeriv (ω' k)) x) (fun k => ?_)
    (fun K hK _ => ?_) fun K hK _ => ?_⟩
  · -- the formula for smooth forms
    have h9 : ContDiffOn ℝ 1 (coneForm ρ (ω' k)) (ball x₀ r) :=
      (contDiffOn_coneForm (k := 1) isOpen_univ convex_univ hBc (subset_univ B) hB
        ((hω' k).of_le (by simp)).contDiffOn).mono (subset_univ _)
    refine (HasWeakExtDeriv.of_contDiffOn isOpen_ball h9).congr (fun _ _ => rfl) fun x _ => ?_
    exact eq_sub_of_add_eq (extDeriv_coneForm_add_coneForm_extDeriv isOpen_univ convex_univ hBc
      (subset_univ B) hB ((hω' k).of_le (by simp)).contDiffOn (mem_univ x))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 (fun _ => zero_le)
      fun k => eLpNorm_mono_measure _
        (Measure.restrict_mono (hK.trans ball_subset_closedBall) le_rfl)
  · have h9 := (h1.add h8)
    rw [add_zero] at h9
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h9 (fun _ => zero_le)
      fun k => ?_
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono (hK.trans ball_subset_closedBall)
      le_rfl)).trans ?_
    have h10 : (fun x => ω' k x - coneForm ρ (extDeriv (ω' k)) x) -
        (fun x => ω x - coneForm ρ η x) =
          (ω' k - ω) - (coneForm ρ (extDeriv (ω' k)) - coneForm ρ η) := by
      ext1 x
      simp only [Pi.sub_apply]
      abel
    rw [h10]
    refine (eLpNorm_sub_le le_rfl).trans (add_le_add ?_ le_rfl)
    exact eLpNorm_mono_measure _ (Measure.restrict_mono subset_union_right le_rfl)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [IsProbabilityMeasure ρ] [μ.IsAddHaarMeasure] in
/-- A bounded density, for a measure that is carried by `M`. -/
private theorem le_smul_restrict {M : Set E} (hρ : ρ ≤ S • μ) (hM : ∀ᵐ y ∂ρ, y ∈ M) :
    ρ ≤ (S : ℝ≥0∞) • μ.restrict M := by
  rw [← Measure.restrict_eq_self_of_ae_mem hM, ← Measure.restrict_smul]
  exact Measure.restrict_mono_measure hρ M

/-- **The homotopy formula in degree zero, in the weak sense**: a function `f` with the weak
derivative `η` on the convex open set `D` is almost everywhere equal to `∫ f dρ + K η`. -/
theorem HasWeakExtDeriv.ae_eq_integral_add_coneForm (hc : Convex ℝ D) (hBc : IsCompact B)
    (hBD : B ⊆ D) (hB : ∀ᵐ y ∂ρ, y ∈ B) (hρ : ρ ≤ S • μ) {f : E → E [⋀^Fin 0]→L[ℝ] F}
    {η : E → E [⋀^Fin 1]→L[ℝ] F} (h : HasWeakExtDeriv D f η μ) :
    ∀ᵐ x ∂μ, x ∈ D → f x = ∫ y, f y ∂ρ + _root_.coneForm ρ η x := by
  have := FiniteDimensional.proper_real E
  -- it is enough to consider closed balls
  suffices H : ∀ (x₀ : E) (r : ℝ), closedBall x₀ r ⊆ D →
      f =ᵐ[μ.restrict (closedBall x₀ r)] fun x => ∫ y, f y ∂ρ + _root_.coneForm ρ η x by
    rw [ae_iff]
    refine measure_null_of_locally_null _ fun x₀ hx₀ => ?_
    simp only [Classical.not_imp, mem_ofPred_eq] at hx₀
    obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hx₀.1)
    refine ⟨_, inter_mem_nhdsWithin _ (closedBall_mem_nhds x₀ hr), ?_⟩
    refine measure_mono_null ?_
      (ae_iff.1 ((ae_restrict_iff' measurableSet_closedBall).1 (H x₀ r hrD)))
    rintro x ⟨hx, hxr⟩ h1
    exact hx fun _ => h1 hxr
  intro x₀ r hrD
  set L := closedBall x₀ r with hL
  have hLc : IsCompact L := isCompact_closedBall x₀ r
  set M := convexJoin ℝ B L ∪ L ∪ B with hM
  have hMc : IsCompact M := ((hBc.convexJoin hLc).union hLc).union hBc
  have hMD : M ⊆ D := by
    refine union_subset (union_subset (fun z hz => ?_) hrD) hBD
    obtain ⟨y, hy, x, hx, hz⟩ := mem_convexJoin.1 hz
    exact hc.segment_subset (hBD hy) (hrD hx) hz
  obtain ⟨f', hf', h1, h2⟩ := h.exists_contDiff_seq hMc hMD
  have hd (k : ℕ) : Continuous (extDeriv (f' k)) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F).continuous.comp
      ((hf' k).continuous_fderiv (by simp))
  have h3 := tendsto_eLpNorm_coneForm_sub hρ hBc hB hLc
    (subset_union_left.trans subset_union_left)
    (h.locallyIntegrableOn_deriv.integrableOn_compact_subset hMD hMc)
    (fun k => (hd k).continuousOn.integrableOn_compact hMc) h2
  -- the means converge
  have hρB : ρ ≤ (S : ℝ≥0∞) • μ.restrict M :=
    le_smul_restrict hρ (hB.mono fun y hy => subset_union_right hy)
  have h4 : Integrable f ρ := ((h.locallyIntegrableOn.integrableOn_compact_subset hMD
    hMc).smul_measure ENNReal.coe_ne_top).mono_measure hρB
  have h5 (k : ℕ) : Integrable (f' k) ρ := (((hf' k).continuous.continuousOn.integrableOn_compact
    hMc).smul_measure ENNReal.coe_ne_top).mono_measure hρB
  have h6 (k : ℕ) : eLpNorm (fun _ : E => ∫ y, f' k y ∂ρ - ∫ y, f y ∂ρ) 1 (μ.restrict L) ≤
      μ L * S * eLpNorm (f' k - f) 1 (μ.restrict M) := by
    rw [eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_const, lintegral_const,
      Measure.restrict_apply_univ, ← integral_sub (h5 k) h4, mul_comm, mul_assoc]
    gcongr
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono' hρB le_rfl).trans ?_)
    rw [lintegral_smul_measure, smul_eq_mul, eLpNorm_one_eq_lintegral_eNorm]
    · rfl
    · exact ((hf' k).continuous.aestronglyMeasurable).sub
        (h.locallyIntegrableOn.integrableOn_compact_subset hMD hMc).aestronglyMeasurable
  have h7 : Tendsto (fun k => eLpNorm (f' k - f) 1 (μ.restrict M) +
      μ L * S * eLpNorm (f' k - f) 1 (μ.restrict M) +
      eLpNorm (_root_.coneForm ρ (extDeriv (f' k)) - _root_.coneForm ρ η) 1 (μ.restrict L))
      atTop (𝓝 0) := by
    have h8 := ENNReal.Tendsto.const_mul (a := μ L * S) h1
      (Or.inr (ENNReal.mul_ne_top hLc.measure_lt_top.ne ENNReal.coe_ne_top))
    simpa using (h1.add h8).add h3
  have h8 : eLpNorm (fun x => f x - (∫ y, f y ∂ρ + _root_.coneForm ρ η x)) 1
      (μ.restrict L) ≤ 0 := by
    refine ge_of_tendsto' h7 fun k => ?_
    have h9 : (fun x => f x - (∫ y, f y ∂ρ + _root_.coneForm ρ η x)) =
        -(f' k - f) + (fun _ : E => ∫ y, f' k y ∂ρ - ∫ y, f y ∂ρ) +
          (_root_.coneForm ρ (extDeriv (f' k)) - _root_.coneForm ρ η) := by
      ext1 x
      have h10 := coneForm_extDeriv_zero isOpen_univ convex_univ hBc (subset_univ B) hB
        ((hf' k).of_le (by simp)).contDiffOn (mem_univ x)
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, h10]
      abel
    rw [h9]
    refine (eLpNorm_add_le le_rfl).trans (add_le_add ((eLpNorm_add_le le_rfl).trans
      (add_le_add ?_ (h6 k))) le_rfl)
    rw [eLpNorm_neg]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (subset_union_right.trans
      subset_union_left) le_rfl)
  filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).1 (nonpos_iff_eq_zero.1 h8)] with x hx
  exact sub_eq_zero.1 hx

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- For every compact set `B` of positive measure there is a probability measure with the carrier
`B` whose density is at most `μ(B)⁻¹`, namely the normalised restriction of the Haar measure. So the
hypotheses of the theorems on the cone operator can be fulfilled for every nonempty open set. -/
theorem exists_isProbabilityMeasure_le_smul (μ : Measure E) [μ.IsAddHaarMeasure] (hBc : IsCompact B)
    (hB0 : μ B ≠ 0) : ∃ ρ : Measure E, IsProbabilityMeasure ρ ∧ (∀ᵐ y ∂ρ, y ∈ B) ∧
      ρ ≤ (μ B)⁻¹.toNNReal • μ := by
  have hB' : (((μ B)⁻¹.toNNReal : ℝ≥0) : ℝ≥0∞) = (μ B)⁻¹ :=
    ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 hB0)
  refine ⟨(μ B)⁻¹ • μ.restrict B, ⟨?_⟩, Measure.smul_absolutelyContinuous.ae_le
    (ae_restrict_mem hBc.measurableSet), ?_⟩
  · rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hB0 hBc.measure_lt_top.ne]
  · intro s
    rw [smul_apply, smul_apply, ENNReal.smul_def, hB']
    exact mul_le_mul_right (Measure.restrict_le_self s) _

/-- **Poincaré's lemma for weakly closed forms** of positive degree on a convex open set. -/
theorem HasWeakExtDeriv.exists_primitive_of_convex (hc : Convex ℝ D)
    (h : HasWeakExtDeriv D ω (fun _ => 0) μ) : ∃ α, HasWeakExtDeriv D α ω μ := by
  have := FiniteDimensional.proper_real E
  rcases D.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨fun _ => 0, (HasWeakExtDeriv.zero isOpen_empty).congr (fun _ hx => hx.elim)
      fun _ hx => hx.elim⟩
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds ha)
  obtain ⟨ρ, hρ1, hρB, hρ⟩ := exists_isProbabilityMeasure_le_smul μ (isCompact_closedBall a r)
    (measure_closedBall_pos μ a hr).ne'
  exact ⟨coneForm ρ ω, by
    simpa using h.coneForm hc (isCompact_closedBall a r) hrD hρB hρ⟩

/-- A function with the weak derivative `0` on a convex open set is almost everywhere constant. -/
theorem HasWeakExtDeriv.exists_ae_eq_const_of_convex (hc : Convex ℝ D)
    {f : E → E [⋀^Fin 0]→L[ℝ] F} (h : HasWeakExtDeriv D f (fun _ => 0) μ) :
    ∃ c, ∀ᵐ x ∂μ, x ∈ D → f x = c := by
  have := FiniteDimensional.proper_real E
  rcases D.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, Eventually.of_forall fun _ hx => hx.elim⟩
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds ha)
  obtain ⟨ρ, hρ1, hρB, hρ⟩ := exists_isProbabilityMeasure_le_smul μ (isCompact_closedBall a r)
    (measure_closedBall_pos μ a hr).ne'
  exact ⟨∫ y, f y ∂ρ, by
    simpa using h.ae_eq_integral_add_coneForm hc (isCompact_closedBall a r) hrD hρB hρ⟩

/-- **Poincaré's lemma with an estimate**: a weakly closed form `ω` of positive degree on a ball of
radius `r` has a primitive `α` with `‖α‖_p ≤ C r ‖ω‖_p`, where the constant `C` depends only on the
dimension `m` of the space and on `p`. -/
theorem HasWeakExtDeriv.exists_primitive_ball {a : E} {r : ℝ≥0} (hr : 0 < r) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h : HasWeakExtDeriv (ball a r) ω (fun _ => 0) μ) :
    ∃ α, HasWeakExtDeriv (ball a r) α ω μ ∧ eLpNorm α p (μ.restrict (ball a r)) ≤
      2 * r * (2 ^ Module.finrank ℝ E * (1 + 2 ^ Module.finrank ℝ E)) ^ (1 / p.toReal) *
        eLpNorm ω p (μ.restrict (ball a r)) := by
  have := FiniteDimensional.proper_real E
  have hr0 : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  have h1 : μ (ball a r) = 2 ^ Module.finrank ℝ E * μ (closedBall a (r / 2)) := by
    rw [Measure.addHaar_ball_of_pos μ a hr0, Measure.addHaar_closedBall μ a (by positivity),
      ← mul_assoc, div_pow, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.mul_div_cancel (by simp) (by simp)]
  have h2 : 0 < μ (closedBall a (r / 2)) := measure_closedBall_pos μ a (by positivity)
  have hBc : IsCompact (closedBall a (r / 2 : ℝ)) := isCompact_closedBall _ _
  obtain ⟨ρ, hρ1, hρB, hρ⟩ := exists_isProbabilityMeasure_le_smul μ hBc h2.ne'
  have hBD : closedBall a (r / 2 : ℝ) ⊆ ball a r := closedBall_subset_ball (half_lt_self hr0)
  refine ⟨coneForm ρ ω, ?_, ?_⟩
  · simpa using h.coneForm (convex_ball a r) hBc hBD hρB hρ
  · refine (eLpNorm_coneForm_le_of_convex hρ hp measurableSet_ball (convex_ball a r)
      (hρB.mono fun y hy => hBD hy) (R := 2 * r) (fun x hx y hy => ?_)
      h.locallyIntegrableOn.aestronglyMeasurable).trans_eq ?_
    · rw [← dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat]
      linarith [dist_triangle_right x y a, mem_ball.1 hx, mem_ball.1 hy]
    · rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 h2.ne'), h1, mul_left_comm (μ _)⁻¹,
        ENNReal.inv_mul_cancel h2.ne' hBc.measure_lt_top.ne, mul_one, ENNReal.coe_mul,
        ENNReal.coe_ofNat]

end weak

/-! ### Example -/

/-- Convexity is needed: on the union of the two open half lines the jump function has the weak
derivative `0`, but it is not almost everywhere constant. -/
example : HasWeakExtDeriv (Iio 0 ∪ Ioi 0) (fun x => FormExamples.const ℝ (FormExamples.jump x))
      (fun _ => 0) volume ∧
    ¬∃ c, ∀ᵐ x : ℝ, x ∈ Iio (0 : ℝ) ∪ Ioi 0 → FormExamples.const ℝ (FormExamples.jump x) = c := by
  constructor
  · refine .of_locally (isOpen_Iio.union isOpen_Ioi) fun x hx => hx.elim (fun hx => ⟨Iio 0, hx, ?_⟩)
      fun hx => ⟨Ioi 0, hx, ?_⟩
    · exact (FormExamples.weak_const 0 isOpen_Iio).congr
        (fun x hx => by simp [FormExamples.jump, not_lt.2 (mem_Iio.1 hx).le]) fun _ _ => rfl
    · exact (FormExamples.weak_const 1 isOpen_Ioi).congr
        (fun x hx => by simp [FormExamples.jump, mem_Ioi.1 hx]) fun _ _ => rfl
  · rintro ⟨c, hc⟩
    have : (ae (volume.restrict (Iio (0 : ℝ)))).NeBot := ae_restrict_neBot.2 (by simp)
    have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_restrict_neBot.2 (by simp)
    obtain ⟨x, hx, hx0⟩ := ((ae_restrict_iff' measurableSet_Iio).2 (hc.mono fun x h1 hx =>
      h1 (Or.inl hx)) |>.and (ae_restrict_mem (measurableSet_Iio (a := (0 : ℝ))))).exists
    obtain ⟨y, hy, hy0⟩ := ((ae_restrict_iff' measurableSet_Ioi).2 (hc.mono fun x h1 hx =>
      h1 (Or.inr hx)) |>.and (ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ))))).exists
    have h1 := congrArg (fun α : ℝ [⋀^Fin 0]→L[ℝ] ℝ => α 0) (hx.trans hy.symm)
    simp [FormExamples.const, FormExamples.jump, not_lt.2 (mem_Iio.1 hx0).le, mem_Ioi.1 hy0] at h1
