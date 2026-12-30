/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.ConeBound
import Geomlib.Hodge.L2Cohomology
import Geomlib.Manifold.L2.Comparison

/-!
# The cone operator on the `L²` forms on a bounded convex set

Let `Ω` be a bounded convex open set of a Euclidean space `V` and `ρ` a probability measure with a
compact carrier in `Ω` and a bounded density. The cone operator of Poincaré's lemma, averaged with
`ρ` over the vertex of the cone, is bounded on the `L²` forms on `Ω`. It is a homotopy between the
identity and the projection to the constant functions, in degree 0 the mean `∫ f dρ`. There is no
loss of domain.

## Main definitions

* `IsConvexMean ρ Ω B S R`: the hypotheses, with the bound `S` for the density and the bound `R` for
  the diameter.
* `LpForm.flat`: a form in `L²` on a subset of `V` as a function with values in the alternating maps
  on `V`.
* `IsConvexMean.coneLp`: the cone operator, from degree `n + 1` to degree `n`.
* `IsConvexMean.meanLp`, `IsConvexMean.constLp`: the mean of a function and the constant functions;
  `IsConvexMean.coeff` and `IsConvexMean.incl` are the same maps in degree 0 and zero in positive
  degrees.

## Main results

* `IsConvexMean.norm_coneLp_le`: the norm is at most `R √(2 ^ m (1 + S |Ω|))`, with `m = dim V`.
* `IsConvexMean.norm_meanLp_le`: the norm of the mean is at most `√S`.
* `IsConvexMean.isHomotopy_coneLp`: **`T (d u) + d (T u) = u - ∫ u dρ`**, where the mean is 0 in
  positive degrees.
-/

open Set Filter MeasureTheory Module Bundle Metric
open scoped Manifold Topology ENNReal NNReal InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  {ρ : Measure V} {Ω B : Set V} {S R : ℝ≥0} {ω : V → V [⋀^Fin (n + 1)]→L[ℝ] F}

/-- **A mean over a compact subset of a bounded convex open set** `Ω`: a probability measure `ρ`
with a compact carrier `B ⊆ Ω` and with a density of at most `S` for the volume. The number `R` is a
bound for the diameter of `Ω`. -/
structure IsConvexMean (ρ : Measure V) (Ω B : Set V) (S R : ℝ≥0) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ρ
  isOpen : IsOpen Ω
  convex : Convex ℝ Ω
  isCompact : IsCompact B
  subset : B ⊆ Ω
  ae_mem : ∀ᵐ y ∂ρ, y ∈ B
  le_smul : ρ ≤ S • (volume : Measure V)
  norm_sub_le : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ R

namespace IsConvexMean

theorem measure_lt_top (h : IsConvexMean ρ Ω B S R) : volume Ω < ⊤ := by
  have := FiniteDimensional.proper_real V
  refine Bornology.IsBounded.measure_lt_top (isBounded_iff.2 ⟨R, fun x hx y hy => ?_⟩)
  rw [dist_eq_norm]
  exact h.norm_sub_le x hx y hy

theorem isFiniteMeasure (h : IsConvexMean ρ Ω B S R) :
    IsFiniteMeasure ((volume : Measure V).restrict Ω) := ⟨by simpa using h.measure_lt_top⟩

theorem isConeBound (h : IsConvexMean ρ Ω B S R) : IsConeBound volume volume ρ (Icc 0 1) Ω
    (2 ^ finrank ℝ V * (1 + S * volume Ω)) :=
  have := h.isProbabilityMeasure
  isConeBound_Icc h.le_smul Ω

theorem segment_subset (h : IsConvexMean ρ Ω B S R) : ∀ x ∈ Ω, ∀ y ∈ B, segment ℝ y x ⊆ Ω :=
  fun _ hx _ hy => h.convex.segment_subset (h.subset hy) hx

/-- The integral which defines the cone operator converges almost everywhere. -/
theorem ae_integrable (h : IsConvexMean ρ Ω B S R) (hω : IntegrableOn ω Ω volume) :
    ∀ᵐ x ∂(volume.restrict Ω),
      Integrable (coneIntegrand ω x) (ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have := h.isProbabilityMeasure
  refine h.isConeBound.ae_integrable_coneIntegrand ?_ measurableSet_Icc subset_rfl
    h.isOpen.measurableSet h.isOpen.measurableSet h.ae_mem h.segment_subset
    (fun x hx y hy => h.norm_sub_le x hx y (h.subset hy)) hω
  have := h.measure_lt_top.ne
  finiteness

/-- The mean of the squares, by Jensen's inequality: the bound for the cone operator in one point,
for the norm that comes from the inner product. -/
private theorem enorm_coneForm_sq_le (h : IsConvexMean ρ Ω B S R) {x : V} (hx : x ∈ Ω)
    (hω : StronglyMeasurable ω) :
    ‖(FormFibre.equivL V F n).symm (coneForm ρ ω x)‖ₑ ^ (2 : ℝ) ≤ (R : ℝ≥0∞) ^ (2 : ℝ) *
      ∫⁻ q, ‖(FormFibre.equivL V F (n + 1)).symm (ω (q.1 + q.2 • (x - q.1)))‖ₑ ^ (2 : ℝ)
        ∂(ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have := h.isProbabilityMeasure
  set m := ρ.prod (volume.restrict (Icc (0 : ℝ) 1)) with hm
  have hm1 : m univ = 1 := by
    rw [hm, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, Measure.restrict_apply_univ]
    simp
  have h1 : ‖(FormFibre.equivL V F n).symm (coneForm ρ ω x)‖ₑ ≤
      R * ∫⁻ q, ‖(FormFibre.equivL V F (n + 1)).symm (ω (q.1 + q.2 • (x - q.1)))‖ₑ ∂m := by
    rw [coneForm, coneFormOn, ← ContinuousLinearEquiv.integral_comp_comm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.ae_mem,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with q h2 h3
    have h4 : ‖(FormFibre.equivL V F n).symm (coneIntegrand ω x q)‖ ≤
        R * ‖(FormFibre.equivL V F (n + 1)).symm (ω (q.1 + q.2 • (x - q.1)))‖ := by
      have h7 := formNorm_curryLeft_le ℝ (x - q.1) (ω (q.1 + q.2 • (x - q.1)))
      have h8 : ‖q.2 ^ n‖ ≤ 1 := by
        rw [norm_pow, Real.norm_of_nonneg h3.1]
        exact pow_le_one₀ h3.1 h3.2
      refine (norm_smul_le (q.2 ^ n) ((FormFibre.equivL V F n).symm
        ((ω (q.1 + q.2 • (x - q.1))).curryLeft (x - q.1)))).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) h8).trans ?_
      rw [FormFibre.norm_eq_formNorm, FormFibre.norm_eq_formNorm]
      exact h7.trans (mul_le_mul_of_nonneg_right
        (h.norm_sub_le x hx _ (h.subset h2)) (formNorm_nonneg _))
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul R.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h4
  have h5 : AEMeasurable (fun q : V × ℝ =>
      ‖(FormFibre.equivL V F (n + 1)).symm (ω (q.1 + q.2 • (x - q.1)))‖ₑ) m :=
    ((FormFibre.equivL V F (n + 1)).symm.continuous.comp_stronglyMeasurable
      (hω.comp_measurable (by fun_prop))).eNorm.aemeasurable
  have h6 := ENNReal.lintegral_mul_le_Lp_mul_Lq m Real.HolderConjugate.two_two h5
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, hm1] at h6
  refine (ENNReal.rpow_le_rpow (h1.trans (mul_le_mul_right h6 _)) zero_le_two).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul]
  norm_num

private theorem setLIntegral_le (h : IsConvexMean ρ Ω B S R) {g : V → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in Ω, ∫⁻ q, g (q.1 + q.2 • (x - q.1)) ∂(ρ.prod (volume.restrict (Icc (0 : ℝ) 1))) ≤
      2 ^ finrank ℝ V * (1 + S * volume Ω) * ∫⁻ x in Ω, g x := by
  have := h.isProbabilityMeasure
  rw [← lintegral_indicator h.isOpen.measurableSet g]
  refine (setLIntegral_mono_ae' h.isOpen.measurableSet (Eventually.of_forall fun x hx => ?_)).trans
    (h.isConeBound _ (hg.indicator h.isOpen.measurableSet))
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.ae_mem,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with q h2 h3
  rw [indicator_of_mem]
  refine h.segment_subset x hx _ h2 ?_
  rw [segment_eq_image']
  exact ⟨q.2, h3, rfl⟩

/-- **The cone operator is bounded in `L²`**, for the norm of forms that comes from the inner
product. -/
theorem memLp_coneForm (h : IsConvexMean ρ Ω B S R)
    (hω : MemLp (fun x => (FormFibre.equivL V F (n + 1)).symm (ω x)) 2 (volume.restrict Ω)) :
    MemLp (fun x => (FormFibre.equivL V F n).symm (coneForm ρ ω x)) 2 (volume.restrict Ω) ∧
      eLpNorm (fun x => (FormFibre.equivL V F n).symm (coneForm ρ ω x)) 2 (volume.restrict Ω) ≤
        R * (2 ^ finrank ℝ V * (1 + S * volume Ω)) ^ (1 / 2 : ℝ) *
          eLpNorm (fun x => (FormFibre.equivL V F (n + 1)).symm (ω x)) 2 (volume.restrict Ω) := by
  have := h.isProbabilityMeasure
  have hΩ := h.isOpen.measurableSet
  have h0 : AEStronglyMeasurable ω (volume.restrict Ω) :=
    (FormFibre.equivL V F (n + 1)).continuous.comp_aestronglyMeasurable hω.aestronglyMeasurable
  have h1 : AEStronglyMeasurable (fun x => (FormFibre.equivL V F n).symm (coneForm ρ ω x))
      (volume.restrict Ω) :=
    (FormFibre.equivL V F n).symm.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_coneFormOn h.isConeBound measurableSet_Icc subset_rfl hΩ hΩ h.ae_mem
        h.segment_subset h0)
  have h2 : eLpNorm (fun x => (FormFibre.equivL V F n).symm (coneForm ρ ω x)) 2
      (volume.restrict Ω) ≤ R * (2 ^ finrank ℝ V * (1 + S * volume Ω)) ^ (1 / 2 : ℝ) *
        eLpNorm (fun x => (FormFibre.equivL V F (n + 1)).symm (ω x)) 2 (volume.restrict Ω) := by
    obtain ⟨ω', hω', h3⟩ := h0
    have h4 : (fun x => (FormFibre.equivL V F n).symm (coneForm ρ ω x)) =ᵐ[volume.restrict Ω]
        fun x => (FormFibre.equivL V F n).symm (coneForm ρ ω' x) := by
      filter_upwards [ae_coneIntegrand_congr h.isConeBound measurableSet_Icc subset_rfl hΩ hΩ
        h.ae_mem h.segment_subset h3] with x hx
      exact congrArg _ (integral_congr_ae hx)
    have h5 : (fun x => (FormFibre.equivL V F (n + 1)).symm (ω x)) =ᵐ[volume.restrict Ω]
        fun x => (FormFibre.equivL V F (n + 1)).symm (ω' x) := h3.mono fun x hx => congrArg _ hx
    have h6 : StronglyMeasurable fun x => (FormFibre.equivL V F (n + 1)).symm (ω' x) :=
      (FormFibre.equivL V F (n + 1)).symm.continuous.comp_stronglyMeasurable hω'
    have h7 : ∫⁻ x in Ω, ‖(FormFibre.equivL V F n).symm (coneForm ρ ω' x)‖ₑ ^ (2 : ℝ) ≤
        (R : ℝ≥0∞) ^ (2 : ℝ) * (2 ^ finrank ℝ V * (1 + S * volume Ω) *
          ∫⁻ x in Ω, ‖(FormFibre.equivL V F (n + 1)).symm (ω' x)‖ₑ ^ (2 : ℝ)) := by
      refine (setLIntegral_mono_ae' hΩ (Eventually.of_forall fun x hx =>
        h.enorm_coneForm_sq_le hx hω')).trans ?_
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.coe_ne_top)]
      exact mul_le_mul_right (h.setLIntegral_le (h6.eNorm.pow_const _)) _
    rw [eLpNorm_congr_ae h4, eLpNorm_congr_ae h5, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      two_ne_zero ENNReal.ofNat_ne_top (h1.congr h4), eLpNorm_eq_lintegral_rpow_eNorm_toReal
      two_ne_zero ENNReal.ofNat_ne_top h6.aestronglyMeasurable, ENNReal.toReal_ofNat]
    refine (ENNReal.rpow_le_rpow h7 (by positivity)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _
      (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
      mul_assoc]
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h2.trans_lt ?_), h2⟩
  have := h.measure_lt_top.ne
  have := hω.eLpNorm_ne_top
  finiteness

/-- The operator depends only on the class of the form. -/
theorem ae_coneForm_congr (h : IsConvexMean ρ Ω B S R) {ω' : V → V [⋀^Fin (n + 1)]→L[ℝ] F}
    (hω : ω =ᵐ[volume.restrict Ω] ω') : coneForm ρ ω =ᵐ[volume.restrict Ω] coneForm ρ ω' := by
  have := h.isProbabilityMeasure
  filter_upwards [ae_coneIntegrand_congr h.isConeBound measurableSet_Icc subset_rfl
    h.isOpen.measurableSet h.isOpen.measurableSet h.ae_mem h.segment_subset hω] with x hx
  exact integral_congr_ae hx

theorem ae_coneForm_add (h : IsConvexMean ρ Ω B S R) {ω' : V → V [⋀^Fin (n + 1)]→L[ℝ] F}
    (hω : IntegrableOn ω Ω volume) (hω' : IntegrableOn ω' Ω volume) :
    coneForm ρ (ω + ω') =ᵐ[volume.restrict Ω] coneForm ρ ω + coneForm ρ ω' := by
  filter_upwards [h.ae_integrable hω, h.ae_integrable (hω'.smul (-1 : ℝ))] with x h1 h2
  have h3 : ω + ω' = ω - (-1 : ℝ) • ω' := by rw [neg_one_smul, sub_neg_eq_add]
  rw [h3, coneForm_sub_apply h1 h2, coneForm_const_smul, Pi.smul_apply, neg_one_smul,
    sub_neg_eq_add]
  rfl

end IsConvexMean

/-! ### The operator on the `L²` forms -/

namespace LpForm

/-- A form on a Euclidean space `V` as a function on `V`, without tangent spaces. -/
noncomputable def flat {μ : Measure V} (u : LpForm 𝓘(ℝ, V) F n 2 μ) : V → V [⋀^Fin n]→L[ℝ] F :=
  fun x => u x

variable {μ : Measure V}

theorem memLp_flat (u : LpForm 𝓘(ℝ, V) F n 2 μ) :
    MemLp (fun x => (FormFibre.equivL V F n).symm (u.flat x)) 2 μ :=
  memLpForm_iff_memLp.1 u.memLpForm

theorem flat_add (u v : LpForm 𝓘(ℝ, V) F n 2 μ) : (u + v).flat =ᵐ[μ] u.flat + v.flat :=
  coeFn_add u v

theorem flat_sub (u v : LpForm 𝓘(ℝ, V) F n 2 μ) : (u - v).flat =ᵐ[μ] u.flat - v.flat :=
  coeFn_sub u v

theorem flat_smul {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (c : 𝕜)
    (u : LpForm 𝓘(ℝ, V) F n 2 μ) : (c • u).flat =ᵐ[μ] c • u.flat := coeFn_smul c u

theorem flat_toLp {η : V → V [⋀^Fin n]→L[ℝ] F} (hη : MemLpForm 𝓘(ℝ, V) η 2 μ) :
    (hη.toLp).flat =ᵐ[μ] η := coeFn_toLp hη

theorem ext_flat {u v : LpForm 𝓘(ℝ, V) F n 2 μ} (h : u.flat =ᵐ[μ] v.flat) : u = v := ext h

/-- The norm of a form on a Euclidean space, without tangent spaces. -/
theorem norm_eq_eLpNorm_flat (u : LpForm 𝓘(ℝ, V) F n 2 μ) :
    ‖u‖ = (eLpNorm (fun x => (FormFibre.equivL V F n).symm (u.flat x)) 2 μ).toReal := by
  rw [norm_def, ← eLpNorm_norm _ u.memLp_flat.aestronglyMeasurable]
  exact congrArg (fun f => (eLpNorm f 2 μ).toReal) (funext fun x => formNorm_tangentSpace u.flat x)

end LpForm

namespace IsConvexMean

theorem integrableOn_flat (h : IsConvexMean ρ Ω B S R)
    (u : LpForm 𝓘(ℝ, V) F n 2 (volume.restrict Ω)) : IntegrableOn u.flat Ω volume := by
  have := h.isFiniteMeasure
  exact (FormFibre.equivL V F n).symm.integrable_comp_iff.1 (u.memLp_flat.integrable one_le_two)

theorem memLpForm_coneForm (h : IsConvexMean ρ Ω B S R)
    (u : LpForm 𝓘(ℝ, V) F (n + 1) 2 (volume.restrict Ω)) :
    MemLpForm 𝓘(ℝ, V) (coneForm ρ u.flat) 2 (volume.restrict Ω) :=
  memLpForm_iff_memLp.2 (h.memLp_coneForm u.memLp_flat).1

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

variable (F 𝕜 n) in
/-- **The averaged cone operator on the `L²` forms** on a bounded convex open set. -/
noncomputable def coneLp (h : IsConvexMean ρ Ω B S R) :
    LpForm 𝓘(ℝ, V) F (n + 1) 2 (volume.restrict Ω) →L[𝕜]
      LpForm 𝓘(ℝ, V) F n 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun u => (h.memLpForm_coneForm u).toLp
      map_add' := fun u v => LpForm.ext_flat <|
        (LpForm.flat_toLp _).trans <| (h.ae_coneForm_congr (LpForm.flat_add u v)).trans <|
          (h.ae_coneForm_add (h.integrableOn_flat u) (h.integrableOn_flat v)).trans <|
            ((LpForm.flat_toLp (h.memLpForm_coneForm u)).symm.add
              (LpForm.flat_toLp (h.memLpForm_coneForm v)).symm).trans (LpForm.flat_add _ _).symm
      map_smul' := fun c u => LpForm.ext_flat <|
        (LpForm.flat_toLp _).trans <| (h.ae_coneForm_congr (LpForm.flat_smul c u)).trans <| by
          rw [coneForm_const_smul]
          exact ((LpForm.flat_toLp (h.memLpForm_coneForm u)).symm.const_smul c).trans
            (LpForm.flat_smul c _).symm }
    (R * √(2 ^ finrank ℝ V * (1 + S * (volume Ω).toReal))) fun u => by
      have h1 := (h.memLp_coneForm u.memLp_flat).2
      have h2 := h.measure_lt_top.ne
      have h3 := u.memLp_flat.eLpNorm_ne_top
      have h4 := ENNReal.toReal_mono (by finiteness) h1
      rw [LpForm.norm_eq_eLpNorm_flat, LpForm.norm_eq_eLpNorm_flat u]
      refine (le_of_eq ?_).trans (h4.trans (le_of_eq ?_))
      · exact congrArg ENNReal.toReal (eLpNorm_congr_ae
          ((LpForm.flat_toLp (h.memLpForm_coneForm u)).mono fun x hx => congrArg _ hx))
      · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow,
          ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_mul]
        simp

theorem flat_coneLp (h : IsConvexMean ρ Ω B S R)
    (u : LpForm 𝓘(ℝ, V) F (n + 1) 2 (volume.restrict Ω)) :
    (h.coneLp F n 𝕜 u).flat =ᵐ[volume.restrict Ω] coneForm ρ u.flat := LpForm.flat_toLp _

theorem norm_coneLp_le (h : IsConvexMean ρ Ω B S R) :
    ‖h.coneLp F n 𝕜‖ ≤ R * √(2 ^ finrank ℝ V * (1 + S * (volume Ω).toReal)) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-! ### The mean -/

theorem le_smul_restrict (h : IsConvexMean ρ Ω B S R) :
    ρ ≤ (S : ℝ≥0∞) • (volume : Measure V).restrict Ω := by
  rw [← Measure.restrict_eq_self_of_ae_mem (h.ae_mem.mono fun _ hy => h.subset hy),
    ← Measure.restrict_smul]
  exact Measure.restrict_mono_measure h.le_smul Ω

theorem ae_of_ae (h : IsConvexMean ρ Ω B S R) {q : V → Prop}
    (hq : ∀ᵐ x ∂((volume : Measure V).restrict Ω), q x) : ∀ᵐ y ∂ρ, q y :=
  ((Measure.absolutelyContinuous_of_le h.le_smul_restrict).trans
    Measure.smul_absolutelyContinuous).ae_le hq

private theorem memLp_apply (h : IsConvexMean ρ Ω B S R)
    (u : LpForm 𝓘(ℝ, V) F 0 2 (volume.restrict Ω)) :
    MemLp (fun x => (FormFibre.equivL V F 0).symm (u.flat x)) 2 ρ :=
  (u.memLp_flat.smul_measure ENNReal.coe_ne_top).mono_measure h.le_smul_restrict

private theorem integrable_apply (h : IsConvexMean ρ Ω B S R)
    (u : LpForm 𝓘(ℝ, V) F 0 2 (volume.restrict Ω)) : Integrable (fun y => u.flat y ![]) ρ := by
  have := h.isProbabilityMeasure
  exact (ContinuousAlternatingMap.apply ℝ V F ![]).integrable_comp
    ((FormFibre.equivL V F 0).symm.integrable_comp_iff.1 ((h.memLp_apply u).integrable one_le_two))

private theorem enorm_integral_flat_le (h : IsConvexMean ρ Ω B S R)
    (u : LpForm 𝓘(ℝ, V) F 0 2 (volume.restrict Ω)) :
    ‖∫ y, u.flat y ![] ∂ρ‖ₑ ≤ (S : ℝ≥0∞) ^ (1 / 2 : ℝ) *
      eLpNorm (fun x => (FormFibre.equivL V F 0).symm (u.flat x)) 2 (volume.restrict Ω) := by
  have := h.isProbabilityMeasure
  have h1 := (h.memLp_apply u).aestronglyMeasurable
  have h2 : ∫⁻ y, ‖u.flat y ![]‖ₑ ∂ρ =
      eLpNorm (fun x => (FormFibre.equivL V F 0).symm (u.flat x)) 1 ρ := by
    rw [eLpNorm_one_eq_lintegral_eNorm h1]
    refine lintegral_congr fun y => ?_
    rw [← ofReal_norm, ← ofReal_norm, FormFibre.norm_eq_formNorm]
    exact congrArg ENNReal.ofReal (formNorm_of_isEmpty (u.flat y)).symm
  refine (eNorm_integral_le_lintegral_eNorm _).trans (h2.trans_le ?_)
  refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans ?_
  refine (eLpNorm_mono_measure _ h.le_smul_restrict).trans (le_of_eq ?_)
  rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top _ _ u.memLp_flat.aestronglyMeasurable,
    smul_eq_mul]
  simp

variable (F 𝕜) in
/-- **The mean `∫ f dρ`** of the functions in `L²` on `Ω`, as a bounded linear map on the forms of
degree 0. -/
noncomputable def meanLp (h : IsConvexMean ρ Ω B S R) :
    LpForm 𝓘(ℝ, V) F 0 2 (volume.restrict Ω) →L[𝕜] F :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ y, u.flat y ![] ∂ρ
      map_add' := fun u v => by
        rw [← integral_add (h.integrable_apply u) (h.integrable_apply v)]
        exact integral_congr_ae ((h.ae_of_ae (LpForm.flat_add u v)).mono fun y hy =>
          congrArg (fun α : V [⋀^Fin 0]→L[ℝ] F => α ![]) hy)
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae ((h.ae_of_ae (LpForm.flat_smul c u)).mono fun y hy =>
          congrArg (fun α : V [⋀^Fin 0]→L[ℝ] F => α ![]) hy) }
    √S fun u => by
      have h1 := u.memLp_flat.eLpNorm_ne_top
      have h2 := ENNReal.toReal_mono (by finiteness) (h.enorm_integral_flat_le u)
      rw [toReal_eNorm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
        ← Real.sqrt_eq_rpow, ← LpForm.norm_eq_eLpNorm_flat] at h2
      exact h2

theorem meanLp_apply (h : IsConvexMean ρ Ω B S R)
    (u : LpForm 𝓘(ℝ, V) F 0 2 (volume.restrict Ω)) :
    h.meanLp F 𝕜 u = ∫ y, u.flat y ![] ∂ρ := rfl

theorem norm_meanLp_le (h : IsConvexMean ρ Ω B S R) : ‖h.meanLp F 𝕜‖ ≤ √S :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

variable (F 𝕜) in
/-- The constant functions, as forms of degree 0 in `L²` on `Ω`. -/
noncomputable def constLp (h : IsConvexMean ρ Ω B S R) :
    F →L[𝕜] LpForm 𝓘(ℝ, V) F 0 2 (volume.restrict Ω) :=
  have := h.isFiniteMeasure
  (LpForm.functionIsometry 𝓘(ℝ, V) F 2 (volume.restrict Ω) 𝕜).toContinuousLinearEquiv ∘L
    Lp.constL 2 (volume.restrict Ω) 𝕜

theorem flat_constLp (h : IsConvexMean ρ Ω B S R) (c : F) :
    (h.constLp F 𝕜 c).flat =ᵐ[volume.restrict Ω]
      fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c := by
  have := h.isFiniteMeasure
  filter_upwards [LpForm.coeFn_functionIsometry (I := 𝓘(ℝ, V)) 𝕜
    (Lp.constL 2 (volume.restrict Ω) 𝕜 c), Lp.coeFn_const (p := 2) (μ := volume.restrict Ω) c]
      with x h1 h2
  refine h1.trans ?_
  rw [mzeroForm]
  exact congrArg _ h2

/-! ### The homotopy -/

theorem isLocallyHaarOn (h : IsConvexMean ρ Ω B S R) :
    IsLocallyHaarOn 𝓘(ℝ, V) Ω ((volume : Measure V).restrict Ω) :=
  (isLocallyHaarOn_univ_of_isAddHaar volume).restrict h.isOpen (subset_univ _)

theorem meanLp_constLp (h : IsConvexMean ρ Ω B S R) (c : F) [CompleteSpace F] :
    h.meanLp F 𝕜 (h.constLp F 𝕜 c) = c := by
  have := h.isProbabilityMeasure
  rw [meanLp_apply, integral_congr_ae ((h.ae_of_ae (h.flat_constLp (𝕜 := 𝕜) c)).mono fun y hy =>
    congrArg (fun α : V [⋀^Fin 0]→L[ℝ] F => α ![]) hy)]
  exact integral_const c |>.trans (by simp)

variable (F 𝕜) in
/-- The projection of the homotopy: the mean in degree 0, and 0 in positive degrees. -/
noncomputable def coeff (h : IsConvexMean ρ Ω B S R) :
    ∀ p, LpForm 𝓘(ℝ, V) F p 2 (volume.restrict Ω) →L[𝕜] F
  | 0 => h.meanLp F 𝕜
  | _ + 1 => 0

variable (F 𝕜) in
/-- The inclusion of the constant functions in degree 0, and 0 in positive degrees. -/
noncomputable def incl (h : IsConvexMean ρ Ω B S R) :
    ∀ p, F →L[𝕜] LpForm 𝓘(ℝ, V) F p 2 (volume.restrict Ω)
  | 0 => h.constLp F 𝕜
  | _ + 1 => 0

variable [CompleteSpace F]

theorem mhasWeakExtDeriv_iff_flat (h : IsConvexMean ρ Ω B S R)
    {u : LpForm 𝓘(ℝ, V) F n 2 (volume.restrict Ω)}
    {v : LpForm 𝓘(ℝ, V) F (n + 1) 2 (volume.restrict Ω)} :
    (u, v) ∈ LpForm.weakGraph 𝓘(ℝ, V) F n 2 (volume.restrict Ω) Ω 𝕜 ↔
      HasWeakExtDeriv Ω u.flat v.flat volume :=
  (LpForm.mem_weakGraph_iff h.isLocallyHaarOn).trans (mhasWeakExtDeriv_iff volume)

theorem mem_l2Closed_incl (h : IsConvexMean ρ Ω B S R) (p : ℕ) (c : F) :
    h.incl F 𝕜 p c ∈ LpForm.l2Closed 𝓘(ℝ, V) F (volume.restrict Ω) Ω 𝕜 p := by
  cases p with
  | zero =>
    refine (LpForm.mem_l2Closed_iff h.isLocallyHaarOn).2 ?_
    exact (MHasWeakExtDeriv.const (I := 𝓘(ℝ, V)) h.isOpen c).congr_ae h.isLocallyHaarOn subset_rfl
      ((h.flat_constLp (𝕜 := 𝕜) c).mono fun x hx _ => hx.symm) (ae_of_all _ fun _ _ => rfl)
  | succ p => exact Submodule.zero_mem _

omit [CompleteSpace F] in
theorem coeff_eq_zero (h : IsConvexMean ρ Ω B S R) (p : ℕ) :
    ∀ v ∈ LpForm.l2Exact 𝓘(ℝ, V) F (volume.restrict Ω) Ω 𝕜 p, h.coeff F 𝕜 p v = 0 := by
  cases p with
  | zero =>
    intro v hv
    rw [LpForm.mem_l2Exact_zero.1 hv, map_zero]
  | succ p => exact fun _ _ => rfl

private theorem integral_flat_eq (h : IsConvexMean ρ Ω B S R)
    (u : LpForm 𝓘(ℝ, V) F 0 2 (volume.restrict Ω)) : ∫ y, u.flat y ∂ρ =
      ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (h.meanLp F 𝕜 u) := by
  have := h.isProbabilityMeasure
  have h1 := (FormFibre.equivL V F 0).symm.integrable_comp_iff.1
    ((h.memLp_apply u).integrable one_le_two)
  ext v
  rw [Subsingleton.elim v ![]]
  exact ((ContinuousAlternatingMap.apply ℝ V F ![]).integral_comp_comm h1).symm

/-- **The homotopy formula in `L²`**: on a bounded convex open set `u - ∫ u dρ = d (K u) + K (d u)`,
where the mean `∫ u dρ` is present only in degree 0. -/
theorem isHomotopy_coneLp (h : IsConvexMean ρ Ω B S R) :
    IsHomotopy (fun p => LpForm.weakGraph 𝓘(ℝ, V) F p 2 (volume.restrict Ω) Ω 𝕜)
      (fun p => LpForm.weakGraph 𝓘(ℝ, V) F p 2 (volume.restrict Ω) Ω 𝕜) (fun p => h.coneLp F p 𝕜)
      fun p => ContinuousLinearMap.id 𝕜 _ - h.incl F 𝕜 p ∘L h.coeff F 𝕜 p where
  zero := fun u hu => by
    have := h.isProbabilityMeasure
    have h1 := (h.mhasWeakExtDeriv_iff_flat.1 hu).ae_eq_integral_add_coneForm h.convex h.isCompact
      h.subset h.ae_mem h.le_smul
    rw [← ae_restrict_iff' h.isOpen.measurableSet] at h1
    refine LpForm.ext_flat ?_
    filter_upwards [h1, LpForm.flat_sub u.1 (h.constLp F 𝕜 (h.meanLp F 𝕜 u.1)),
      h.flat_coneLp (𝕜 := 𝕜) u.2, h.flat_constLp (𝕜 := 𝕜) (h.meanLp F 𝕜 u.1)] with x h3 h4 h5 h6
    refine h5.trans (Eq.trans ?_ h4.symm)
    rw [Pi.sub_apply, h6, h3, h.integral_flat_eq (𝕜 := 𝕜), add_sub_cancel_left]
  succ := fun p u hu => by
    have := h.isProbabilityMeasure
    have h1 := (h.mhasWeakExtDeriv_iff_flat.1 hu).coneForm h.convex h.isCompact h.subset h.ae_mem
      h.le_smul
    refine (LpForm.mem_weakGraph_iff h.isLocallyHaarOn).2 ?_
    refine ((mhasWeakExtDeriv_iff volume).2 h1).congr_ae h.isLocallyHaarOn subset_rfl
      ((h.flat_coneLp (𝕜 := 𝕜) u.1).mono fun x hx _ => hx.symm) ?_
    have h2 : (ContinuousLinearMap.id 𝕜 (LpForm 𝓘(ℝ, V) F (p + 1) 2 (volume.restrict Ω)) -
        h.incl F 𝕜 (p + 1) ∘L h.coeff F 𝕜 (p + 1)) u.1 = u.1 := sub_eq_self.2 rfl
    rw [h2]
    filter_upwards [LpForm.coeFn_sub u.1 (h.coneLp F (p + 1) 𝕜 u.2),
      h.flat_coneLp (𝕜 := 𝕜) u.2] with x h3 h4 _
    exact (h3.trans (congrArg (u.1.flat x - ·) h4)).symm

end IsConvexMean
