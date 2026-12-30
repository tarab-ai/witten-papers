/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Weak
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Rules for the weak exterior derivative

* `extDeriv_smul_of_differentiableAt`: the product rule for Mathlib's `extDeriv`.
* `HasWeakExtDeriv.of_contDiffOn`: for a `C^1` form the weak derivative is Mathlib's `extDeriv`.
* `HasWeakExtDeriv.smooth_smul`: the product rule `d(χ ω) = dχ ∧ ω + χ dω` for a smooth `χ`.
* `HasWeakExtDeriv.of_locally`: gluing; the weak derivative is a local notion.
-/

open MeasureTheory Set
open ContinuousAlternatingMap (oneWedge oneWedgeL oneWedge_smul sum_oneWedge smul_oneWedge
  add_oneWedge alternatizeUncurryFinCLM alternatizeUncurryFin)
open scoped Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section LocallyIntegrable

variable {E G H W : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set E} {μ : Measure E}

/-- A continuous function times a locally integrable one, for any continuous bilinear product, is
locally integrable. -/
theorem MeasureTheory.LocallyIntegrableOn.bilin_continuousOn (B : G →L[ℝ] H →L[ℝ] W) (hU : IsOpen U)
    {g : E → G} {f : E → H} (hf : LocallyIntegrableOn f U μ) (hg : ContinuousOn g U) :
    LocallyIntegrableOn (fun x => B (g x) (f x)) U μ := by
  intro x hx
  obtain ⟨s, hs, hfs⟩ := hf x hx
  rw [hU.nhdsWithin_eq hx] at hs ⊢
  have ht : {y | ‖g y‖ < ‖g x‖ + 1} ∈ 𝓝 x :=
    ((hg.continuousAt (hU.mem_nhds hx)).norm.eventually_lt continuousAt_const (lt_add_one _))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (Filter.inter_mem hs ht) (hU.mem_nhds hx))
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
  have hfb : IntegrableOn f (Metric.ball x r) μ := hfs.mono_set fun y hy => (hball hy).1.1
  refine Integrable.mono' (hfb.norm.const_mul (‖B‖ * (‖g x‖ + 1))) ?_ ?_
  · exact B.aestronglyMeasurable_comp₂
      ((hg.mono fun y hy => (hball hy).2).aestronglyMeasurable measurableSet_ball)
      hfb.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    refine (B.le_opNorm₂ _ _).trans ?_
    gcongr
    exact (hball hy).1.2.le

end LocallyIntegrable

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ}

/-- `alternatizeUncurryFin f = ∑ i, c i ∧ f (b i)` for a basis `b` with dual basis `c`. -/
theorem ContinuousAlternatingMap.alternatizeUncurryFin_eq_sum_oneWedge [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (f : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F) :
    alternatizeUncurryFin f =
      ∑ i, oneWedge (LinearMap.toContinuousLinearMap (b.coord i)) (f (b i)) := by
  have h : f = ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (f (b i)) := by
    ext1 u
    rw [_root_.sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply]
    conv_lhs => rw [← b.sum_repr u, _root_.map_sum]
    simp only [_root_.map_smul]
  conv_lhs => rw [h, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, _root_.map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (ContinuousAlternatingMap.oneWedge_eq_alternatizeUncurryFin _ _).symm

/-- **Product rule** `d(χ ω) = dχ ∧ ω + χ dω` for Mathlib's exterior derivative. -/
theorem extDeriv_smul_of_differentiableAt {χ : E → ℝ} {ω : E → E [⋀^Fin n]→L[ℝ] F} {x : E}
    (hχ : DifferentiableAt ℝ χ x) (hω : DifferentiableAt ℝ ω x) :
    extDeriv (fun y => χ y • ω y) x =
      oneWedge (fderiv ℝ χ x) (ω x) + χ x • extDeriv ω x := by
  change alternatizeUncurryFinCLM ℝ E F (fderiv ℝ (fun y => χ y • ω y) x) = _
  rw [fderiv_fun_smul hχ hω, _root_.map_add, _root_.map_smul,
    ContinuousAlternatingMap.oneWedge_eq_alternatizeUncurryFin]
  exact add_comm _ _

/-- The product of a test function and a smooth function is a test function. -/
theorem IsTestFunction.mul_smooth {U : Set E} {φ χ : E → ℝ} (hφ : IsTestFunction U φ)
    (hχ : ContDiff ℝ ∞ χ) : IsTestFunction U fun x => φ x * χ x where
  contDiff := hφ.contDiff.mul hχ
  hasCompactSupport := hφ.hasCompactSupport.mul_right
  tsupport_subset := tsupport_mul_subset_left.trans hφ.tsupport_subset

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {U : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {ω : E → E [⋀^Fin n]→L[ℝ] F} {η : E → E [⋀^Fin (n + 1)]→L[ℝ] F}

namespace HasWeakExtDeriv

/-- For a `C^1` form on an open set the weak exterior derivative is the exterior derivative. -/
theorem of_contDiffOn [CompleteSpace F] (hU : IsOpen U) (hω : ContDiffOn ℝ 1 ω U) :
    HasWeakExtDeriv U ω (extDeriv ω) μ := by
  have := FiniteDimensional.proper_real E
  have hfd : ContinuousOn (fderiv ℝ ω) U := hω.continuousOn_fderiv_of_isOpen hU le_rfl
  have hcd : ContinuousOn (extDeriv ω) U :=
    (alternatizeUncurryFinCLM ℝ E F).continuous.comp_continuousOn hfd
  have hl0 : LocallyIntegrableOn ω U μ := hω.continuousOn.locallyIntegrableOn hU.measurableSet
  have hl2 : LocallyIntegrableOn (extDeriv ω) U μ := hcd.locallyIntegrableOn hU.measurableSet
  refine ⟨hU, hl0, hl2, fun φ hφ => ?_⟩
  let b := Module.finBasis ℝ E
  let L := fun i => oneWedgeL E F n (LinearMap.toContinuousLinearMap (b.coord i))
  have hv : ∀ v : E, LocallyIntegrableOn (fun x => fderiv ℝ ω x v) U μ := fun v =>
    (hfd.clm_apply continuousOn_const).locallyIntegrableOn hU.measurableSet
  have I1 : ∀ i, Integrable (fun x => φ x • fderiv ℝ ω x (b i)) μ := fun i =>
    (hv (b i)).integrable_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hφ.contDiff.continuous
      hφ.hasCompactSupport hφ.tsupport_subset
  have I2 : ∀ i, Integrable (fun x => fderiv ℝ φ x (b i) • ω x) μ := fun i =>
    integrable_smul hl0 (hφ.fderiv_apply (b i))
  have hparts : ∀ i, ∫ x, φ x • fderiv ℝ ω x (b i) ∂μ = -∫ x, fderiv ℝ φ x (b i) • ω x ∂μ :=
    fun i =>
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (I2 i) (I1 i) (integrable_smul hl0 hφ)
      (fun x _ => hφ.contDiff.differentiable (by simp) x) fun x hx =>
        (hω.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hφ.tsupport_subset hx))
  calc ∫ x, φ x • extDeriv ω x ∂μ = ∫ x, ∑ i, L i (φ x • fderiv ℝ ω x (b i)) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change φ x • alternatizeUncurryFin (fderiv ℝ ω x) = _
        rw [ContinuousAlternatingMap.alternatizeUncurryFin_eq_sum_oneWedge b, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => ((L i).map_smul _ _).symm
    _ = ∑ i, L i (∫ x, φ x • fderiv ℝ ω x (b i) ∂μ) := by
        rw [integral_finsetSum _ fun i _ => (L i).integrable_comp (I1 i)]
        exact Finset.sum_congr rfl fun i _ => (L i).integral_comp_comm (I1 i)
    _ = -∑ i, L i (∫ x, fderiv ℝ φ x (b i) • ω x ∂μ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hparts i, _root_.map_neg]
    _ = -∫ x, ∑ i, L i (fderiv ℝ φ x (b i) • ω x) ∂μ := by
        rw [integral_finsetSum _ fun i _ => (L i).integrable_comp (I2 i)]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => ((L i).integral_comp_comm (I2 i)).symm)
    _ = -∫ x, oneWedge (fderiv ℝ φ x) (ω x) ∂μ := by
        refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
        change _ = oneWedge (fderiv ℝ φ x) (ω x)
        conv_rhs => rw [(fderiv ℝ φ x).eq_sum_coord b, sum_oneWedge]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_oneWedge]
        exact (L i).map_smul _ _

/-- **Product rule** `d(χ ω) = dχ ∧ ω + χ dω` for a smooth function `χ`. -/
theorem smooth_smul (h : HasWeakExtDeriv U ω η μ) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    HasWeakExtDeriv U (fun x => χ x • ω x)
      (fun x => oneWedge (fderiv ℝ χ x) (ω x) + χ x • η x) μ := by
  have L1 : LocallyIntegrableOn (fun x => χ x • ω x) U μ :=
    h.locallyIntegrableOn.bilin_continuousOn (ContinuousLinearMap.lsmul ℝ ℝ) h.isOpen
      hχ.continuous.continuousOn
  have L2 : LocallyIntegrableOn (fun x => χ x • η x) U μ :=
    h.locallyIntegrableOn_deriv.bilin_continuousOn (ContinuousLinearMap.lsmul ℝ ℝ) h.isOpen
      hχ.continuous.continuousOn
  have L3 : LocallyIntegrableOn (fun x => oneWedge (fderiv ℝ χ x) (ω x)) U μ :=
    h.locallyIntegrableOn.bilin_continuousOn (oneWedgeL E F n) h.isOpen
      (hχ.continuous_fderiv (by simp)).continuousOn
  refine ⟨h.isOpen, L1, L3.add L2, fun φ hφ => ?_⟩
  have e1 := h.integral_smul_eq _ (hφ.mul_smooth hχ)
  have e2 : ∀ x, oneWedge (fderiv ℝ (fun x => φ x * χ x) x) (ω x) =
      φ x • oneWedge (fderiv ℝ χ x) (ω x) + oneWedge (fderiv ℝ φ x) (χ x • ω x) := fun x => by
    rw [fderiv_fun_mul (hφ.contDiff.differentiable (by simp) x) (hχ.differentiable (by simp) x),
      add_oneWedge, smul_oneWedge, smul_oneWedge, oneWedge_smul]
  simp_rw [e2] at e1
  rw [integral_add (integrable_smul L3 hφ) (integrable_oneWedge L1 hφ)] at e1
  simp_rw [smul_add, ← mul_smul]
  have I2 := integrable_smul L2 hφ
  simp_rw [← mul_smul] at I2
  rw [integral_add (integrable_smul L3 hφ) I2, e1]
  abel

/-- **Gluing.** If every point of the open set `U` has a neighbourhood on which `dω = η`, then
`dω = η` on `U`. -/
theorem of_locally (hU : IsOpen U) (h : ∀ x ∈ U, ∃ V, x ∈ V ∧ HasWeakExtDeriv V ω η μ) :
    HasWeakExtDeriv U ω η μ := by
  have hloc : ∀ {G : Type _} [NormedAddCommGroup G] {f : E → G},
      (∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ LocallyIntegrableOn f V μ) → LocallyIntegrableOn f U μ := by
    intro G _ f hf x hx
    obtain ⟨V, hV, hxV, hfV⟩ := hf x hx
    have := hfV x hxV
    rw [hV.nhdsWithin_eq hxV] at this
    exact this.filter_mono nhdsWithin_le_nhds
  have H1 : LocallyIntegrableOn ω U μ := hloc fun x hx =>
    let ⟨V, hxV, hh⟩ := h x hx; ⟨V, hh.isOpen, hxV, hh.locallyIntegrableOn⟩
  have H2 : LocallyIntegrableOn η U μ := hloc fun x hx =>
    let ⟨V, hxV, hh⟩ := h x hx; ⟨V, hh.isOpen, hxV, hh.locallyIntegrableOn_deriv⟩
  refine ⟨hU, H1, H2, fun φ hφ => ?_⟩
  choose! V hxV hV using h
  have hVo : ∀ x ∈ U, IsOpen (V x) := fun x hx => (hV x hx).isOpen
  obtain ⟨t, ht⟩ := hφ.hasCompactSupport.isCompact.elim_nhds_subcover' (fun x _ => V x)
    (fun x hx => (hVo x (hφ.tsupport_subset hx)).mem_nhds (hxV x (hφ.tsupport_subset hx)))
  have hmem : ∀ i : t, (i : E) ∈ U := fun i => hφ.tsupport_subset i.1.2
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ E)
    (isClosed_tsupport φ) (fun i : t => V i) (fun i => hVo _ (hmem i)) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  have hψ : ∀ i : t, IsTestFunction (V i) fun x => φ x * ρ i x := fun i =>
    ⟨hφ.contDiff.mul (ρ i).contMDiff.contDiff, hφ.hasCompactSupport.mul_right,
      tsupport_mul_subset_right.trans (hρ i)⟩
  have hsum : ∀ x, φ x = ∑ i, φ x * ρ i x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [← Finset.mul_sum, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one hx, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hd : ∀ x, fderiv ℝ φ x = ∑ i, fderiv ℝ (fun y => φ y * ρ i y) x := by
    intro x
    conv_lhs => rw [funext hsum]
    exact fderiv_fun_sum fun i _ => (hψ i).contDiff.differentiable (by simp) x
  calc ∫ x, φ x • η x ∂μ = ∫ x, ∑ i, (φ x * ρ i x) • η x ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change φ x • η x = ∑ i, (φ x * ρ i x) • η x
        rw [← Finset.sum_smul, ← hsum x]
    _ = ∑ i, ∫ x, (φ x * ρ i x) • η x ∂μ :=
        integral_finsetSum _ fun i _ =>
          integrable_smul (hV _ (hmem i)).locallyIntegrableOn_deriv (hψ i)
    _ = ∑ i, -∫ x, oneWedge (fderiv ℝ (fun y => φ y * ρ i y) x) (ω x) ∂μ :=
        Finset.sum_congr rfl fun i _ => (hV _ (hmem i)).integral_smul_eq _ (hψ i)
    _ = -∫ x, ∑ i, oneWedge (fderiv ℝ (fun y => φ y * ρ i y) x) (ω x) ∂μ := by
        rw [Finset.sum_neg_distrib]
        exact congrArg _ (integral_finsetSum _ fun i _ =>
          integrable_oneWedge (hV _ (hmem i)).locallyIntegrableOn (hψ i)).symm
    _ = -∫ x, oneWedge (fderiv ℝ φ x) (ω x) ∂μ := by
        refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
        change ∑ i, oneWedge (fderiv ℝ (fun y => φ y * ρ i y) x) (ω x) =
          oneWedge (fderiv ℝ φ x) (ω x)
        rw [hd x, sum_oneWedge]

end HasWeakExtDeriv
