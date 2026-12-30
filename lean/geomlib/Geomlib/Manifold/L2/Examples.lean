/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Examples
import Geomlib.Manifold.L2.Codiff
import Geomlib.Manifold.L2.Comparison

/-!
# Examples for the exterior derivative and the codifferential on `L^p`

* On the interval `(0, 1)` the function `x` belongs to the domain of the maximal exterior derivative
  and not to the domain of the minimal one: `extDerivMin_ne_extDeriv`. The reason is
  `integral_eq_zero_of_mem_graph_extDerivMin`: the integral over the interval vanishes on the range
  of the minimal operator, and the integral of `dx` is `1`.
* On the line the codifferential of `u dx` is `-u'`: `weakCodiff_smul_dt`. This fixes the sign and
  the factor.
-/

open MeasureTheory Set Filter Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace FormExamples

/-! ### Forms on the line -/

theorem const_injective {a b : ℝ} (h : const ℝ a = const ℝ b) : a = b :=
  DFunLike.congr_fun h (0 : Fin 0 → ℝ)

theorem formInner_const (a b : ℝ) : formInner ℝ (const ℝ a) (const ℝ b) = a * b := by
  rw [formInner_eq (OrthonormalBasis.singleton (Fin 1) ℝ)]
  simp [const, mul_comm]

theorem formInner_smul_dt (a b : ℝ) : formInner ℝ (a • dt) (b • dt) = a * b := by
  rw [formInner_eq (OrthonormalBasis.singleton (Fin 1) ℝ)]
  simp [dt_apply, mul_comm]

/-- A test form of degree `0` on the line is a smooth function with compact support. -/
theorem exists_eq_const_of_isTestForm {U : Set ℝ} {α : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ}
    (hα : IsTestForm 𝓘(ℝ, ℝ) U α) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ U ∧ (∀ x, α x = const ℝ (φ x)) ∧
        ∀ x, mextDeriv 𝓘(ℝ, ℝ) α x = deriv φ x • dt := by
  have h1 : ∀ x, α x = const ℝ (α x 0) := fun x => ContinuousAlternatingMap.ext fun v =>
    congrArg (α x) (Subsingleton.elim _ _)
  have h2 : ContDiff ℝ ∞ α := by
    have h3 := hα.contMDiffFormOn _ IsSmoothChart.refl
    rw [formInChart_refl, chartSet_refl] at h3
    exact contDiffOn_univ.1 h3
  have h4 : ContDiff ℝ ∞ fun x => α x 0 :=
    (ContinuousAlternatingMap.apply ℝ ℝ ℝ (0 : Fin 0 → ℝ)).contDiff.comp h2
  have h5 : tsupport (fun x => α x 0) ⊆ formSupport (I := 𝓘(ℝ, ℝ)) α :=
    closure_mono fun x hx h => hx (show α x 0 = 0 by rw [h]; rfl)
  refine ⟨fun x => α x 0, h4, hα.hasCompactFormSupport.of_isClosed_subset (isClosed_tsupport _) h5,
    h5.trans hα.formSupport_subset, h1, fun x => ?_⟩
  have h6 : α = zeroForm fun x => α x 0 := funext h1
  rw [mextDeriv_eq_extDeriv]
  conv_lhs => rw [h6, extDeriv_zeroForm]
  refine ContinuousAlternatingMap.ext fun v => ?_
  change fderiv ℝ (fun x => α x 0) x (v 0) = deriv (fun x => α x 0) x * dt v
  rw [dt_apply, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- The integral of the derivative of a function of class `C^1` with compact support is zero. -/
theorem integral_deriv_eq_zero {φ : ℝ → ℝ} (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x, deriv φ x = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => (h.differentiable one_ne_zero x).hasDerivAt)
    ((h.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv)
    (h.continuous.integrable_of_hasCompactSupport hc)

/-! ### The maximal and the minimal exterior derivative on an interval -/

section interval

/-- The Lebesgue measure of the interval `(0, 1)`. -/
noncomputable abbrev unitVolume : Measure ℝ := volume.restrict (Ioo 0 1)

theorem isLocallyHaarOn_unitVolume : IsLocallyHaarOn 𝓘(ℝ, ℝ) (Ioo 0 1) unitVolume :=
  (isLocallyHaarOn_univ_of_isAddHaar volume).restrict isOpen_Ioo (subset_univ _)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **On the range of the minimal exterior derivative the integral over the interval vanishes.** -/
theorem integral_eq_zero_of_mem_graph_extDerivMin {u : LpForm 𝓘(ℝ, ℝ) ℝ 0 p unitVolume}
    {v : LpForm 𝓘(ℝ, ℝ) ℝ 1 p unitVolume}
    (h : (u, v) ∈ (LpForm.extDerivMin 𝓘(ℝ, ℝ) ℝ 0 p unitVolume (Ioo 0 1) ℝ).graph) :
    ∫ x, (v x : ℝ [⋀^Fin 1]→L[ℝ] ℝ) (fun _ => 1) ∂unitVolume = 0 := by
  rw [LpForm.graph_extDerivMin isLocallyHaarOn_unitVolume] at h
  have h1 : IsClosed {z : LpForm 𝓘(ℝ, ℝ) ℝ 0 p unitVolume × LpForm 𝓘(ℝ, ℝ) ℝ 1 p unitVolume |
      ∫ x, (z.2 x : ℝ [⋀^Fin 1]→L[ℝ] ℝ) (fun _ => 1) ∂unitVolume = 0} :=
    isClosed_eq ((LpForm.continuous_integral_apply fun _ => 1).comp continuous_snd) continuous_const
  refine closure_minimal ?_ h1 h
  rintro ⟨u, v⟩ ⟨α, hα, -, h2⟩
  obtain ⟨φ, hφ, hφc, hφs, -, h3⟩ := exists_eq_const_of_isTestForm hα
  have h4 : ∫ x, (v x : ℝ [⋀^Fin 1]→L[ℝ] ℝ) (fun _ => 1) ∂unitVolume =
      ∫ x in Ioo 0 1, deriv φ x := by
    refine integral_congr_ae ?_
    filter_upwards [h2] with x hx
    have h5 := hx.trans (h3 x)
    refine (congrArg (fun a : ℝ [⋀^Fin 1]→L[ℝ] ℝ => a fun _ => 1) h5).trans ?_
    change deriv φ x * dt (fun _ => 1) = deriv φ x
    rw [dt_apply, mul_one]
  refine h4.trans ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_,
    integral_deriv_eq_zero (hφ.of_le (by simp)) hφc]
  exact image_eq_zero_of_notMem_tsupport fun h => hx (hφs (tsupport_deriv_subset h))

omit [Fact (1 ≤ p)] in
theorem memLpForm_id : MemLpForm 𝓘(ℝ, ℝ) (fun x : ℝ => const ℝ x) p unitVolume := by
  let i := (FormFibre.equivL ℝ ℝ 0).symm
  have h1 : ∀ x, i (const ℝ x) = x • i (const ℝ 1) := fun x => by
    rw [← map_smul, smul_const, mul_one]
  refine memLpForm_iff_memLp.2 (MemLp.of_bound ?_ ‖i (const ℝ 1)‖ ?_)
  · exact ((continuous_id.smul continuous_const).congr fun x => (h1 x).symm).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [h1, norm_smul, Real.norm_of_nonneg hx.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2.le

omit [Fact (1 ≤ p)] in
theorem memLpForm_dt : MemLpForm 𝓘(ℝ, ℝ) (fun _ : ℝ => dt) p unitVolume :=
  memLpForm_iff_memLp.2 (memLp_const ((FormFibre.equivL ℝ ℝ 1).symm dt))

/-- **The function `x` on the interval `(0, 1)` is in the domain of the maximal exterior
derivative**, with derivative `dx`. -/
theorem mem_graph_extDeriv_id : (memLpForm_id.toLp, memLpForm_dt.toLp) ∈
    (LpForm.extDeriv 𝓘(ℝ, ℝ) ℝ 0 p unitVolume (Ioo 0 1) ℝ).graph := by
  refine LpForm.toLp_mem_graph_extDeriv isLocallyHaarOn_unitVolume ?_ _ _
  refine (mhasWeakExtDeriv_iff volume).2 ?_
  have h : LocallyLipschitzOn (Ioo 0 1) fun x : ℝ => x :=
    LipschitzWith.id.locallyLipschitz.locallyLipschitzOn
  refine ((weak_const 1 isOpen_Ioo).lipschitz_smul h).congr (fun x _ => ?_) fun x _ => ?_
  · exact (smul_const x 1).trans (by rw [mul_one])
  · dsimp only
    rw [smul_zero, add_zero, oneWedge_const, mul_one, fderiv_apply_one_eq_deriv, deriv_id'',
      one_smul]

/-- **The function `x` is not in the domain of the minimal exterior derivative.** -/
theorem notMem_domain_extDerivMin_id : (memLpForm_id.toLp : LpForm 𝓘(ℝ, ℝ) ℝ 0 p unitVolume) ∉
    (LpForm.extDerivMin 𝓘(ℝ, ℝ) ℝ 0 p unitVolume (Ioo 0 1) ℝ).domain := by
  intro h
  obtain ⟨v, hv⟩ := LinearPMap.mem_domain_iff.1 h
  have h1 := LinearPMap.mem_graph_snd_inj _ (LinearPMap.le_graph_of_le
    (LpForm.extDerivMin_le_extDeriv isLocallyHaarOn_unitVolume) hv) mem_graph_extDeriv_id rfl
  have h2 := integral_eq_zero_of_mem_graph_extDerivMin hv
  have h3 : ∫ x, (v x : ℝ [⋀^Fin 1]→L[ℝ] ℝ) (fun _ => 1) ∂unitVolume =
      ∫ _, (1 : ℝ) ∂unitVolume := by
    refine integral_congr_ae ?_
    filter_upwards [LpForm.ext_iff.1 h1, LpForm.coeFn_toLp (memLpForm_dt (p := p))] with x h4 h5
    refine (congrArg (fun a : ℝ [⋀^Fin 1]→L[ℝ] ℝ => a fun _ => 1) (h4.trans h5)).trans ?_
    rw [dt_apply]
  rw [h2] at h3
  simp at h3

variable (p) in
/-- **The minimal and the maximal exterior derivative on the interval `(0, 1)` are different**, for
every exponent `p`. -/
theorem extDerivMin_ne_extDeriv : LpForm.extDerivMin 𝓘(ℝ, ℝ) ℝ 0 p unitVolume (Ioo 0 1) ℝ ≠
    LpForm.extDeriv 𝓘(ℝ, ℝ) ℝ 0 p unitVolume (Ioo 0 1) ℝ := fun h =>
  notMem_domain_extDerivMin_id (h ▸ LinearPMap.mem_domain_of_mem_graph mem_graph_extDeriv_id)

end interval

/-! ### The codifferential on the line -/

/-- **On the line `δ(u dx) = -u'`** for a function `u` of class `C^1`. -/
theorem weakCodiff_smul_dt {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    MHasWeakCodiff 𝓘(ℝ, ℝ) univ volume (fun x => u x • dt) fun x => const ℝ (-deriv u x) := by
  have hloc : ∀ {n : ℕ} {ω : ℝ → ℝ [⋀^Fin n]→L[ℝ] ℝ}, Continuous ω →
      LocMemLpFormOn 𝓘(ℝ, ℝ) ω 1 volume univ := fun hω K _ hK =>
    memLpForm_iff_memLp.2 (memLp_one_iff_integrable.2 (ContinuousOn.integrableOn_compact hK
      ((FormFibre.equivL ℝ ℝ _).symm.continuous.comp hω).continuousOn))
  have hu' := hu.continuous_deriv le_rfl
  refine ⟨isOpen_univ, hloc (hu.continuous.smul continuous_const), hloc ?_, fun α hα => ?_⟩
  · have h : ∀ x, const ℝ (-deriv u x) = (-deriv u x) • const ℝ 1 := fun x => by
      rw [smul_const, mul_one]
    simp only [h]
    exact hu'.neg.smul continuous_const
  obtain ⟨φ, hφ, hφc, -, h1, h2⟩ := exists_eq_const_of_isTestForm hα
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφ' := hφ1.continuous_deriv le_rfl
  have h3 : ∀ x, formInner ℝ (V := TangentSpace 𝓘(ℝ, ℝ) x) (mextDeriv 𝓘(ℝ, ℝ) α x) (u x • dt) =
      deriv φ x * u x := fun x =>
    (formInner_tangentSpace (mextDeriv 𝓘(ℝ, ℝ) α) (fun x => u x • dt) x).trans
      ((congrArg (fun a : ℝ [⋀^Fin 1]→L[ℝ] ℝ => formInner ℝ a (u x • dt)) (h2 x)).trans
        (formInner_smul_dt _ _))
  have h4 : ∀ x, formInner ℝ (V := TangentSpace 𝓘(ℝ, ℝ) x) (α x) (const ℝ (-deriv u x)) =
      φ x * -deriv u x := fun x =>
    (formInner_tangentSpace α (fun x => const ℝ (-deriv u x)) x).trans
      ((congrArg (fun a : ℝ [⋀^Fin 0]→L[ℝ] ℝ => formInner ℝ a (const ℝ (-deriv u x))) (h1 x)).trans
        (formInner_const _ _))
  refine (integral_congr_ae (Eventually.of_forall h3)).trans
    (Eq.trans ?_ (integral_congr_ae (Eventually.of_forall h4)).symm)
  have h5 : ∀ x, deriv (fun x => φ x * u x) x = deriv φ x * u x - φ x * -deriv u x := fun x => by
    rw [deriv_fun_mul (hφ1.differentiable one_ne_zero x) (hu.differentiable one_ne_zero x)]
    ring
  have h6 := integral_deriv_eq_zero (hφ1.mul hu) hφc.mul_right
  have h7 : Integrable fun x => deriv φ x * u x :=
    (hφ'.mul hu.continuous).integrable_of_hasCompactSupport hφc.deriv.mul_right
  have h8 : Integrable fun x => φ x * -deriv u x :=
    (hφ.continuous.mul hu'.neg).integrable_of_hasCompactSupport hφc.mul_right
  simp only [h5] at h6
  rw [integral_sub h7 h8] at h6
  exact sub_eq_zero.1 h6

end FormExamples
