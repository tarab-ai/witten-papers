/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.MollifyLp
import Geomlib.Forms.Lipschitz
import Geomlib.Forms.Mollify
import Geomlib.Forms.Pullback
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Distribution.Distribution

/-!
# Weak derivatives of functions with values in a normed space

`HasWeakFDeriv U u u' μ` says that the field of linear maps `u' : E → E →L[ℝ] F` is the derivative
of `u : E → F` on the open set `U` in the sense of distributions. It is the weak exterior
derivative of the library in degree zero: a function is a form of degree 0 (`zeroForm u`), its
derivative a form of degree 1 (`oneForm u'`). So all rules for forms hold for functions.

## Main statements

* `hasWeakFDeriv_iff`, `hasWeakFDeriv_iff_apply`: the definition in terms of integrals,
  `∫ φ • u' v = - ∫ (∂_v φ) • u`.
* `hasWeakFDeriv_iff_distribution`: agreement with the derivative of Mathlib's distributions.
* The rules `HasWeakFDeriv.unique`, `.mono`, `.of_locally`, `.add`, `.const_smul`, `.clm_comp`,
  `.of_contDiffOn`, `.lipschitz_smul`, `.testFunction_smul`, `.comp`, `.change_haar`,
  `.of_tendsto_eLpNorm`, `.of_tendsto_integral`, `.fderiv_mollify`.
* `HasWeakFDeriv.of_locallyLipschitzOn`: real functions which are locally Lipschitz.
* `HasWeakFDeriv.exists_ae_eq_const`: on a connected open set, a function with weak derivative zero
  is almost everywhere constant.
-/

open MeasureTheory Set Filter Metric
open ContinuousAlternatingMap (oneWedge constOfIsEmptyLIE ofSubsingletonLIE)
open scoped Topology ENNReal NNReal Distributions LineDeriv

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-! ### Forms of degree zero and one -/

/-- A function as a form of degree 0. -/
noncomputable def zeroForm (u : E → F) (x : E) : E [⋀^Fin 0]→L[ℝ] F :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (u x)

/-- A field of linear maps as a form of degree 1. -/
noncomputable def oneForm (u' : E → E →L[ℝ] F) (x : E) : E [⋀^Fin 1]→L[ℝ] F :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) (u' x)

section dictionary

variable {u v : E → F} {u' v' : E → E →L[ℝ] F}

@[simp]
theorem zeroForm_apply (u : E → F) (x : E) (w : Fin 0 → E) : zeroForm u x w = u x := rfl

@[simp]
theorem oneForm_apply (u' : E → E →L[ℝ] F) (x : E) (w : Fin 1 → E) :
    oneForm u' x w = u' x (w 0) := rfl

theorem zeroForm_eq (u : E → F) : zeroForm u = constOfIsEmptyLIE ℝ E F (Fin 0) ∘ u := rfl

theorem oneForm_eq (u' : E → E →L[ℝ] F) :
    oneForm u' = ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1) ∘ u' := rfl

@[simp]
theorem norm_zeroForm (u : E → F) (x : E) : ‖zeroForm u x‖ = ‖u x‖ :=
  ContinuousAlternatingMap.norm_constOfIsEmpty _ _ _

@[simp]
theorem norm_oneForm (u' : E → E →L[ℝ] F) (x : E) : ‖oneForm u' x‖ = ‖u' x‖ :=
  ContinuousAlternatingMap.norm_ofSubsingleton _ _

theorem zeroForm_injective : Function.Injective (zeroForm : (E → F) → _) := fun _ _ h =>
  funext fun x => (constOfIsEmptyLIE ℝ E F (Fin 0)).injective (congrFun h x)

theorem oneForm_injective : Function.Injective (oneForm : (E → E →L[ℝ] F) → _) := fun _ _ h =>
  funext fun x =>
    (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1)).injective (congrFun h x)

/-- Every form of degree 0 is a function. -/
theorem zeroForm_surjective : Function.Surjective (zeroForm : (E → F) → _) := fun ω =>
  ⟨fun x => (constOfIsEmptyLIE ℝ E F (Fin 0)).symm (ω x), funext fun x =>
    (constOfIsEmptyLIE ℝ E F (Fin 0)).apply_symm_apply (ω x)⟩

/-- Every form of degree 1 is a field of linear maps. -/
theorem oneForm_surjective : Function.Surjective (oneForm : (E → E →L[ℝ] F) → _) := fun η =>
  ⟨fun x => (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1)).symm (η x),
    funext fun x =>
      (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1)).apply_symm_apply (η x)⟩

/-- The wedge product of a linear form and a function. -/
theorem oneWedge_zeroForm (ℓ : E →L[ℝ] ℝ) (u : E → F) (x : E) :
    oneWedge ℓ (zeroForm u x) = oneForm (fun x => ℓ.smulRight (u x)) x := by
  ext w
  simp [ContinuousAlternatingMap.oneWedge_apply]

/-- The exterior derivative of a function. -/
theorem extDeriv_zeroForm (u : E → F) : extDeriv (zeroForm u) = oneForm (fderiv ℝ u) :=
  funext fun x => extDeriv_constOfIsEmpty u x

theorem formPullback_zeroForm (f : E → E) (u : E → F) :
    formPullback f (zeroForm u) = zeroForm (u ∘ f) := by
  ext x w
  rfl

theorem formPullback_oneForm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (f : E → E')
    (u' : E' → E' →L[ℝ] F) :
    formPullback f (oneForm u') = oneForm fun x => u' (f x) ∘L fderiv ℝ f x := by
  ext x w
  rfl

variable [MeasurableSpace E] {U : Set E} {μ : Measure E}

theorem locallyIntegrableOn_zeroForm_iff :
    LocallyIntegrableOn (zeroForm u) U μ ↔ LocallyIntegrableOn u U μ :=
  forall₂_congr fun _ _ => exists_congr fun _ => and_congr_right' (by
    rw [IntegrableOn, IntegrableOn, zeroForm_eq]
    exact (constOfIsEmptyLIE ℝ E F (Fin 0)).integrable_comp_iff)

theorem locallyIntegrableOn_oneForm_iff :
    LocallyIntegrableOn (oneForm u') U μ ↔ LocallyIntegrableOn u' U μ :=
  forall₂_congr fun _ _ => exists_congr fun _ => and_congr_right' (by
    rw [IntegrableOn, IntegrableOn, oneForm_eq]
    exact (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1)).integrable_comp_iff)

theorem integral_oneForm (u' : E → E →L[ℝ] F) :
    ∫ x, oneForm u' x ∂μ = ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1)
      (∫ x, u' x ∂μ) :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1)).toContinuousLinearEquiv
    |>.integral_comp_comm u'

theorem aestronglyMeasurable_zeroForm_iff :
    AEStronglyMeasurable (zeroForm u) μ ↔ AEStronglyMeasurable u μ :=
  (constOfIsEmptyLIE ℝ E F (Fin 0)).isometry.isEmbedding.aestronglyMeasurable_comp_iff

theorem aestronglyMeasurable_oneForm_iff :
    AEStronglyMeasurable (oneForm u') μ ↔ AEStronglyMeasurable u' μ :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F)
    (0 : Fin 1)).isometry.isEmbedding.aestronglyMeasurable_comp_iff

@[simp]
theorem eLpNorm_zeroForm (u : E → F) (p : ℝ≥0∞) : eLpNorm (zeroForm u) p μ = eLpNorm u p μ := by
  by_cases h : AEStronglyMeasurable u μ
  · exact eLpNorm_congr_norm_ae (aestronglyMeasurable_zeroForm_iff.2 h) h
      (Eventually.of_forall (norm_zeroForm u))
  · rw [eLpNorm_of_not_aestronglyMeasurable h,
      eLpNorm_of_not_aestronglyMeasurable (aestronglyMeasurable_zeroForm_iff.not.2 h)]

@[simp]
theorem eLpNorm_oneForm (u' : E → E →L[ℝ] F) (p : ℝ≥0∞) :
    eLpNorm (oneForm u') p μ = eLpNorm u' p μ := by
  by_cases h : AEStronglyMeasurable u' μ
  · exact eLpNorm_congr_norm_ae (aestronglyMeasurable_oneForm_iff.2 h) h
      (Eventually.of_forall (norm_oneForm u'))
  · rw [eLpNorm_of_not_aestronglyMeasurable h,
      eLpNorm_of_not_aestronglyMeasurable (aestronglyMeasurable_oneForm_iff.not.2 h)]

/-- The mollification of a function as a form of degree 0. -/
theorem mollify_zeroForm [FiniteDimensional ℝ E] (β : ContDiffBump (0 : E)) (u : E → F) :
    β.mollify μ (zeroForm u) = zeroForm (β.mollify μ u) := by
  funext x
  rw [ContDiffBump.mollify_apply, zeroForm_eq (β.mollify μ u), Function.comp_apply,
    ContDiffBump.mollify_apply]
  refine Eq.trans ?_ ((constOfIsEmptyLIE ℝ E F (Fin 0)).toContinuousLinearEquiv.integral_comp_comm
    fun t => β.normed μ t • u (x - t))
  rfl

theorem mollify_oneForm [FiniteDimensional ℝ E] (β : ContDiffBump (0 : E)) (u' : E → E →L[ℝ] F) :
    β.mollify μ (oneForm u') = oneForm (β.mollify μ u') := by
  funext x
  rw [ContDiffBump.mollify_apply, oneForm_eq (β.mollify μ u'), Function.comp_apply,
    ContDiffBump.mollify_apply]
  refine Eq.trans ?_ ((ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F)
    (0 : Fin 1)).toContinuousLinearEquiv.integral_comp_comm fun t => β.normed μ t • u' (x - t))
  rfl

end dictionary

/-! ### The weak derivative -/

variable [MeasurableSpace E] {U V : Set E} {u v : E → F} {u' v' : E → E →L[ℝ] F} {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- `u'` is the derivative of `u` on the open set `U` in the sense of distributions: both are
locally integrable on `U`, and `∫ φ • u' v = - ∫ (∂_v φ) • u` for all test functions `φ` on `U` and
all vectors `v`; see `hasWeakFDeriv_iff_apply`. It is the weak exterior derivative of `u` as a form
of degree 0. -/
def HasWeakFDeriv (U : Set E) (u : E → F) (u' : E → E →L[ℝ] F) (μ : Measure E)
    [μ.IsAddHaarMeasure] : Prop :=
  HasWeakExtDeriv U (zeroForm u) (oneForm u') μ

/-- A weak exterior derivative of a form of degree 0 is a weak derivative of a function. -/
theorem hasWeakExtDeriv_zero_iff {ω : E → E [⋀^Fin 0]→L[ℝ] F} {η : E → E [⋀^Fin 1]→L[ℝ] F} :
    HasWeakExtDeriv U ω η μ ↔ ∃ u u', zeroForm u = ω ∧ oneForm u' = η ∧ HasWeakFDeriv U u u' μ := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := zeroForm_surjective ω
    obtain ⟨u', rfl⟩ := oneForm_surjective η
    exact ⟨u, u', rfl, rfl, h⟩
  · rintro ⟨u, u', rfl, rfl, h⟩
    exact h

/-- The definition in terms of integrals. -/
theorem hasWeakFDeriv_iff : HasWeakFDeriv U u u' μ ↔
    IsOpen U ∧ LocallyIntegrableOn u U μ ∧ LocallyIntegrableOn u' U μ ∧
      ∀ φ : E → ℝ, IsTestFunction U φ →
        ∫ x, φ x • u' x ∂μ = -∫ x, (fderiv ℝ φ x).smulRight (u x) ∂μ := by
  have key (φ : E → ℝ) : (∫ x, φ x • oneForm u' x ∂μ =
      -∫ x, oneWedge (fderiv ℝ φ x) (zeroForm u x) ∂μ) ↔
        ∫ x, φ x • u' x ∂μ = -∫ x, (fderiv ℝ φ x).smulRight (u x) ∂μ := by
    have h1 : ∫ x, φ x • oneForm u' x ∂μ = ContinuousAlternatingMap.ofSubsingleton ℝ E F
        (0 : Fin 1) (∫ x, φ x • u' x ∂μ) := integral_oneForm fun x => φ x • u' x
    have h2 : ∫ x, oneWedge (fderiv ℝ φ x) (zeroForm u x) ∂μ =
        ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1)
          (∫ x, (fderiv ℝ φ x).smulRight (u x) ∂μ) := by
      rw [← integral_oneForm]
      exact integral_congr_ae (Eventually.of_forall fun x => oneWedge_zeroForm _ u x)
    rw [h1, h2]
    exact ((ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1)).injective.eq_iff
      (a := ∫ x, φ x • u' x ∂μ) (b := -∫ x, (fderiv ℝ φ x).smulRight (u x) ∂μ))
  constructor
  · intro h
    exact ⟨h.isOpen, locallyIntegrableOn_zeroForm_iff.1 h.locallyIntegrableOn,
      locallyIntegrableOn_oneForm_iff.1 h.locallyIntegrableOn_deriv,
      fun φ hφ => (key φ).1 (h.integral_smul_eq φ hφ)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, locallyIntegrableOn_zeroForm_iff.2 h2, locallyIntegrableOn_oneForm_iff.2 h3,
      fun φ hφ => (key φ).2 (h4 φ hφ)⟩

namespace HasWeakFDeriv

theorem isOpen (h : HasWeakFDeriv U u u' μ) : IsOpen U := HasWeakExtDeriv.isOpen h

theorem locallyIntegrableOn (h : HasWeakFDeriv U u u' μ) : LocallyIntegrableOn u U μ :=
  (hasWeakFDeriv_iff.1 h).2.1

theorem locallyIntegrableOn_deriv (h : HasWeakFDeriv U u u' μ) : LocallyIntegrableOn u' U μ :=
  (hasWeakFDeriv_iff.1 h).2.2.1

theorem integral_smul_eq (h : HasWeakFDeriv U u u' μ) {φ : E → ℝ} (hφ : IsTestFunction U φ) :
    ∫ x, φ x • u' x ∂μ = -∫ x, (fderiv ℝ φ x).smulRight (u x) ∂μ :=
  (hasWeakFDeriv_iff.1 h).2.2.2 φ hφ

end HasWeakFDeriv

section OpensMeasurable

variable [OpensMeasurableSpace E]

omit [μ.IsAddHaarMeasure] in
theorem MeasureTheory.LocallyIntegrableOn.integrable_smulRight (h : LocallyIntegrableOn u U μ)
    {φ : E → ℝ} (hφ : IsTestFunction U φ) :
    Integrable (fun x => (fderiv ℝ φ x).smulRight (u x)) μ :=
  h.integrable_bilin (StrongDual.smulRightL ℝ E F)
    (hφ.contDiff.continuous_fderiv (by simp)) (hφ.hasCompactSupport.fderiv ℝ)
    ((tsupport_fderiv_subset ℝ).trans hφ.tsupport_subset)

/-- The definition in terms of directional derivatives. -/
theorem hasWeakFDeriv_iff_apply : HasWeakFDeriv U u u' μ ↔
    IsOpen U ∧ LocallyIntegrableOn u U μ ∧ LocallyIntegrableOn u' U μ ∧
      ∀ φ : E → ℝ, IsTestFunction U φ → ∀ w : E,
        ∫ x, φ x • u' x w ∂μ = -∫ x, fderiv ℝ φ x w • u x ∂μ := by
  rw [hasWeakFDeriv_iff]
  refine and_congr_right fun _ => and_congr_right fun h2 => and_congr_right fun h3 =>
    forall₂_congr fun φ hφ => ?_
  have h4 : Integrable (fun x => φ x • u' x) μ :=
    HasWeakExtDeriv.integrable_smul h3 hφ
  have h5 := h2.integrable_smulRight hφ
  rw [ContinuousLinearMap.ext_iff]
  refine forall_congr' fun w => ?_
  change (∫ x, φ x • u' x ∂μ) w = -((∫ x, (fderiv ℝ φ x).smulRight (u x) ∂μ) w) ↔ _
  rw [ContinuousLinearMap.integral_apply h4, ContinuousLinearMap.integral_apply h5]
  rfl

theorem HasWeakFDeriv.integral_smul_apply (h : HasWeakFDeriv U u u' μ) {φ : E → ℝ}
    (hφ : IsTestFunction U φ) (w : E) :
    ∫ x, φ x • u' x w ∂μ = -∫ x, fderiv ℝ φ x w • u x ∂μ :=
  (hasWeakFDeriv_iff_apply.1 h).2.2.2 φ hφ w

/-- Agreement with the derivative of distributions in Mathlib: for locally integrable `u`, `u'` the
field `u'` is the weak derivative of `u` if and only if `∂_w u = u' w` as distributions, for every
vector `w`. -/
theorem hasWeakFDeriv_iff_distribution {Ω : TopologicalSpace.Opens E}
    (hu : LocallyIntegrableOn u Ω μ) (hu' : LocallyIntegrableOn u' Ω μ) :
    HasWeakFDeriv Ω u u' μ ↔ ∀ w : E, ∂_{w} (Distribution.ofFun Ω u μ ⊤) =
      Distribution.ofFun Ω (fun x => u' x w) μ ⊤ := by
  have hw (w : E) : LocallyIntegrableOn (fun x => u' x w) Ω μ :=
    fun x hx => (hu' x hx).imp fun _ ht => ⟨ht.1, ht.2.apply_continuousLinearMap w⟩
  rw [hasWeakFDeriv_iff_apply]
  have key (φ : 𝓓(Ω, ℝ)) (w : E) : (∂_{w} (Distribution.ofFun Ω u μ ⊤) : 𝓓'(Ω, F)) φ =
      -∫ x, fderiv ℝ φ x w • u x ∂μ := by
    rw [Distribution.lineDerivOp_apply_apply, map_neg, Distribution.ofFun_apply hu]
    refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => ?_))
    change (∂_{w} φ : 𝓓(Ω, ℝ)) x • u x = _
    rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le le_top,
      (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
  constructor
  · rintro ⟨-, -, -, h⟩ w
    ext φ
    rw [key, Distribution.ofFun_apply (hw w),
      h φ ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩ w]
  · intro h
    refine ⟨Ω.isOpen, hu, hu', fun φ hφ w => ?_⟩
    have h1 := key ⟨φ, hφ.contDiff, hφ.hasCompactSupport, hφ.tsupport_subset⟩ w
    rw [h w, Distribution.ofFun_apply (hw w)] at h1
    exact h1

end OpensMeasurable

/-! ### Rules inherited from forms -/

namespace HasWeakFDeriv

theorem zero (hU : IsOpen U) : HasWeakFDeriv U (fun _ => (0 : F)) (fun _ => 0) μ :=
  HasWeakExtDeriv.zero hU

theorem mono (h : HasWeakFDeriv U u u' μ) (hVU : V ⊆ U) (hV : IsOpen V) :
    HasWeakFDeriv V u u' μ := HasWeakExtDeriv.mono h hVU hV

theorem const_smul (h : HasWeakFDeriv U u u' μ) (c : ℝ) :
    HasWeakFDeriv U (fun x => c • u x) (fun x => c • u' x) μ := HasWeakExtDeriv.const_smul c h

theorem neg (h : HasWeakFDeriv U u u' μ) :
    HasWeakFDeriv U (fun x => -u x) (fun x => -u' x) μ := HasWeakExtDeriv.neg h

section limits

variable {ι : Type*} {l : Filter ι} [l.NeBot] {w : ι → E → F} {w' : ι → E → E →L[ℝ] F}

/-- The weak derivative is a closed operator for weak convergence: it is enough that the integrals
against test functions converge. -/
theorem of_tendsto_integral (h : ∀ i, HasWeakFDeriv U (w i) (w' i) μ)
    (hu : LocallyIntegrableOn u U μ) (hu' : LocallyIntegrableOn u' U μ)
    (hw : ∀ φ : E → ℝ, IsTestFunction U φ →
      Tendsto (fun i => ∫ x, (fderiv ℝ φ x).smulRight (w i x) ∂μ) l
        (𝓝 (∫ x, (fderiv ℝ φ x).smulRight (u x) ∂μ)))
    (hw' : ∀ φ : E → ℝ, IsTestFunction U φ →
      Tendsto (fun i => ∫ x, φ x • w' i x ∂μ) l (𝓝 (∫ x, φ x • u' x ∂μ))) :
    HasWeakFDeriv U u u' μ := by
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  refine hasWeakFDeriv_iff.2 ⟨(h i₀).isOpen, hu, hu', fun φ hφ => ?_⟩
  exact tendsto_nhds_unique (hw' φ hφ)
    ((hw φ hφ).neg.congr fun i => ((h i).integral_smul_eq hφ).symm)

end limits

end HasWeakFDeriv

variable [BorelSpace E]

namespace HasWeakFDeriv

theorem add (h : HasWeakFDeriv U u u' μ) (h' : HasWeakFDeriv U v v' μ) :
    HasWeakFDeriv U (fun x => u x + v x) (fun x => u' x + v' x) μ := HasWeakExtDeriv.add h h'

theorem sub (h : HasWeakFDeriv U u u' μ) (h' : HasWeakFDeriv U v v' μ) :
    HasWeakFDeriv U (fun x => u x - v x) (fun x => u' x - v' x) μ := HasWeakExtDeriv.sub h h'

/-- Composition with a continuous linear map between the spaces of values. -/
theorem clm_comp [CompleteSpace F] [CompleteSpace F'] (T : F →L[ℝ] F')
    (h : HasWeakFDeriv U u u' μ) :
    HasWeakFDeriv U (fun x => T (u x)) (fun x => T ∘L u' x) μ := HasWeakExtDeriv.clm_comp T h

theorem congr_ae (h : HasWeakFDeriv U u u' μ) (h1 : ∀ᵐ x ∂μ, x ∈ U → u x = v x)
    (h2 : ∀ᵐ x ∂μ, x ∈ U → u' x = v' x) : HasWeakFDeriv U v v' μ :=
  HasWeakExtDeriv.congr_ae h
    (h1.mono fun x hx hxU => by rw [zeroForm, zeroForm, hx hxU])
    (h2.mono fun x hx hxU => by rw [oneForm, oneForm, hx hxU])

theorem congr (h : HasWeakFDeriv U u u' μ) (h1 : EqOn u v U) (h2 : EqOn u' v' U) :
    HasWeakFDeriv U v v' μ :=
  h.congr_ae (Eventually.of_forall h1) (Eventually.of_forall h2)

end HasWeakFDeriv

variable [FiniteDimensional ℝ E]

namespace HasWeakFDeriv

/-- The notion does not depend on the choice of the Haar measure. -/
theorem change_haar (h : HasWeakFDeriv U u u' μ) (ν : Measure E) [ν.IsAddHaarMeasure] :
    HasWeakFDeriv U u u' ν := HasWeakExtDeriv.change_haar h ν

/-- The weak derivative is unique almost everywhere. -/
theorem unique [CompleteSpace F] (h : HasWeakFDeriv U u u' μ) (h' : HasWeakFDeriv U u v' μ) :
    ∀ᵐ x ∂μ, x ∈ U → u' x = v' x := by
  filter_upwards [HasWeakExtDeriv.unique h h'] with x hx hxU
  exact (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1)).injective (hx hxU)

/-- Gluing: a weak derivative in a neighbourhood of every point is a weak derivative. -/
theorem of_locally (hU : IsOpen U) (h : ∀ x ∈ U, ∃ V, x ∈ V ∧ HasWeakFDeriv V u u' μ) :
    HasWeakFDeriv U u u' μ := HasWeakExtDeriv.of_locally hU h

/-- A function of class `C¹` has its derivative as weak derivative. -/
theorem of_contDiffOn [CompleteSpace F] (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) :
    HasWeakFDeriv U u (fderiv ℝ u) μ := by
  have h : ContDiffOn ℝ 1 (zeroForm u) U :=
    (constOfIsEmptyLIE ℝ E F (Fin 0)).contDiff.comp_contDiffOn hu
  have h1 := HasWeakExtDeriv.of_contDiffOn (μ := μ) hU h
  rwa [extDeriv_zeroForm] at h1

theorem of_contDiff [CompleteSpace F] (hu : ContDiff ℝ 1 u) :
    HasWeakFDeriv univ u (fderiv ℝ u) μ := of_contDiffOn isOpen_univ hu.contDiffOn

/-- The product rule for a locally Lipschitz real function. -/
theorem lipschitz_smul (h : HasWeakFDeriv U u u' μ) {χ : E → ℝ} (hχ : LocallyLipschitzOn U χ) :
    HasWeakFDeriv U (fun x => χ x • u x)
      (fun x => (fderiv ℝ χ x).smulRight (u x) + χ x • u' x) μ := by
  refine HasWeakExtDeriv.congr (HasWeakExtDeriv.lipschitz_smul h hχ) (fun x _ => rfl)
    fun x _ => ?_
  simp only [oneWedge_zeroForm]
  rfl

/-- The product rule for a smooth real function. -/
theorem smooth_smul (h : HasWeakFDeriv U u u' μ) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    HasWeakFDeriv U (fun x => χ x • u x)
      (fun x => (fderiv ℝ χ x).smulRight (u x) + χ x • u' x) μ :=
  h.lipschitz_smul ((hχ.of_le (by simp)).locallyLipschitz.locallyLipschitzOn)

/-- Localisation: the product with a test function of `U` has a weak derivative on the whole
space. -/
theorem testFunction_smul (h : HasWeakFDeriv U u u' μ) {χ : E → ℝ} (hχ : IsTestFunction U χ) :
    HasWeakFDeriv univ (fun x => χ x • u x)
      (fun x => (fderiv ℝ χ x).smulRight (u x) + χ x • u' x) μ := by
  refine HasWeakExtDeriv.congr (HasWeakExtDeriv.testFunction_smul h hχ).1 (fun x _ => rfl)
    fun x _ => ?_
  simp only [oneWedge_zeroForm]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The function and the derivative in `HasWeakFDeriv.testFunction_smul` are integrable. -/
theorem integrable_testFunction_smul (h : HasWeakFDeriv U u u' μ) {χ : E → ℝ}
    (hχ : IsTestFunction U χ) : Integrable (fun x => χ x • u x) μ ∧
      Integrable (fun x => (fderiv ℝ χ x).smulRight (u x) + χ x • u' x) μ :=
  ⟨HasWeakExtDeriv.integrable_smul h.locallyIntegrableOn hχ,
    (h.locallyIntegrableOn.integrable_smulRight hχ).add
      (HasWeakExtDeriv.integrable_smul h.locallyIntegrableOn_deriv hχ)⟩

/-- Localisation: near every point of `U` the function `u` agrees with an integrable function on the
whole space which has an integrable weak derivative, and the derivatives agree as well. -/
theorem exists_integrable_eqOn_ball (h : HasWeakFDeriv U u u' μ) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, ball x₀ r ⊆ U ∧ ∃ (g : E → F) (g' : E → E →L[ℝ] F), HasWeakFDeriv univ g g' μ ∧
      Integrable g μ ∧ Integrable g' μ ∧ EqOn g u (ball x₀ r) ∧ EqOn g' u' (ball x₀ r) := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 h.isOpen x₀ hx₀
  let χ : ContDiffBump x₀ := ⟨r / 3, r / 2, by positivity, by linarith⟩
  have hχ : IsTestFunction U χ := ⟨χ.contDiff, χ.hasCompactSupport, by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (half_lt_self hr)).trans hrU⟩
  refine ⟨r / 3, by positivity, (ball_subset_ball (by linarith)).trans hrU, _, _,
    h.testFunction_smul hχ, (h.integrable_testFunction_smul hχ).1,
    (h.integrable_testFunction_smul hχ).2, fun x hx => ?_, fun x hx => ?_⟩
  · change χ x • u x = u x
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul]
  · have h1 : fderiv ℝ χ x = 0 := by
      rw [(χ.eventuallyEq_one_of_mem_ball hx).fderiv_eq]
      exact fderiv_const_apply _
    change (fderiv ℝ χ x).smulRight (u x) + χ x • u' x = u' x
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul, h1]
    ext v
    simp

/-- The formula of integration by parts holds for Lipschitz functions with compact support. -/
theorem integral_lipschitz (h : HasWeakFDeriv U u u' μ) {φ : E → ℝ} {C : ℝ≥0}
    (hφ : LipschitzWith C φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ U) :
    ∫ x, φ x • u' x ∂μ = -∫ x, (fderiv ℝ φ x).smulRight (u x) ∂μ := by
  have h1 := HasWeakExtDeriv.integral_lipschitz h hφ hc hsub
  simp only [oneWedge_zeroForm] at h1
  have h2 : ∫ x, φ x • oneForm u' x ∂μ = ContinuousAlternatingMap.ofSubsingleton ℝ E F
      (0 : Fin 1) (∫ x, φ x • u' x ∂μ) := integral_oneForm fun x => φ x • u' x
  have h3 := integral_oneForm (μ := μ) fun x => (fderiv ℝ φ x).smulRight (u x)
  exact (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1)).injective
    (h2.symm.trans (h1.trans (congrArg Neg.neg h3)))

section limits

variable {ι : Type*} {l : Filter ι} [l.NeBot] {w : ι → E → F} {w' : ι → E → E →L[ℝ] F}

/-- The weak derivative is a closed operator for convergence in `L^p` on compact sets. Nothing is
assumed on the limits. -/
theorem of_tendsto_eLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (h : ∀ i, HasWeakFDeriv U (w i) (w' i) μ)
    (hw : ∀ K ⊆ U, IsCompact K → Tendsto (fun i => eLpNorm (w i - u) p (μ.restrict K)) l (𝓝 0))
    (hw' : ∀ K ⊆ U, IsCompact K →
      Tendsto (fun i => eLpNorm (w' i - u') p (μ.restrict K)) l (𝓝 0)) :
    HasWeakFDeriv U u u' μ :=
  HasWeakExtDeriv.of_tendsto_eLpNorm hp h
    (fun K hKU hK => (hw K hKU hK).congr fun i => (eLpNorm_zeroForm (w i - u) p).symm)
    (fun K hKU hK => (hw' K hKU hK).congr fun i => (eLpNorm_oneForm (w' i - u') p).symm)

end limits

/-- Composition with a map of class `C¹` between open sets whose derivative is bijective at every
point, in particular with a diffeomorphism or a linear isomorphism. -/
theorem comp [CompleteSpace F] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] [FiniteDimensional ℝ E'] {ν : Measure E'}
    [ν.IsAddHaarMeasure] {W : Set E'} {w : E' → F} {w' : E' → E' →L[ℝ] F}
    (h : HasWeakFDeriv W w w' ν) {f : E → E'} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hmaps : MapsTo f U W)
    (hbij : ∀ x ∈ U, Function.Bijective (fderiv ℝ f x)) :
    HasWeakFDeriv U (w ∘ f) (fun x => w' (f x) ∘L fderiv ℝ f x) μ :=
  HasWeakExtDeriv.pullback h hU hf hmaps hbij

/-- Mollification commutes with the weak derivative. -/
theorem fderiv_mollify [CompleteSpace F] (h : HasWeakFDeriv univ u u' μ)
    (β : ContDiffBump (0 : E)) : fderiv ℝ (β.mollify μ u) = β.mollify μ u' := by
  refine oneForm_injective ?_
  rw [← extDeriv_zeroForm, ← mollify_zeroForm, ← mollify_oneForm]
  exact funext fun x => HasWeakExtDeriv.extDeriv_mollify h β x

/-- A locally Lipschitz real function has its derivative, which exists almost everywhere by
Rademacher's theorem, as weak derivative. -/
theorem of_locallyLipschitzOn (hU : IsOpen U) {χ : E → ℝ} (hχ : LocallyLipschitzOn U χ) :
    HasWeakFDeriv U χ (fderiv ℝ χ) μ := by
  have h1 : HasWeakFDeriv U (fun _ : E => (1 : ℝ)) (fderiv ℝ fun _ : E => (1 : ℝ)) μ :=
    of_contDiffOn hU contDiffOn_const
  refine (h1.lipschitz_smul hχ).congr (fun x _ => by simp) fun x _ => ?_
  ext v
  simp

/-- If the weak derivative is zero near a point then the function is almost everywhere constant
near this point. -/
theorem exists_ae_eq_const_ball [CompleteSpace F] (h : HasWeakFDeriv U u u' μ)
    (h0 : ∀ᵐ x ∂μ, x ∈ U → u' x = 0) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, ∃ c, ∀ᵐ x ∂μ, x ∈ ball x₀ r → u x = c := by
  obtain ⟨r, hr, hrU, g, g', hg, hgi, -, hgu, hgu'⟩ := h.exists_integrable_eqOn_ball hx₀
  have hg0 : ∀ᵐ x ∂μ, x ∈ ball x₀ r → g' x = 0 := by
    filter_upwards [h0] with x hx hxr
    rw [hgu' hxr, hx (hrU hxr)]
  obtain ⟨β, hβr, hβ2, hβ⟩ := ContDiffBump.exists_seq (V := E) (δ := r / 2) (by positivity)
  have hgl : LocallyIntegrable g μ := hgi.locallyIntegrable
  have hconst (k : ℕ) : ∀ x ∈ ball x₀ (r / 2), (β k).mollify μ g x = (β k).mollify μ g x₀ := by
    intro x hx
    refine (convex_ball x₀ (r / 2)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (((β k).contDiff_mollify hgl).differentiable (by simp)).differentiableOn (fun y hy => ?_) hx
      (mem_ball_self (by positivity))
    rw [fderivWithin_of_isOpen isOpen_ball hy, hg.fderiv_mollify, ContDiffBump.mollify_apply']
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hg0] with t ht
    by_cases hty : y - t ∈ ball (0 : E) (β k).rOut
    · rw [ht, smul_zero]
      · rfl
      have h1 : dist t y < r / 2 := by
        rw [mem_ball_zero_iff] at hty
        rw [dist_comm, dist_eq_norm]
        exact hty.trans_le (hβr k)
      calc dist t x₀ ≤ dist t y + dist y x₀ := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add h1 hy
        _ = r := by ring
    · have h1 : (β k).normed μ (y - t) = 0 := by
        rw [← Function.notMem_support, ContDiffBump.support_normed_eq]
        exact hty
      rw [h1, zero_smul]
      rfl
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := μ) hβ
    (Eventually.of_forall hβ2) hgl
  have hne : ∃ x₁ ∈ ball x₀ (r / 2), Tendsto (fun k => (β k).mollify μ g x₁) atTop (𝓝 (g x₁)) := by
    by_contra hcon
    push Not at hcon
    refine (measure_ball_pos μ x₀ (r := r / 2) (by positivity)).ne' ?_
    exact measure_mono_null (fun x hx => hcon x hx) (ae_iff.1 hlim)
  obtain ⟨x₁, hx₁, hlim₁⟩ := hne
  refine ⟨r / 2, by positivity, g x₁, ?_⟩
  filter_upwards [hlim] with x hx hxr
  rw [← hgu (ball_subset_ball (half_le_self hr.le) hxr)]
  refine tendsto_nhds_unique hx (hlim₁.congr fun k => ?_)
  exact (hconst k x₁ hx₁).trans (hconst k x hxr).symm

/-- **Gluing**: if `u` has a weak derivative on every ball around `0`, then it has one on the whole
space. -/
theorem exists_of_forall_ball [CompleteSpace F]
    (h : ∀ k : ℕ, ∃ u', HasWeakFDeriv (ball (0 : E) (k + 1)) u u' μ) :
    ∃ u', HasWeakFDeriv univ u u' μ := by
  choose v hv using h
  -- the function `v k` for the first ball which contains the point
  refine ⟨fun x => v ⌊‖x‖⌋₊ x, of_locally isOpen_univ fun x _ => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ ball (0 : E) (k + 1) := by
    rw [mem_ball_zero_iff]
    exact hk.trans (lt_add_one _)
  refine ⟨_, hx, (hv k).congr_ae (Eventually.of_forall fun _ _ => rfl) ?_⟩
  have h1 : ∀ᵐ y ∂μ, ∀ j : ℕ, j ≤ k → y ∈ ball (0 : E) (j + 1) → v j y = v k y := by
    refine ae_all_iff.2 fun j => ?_
    by_cases hj : j ≤ k
    · have h2 : ball (0 : E) (j + 1) ⊆ ball 0 (k + 1) :=
        ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hj)
      exact ((hv j).unique ((hv k).mono h2 isOpen_ball)).mono fun y hy _ => hy
    · exact Eventually.of_forall fun y h => absurd h hj
  filter_upwards [h1] with y hy hyk
  have h3 : ⌊‖y‖⌋₊ ≤ k := Nat.lt_succ_iff.1 (by
    rw [Nat.floor_lt (norm_nonneg y)]
    exact_mod_cast mem_ball_zero_iff.1 hyk)
  exact (hy _ h3 (mem_ball_zero_iff.2 (Nat.lt_floor_add_one _))).symm

/-- On a connected open set a function whose weak derivative is zero is almost everywhere
constant. -/
theorem exists_ae_eq_const [CompleteSpace F] (h : HasWeakFDeriv U u u' μ)
    (h0 : ∀ᵐ x ∂μ, x ∈ U → u' x = 0) (hU : IsPreconnected U) :
    ∃ c, ∀ᵐ x ∂μ, x ∈ U → u x = c := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  choose! r hr c hc using fun x (hx : x ∈ U) => h.exists_ae_eq_const_ball h0 hx
  have huniq {x y : E} (hx : x ∈ U) (hy : y ∈ U) (hyx : y ∈ ball x (r x)) : c x = c y := by
    have h1 : 0 < μ (ball x (r x) ∩ ball y (r y)) :=
      (isOpen_ball.inter isOpen_ball).measure_pos μ ⟨y, hyx, mem_ball_self (hr y hy)⟩
    by_contra hcon
    refine h1.ne' (measure_mono_null (fun z hz => ?_) (ae_iff.1 ((hc x hx).and (hc y hy))))
    exact fun hz' => hcon ((hz'.1 hz.1).symm.trans (hz'.2 hz.2))
  have hall (x : E) (hx : x ∈ U) : c x₀ = c x := by
    refine hU.induction₂ (fun a b => c a = c b) (fun a ha => ?_)
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hx₀ hx
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (hr a ha))]
      with b hb hb' using huniq ha hb hb'
  refine ⟨c x₀, ?_⟩
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  simp only [Classical.not_imp, mem_ofPred_eq] at hx
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds x (hr x hx.1)),
    measure_mono_null (fun y hy => ?_) (ae_iff.1 (hc x hx.1))⟩
  simp only [Classical.not_imp, mem_ofPred_eq, mem_inter_iff] at hy ⊢
  exact ⟨hy.2, (hall x hx.1) ▸ hy.1.2⟩

end HasWeakFDeriv

section examples

/-- The derivative of `|x|` on the line is `sign x`. -/
example : HasWeakFDeriv univ (fun x : ℝ => |x|)
    (fun x => (SignType.sign x : ℝ) • ContinuousLinearMap.id ℝ ℝ) volume := by
  have hL : LocallyLipschitzOn univ fun x : ℝ => |x| :=
    (lipschitzWith_one_norm (E := ℝ)).locallyLipschitz.locallyLipschitzOn
  refine (HasWeakFDeriv.of_locallyLipschitzOn isOpen_univ hL).congr_ae
    (Eventually.of_forall fun x _ => rfl) ?_
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with x hx _
  ext
  change deriv (fun x : ℝ => |x|) x = _
  simp [(hasDerivAt_abs hx).deriv]

/-- The step function has almost everywhere the derivative zero, but this is not its weak
derivative: otherwise it would be constant. -/
example : ¬ HasWeakFDeriv univ ((Ioi (0 : ℝ)).indicator fun _ => (1 : ℝ)) (fun _ => 0)
    volume := by
  intro h
  obtain ⟨c, hc⟩ := h.exists_ae_eq_const (by simp) isPreconnected_univ
  have h1 : ∃ x ∈ Ioo (0 : ℝ) 1, (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x = c := by
    by_contra hcon
    push Not at hcon
    have h2 := measure_mono_null (fun x hx => by simpa using hcon x hx) (ae_iff.1 hc)
    simp at h2
  have h2 : ∃ x ∈ Ioo (-1 : ℝ) 0, (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x = c := by
    by_contra hcon
    push Not at hcon
    have h2 := measure_mono_null (fun x hx => by simpa using hcon x hx) (ae_iff.1 hc)
    simp at h2
  obtain ⟨x, hx, hx1⟩ := h1
  obtain ⟨y, hy, hy1⟩ := h2
  rw [indicator_of_mem (show x ∈ Ioi 0 from hx.1)] at hx1
  rw [indicator_of_notMem (show y ∉ Ioi 0 from fun h => (lt_asymm hy.2 h))] at hy1
  linarith

end examples
