/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.OneWedge
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The weak exterior derivative

`HasWeakExtDeriv U ω η μ` says that `ω` and `η` are locally integrable on the open set `U` and that
`dω = η` there in the sense of distributions: `∫ φ • η = - ∫ dφ ∧ ω` for all smooth functions `φ`
with compact support in `U`. No metric, no basis and no orientation is needed for the definition.

## Main statements

* `HasWeakExtDeriv.unique`: the weak derivative is unique almost everywhere.
* `HasWeakExtDeriv.weak_dd`: `d d = 0`.
* `HasWeakExtDeriv.change_haar`: the notion does not depend on the choice of the Haar measure.
* `HasWeakExtDeriv.clm_comp`: a continuous linear map of the values commutes with `d`.

`Geomlib.Forms.Examples` contains examples, among them one that shows why the measure has to be a
Haar measure.
-/

open MeasureTheory Set
open ContinuousAlternatingMap (oneWedge oneWedgeL oneWedgeL_apply oneWedge_add oneWedge_smul
  sum_oneWedge smul_oneWedge oneWedge_oneWedge_comm)
open scoped Topology ENNReal

/-- smooth, i.e. `C^∞`; the scope `ContDiff` is not opened, because it reserves the letter `ω` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- A test function on `U`: smooth, with compact support inside `U`. If `E` has infinite dimension,
then `0` is the only one. -/
structure IsTestFunction (U : Set E) (φ : E → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  hasCompactSupport : HasCompactSupport φ
  tsupport_subset : tsupport φ ⊆ U

variable [MeasurableSpace E]

/-- `η` is the exterior derivative of `ω` on the open set `U` in the sense of distributions.

The space `E` is meant to be finite-dimensional, and `F` to be complete: if `F` is not complete,
then Bochner's integral is `0` by convention, and only the local integrability remains.

The measure must be a Haar measure (Lebesgue measure up to a factor), because the formula comes from
integration by parts without a boundary term. For the measure `ρ dx` with a smooth density `ρ > 0`
the same formula would say `dω + d(log ρ) ∧ ω = η`. -/
structure HasWeakExtDeriv (U : Set E) (ω : E → E [⋀^Fin n]→L[ℝ] F)
    (η : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (μ : Measure E) [μ.IsAddHaarMeasure] : Prop where
  isOpen : IsOpen U
  locallyIntegrableOn : LocallyIntegrableOn ω U μ
  locallyIntegrableOn_deriv : LocallyIntegrableOn η U μ
  integral_smul_eq : ∀ φ : E → ℝ, IsTestFunction U φ →
    ∫ x, φ x • η x ∂μ = -∫ x, oneWedge (fderiv ℝ φ x) (ω x) ∂μ

namespace IsTestFunction

omit [MeasurableSpace E]

variable {U V : Set E} {φ : E → ℝ}

theorem mono (h : IsTestFunction U φ) (hUV : U ⊆ V) : IsTestFunction V φ :=
  ⟨h.contDiff, h.hasCompactSupport, h.tsupport_subset.trans hUV⟩

/-- A directional derivative of a test function is a test function. -/
theorem fderiv_apply (h : IsTestFunction U φ) (v : E) :
    IsTestFunction U fun x => fderiv ℝ φ x v where
  contDiff := (h.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  hasCompactSupport := h.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v
  tsupport_subset := (tsupport_fderiv_apply_subset ℝ v).trans h.tsupport_subset

end IsTestFunction

section Integrable

variable [OpensMeasurableSpace E] {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {U : Set E} {μ : Measure E}

omit [NormedSpace ℝ E] in
/-- A continuous function with compact support in `U` times a locally integrable function on `U`,
for any continuous bilinear product, is integrable. -/
theorem MeasureTheory.LocallyIntegrableOn.integrable_bilin {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (B : G →L[ℝ] H →L[ℝ] W) {g : E → G} {f : E → H}
    (hf : LocallyIntegrableOn f U μ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ U) : Integrable (fun x => B (g x) (f x)) μ := by
  have hK : IntegrableOn f (tsupport g) μ := hf.integrableOn_compact_subset hgU hgc
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have h1 : IntegrableOn (fun x => B (g x) (f x)) (tsupport g) μ := by
    refine Integrable.mono' (hK.norm.const_mul (‖B‖ * C)) ?_ ?_
    · exact B.aestronglyMeasurable_comp₂
        (hg.stronglyMeasurable_of_hasCompactSupport hgc).aestronglyMeasurable
        hK.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      refine (B.le_opNorm₂ _ _).trans ?_
      gcongr
      exact hC x
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  intro x hx
  by_contra hxs
  exact hx (by simp [image_eq_zero_of_notMem_tsupport hxs])

end Integrable

namespace HasWeakExtDeriv

variable {U V : Set E} {ω ω' : E → E [⋀^Fin n]→L[ℝ] F} {η η' : E → E [⋀^Fin (n + 1)]→L[ℝ] F}
  {μ : Measure E}

section OpensMeasurable

variable [OpensMeasurableSpace E]

theorem integrable_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G}
    (h : LocallyIntegrableOn g U μ) {φ : E → ℝ} (hφ : IsTestFunction U φ) :
    Integrable (fun x => φ x • g x) μ :=
  h.integrable_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hφ.contDiff.continuous hφ.hasCompactSupport
    hφ.tsupport_subset

theorem integrable_oneWedge (h : LocallyIntegrableOn ω U μ) {φ : E → ℝ}
    (hφ : IsTestFunction U φ) : Integrable (fun x => oneWedge (fderiv ℝ φ x) (ω x)) μ :=
  h.integrable_bilin (oneWedgeL E F n) (hφ.contDiff.continuous_fderiv (by simp))
    (hφ.hasCompactSupport.fderiv ℝ) ((tsupport_fderiv_subset ℝ).trans hφ.tsupport_subset)

end OpensMeasurable

variable [μ.IsAddHaarMeasure]

theorem mono (h : HasWeakExtDeriv U ω η μ) (hVU : V ⊆ U) (hV : IsOpen V) :
    HasWeakExtDeriv V ω η μ where
  isOpen := hV
  locallyIntegrableOn := h.locallyIntegrableOn.mono_set hVU
  locallyIntegrableOn_deriv := h.locallyIntegrableOn_deriv.mono_set hVU
  integral_smul_eq φ hφ := h.integral_smul_eq φ (hφ.mono hVU)

/-- The scalars may be real numbers, or complex numbers if `F` is a complex vector space. -/
theorem const_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜)
    (h : HasWeakExtDeriv U ω η μ) : HasWeakExtDeriv U (c • ω) (c • η) μ where
  isOpen := h.isOpen
  locallyIntegrableOn := h.locallyIntegrableOn.smul c
  locallyIntegrableOn_deriv := h.locallyIntegrableOn_deriv.smul c
  integral_smul_eq φ hφ := by
    simp only [Pi.smul_apply, oneWedge_smul, smul_comm (φ _) c]
    rw [integral_smul, integral_smul, h.integral_smul_eq φ hφ, smul_neg]

theorem neg (h : HasWeakExtDeriv U ω η μ) : HasWeakExtDeriv U (-ω) (-η) μ := by
  simpa using h.const_smul (-1 : ℝ)

/-- The weak exterior derivative does not depend on the choice of the Haar measure. -/
theorem change_haar [LocallyCompactSpace E] [SecondCountableTopology E] [BorelSpace E]
    (h : HasWeakExtDeriv U ω η μ) (ν : Measure E) [ν.IsAddHaarMeasure] :
    HasWeakExtDeriv U ω η ν := by
  have e : ν = (Measure.addHaarScalarFactor ν μ : ℝ≥0∞) • μ :=
    Measure.isAddLeftInvariant_eq_smul ν μ
  have hl : ∀ {G : Type _} [NormedAddCommGroup G] {f : E → G},
      LocallyIntegrableOn f U μ → LocallyIntegrableOn f U ν := by
    intro G _ f hf x hx
    obtain ⟨s, hs, hi⟩ := hf x hx
    refine ⟨s, hs, ?_⟩
    rw [e, IntegrableOn, Measure.restrict_smul]
    exact Integrable.smul_measure hi ENNReal.coe_ne_top
  refine ⟨h.isOpen, hl h.locallyIntegrableOn, hl h.locallyIntegrableOn_deriv, fun φ hφ => ?_⟩
  rw [e, integral_smul_measure, integral_smul_measure, h.integral_smul_eq φ hφ, smul_neg]

variable [OpensMeasurableSpace E]

theorem add (h : HasWeakExtDeriv U ω η μ) (h' : HasWeakExtDeriv U ω' η' μ) :
    HasWeakExtDeriv U (ω + ω') (η + η') μ where
  isOpen := h.isOpen
  locallyIntegrableOn := h.locallyIntegrableOn.add h'.locallyIntegrableOn
  locallyIntegrableOn_deriv := h.locallyIntegrableOn_deriv.add h'.locallyIntegrableOn_deriv
  integral_smul_eq φ hφ := by
    simp only [Pi.add_apply, smul_add, oneWedge_add]
    rw [integral_add (integrable_smul h.locallyIntegrableOn_deriv hφ)
        (integrable_smul h'.locallyIntegrableOn_deriv hφ),
      integral_add (integrable_oneWedge h.locallyIntegrableOn hφ)
        (integrable_oneWedge h'.locallyIntegrableOn hφ),
      h.integral_smul_eq φ hφ, h'.integral_smul_eq φ hφ, neg_add]

theorem sub (h : HasWeakExtDeriv U ω η μ) (h' : HasWeakExtDeriv U ω' η' μ) :
    HasWeakExtDeriv U (ω - ω') (η - η') μ := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Composition with a continuous linear map `T : F → F'` of the values. -/
theorem clm_comp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F]
    [CompleteSpace F'] (T : F →L[ℝ] F') (h : HasWeakExtDeriv U ω η μ) :
    HasWeakExtDeriv U (fun x => T.compContinuousAlternatingMap (ω x))
      (fun x => T.compContinuousAlternatingMap (η x)) μ := by
  have hw : ∀ (ℓ : E →L[ℝ] ℝ) (α : E [⋀^Fin n]→L[ℝ] F),
      oneWedge ℓ (T.compContinuousAlternatingMap α) =
        T.compContinuousAlternatingMap (oneWedge ℓ α) := by
    intro ℓ α
    ext v
    simp [ContinuousAlternatingMap.oneWedge_apply]
  let A := fun k : ℕ => ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F F' (ι := Fin k)
  refine ⟨h.isOpen, fun x hx => ?_, fun x hx => ?_, fun φ hφ => ?_⟩
  · obtain ⟨s, hs, hi⟩ := h.locallyIntegrableOn x hx
    exact ⟨s, hs, (A n T).integrable_comp hi⟩
  · obtain ⟨s, hs, hi⟩ := h.locallyIntegrableOn_deriv x hx
    exact ⟨s, hs, (A (n + 1) T).integrable_comp hi⟩
  · have e := congrArg (A (n + 1) T) (h.integral_smul_eq φ hφ)
    rw [_root_.map_neg,
      ← ContinuousLinearMap.integral_comp_comm _ (integrable_smul h.locallyIntegrableOn_deriv hφ),
      ← ContinuousLinearMap.integral_comp_comm _ (integrable_oneWedge h.locallyIntegrableOn hφ)]
      at e
    simp only [hw]
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) e
    change φ x • T.compContinuousAlternatingMap (η x) =
      T.compContinuousAlternatingMap (φ x • η x)
    ext v
    simp

/-- The weak exterior derivative is unique almost everywhere. -/
theorem unique [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F]
    (h : HasWeakExtDeriv U ω η μ) (h' : HasWeakExtDeriv U ω η' μ) :
    ∀ᵐ x ∂μ, x ∈ U → η x = η' x := by
  have h0 := h.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (h.locallyIntegrableOn_deriv.sub h'.locallyIntegrableOn_deriv) (fun φ h1 h2 h3 => by
      have hφ : IsTestFunction U φ := ⟨h1, h2, h3⟩
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub (integrable_smul h.locallyIntegrableOn_deriv hφ)
        (integrable_smul h'.locallyIntegrableOn_deriv hφ), h.integral_smul_eq φ hφ,
        h'.integral_smul_eq φ hφ, sub_self])
  filter_upwards [h0] with x hx hxU
  exact sub_eq_zero.1 (hx hxU)

end HasWeakExtDeriv

section

omit [MeasurableSpace E]

/-- A linear form in the dual basis. -/
theorem ContinuousLinearMap.eq_sum_coord [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (ℓ : E →L[ℝ] ℝ) :
    ℓ = ∑ i, ℓ (b i) • LinearMap.toContinuousLinearMap (b.coord i) := by
  classical
  refine ContinuousLinearMap.coe_injective (b.ext fun j => ?_)
  simp [Finsupp.single_apply]

/-- A symmetric matrix contracted with `c i ∧ c j ∧ ω` gives zero. -/
theorem ContinuousAlternatingMap.sum_symm_oneWedge_oneWedge {ι : Type*} [Fintype ι]
    (c : ι → E →L[ℝ] ℝ) (H : ι → ι → ℝ) (hH : ∀ i j, H i j = H j i) (ω : E [⋀^Fin n]→L[ℝ] F) :
    ∑ i, ∑ j, H i j • oneWedge (c i) (oneWedge (c j) ω) = 0 := by
  have h4 : ∑ i, ∑ j, H i j • oneWedge (c i) (oneWedge (c j) ω) =
      -∑ i, ∑ j, H i j • oneWedge (c i) (oneWedge (c j) ω) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib, ← smul_neg]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hH i j, oneWedge_oneWedge_comm (c i) (c j)]
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h4
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

/-- `∑ i, c i ∧ d(∂ᵢφ) ∧ ω = 0`, by the symmetry of the second derivative. -/
theorem IsTestFunction.sum_oneWedge_oneWedge_fderiv [FiniteDimensional ℝ E] {U : Set E}
    {φ : E → ℝ} (hφ : IsTestFunction U φ) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x : E)
    (ω : E [⋀^Fin n]→L[ℝ] F) :
    ∑ i, oneWedge (LinearMap.toContinuousLinearMap (b.coord i))
      (oneWedge (fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x) ω) = 0 := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hs : ∀ u v, fderiv ℝ (fderiv ℝ φ) x u v = fderiv ℝ (fderiv ℝ φ) x v u :=
    fun u v => (hφ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v
  have hdi : ∀ i u, fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x u =
      fderiv ℝ (fderiv ℝ φ) x u (b i) := by
    intro i u
    rw [fderiv_clm_apply hdiff (differentiableAt_const _)]
    simp
  rw [← ContinuousAlternatingMap.sum_symm_oneWedge_oneWedge
    (fun i => LinearMap.toContinuousLinearMap (b.coord i))
    (fun i j => fderiv ℝ (fderiv ℝ φ) x (b j) (b i)) (fun i j => hs _ _) ω]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [(fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x).eq_sum_coord b, sum_oneWedge,
    ← oneWedgeL_apply, _root_.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [oneWedgeL_apply, smul_oneWedge, oneWedge_smul, hdi]

end

namespace HasWeakExtDeriv

variable [OpensMeasurableSpace E] [FiniteDimensional ℝ E] [CompleteSpace F] {U : Set E}
  {ω : E → E [⋀^Fin n]→L[ℝ] F} {η : E → E [⋀^Fin (n + 1)]→L[ℝ] F} {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **`d d = 0`**, tested: `∫ dφ ∧ dω = 0`. -/
theorem integral_oneWedge_fderiv_eq_zero (h : HasWeakExtDeriv U ω η μ) {φ : E → ℝ}
    (hφ : IsTestFunction U φ) : ∫ x, oneWedge (fderiv ℝ φ x) (η x) ∂μ = 0 := by
  let b := Module.finBasis ℝ E
  let L := fun i => oneWedgeL E F (n + 1) (LinearMap.toContinuousLinearMap (b.coord i))
  have hi : ∀ i, IsTestFunction U fun x => fderiv ℝ φ x (b i) := fun i => hφ.fderiv_apply (b i)
  have I1 : ∀ i, Integrable (fun x => fderiv ℝ φ x (b i) • η x) μ := fun i =>
    integrable_smul h.locallyIntegrableOn_deriv (hi i)
  have I2 : ∀ i,
      Integrable (fun x => oneWedge (fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x) (ω x)) μ :=
    fun i => integrable_oneWedge h.locallyIntegrableOn (hi i)
  calc ∫ x, oneWedge (fderiv ℝ φ x) (η x) ∂μ
      = ∫ x, ∑ i, L i (fderiv ℝ φ x (b i) • η x) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change oneWedge (fderiv ℝ φ x) (η x) = _
        conv_lhs => rw [(fderiv ℝ φ x).eq_sum_coord b, sum_oneWedge]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_oneWedge, _root_.map_smul, oneWedgeL_apply]
    _ = ∑ i, ∫ x, L i (fderiv ℝ φ x (b i) • η x) ∂μ :=
        integral_finsetSum _ fun i _ => (L i).integrable_comp (I1 i)
    _ = ∑ i, -∫ x, L i (oneWedge (fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x) (ω x)) ∂μ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(L i).integral_comp_comm (I1 i), h.integral_smul_eq _ (hi i), _root_.map_neg,
          (L i).integral_comp_comm (I2 i)]
    _ = -∫ x, ∑ i, L i (oneWedge (fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x) (ω x)) ∂μ := by
        rw [Finset.sum_neg_distrib, integral_finsetSum _ fun i _ => (L i).integrable_comp (I2 i)]
    _ = 0 := by
        rw [neg_eq_zero, ← integral_zero E (E [⋀^Fin (n + 1 + 1)]→L[ℝ] F)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
          hφ.sum_oneWedge_oneWedge_fderiv b x (ω x))

/-- **`d d = 0`** for the weak exterior derivative. -/
theorem weak_dd (h : HasWeakExtDeriv U ω η μ) : HasWeakExtDeriv U η (fun _ => 0) μ := by
  refine ⟨h.isOpen, h.locallyIntegrableOn_deriv,
    (integrable_zero E (E [⋀^Fin (n + 1 + 1)]→L[ℝ] F) μ).locallyIntegrable.locallyIntegrableOn U,
    fun φ hφ => ?_⟩
  rw [h.integral_oneWedge_fderiv_eq_zero hφ, neg_zero]
  simp only [smul_zero, integral_zero]

end HasWeakExtDeriv
