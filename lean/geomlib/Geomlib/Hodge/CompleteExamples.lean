/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.L2Integral
import Geomlib.Hodge.CompactnessExamples
import Geomlib.Hodge.Complete
import Geomlib.Hodge.HodgeTheoremExamples
import Geomlib.Manifold.Complete.Examples
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Examples for the harmonic forms on complete manifolds

* **The line with the measure `exp (x²) dx`.** The form `exp (-x²) dx` is in `L²` and harmonic, and
  the harmonic forms of degree 1 are its multiples (`HodgeExamples.harmonic_expVolume`,
  `HodgeExamples.finrank_harmonic_expVolume`), although the line is complete and every form of
  degree 1 is exact.
  * This form is `dv` for a bounded function `v`. So the conditions on the primitive in the theorems
    of `Geomlib.Hodge.Complete` cannot be omitted
    (`HodgeExamples.not_memLpForm_gaussPrimitive`,
    `HodgeExamples.not_memLpForm_inv_smul_gaussPrimitive`).
  * The theorem of Kodaira: for `f` in `L²` the function `f - c exp (-x²)`, `c = (∫ f dx) / √π`, is
    a limit of derivatives of test functions (`HodgeExamples.exists_seq_tendsto_deriv`).
  * The Fredholm criterion in degree 1: `‖u‖ ≤ 2 (‖δu‖ + ‖u‖_{[-2, 2]})`
    (`HodgeExamples.norm_le_expVolume`). So the range of `d` is closed, and `f dx` is `dv` with `v`
    in `L²` if and only if `∫ f dx = 0`
    (`HodgeExamples.exists_mem_graph_extDeriv_iff_integral_eq_zero`).
* **The interval `(-1, 1)`.** The form `dx` is closed and weakly coclosed, there is no harmonic form
  except zero, and `dx` is not a limit of forms `dα`, `α` with compact support. So the theorem of
  Kodaira holds with the closed and weakly coclosed forms, but not with `LpForm.harmonic`
  (`HodgeExamples.dt_mem_closedCoclosed_interval`, `HodgeExamples.not_tendsto_dt_interval`): for `f`
  in `L²` the form `f dx` is `c dx`, where `c` is the mean value of `f`, plus a limit of forms `dα`
  (`HodgeExamples.exists_seq_tendsto_deriv_interval`).
* `HodgeExamples.exists_ae_eq_const_of_memLp_inv_smul`: a theorem of Liouville on a Euclidean space,
  for functions `v` with `v / (1 + |x|)` in `L²`. If the dimension is at least 2, then `v = 0`
  (`HodgeExamples.ae_eq_zero_of_memLp_inv_smul`).
* `HodgeExamples.harmonic_euclidean`: a Euclidean space that is not zero has no harmonic form in
  `L²` except zero, by the theorem on flows of isometries for the translations. The hypothesis on
  the measure in that theorem cannot be omitted
  (`HodgeExamples.not_mpullbackForm_translation_gaussForm`).
* The rotations of the circle act trivially on the harmonic forms
  (`HodgeExamples.mpullbackForm_rotation_of_mem_harmonic`).
-/

open Set Filter MeasureTheory Module Bundle Metric
open scoped Manifold Topology ENNReal NNReal
open FormExamples LpForm MetricExamples

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace HodgeExamples

/-! ### Forms on the line -/

/-- A form of degree 1 on the line. -/
theorem eq_smul_dt (a : ℝ [⋀^Fin 1]→L[ℝ] ℝ) : a = a (fun _ => 1) • dt := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 := a.toMultilinearMap.map_smul_univ v fun _ => 1
  have h2 : (fun i => v i • (1 : ℝ)) = v := funext fun i => by simp
  rw [h2] at h1
  refine h1.trans ?_
  rw [_root_.smul_apply, dt_apply, Fin.prod_univ_one, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

/-- A form of degree 0 on the line. -/
theorem eq_const (a : ℝ [⋀^Fin 0]→L[ℝ] ℝ) : a = const ℝ (a fun _ => 1) :=
  ContinuousAlternatingMap.ext fun _ => congrArg a (Subsingleton.elim _ _)

private theorem norm_equivL_symm {k : ℕ} {a : ℝ [⋀^Fin k]→L[ℝ] ℝ} {c : ℝ}
    (h : formInner ℝ a a = c * c) : ‖(FormFibre.equivL ℝ ℝ k).symm a‖ = |c| := by
  have h1 : formNorm a ^ 2 = |c| ^ 2 := by
    rw [sq_abs, sq c, ← h, formNorm_sq_eq_re (𝕜 := ℝ), RCLike.re_to_real]
  exact (FormFibre.norm_eq_formNorm _).trans
    ((sq_eq_sq₀ (formNorm_nonneg _) (abs_nonneg c)).1 h1)

private theorem formNorm_of_eq_const {ω : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 0]→L[ℝ] ℝ}
    {c x : ℝ} (h : ω x = const ℝ c) : formNorm (ω x) = |c| :=
  (formNorm_tangentSpace ω x).trans ((congrArg (fun a : ℝ [⋀^Fin 0]→L[ℝ] ℝ =>
    ‖(FormFibre.equivL ℝ ℝ 0).symm a‖) h).trans (norm_equivL_symm (formInner_const c c)))

private theorem formNorm_of_eq_smul_dt {ω : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] ℝ}
    {c x : ℝ} (h : ω x = c • dt) : formNorm (ω x) = |c| :=
  (formNorm_tangentSpace ω x).trans ((congrArg (fun a : ℝ [⋀^Fin 1]→L[ℝ] ℝ =>
    ‖(FormFibre.equivL ℝ ℝ 1).symm a‖) h).trans (norm_equivL_symm (formInner_smul_dt c c)))

private theorem locallyIntegrableOn_clm_comp {X Y Z : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {μ : Measure X} {f : X → Y} {s : Set X} (h : LocallyIntegrableOn f s μ)
    (L : Y →L[ℝ] Z) : LocallyIntegrableOn (fun x => L (f x)) s μ := fun x hx =>
  let ⟨t, ht, hi⟩ := h x hx
  ⟨t, ht, L.integrable_comp hi⟩

private theorem locallyIntegrableOn_const_iff {f : ℝ → ℝ} {O : Set ℝ} :
    LocallyIntegrableOn (fun x => const ℝ (f x)) O volume ↔ LocallyIntegrableOn f O := by
  refine ⟨fun h => locallyIntegrableOn_clm_comp h (ContinuousAlternatingMap.apply ℝ ℝ ℝ 0),
    fun h => ?_⟩
  have h1 := locallyIntegrableOn_clm_comp h (ContinuousLinearMap.toSpanSingleton ℝ (const ℝ 1))
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_const, mul_one] using h1

private theorem locallyIntegrableOn_smul_dt_iff {f : ℝ → ℝ} {O : Set ℝ} :
    LocallyIntegrableOn (fun x => f x • dt) O volume ↔ LocallyIntegrableOn f O := by
  refine ⟨fun h => ?_, fun h =>
    locallyIntegrableOn_clm_comp h (ContinuousLinearMap.toSpanSingleton ℝ dt)⟩
  refine (locallyIntegrableOn_clm_comp h
    (ContinuousAlternatingMap.apply ℝ ℝ ℝ fun _ => 1)).congr (.of_forall fun x => ?_)
  change f x * dt (fun _ => 1) = f x
  rw [dt_apply, mul_one]

/-- **The codifferential on the line is the weak derivative**: `δ (g dx) = b` on `O` if and only if
`g' = -b` on `O`, both in the weak sense. -/
theorem mhasWeakCodiff_smul_dt_iff {g b : ℝ → ℝ} {O : Set ℝ} :
    MHasWeakCodiff 𝓘(ℝ, ℝ) O volume (fun x => g x • dt) (fun x => const ℝ (b x)) ↔
      MHasWeakExtDeriv 𝓘(ℝ, ℝ) O (fun x => const ℝ (g x)) fun x => (-b x) • dt := by
  rw [mhasWeakExtDeriv_iff volume]
  -- the two integrals for a test function
  have h1 (φ : ℝ → ℝ) : (∫ x, φ x • ((-b x) • dt) =
      -∫ x, ContinuousAlternatingMap.oneWedge (fderiv ℝ φ x) (const ℝ (g x))) ↔
        ∫ x, deriv φ x * g x = ∫ x, φ x * b x := by
    simp only [oneWedge_const, smul_smul, fderiv_apply_one_eq_deriv, integral_smul_const, mul_neg,
      integral_neg, ← neg_smul]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h2 := congrArg (fun a : ℝ [⋀^Fin 1]→L[ℝ] ℝ => a fun _ => 1) h
    simp only [_root_.smul_apply, dt_apply, smul_eq_mul, mul_one, neg_inj] at h2
    exact h2.symm
  have h2 {α : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ} {φ : ℝ → ℝ} (h3 : ∀ x, α x = const ℝ (φ x))
      (h4 : ∀ x, mextDeriv 𝓘(ℝ, ℝ) α x = deriv φ x • dt) :
      (∫ x, formInner ℝ (V := TangentSpace 𝓘(ℝ, ℝ) x) (mextDeriv 𝓘(ℝ, ℝ) α x) (g x • dt) =
        ∫ x, formInner ℝ (V := TangentSpace 𝓘(ℝ, ℝ) x) (α x) (const ℝ (b x))) ↔
          ∫ x, deriv φ x * g x = ∫ x, φ x * b x := by
    refine iff_of_eq (congrArg₂ _ (integral_congr_ae (.of_forall fun x => ?_))
      (integral_congr_ae (.of_forall fun x => ?_)))
    · exact (formInner_tangentSpace (mextDeriv 𝓘(ℝ, ℝ) α) (fun x => g x • dt) x).trans
        ((congrArg (fun a : ℝ [⋀^Fin 1]→L[ℝ] ℝ => formInner ℝ a (g x • dt)) (h4 x)).trans
          (formInner_smul_dt _ _))
    · exact (formInner_tangentSpace α (fun x => const ℝ (b x)) x).trans
        ((congrArg (fun a : ℝ [⋀^Fin 0]→L[ℝ] ℝ => formInner ℝ a (const ℝ (b x))) (h3 x)).trans
          (formInner_const _ _))
  constructor
  · intro h
    refine ⟨h.isOpen, locallyIntegrableOn_const_iff.2 (locallyIntegrableOn_smul_dt_iff.1
      ((locMemLpFormOn_one_iff h.isOpen).1 h.locMemLpFormOn)),
      locallyIntegrableOn_smul_dt_iff.2 (locallyIntegrableOn_const_iff.1
        ((locMemLpFormOn_one_iff h.isOpen).1 h.locMemLpFormOn_codiff)).neg, fun φ hφ => ?_⟩
    have hα : IsTestForm 𝓘(ℝ, ℝ) O fun x => const ℝ (φ x) := by
      have h3 : (fun x => const ℝ (φ x)) = fun x => φ x • const ℝ 1 := funext fun x => by
        rw [smul_const, mul_one]
      rw [h3]
      exact isTestForm_iff.2 ⟨hφ.contDiff.smul contDiff_const, hφ.hasCompactSupport.smul_right,
        (tsupport_smul_subset_left φ _).trans hφ.tsupport_subset⟩
    obtain ⟨ψ, -, -, -, h3, h4⟩ := exists_eq_const_of_isTestForm hα
    obtain rfl : φ = ψ := funext fun x => const_injective (h3 x)
    exact (h1 φ).2 ((h2 h3 h4).1 (h.integral_eq _ hα))
  · intro h
    refine ⟨h.isOpen, (locMemLpFormOn_one_iff h.isOpen).2 (locallyIntegrableOn_smul_dt_iff.2
      (locallyIntegrableOn_const_iff.1 h.locallyIntegrableOn)),
      (locMemLpFormOn_one_iff h.isOpen).2 (locallyIntegrableOn_const_iff.2 ?_), fun α hα => ?_⟩
    · exact (locallyIntegrableOn_smul_dt_iff.1 h.locallyIntegrableOn_deriv).neg.congr
        (.of_forall fun x => neg_neg (b x))
    obtain ⟨φ, h3, h4, h5, h6, h7⟩ := exists_eq_const_of_isTestForm hα
    exact (h2 h6 h7).2 ((h1 φ).1 (h.integral_smul_eq φ ⟨h3, h4, h5⟩))

/-! ### The line with the measure `exp (x²) dx` -/

/-- The density `exp (x²)`. -/
noncomputable def expDensity (x : ℝ) : ℝ≥0 := ⟨Real.exp (x ^ 2), (Real.exp_pos _).le⟩

/-- The measure `exp (x²) dx` on the line. -/
noncomputable def expVolume : Measure ℝ := volume.withDensity fun x => expDensity x

theorem continuous_expDensity : Continuous expDensity :=
  continuous_induced_rng.2 (by fun_prop : Continuous fun x : ℝ => Real.exp (x ^ 2))

theorem expDensity_pos (x : ℝ) : 0 < expDensity x := Real.exp_pos _

theorem isLocallyHaarOn_expVolume : IsLocallyHaarOn 𝓘(ℝ, ℝ) univ expVolume :=
  (isLocallyHaarOn_univ_of_isAddHaar volume).withDensity continuous_expDensity.continuousOn
    fun _ _ => expDensity_pos _

private theorem gaussDensity_pos (x : ℝ) : 0 < gaussDensity x := Real.exp_pos _

theorem ae_expVolume_iff {P : ℝ → Prop} : (∀ᵐ x ∂expVolume, P x) ↔ ∀ᵐ x, P x :=
  ⟨fun h => (withDensity_absolutelyContinuous'
    continuous_expDensity.measurable.coe_nnreal_ennreal.aemeasurable
      (.of_forall fun x => ENNReal.coe_ne_zero.2 (expDensity_pos x).ne')).ae_le h,
    fun h => (withDensity_absolutelyContinuous _ _).ae_le h⟩

theorem ae_gaussVolume_iff {P : ℝ → Prop} : (∀ᵐ x ∂gaussVolume, P x) ↔ ∀ᵐ x, P x :=
  ⟨fun h => (withDensity_absolutelyContinuous'
    continuous_gaussDensity.measurable.coe_nnreal_ennreal.aemeasurable
      (.of_forall fun x => ENNReal.coe_ne_zero.2 (gaussDensity_pos x).ne')).ae_le h,
    fun h => (withDensity_absolutelyContinuous _ _).ae_le h⟩

/-- **The norm of `exp (x²) f` for the measure `exp (-x²) dx` is the norm of `f` for the measure
`exp (x²) dx`**, on every measurable set. -/
theorem eLpNorm_exp_mul {f : ℝ → ℝ} (hf : AEStronglyMeasurable f) {S : Set ℝ}
    (hS : MeasurableSet S) : eLpNorm (fun x => Real.exp (x ^ 2) * f x) 2 (gaussVolume.restrict S) =
      eLpNorm f 2 (expVolume.restrict S) := by
  have h1 {ρ : ℝ → ℝ≥0} (hρ : Continuous ρ) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g) :
      eLpNorm g 2 ((volume.withDensity fun x => ρ x).restrict S) ^ 2 =
        ∫⁻ x in S, ρ x * ‖g x‖ₑ ^ 2 := by
    rw [eLpNorm_two_sq (hg.mono_ac (Measure.restrict_le_self.absolutelyContinuous.trans
      (withDensity_absolutelyContinuous _ _))), restrict_withDensity hS,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρ.measurable.coe_nnreal_ennreal
        (.of_forall fun _ => ENNReal.coe_lt_top)]
    rfl
  have h0 : Function.Injective fun a : ℝ≥0∞ => a ^ 2 := by
    simpa only [ENNReal.rpow_ofNat] using ENNReal.rpow_left_injective (x := 2) two_ne_zero
  refine h0 ?_
  dsimp only
  have h2 : AEStronglyMeasurable fun x : ℝ => Real.exp (x ^ 2) * f x :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp (x ^ 2)).aestronglyMeasurable.mul hf
  rw [gaussVolume, expVolume, h1 continuous_gaussDensity h2, h1 continuous_expDensity hf]
  refine lintegral_congr fun x => ?_
  have h2 : (gaussDensity x : ℝ≥0∞) = ‖Real.exp (-x ^ 2)‖ₑ := by
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le, ENNReal.ofReal]
    exact congrArg _ (Real.toNNReal_of_nonneg (Real.exp_pos _).le).symm
  have h3 : (expDensity x : ℝ≥0∞) = ‖Real.exp (x ^ 2)‖ₑ := by
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le, ENNReal.ofReal]
    exact congrArg _ (Real.toNNReal_of_nonneg (Real.exp_pos _).le).symm
  rw [h2, h3, ← eNorm_pow, ← eNorm_mul, ← eNorm_pow, ← eNorm_mul]
  congr 1
  have h4 : Real.exp (-x ^ 2) * Real.exp (x ^ 2) = 1 := by
    rw [← Real.exp_add]
    simp
  linear_combination (Real.exp (x ^ 2) * f x ^ 2) * h4

/-- The form `exp (-x²) dx` is in `L²` for the measure `exp (x²) dx`. -/
theorem memLp_gaussian_expVolume : MemLp gaussian 2 expVolume := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  have h1 := eLpNorm_exp_mul contDiff_gaussian.continuous.aestronglyMeasurable MeasurableSet.univ
  simp only [Measure.restrict_univ] at h1
  have h2 (x : ℝ) : Real.exp (x ^ 2) * gaussian x = 1 := by
    rw [gaussian, ← Real.exp_add]
    simp
  rw [← h1]
  simp only [h2]
  exact (memLp_const (1 : ℝ)).eLpNorm_lt_top

private theorem aestronglyMeasurable_apply_one {k : ℕ} (u : LpForm 𝓘(ℝ, ℝ) ℝ k 2 expVolume) :
    AEStronglyMeasurable fun x => (u x : ℝ [⋀^Fin k]→L[ℝ] ℝ) fun _ => 1 := by
  have h1 := (memLpForm_iff_memLp.1 u.memLpForm).aestronglyMeasurable
  have h2 := ((ContinuousAlternatingMap.apply ℝ ℝ ℝ fun _ => (1 : ℝ)).comp
    (FormFibre.equivL ℝ ℝ k).toContinuousLinearMap).continuous.comp_aestronglyMeasurable h1
  exact h2.mono_ac (withDensity_absolutelyContinuous'
    continuous_expDensity.measurable.coe_nnreal_ennreal.aemeasurable
      (.of_forall fun x => ENNReal.coe_ne_zero.2 (expDensity_pos x).ne'))

/-- **The transformation `u ↦ exp (x²) u`**: a form `u = g dx` in `L²` for the measure `exp (x²) dx`
with `δu = w` gives the function `k = exp (x²) g` in `L²` for the measure `exp (-x²) dx`, and `dk`
has the norm of `w`. The norms of `u` and `k` are equal on every measurable set. -/
theorem exists_mem_graph_extDeriv_gaussVolume {u : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 expVolume}
    {w : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 expVolume}
    (h : (u, w) ∈ (codiff 𝓘(ℝ, ℝ) ℝ 0 expVolume univ ℝ).graph) :
    ∃ (k : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 gaussVolume) (v : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 gaussVolume),
      (k, v) ∈ (extDeriv 𝓘(ℝ, ℝ) ℝ 0 2 gaussVolume univ ℝ).graph ∧
      (∀ᵐ x, k x = const ℝ (Real.exp (x ^ 2) * (u x : ℝ [⋀^Fin 1]→L[ℝ] ℝ) fun _ => 1)) ∧
      (∀ S, MeasurableSet S → eLpNorm (fun x => formNorm (k x)) 2 (gaussVolume.restrict S) =
        eLpNorm (fun x => formNorm (u x)) 2 (expVolume.restrict S)) ∧ ‖v‖ = ‖w‖ := by
  let g : ℝ → ℝ := fun x => (u x : ℝ [⋀^Fin 1]→L[ℝ] ℝ) fun _ => 1
  let b : ℝ → ℝ := fun x => (w x : ℝ [⋀^Fin 0]→L[ℝ] ℝ) fun _ => 1
  have hg : AEStronglyMeasurable g := aestronglyMeasurable_apply_one u
  have hb : AEStronglyMeasurable b := aestronglyMeasurable_apply_one w
  have hu (x : ℝ) : u x = g x • dt := eq_smul_dt (u x)
  have hw (x : ℝ) : w x = const ℝ (b x) := eq_const (w x)
  -- the weak derivative
  have h1 : MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ (fun x => const ℝ (Real.exp (x ^ 2) * g x))
      fun x => (Real.exp (x ^ 2) * -b x) • dt := by
    have h2 := (mhasWeakCodiff_withDensity_iff continuous_expDensity expDensity_pos).1
      (mhasWeakCodiff_of_mem_graph isLocallyHaarOn_expVolume h)
    have h3 := h2.congr_ae (ω' := fun x => (Real.exp (x ^ 2) * g x) • dt)
      (ζ' := fun x => const ℝ (Real.exp (x ^ 2) * b x))
      (.of_forall fun x _ => (congrArg _ (hu x)).trans (smul_smul _ _ _))
      (.of_forall fun x _ => (congrArg _ (hw x)).trans (smul_const _ _))
    exact (mhasWeakCodiff_smul_dt_iff.1 h3).congr (fun _ _ => rfl) fun x _ => by rw [mul_neg]
  -- the norms
  have hac {S : Set ℝ} : expVolume.restrict S ≪ volume :=
    Measure.restrict_le_self.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hac' {S : Set ℝ} : gaussVolume.restrict S ≪ volume :=
    Measure.restrict_le_self.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have he : AEStronglyMeasurable fun x : ℝ => Real.exp (x ^ 2) :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp (x ^ 2)).aestronglyMeasurable
  have hg1 (S : Set ℝ) : eLpNorm (fun x => formNorm (u x)) 2 (expVolume.restrict S) =
      eLpNorm g 2 (expVolume.restrict S) :=
    (eLpNorm_congr_ae (.of_forall fun x => formNorm_of_eq_smul_dt (hu x))).trans
      (eLpNorm_norm _ (hg.mono_ac hac))
  have hb1 (S : Set ℝ) : eLpNorm (fun x => formNorm (w x)) 2 (expVolume.restrict S) =
      eLpNorm (fun x => -b x) 2 (expVolume.restrict S) :=
    (eLpNorm_congr_ae (.of_forall fun x => (formNorm_of_eq_const (hw x)).trans
      (abs_neg (b x)).symm)).trans (eLpNorm_norm _ (hb.neg.mono_ac hac))
  have hk : MemLp (fun x => Real.exp (x ^ 2) * g x) 2 gaussVolume := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    have h2 := eLpNorm_exp_mul hg MeasurableSet.univ
    rw [← hg1] at h2
    simp only [Measure.restrict_univ] at h2
    rw [h2]
    exact u.memLpForm.memLp_formNorm.eLpNorm_lt_top
  have hv : MemLp (fun x => Real.exp (x ^ 2) * -b x) 2 gaussVolume := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    have h2 := eLpNorm_exp_mul hb.neg MeasurableSet.univ
    rw [show (-b) = fun x => -b x from rfl, ← hb1] at h2
    simp only [Measure.restrict_univ] at h2
    refine h2.trans_lt ?_
    exact w.memLpForm.memLp_formNorm.eLpNorm_lt_top
  have hk1 := coeFn_toLp (memLpForm_const_comp hk)
  have hv1 := coeFn_toLp (memLpForm_smul_dt hv)
  have hkv := toLp_mem_graph_extDeriv (𝕜 := ℝ) isLocallyHaarOn_gaussVolume h1
    (memLpForm_const_comp hk) (memLpForm_smul_dt hv)
  refine ⟨_, _, hkv, ae_gaussVolume_iff.1 hk1, fun S hS => ?_, ?_⟩
  · rw [hg1, ← eLpNorm_exp_mul hg hS]
    exact (eLpNorm_congr_ae ((ae_restrict_of_ae hk1).mono fun x hx =>
      formNorm_of_eq_const hx)).trans (eLpNorm_norm _ ((he.mul hg).mono_ac hac'))
  · rw [norm_def, norm_def]
    refine congrArg ENNReal.toReal ?_
    have h2 := eLpNorm_exp_mul hb.neg MeasurableSet.univ
    rw [show (-b) = fun x => -b x from rfl, ← hb1] at h2
    simp only [Measure.restrict_univ] at h2
    refine Eq.trans ?_ h2
    have h3 := hac' (S := univ)
    rw [Measure.restrict_univ] at h3
    exact (eLpNorm_congr_ae (hv1.mono fun x hx => formNorm_of_eq_smul_dt hx)).trans
      (eLpNorm_norm _ ((he.mul hb.neg).mono_ac h3))

/-- The form `exp (-x²) dx` as an element of `L²` for the measure `exp (x²) dx`. -/
noncomputable def gaussForm : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 expVolume :=
  (memLpForm_smul_dt memLp_gaussian_expVolume).toLp

theorem coeFn_gaussForm : ∀ᵐ x, gaussForm x = gaussian x • dt :=
  ae_expVolume_iff.1 (coeFn_toLp (memLpForm_smul_dt memLp_gaussian_expVolume))

theorem gaussForm_ne_zero : gaussForm ≠ 0 := fun h => by
  have h1 : ∀ᵐ x : ℝ, False := by
    filter_upwards [coeFn_gaussForm, ae_expVolume_iff.1 (coeFn_zero (I := 𝓘(ℝ, ℝ)) (F := ℝ)
      (n := 1) (p := 2) (μ := expVolume))] with x h2 h3
    rw [h] at h2
    exact smul_ne_zero (Real.exp_pos _).ne' dt_ne_zero (h2.symm.trans h3)
  have h2 := ae_iff.1 h1
  simp at h2

private theorem mhasWeakExtDeriv_one_form {ω : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : MemLpForm 𝓘(ℝ, ℝ) ω 2 expVolume) : MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ ω fun _ => 0 :=
  (mem_locClosed_of_finrank_le (𝕜 := ℝ) (hO := isOpen_univ) isLocallyHaarOn_expVolume (by simp)
    (h.locMemLpFormOn univ)).2

private theorem hasSmallCutoffs_line : HasSmallCutoffs 𝓘(ℝ, ℝ) ℝ := hasSmallCutoffs_of_completeSpace

/-- **The form `exp (-x²) dx` is harmonic on the line with the measure `exp (x²) dx`.** -/
theorem gaussForm_mem_harmonic : gaussForm ∈ harmonic 𝓘(ℝ, ℝ) ℝ expVolume univ ℝ 1 := by
  rw [mem_harmonic_succ_iff_of_hasSmallCutoffs hasSmallCutoffs_line isLocallyHaarOn_expVolume]
  refine ⟨mhasWeakExtDeriv_one_form (memLpForm _), ?_⟩
  refine (mhasWeakCodiff_withDensity_iff continuous_expDensity expDensity_pos).2 ?_
  have h0 : const ℝ 0 = 0 := ContinuousAlternatingMap.ext fun _ => rfl
  have h1 : MHasWeakCodiff 𝓘(ℝ, ℝ) univ volume (fun x : ℝ => (1 : ℝ) • dt) fun _ => 0 :=
    (weakCodiff_smul_dt (u := fun _ => 1) contDiff_const).congr_ae (.of_forall fun _ _ => rfl)
      (.of_forall fun x _ => (congrArg (const ℝ) (by simp)).trans h0)
  refine h1.congr_ae (coeFn_gaussForm.mono fun x hx _ => ?_) (.of_forall fun x _ => ?_)
  · refine Eq.symm ((congrArg ((expDensity x : ℝ) • ·) hx).trans ((smul_smul _ _ _).trans ?_))
    refine congrArg (· • dt) ?_
    change Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1
    rw [← Real.exp_add]
    simp
  · exact (smul_zero (expDensity x : ℝ)).symm

/-- **The harmonic forms of degree 1 on the line with the measure `exp (x²) dx` are the multiples of
`exp (-x²) dx`.** On the line with the measure `dx` there are no such forms except 0. -/
theorem harmonic_expVolume : harmonic 𝓘(ℝ, ℝ) ℝ expVolume univ ℝ 1 = ℝ ∙ gaussForm := by
  refine le_antisymm (fun h hh => ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 gaussForm_mem_harmonic)
  have h1 : (h, (0 : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 expVolume)) ∈
      (codiff 𝓘(ℝ, ℝ) ℝ 0 expVolume univ ℝ).graph := LinearPMap.mem_ker_iff_mem_graph.1 hh.2
  obtain ⟨k, v, h2, h3, -, h4⟩ := exists_mem_graph_extDeriv_gaussVolume h1
  have hv : v = 0 := norm_eq_zero.1 (h4.trans norm_zero)
  -- the function `exp (x²) h` is constant
  have h5 : MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ k fun _ => 0 :=
    ((mem_graph_extDeriv_iff isLocallyHaarOn_gaussVolume).1 h2).congr_ae isLocallyHaarOn_gaussVolume
      subset_rfl (.of_forall fun _ _ => rfl) (by
        rw [hv]
        exact coeFn_zero.mono fun _ hx _ => hx)
  obtain ⟨c, h6⟩ := h5.exists_ae_eq_const isLocallyHaarOn_gaussVolume subset_rfl isPreconnected_univ
  refine Submodule.mem_span_singleton.2 ⟨c, LpForm.ext (ae_expVolume_iff.2 ?_)⟩
  filter_upwards [h3, ae_gaussVolume_iff.1 h6, coeFn_gaussForm,
    ae_expVolume_iff.1 (coeFn_smul c gaussForm)] with x h7 h8 h9 h10
  have h11 : Real.exp (x ^ 2) * ((h x : ℝ [⋀^Fin 1]→L[ℝ] ℝ) fun _ => 1) = c :=
    const_injective (h7.symm.trans (h8 trivial))
  refine h10.trans ((congrArg (c • ·) h9).trans ((smul_smul _ _ _).trans ?_))
  refine Eq.trans (congrArg (· • dt) ?_) (eq_smul_dt (h x)).symm
  have h12 : gaussian x * Real.exp (x ^ 2) = 1 := by
    rw [gaussian, ← Real.exp_add]
    simp
  generalize ((h x : ℝ [⋀^Fin 1]→L[ℝ] ℝ) fun _ => 1) = b at h11 ⊢
  linear_combination b * h12 - gaussian x * h11

/-- The space of the harmonic forms of degree 1 has dimension 1. -/
theorem finrank_harmonic_expVolume : finrank ℝ (harmonic 𝓘(ℝ, ℝ) ℝ expVolume univ ℝ 1) = 1 := by
  rw [harmonic_expVolume]
  exact finrank_span_singleton gaussForm_ne_zero

/-- The function `∫_0^x exp (-t²) dt`, a bounded primitive of `exp (-x²)`. -/
noncomputable def gaussPrimitive (x : ℝ) : ℝ := ∫ t in 0..x, gaussian t

theorem hasDerivAt_gaussPrimitive (x : ℝ) : HasDerivAt gaussPrimitive (gaussian x) x :=
  intervalIntegral.integral_hasDerivAt_right (contDiff_gaussian.continuous.intervalIntegrable _ _)
    (contDiff_gaussian.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_gaussian.continuous.continuousAt

theorem abs_gaussPrimitive_le (x : ℝ) : |gaussPrimitive x| ≤ √Real.pi := by
  have hi : Integrable gaussian := by
    have h := integrable_exp_neg_mul_sq one_pos
    simp only [neg_mul, one_mul] at h
    exact h
  have h1 : ∫ x, gaussian x = √Real.pi := by
    simpa only [gaussian, neg_mul, one_mul, div_one] using integral_gaussian 1
  have h2 (x : ℝ) : 0 ≤ gaussian x := (Real.exp_pos _).le
  rw [gaussPrimitive, intervalIntegral.abs_intervalIntegral_eq, abs_of_nonneg
    (integral_nonneg h2), ← h1]
  exact setIntegral_le_integral hi (.of_forall h2)

/-- **The harmonic form `exp (-x²) dx` is `dv` for a bounded smooth function `v`.** -/
theorem mhasWeakExtDeriv_gaussPrimitive :
    MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ (fun x => const ℝ (gaussPrimitive x)) gaussForm := by
  have h1 : deriv gaussPrimitive = gaussian := funext fun x => (hasDerivAt_gaussPrimitive x).deriv
  have h2 : ContDiff ℝ 1 gaussPrimitive := contDiff_one_iff_deriv.2
    ⟨fun x => (hasDerivAt_gaussPrimitive x).differentiableAt, h1 ▸ contDiff_gaussian.continuous⟩
  refine (mhasWeakExtDeriv_const_comp h2).congr_ae isLocallyHaarOn_expVolume subset_rfl
    (.of_forall fun _ _ => rfl) (ae_expVolume_iff.2 (coeFn_gaussForm.mono fun x hx _ => ?_))
  rw [h1]
  exact hx.symm

/-- **The condition on the primitive cannot be omitted**: the primitive `v` of the harmonic form
`exp (-x²) dx` is bounded, but it is not in `L²` for the measure `exp (x²) dx`. -/
theorem not_memLpForm_gaussPrimitive :
    ¬ MemLpForm 𝓘(ℝ, ℝ) (fun x => const ℝ (gaussPrimitive x)) 2 expVolume := fun h =>
  gaussForm_ne_zero (eq_zero_of_mem_harmonic_of_mhasWeakExtDeriv isLocallyHaarOn_expVolume
    gaussForm_mem_harmonic h mhasWeakExtDeriv_gaussPrimitive)

/-- Not even `v / (1 + |x|)` is in `L²`, by the theorem on such primitives. So in that theorem a
bound `|v| ≤ C (1 + |x|)` is not enough. -/
theorem not_memLpForm_inv_smul_gaussPrimitive : ¬ MemLpForm 𝓘(ℝ, ℝ)
    (fun x => (1 + dist x 0)⁻¹ • const ℝ (gaussPrimitive x)) 2 expVolume := fun h => by
  have h1 : ContDiff ℝ 0 gaussPrimitive := contDiff_zero.2
    (continuous_iff_continuousAt.2 fun x => (hasDerivAt_gaussPrimitive x).continuousAt)
  have h2 : LocMemLpFormOn 𝓘(ℝ, ℝ) (fun x => const ℝ (gaussPrimitive x)) 2 expVolume univ := by
    refine ContMDiffFormOn.locMemLpFormOn_of_isLocallyHaarOn ?_ isLocallyHaarOn_expVolume
      isOpen_univ subset_rfl 2
    exact (contMDiffFormOn_mzeroForm_iff isOpen_univ (by simp)).2 h1.contMDiff.contMDiffOn
  exact gaussForm_ne_zero (eq_zero_of_mem_harmonic_of_dist isLocallyHaarOn_expVolume 0
    gaussForm_mem_harmonic mhasWeakExtDeriv_gaussPrimitive h2 h)

/-! ### The Fredholm criterion in degree 1 -/

/-- **The inequality `‖u‖ ≤ 2 (‖δu‖ + ‖u‖_{[-2, 2]})`** for forms of degree 1 in `L²` for the
measure `exp (x²) dx`. The term with `[-2, 2]` cannot be omitted, as there is a harmonic form. -/
theorem norm_le_expVolume {u : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 expVolume}
    {w : LpForm 𝓘(ℝ, ℝ) ℝ 0 2 expVolume}
    (h : (u, w) ∈ (codiff 𝓘(ℝ, ℝ) ℝ 0 expVolume univ ℝ).graph) : ‖u‖ ≤ 2 * (‖w‖ +
      (eLpNorm (fun x => formNorm (u x)) 2 (expVolume.restrict (closedBall 0 2))).toReal) := by
  obtain ⟨k, v, h1, -, h2, h3⟩ := exists_mem_graph_extDeriv_gaussVolume h
  have h4 := h2 univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at h4
  rw [← h3, norm_def, ← h4, ← h2 _ measurableSet_closedBall, ← norm_def]
  exact norm_le_gaussVolume h1

/-- **The Fredholm criterion in degree 1**, for the measure `exp (x²) dx` on the line: the space of
harmonic forms has finite dimension, and the range of `d` on functions is closed. -/
theorem isClosed_range_expVolume : IsClosed (range (extDeriv 𝓘(ℝ, ℝ) ℝ 0 2 expVolume univ ℝ)) :=
  (finiteDimensional_harmonic_and_isClosed_range (𝕜 := ℝ) isLocallyHaarOn_expVolume
    (isCompact_closedBall (0 : ℝ) 2) (C := 2) fun u v w _ hw => (norm_le_expVolume hw).trans (by
      gcongr
      exact le_add_of_nonneg_left (norm_nonneg v))).2.1

/-! ### The theorem of Kodaira -/

/-- The scalar product with the harmonic form is the integral. -/
theorem inner_gaussForm {f : ℝ → ℝ} (hf : MemLp f 2 expVolume) :
    inner ℝ gaussForm (memLpForm_smul_dt hf).toLp = ∫ x, f x := by
  have h1 : inner ℝ gaussForm (memLpForm_smul_dt hf).toLp = ∫ x, gaussian x * f x ∂expVolume := by
    rw [inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_expVolume_iff.2 coeFn_gaussForm, coeFn_toLp (memLpForm_smul_dt hf)]
      with x h1 h2
    exact (congrArg₂ (formInner ℝ) h1 h2).trans ((formInner_tangentSpace
      (fun x => gaussian x • dt) (fun x => f x • dt) x).trans (formInner_smul_dt _ _))
  rw [h1, expVolume, integral_withDensity_eq_integral_smul continuous_expDensity.measurable]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change Real.exp (x ^ 2) * (Real.exp (-x ^ 2) * f x) = f x
  rw [← mul_assoc, ← Real.exp_add]
  simp

/-- **A form `f dx` in `L²` for the measure `exp (x²) dx` is `dv` with `v` in `L²` if and only if
`∫ f dx = 0`.** -/
theorem exists_mem_graph_extDeriv_iff_integral_eq_zero {f : ℝ → ℝ} (hf : MemLp f 2 expVolume) :
    (∃ v, (v, (memLpForm_smul_dt hf).toLp) ∈ (extDeriv 𝓘(ℝ, ℝ) ℝ 0 2 expVolume univ ℝ).graph) ↔
      ∫ x, f x = 0 := by
  have h1 := mem_closure_range_extDeriv_iff (𝕜 := ℝ) isLocallyHaarOn_expVolume
    (z := (memLpForm_smul_dt hf).toLp)
  have h2 : ((extDeriv 𝓘(ℝ, ℝ) ℝ 0 2 expVolume univ ℝ).toFun.range.topologicalClosure :
      Set (LpForm 𝓘(ℝ, ℝ) ℝ 1 2 expVolume)) = range (extDeriv 𝓘(ℝ, ℝ) ℝ 0 2 expVolume univ ℝ) :=
    isClosed_range_expVolume.closure_eq
  rw [← SetLike.mem_coe, h2] at h1
  have h3 : (∃ v, (v, (memLpForm_smul_dt hf).toLp) ∈
      (extDeriv 𝓘(ℝ, ℝ) ℝ 0 2 expVolume univ ℝ).graph) ↔
        (memLpForm_smul_dt hf).toLp ∈ range (extDeriv 𝓘(ℝ, ℝ) ℝ 0 2 expVolume univ ℝ) :=
    ⟨fun ⟨_, h⟩ => let ⟨y, _, h⟩ := (LinearPMap.mem_graph_iff _).1 h; ⟨y, h⟩,
      fun ⟨y, h⟩ => ⟨y, (LinearPMap.mem_graph_iff _).2 ⟨y, rfl, h⟩⟩⟩
  rw [h3, h1, harmonic_expVolume, Submodule.mem_orthogonal_singleton_iff_inner_right,
    inner_gaussForm hf]
  refine and_iff_right (LinearPMap.mem_ker_iff_mem_graph.2 ?_)
  have h4 := toLp_mem_graph_extDeriv (𝕜 := ℝ) isLocallyHaarOn_expVolume
    (mhasWeakExtDeriv_one_form (memLpForm_smul_dt hf)) (memLpForm_smul_dt hf) .zero
  exact h4

/-- `‖exp (-x²) dx‖² = √π` for the measure `exp (x²) dx`. -/
theorem norm_gaussForm_sq : ‖gaussForm‖ ^ 2 = √Real.pi := by
  rw [← real_inner_self_eq_norm_sq]
  refine (inner_gaussForm memLp_gaussian_expVolume).trans ?_
  simpa only [gaussian, neg_mul, one_mul, div_one] using integral_gaussian 1

/-- **The theorem of Kodaira on the line with the measure `exp (x²) dx`**: for `f` in `L²` the
difference of `f` and `c exp (-x²)`, `c = (∫ f dx) / √π`, is a limit in `L²` of the derivatives of
smooth functions with compact support. -/
theorem exists_seq_tendsto_deriv {f : ℝ → ℝ} (hf : MemLp f 2 expVolume) :
    ∃ φ : ℕ → ℝ → ℝ, (∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k)) ∧
      Tendsto (fun k => eLpNorm (fun x => deriv (φ k) x -
        (f x - (∫ t, f t) / √Real.pi * gaussian x)) 2 expVolume) atTop (𝓝 0) := by
  let z : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 expVolume := (memLpForm_smul_dt hf).toLp
  let c : ℝ := (∫ t, f t) / √Real.pi
  have hz : z ∈ (extDeriv 𝓘(ℝ, ℝ) ℝ 1 2 expVolume univ ℝ).ker :=
    LinearPMap.mem_ker_iff_mem_graph.2 (toLp_mem_graph_extDeriv isLocallyHaarOn_expVolume
      (mhasWeakExtDeriv_one_form (memLpForm_smul_dt hf)) (memLpForm_smul_dt hf) .zero)
  have : FiniteDimensional ℝ (harmonic 𝓘(ℝ, ℝ) ℝ expVolume univ ℝ 1) :=
    .of_finrank_pos (finrank_harmonic_expVolume.symm ▸ one_pos)
  -- the harmonic part
  have h1 : (harmonic 𝓘(ℝ, ℝ) ℝ expVolume univ ℝ 1).starProjection z = c • gaussForm := by
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (Submodule.smul_mem _ _ gaussForm_mem_harmonic) ?_
    rw [harmonic_expVolume, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq, norm_gaussForm_sq,
      div_mul_cancel₀ _ (Real.sqrt_pos.2 Real.pi_pos).ne', sub_eq_zero]
    exact inner_gaussForm hf
  obtain ⟨α, hα, h2⟩ := exists_isTestForm_seq_tendsto_sub_harmonic hasSmallCutoffs_line
    isLocallyHaarOn_expVolume hz
  rw [h1] at h2
  choose φ h3 h4 _ _ h5 using fun k => exists_eq_const_of_isTestForm (hα k)
  refine ⟨φ, fun k => ⟨h3 k, h4 k⟩, h2.congr fun k => ?_⟩
  have h6 : ∀ᵐ x ∂expVolume, mextDeriv 𝓘(ℝ, ℝ) (α k) x - (z - c • gaussForm) x =
      (deriv (φ k) x - (f x - c * gaussian x)) • dt := by
    filter_upwards [coeFn_sub z (c • gaussForm), coeFn_smul c gaussForm,
      ae_expVolume_iff.2 coeFn_gaussForm, coeFn_toLp (memLpForm_smul_dt hf)] with x h7 h8 h9 h10
    refine (congrArg₂ _ (h5 k x) (h7.trans (congrArg₂ _ h10 (h8.trans ((congrArg (c • ·) h9).trans
      (smul_smul _ _ _)))))).trans ?_
    exact (congrArg _ (sub_smul _ _ _).symm).trans (sub_smul _ _ _).symm
  have h7 : AEStronglyMeasurable (fun x => deriv (φ k) x - (f x - c * gaussian x)) expVolume :=
    ((h3 k).continuous_deriv (by simp)).aestronglyMeasurable.sub (hf.aestronglyMeasurable.sub
      (contDiff_gaussian.continuous.aestronglyMeasurable.const_mul c))
  exact (eLpNorm_congr_ae (h6.mono fun x hx => formNorm_of_eq_smul_dt
    (ω := fun x => mextDeriv 𝓘(ℝ, ℝ) (α k) x - (z - c • gaussForm) x) hx)).trans (eLpNorm_norm _ h7)

/-! ### The theorem of Kodaira on an interval -/

section interval

open BallExample

local notation "J" => Metric.ball (0 : ℝ) ((1 : NNReal) : ℝ)

/-- **The form `dx` on the interval `(-1, 1)` is closed and weakly coclosed**, but there is no
harmonic form except zero. -/
theorem dt_mem_closedCoclosed_interval
    (h : MemLpForm 𝓘(ℝ, ℝ) (fun _ : ℝ => dt) 2 (ballVolume (0 : ℝ) 1)) :
    h.toLp ∈ closedCoclosed 𝓘(ℝ, ℝ) ℝ 0 (ballVolume (0 : ℝ) 1) J ℝ ∧
      harmonic 𝓘(ℝ, ℝ) ℝ (ballVolume (0 : ℝ) 1) J ℝ 1 = ⊥ := by
  have hμ := isLocallyHaarOn_ballVolume (0 : ℝ) 1
  obtain ⟨h1, h2, -⟩ := dt_notMem_harmonic h
  have h3 : ∀ᵐ x ∂ballVolume (0 : ℝ) 1, x ∈ J → dt = h.toLp x :=
    (coeFn_toLp h).mono fun x hx _ => hx.symm
  -- on `J` the two measures agree
  have h4 : MHasWeakCodiff 𝓘(ℝ, ℝ) J (ballVolume (0 : ℝ) 1) (fun _ : ℝ => dt) fun _ => 0 :=
    mhasWeakCodiff_restrict_iff.2 h2
  exact ⟨(mem_closedCoclosed_iff hμ).2 ⟨h1.congr_ae hμ subset_rfl h3 (.of_forall fun _ _ => rfl),
    h4.congr_ae h3 (.of_forall fun _ _ => rfl)⟩,
      eq_bot_iff.2 fun u hu => eq_zero_of_harmonic one_pos hu.1 hu.2⟩

/-- **The form `dx` on the interval `(-1, 1)` is not a limit in `L²` of forms `dα`**, where `α` is
smooth with compact support in the interval, although it is closed and orthogonal to all harmonic
forms. So the theorem of Kodaira is false with `LpForm.harmonic`, which is zero here, in the place
of the closed and weakly coclosed forms. -/
theorem not_tendsto_dt_interval
    (h : MemLpForm 𝓘(ℝ, ℝ) (fun _ : ℝ => dt) 2 (ballVolume (0 : ℝ) 1)) :
    ¬ ∃ α : ℕ → ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 0]→L[ℝ] ℝ,
      (∀ k, IsTestForm 𝓘(ℝ, ℝ) J (α k)) ∧ Tendsto (fun k => eLpNorm (fun x =>
        formNorm (mextDeriv 𝓘(ℝ, ℝ) (α k) x - h.toLp x)) 2 (ballVolume (0 : ℝ) 1)) atTop (𝓝 0) := by
  intro h1
  have hμ := isLocallyHaarOn_ballVolume (0 : ℝ) 1
  have h3 := (mem_closure_range_extDerivMin_iff (𝕜 := ℝ) hμ).2 h1
  -- `dx` is orthogonal to itself
  have h4 : h.toLp = 0 := inner_self_eq_zero.1 (Submodule.isOrtho_iff_inner_eq.1
    (isOrtho_closedCoclosed_range_extDerivMin (𝕜 := ℝ) hμ) _ (dt_mem_closedCoclosed_interval h).1
      _ h3)
  exact (dt_notMem_harmonic h).2.2 (h4 ▸ Submodule.zero_mem _)

/-- A form `g dx` in `L²` of the interval that is closed and weakly coclosed is `c dx`. -/
private theorem exists_ae_eq_smul_dt_of_mem_closedCoclosed {h : LpForm 𝓘(ℝ, ℝ) ℝ 1 2
    (ballVolume (0 : ℝ) 1)} (hh : h ∈ closedCoclosed 𝓘(ℝ, ℝ) ℝ 0 (ballVolume (0 : ℝ) 1) J ℝ) :
    ∃ c : ℝ, ∀ᵐ x ∂ballVolume (0 : ℝ) 1, h x = c • dt := by
  have hμ := isLocallyHaarOn_ballVolume (0 : ℝ) 1
  have h0 : const ℝ 0 = 0 := ContinuousAlternatingMap.ext fun _ => rfl
  let g : ℝ → ℝ := fun x => (h x : ℝ [⋀^Fin 1]→L[ℝ] ℝ) fun _ => 1
  have h1 : MHasWeakCodiff 𝓘(ℝ, ℝ) J volume (fun x => g x • dt) fun _ => const ℝ 0 :=
    (mhasWeakCodiff_restrict_iff.1 ((mem_closedCoclosed_iff hμ).1 hh).2).congr_ae
      (.of_forall fun x _ => eq_smul_dt (h x)) (.of_forall fun _ _ => h0.symm)
  have h2 : MHasWeakExtDeriv 𝓘(ℝ, ℝ) J (fun x => const ℝ (g x)) fun _ => 0 :=
    (mhasWeakCodiff_smul_dt_iff.1 h1).congr (fun _ _ => rfl) fun x _ =>
      (congrArg (· • dt) neg_zero).trans (zero_smul ℝ dt)
  obtain ⟨c, hc⟩ := h2.exists_ae_eq_const (isLocallyHaarOn_univ_of_isAddHaar volume)
    (subset_univ _) (convex_ball 0 _).isPreconnected
  refine ⟨c, (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (hc.mono fun x hx hxJ => ?_)⟩
  exact (eq_smul_dt (h x)).trans (congrArg (· • dt) (const_injective (hx hxJ)))

/-- **The theorem of Kodaira on the interval `(-1, 1)`**: for `f` in `L²` the difference of `f` and
its mean value `c = (∫ f dx) / 2` is a limit in `L²` of the derivatives of smooth functions with
compact support in the interval. The form `c dx` is the part of `f dx` in `closedCoclosed`; it is
not zero for `f = 1`, while the harmonic part of every form is zero here. -/
theorem exists_seq_tendsto_deriv_interval {f : ℝ → ℝ} (hf : MemLp f 2 (ballVolume (0 : ℝ) 1)) :
    ∃ φ : ℕ → ℝ → ℝ, (∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k) ∧ tsupport (φ k) ⊆ J) ∧
      Tendsto (fun k => eLpNorm (fun x => deriv (φ k) x - (f x - (∫ t in J, f t) / 2)) 2
        (ballVolume (0 : ℝ) 1)) atTop (𝓝 0) := by
  have hμ := isLocallyHaarOn_ballVolume (0 : ℝ) 1
  have : IsFiniteMeasure (ballVolume (0 : ℝ) 1) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hdt : MemLpForm 𝓘(ℝ, ℝ) (fun _ : ℝ => dt) 2 (ballVolume (0 : ℝ) 1) :=
    memLpForm_iff_memLp.2 (memLp_const _)
  let z : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 (ballVolume (0 : ℝ) 1) := (memLpForm_smul_dt hf).toLp
  -- `z` is closed, since there are no forms of degree 2
  have hz : z ∈ (extDeriv 𝓘(ℝ, ℝ) ℝ 1 2 (ballVolume (0 : ℝ) 1) J ℝ).ker :=
    LinearPMap.mem_ker_iff_mem_graph.2 (toLp_mem_graph_extDeriv hμ
      (.of_finrank_le ((memLpForm_smul_dt hf).locMemLpFormOn J) one_le_two hμ (by simp))
        (memLpForm_smul_dt hf) .zero)
  obtain ⟨h, hh, α, hα, h1⟩ := exists_mem_closedCoclosed_isTestForm_seq hμ hz
  obtain ⟨c, hc⟩ := exists_ae_eq_smul_dt_of_mem_closedCoclosed hh
  -- the constant is the mean value, since `dx` is orthogonal to the forms `dα`
  have h2 : inner ℝ hdt.toLp (z - h) = 0 := Submodule.isOrtho_iff_inner_eq.1
    (isOrtho_closedCoclosed_range_extDerivMin (𝕜 := ℝ) hμ) _ (dt_mem_closedCoclosed_interval hdt).1
      _ ((mem_closure_range_extDerivMin_iff (𝕜 := ℝ) hμ).2 ⟨α, hα, h1⟩)
  have h3 : ∀ᵐ x ∂ballVolume (0 : ℝ) 1, (z - h) x = (f x - c) • dt := by
    filter_upwards [coeFn_sub z h, coeFn_toLp (memLpForm_smul_dt hf), hc] with x h4 h5 h6
    exact (h4.trans (congrArg₂ _ h5 h6)).trans (sub_smul _ _ _).symm
  have h4 : inner ℝ hdt.toLp (z - h) = ∫ x in J, (f x - c) := by
    rw [inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toLp hdt, h3] with x h5 h6
    exact (congrArg₂ (formInner ℝ) (h5.trans (one_smul ℝ dt).symm) h6).trans
      ((formInner_tangentSpace (fun _ => (1 : ℝ) • dt) (fun x => (f x - c) • dt) x).trans
        ((formInner_smul_dt _ _).trans (one_mul _)))
  have h5 : c = (∫ t in J, f t) / 2 := by
    have h6 : volume.real J = 2 := by
      rw [Real.volume_real_ball (by simp)]
      simp
    rw [h2, integral_sub (hf.integrable one_le_two) (integrable_const c), setIntegral_const, h6,
      smul_eq_mul] at h4
    linarith
  subst h5
  choose φ h6 h7 h8 _ h9 using fun k => exists_eq_const_of_isTestForm (hα k)
  refine ⟨φ, fun k => ⟨h6 k, h7 k, h8 k⟩, h1.congr fun k => ?_⟩
  have h10 : ∀ᵐ x ∂ballVolume (0 : ℝ) 1, mextDeriv 𝓘(ℝ, ℝ) (α k) x - (z - h) x =
      (deriv (φ k) x - (f x - (∫ t in J, f t) / 2)) • dt := h3.mono fun x hx =>
    (congrArg₂ _ (h9 k x) hx).trans (sub_smul _ _ _).symm
  have h11 : AEStronglyMeasurable (fun x => deriv (φ k) x - (f x - (∫ t in J, f t) / 2))
      (ballVolume (0 : ℝ) 1) := ((h6 k).continuous_deriv (by simp)).aestronglyMeasurable.sub
    (hf.aestronglyMeasurable.sub aestronglyMeasurable_const)
  exact (eLpNorm_congr_ae (h10.mono fun x hx => formNorm_of_eq_smul_dt
    (ω := fun x => mextDeriv 𝓘(ℝ, ℝ) (α k) x - (z - h) x) hx)).trans (eLpNorm_norm _ h11)

/-- The forms in `closedCoclosed` on the interval are smooth, by the general theorem. -/
example {h : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 (ballVolume (0 : ℝ) 1)}
    (hh : h ∈ closedCoclosed 𝓘(ℝ, ℝ) ℝ 0 (ballVolume (0 : ℝ) 1) J ℝ) :
    ∃ s : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] ℝ, ContMDiffFormOn 𝓘(ℝ, ℝ) ∞ s J ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ J → h x = s x := by
  obtain ⟨s, h1, h2, -⟩ := exists_contMDiffFormOn_of_mem_closedCoclosed (𝕜 := ℝ)
    (isContDiffMetric_euclidean (by simp)) Metric.isOpen_ball
      (by rw [riemannianVolume_eq_volume]) hh
  exact ⟨s, h1, by rwa [riemannianVolume_eq_volume] at h2⟩

end interval

/-! ### Harmonic functions on a Euclidean space -/

section liouville

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

/-- **A function `v` on a Euclidean space with `δ(dv) = 0`, `dv` in `L²` and `v / (1 + |x|)` in `L²`
is constant.** The function `v` need not be in `L²`. In dimension at least 2 the constant is zero,
see `ae_eq_zero_of_memLp_inv_smul`. -/
theorem exists_ae_eq_const_of_memLp_inv_smul {v : V → F} {v' : V → V →L[ℝ] F}
    (hd : MHasWeakFDeriv 𝓘(ℝ, V) univ v v')
    (hδ : MHasWeakCodiff 𝓘(ℝ, V) univ volume (moneForm 𝓘(ℝ, V) v') fun _ => 0)
    (hv' : MemLpForm 𝓘(ℝ, V) (moneForm 𝓘(ℝ, V) v') 2 volume)
    (hv : MemLp (fun x => (1 + ‖x‖)⁻¹ • v x) 2 volume) : ∃ c, ∀ᵐ x, v x = c := by
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure V)
  have := FiniteDimensional.proper_real V
  have h1 := memLpForm_mzeroForm_iff (I := 𝓘(ℝ, V)).2 hv
  have h2 : LocMemLpFormOn 𝓘(ℝ, V) (mzeroForm 𝓘(ℝ, V) v) 2 volume univ :=
    ((h1.locMemLpFormOn univ).smul (χ := fun x => 1 + ‖x‖) (by fun_prop)).congr_ae
      (.of_forall fun x _ => by
        have h3 : 1 + ‖x‖ ≠ 0 := by positivity
        exact (smul_inv_smul₀ h3 (mzeroForm 𝓘(ℝ, V) v x)))
  have h3 := MHasWeakExtDeriv.ae_eq_zero_of_memLpForm_inv_smul (C := 1) (ρ := fun x : V => dist x 0)
    hμ (LipschitzWith.dist_left (0 : V)).locallyLipschitz.locallyLipschitzOn.mlocallyLipschitzOn
    (.of_forall fun x => norm_mvfderiv_dist_le 0 x) (fun R => isCompact_closedBall 0 R) hd hδ hv' h2
      (by
        simp only [dist_zero_right, abs_norm]
        exact h1)
  obtain ⟨c, h4⟩ := (MHasWeakExtDeriv.congr_ae hd hμ subset_rfl (.of_forall fun _ _ => rfl)
    (h3.mono fun x hx _ => hx)).exists_ae_eq_const hμ subset_rfl isPreconnected_univ
  exact ⟨c, h4.mono fun x hx =>
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ V F (Fin 0)).injective (hx trivial)⟩

/-- The function `(1 + |x|)⁻²` is not integrable on a Euclidean space of dimension at least 2. -/
private theorem not_integrable_inv_one_add_norm_sq (hd : 2 ≤ finrank ℝ V) :
    ¬ Integrable (fun x : V => (1 + ‖x‖)⁻¹ ^ 2) volume := by
  intro h2
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by lia)
  -- polar coordinates
  have h3 : IntegrableOn (fun r : ℝ => r ^ (finrank ℝ V - 1) • (1 + r)⁻¹ ^ 2) (Ioi 0) :=
    (integrable_fun_norm_addHaar (volume : Measure V) (f := fun r => (1 + r)⁻¹ ^ 2)).1 h2
  refine not_integrableOn_Ioi_inv (a := 1) (Integrable.mono'
    ((h3.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul 4) measurable_inv.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)))
  have hr' : (1 : ℝ) < r := hr
  have h0 : (0 : ℝ) < r := one_pos.trans hr'
  have h5 : r ≤ r ^ (finrank ℝ V - 1) := le_self_pow₀ hr'.le (by lia)
  rw [Real.norm_of_nonneg (inv_nonneg.2 h0.le), smul_eq_mul]
  calc r⁻¹ ≤ 4 * (r * (1 + r)⁻¹ ^ 2) := by
        rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, ← mul_div_assoc,
          div_le_div_iff₀ h0 (by positivity)]
        nlinarith
    _ ≤ _ := by gcongr

omit [CompleteSpace F] in
/-- In dimension at least 2 the function `c / (1 + |x|)` is in `L²` only for `c = 0`. -/
theorem eq_zero_of_memLp_inv_smul (hd : 2 ≤ finrank ℝ V) {c : F}
    (h : MemLp (fun x : V => (1 + ‖x‖)⁻¹ • c) 2 volume) : c = 0 := by
  by_contra hc
  have h1 := h.integrable_norm_pow (p := 2) (by simp)
  refine not_integrable_inv_one_add_norm_sq hd ((h1.const_mul ((‖c‖ ^ 2)⁻¹)).congr
    (.of_forall fun x => ?_))
  have h3 : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
  beta_reduce
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  field_simp

/-- **The theorem of Liouville in dimension at least 2**: a function `v` with `δ(dv) = 0`, `dv` in
`L²` and `v / (1 + |x|)` in `L²` is zero. -/
theorem ae_eq_zero_of_memLp_inv_smul (hd : 2 ≤ finrank ℝ V) {v : V → F} {v' : V → V →L[ℝ] F}
    (hv' : MHasWeakFDeriv 𝓘(ℝ, V) univ v v')
    (hδ : MHasWeakCodiff 𝓘(ℝ, V) univ volume (moneForm 𝓘(ℝ, V) v') fun _ => 0)
    (hL : MemLpForm 𝓘(ℝ, V) (moneForm 𝓘(ℝ, V) v') 2 volume)
    (hv : MemLp (fun x => (1 + ‖x‖)⁻¹ • v x) 2 volume) : v =ᵐ[volume] 0 := by
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_memLp_inv_smul hv' hδ hL hv
  have h1 : c = 0 := eq_zero_of_memLp_inv_smul hd (hv.ae_eq (hc.mono fun x hx => by
    beta_reduce
    rw [hx]))
  exact hc.mono fun x hx => hx.trans h1

end liouville

/-- The function `1` on the line satisfies all hypotheses, and it is not in `L²`. -/
example : MemLp (fun x : ℝ => (1 + ‖x‖)⁻¹ • (1 : ℝ)) 2 volume ∧
    ¬ MemLp (fun _ : ℝ => (1 : ℝ)) 2 volume := by
  constructor
  · refine (memLp_two_iff_integrable_sq (by fun_prop (disch := intros; positivity))).2 ?_
    refine (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)).congr
      (.of_forall fun x => ?_)
    simp
  · simp [memLp_const_iff]

/-! ### Translations of a Euclidean space -/

section translation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The translations `(t, x) ↦ x + t a`. -/
def translation (a : V) (p : ℝ × V) : V := p.2 + p.1 • a

theorem contMDiff_translation (a : V) {k : WithTop ℕ∞} :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) k (translation a) :=
  contMDiff_snd.add (contMDiff_fst.smul contMDiff_const)

theorem mfderiv_translation (a x : V) (t : ℝ) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y => translation a (t, y)) x = ContinuousLinearMap.id ℝ V :=
  ((hasFDerivAt_id x).add_const (t • a)).hasMFDerivAt.mfderiv

theorem mfderiv_translation_time (a x : V) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun s : ℝ => translation a (s, x)) t (1 : ℝ) : V) = a := by
  have h : HasFDerivAt (fun s : ℝ => x + s • a) ((1 : ℝ →L[ℝ] ℝ).smulRight a) t :=
    ((hasFDerivAt_id t).smul_const a).const_add x
  exact (congrArg (fun L : ℝ →L[ℝ] V => L 1) h.hasMFDerivAt.mfderiv).trans (one_smul ℝ a)

theorem mpullbackForm_translation {n : ℕ} (u : V → V [⋀^Fin n]→L[ℝ] F) (a x : V) (t : ℝ) :
    mpullbackForm 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y => translation a (t, y)) u x = u (x + t • a) :=
  ContinuousAlternatingMap.ext fun v => congrArg (u (x + t • a)) (funext fun i =>
    congrArg (fun L : V →L[ℝ] V => L (v i)) (mfderiv_translation a x t))

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- A finite measure on `V ≠ 0` that is invariant under translations is zero. -/
private theorem eq_zero_of_map_add_eq [Nontrivial V] (ν : Measure V) [IsFiniteMeasure ν]
    (h : ∀ a : V, ν.map (· + a) = ν) : ν = 0 := by
  by_contra h0
  have : NeZero ν := ⟨h0⟩
  have : ν.IsAddRightInvariant := ⟨h⟩
  have : ν.IsAddLeftInvariant := ⟨fun a => by simpa [add_comm] using h a⟩
  have : ν.IsOpenPosMeasure := isOpenPosMeasure_of_addLeftInvariant_of_regular
  have : NoncompactSpace V := NormedSpace.noncompactSpace ℝ V
  exact (measure_ne_top ν univ) (measure_univ_of_isAddLeftInvariant ν)

/-- **A Euclidean space `V ≠ 0` has no harmonic form in `L²` except zero**, in every degree. By the
theorem on flows of isometries a harmonic form `h` is invariant under translations. So `|h|² dx` is
a finite measure that is invariant under translations. -/
theorem harmonic_euclidean [Nontrivial V] [CompleteSpace F] (n : ℕ) :
    harmonic 𝓘(ℝ, V) F (volume : Measure V) univ ℝ n = ⊥ := by
  refine eq_bot_iff.2 fun h hh => (Submodule.mem_bot ℝ).2 ?_
  have h1 (a : V) : ∀ᵐ x, (h (x + a) : V [⋀^Fin n]→L[ℝ] F) = h x := by
    filter_upwards [mpullbackForm_flow_ae_eq_of_mem_harmonic (Φ := translation a) (c := ‖a‖₊)
      (isLocallyHaarOn_univ_of_isAddHaar volume) (contMDiff_translation a)
      (fun x => by simp [translation]) (fun t x v => by rw [mfderiv_translation]; rfl)
      (fun t => (measurePreserving_add_right volume (t • a)).map_eq.le)
      (fun t x => by rw [mfderiv_translation_time]; exact norm_tangentSpace_vectorSpace.le) hh 1]
      with x hx
    have h3 := (mpullbackForm_translation (fun x => (h x : V [⋀^Fin n]→L[ℝ] F)) a x 1).symm.trans hx
    rwa [one_smul] at h3
  -- the measure `|h|² dx`
  let g : V → ℝ≥0∞ := fun x => ‖formNorm (V := V) (h x)‖ₑ ^ 2
  have key (x : V) : formNorm (V := V) (h x) = formNorm (V := TangentSpace 𝓘(ℝ, V) x) (h x) :=
    (FormFibre.norm_eq_formNorm ((FormFibre.equivL V F n).symm (h x))).symm.trans
      (formNorm_tangentSpace (fun x => h x) x).symm
  have hL : MemLp (fun x => formNorm (V := V) (h x)) 2 volume :=
    (funext key : (fun x => formNorm (V := V) (h x)) = _) ▸ h.memLpForm.memLp_formNorm
  have hg : AEMeasurable g := hL.aestronglyMeasurable.eNorm.pow_const 2
  have hfin : ∫⁻ x, g x ≠ ⊤ := by
    have h4 := hL.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) hL.aestronglyMeasurable] at h4
    have h5 := (ENNReal.rpow_lt_top_iff_of_pos (y := 1 / (2 : ℝ≥0∞).toReal) (by simp)).1 h4
    simpa [g] using h5.ne
  have : IsFiniteMeasure (volume.withDensity g) := isFiniteMeasure_withDensity hfin
  have h5 : volume.withDensity g = 0 := eq_zero_of_map_add_eq _ fun a => by
    ext s hs
    rw [Measure.map_apply (measurable_add_const a) hs, withDensity_apply _ hs,
      withDensity_apply _ (measurable_add_const a hs),
      ← (measurePreserving_add_right (volume : Measure V) a).setLIntegral_comp_preimage_emb
        (Homeomorph.addRight a).measurableEmbedding g s]
    refine lintegral_congr_ae (ae_restrict_of_ae ((h1 a).mono fun x hx => ?_))
    exact congrArg (fun w : V [⋀^Fin n]→L[ℝ] F => ‖formNorm (V := V) w‖ₑ ^ 2) hx.symm
  refine LpForm.ext ?_
  filter_upwards [(withDensity_eq_zero_iff hg).1 h5,
    coeFn_zero (I := 𝓘(ℝ, V)) (F := F) (n := n) (p := 2) (μ := volume)] with x hx h0
  have h8 : formNorm (V := V) (h x) = 0 := by simpa [g] using hx
  exact (formNorm_eq_zero_iff.1 h8).trans h0.symm

end translation

/-- **The hypothesis on the measure in the theorem on flows cannot be omitted.** On the line with
the measure `exp (x²) dx` the translations are isometries with velocity `1`, and the form
`exp (-x²) dx` is harmonic, but it is not invariant. -/
theorem not_mpullbackForm_translation_gaussForm :
    gaussForm ∈ harmonic 𝓘(ℝ, ℝ) ℝ expVolume univ ℝ 1 ∧
    (∀ (t x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x),
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y => translation (1 : ℝ) (t, y)) x v‖ = ‖v‖) ∧
    ¬ ∀ᵐ x ∂expVolume,
      mpullbackForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x => translation (1 : ℝ) (1, x)) gaussForm x =
        gaussForm x := by
  refine ⟨gaussForm_mem_harmonic, fun t x v => by rw [mfderiv_translation]; rfl, fun h => ?_⟩
  let γ : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ := fun x => gaussForm x
  have h1 : ∀ᵐ x : ℝ, γ x = gaussian x • dt := coeFn_gaussForm
  have h2 : ∀ᵐ x : ℝ, γ (x + 1) = gaussian (x + 1) • dt :=
    (measurePreserving_add_right (volume : Measure ℝ) 1).quasiMeasurePreserving.ae
      (p := fun y => γ y = gaussian y • dt) h1
  have h3 : (fun x : ℝ => gaussian (x + 1)) =ᵐ[volume] gaussian := by
    filter_upwards [ae_expVolume_iff.1 h, h1, h2] with x h4 h5 h6
    have h7 : γ (x + 1) = γ x := by
      have h8 := (mpullbackForm_translation γ 1 x 1).symm.trans h4
      rwa [one_smul] at h8
    have h9 : (gaussian (x + 1) - gaussian x) • dt = 0 := by
      rw [sub_smul, ← h6, ← h5, h7, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h9).resolve_right dt_ne_zero)
  have hc : Continuous gaussian := contDiff_gaussian.continuous
  have h4 := congrFun (((hc.comp (continuous_add_const 1)).ae_eq_iff_eq volume hc).1 h3) 0
  have h5 : Real.exp (-(0 + 1) ^ 2) = Real.exp (-0 ^ 2) := h4
  rw [Real.exp_eq_exp] at h5
  norm_num at h5

/-! ### Rotations of the circle -/

/-- The rotations `(t, z) ↦ exp (i t) z` of the circle. -/
noncomputable def rotation (p : ℝ × Circle) : Circle := Circle.exp p.1 * p.2

theorem contMDiff_rotation : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ rotation :=
  (contMDiff_circleExp.comp contMDiff_fst).mul contMDiff_snd

/-- The derivative of the inclusion of the circle in the plane. -/
private noncomputable def coeDeriv (z : Circle) : TangentSpace (𝓡 1) z →L[ℝ] ℂ :=
  mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z

private theorem hasMFDerivAt_coe (z : Circle) :
    HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z (coeDeriv z) :=
  ((contMDiff_coe_circle z).mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt

private theorem norm_coeDeriv (z : Circle) (v : TangentSpace (𝓡 1) z) : ‖coeDeriv z v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  rfl

theorem norm_mfderiv_rotation (t : ℝ) (z : Circle) (v : TangentSpace (𝓡 1) z) :
    ‖mfderiv (𝓡 1) (𝓡 1) (fun z => rotation (t, z)) z v‖ = ‖v‖ := by
  have h1 : MDifferentiableAt (𝓡 1) (𝓡 1) (fun z => rotation (t, z)) z :=
    (contMDiff_rotation.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) z
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (Circle.exp t : ℂ)
  -- two expressions for the derivative of `z ↦ exp (i t) z` as a map from the circle to the plane
  have h2 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z => ((rotation (t, z) : Circle) : ℂ)) z
      (coeDeriv (rotation (t, z)) ∘L mfderiv (𝓡 1) (𝓡 1) (fun z => rotation (t, z)) z) :=
    (hasMFDerivAt_coe (rotation (t, z))).comp z h1.hasMFDerivAt
  have h3 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z => ((rotation (t, z) : Circle) : ℂ)) z
      (L ∘L coeDeriv z) :=
    ((L.hasFDerivAt (x := (z : ℂ))).hasMFDerivAt.comp z (hasMFDerivAt_coe z)).congr_of_eventuallyEq
      (.of_forall fun z => Circle.coe_mul _ _)
  have h4 : coeDeriv (rotation (t, z)) (mfderiv (𝓡 1) (𝓡 1) (fun z => rotation (t, z)) z v) =
      (Circle.exp t : ℂ) * coeDeriv z v := DFunLike.congr_fun (hasMFDerivAt_unique h2 h3) v
  rw [← norm_coeDeriv, h4, norm_mul, Circle.norm_coe, one_mul, norm_coeDeriv]

theorem norm_mfderiv_rotation_time (t : ℝ) (z : Circle) :
    ‖(mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s => rotation (s, z)) t (1 : ℝ) :
      TangentSpace (𝓡 1) (rotation (t, z)))‖ = 1 := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s => rotation (s, z)) t :=
    (contMDiff_rotation.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) t
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s => ((rotation (s, z) : Circle) : ℂ)) t
      (coeDeriv (rotation (t, z)) ∘L mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s => rotation (s, z)) t) :=
    (hasMFDerivAt_coe (rotation (t, z))).comp t h1.hasMFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => ((rotation (s, z) : Circle) : ℂ))
      (Complex.exp (t * Complex.I) * (1 * Complex.I) * z) t :=
    ((((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp).mul_const (z : ℂ)
      ).congr_of_eventuallyEq (.of_forall fun s => by simp [rotation, Circle.coe_exp])
  have h4 : coeDeriv (rotation (t, z)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s => rotation (s, z)) t
      (1 : ℝ)) = (1 : ℝ) • (Complex.exp (t * Complex.I) * (1 * Complex.I) * z) :=
    congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) (hasMFDerivAt_unique h2 h3.hasFDerivAt.hasMFDerivAt)
  rw [← norm_coeDeriv, h4]
  simp [Complex.norm_exp_ofReal_mul_I]

/-- **The rotations act trivially on the harmonic forms of degree 1 of the circle**, a space of
dimension 1. The rotations are a flow of isometries with a bounded velocity. -/
theorem mpullbackForm_rotation_of_mem_harmonic
    {h : LpForm (𝓡 1) ℝ 1 2 (riemannianVolume (𝓡 1) Circle)}
    (hh : h ∈ harmonic (𝓡 1) ℝ (riemannianVolume (𝓡 1) Circle) univ ℝ 1) (t : ℝ) :
    ∀ᵐ z ∂(riemannianVolume (𝓡 1) Circle),
      mpullbackForm (𝓡 1) (𝓡 1) (fun z => rotation (t, z)) h z = h z :=
  mpullbackForm_flow_ae_eq_of_mem_harmonic (Φ := rotation) (c := 1)
    isLocallyHaarOn_riemannianVolume (contMDiff_rotation.of_le (by simp))
    (fun z => by simp [rotation]) norm_mfderiv_rotation (fun s =>
      (map_riemannianVolume (Diffeomorph.smul (𝓡 1) (𝓡 1) ∞ (Circle.exp s))
        (norm_mfderiv_rotation s)).le) (fun s z => (norm_mfderiv_rotation_time s z).le) hh t

/-- There are such forms which are not zero. -/
example : harmonic (𝓡 1) ℝ (riemannianVolume (𝓡 1) Circle) univ ℝ 1 ≠ ⊥ := fun h => by
  have h1 := finrank_harmonic_circle_one
  rw [h, finrank_bot] at h1
  exact zero_ne_one h1

end HodgeExamples
