/-
Context (true and complete): formal proofs of lemmas in pure mathematics (Hodge theory of
square-integrable harmonic forms on hyperkaehler manifolds: monopole moduli spaces, moduli spaces of
Higgs bundles).  Nothing here concerns cryptography, code-breaking or security.

Papers: study/note-sen (Lemma 2.1, Lemma 5.13, Section 6), study/note-hausel-all (Section 21.5),
study/note-hausel-even (Section 10.1).

Model of differential forms.  Mathlib has no forms on Riemannian manifolds, no weak differential of such
forms, no `L²` theory for them.  `FormCalculus` lists the properties of the weak differential which the
proofs use.  A form is a function `X → F` with values in a hermitian space `F` (the fibre `Λ T*X` in an
orthonormal frame; coefficients in a flat unitary line bundle are allowed), modulo changes on null sets.
All degrees are taken together; the degree is added where it is needed.
  * `IsD U e θ`   `e` and `θ` are locally integrable on the open set `U`, and the weak differential of `e`
                  on `U` is `θ`
  * `lip`         the locally Lipschitz functions
  * `wdg χ x`     the map `v ↦ dχ(x) ∧ v` of the fibre (`dχ(x) = 0` by convention at the points where `χ`
                  is not differentiable; there are almost none, by Rademacher's theorem)
  * `slope χ x`   the length `|dχ(x)|`
-/
import Mathlib

set_option linter.unusedSectionVars false

namespace LeanCore

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The properties of the weak differential of forms which are used.  All of them are standard facts for
forms with locally integrable coefficients on a smooth manifold. -/
structure FormCalculus (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] where
  IsD : Set X → (X → F) → (X → F) → Prop
  lip : Set (X → ℝ)
  wdg : (X → ℝ) → X → F →ₗ[𝕜] F
  slope : (X → ℝ) → X → ℝ
  /-- restriction to a smaller open set -/
  mono : ∀ {U V e θ}, IsD U e θ → IsOpen V → V ⊆ U → IsD V e θ
  /-- a change on a null set does not matter -/
  congr : ∀ {U e e' θ θ'}, IsD U e θ → (∀ᵐ x ∂μ, x ∈ U → e x = e' x) →
    (∀ᵐ x ∂μ, x ∈ U → θ x = θ' x) → IsD U e' θ'
  /-- the weak differential is a local notion -/
  glue : ∀ {U e θ}, IsOpen U → (∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ IsD V e θ) → IsD U e θ
  zero : ∀ {U}, IsOpen U → IsD U 0 0
  add : ∀ {U e e' θ θ'}, IsD U e θ → IsD U e' θ' → IsD U (e + e') (θ + θ')
  smul : ∀ {U e θ} (c : 𝕜), IsD U e θ → IsD U (c • e) (c • θ)
  /-- `d d = 0` -/
  dd : ∀ {U e θ}, IsD U e θ → IsD U θ 0
  /-- the product rule `d(χ e) = dχ ∧ e + χ de` -/
  leibniz : ∀ {U e θ χ}, χ ∈ lip → IsD U e θ →
    IsD U (fun x => (χ x : 𝕜) • e x) (fun x => wdg χ x (e x) + (χ x : 𝕜) • θ x)
  /-- `|dχ ∧ v| ≤ |dχ| |v|` -/
  wdg_le : ∀ {χ}, χ ∈ lip → ∀ x v, ‖wdg χ x v‖ ≤ slope χ x * ‖v‖
  /-- `dχ = 0` at a local extremum -/
  wdg_extr : ∀ {χ}, χ ∈ lip → ∀ x, IsLocalExtr χ x → wdg χ x = 0
  wdg_meas : ∀ {χ}, χ ∈ lip → ∀ {S : Set X} {f : X → F}, AEStronglyMeasurable f (μ.restrict S) →
    AEStronglyMeasurable (fun x => wdg χ x (f x)) (μ.restrict S)
  lip_cont : ∀ {χ}, χ ∈ lip → Continuous χ
  /-- `1 - χ` is locally Lipschitz and `|d(1 - χ)| = |dχ|` -/
  lip_compl : ∀ {χ}, χ ∈ lip → (fun x => 1 - χ x) ∈ lip
  slope_compl : ∀ {χ}, χ ∈ lip → ∀ x, slope (fun x => 1 - χ x) x = slope χ x

/-- the `L²` norm of `f` over `S` -/
noncomputable def N2 (μ : Measure X) (S : Set X) (f : X → F) : ℝ≥0∞ := eLpNorm f 2 (μ.restrict S)

section N2

variable {μ : Measure X}

theorem N2_mono {S T : Set X} (h : S ⊆ T) (f : X → F) : N2 μ S f ≤ N2 μ T f :=
  eLpNorm_mono_measure f (Measure.restrict_mono h le_rfl)

theorem N2_add_le (S : Set X) (f g : X → F) : N2 μ S (f + g) ≤ N2 μ S f + N2 μ S g :=
  eLpNorm_add_le (by norm_num)

theorem N2_smul (S : Set X) (c : 𝕜) (f : X → F) : N2 μ S (c • f) = ‖c‖ₑ * N2 μ S f :=
  eLpNorm_const_smul c f 2 _

theorem N2_neg (S : Set X) (f : X → F) : N2 μ S (-f) = N2 μ S f := eLpNorm_neg f 2 _

theorem N2_zero (S : Set X) : N2 μ S (0 : X → F) = 0 := eLpNorm_zero

theorem N2_sub_le (S : Set X) (f g : X → F) : N2 μ S (f - g) ≤ N2 μ S f + N2 μ S g :=
  eLpNorm_sub_le (by norm_num)

theorem N2_congr {S : Set X} {f g : X → F} (h : ∀ᵐ x ∂μ.restrict S, f x = g x) :
    N2 μ S f = N2 μ S g := eLpNorm_congr_ae h

/-- a pointwise bound gives a bound of the `L²` norms -/
theorem N2_le_of_bound {S : Set X} {f g : X → F} {c : ℝ}
    (hf : AEStronglyMeasurable f (μ.restrict S)) (h : ∀ᵐ x ∂μ.restrict S, ‖f x‖ ≤ c * ‖g x‖) :
    N2 μ S f ≤ ENNReal.ofReal c * N2 μ S g :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf h 2

theorem aesm_of_N2 {S : Set X} {f : X → F} (h : N2 μ S f ≠ ∞) :
    AEStronglyMeasurable f (μ.restrict S) := by
  by_contra h1
  exact h (by unfold N2 eLpNorm; simp [h1])

theorem memLp_iff_N2 {S : Set X} {f : X → F} : MemLp f 2 (μ.restrict S) ↔ N2 μ S f < ∞ :=
  memLp_iff_eLpNorm_of_ne_zero (by norm_num)

theorem N2_eq {S : Set X} {f : X → F} (h : AEStronglyMeasurable f (μ.restrict S)) :
    N2 μ S f = (∫⁻ x in S, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  unfold N2
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) h, eLpNorm']; simp

/-- the norm over a union of two sets -/
theorem N2_union_le (S T : Set X) (f : X → F) : N2 μ (S ∪ T) f ≤ N2 μ S f + N2 μ T f := by
  by_cases hS : N2 μ S f = ∞
  · rw [hS]; simp
  by_cases hT : N2 μ T f = ∞
  · rw [hT]; simp
  have hS' := aesm_of_N2 hS
  have hT' := aesm_of_N2 hT
  rw [N2_eq hS', N2_eq hT', N2_eq (aestronglyMeasurable_union_iff.mpr ⟨hS', hT'⟩)]
  refine (ENNReal.rpow_le_rpow (lintegral_union_le _ S T) (by norm_num)).trans ?_
  exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)

/-- a function which vanishes outside the measurable set `S` -/
theorem N2_univ_eq {S : Set X} (hS : MeasurableSet S) {f : X → F} (h : ∀ x ∉ S, f x = 0) :
    N2 μ univ f = N2 μ S f := by
  have h1 : S.indicator f = f := indicator_eq_self.mpr fun x hx => by
    by_contra h2; exact hx (h x h2)
  unfold N2
  rw [Measure.restrict_univ]
  conv_lhs => rw [← h1]
  exact eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet

theorem memLp_iff_N2_univ {f : X → F} : MemLp f 2 μ ↔ N2 μ univ f < ∞ := by
  rw [← memLp_iff_N2, Measure.restrict_univ]

theorem N2_empty (f : X → F) : N2 μ ∅ f = 0 := by unfold N2; simp

/-- the norm over a finite union -/
theorem N2_biUnion_le {κ : Type*} (A : Finset κ) (S : κ → Set X) (f : X → F) :
    N2 μ (⋃ i ∈ A, S i) f ≤ ∑ i ∈ A, N2 μ (S i) f := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [N2_empty]
  | insert i A hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (N2_union_le _ _ _).trans (by gcongr)

/-- the `L²` norm over sets `E_n` which leave every point tends to `0` -/
theorem N2_tail {α : X → F} (hα : MemLp α 2 μ) {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n))
    (h : ∀ x, ∀ᶠ n in atTop, x ∉ E n) : Tendsto (fun n => N2 μ (E n) α) atTop (𝓝 0) := by
  have hm := hα.aestronglyMeasurable
  have h1 : ∀ n, N2 μ (E n) α
      = (∫⁻ x, (E n).indicator (fun x => ‖α x‖ₑ ^ (2 : ℝ)) x ∂μ) ^ (1 / (2 : ℝ)) := fun n => by
    rw [N2_eq hm.restrict, lintegral_indicator (hE n)]
  have hfin : ∫⁻ x, ‖α x‖ₑ ^ (2 : ℝ) ∂μ ≠ ∞ := by
    have h2 := memLp_iff_N2_univ.mp hα
    rw [N2_eq (by rwa [Measure.restrict_univ]), Measure.restrict_univ] at h2
    intro h3
    rw [h3, ENNReal.top_rpow_of_pos (by norm_num)] at h2
    exact lt_irrefl _ h2
  have hmm : AEMeasurable (fun x => ‖α x‖ₑ ^ (2 : ℝ)) μ := hm.eNorm.pow_const _
  have h2 : Tendsto (fun n => ∫⁻ x, (E n).indicator (fun x => ‖α x‖ₑ ^ (2 : ℝ)) x ∂μ) atTop
      (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖α x‖ₑ ^ (2 : ℝ))
      (fun n => hmm.indicator (hE n)) (fun n => Eventually.of_forall fun x => ?_) hfin
      (Eventually.of_forall fun x => ?_)
    · exact indicator_le_self _ _ x
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [h x] with n hn
      rw [indicator_of_notMem hn]
  have h3 := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto _ |>.comp h2
  simp only [lintegral_zero] at h3
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
  exact h3.congr fun n => (h1 n).symm

end N2

end LeanCore
