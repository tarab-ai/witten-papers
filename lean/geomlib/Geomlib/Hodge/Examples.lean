/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Compact
import Geomlib.Manifold.L2.Examples
import Geomlib.Manifold.Star.Laplacian
import Geomlib.Manifold.Star.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Cohomology of the line, of the interval, of the punctured plane and of spheres

The theorems of `Geomlib.Hodge.Duality`, `Geomlib.Hodge.LocClosed` and `Geomlib.Hodge.Compact` in
cases where the cohomology is known and not zero.

* The line: the cohomology with compact support has dimension 1. The form `χ' dx`, where `χ` is a
  smooth function that is 0 on the left and 1 on the right, has compact support and is not the
  derivative of a function with compact support. `HodgeExamples.exists_compact_primitive_step_iff`:
  the boundary map from the cohomology near infinity.
* The interval `(0, 1)`: `H⁰` has dimension 1, and every 1-form that is locally in `L²` is exact.
* `HodgeExamples.not_exact_angularForm`: the angular form `(x dy - y dx) / (x² + y²)` is closed on
  the punctured plane and has no primitive there. The coclosed form with compact support which
  detects it is `f(x² + y²) (x dy - y dx)`.
* The circle: the harmonic forms have dimension 1 in the degrees 0 and 1, and so has `H¹`.
* Spheres: the harmonic forms have dimension 1 in the degree 0 and in the highest degree.
-/

open Set Filter MeasureTheory Module Bundle Metric
open scoped Manifold Topology ENNReal NNReal RealInnerProductSpace
open FormExamples LpForm

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace HodgeExamples

/-! ### The line and the interval -/

/-- The cohomology with compact support of the line has dimension 1. (In the complex of coclosed
forms this is the space in degree 0.) -/
example : finrank ℝ (compactCoclosed 𝓘(ℝ, ℝ) ℝ (volume : Measure ℝ) univ ℝ 0 ⧸
    (compactCoexact 𝓘(ℝ, ℝ) ℝ 0 (volume : Measure ℝ) univ ℝ).comap
      (compactCoclosed 𝓘(ℝ, ℝ) ℝ (volume : Measure ℝ) univ ℝ 0).subtype) = 1 := by
  rw [finrank_compactCoclosed_zero_quotient (isLocallyHaarOn_univ_of_isAddHaar volume) isOpen_univ
    isPreconnected_univ univ_nonempty, finrank_self]

/-- `H⁰` of the interval `(0, 1)` has dimension 1. -/
example : finrank ℝ (locClosed 𝓘(ℝ, ℝ) ℝ 0 volume ℝ (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) ⧸
    (locExact 𝓘(ℝ, ℝ) ℝ volume ℝ (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) 0).comap
      (locClosed 𝓘(ℝ, ℝ) ℝ 0 volume ℝ isOpen_Ioo).subtype) = 1 := by
  rw [finrank_locClosed_zero_quotient (isLocallyHaarOn_univ_of_isAddHaar volume) isOpen_Ioo
    isPreconnected_Ioo (nonempty_Ioo.2 one_pos), finrank_self]

/-- `H¹` of the interval is zero: every form `f dx`, with `f` locally in `L²` on `(0, 1)`, has a
primitive that is locally in `L²` on `(0, 1)`. -/
theorem exists_primitive_Ioo {u : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ}
    (hu : LocMemLpFormOn 𝓘(ℝ, ℝ) u 2 volume (Ioo 0 1)) :
    ∃ v, LocMemLpFormOn 𝓘(ℝ, ℝ) v 2 volume (Ioo 0 1) ∧
      MHasWeakExtDeriv 𝓘(ℝ, ℝ) (Ioo 0 1) v u := by
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℝ)
  have h1 : u ∈ locClosed 𝓘(ℝ, ℝ) ℝ 1 volume ℝ isOpen_Ioo :=
    mem_locClosed_of_finrank_le hμ (finrank_self ℝ).le hu
  have h2 : (OpenPartialHomeomorph.refl ℝ).source ∩ OpenPartialHomeomorph.refl ℝ ⁻¹' Ioo 0 1 =
    Ioo 0 1 := univ_inter _
  have h3 := exists_mhasWeakExtDeriv_of_convex (n := 0) (u := u) ℝ hμ IsSmoothChart.refl
    (D := Ioo 0 1) isOpen_Ioo (convex_Ioo 0 1) (subset_univ _)
  rw [h2] at h3
  exact h3 hu h1.2

/-! ### A form on the line with compact support -/

/-- A property that holds almost everywhere holds at some point of every interval. -/
theorem exists_mem_Ioo_of_ae {P : ℝ → Prop} (h : ∀ᵐ x, P x) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, P x := by
  by_contra! hc
  have h1 : volume (Ioo a b) = 0 := measure_mono_null (fun x hx => hc x hx) (ae_iff.1 h)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- The derivative of the smooth function `χ` which is 0 for `x ≤ 0` and 1 for `x ≥ 1`. -/
theorem weak_smoothTransition : MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ
    (fun x => const ℝ (Real.smoothTransition x)) fun x => deriv Real.smoothTransition x • dt := by
  refine (mhasWeakExtDeriv_iff volume).2 ?_
  have h : LocallyLipschitzOn univ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).locallyLipschitz.locallyLipschitzOn
  refine ((weak_const 1 isOpen_univ).lipschitz_smul h).congr (fun x _ => ?_) fun x _ => ?_
  · exact (smul_const _ 1).trans (by rw [mul_one])
  · beta_reduce
    rw [oneWedge_const, fderiv_apply_one_eq_deriv, mul_one, smul_zero, add_zero]

/-- The function that is `a` on the left and `b` on the right. -/
noncomputable def step (a b x : ℝ) : ℝ := a + (b - a) * Real.smoothTransition x

/-- The derivative of the function `step a b` is `(b - a) χ' dx`. -/
theorem weak_step (a b : ℝ) : MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ (fun x => const ℝ (step a b x))
    fun x => (b - a) • deriv Real.smoothTransition x • dt := by
  refine ((MHasWeakExtDeriv.const (I := 𝓘(ℝ, ℝ)) isOpen_univ a).add
    (weak_smoothTransition.const_smul (b - a))).congr (fun x _ => ?_) fun x _ => ?_
  · change const ℝ a + (b - a) • const ℝ (Real.smoothTransition x) = const ℝ (step a b x)
    ext
    simp [step, const]
  · exact zero_add ((b - a) • deriv Real.smoothTransition x • dt)

/-- **The boundary map of the line.** The cohomology of degree 0 near infinity consists of the pairs
`(a, b)` of values at the two ends, and the boundary map maps `(a, b)` to the class of the form
`(b - a) χ' dx` with compact support. This class is zero if and only if `a = b`, that is, if and
only if the pair is the restriction of a constant function on the line. -/
theorem exists_compact_primitive_step_iff (a b : ℝ) :
    (∃ v, MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ v (fun x => (b - a) • deriv Real.smoothTransition x • dt) ∧
      LocMemLpFormOn 𝓘(ℝ, ℝ) v 2 volume univ ∧
        ∃ K : Set ℝ, IsCompact K ∧ K ⊆ univ ∧ ∀ᵐ x, x ∈ univ \ K → v x = 0) ↔ a = b := by
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure ℝ)
  have h1 : LocMemLpFormOn 𝓘(ℝ, ℝ) (fun x => const ℝ (step a b x)) 2 volume univ := by
    have hs : Continuous (step a b) :=
      continuous_const.add (continuous_const.mul Real.smoothTransition.continuous)
    refine ((LocMemLpFormOn.const (I := 𝓘(ℝ, ℝ)) hμ (1 : ℝ) 2).smul
      hs.continuousOn).congr_ae (.of_forall fun x _ => ?_)
    exact (smul_const _ 1).trans (by rw [mul_one])
  rw [(weak_step a b).exists_compact_primitive_iff_locExact ℝ hμ subset_rfl h1]
  constructor
  · rintro ⟨w, hw, -, K, hK, -, h2⟩
    have h2 := mem_locExact_zero_iff.1 h2
    obtain ⟨c, hc⟩ := hw.exists_ae_eq_const hμ subset_rfl isPreconnected_univ
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have h3 : ∀ᵐ x : ℝ, x ∉ K → step a b x = c := by
      filter_upwards [hc, h2] with x hx hx' hxK
      exact const_injective ((sub_eq_zero.1 (hx' ⟨mem_univ x, hxK⟩)).trans (hx (mem_univ x)))
    have h4 (x : ℝ) (hx : |R| < |x|) : x ∉ K := fun hxK => by
      have h5 := hR hxK
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h5
      linarith [le_abs_self R]
    obtain ⟨x, ⟨hx, -⟩, hx'⟩ := exists_mem_Ioo_of_ae h3 (show |R| + 1 < |R| + 2 by linarith)
    obtain ⟨y, ⟨-, hy⟩, hy'⟩ := exists_mem_Ioo_of_ae h3 (show -|R| - 2 < -|R| - 1 by linarith)
    have h6 := abs_nonneg R
    have h7 := hx' (h4 x (by rw [abs_of_pos (a := x) (by linarith)]; linarith))
    have h8 := hy' (h4 y (by rw [abs_of_neg (a := y) (by linarith)]; linarith))
    rw [step, Real.smoothTransition.one_of_one_le (by linarith)] at h7
    rw [step, Real.smoothTransition.zero_of_nonpos (by linarith)] at h8
    linarith
  · rintro rfl
    refine ⟨_, MHasWeakExtDeriv.const isOpen_univ a, LocMemLpFormOn.const hμ a 2, ∅,
      isCompact_empty, empty_subset _, mem_locExact_zero_iff.2 (.of_forall fun x _ => ?_)⟩
    have h : const ℝ (step a a x) - const ℝ a = 0 := by
      rw [step, sub_self, zero_mul, add_zero, sub_self]
    exact h

/-- **The class of `χ' dx` in the cohomology with compact support of the line is not zero.** The
form `χ' dx` is zero outside `[0, 1]`, and it is the derivative of `χ`, but it is not the derivative
of a function with compact support: `χ` does not agree with a constant near both ends of the line.
-/
example : ¬ ∃ v, MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ v (fun x => deriv Real.smoothTransition x • dt) ∧
    LocMemLpFormOn 𝓘(ℝ, ℝ) v 2 volume univ ∧
      ∃ K : Set ℝ, IsCompact K ∧ K ⊆ univ ∧ ∀ᵐ x, x ∈ univ \ K → v x = 0 := by
  have h := (exists_compact_primitive_step_iff 0 1).not.2 zero_ne_one
  simpa only [sub_zero, one_smul] using h

/-! ### A criterion on Euclidean spaces -/

section Criterion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {n : ℕ} {u φ : V → V [⋀^Fin (n + 1)]→L[ℝ] F} {O K : Set V}

/-- A coclosed form of class `C¹` with compact support in `O` gives an element of
`compactCoclosed`. -/
theorem exists_mem_compactCoclosed (hφ : ContDiff ℝ 1 φ) (hK : IsCompact K) (hKO : K ⊆ O)
    (h0 : ∀ z ∉ K, φ z = 0) (hδ : ∀ z, flatCodiff φ z = 0) :
    ∃ ψ ∈ compactCoclosed 𝓘(ℝ, V) F volume O ℝ (n + 1), ∀ᵐ z, ψ z = φ z := by
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure V)
  have hφ' : MemLpForm 𝓘(ℝ, V) φ 2 volume :=
    (((contMDiffFormOn_iff_contDiffOn isOpen_univ (by simp)).2
      (hφ.of_le (by simp)).contDiffOn).locMemLpFormOn isOpen_univ 2).memLpForm hK
        (subset_univ _) (.of_forall h0)
  have h1 : hφ'.toLp ∈ supportedIn 𝓘(ℝ, V) F (n + 1) 2 volume K ℝ :=
    (toLp_mem_supportedIn_iff _).2 (.of_forall h0)
  refine ⟨hφ'.toLp, mem_compactCoclosed_succ_iff.2 ⟨⟨K, hK, hKO, h1⟩, ?_⟩, coeFn_toLp hφ'⟩
  refine (mem_graph_codiff_iff_of_isCompact hμ hK (subset_univ _) h1).2 ?_
  refine (mhasWeakCodiff_flatCodiff isOpen_univ hφ.contDiffOn).congr_ae
    ((coeFn_toLp hφ').mono fun z hz _ => hz.symm)
    ((coeFn_zero (I := 𝓘(ℝ, V)) (F := F) (n := n) (p := 2) (μ := volume)).mono fun z hz _ => ?_)
  rw [hz]
  exact hδ z

/-- **A form which is not exact.** Let `φ` be a coclosed form of class `C¹` with compact support in
the open set `O`. If `⟨u, φ⟩` is not negative and not zero almost everywhere, then `u` has no
primitive that is locally in `L²` on `O`. -/
theorem not_exact_of_formInner_nonneg (hO : IsOpen O) (hu : ContDiffOn ℝ 0 u O)
    (hφ : ContDiff ℝ 1 φ) (hK : IsCompact K) (hKO : K ⊆ O) (h0 : ∀ z ∉ K, φ z = 0)
    (hδ : ∀ z, flatCodiff φ z = 0) (h : ∀ z, 0 ≤ formInner ℝ (u z) (φ z))
    (h' : ¬ ∀ᵐ z, formInner ℝ (u z) (φ z) = 0) :
    ¬ ∃ v, LocMemLpFormOn 𝓘(ℝ, V) v 2 volume O ∧ MHasWeakExtDeriv 𝓘(ℝ, V) O v u := by
  have hμ := isLocallyHaarOn_univ_of_isAddHaar (volume : Measure V)
  have hu' : LocMemLpFormOn 𝓘(ℝ, V) u 2 volume O :=
    ((contMDiffFormOn_iff_contDiffOn hO (by simp)).2 hu).locMemLpFormOn hO 2
  obtain ⟨ψ, hψ, h1⟩ := exists_mem_compactCoclosed hφ hK hKO h0 hδ
  have h2 (z : V) (hz : ψ z = φ z) : formInner ℝ (V := TangentSpace 𝓘(ℝ, V) z) (u z) (ψ z) =
      formInner ℝ (u z) (φ z) :=
    (formInner_tangentSpace u ψ z).trans (congrArg (formInner ℝ (u z)) hz)
  replace h2 := h1.mono h2
  rw [exists_mhasWeakExtDeriv_iff (𝕜 := ℝ) hμ hO hu']
  intro hc
  have h3 := integrable_formInner_of_mem hu' (mem_compactCoclosed_succ_iff.1 hψ).1
  exact h' ((integral_eq_zero_iff_of_nonneg h (h3.congr h2)).1
    ((integral_congr_ae h2).symm.trans (hc ψ hψ)))

end Criterion

/-! ### The punctured plane -/

/-- The form `v ↦ Im (z̅ v)` at the point `z` of the plane, that is `x dy - y dx`. -/
noncomputable def rotationForm : ℂ →L[ℝ] ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM) ∘L (ContinuousLinearMap.mul ℝ ℂ) ∘L
        Complex.conjCLE.toContinuousLinearMap

theorem rotationForm_apply (z : ℂ) (v : Fin 1 → ℂ) :
    rotationForm z v = z.re * (v 0).im - z.im * (v 0).re := by
  change ((starRingEnd ℂ) z * v 0).im = _
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The derivative of the form `h(|z|²) (x dy - y dx)`. -/
theorem hasFDerivAt_radial {h : ℝ → ℝ} {h' : ℝ} {z : ℂ} (hh : HasDerivAt h h' (‖z‖ ^ 2)) :
    HasFDerivAt (fun z : ℂ => h (‖z‖ ^ 2) • rotationForm z)
      (h (‖z‖ ^ 2) • rotationForm + (h' • (2 • innerSL ℝ z)).smulRight (rotationForm z)) z :=
  (hh.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt).smul rotationForm.hasFDerivAt

theorem radial_apply (a b : ℝ) (z u : ℂ) (v : Fin 1 → ℂ) :
    (a • rotationForm + (b • (2 • innerSL ℝ z)).smulRight (rotationForm z)) u v =
      a * (u.re * (v 0).im - u.im * (v 0).re) +
        2 * b * (z.re * u.re + z.im * u.im) * (z.re * (v 0).im - z.im * (v 0).re) := by
  change a * rotationForm u v + b * (2 • inner ℝ z u) * rotationForm z v = _
  rw [rotationForm_apply, rotationForm_apply, Complex.inner, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- **The angular form `dθ`** `= (x dy - y dx) / (x² + y²)`. -/
noncomputable def angularForm (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℝ := (‖z‖ ^ 2)⁻¹ • rotationForm z

theorem contDiffOn_angularForm : ContDiffOn ℝ ∞ angularForm {0}ᶜ := fun _ hz =>
  (((contDiff_norm_sq ℝ).contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))).smul
    rotationForm.contDiff.contDiffAt).contDiffWithinAt

/-- The angular form is closed on the punctured plane. -/
theorem weak_angularForm : MHasWeakExtDeriv 𝓘(ℝ, ℂ) {0}ᶜ angularForm fun _ => 0 := by
  refine (mhasWeakExtDeriv_iff volume).2 ?_
  refine (HasWeakExtDeriv.of_contDiffOn (μ := volume) isOpen_compl_singleton
    (contDiffOn_angularForm.of_le (by simp))).congr (fun _ _ => rfl) fun z hz => ?_
  have h0 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  have h1 := hasFDerivAt_radial (hasDerivAt_inv h0)
  ext v
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ angularForm z) v = 0
  have h2 : fderiv ℝ angularForm z = _ := h1.fderiv
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, h2, Fin.sum_univ_two, radial_apply,
    radial_apply]
  have h3 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [h3] at h0 ⊢
  simp only [Fin.removeNth_apply, Fin.val_zero, Fin.val_one, Fin.succAbove_zero,
    Fin.succ_zero_eq_one, Fin.one_succAbove_zero, pow_zero, pow_one, one_smul, neg_smul]
  field_simp
  ring

/-- The forms `h(|z|²) (x dy - y dx)` have codifferential zero. -/
theorem flatCodiff_radial {h : ℝ → ℝ} (hh : Differentiable ℝ h) (z : ℂ) :
    flatCodiff (fun z : ℂ => h (‖z‖ ^ 2) • rotationForm z) z = 0 := by
  rw [flatCodiff_eq Complex.orthonormalBasisOneI,
    (hasFDerivAt_radial (hh _).hasDerivAt).fderiv]
  rw [Fin.sum_univ_two, neg_eq_zero, Complex.coe_orthonormalBasisOneI]
  ext v
  refine (congrArg₂ (· + ·) (radial_apply _ _ z 1 _) (radial_apply _ _ z Complex.I _)).trans ?_
  simp
  ring

/-- A coclosed form with compact support in the punctured plane, for a smooth function `f` on the
line which is 1 near `c > 0` and 0 far from `c`. -/
noncomputable def radialForm {c : ℝ} (f : ContDiffBump c) (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  f (‖z‖ ^ 2) • rotationForm z

theorem contDiff_radialForm {c : ℝ} (f : ContDiffBump c) : ContDiff ℝ ∞ (radialForm f) :=
  (f.contDiff.comp (contDiff_norm_sq ℝ)).smul rotationForm.contDiff

/-- The closed annulus of the points `z` such that `|z|²` has at most the distance `f.rOut` from
`c`. -/
def radialAnnulus {c : ℝ} (f : ContDiffBump c) : Set ℂ := {z | |‖z‖ ^ 2 - c| ≤ f.rOut}

theorem isCompact_radialAnnulus {c : ℝ} (f : ContDiffBump c) : IsCompact (radialAnnulus f) := by
  refine (isCompact_closedBall (0 : ℂ) (1 + (c + f.rOut))).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun z hz => mem_closedBall_zero_iff.2 ?_
  have h1 := (abs_le.1 (show |‖z‖ ^ 2 - c| ≤ f.rOut from hz)).2
  nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]

theorem radialForm_eq_zero {c : ℝ} (f : ContDiffBump c) {z : ℂ} (hz : z ∉ radialAnnulus f) :
    radialForm f z = 0 := by
  rw [radialForm, f.zero_of_le_dist (not_le.1 hz).le, zero_smul]

theorem normSq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

theorem formNorm_rotationForm_ne_zero {z : ℂ} (hz : 0 < ‖z‖ ^ 2) :
    formNorm (rotationForm z) ≠ 0 := by
  intro h
  have h1 := congrArg (fun α : ℂ [⋀^Fin 1]→L[ℝ] ℝ => α fun _ => Complex.I * z)
    (formNorm_eq_zero_iff.1 h)
  rw [normSq_eq] at hz
  refine hz.ne' (Eq.trans ?_ ((rotationForm_apply z _).symm.trans h1))
  simp
  ring

/-- The inner product of the angular form and `radialForm f`. -/
noncomputable def density {c : ℝ} (f : ContDiffBump c) (z : ℂ) : ℝ :=
  (‖z‖ ^ 2)⁻¹ * (f (‖z‖ ^ 2) * formNorm (rotationForm z) ^ 2)

theorem formInner_angularForm_radialForm {c : ℝ} (f : ContDiffBump c) (z : ℂ) :
    formInner ℝ (angularForm z) (radialForm f z) = density f z := by
  refine (formInner_smul_left (𝕜 := ℝ) _ _ _).trans (congrArg₂ _ rfl ?_)
  refine (formInner_smul_right (𝕜 := ℝ) _ _ _).trans (congrArg₂ _ rfl ?_)
  exact formInner_self (𝕜 := ℝ) (rotationForm z)

theorem density_nonneg {c : ℝ} (f : ContDiffBump c) : 0 ≤ density f := fun z =>
  mul_nonneg (by positivity) (mul_nonneg f.nonneg (sq_nonneg _))

/-- The function `density f` is positive where `|z|²` is near `c`. -/
theorem not_ae_density_eq_zero {c : ℝ} (f : ContDiffBump c) (hc : 0 < c) :
    ¬ density f =ᵐ[volume] 0 := by
  intro h
  have h1 : Continuous fun z : ℂ => ‖z‖ ^ 2 := by fun_prop
  have h2 : Continuous fun z : ℂ => |‖z‖ ^ 2 - c| := by fun_prop
  have hW : IsOpen ({z : ℂ | |‖z‖ ^ 2 - c| < f.rIn} ∩ {z : ℂ | 0 < ‖z‖ ^ 2}) :=
    (isOpen_lt h2 continuous_const).inter (isOpen_lt continuous_const h1)
  have hW0 : ((√c : ℝ) : ℂ) ∈ {z : ℂ | |‖z‖ ^ 2 - c| < f.rIn} ∩ {z : ℂ | 0 < ‖z‖ ^ 2} := by
    have h1 : ‖((√c : ℝ) : ℂ)‖ ^ 2 = c := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc.le]
    rw [mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq, h1, sub_self, abs_zero]
    exact ⟨f.rIn_pos, hc⟩
  obtain ⟨z, ⟨hz, h2⟩, hz'⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (hW.measure_pos volume ⟨_, hW0⟩).ne' (ae_restrict_of_ae h)
  have h1 : f (‖z‖ ^ 2) = 1 := f.one_of_mem_closedBall (show |‖z‖ ^ 2 - c| ≤ f.rIn from hz.le)
  have h3 : (‖z‖ ^ 2)⁻¹ * (f (‖z‖ ^ 2) * formNorm (rotationForm z) ^ 2) = 0 := hz'
  rw [h1, one_mul] at h3
  exact mul_ne_zero (inv_ne_zero h2.ne') (pow_ne_zero 2 (formNorm_rotationForm_ne_zero h2)) h3

/-- **The angular form is not exact on an open subset of the punctured plane that contains an
annulus around 0**: it has no primitive there that is locally in `L²`. By the duality theorem it is
enough to find a coclosed form with compact support whose pairing with the angular form is not zero;
the form is `radialForm f`. -/
theorem not_exact_angularForm_of_radialAnnulus_subset {O : Set ℂ} (hO : IsOpen O)
    (h0 : O ⊆ {0}ᶜ) {c : ℝ} (hc : 0 < c) (f : ContDiffBump c) (hf : radialAnnulus f ⊆ O) :
    ¬ ∃ v, LocMemLpFormOn 𝓘(ℝ, ℂ) v 2 volume O ∧ MHasWeakExtDeriv 𝓘(ℝ, ℂ) O v angularForm := by
  refine not_exact_of_formInner_nonneg hO ((contDiffOn_angularForm.of_le (by simp)).mono h0)
    ((contDiff_radialForm f).of_le (by simp)) (isCompact_radialAnnulus f) hf
    (fun _ => radialForm_eq_zero f)
    (flatCodiff_radial (f.contDiff.differentiable (n := 1) one_ne_zero)) (fun z => ?_) fun h => ?_
  · rw [formInner_angularForm_radialForm]
    exact density_nonneg f z
  · exact not_ae_density_eq_zero f hc (h.mono fun z hz =>
      (formInner_angularForm_radialForm f z).symm.trans hz)

/-- The annulus `1 ≤ |z| ≤ 2`. -/
noncomputable def annulus : Set ℂ := closedBall 0 2 \ ball 0 1

theorem isCompact_annulus : IsCompact annulus := (isCompact_closedBall _ _).diff isOpen_ball

theorem annulus_subset : annulus ⊆ {0}ᶜ := fun _ hz h => hz.2 (h ▸ mem_ball_self one_pos)

/-- **The angular form is closed but not exact on the punctured plane.** The coclosed form which
detects it may be chosen with support in the annulus `1 ≤ |z| ≤ 2`. -/
theorem not_exact_angularForm : ¬ ∃ v, LocMemLpFormOn 𝓘(ℝ, ℂ) v 2 volume {0}ᶜ ∧
    MHasWeakExtDeriv 𝓘(ℝ, ℂ) {0}ᶜ v angularForm := by
  refine not_exact_angularForm_of_radialAnnulus_subset isOpen_compl_singleton subset_rfl two_pos
    ⟨1 / 2, 1, by norm_num, by norm_num⟩ (subset_trans (fun z hz => ?_) annulus_subset)
  obtain ⟨h1, h2⟩ := abs_le.1 (show |‖z‖ ^ 2 - 2| ≤ 1 from hz)
  have h3 := norm_nonneg z
  refine ⟨mem_closedBall_zero_iff.2 (by nlinarith), fun h => ?_⟩
  have h4 := mem_ball_zero_iff.1 h
  nlinarith

/-! ### The highest degree -/

/-- On a compact oriented manifold the star operator carries the harmonic forms of the highest
degree to the harmonic functions. -/
theorem harmonic_top_eq_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)] [BorelSpace M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M] [CompactSpace M]
    (hμ : IsLocallyHaarOn I univ (riemannianVolume I M))
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o univ) {n : ℕ} (hd : 0 + (n + 1) = finrank ℝ E) :
    harmonic I ℝ (riemannianVolume I M) univ ℝ (n + 1) =
      (harmonic I ℝ (riemannianVolume I M) univ ℝ 0).map ((hodgeStar (F := ℝ) (p := 2) ℝ ho
        (show riemannianVolume I M univᶜ = 0 by simp) hd).symm.toLinearEquiv : _ →ₗ[ℝ] _) := by
  set S := hodgeStar (F := ℝ) (p := 2) ℝ ho (show riemannianVolume I M univᶜ = 0 by simp) hd
  ext u
  have h3 (u) := hodgeStar_mem_ker_extDeriv_iff_of_hasSmallCutoffs (F := ℝ) (𝕜 := ℝ)
    hasSmallCutoffs_of_compactSpace ho hd (u := u)
  constructor
  · exact fun h => ⟨S u, (h3 u).2 h.2, S.symm_apply_apply u⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(ker_extDeriv_eq_top_of_finrank_le hμ (by omega)).ge trivial, (h3 (S.symm v)).1 ?_⟩
    rwa [show hodgeStar ℝ ho _ hd (S.symm v) = v from S.apply_symm_apply v]

/-! ### The circle -/

section Circle

open MetricExamples

private theorem isLocallyHaarOn_circle :
    IsLocallyHaarOn (𝓡 1) univ (riemannianVolume (𝓡 1) Circle) :=
  isLocallyHaarOn_riemannianVolume

/-- The harmonic functions on the circle are the constants: they have dimension 1. -/
theorem finrank_harmonic_circle_zero :
    finrank ℝ (harmonic (𝓡 1) ℝ (riemannianVolume (𝓡 1) Circle) univ ℝ 0) = 1 := by
  rw [finrank_harmonic_zero isLocallyHaarOn_circle, finrank_self]

/-- **The harmonic 1-forms on the circle have dimension 1**: the star operator carries them to the
harmonic functions. -/
theorem finrank_harmonic_circle_one :
    finrank ℝ (harmonic (𝓡 1) ℝ (riemannianVolume (𝓡 1) Circle) univ ℝ 1) = 1 := by
  have hd : 0 + (0 + 1) = finrank ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm
  rw [harmonic_top_eq_map isLocallyHaarOn_circle circleOrientation.isOrientationOn hd,
    LinearEquiv.finrank_map_eq, finrank_harmonic_circle_zero]

/-- `H¹` of the circle has dimension 1. -/
example : finrank ℝ (locClosed (𝓡 1) ℝ 1 (riemannianVolume (𝓡 1) Circle) ℝ isOpen_univ ⧸
    (locExact (𝓡 1) ℝ (riemannianVolume (𝓡 1) Circle) ℝ isOpen_univ 1).comap
      (locClosed (𝓡 1) ℝ 1 (riemannianVolume (𝓡 1) Circle) ℝ isOpen_univ).subtype) = 1 := by
  rw [← finrank_harmonic isLocallyHaarOn_circle, finrank_harmonic_circle_one]

/-- Every class of closed 1-forms on the circle, locally in `L²` and with values in `ℂ`, contains
exactly one harmonic form. -/
example {u : ∀ x : Circle, TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hu : u ∈ locClosed (𝓡 1) ℂ 1 (riemannianVolume (𝓡 1) Circle) ℂ isOpen_univ) :
    ∃! h : harmonic (𝓡 1) ℂ (riemannianVolume (𝓡 1) Circle) univ ℂ 1,
      ((h : LpForm (𝓡 1) ℂ 1 2 (riemannianVolume (𝓡 1) Circle)) - u :
        ∀ x : Circle, TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℂ) ∈
          locExact (𝓡 1) ℂ (riemannianVolume (𝓡 1) Circle) ℂ isOpen_univ 1 := by
  refine (existsUnique_congr fun h => ?_).1
    ((harmonicEquivLoc ℂ 1 ℂ isLocallyHaarOn_circle).bijective.existsUnique
      (Submodule.Quotient.mk ⟨u, hu⟩))
  exact Submodule.Quotient.eq _

/-- Poisson's equation on the circle: `δd x = z` has a solution if and only if `∫ z = 0`. -/
example (z : LpForm (𝓡 1) ℝ 0 2 (riemannianVolume (𝓡 1) Circle)) :
    (∃ x, (x, z) ∈
      (extDeriv (𝓡 1) ℝ 0 2 (riemannianVolume (𝓡 1) Circle) univ ℝ).adjointCompSelf.graph) ↔
      ∫ x, z x 0 ∂riemannianVolume (𝓡 1) Circle = 0 :=
  exists_mem_graph_adjointCompSelf_iff_integral_eq_zero isLocallyHaarOn_circle

end Circle

/-! ### Spheres -/

section Sphere

open MetricExamples
open scoped ManifoldOrientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1 + 1)] [MeasurableSpace (Metric.sphere (0 : V) 1)]
  [BorelSpace (Metric.sphere (0 : V) 1)]

local notation "σ" => riemannianVolume (𝓡 (n + 1)) (Metric.sphere (0 : V) 1)

private theorem isLocallyHaarOn_sphere : IsLocallyHaarOn (𝓡 (n + 1)) univ σ :=
  isLocallyHaarOn_riemannianVolume

/-- The harmonic functions on the sphere of dimension `n + 1` have dimension 1. -/
theorem finrank_harmonic_sphere_zero :
    finrank ℝ (harmonic (𝓡 (n + 1)) ℝ σ univ ℝ 0) = 1 := by
  have hV : 1 < Module.rank ℝ V := by
    rw [← finrank_eq_rank, (Fact.out : finrank ℝ V = n + 1 + 1)]
    exact_mod_cast (by omega : 1 < n + 1 + 1)
  have : ConnectedSpace (Metric.sphere (0 : V) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hV 0 zero_le_one)
  rw [finrank_harmonic_zero isLocallyHaarOn_sphere, finrank_self]

/-- **The harmonic forms of the highest degree on a sphere have dimension 1.** -/
theorem finrank_harmonic_sphere_top (o : Orientation ℝ V (Fin (n + 1 + 1))) :
    finrank ℝ (harmonic (𝓡 (n + 1)) ℝ σ univ ℝ (n + 1)) = 1 := by
  have ho := (sphereOrientation (n := n + 1) o).isOrientationOn
  have hd : 0 + (n + 1) = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  rw [harmonic_top_eq_map isLocallyHaarOn_sphere ho hd, LinearEquiv.finrank_map_eq,
    finrank_harmonic_sphere_zero]

/-- The highest cohomology of a sphere has dimension 1. -/
example (o : Orientation ℝ V (Fin (n + 1 + 1))) :
    finrank ℝ (locClosed (𝓡 (n + 1)) ℝ (n + 1) σ ℝ isOpen_univ ⧸
      (locExact (𝓡 (n + 1)) ℝ σ ℝ isOpen_univ (n + 1)).comap
        (locClosed (𝓡 (n + 1)) ℝ (n + 1) σ ℝ isOpen_univ).subtype) = 1 := by
  rw [← finrank_harmonic isLocallyHaarOn_sphere, finrank_harmonic_sphere_top o]

/-- The Hodge decomposition of the 1-forms on a sphere. The harmonic part, and the range of `d` on
functions, are closed subspaces. -/
example (u : LpForm (𝓡 (n + 1)) ℂ 1 2 σ) : IsClosed (range (extDeriv (𝓡 (n + 1)) ℂ 0 2 σ univ ℂ)) ∧
    FiniteDimensional ℂ (harmonic (𝓡 (n + 1)) ℂ σ univ ℂ 1) ∧
      ∃ h ∈ harmonic (𝓡 (n + 1)) ℂ σ univ ℂ 1, ∃ (x : (extDeriv (𝓡 (n + 1)) ℂ 0 2 σ univ ℂ).domain)
        (y : (codiff (𝓡 (n + 1)) ℂ 1 σ univ ℂ).domain),
          u = h + extDeriv (𝓡 (n + 1)) ℂ 0 2 σ univ ℂ x + codiff (𝓡 (n + 1)) ℂ 1 σ univ ℂ y :=
  ⟨isClosed_range_extDeriv isLocallyHaarOn_sphere 0,
    finiteDimensional_harmonic isLocallyHaarOn_sphere 1,
      exists_harmonic_add_extDeriv_add_codiff_of_compactSpace isLocallyHaarOn_sphere u⟩

end Sphere

end HodgeExamples
