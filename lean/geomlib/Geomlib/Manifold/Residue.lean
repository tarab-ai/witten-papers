/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.ComplexCurveIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The residue of a form with a pole of order one

Let `f` be a smooth function on a compact Riemann surface that is `1` near the point `p`, with
support in the domain of a holomorphic chart `z`, and let `k` be a holomorphic function near this
support. Then the integral of `∂̄f ∧ (k / (z - z(p))) dz` is `-2πi k(p)`. The integrand is smooth,
because `∂̄f` is zero near `p`.

In the chart this is the formula of Cauchy and Pompeiu for functions with compact support. The proof
uses no limits of integrals over the complement of small discs. The integral of `∂g/∂z̄` is zero for
a function `g` of class `C^1` with compact support. For a suitable `g` this reduces the claim to
`k = 1` and to a function `f = φ(|z|²)`. Then `(∂f/∂z̄) / z = φ'(|z|²)`, and
`∫ φ'(|z|²) dx dy = π ∫ φ'(t) dt = -π`.

## Main results

* `RiemannSurface.integral_fderiv_mul_div`: the formula in the plane.
* `RiemannSurface.integral_dbar_wedge_div`: the formula on a compact Riemann surface.

`Geomlib.Manifold.ResidueExamples` has the theorem that the sum of the residues is zero.
-/

open Set Filter MeasureTheory
open scoped Manifold Topology

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace RiemannSurface

/-! ### The operator `∂/∂z̄` in the plane -/

section plane

/-- `∂f/∂z̄ = (∂f/∂x + i ∂f/∂y) / 2`. -/
private noncomputable def wirt (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  2⁻¹ * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)

variable {f g : ℂ → ℂ} {z : ℂ}

private theorem wirt_congr (h : f =ᶠ[𝓝 z] g) : wirt f z = wirt g z := by
  rw [wirt, wirt, h.fderiv_eq]

private theorem wirt_const (c : ℂ) : wirt (fun _ => c) z = 0 := by simp [wirt]

private theorem wirt_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirt (fun z => f z - g z) z = wirt f z - wirt g z := by
  rw [wirt, wirt, wirt, fderiv_fun_sub hf hg]
  simp only [_root_.sub_apply]
  ring

private theorem wirt_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g z) :
    wirt (fun z => f z * g z) z = wirt f z * g z := by
  have h1 (v : ℂ) : fderiv ℝ g z v = v * deriv g z := by
    rw [hg.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv,
      smul_eq_mul]
  rw [wirt, wirt, fderiv_fun_mul hf (hg.restrictScalars ℝ)]
  simp only [_root_.add_apply, _root_.smul_apply, h1, smul_eq_mul]
  linear_combination (2⁻¹ * f z * deriv g z) * Complex.I_mul_I

private theorem continuous_wirt (hf : ContDiff ℝ 1 f) : Continuous (wirt f) :=
  have h (v : ℂ) : Continuous fun z => fderiv ℝ f z v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  continuous_const.mul ((h 1).add (continuous_const.mul (h Complex.I)))

private theorem hasCompactSupport_wirt (hf : HasCompactSupport f) : HasCompactSupport (wirt f) :=
  (hf.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ => 2⁻¹ * (L 1 + Complex.I * L Complex.I))
    (by simp)

/-- The integral of `∂f/∂z̄` is zero for a function with compact support. -/
private theorem integral_wirt (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ z, wirt f z = 0 := by
  have h1 (v : ℂ) : Integrable fun z => fderiv ℝ f z v :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) rfl)
  have h2 (v : ℂ) : ∫ z, fderiv ℝ f z v = 0 := by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : ℂ => (1 : ℂ)) (g := f) (v := v) (by simp) (by simpa using h1 v)
      (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
      (fun x _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
    simpa using this
  simp_rw [wirt]
  rw [integral_const_mul, MeasureTheory.integral_add (h1 1) ((h1 _).const_mul _),
    integral_const_mul, h2, h2]
  simp

/-! ### A function that depends on the distance -/

/-- A smooth function on the line, `1` for `t ≤ 1` and `0` for `t ≥ 2`. -/
private noncomputable def bump (t : ℝ) : ℝ := Real.smoothTransition (2 - t)

private theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private theorem bump_of_le {t : ℝ} (h : t ≤ 1) : bump t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem bump_of_ge {t : ℝ} (h : 2 ≤ t) : bump t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem hasCompactSupport_bump_sq {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (a : E) : HasCompactSupport fun x : E => bump (‖x - a‖ ^ 2) := by
  refine .of_support_subset_isCompact (isCompact_closedBall a 2) fun x hx => ?_
  by_contra h
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h
  exact hx (bump_of_ge (by nlinarith))

/-- `∫ φ'(|z|²) dx dy = -π`. -/
private theorem integral_deriv_bump : ∫ z : ℂ, deriv bump (‖z‖ ^ 2) = -Real.pi := by
  have h1 := integral_fun_norm_addHaar (volume : Measure ℂ) fun y => deriv bump (y ^ 2)
  have h2 (y : ℝ) : HasDerivAt (fun y => 2⁻¹ * bump (y ^ 2)) (y * deriv bump (y ^ 2)) y := by
    have h3 := ((contDiff_bump.differentiable (by simp) (y ^ 2)).hasDerivAt.comp y
      (hasDerivAt_pow 2 y)).const_mul 2⁻¹
    convert h3 using 1
    simp
    ring
  have h4 : HasCompactSupport fun y : ℝ => 2⁻¹ * bump (y ^ 2) := by
    have := (hasCompactSupport_bump_sq (0 : ℝ)).comp_left (g := fun t => 2⁻¹ * t) (mul_zero _)
    simpa [Function.comp_def] using this
  have h5 : ContDiff ℝ 1 fun y : ℝ => 2⁻¹ * bump (y ^ 2) :=
    contDiff_const.mul ((contDiff_bump.of_le (by simp)).comp (contDiff_id.pow 2))
  have h6 := h4.integral_Ioi_deriv_eq h5 0
  rw [h1]
  simp_rw [fun y => (h2 y).deriv] at h6
  simp only [Complex.finrank_real_complex, Nat.add_one_sub_one, pow_one, smul_eq_mul, h6]
  rw [bump_of_le (by norm_num)]
  simp [Measure.real, Complex.volume_ball]
  ring

private theorem contDiff_bump_sq (a : ℂ) : ContDiff ℝ ∞ fun z : ℂ => (bump (‖z - a‖ ^ 2) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp
    (contDiff_bump.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ))

private theorem two_inv_mul_inner (D : ℝ) (w : ℂ) :
    2⁻¹ * ((D * (2 * inner ℝ w 1) : ℝ) + Complex.I * (D * (2 * inner ℝ w Complex.I) : ℝ)) =
      D * w := by
  have h1 : inner ℝ w 1 = w.re := by simp [Complex.inner]
  have h2 : inner ℝ w Complex.I = w.im := by simp [Complex.inner]
  rw [h1, h2]
  push_cast
  linear_combination (D : ℂ) * Complex.re_add_im w

private theorem wirt_bump_sq (a z : ℂ) :
    wirt (fun z => (bump (‖z - a‖ ^ 2) : ℂ)) z = deriv bump (‖z - a‖ ^ 2) * (z - a) := by
  have h0 : HasFDerivAt (fun z : ℂ => ‖z - a‖ ^ 2) (2 • innerSL ℝ (z - a)) z :=
    by simpa using ((hasFDerivAt_id z).sub_const a).norm_sq
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp z
    ((contDiff_bump.differentiable (by simp) (‖z - a‖ ^ 2)).hasDerivAt.comp_hasFDerivAt z h0)
  have h2 : fderiv ℝ (fun z : ℂ => (bump (‖z - a‖ ^ 2) : ℂ)) z = _ := h1.fderiv
  rw [wirt, h2, ← two_inv_mul_inner]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]

private theorem integral_deriv_bump_sub (a : ℂ) :
    ∫ z : ℂ, ((deriv bump (‖z - a‖ ^ 2) : ℝ) : ℂ) = -Real.pi := by
  rw [integral_sub_right_eq_self fun z : ℂ => ((deriv bump (‖z‖ ^ 2) : ℝ) : ℂ),
    integral_complex_ofReal, integral_deriv_bump, Complex.ofReal_neg]

private theorem integrable_deriv_bump (a : ℂ) :
    Integrable fun z : ℂ => ((deriv bump (‖z - a‖ ^ 2) : ℝ) : ℂ) := by
  by_contra h
  have h1 := integral_deriv_bump_sub a
  rw [integral_undef h] at h1
  simp [Real.pi_ne_zero] at h1

/-- The product with a function that is differentiable near the support. -/
private theorem contDiff_mul_of_tsupport (hf : ContDiff ℝ 1 f)
    (hg : ∀ z ∈ tsupport f, ContDiffAt ℝ 1 g z) : ContDiff ℝ 1 fun z => f z * g z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport f
  · exact hf.contDiffAt.mul (hg z hz)
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
    rw [hw, Pi.zero_apply, zero_mul]

private theorem wirt_mul_of_tsupport (hf : ContDiff ℝ 1 f)
    (hg : z ∈ tsupport f → DifferentiableAt ℂ g z) :
    DifferentiableAt ℝ (fun z => f z * g z) z ∧
      wirt (fun z => f z * g z) z = wirt f z * g z := by
  by_cases hz : z ∈ tsupport f
  · have h := hf.differentiable one_ne_zero z
    exact ⟨h.mul ((hg hz).restrictScalars ℝ), wirt_mul h (hg hz)⟩
  · have h4 := notMem_tsupport_iff_eventuallyEq.1 hz
    have h5 : (fun z => f z * g z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [h4] with w hw
      rw [hw, Pi.zero_apply, zero_mul]
    rw [wirt_congr h5, wirt_congr (g := fun _ => 0) h4, wirt_const, zero_mul]
    exact ⟨h5.differentiableAt_iff.2 (differentiableAt_const _), rfl⟩

private theorem mul_dslope_add (f φ k : ℂ → ℂ) {a z : ℂ} (hz : z ≠ a) :
    f z * dslope k a z + k a * ((f z - φ z) * (z - a)⁻¹) =
      f z * (k z / (z - a)) - φ z * (k a / (z - a)) := by
  rw [dslope_of_ne k hz, slope_def_field]
  ring

private theorem wirt_eq_of_ne {f φ k : ℂ → ℂ} {a : ℂ} (hf : ContDiff ℝ 1 f)
    (hφ : ContDiff ℝ 1 φ) (hk : z ∈ tsupport f → DifferentiableAt ℂ k z) (hz : z ≠ a) :
    wirt (fun z => f z * dslope k a z + k a * ((f z - φ z) * (z - a)⁻¹)) z =
      wirt f z * (k z / (z - a)) - wirt φ z * (k a / (z - a)) := by
  have hz' := sub_ne_zero.2 hz
  have h1 : DifferentiableAt ℂ (fun z : ℂ => z - a) z := differentiableAt_id.sub_const a
  have h3 := wirt_mul_of_tsupport (z := z) (g := fun z => k z / (z - a)) hf fun h =>
    (hk h).fun_div h1 hz'
  have h4 := wirt_mul_of_tsupport (z := z) (g := fun z => k a / (z - a)) hφ fun _ =>
    (differentiableAt_const _).fun_div h1 hz'
  have h5 := (isOpen_ne.eventually_mem hz).mono fun w hw => mul_dslope_add f φ k hw
  rw [wirt_congr h5, wirt_sub h3.1 h4.1, h3.2, h4.2]

/-- **The formula of Cauchy and Pompeiu** for a function `f` with compact support that is `1` near
`a`: `∫ (∂f/∂z̄) k(z) / (z - a) dx dy = -π k(a)`, if `k` is holomorphic near the support of `f`. -/
theorem integral_fderiv_mul_div {f k : ℂ → ℂ} {a : ℂ} {W : Set ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (h1 : ∀ᶠ z in 𝓝 a, f z = 1) (hW : IsOpen W) (hs : tsupport f ⊆ W)
    (hk : DifferentiableOn ℂ k W) :
    ∫ z, 2⁻¹ * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) * (k z / (z - a)) =
      -Real.pi * k a := by
  change ∫ z, wirt f z * (k z / (z - a)) = _
  let φ : ℂ → ℂ := fun z => (bump (‖z - a‖ ^ 2) : ℂ)
  have hφ : ContDiff ℝ 1 φ := (contDiff_bump_sq a).of_le (by simp)
  have hφc : HasCompactSupport φ :=
    (hasCompactSupport_bump_sq a).comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  have hφ1 : ∀ᶠ z in 𝓝 a, φ z = 1 := by
    filter_upwards [Metric.ball_mem_nhds a one_pos] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    simp only [φ]
    rw [bump_of_le (by nlinarith [norm_nonneg (z - a)]), Complex.ofReal_one]
  have ha : a ∈ W := hs (subset_tsupport f (by simp [h1.self_of_nhds]))
  -- a function of class `C^1` with compact support whose derivative is the difference
  have hg1 : ContDiff ℝ 1 fun z => f z * dslope k a z :=
    contDiff_mul_of_tsupport hf fun z hz => ((((Complex.differentiableOn_dslope
      (hW.mem_nhds ha)).2 hk).contDiffOn hW).contDiffAt (hW.mem_nhds (hs hz))).restrict_scalars ℝ
  have hg2 : ContDiff ℝ 1 fun z => (f z - φ z) * (z - a)⁻¹ :=
    contDiff_mul_of_tsupport (hf.sub hφ) fun z hz =>
      (contDiff_id.sub contDiff_const).contDiffAt.inv <| sub_ne_zero.2 <| by
        rintro rfl
        refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
        filter_upwards [h1, hφ1] with w hw hw'
        rw [hw, hw', sub_self, Pi.zero_apply]
  have hg := hg1.add (contDiff_const.mul hg2 (f := fun _ => k a))
  have hgc : HasCompactSupport fun z => f z * dslope k a z + k a * ((f z - φ z) * (z - a)⁻¹) := by
    have h3 : HasCompactSupport fun z => (f z - φ z) := hc.sub hφc
    exact hc.mul_right.add (h3.mul_right.mul_left (f := fun _ => k a))
  have h2 (z : ℂ) (hz : z ≠ a) : wirt f z * (k z / (z - a)) =
      wirt (fun z => f z * dslope k a z + k a * ((f z - φ z) * (z - a)⁻¹)) z +
        k a * deriv bump (‖z - a‖ ^ 2) := by
    rw [wirt_eq_of_ne hf hφ (fun h => hk.differentiableAt (hW.mem_nhds (hs h))) hz, wirt_bump_sq,
      mul_assoc, mul_div_cancel₀ _ (sub_ne_zero.2 hz)]
    ring
  have h8 := integral_congr_ae (Eventually.mono (show ∀ᵐ z : ℂ, z ≠ a from
    compl_mem_ae_iff.2 (measure_singleton a)) h2)
  rw [h8, MeasureTheory.integral_add ((continuous_wirt hg).integrable_of_hasCompactSupport
    (hasCompactSupport_wirt hgc)) ((integrable_deriv_bump a).const_mul _), integral_wirt hg hgc,
    zero_add, integral_const_mul, integral_deriv_bump_sub]
  ring

end plane

/-! ### The residue on a surface -/

variable {M : Type*} [TopologicalSpace M] {e : OpenPartialHomeomorph M ℂ}

/-- The expression of a function in a chart, `0` outside of the image of the chart. -/
private noncomputable def chartExt (e : OpenPartialHomeomorph M ℂ) (f : M → ℂ) : ℂ → ℂ :=
  e.target.indicator (f ∘ e.symm)

private theorem chartExt_eventuallyEq (f : M → ℂ) {z : ℂ} (hz : z ∈ e.target) :
    chartExt e f =ᶠ[𝓝 z] f ∘ e.symm :=
  eventually_of_mem (e.open_target.mem_nhds hz) fun _ hw => indicator_of_mem hw _

private theorem support_chartExt_subset (f : M → ℂ) :
    Function.support (chartExt e f) ⊆ e '' tsupport f := fun z hz => by
  have hz' : z ∈ e.target := mem_of_indicator_ne_zero hz
  refine ⟨e.symm z, subset_tsupport f ?_, e.right_inv hz'⟩
  rwa [Function.mem_support, chartExt, indicator_of_mem hz'] at hz

private theorem isCompact_image_tsupport [CompactSpace M] {f : M → ℂ}
    (hf : tsupport f ⊆ e.source) : IsCompact (e '' tsupport f) :=
  (isClosed_tsupport f).isCompact.image_of_continuousOn (e.continuousOn.mono hf)

private theorem tsupport_chartExt_subset [CompactSpace M] {f : M → ℂ}
    (hf : tsupport f ⊆ e.source) : tsupport (chartExt e f) ⊆ e '' tsupport f :=
  closure_minimal (support_chartExt_subset f) (isCompact_image_tsupport hf).isClosed

private theorem notMem_tsupport_chartExt [CompactSpace M] {f : M → ℂ}
    (hf : tsupport f ⊆ e.source) {z : ℂ} (hz : z ∉ e.target) : z ∉ tsupport (chartExt e f) :=
  fun h => hz <| by
    obtain ⟨x, hx, rfl⟩ := tsupport_chartExt_subset hf h
    exact e.map_source (hf hx)

variable [ChartedSpace ℂ M]

private theorem dbar_eq_zero_of_notMem_tsupport {f : M → ℂ} {x : M} (h : x ∉ tsupport f) :
    dbar f x = 0 :=
  (dbar_congr (f' := fun _ => 0) (notMem_tsupport_iff_eventuallyEq.1 h)).trans
    (dbar_const 0 x)

private theorem formInChart_mpullbackForm_dz (he : IsSmoothChart 𝓘(ℝ, ℂ) e) {z : ℂ}
    (hz : z ∈ e.target) :
    formInChart 𝓘(ℝ, ℂ) e (mpullbackForm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e fun _ => dz) z = dz := by
  have h := formInChart_ofChart he (fun _ => dz) hz
  have hx := e.map_target hz
  rw [formInChart, ofChart, ite_eq_left hx] at h
  exact h

private theorem contDiff_chartExt [CompactSpace M] {f : M → ℂ} (hf : tsupport f ⊆ e.source)
    (he : IsSmoothChart 𝓘(ℝ, ℂ) e) (hf' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) :
    ContDiff ℝ ∞ (chartExt e f) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ e.target
  · exact ((hf'.contMDiffOn.comp (t := univ) he.contMDiffOn_symm fun _ _ =>
      mem_univ _).contDiffOn.contDiffAt (e.open_target.mem_nhds hz)).congr_of_eventuallyEq
        (chartExt_eventuallyEq f hz)
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 (notMem_tsupport_chartExt hf hz))

variable [IsManifold 𝓘(ℂ, ℂ) 1 M]

/-- The value of `∂̄f ∧ (q dz)` on the coordinate vectors. -/
private theorem formInChart_wedge_apply (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M)
    (f : M → ℂ) {η : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} {q z : ℂ}
    (hz : z ∈ e.target)
    (hη : η (e.symm z) = q • mpullbackForm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (fun _ => dz) (e.symm z)) :
    formInChart 𝓘(ℝ, ℂ) e (wedge (dbar f) η) z ![1, Complex.I] =
      2 * Complex.I * (wirt (f ∘ e.symm) z * q) := by
  have hs := isSmoothChart he
  have h1 (v : ℂ) : dbar f (e.symm z) ![chartDerivSymm 𝓘(ℝ, ℂ) e z v] =
      wirt (f ∘ e.symm) z * starRingEnd ℂ v := by
    have h3 := congr($(formInChart_dbar he hs f hz) ![v])
    rw [formInChart_apply] at h3
    refine (congrArg (dbar f (e.symm z)) (funext (Fin.forall_fin_one.2 rfl))).trans h3
  have h2 (v : ℂ) : η (e.symm z) ![chartDerivSymm 𝓘(ℝ, ℂ) e z v] = q * v := by
    have h3 := congr($(formInChart_mpullbackForm_dz hs hz) ![v])
    rw [formInChart_apply] at h3
    rw [hη]
    exact congrArg (q * ·) ((congrArg _ (funext (Fin.forall_fin_one.2 rfl))).trans h3)
  rw [formInChart_apply, wedge_apply]
  change dbar f (e.symm z) ![chartDerivSymm 𝓘(ℝ, ℂ) e z 1] *
    η (e.symm z) ![chartDerivSymm 𝓘(ℝ, ℂ) e z Complex.I] -
    dbar f (e.symm z) ![chartDerivSymm 𝓘(ℝ, ℂ) e z Complex.I] *
    η (e.symm z) ![chartDerivSymm 𝓘(ℝ, ℂ) e z 1] = _
  rw [h1, h1, h2, h2, map_one, Complex.conj_I]
  ring

/-- **The residue.** Let `f` be a smooth function that is `1` near `p`, with support in the open
subset `U` of the domain of a holomorphic chart `z`, let `k` be holomorphic on `U`, and let `η` be
the form `(k / (z - z(p))) dz` on `U` without `p`. Then `∫ ∂̄f ∧ η = -2πi k(p)`. The value of `η`
in `p` and its values outside of `U` do not matter. -/
theorem integral_dbar_wedge_div [CompactSpace M] [T2Space M]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M) {p : M} {f k : M → ℂ}
    {η : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} {U : Set M} (hU : IsOpen U)
    (hUe : U ⊆ e.source) (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) (h1 : ∀ᶠ x in 𝓝 p, f x = 1)
    (hs : tsupport f ⊆ U) (hk : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k U)
    (hη : ∀ x ∈ U, x ≠ p → η x =
      (k x / (e x - e p)) • mpullbackForm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (fun _ => dz) x) :
    integral (wedge (dbar f) η) = -(2 * Real.pi * Complex.I) * k p := by
  have hsm := isSmoothChart he
  have hse := hs.trans hUe
  have hp : p ∈ U := hs (subset_tsupport f (by simp [h1.self_of_nhds]))
  have hpe := hUe hp
  -- the equation of the integrands
  have h2 (z : ℂ) (hz : z ∈ e.target) (hzp : z ≠ e p) :
      formInChart 𝓘(ℝ, ℂ) e (wedge (dbar f) η) z ![1, Complex.I] =
        2 * Complex.I * (wirt (chartExt e f) z * ((k ∘ e.symm) z / (z - e p))) := by
    rw [wirt_congr (chartExt_eventuallyEq f hz)]
    by_cases hzU : e.symm z ∈ U
    · refine formInChart_wedge_apply he f hz ((hη _ hzU fun h => hzp ?_).trans ?_)
      · rw [← h, e.right_inv hz]
      · rw [e.right_inv hz]
        rfl
    · have h3 : e.symm z ∉ tsupport f := fun h => hzU (hs h)
      have h4 : f ∘ e.symm =ᶠ[𝓝 z] fun _ => 0 :=
        (e.continuousAt_symm hz).eventually (notMem_tsupport_iff_eventuallyEq.1 h3)
      rw [wirt_congr h4, wirt_const, zero_mul, mul_zero, formInChart_apply, wedge_apply,
        dbar_eq_zero_of_notMem_tsupport h3]
      simp
  have h5 : integral (wedge (dbar f) η) =
      ∫ z, 2 * Complex.I * (wirt (chartExt e f) z * ((k ∘ e.symm) z / (z - e p))) := by
    rw [integral_eq_setIntegral he fun x hx => ?_]
    · refine (setIntegral_congr_ae e.open_target.measurableSet ?_).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target) fun z hz => ?_)
      · filter_upwards [show ∀ᵐ z : ℂ, z ≠ e p from compl_mem_ae_iff.2 (measure_singleton _)]
          with z hz hz'
        exact h2 z hz' hz
      · rw [wirt_congr (g := fun _ => 0) (notMem_tsupport_iff_eventuallyEq.1
          (notMem_tsupport_chartExt hse hz)), wirt_const, zero_mul, mul_zero]
    · ext v
      rw [wedge_apply, dbar_eq_zero_of_notMem_tsupport fun h => hx (hse h)]
      simp
  have h6 : DifferentiableOn ℂ (k ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) :=
    (hk.comp (((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn one_ne_zero).mono
      inter_subset_left) fun _ hz => hz.2).differentiableOn
  have h7 : ∀ᶠ z in 𝓝 (e p), chartExt e f z = 1 := by
    have h8 := (e.continuousAt_symm (e.map_source hpe)).eventually
      (by rw [e.left_inv hpe]; exact h1)
    filter_upwards [chartExt_eventuallyEq f (e.map_source hpe), h8] with z hz hz'
    rw [hz]
    exact hz'
  have h9 := integral_fderiv_mul_div ((contDiff_chartExt hse hsm hf).of_le (by simp))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_image_tsupport hse)
      (support_chartExt_subset f)) h7 (e.isOpen_inter_preimage_symm hU)
    ((tsupport_chartExt_subset hse).trans fun z hz => by
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨e.map_source (hse hx), by rw [mem_preimage, e.left_inv (hse hx)]; exact hs hx⟩) h6
  rw [h5, integral_const_mul]
  refine (congrArg _ h9).trans ?_
  rw [Function.comp_apply, e.left_inv hpe]
  ring

end RiemannSurface
