import Geomlib.Analysis.GammaQuarter
import Geomlib.Analysis.MonotoneInverse
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!
# The coupling of four charged fields and conditional bounds for the constant `C`

Context (true and complete): mathematical physics (proton decay in M-theory on `G₂` manifolds).
Nothing here concerns cryptography or security.

Paper: `papers/proton-decay/proton-decay.tex`, the
conditional lower bounds for the constant `C` of the leading amplitude.

## Model

`K` is the Kähler potential of one charged field `Φ` as a function of `X = |Φ|²`. With `x = ln X`
it gives the moment map `μ = dK/dx` (`moment`), the metric `φ = d²K/dx²` (`metricPhi`) and the
coupling of four fields `κ = -½ d²φ/dμ²` (`coupling`). `K` is of class `C⁴` near the segment
`[0, X]`, `K_X(0) = 1`, and `dμ/dX > 0` on the segment (`IsPotentialOn`). Then
`κ(0) = -K_XX(0) = 2G`, and `C = G / (8π³)` in units `M₁₁ = 1` (`constC`).

## What is assumed

The bounds for `C` are conditional. Their hypotheses are
* (i) `AssumptionOne`: on the segment `κ` is largest at `Φ = 0`; or (i') `AssumptionOne'`: on the
  segment `-K_XX` is largest at `Φ = 0`;
* (ii) `HasSupergravityForm`: at the end point `X` of the segment, `μ` and `φ` have the values of
  eleven-dimensional supergravity.

`exists_conditional_at`, `exists_conditional` and `example_log` give potentials that satisfy the
hypotheses.

## Main statements

* `average_of_coupling`, `average_of_coupling_potential`: `(μ - φ)/μ² = ∫₀¹ 2(1 - t) κ(tμ) dt`;
  `exists_phi_of_moment`: `φ` is a function of `μ` of class `C²`, and `κ = -φ''/2`.
* `le_of_assumptionOne`, `le_of_assumptionOne'`: the bounds for `-K_XX(0)` from (i) and from (i');
  `AssumptionOne.assumptionOne'`: (i) with `κ ≥ 0` implies (i').
* `constC_ge`, `coefficient_bounds`: from (i), and (ii) at the best point (`best_point`),
  `C ≥ 0.3219 p^{4/3} / v`.
* `fibreP_eq_gamma`, `fibreP_bounds`: `p = π^{3/2} Γ(1/4) / (6 Γ(3/4)) = 2.745...`.
* `constC_cone_CP3`, `constC_cone_flag`, `constC_cones'`: the numbers for the two cones.
* `weak_bound_needs_metric`: the bound from (i') is false without the positive metric.
-/

open MeasureTheory Set Filter Real
open scoped Topology

noncomputable section

namespace Proton

/-! ### The metric on the space of values of one charged field

`K` is the Kähler potential as a function of `X = |Φ|²`, and `x = ln X`. -/

/-- `μ = dK/dx = X K_X`. -/
def moment (K : ℝ → ℝ) (X : ℝ) : ℝ := X * deriv K X

/-- `φ = d²K/dx² = X dμ/dX`. The metric is `φ |dΦ|²/|Φ|²`. -/
def metricPhi (K : ℝ → ℝ) (X : ℝ) : ℝ := X * deriv (moment K) X

/-- `κ = -½ d²φ/dμ²`, the coupling of four fields at the field value `X`. -/
def coupling (K : ℝ → ℝ) (X : ℝ) : ℝ :=
  -(deriv (fun Y => deriv (metricPhi K) Y / deriv (moment K) Y) X / deriv (moment K) X) / 2

/-- `C = G / (8π³)` in units `M₁₁ = 1`, with `2G = -K_XX(0)`. -/
def constC (K : ℝ → ℝ) : ℝ := -deriv (deriv K) 0 / (16 * π ^ 3)

/-- A Kähler potential on the field values `|Φ|² ≤ X`: smooth, with canonical kinetic term at
`Φ = 0`, and with a positive metric. -/
structure IsPotentialOn (K : ℝ → ℝ) (X : ℝ) : Prop where
  pos : 0 < X
  smooth : ∃ U, IsOpen U ∧ Icc 0 X ⊆ U ∧ ContDiffOn ℝ 4 K U
  deriv_zero : deriv K 0 = 1
  metric_pos : ∀ Y ∈ Icc 0 X, 0 < deriv (moment K) Y

section Calculus

variable {K : ℝ → ℝ} {U : Set ℝ}

private theorem contDiffOn_deriv (hU : IsOpen U) (hK : ContDiffOn ℝ 4 K U) :
    ContDiffOn ℝ 3 (deriv K) U := hK.deriv_of_isOpen hU (by norm_num)

private theorem contDiffOn_moment (hU : IsOpen U) (hK : ContDiffOn ℝ 4 K U) :
    ContDiffOn ℝ 3 (moment K) U := contDiffOn_id.mul (contDiffOn_deriv hU hK)

private theorem contDiffOn_metricPhi (hU : IsOpen U) (hK : ContDiffOn ℝ 4 K U) :
    ContDiffOn ℝ 2 (metricPhi K) U :=
  contDiffOn_id.mul ((contDiffOn_moment hU hK).deriv_of_isOpen hU (by norm_num))

/-- `dμ/dX = K_X + X K_XX`. -/
theorem hasDerivAt_moment (hU : IsOpen U) (hK : ContDiffOn ℝ 4 K U) {Y : ℝ} (hY : Y ∈ U) :
    HasDerivAt (moment K) (deriv K Y + Y * deriv (deriv K) Y) Y := by
  have h := ((contDiffOn_deriv hU hK).differentiableOn (by norm_num)).differentiableAt
    (hU.mem_nhds hY)
  exact ((hasDerivAt_id Y).mul h.hasDerivAt).congr_deriv (by simp)

/-- `dφ/dX = μ_X + X μ_XX`. -/
theorem hasDerivAt_metricPhi (hU : IsOpen U) (hK : ContDiffOn ℝ 4 K U) {Y : ℝ} (hY : Y ∈ U) :
    HasDerivAt (metricPhi K) (deriv (moment K) Y + Y * deriv (deriv (moment K)) Y) Y := by
  have h := (((contDiffOn_moment hU hK).deriv_of_isOpen (m := 2) hU
    (by norm_num)).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hY)
  exact ((hasDerivAt_id Y).mul h.hasDerivAt).congr_deriv (by simp)

/-- `μ - φ = -X² K_XX`. -/
theorem moment_sub_metricPhi (hU : IsOpen U) (hK : ContDiffOn ℝ 4 K U) {Y : ℝ} (hY : Y ∈ U) :
    moment K Y - metricPhi K Y = -Y ^ 2 * deriv (deriv K) Y := by
  rw [metricPhi, (hasDerivAt_moment hU hK hY).deriv, moment]
  ring

private theorem contDiffOn_quotient (hU : IsOpen U) (hK : ContDiffOn ℝ 4 K U)
    (h : ∀ Y ∈ U, 0 < deriv (moment K) Y) :
    ContDiffOn ℝ 1 (fun Y => deriv (metricPhi K) Y / deriv (moment K) Y) U :=
  ((contDiffOn_metricPhi hU hK).deriv_of_isOpen hU (by norm_num)).div
    ((contDiffOn_moment hU hK).deriv_of_isOpen hU (by norm_num)) fun Y hY => (h Y hY).ne'

/-- `d/dX (dφ/dμ) = -2 κ dμ/dX`. -/
private theorem hasDerivAt_quotient (hU : IsOpen U) (hK : ContDiffOn ℝ 4 K U)
    (h : ∀ Y ∈ U, 0 < deriv (moment K) Y) {Y : ℝ} (hY : Y ∈ U) :
    HasDerivAt (fun Y => deriv (metricPhi K) Y / deriv (moment K) Y)
      (-2 * coupling K Y * deriv (moment K) Y) Y := by
  have h1 := (((contDiffOn_quotient hU hK h).differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds hY)).hasDerivAt
  refine h1.congr_deriv ?_
  have h2 := (h Y hY).ne'
  rw [coupling]
  field_simp

private theorem continuousOn_coupling (hU : IsOpen U) (hK : ContDiffOn ℝ 4 K U)
    (h : ∀ Y ∈ U, 0 < deriv (moment K) Y) : ContinuousOn (coupling K) U :=
  ((((contDiffOn_quotient hU hK h).continuousOn_deriv_of_isOpen hU le_rfl).div
    ((contDiffOn_moment hU hK).continuousOn_deriv_of_isOpen hU (by norm_num))
    fun Y hY => (h Y hY).ne').neg).div_const 2

end Calculus

namespace IsPotentialOn

variable {K : ℝ → ℝ} {X : ℝ}

/-- The conditions hold on an open interval around `[0, X]`. -/
theorem exists_Ioo (hK : IsPotentialOn K X) : ∃ a b, a < 0 ∧ X < b ∧ ContDiffOn ℝ 4 K (Ioo a b) ∧
    ∀ Y ∈ Ioo a b, 0 < deriv (moment K) Y := by
  obtain ⟨U, hU, hXU, hKU⟩ := hK.smooth
  have hc : ContinuousOn (deriv (moment K)) U :=
    (contDiffOn_moment hU hKU).continuousOn_deriv_of_isOpen hU (by norm_num)
  have hO := hc.isOpen_inter_preimage hU (isOpen_Ioi (a := 0))
  obtain ⟨a, b, ha, hb, h⟩ := hO.exists_Ioo_of_Icc_subset hK.pos.le
    fun Y hY => ⟨hXU hY, hK.metric_pos Y hY⟩
  exact ⟨a, b, ha, hb, hKU.mono fun Y hY => (h hY).1, fun Y hY => (h hY).2⟩

/-- The conditions hold on every shorter segment. -/
theorem mono (hK : IsPotentialOn K X) {Y : ℝ} (h0 : 0 < Y) (hY : Y ≤ X) : IsPotentialOn K Y where
  pos := h0
  smooth := by
    obtain ⟨U, hU, hXU, hKU⟩ := hK.smooth
    exact ⟨U, hU, (Icc_subset_Icc_right hY).trans hXU, hKU⟩
  deriv_zero := hK.deriv_zero
  metric_pos := fun Z hZ => hK.metric_pos Z ⟨hZ.1, hZ.2.trans hY⟩

theorem strictMonoOn_moment (hK : IsPotentialOn K X) : StrictMonoOn (moment K) (Icc 0 X) := by
  obtain ⟨U, hU, hXU, hKU⟩ := hK.smooth
  exact strictMonoOn_of_deriv_pos (convex_Icc 0 X)
    ((contDiffOn_moment hU hKU).continuousOn.mono hXU)
    fun Y hY => hK.metric_pos Y (interior_subset hY)

theorem moment_pos (hK : IsPotentialOn K X) : 0 < moment K X := by
  have h := hK.strictMonoOn_moment (left_mem_Icc.2 hK.pos.le) (right_mem_Icc.2 hK.pos.le) hK.pos
  simpa [moment] using h

theorem metricPhi_pos (hK : IsPotentialOn K X) : 0 < metricPhi K X :=
  mul_pos hK.pos (hK.metric_pos X (right_mem_Icc.2 hK.pos.le))

end IsPotentialOn

/-- At `Φ = 0` the coupling is `2G = -K_XX(0)`. -/
theorem coupling_zero {K : ℝ → ℝ} {X : ℝ} (hK : IsPotentialOn K X) :
    coupling K 0 = -deriv (deriv K) 0 := by
  obtain ⟨a, b, ha, hb, hKU, hm⟩ := hK.exists_Ioo
  have h0 : (0 : ℝ) ∈ Ioo a b := ⟨ha, hK.pos.trans hb⟩
  have hU : IsOpen (Ioo a b) := isOpen_Ioo
  have h1 : deriv (moment K) 0 = 1 := by
    simp [(hasDerivAt_moment hU hKU h0).deriv, hK.deriv_zero]
  have hd : ContDiffOn ℝ 2 (deriv (moment K)) (Ioo a b) :=
    (contDiffOn_moment hU hKU).deriv_of_isOpen hU (by norm_num)
  have hdd : ContDiffOn ℝ 1 (deriv (deriv (moment K))) (Ioo a b) :=
    hd.deriv_of_isOpen hU (by norm_num)
  have h2 : deriv (deriv (moment K)) 0 = 2 * deriv (deriv K) 0 := by
    have e : deriv (moment K) =ᶠ[𝓝 0] fun Y => deriv K Y + Y * deriv (deriv K) Y :=
      eventually_of_mem (hU.mem_nhds h0) fun Y hY => (hasDerivAt_moment hU hKU hY).deriv
    have h3 := contDiffOn_deriv hU hKU
    have h4 := ((h3.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds h0)).hasDerivAt
    have h5 := (((h3.deriv_of_isOpen (m := 2) hU (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hU.mem_nhds h0)).hasDerivAt
    have h6 := h4.add ((hasDerivAt_id (0 : ℝ)).mul h5)
    rw [e.deriv_eq]
    refine h6.deriv.trans ?_
    simp
    ring
  have h3 : (fun Y => deriv (metricPhi K) Y / deriv (moment K) Y) =ᶠ[𝓝 0]
      fun Y => 1 + Y * (deriv (deriv (moment K)) Y / deriv (moment K) Y) :=
    eventually_of_mem (hU.mem_nhds h0) fun Y hY => by
      have := (hm Y hY).ne'
      simp only [(hasDerivAt_metricPhi hU hKU hY).deriv]
      field_simp
  have h4 := (((hdd.div (hd.of_le (by norm_num)) fun Y hY => (hm Y hY).ne').differentiableOn
    one_ne_zero).differentiableAt (hU.mem_nhds h0)).hasDerivAt
  have h5 := ((hasDerivAt_id (0 : ℝ)).mul h4).const_add 1
  rw [coupling, h3.deriv_eq, h1]
  have h6 := h5.deriv
  simp only [id_eq, zero_mul, add_zero, one_mul, Pi.div_apply, h1, h2, div_one] at h6
  rw [show (fun Y => 1 + Y * (deriv (deriv (moment K)) Y / deriv (moment K) Y)) =
    fun x => 1 + (id * (deriv (deriv (moment K)) / deriv (moment K)) : ℝ → ℝ) x from rfl, h6]
  ring

/-- **The exact average**, for a function `φ` of `μ`. -/
theorem average_of_coupling {φ : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hφ : ContDiffOn ℝ 2 φ (Icc 0 m))
    (h0 : φ 0 = 0) (h1 : derivWithin φ (Icc 0 m) 0 = 1) :
    (m - φ m) / m ^ 2 =
      ∫ t in (0 : ℝ)..1, 2 * (1 - t) * (-iteratedDerivWithin 2 φ (Icc 0 m) (t * m) / 2) := by
  have h := taylor_integral_remainder (f := φ) (x₀ := 0) (x := m) (n := 1)
    (by rw [uIcc_of_le hm.le]; exact_mod_cast hφ)
  rw [uIcc_of_le hm.le, taylorWithinEval_succ, taylor_within_zero_eval, h0,
    iteratedDerivWithin_one, h1] at h
  have h2 := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
    (fun s => (m - s) * iteratedDerivWithin 2 φ (Icc 0 m) s) hm.ne'
  have h3 : ∫ t in (0 : ℝ)..1, 2 * (1 - t) * (-iteratedDerivWithin 2 φ (Icc 0 m) (t * m) / 2) =
      -(1 / m) * ∫ t in (0 : ℝ)..1,
        (m - t * m) * iteratedDerivWithin 2 φ (Icc 0 m) (t * m) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    field_simp
  rw [h3, h2]
  norm_num at h ⊢
  rw [← h]
  field_simp
  ring

/-- `φ` as a function of `μ`: it exists, it is of class `C²`, and `κ = -φ''/2`. -/
theorem exists_phi_of_moment {K : ℝ → ℝ} {X : ℝ} (hK : IsPotentialOn K X) :
    BijOn (moment K) (Icc 0 X) (Icc 0 (moment K X)) ∧
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Icc 0 (moment K X)) ∧ φ 0 = 0 ∧
      derivWithin φ (Icc 0 (moment K X)) 0 = 1 ∧ ∀ Y ∈ Icc 0 X, φ (moment K Y) = metricPhi K Y ∧
        -iteratedDerivWithin 2 φ (Icc 0 (moment K X)) (moment K Y) / 2 = coupling K Y := by
  obtain ⟨a, b, ha, hb, hKU, hm⟩ := hK.exists_Ioo
  have hU : IsOpen (Ioo a b) := isOpen_Ioo
  have hXU : Icc 0 X ⊆ Ioo a b := fun Y hY => ⟨ha.trans_le hY.1, hY.2.trans_lt hb⟩
  have hμ := contDiffOn_moment hU hKU
  have hμ0 : moment K 0 = 0 := by simp [moment]
  have hs := hK.strictMonoOn_moment
  have hbij : BijOn (moment K) (Icc 0 X) (Icc 0 (moment K X)) := by
    refine ⟨fun Y hY => ?_, hs.injOn, ?_⟩
    · have h1 := hs.monotoneOn (left_mem_Icc.2 hK.pos.le) hY hY.1
      have h2 := hs.monotoneOn hY (right_mem_Icc.2 hK.pos.le) hY.2
      exact ⟨hμ0 ▸ h1, h2⟩
    · have h := intermediate_value_Icc hK.pos.le (hμ.continuousOn.mono hXU)
      rwa [hμ0] at h
  refine ⟨hbij, ?_⟩
  obtain ⟨g, hg, hS, hgS⟩ := hμ.exists_leftInverse_of_deriv_pos (by norm_num) hm
  have hφS : ContDiffOn ℝ 2 (metricPhi K ∘ g) (moment K '' Ioo a b) := by
    refine (contDiffOn_metricPhi hU hKU).comp (hgS.of_le (by norm_num)) ?_
    rintro _ ⟨Y, hY, rfl⟩
    exact (hg Y hY).symm ▸ hY
  have hsub : Icc 0 (moment K X) ⊆ moment K '' Ioo a b := by
    rw [← hbij.image_eq]
    exact image_mono hXU
  have hu : UniqueDiffOn ℝ (Icc 0 (moment K X)) := uniqueDiffOn_Icc hK.moment_pos
  have hφ : ∀ Y ∈ Ioo a b, (metricPhi K ∘ g) (moment K Y) = metricPhi K Y := fun Y hY => by
    simp [hg Y hY]
  -- the chain rule for a function of `μ`
  have chain : ∀ (F G : ℝ → ℝ), (∀ Y ∈ Ioo a b, F (moment K Y) = G Y) →
      DifferentiableOn ℝ F (moment K '' Ioo a b) → ∀ Y ∈ Ioo a b,
      deriv F (moment K Y) = deriv G Y / deriv (moment K) Y := by
    intro F G hFG hF Y hY
    have h1 := (hF.differentiableAt (hS.mem_nhds (mem_image_of_mem _ hY))).hasDerivAt
    have h2 := ((hμ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hY)).hasDerivAt
    have e : F ∘ moment K =ᶠ[𝓝 Y] G := eventually_of_mem (hU.mem_nhds hY) hFG
    rw [← e.deriv_eq, (h1.comp Y h2).deriv, mul_div_cancel_right₀ _ (hm Y hY).ne']
  have hd1 := chain _ _ hφ (hφS.differentiableOn (by norm_num))
  have hd2 := chain _ _ hd1
    ((hφS.deriv_of_isOpen (m := 1) hS (by norm_num)).differentiableOn one_ne_zero)
  have h0 : (0 : ℝ) ∈ Ioo a b := hXU (left_mem_Icc.2 hK.pos.le)
  refine ⟨metricPhi K ∘ g, hφS.mono hsub, ?_, ?_, fun Y hY => ⟨hφ Y (hXU hY), ?_⟩⟩
  · have h := hφ 0 h0
    rw [hμ0] at h
    rw [h]
    simp [metricPhi]
  · have h1 := hd1 0 h0
    rw [hμ0] at h1
    have h2 : (0 : ℝ) ∈ Icc 0 (moment K X) := left_mem_Icc.2 hK.moment_pos.le
    rw [((hφS.differentiableOn (by norm_num)).differentiableAt
      (hS.mem_nhds (hsub h2))).derivWithin (hu 0 h2), h1, (hasDerivAt_metricPhi hU hKU h0).deriv,
      zero_mul, add_zero, div_self (hm 0 h0).ne']
  · have h1 : moment K Y ∈ Icc 0 (moment K X) := hbij.mapsTo hY
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hφS.contDiffAt (hS.mem_nhds (hsub h1))) h1,
      iteratedDeriv_succ, iteratedDeriv_one, hd2 Y (hXU hY), coupling]

/-- **The exact average**, for a Kähler potential, with the field value as the variable. -/
theorem average_of_coupling_potential {K : ℝ → ℝ} {X : ℝ} (hK : IsPotentialOn K X) :
    (moment K X - metricPhi K X) / moment K X ^ 2 =
      2 / moment K X ^ 2 *
        ∫ Y in (0 : ℝ)..X, (moment K X - moment K Y) * coupling K Y * deriv (moment K) Y := by
  obtain ⟨a, b, ha, hb, hKU, hm⟩ := hK.exists_Ioo
  have hU : IsOpen (Ioo a b) := isOpen_Ioo
  have hXU : uIcc 0 X ⊆ Ioo a b := by
    rw [uIcc_of_le hK.pos.le]
    exact fun Y hY => ⟨ha.trans_le hY.1, hY.2.trans_lt hb⟩
  have hμ := contDiffOn_moment hU hKU
  have hμ' : ContinuousOn (deriv (moment K)) (uIcc 0 X) :=
    (hμ.continuousOn_deriv_of_isOpen hU (by norm_num)).mono hXU
  have hκ : ContinuousOn (coupling K) (uIcc 0 X) := (continuousOn_coupling hU hKU hm).mono hXU
  have h1 : ∀ Y ∈ uIcc 0 X, HasDerivAt (fun Y => moment K X - moment K Y)
      (-deriv (moment K) Y) Y := fun Y hY =>
    (((hμ.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds (hXU hY))).hasDerivAt).const_sub _
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul h1
    (fun Y hY => hasDerivAt_quotient hU hKU hm (hXU hY)) hμ'.neg.intervalIntegrable
    ((continuousOn_const.mul hκ).mul hμ').intervalIntegrable
  have h3 : ∫ Y in (0 : ℝ)..X, -deriv (moment K) Y *
      (deriv (metricPhi K) Y / deriv (moment K) Y) = -metricPhi K X := by
    have h4 : ∀ Y ∈ uIcc 0 X, HasDerivAt (metricPhi K) (deriv (metricPhi K) Y) Y := fun Y hY =>
      (((contDiffOn_metricPhi hU hKU).differentiableOn (by norm_num)).differentiableAt
        (hU.mem_nhds (hXU hY))).hasDerivAt
    have h5 : ContinuousOn (deriv (metricPhi K)) (uIcc 0 X) :=
      ((contDiffOn_metricPhi hU hKU).continuousOn_deriv_of_isOpen hU (by norm_num)).mono hXU
    have h6 := intervalIntegral.integral_eq_sub_of_hasDerivAt h4 h5.intervalIntegrable
    rw [show metricPhi K 0 = 0 by simp [metricPhi], sub_zero] at h6
    rw [← h6, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun Y hY => ?_
    have := (hm Y (hXU hY)).ne'
    field_simp
  have h0 : (0 : ℝ) ∈ Ioo a b := hXU left_mem_uIcc
  have h4 : ∫ Y in (0 : ℝ)..X, (moment K X - moment K Y) *
      (-2 * coupling K Y * deriv (moment K) Y) =
      -2 * ∫ Y in (0 : ℝ)..X, (moment K X - moment K Y) * coupling K Y * deriv (moment K) Y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun Y _ => ?_
    ring
  rw [h3, h4, (hasDerivAt_metricPhi hU hKU h0).deriv, zero_mul, add_zero,
    div_self (hm 0 h0).ne', show moment K 0 = 0 by simp [moment]] at h2
  rw [div_mul_eq_mul_div]
  congr 1
  linarith

/-- Assumption (i): up to the field value `X` the coupling is largest at `Φ = 0`. -/
def AssumptionOne (K : ℝ → ℝ) (X : ℝ) : Prop := ∀ Y ∈ Icc 0 X, coupling K Y ≤ coupling K 0

/-- Assumption (i'): up to the field value `X` the number `-K_XX` is largest at `Φ = 0`. -/
def AssumptionOne' (K : ℝ → ℝ) (X : ℝ) : Prop :=
  ∀ Y ∈ Icc 0 X, -deriv (deriv K) Y ≤ -deriv (deriv K) 0

private theorem intervalIntegrable_average {K : ℝ → ℝ} {X : ℝ} (hK : IsPotentialOn K X) :
    IntervalIntegrable (fun Y => (moment K X - moment K Y) * coupling K Y * deriv (moment K) Y)
      volume 0 X := by
  obtain ⟨a, b, ha, hb, hKU, hm⟩ := hK.exists_Ioo
  have hU : IsOpen (Ioo a b) := isOpen_Ioo
  have hXU : uIcc 0 X ⊆ Ioo a b := by
    rw [uIcc_of_le hK.pos.le]
    exact fun Y hY => ⟨ha.trans_le hY.1, hY.2.trans_lt hb⟩
  have hμ := contDiffOn_moment hU hKU
  exact (((continuousOn_const.sub hμ.continuousOn).mul (continuousOn_coupling hU hKU hm)).mul
    (hμ.continuousOn_deriv_of_isOpen hU (by norm_num))).mono hXU |>.intervalIntegrable

/-- `∫ (μ(X) - μ) dμ = μ(X)²/2`. -/
private theorem integral_moment_sub {K : ℝ → ℝ} {X : ℝ} (hK : IsPotentialOn K X) :
    IntervalIntegrable (fun Y => (moment K X - moment K Y) * deriv (moment K) Y) volume 0 X ∧
    ∫ Y in (0 : ℝ)..X, (moment K X - moment K Y) * deriv (moment K) Y = moment K X ^ 2 / 2 := by
  obtain ⟨a, b, ha, hb, hKU, hm⟩ := hK.exists_Ioo
  have hU : IsOpen (Ioo a b) := isOpen_Ioo
  have hXU : uIcc 0 X ⊆ Ioo a b := by
    rw [uIcc_of_le hK.pos.le]
    exact fun Y hY => ⟨ha.trans_le hY.1, hY.2.trans_lt hb⟩
  have hμ := contDiffOn_moment hU hKU
  have hi : IntervalIntegrable (fun Y => (moment K X - moment K Y) * deriv (moment K) Y)
      volume 0 X := (((continuousOn_const.sub hμ.continuousOn).mul
    (hμ.continuousOn_deriv_of_isOpen hU (by norm_num))).mono hXU).intervalIntegrable
  refine ⟨hi, ?_⟩
  have h : ∀ Y ∈ uIcc 0 X, HasDerivAt (fun Y => -(moment K X - moment K Y) ^ 2 / 2)
      ((moment K X - moment K Y) * deriv (moment K) Y) Y := fun Y hY => by
    have h1 := ((hμ.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds (hXU hY))).hasDerivAt
    refine ((((h1.const_sub (moment K X)).pow 2).neg).div_const 2).congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hi, show moment K 0 = 0 by simp [moment]]
  ring

private theorem moment_mem {K : ℝ → ℝ} {X : ℝ} (hK : IsPotentialOn K X) {Y : ℝ}
    (hY : Y ∈ Icc 0 X) : 0 ≤ (moment K X - moment K Y) * deriv (moment K) Y :=
  mul_nonneg (sub_nonneg.2
    (hK.strictMonoOn_moment.monotoneOn hY (right_mem_Icc.2 hK.pos.le) hY.2))
    (hK.metric_pos Y hY).le

/-- If the coupling is largest at `Φ = 0`, then `(μ - φ)/μ² ≤ -K_XX(0)`. -/
theorem le_of_assumptionOne {K : ℝ → ℝ} {X : ℝ} (hK : IsPotentialOn K X)
    (hi : AssumptionOne K X) :
    (moment K X - metricPhi K X) / moment K X ^ 2 ≤ -deriv (deriv K) 0 := by
  have h0 := hK.moment_pos
  have h1 : ∫ Y in (0 : ℝ)..X, (moment K X - moment K Y) * coupling K Y * deriv (moment K) Y ≤
      ∫ Y in (0 : ℝ)..X, coupling K 0 * ((moment K X - moment K Y) * deriv (moment K) Y) := by
    refine intervalIntegral.integral_mono_on hK.pos.le (intervalIntegrable_average hK)
      ((integral_moment_sub hK).1.const_mul _) fun Y hY => ?_
    have h2 := mul_le_mul_of_nonneg_right (hi Y hY) (moment_mem hK hY)
    linarith
  rw [intervalIntegral.integral_const_mul, (integral_moment_sub hK).2, coupling_zero hK] at h1
  rw [average_of_coupling_potential hK, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **(i) with `κ ≥ 0` implies (i').** -/
theorem AssumptionOne.assumptionOne' {K : ℝ → ℝ} {X : ℝ} (hK : IsPotentialOn K X)
    (hi : AssumptionOne K X) (h0 : ∀ Y ∈ Icc 0 X, 0 ≤ coupling K Y) : AssumptionOne' K X := by
  obtain ⟨U, hU, hXU, hKU⟩ := hK.smooth
  have key : ∀ Y ∈ Ioc 0 X, 0 ≤ -deriv (deriv K) Y ∧
      -deriv (deriv K) Y ≤ -deriv (deriv K) 0 * deriv K Y ^ 2 := by
    intro Y hY
    have hKY := hK.mono hY.1 hY.2
    have hm := hKY.moment_pos
    have hsub : Icc 0 Y ⊆ Icc 0 X := Icc_subset_Icc_right hY.2
    have h1 := le_of_assumptionOne hKY fun Z hZ => hi Z (hsub hZ)
    have h2 : 0 ≤ (moment K Y - metricPhi K Y) / moment K Y ^ 2 := by
      rw [average_of_coupling_potential hKY]
      refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hY.1.le fun Z hZ => ?_)
      have h3 := mul_nonneg (h0 Z (hsub hZ)) (moment_mem hKY hZ)
      linarith
    have hYp : 0 < Y ^ 2 := pow_pos hY.1 2
    have h4 : (moment K Y - metricPhi K Y) / moment K Y ^ 2 =
        -deriv (deriv K) Y / deriv K Y ^ 2 := by
      have h5 : deriv K Y ≠ 0 := fun h => hm.ne' (by simp [moment, h])
      have h6 := hY.1.ne'
      rw [moment_sub_metricPhi hU hKU (hXU ⟨hY.1.le, hY.2⟩), moment]
      field_simp
    have h5 : 0 < deriv K Y ^ 2 := by
      have h5 : deriv K Y ≠ 0 := fun h => hm.ne' (by simp [moment, h])
      positivity
    rw [h4] at h1 h2
    exact ⟨by simpa using (le_div_iff₀ h5).1 h2, (div_le_iff₀ h5).1 h1⟩
  have hc := contDiffOn_deriv hU hKU
  have hanti : AntitoneOn (deriv K) (Icc 0 X) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 X) (hc.continuousOn.mono hXU)
      ((hc.differentiableOn (by norm_num)).mono (interior_subset.trans hXU)) fun Y hY => by
        rw [interior_Icc] at hY
        linarith [(key Y ⟨hY.1, hY.2.le⟩).1]
  intro Y hY
  rcases hY.1.eq_or_lt with rfl | hYp
  · exact le_rfl
  have h1 := key Y ⟨hYp, hY.2⟩
  have h2 : deriv K Y ≤ 1 := hK.deriv_zero ▸ hanti (left_mem_Icc.2 hK.pos.le) hY hY.1
  have h3 : 0 < deriv K Y := pos_of_mul_pos_right (hK.mono hYp hY.2).moment_pos hYp.le
  have h4 : 0 ≤ -deriv (deriv K) 0 :=
    coupling_zero hK ▸ h0 0 (left_mem_Icc.2 hK.pos.le)
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) h3.le h2) h4, h1.2]

/-- **The weaker assumption.** If `-K_XX` is largest at `Φ = 0`, then with `q = φ/μ ≤ 1` at one
point `(1 - q)/(μ (2 - q)²) ≤ -K_XX(0)`. -/
theorem le_of_assumptionOne' {K : ℝ → ℝ} {X : ℝ} (hK : IsPotentialOn K X)
    (hi : AssumptionOne' K X) (hq : metricPhi K X ≤ moment K X) :
    (1 - metricPhi K X / moment K X) /
      (moment K X * (2 - metricPhi K X / moment K X) ^ 2) ≤ -deriv (deriv K) 0 := by
  obtain ⟨U, hU, hXU, hKU⟩ := hK.smooth
  have hX := hK.pos
  have hXm : X ∈ Icc 0 X := right_mem_Icc.2 hX.le
  have hm := hK.moment_pos
  have hφ := hK.metricPhi_pos
  have hA := moment_sub_metricPhi hU hKU (hXU hXm)
  have hAg := hi X hXm
  have hc := contDiffOn_deriv hU hKU
  -- the lower bound for `μ`
  have hlow : ∀ Y ∈ Icc 0 X, Y - -deriv (deriv K) 0 * Y ^ 2 ≤ moment K Y := by
    have hmono : MonotoneOn (fun Y => deriv K Y + -deriv (deriv K) 0 * Y) (Icc 0 X) := by
      have hd : ∀ Y ∈ Icc 0 X, HasDerivAt (fun Y => deriv K Y + -deriv (deriv K) 0 * Y)
          (deriv (deriv K) Y + -deriv (deriv K) 0 * 1) Y := fun Y hY =>
        ((hc.differentiableOn (by norm_num)).differentiableAt
          (hU.mem_nhds (hXU hY))).hasDerivAt.add ((hasDerivAt_id Y).const_mul _)
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 X)
        (fun Y hY => (hd Y hY).continuousAt.continuousWithinAt)
        (fun Y hY => (hd Y (interior_subset hY)).differentiableAt.differentiableWithinAt)
        fun Y hY => ?_
      rw [(hd Y (interior_subset hY)).deriv]
      linarith [hi Y (interior_subset hY)]
    intro Y hY
    have h := hmono (left_mem_Icc.2 hX.le) hY hY.1
    simp only [mul_zero, add_zero, hK.deriv_zero] at h
    have h2 := mul_le_mul_of_nonneg_left h hY.1
    rw [moment]
    linarith
  set g := -deriv (deriv K) 0 with hg
  set m := moment K X
  set f := metricPhi K X
  have hAy : m - f ≤ g * X ^ 2 := by
    rw [hA]
    have := mul_le_mul_of_nonneg_right hAg (sq_nonneg X)
    linarith
  have hlhs : (1 - f / m) / (m * (2 - f / m) ^ 2) = (m - f) / (m + (m - f)) ^ 2 := by
    have h1 : m + (m - f) ≠ 0 := by linarith
    have h2 : 2 - f / m ≠ 0 := by
      have : f / m ≤ 1 := (div_le_one hm).2 hq
      linarith
    have h3 : m * 2 - f ≠ 0 := by linarith
    field_simp
    ring
  have hden : 0 < (m + (m - f)) ^ 2 := by
    have : 0 < m + (m - f) := by linarith
    positivity
  rw [hlhs, div_le_iff₀ hden]
  have hX2 : 0 < X ^ 2 := by positivity
  have hg0 : 0 ≤ g := nonneg_of_mul_nonneg_left (by linarith) hX2
  have hXy := hlow X hXm
  rcases le_total (g * X ^ 2) m with hy | hy
  · -- `A ≤ y ≤ μ` and `X ≤ μ + y`
    have h1 : X ^ 2 ≤ (m + g * X ^ 2) ^ 2 := by
      refine pow_le_pow_left₀ hX.le ?_ 2
      linarith
    have h2 : (m - f) * (m + g * X ^ 2) ^ 2 ≤ g * X ^ 2 * (m + (m - f)) ^ 2 := by
      have h3 : 0 ≤ (g * X ^ 2 - (m - f)) * (m ^ 2 - (m - f) * (g * X ^ 2)) := by
        refine mul_nonneg (by linarith) ?_
        nlinarith [mul_le_mul (show m - f ≤ m by linarith) hy (by positivity) hm.le]
      linarith
    have h4 : (m - f) * X ^ 2 ≤ g * X ^ 2 * (m + (m - f)) ^ 2 :=
      (mul_le_mul_of_nonneg_left h1 (by linarith)).trans h2
    have h5 : (m - f) * X ^ 2 ≤ (g * (m + (m - f)) ^ 2) * X ^ 2 := by linarith
    exact le_of_mul_le_mul_right h5 hX2
  · -- `μ ≥ 1/(4g)`
    have hgX : 1 ≤ 2 * g * X := by
      have h1 : X * 1 ≤ X * (2 * g * X) := by linarith
      exact le_of_mul_le_mul_left h1 hX
    have hgp : 0 < g := by
      rcases hg0.eq_or_lt with h | h
      · rw [← h] at hgX
        norm_num at hgX
      · exact h
    have hZ : 1 / (2 * g) ∈ Icc 0 X := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h1 := (hlow _ hZ).trans (hK.strictMonoOn_moment.monotoneOn hZ hXm hZ.2)
    have h2 : 1 / (2 * g) - g * (1 / (2 * g)) ^ 2 = 1 / (4 * g) := by
      field_simp
      norm_num
    rw [h2, div_le_iff₀ (by positivity)] at h1
    change 1 ≤ m * (4 * g) at h1
    have h3 : 4 * m * (m - f) ≤ (m + (m - f)) ^ 2 := by nlinarith [sq_nonneg (m - (m - f))]
    have h4 : (m - f) * 1 ≤ (m - f) * (m * (4 * g)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h3 hg0]

/-! ### The form of `φ` in eleven-dimensional supergravity -/

/-- Assumption (ii) at the field value `X`, for the cone whose 4-cycle has the volume `v r⁴` and
whose fibre has the regularised volume `-p r³`: with `T_{M2} = (2π)⁻²`, `T_{M5} = (2π)⁻⁵`,
`x = 2 T_{M2} p r³` and `μ = T_{M5} v r⁴ / 2π` one has `φ = (4/3) μ / x`. -/
structure HasSupergravityForm (K : ℝ → ℝ) (X v p r : ℝ) : Prop where
  moment_eq : moment K X = v * r ^ 4 / (2 * π) ^ 6
  phi_eq : metricPhi K X = 4 / 3 * moment K X / (2 * p * r ^ 3 / (2 * π) ^ 2)

/-- The bound that (i) and (ii) give at the size `r`. -/
theorem constC_ge_at {K : ℝ → ℝ} {X v p r : ℝ} (hK : IsPotentialOn K X) (hi : AssumptionOne K X)
    (_hv : 0 < v) (hp : 0 < p) (hr : 0 < r) (hii : HasSupergravityForm K X v p r) :
    (1 - 4 / 3 / (2 * p * r ^ 3 / (2 * π) ^ 2)) / (v * r ^ 4 / (2 * π) ^ 6) / (16 * π ^ 3) ≤
      constC K := by
  have h := le_of_assumptionOne hK hi
  have hm := hK.moment_pos
  have hx : 0 < 2 * p * r ^ 3 / (2 * π) ^ 2 := by positivity
  rw [constC]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← hii.moment_eq]
  refine le_trans (le_of_eq ?_) h
  rw [hii.phi_eq]
  generalize 2 * p * r ^ 3 / (2 * π) ^ 2 = x at hx ⊢
  field_simp

/-- The best point is `x = 2 p r³ / (2π)² = 7/3`. -/
theorem best_point {x : ℝ} (hx : 0 < x) :
    (1 - 4 / 3 / x) / x ^ (4 / 3 : ℝ) ≤ 3 / 7 * (3 / 7 : ℝ) ^ (4 / 3 : ℝ) := by
  -- `w³ = 7 / (3 x)`
  obtain ⟨w, hw, hwx⟩ : ∃ w : ℝ, 0 < w ∧ w ^ 3 = 7 / 3 / x :=
    ⟨(7 / 3 / x) ^ (1 / 3 : ℝ), by positivity, by
      rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num⟩
  have h1 : (7 / 3 / x) ^ (4 / 3 : ℝ) = w ^ 4 := by
    rw [← hwx, ← rpow_natCast, ← rpow_mul hw.le, ← rpow_natCast]
    norm_num
  have h2 : 1 / x ^ (4 / 3 : ℝ) = w ^ 4 * (3 / 7 : ℝ) ^ (4 / 3 : ℝ) := by
    rw [← h1, ← mul_rpow (by positivity) (by norm_num), one_div, ← inv_rpow hx.le]
    congr 1
    field_simp
  have h3 : 4 / 3 / x = 4 / 7 * w ^ 3 := by
    rw [hwx]
    field_simp
  rw [div_eq_mul_one_div, h2, h3, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h4 : 0 ≤ (w - 1) ^ 2 * (4 * w ^ 5 + 8 * w ^ 4 + 12 * w ^ 3 + 9 * w ^ 2 + 6 * w + 3) := by
    positivity
  nlinarith

/-- `r⁴ x^{-4/3} 2^{5/3} π^{1/3} p^{4/3} = 8 π³` if `2 p r³ / (2π)² = x`. -/
private theorem pow_four_mul {p r x : ℝ} (hp : 0 < p) (hr : 0 < r) (hx0 : 0 < x)
    (hx : 2 * p * r ^ 3 / (2 * π) ^ 2 = x) :
    r ^ 4 * ((1 / x) ^ (4 / 3 : ℝ) * 2 ^ (5 / 3 : ℝ) * π ^ (1 / 3 : ℝ) * p ^ (4 / 3 : ℝ)) =
      8 * π ^ 3 := by
  have h1 : r ^ 4 = (r ^ 3) ^ (4 / 3 : ℝ) := by
    rw [← rpow_natCast r 3, ← rpow_mul hr.le, ← rpow_natCast]
    norm_num
  have h2 : r ^ 3 * (1 / x) * p = 2 * π ^ 2 := by
    rw [← hx]
    field_simp
  have h3 : (2 : ℝ) ^ (4 / 3 : ℝ) * 2 ^ (5 / 3 : ℝ) = 8 := by
    rw [← rpow_add two_pos, show (4 / 3 : ℝ) + 5 / 3 = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
    norm_num
  have h4 : (π ^ 2) ^ (4 / 3 : ℝ) * π ^ (1 / 3 : ℝ) = π ^ 3 := by
    rw [← rpow_natCast π 2, ← rpow_mul pi_pos.le, ← rpow_add pi_pos, ← rpow_natCast]
    norm_num
  calc _ = ((r ^ 3) ^ (4 / 3 : ℝ) * (1 / x) ^ (4 / 3 : ℝ) * p ^ (4 / 3 : ℝ)) *
        2 ^ (5 / 3 : ℝ) * π ^ (1 / 3 : ℝ) := by rw [h1]; ring
    _ = (2 * π ^ 2) ^ (4 / 3 : ℝ) * 2 ^ (5 / 3 : ℝ) * π ^ (1 / 3 : ℝ) := by
      rw [← mul_rpow (by positivity) (by positivity), ← mul_rpow (by positivity) hp.le, h2]
    _ = (2 ^ (4 / 3 : ℝ) * 2 ^ (5 / 3 : ℝ)) * ((π ^ 2) ^ (4 / 3 : ℝ) * π ^ (1 / 3 : ℝ)) := by
      rw [mul_rpow (by norm_num) (by positivity)]
      ring
    _ = 8 * π ^ 3 := by rw [h3, h4]

/-- **The conditional bound**: (i), and (ii) at the point `x = 7/3`. -/
theorem constC_ge {K : ℝ → ℝ} {X v p r : ℝ} (hK : IsPotentialOn K X) (hi : AssumptionOne K X)
    (hv : 0 < v) (hp : 0 < p) (hr : 0 < r) (hii : HasSupergravityForm K X v p r)
    (hx : 2 * p * r ^ 3 / (2 * π) ^ 2 = 7 / 3) :
    3 / 14 * (3 / 7 : ℝ) ^ (4 / 3 : ℝ) * 2 ^ (5 / 3 : ℝ) * π ^ (1 / 3 : ℝ) *
      (p ^ (4 / 3 : ℝ) / v) ≤ constC K := by
  have h := constC_ge_at hK hi hv hp hr hii
  have e := pow_four_mul hp hr (by norm_num) hx
  rw [show (1 : ℝ) / (7 / 3) = 3 / 7 by norm_num] at e
  rw [hx] at h
  refine le_trans (le_of_eq ?_) h
  set E := (3 / 7 : ℝ) ^ (4 / 3 : ℝ) * 2 ^ (5 / 3 : ℝ) * π ^ (1 / 3 : ℝ) * p ^ (4 / 3 : ℝ) with hE
  have h1 : E = 8 * π ^ 3 / r ^ 4 := by
    rw [eq_div_iff (by positivity), ← e]
    ring
  calc _ = 3 / 14 * E / v := by rw [hE]; ring
    _ = _ := by
      rw [h1]
      field_simp
      norm_num

/-- The number in front of `p^{4/3} / v` is `0.3219...`. -/
theorem coefficient_bounds :
    3 / 14 * (3 / 7 : ℝ) ^ (4 / 3 : ℝ) * 2 ^ (5 / 3 : ℝ) * π ^ (1 / 3 : ℝ) ∈
      Ioo (0.3219 : ℝ) 0.322 := by
  have e : (3 / 14 * (3 / 7 : ℝ) ^ (4 / 3 : ℝ) * 2 ^ (5 / 3 : ℝ) * π ^ (1 / 3 : ℝ)) ^ 3 =
      (3 / 14) ^ 3 * (3 / 7) ^ 4 * 2 ^ 5 * π := by
    rw [mul_pow, mul_pow, mul_pow, ← rpow_natCast ((3 / 7 : ℝ) ^ (4 / 3 : ℝ)),
      ← rpow_natCast ((2 : ℝ) ^ (5 / 3 : ℝ)), ← rpow_natCast (π ^ (1 / 3 : ℝ)),
      ← rpow_mul (by norm_num), ← rpow_mul (by norm_num), ← rpow_mul pi_pos.le]
    norm_num
  constructor
  · refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [e]
    linarith [pi_gt_d6]
  · refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [e]
    linarith [pi_lt_d6]

/-- The bound that (i') and (ii) give at the size `r`; `x = 2 p r³ / (2π)²`. -/
theorem constC_ge_at' {K : ℝ → ℝ} {X v p r : ℝ} (hK : IsPotentialOn K X) (hi : AssumptionOne' K X)
    (_hv : 0 < v) (hp : 0 < p) (hr : 0 < r) (hii : HasSupergravityForm K X v p r)
    (hx : 4 / 3 ≤ 2 * p * r ^ 3 / (2 * π) ^ 2) :
    (1 - 4 / 3 / (2 * p * r ^ 3 / (2 * π) ^ 2)) / (v * r ^ 4 / (2 * π) ^ 6 *
      (2 - 4 / 3 / (2 * p * r ^ 3 / (2 * π) ^ 2)) ^ 2) / (16 * π ^ 3) ≤ constC K := by
  have hm := hK.moment_pos
  have hx0 : 0 < 2 * p * r ^ 3 / (2 * π) ^ 2 := by positivity
  have hq : metricPhi K X / moment K X = 4 / 3 / (2 * p * r ^ 3 / (2 * π) ^ 2) := by
    rw [hii.phi_eq]
    field_simp
  have hq1 : metricPhi K X ≤ moment K X := by
    rw [← div_le_one hm, hq, div_le_one hx0]
    exact hx
  have h := le_of_assumptionOne' hK hi hq1
  rw [hq, hii.moment_eq] at h
  rw [constC]
  exact div_le_div_of_nonneg_right h (by positivity)

/-! ### The regularised volume of the fibre -/

/-- The number `p`: minus the regularised volume of the fibre, for `r = 1`. -/
def fibreP : ℝ := π * (1 / 3 - ∫ s in Ioi (1 : ℝ), s ^ 2 * (√(1 - s⁻¹ ^ 4) - 1))

private theorem inv_pow_four_mem {s : ℝ} (hs : 1 ≤ s) : 0 < s⁻¹ ^ 4 ∧ s⁻¹ ^ 4 ≤ 1 := by
  have h0 : 0 < s := one_pos.trans_le hs
  exact ⟨by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hs)⟩

private theorem abs_sqrt_sub_one_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : |√(1 - t) - 1| ≤ t := by
  have h2 : 0 ≤ √(1 - t) := sqrt_nonneg _
  have h3 : √(1 - t) ^ 2 = 1 - t := sq_sqrt (by linarith)
  have h4 : √(1 - t) ≤ 1 := sqrt_le_one.2 (by linarith)
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  nlinarith

private theorem integrableOn_fibre :
    IntegrableOn (fun s : ℝ => s ^ 2 * (√(1 - s⁻¹ ^ 4) - 1)) (Ioi 1) := by
  refine integrableOn_Ioi_one_inv_sq_div_sqrt.mono' (by fun_prop)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_))
  have hs1 : 1 < s := hs
  have h0 : 0 < s := one_pos.trans hs1
  have h1 := inv_pow_four_mem hs1.le
  have h2 : s⁻¹ ^ 4 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hs1) (by norm_num)
  have h3 : 0 < √(1 - s⁻¹ ^ 4) := sqrt_pos.2 (by linarith)
  have h4 : √(1 - s⁻¹ ^ 4) ≤ 1 := sqrt_le_one.2 (by linarith)
  rw [norm_mul, norm_of_nonneg (by positivity), Real.norm_eq_abs]
  calc s ^ 2 * |√(1 - s⁻¹ ^ 4) - 1| ≤ s ^ 2 * s⁻¹ ^ 4 := by
        gcongr
        exact abs_sqrt_sub_one_le h1.1.le h1.2
    _ = s⁻¹ ^ 2 := by field_simp
    _ ≤ s⁻¹ ^ 2 / √(1 - s⁻¹ ^ 4) := le_div_self (by positivity) h3 h4

/-- The volume of the part of the fibre up to the radius `R` is `π ∫ s² √(1 - s⁻⁴)`. -/
theorem tendsto_fibreP :
    Tendsto (fun R : ℝ => π * (∫ s in (1 : ℝ)..R, s ^ 2 * √(1 - s⁻¹ ^ 4)) - π * R ^ 3 / 3)
      atTop (𝓝 (-fibreP)) := by
  have h := intervalIntegral_tendsto_integral_Ioi 1 integrableOn_fibre tendsto_id
  have h1 := (h.sub_const (1 / 3)).const_mul π
  rw [show π * ((∫ s in Ioi (1 : ℝ), s ^ 2 * (√(1 - s⁻¹ ^ 4) - 1)) - 1 / 3) = -fibreP by
    rw [fibreP]; ring] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have h2 : IntervalIntegrable (fun s : ℝ => s ^ 2 * (√(1 - s⁻¹ ^ 4) - 1)) volume 1 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2
      (integrableOn_fibre.mono_set Ioc_subset_Ioi_self)
  have h3 : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 1 R :=
    (continuous_pow 2).intervalIntegrable _ _
  have h4 : ∫ s in (1 : ℝ)..R, s ^ 2 * √(1 - s⁻¹ ^ 4) =
      (∫ s in (1 : ℝ)..R, s ^ 2 * (√(1 - s⁻¹ ^ 4) - 1)) + ∫ s in (1 : ℝ)..R, s ^ 2 := by
    rw [← intervalIntegral.integral_add h2 h3]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  rw [h4, integral_pow]
  simp only [id_eq]
  ring

private theorem hasDerivAt_primitive {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun s : ℝ => s ^ 3 / 3 * (√(1 - s⁻¹ ^ 4) - 1))
      (s ^ 2 * (√(1 - s⁻¹ ^ 4) - 1) + 2 / 3 * (s⁻¹ ^ 2 / √(1 - s⁻¹ ^ 4))) s := by
  have h0 : 0 < s := one_pos.trans hs
  have h2 : s⁻¹ ^ 4 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hs) (by norm_num)
  have h3 : 0 < 1 - s⁻¹ ^ 4 := by linarith
  have h4 : 0 < √(1 - s⁻¹ ^ 4) := sqrt_pos.2 h3
  have d1 := (((hasDerivAt_inv h0.ne').pow 4).const_sub 1).sqrt h3.ne'
  have d2 := ((hasDerivAt_pow 3 s).div_const 3).mul (d1.sub_const 1)
  refine d2.congr_deriv ?_
  have e : ((fun x : ℝ => x⁻¹) ^ 4) s = s⁻¹ ^ 4 := rfl
  rw [e]
  generalize √(1 - s⁻¹ ^ 4) = q at h4 ⊢
  push_cast
  field_simp
  ring

/-- `p = π^{3/2} Γ(1/4) / (6 Γ(3/4))`. -/
theorem fibreP_eq_gamma :
    fibreP = π ^ (3 / 2 : ℝ) / 6 * Real.Gamma (1 / 4) / Real.Gamma (3 / 4) := by
  have hc : ContinuousWithinAt (fun s : ℝ => s ^ 3 / 3 * (√(1 - s⁻¹ ^ 4) - 1)) (Ici 1) 1 := by
    have h : ContinuousAt (fun s : ℝ => s⁻¹) 1 := continuousAt_inv₀ one_ne_zero
    exact (((continuousAt_id.pow 3).div_const 3).mul
      ((((h.pow 4).const_sub 1).sqrt).sub_const 1)).continuousWithinAt
  have hl : Tendsto (fun s : ℝ => s ^ 3 / 3 * (√(1 - s⁻¹ ^ 4) - 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_ge_atTop 1] with s hs
    have h0 : 0 < s := one_pos.trans_le hs
    have h1 := inv_pow_four_mem hs
    rw [norm_mul, norm_of_nonneg (by positivity), Real.norm_eq_abs]
    calc s ^ 3 / 3 * |√(1 - s⁻¹ ^ 4) - 1| ≤ s ^ 3 / 3 * s⁻¹ ^ 4 := by
          gcongr
          exact abs_sqrt_sub_one_le h1.1.le h1.2
      _ = s⁻¹ / 3 := by field_simp
      _ ≤ s⁻¹ := div_le_self (by positivity) (by norm_num)
  have hi2 := integrableOn_Ioi_one_inv_sq_div_sqrt.const_mul (2 / 3)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc (fun s hs => hasDerivAt_primitive hs)
    (integrableOn_fibre.add hi2) hl
  rw [integral_add integrableOn_fibre hi2, integral_const_mul,
    integral_Ioi_one_inv_sq_div_sqrt] at h
  norm_num at h
  have h0 : Real.Gamma (3 / 4) ≠ 0 := (Gamma_pos_of_pos (by norm_num)).ne'
  have h1 : π ^ (3 / 2 : ℝ) = π * √π := by
    rw [sqrt_eq_rpow, ← rpow_one_add' pi_pos.le (by norm_num)]
    norm_num
  have h2 : ∫ s in Ioi (1 : ℝ), s ^ 2 * (√(1 - s⁻¹ ^ 4) - 1) =
      1 / 3 - 2 / 3 * (√π * Real.Gamma (1 / 4) / (4 * Real.Gamma (3 / 4))) := by
    norm_num
    linarith
  rw [fibreP, h1, h2]
  field_simp
  ring

/-- `Γ(1/4) / Γ(3/4)` by eight steps of the functional equation. -/
private theorem gamma_quotient_eq : Real.Gamma (1 / 4) / Real.Gamma (3 / 4) =
    (3 * 7 * 11 * 15 * 19 * 23 * 27 * 31) / (1 * 5 * 9 * 13 * 17 * 21 * 25 * 29) *
      (Real.Gamma (8 + 1 / 4) / Real.Gamma (8 + 3 / 4)) := by
  have step : ∀ x : ℝ, 0 < x + 1 / 4 → Real.Gamma (x + 1 / 4) / Real.Gamma (x + 3 / 4) =
      (4 * x + 3) / (4 * x + 1) *
        (Real.Gamma (x + 1 + 1 / 4) / Real.Gamma (x + 1 + 3 / 4)) := by
    intro x hx
    rw [Gamma_div_Gamma_add_one hx]
    have h1 : 0 < 4 * x + 1 := by linarith
    have h2 : 0 < x + 3 / 4 := by linarith
    have h3 : (4 * x + 3) / (4 * x + 1) * ((x + 1 / 4) / (x + 3 / 4)) = 1 := by
      rw [div_mul_div_comm, div_eq_one_iff_eq (by positivity)]
      ring
    rw [← mul_assoc, h3, one_mul]
  have h0 := step 0 (by norm_num)
  have h1 := step 1 (by norm_num)
  have h2 := step 2 (by norm_num)
  have h3 := step 3 (by norm_num)
  have h4 := step 4 (by norm_num)
  have h5 := step 5 (by norm_num)
  have h6 := step 6 (by norm_num)
  have h7 := step 7 (by norm_num)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  ring

/-- `p = 2.745...`. -/
theorem fibreP_bounds : fibreP ∈ Ioo (2.7445 : ℝ) 2.75 := by
  have h0 : 0 < Real.Gamma (1 / 4) / Real.Gamma (3 / 4) :=
    div_pos (Gamma_pos_of_pos (by norm_num)) (Gamma_pos_of_pos (by norm_num))
  have h1 := sq_Gamma_div_Gamma_le (x := 8) (by norm_num)
  have h2 := le_sq_Gamma_div_Gamma (x := 8) (by norm_num)
  have e : fibreP ^ 2 = π ^ 3 / 36 * (Real.Gamma (1 / 4) / Real.Gamma (3 / 4)) ^ 2 := by
    have h3 : (π ^ (3 / 2 : ℝ)) ^ 2 = π ^ 3 := by
      rw [← rpow_natCast, ← rpow_mul pi_pos.le, ← rpow_natCast]
      norm_num
    rw [fibreP_eq_gamma, mul_div_assoc, mul_pow, div_pow, h3]
    norm_num
  have hp : 0 < fibreP := by
    rw [fibreP_eq_gamma, mul_div_assoc]
    positivity
  rw [gamma_quotient_eq, mul_pow] at e
  generalize (Real.Gamma (8 + 1 / 4) / Real.Gamma (8 + 3 / 4)) ^ 2 = t at h1 h2 e
  have h3 : (3.141592 : ℝ) ^ 3 < π ^ 3 := by gcongr; exact pi_gt_d6
  have h4 : π ^ 3 < (3.141593 : ℝ) ^ 3 := by gcongr; exact pi_lt_d6
  norm_num at h1 h2 h3 h4 e
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 hp.le ?_
    rw [e]
    have h5 := mul_le_mul h3.le h2 (by norm_num) (by positivity)
    norm_num at h5 ⊢
    linarith
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [e]
    have h5 := mul_le_mul h4.le h1 (by linarith) (by norm_num)
    norm_num at h5 ⊢
    linarith

/-- The third power of `y^{4/3} 2^{5/3} π^{1/3} p^{4/3}`. -/
private theorem pow_three_eq {y p : ℝ} (hy : 0 < y) (hp : 0 < p) :
    (y ^ (4 / 3 : ℝ) * 2 ^ (5 / 3 : ℝ) * π ^ (1 / 3 : ℝ) * p ^ (4 / 3 : ℝ)) ^ 3 =
      y ^ 4 * 32 * π * p ^ 4 := by
  rw [mul_pow, mul_pow, mul_pow, ← rpow_natCast (y ^ (4 / 3 : ℝ)),
    ← rpow_natCast ((2 : ℝ) ^ (5 / 3 : ℝ)), ← rpow_natCast (π ^ (1 / 3 : ℝ)),
    ← rpow_natCast (p ^ (4 / 3 : ℝ)), ← rpow_mul hy.le, ← rpow_mul (by norm_num),
    ← rpow_mul pi_pos.le, ← rpow_mul hp.le, ← rpow_natCast y 4, ← rpow_natCast p 4]
  norm_num

/-- `c π² < y^{4/3} 2^{5/3} π^{1/3} p^{4/3}` from the third powers. -/
private theorem mul_pi_sq_lt {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y)
    (h : (c * 9.869608) ^ 3 < y ^ 4 * 32 * 3.141592 * 2.7445 ^ 4) :
    c * π ^ 2 < y ^ (4 / 3 : ℝ) * 2 ^ (5 / 3 : ℝ) * π ^ (1 / 3 : ℝ) * fibreP ^ (4 / 3 : ℝ) := by
  have hp := fibreP_bounds.1
  have hp0 : 0 < fibreP := lt_trans (by norm_num) hp
  have h1 : π ^ 2 ≤ 9.869608 := by nlinarith [pi_gt_d6, pi_lt_d6]
  refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
  rw [pow_three_eq hy hp0]
  calc (c * π ^ 2) ^ 3 ≤ (c * 9.869608) ^ 3 := by gcongr
    _ < _ := h
    _ ≤ y ^ 4 * 32 * π * fibreP ^ 4 := by
      have := pi_gt_d6.le
      gcongr

/-- **The cone on `ℂP³`**, `v = 2π²/3`: `C > 0.188`. -/
theorem constC_cone_CP3 {K : ℝ → ℝ} {X r : ℝ} (hK : IsPotentialOn K X) (hi : AssumptionOne K X)
    (hr : 0 < r) (hii : HasSupergravityForm K X (2 * π ^ 2 / 3) fibreP r)
    (hx : 2 * fibreP * r ^ 3 / (2 * π) ^ 2 = 7 / 3) : 0.188 < constC K := by
  have hp : 0 < fibreP := lt_trans (by norm_num) fibreP_bounds.1
  refine lt_of_lt_of_le ?_ (constC_ge hK hi (by positivity) hp hr hii hx)
  have h := mul_pi_sq_lt (c := 0.188 * (28 / 9)) (y := 3 / 7) (by norm_num) (by norm_num)
    (by norm_num)
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
  linarith

/-- **The cone on `SU(3)/U(1)²`**, `v = π²/2`: `C > 0.25`. -/
theorem constC_cone_flag {K : ℝ → ℝ} {X r : ℝ} (hK : IsPotentialOn K X) (hi : AssumptionOne K X)
    (hr : 0 < r) (hii : HasSupergravityForm K X (π ^ 2 / 2) fibreP r)
    (hx : 2 * fibreP * r ^ 3 / (2 * π) ^ 2 = 7 / 3) : 0.25 < constC K := by
  have hp : 0 < fibreP := lt_trans (by norm_num) fibreP_bounds.1
  refine lt_of_lt_of_le ?_ (constC_ge hK hi (by positivity) hp hr hii hx)
  have h := mul_pi_sq_lt (c := 0.25 * (7 / 3)) (y := 3 / 7) (by norm_num) (by norm_num)
    (by norm_num)
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
  linarith

/-- The bounds with (i'), at the point `x = 15/8`: `0.102` for the cone on `ℂP³` and `0.136` for the
cone on `SU(3)/U(1)²`. -/
theorem constC_cones' {K : ℝ → ℝ} {X v r : ℝ} (hK : IsPotentialOn K X) (hi : AssumptionOne' K X)
    (hr : 0 < r) (hii : HasSupergravityForm K X v fibreP r)
    (hx : 2 * fibreP * r ^ 3 / (2 * π) ^ 2 = 15 / 8) :
    (v = 2 * π ^ 2 / 3 → 0.102 < constC K) ∧ (v = π ^ 2 / 2 → 0.136 < constC K) := by
  have hp : 0 < fibreP := lt_trans (by norm_num) fibreP_bounds.1
  have key : 0 < v → 585 / 6728 * ((8 / 15 : ℝ) ^ (4 / 3 : ℝ) * 2 ^ (5 / 3 : ℝ) *
      π ^ (1 / 3 : ℝ) * fibreP ^ (4 / 3 : ℝ)) / v ≤ constC K := by
    intro hv
    have h := constC_ge_at' hK hi hv hp hr hii (by rw [hx]; norm_num)
    have e := pow_four_mul hp hr (by norm_num) hx
    rw [show (1 : ℝ) / (15 / 8) = 8 / 15 by norm_num] at e
    rw [hx] at h
    refine le_trans (le_of_eq ?_) h
    set E := (8 / 15 : ℝ) ^ (4 / 3 : ℝ) * 2 ^ (5 / 3 : ℝ) * π ^ (1 / 3 : ℝ) *
      fibreP ^ (4 / 3 : ℝ)
    have h1 : E = 8 * π ^ 3 / r ^ 4 := by
      rw [eq_div_iff (by positivity), ← e]
      ring
    rw [h1]
    field_simp
    norm_num
  constructor
  · intro hv
    refine lt_of_lt_of_le ?_ (key (by rw [hv]; positivity))
    have h := mul_pi_sq_lt (c := 0.102 * (2 / 3) * (6728 / 585)) (y := 8 / 15) (by norm_num)
      (by norm_num) (by norm_num)
    rw [hv, lt_div_iff₀ (by positivity)]
    linarith
  · intro hv
    refine lt_of_lt_of_le ?_ (key (by rw [hv]; positivity))
    have h := mul_pi_sq_lt (c := 0.136 * (1 / 2) * (6728 / 585)) (y := 8 / 15) (by norm_num)
      (by norm_num) (by norm_num)
    rw [hv, lt_div_iff₀ (by positivity)]
    linarith

/-! ### Examples -/

section Example

variable {c : ℝ}

/-- The potential `c ln(1 + X/c)`, with `κ = 1/c`. -/
private def logPotential (c Y : ℝ) : ℝ := c * log (1 + Y / c)

private theorem one_add_pos (hc : 0 < c) {Y : ℝ} (hY : Y ∈ Ioi (-c)) :
    0 < c + Y ∧ 0 < 1 + Y / c := by
  have h : -c < Y := hY
  have h1 : 0 < c + Y := by linarith
  refine ⟨h1, ?_⟩
  rw [show 1 + Y / c = (c + Y) / c by field_simp]
  positivity

private theorem mem_of_nonneg (hc : 0 < c) {Y : ℝ} (hY : 0 ≤ Y) : Y ∈ Ioi (-c) :=
  (neg_neg_of_pos hc).trans_le hY

private theorem deriv_log (hc : 0 < c) : ∀ Y ∈ Ioi (-c),
    HasDerivAt (logPotential c) (c / (c + Y)) Y := fun Y hY => by
  obtain ⟨h1, h2⟩ := one_add_pos hc hY
  refine ((((hasDerivAt_id Y).div_const c).const_add 1).log h2.ne' |>.const_mul c).congr_deriv ?_
  simp only [id_eq]
  rw [show 1 + Y / c = (c + Y) / c by field_simp]
  field_simp

/-- A derivative on `(-c, ∞)` from a formula on `(-c, ∞)`. -/
private theorem deriv_of_formula {F f g : ℝ → ℝ} (hF : ∀ Y ∈ Ioi (-c), F Y = f Y)
    (hf : ∀ Y ∈ Ioi (-c), HasDerivAt f (g Y) Y) : ∀ Y ∈ Ioi (-c), HasDerivAt F (g Y) Y :=
  fun Y hY => (hf Y hY).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hY) hF)

private theorem deriv_deriv_log (hc : 0 < c) : ∀ Y ∈ Ioi (-c),
    HasDerivAt (deriv (logPotential c)) (-c / (c + Y) ^ 2) Y := by
  refine deriv_of_formula (fun Y hY => (deriv_log hc Y hY).deriv) fun Y hY => ?_
  have h1 := (one_add_pos hc hY).1
  refine ((hasDerivAt_const Y c).div ((hasDerivAt_id Y).const_add c) h1.ne').congr_deriv ?_
  simp

private theorem moment_log (hc : 0 < c) : ∀ Y ∈ Ioi (-c),
    moment (logPotential c) Y = c * Y / (c + Y) := fun Y hY => by
  rw [moment, (deriv_log hc Y hY).deriv]
  ring

private theorem deriv_moment_log (hc : 0 < c) : ∀ Y ∈ Ioi (-c),
    HasDerivAt (moment (logPotential c)) (c ^ 2 / (c + Y) ^ 2) Y := by
  refine deriv_of_formula (moment_log hc) fun Y hY => ?_
  have h1 := (one_add_pos hc hY).1
  refine (((hasDerivAt_id Y).const_mul c).div ((hasDerivAt_id Y).const_add c) h1.ne').congr_deriv ?_
  simp only [id_eq]
  ring

private theorem metricPhi_log (hc : 0 < c) : ∀ Y ∈ Ioi (-c),
    metricPhi (logPotential c) Y = c ^ 2 * Y / (c + Y) ^ 2 := fun Y hY => by
  rw [metricPhi, (deriv_moment_log hc Y hY).deriv]
  ring

private theorem deriv_metricPhi_log (hc : 0 < c) : ∀ Y ∈ Ioi (-c),
    HasDerivAt (metricPhi (logPotential c)) (c ^ 2 * (c - Y) / (c + Y) ^ 3) Y := by
  refine deriv_of_formula (metricPhi_log hc) fun Y hY => ?_
  have h1 := (one_add_pos hc hY).1
  refine (((hasDerivAt_id Y).const_mul (c ^ 2)).div (((hasDerivAt_id Y).const_add c).pow 2)
    (pow_pos h1 2).ne').congr_deriv ?_
  simp only [id_eq, Pi.pow_apply]
  push_cast
  field_simp
  ring

private theorem coupling_log (hc : 0 < c) : ∀ Y ∈ Ioi (-c),
    coupling (logPotential c) Y = 1 / c := fun Y hY => by
  have h1 := (one_add_pos hc hY).1
  have h : HasDerivAt (fun Y => deriv (metricPhi (logPotential c)) Y /
      deriv (moment (logPotential c)) Y) (-(2 * c) / (c + Y) ^ 2) Y := by
    refine deriv_of_formula (c := c) (f := fun Y => (c - Y) / (c + Y))
      (g := fun Y => -(2 * c) / (c + Y) ^ 2) (fun Z hZ => ?_)
      (fun Z hZ => ?_) Y hY
    · have h2 := (one_add_pos hc hZ).1
      rw [(deriv_metricPhi_log hc Z hZ).deriv, (deriv_moment_log hc Z hZ).deriv]
      field_simp
    · have h2 := (one_add_pos hc hZ).1
      refine (((hasDerivAt_id Z).const_sub c).div ((hasDerivAt_id Z).const_add c)
        h2.ne').congr_deriv ?_
      simp only [id_eq]
      ring
  rw [coupling, h.deriv, (deriv_moment_log hc Y hY).deriv]
  field_simp

private theorem isPotentialOn_log (hc : 0 < c) {X : ℝ} (hX : 0 < X) :
    IsPotentialOn (logPotential c) X where
  pos := hX
  smooth := by
    refine ⟨Ioi (-c), isOpen_Ioi, fun Y hY => mem_of_nonneg hc hY.1, ?_⟩
    have h : ContDiffOn ℝ 4 (fun Y => 1 + Y / c) (Ioi (-c)) := by fun_prop
    exact contDiffOn_const.mul (h.log fun Y hY => (one_add_pos hc hY).2.ne')
  deriv_zero := by
    have h : (0 : ℝ) ∈ Ioi (-c) := mem_of_nonneg hc le_rfl
    rw [(deriv_log hc 0 h).deriv, add_zero, div_self hc.ne']
  metric_pos := fun Y hY => by
    have h : Y ∈ Ioi (-c) := mem_of_nonneg hc hY.1
    have h1 := (one_add_pos hc h).1
    rw [(deriv_moment_log hc Y h).deriv]
    positivity

private theorem assumptionOne_log (hc : 0 < c) (X : ℝ) : AssumptionOne (logPotential c) X :=
  fun Y hY => by
    rw [coupling_log hc Y (mem_of_nonneg hc hY.1), coupling_log hc 0 (mem_of_nonneg hc le_rfl)]

end Example

/-- An example for (i), (i') and the positive metric: `K = ln(1 + X)` has `φ = μ - μ²`, `κ = 1`. -/
theorem example_log (X : ℝ) (hX : 0 < X) :
    IsPotentialOn (fun Y => log (1 + Y)) X ∧ AssumptionOne (fun Y => log (1 + Y)) X ∧
      AssumptionOne' (fun Y => log (1 + Y)) X ∧
      ∀ Y ∈ Icc 0 X, coupling (fun Y => log (1 + Y)) Y = 1 := by
  have e : (fun Y => log (1 + Y)) = logPotential 1 := by
    ext Y
    simp [logPotential]
  have h1 := isPotentialOn_log one_pos hX
  have h2 : ∀ Y ∈ Icc 0 X, coupling (logPotential 1) Y = 1 := fun Y hY => by
    rw [coupling_log one_pos Y (mem_of_nonneg one_pos hY.1), div_one]
  rw [e]
  exact ⟨h1, assumptionOne_log one_pos X, (assumptionOne_log one_pos X).assumptionOne' h1
    fun Y hY => by rw [h2 Y hY]; exact zero_le_one, h2⟩

/-- **An example for all hypotheses of the conditional bounds**, for every cone and every `x > 4/3`:
there is a potential with (i) and (i') which has the supergravity form with
`2 p r³ / (2π)² = x`. -/
theorem exists_conditional_at {v p x : ℝ} (hv : 0 < v) (hp : 0 < p) (hx : 4 / 3 < x) :
    ∃ (K : ℝ → ℝ) (X r : ℝ), IsPotentialOn K X ∧ AssumptionOne K X ∧ AssumptionOne' K X ∧ 0 < r ∧
      HasSupergravityForm K X v p r ∧ 2 * p * r ^ 3 / (2 * π) ^ 2 = x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < 3 * x - 4 := by linarith
  obtain ⟨r, hr, hr3⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 3 = x * (2 * π) ^ 2 / (2 * p) :=
    ⟨(x * (2 * π) ^ 2 / (2 * p)) ^ (1 / 3 : ℝ), by positivity, by
      rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num⟩
  have hxr : 2 * p * r ^ 3 / (2 * π) ^ 2 = x := by
    rw [hr3]
    field_simp
  have hm : 0 < v * r ^ 4 / (2 * π) ^ 6 := by positivity
  obtain ⟨m, hmdef⟩ : ∃ m, m = v * r ^ 4 / (2 * π) ^ 6 := ⟨_, rfl⟩
  rw [← hmdef] at hm
  have hc : 0 < 3 * x * m / (3 * x - 4) := by positivity
  have hX : 0 < 3 / 4 * x * m := by positivity
  have hXc := mem_of_nonneg hc hX.le
  have h0 : 3 * x * m / (3 * x - 4) + 3 / 4 * x * m = 9 * x ^ 2 * m / (4 * (3 * x - 4)) := by
    field_simp
    ring
  have h1 : moment (logPotential (3 * x * m / (3 * x - 4))) (3 / 4 * x * m) = m := by
    rw [moment_log hc _ hXc, h0]
    field_simp
    norm_num
  have hpot := isPotentialOn_log hc hX
  have hi := assumptionOne_log hc (3 / 4 * x * m)
  refine ⟨_, _, r, hpot, hi, hi.assumptionOne' hpot fun Y hY => ?_, hr,
    ⟨h1.trans hmdef, ?_⟩, hxr⟩
  · rw [coupling_log hc Y (mem_of_nonneg hc hY.1)]
    positivity
  · rw [h1, hxr, metricPhi_log hc _ hXc, h0]
    field_simp
    norm_num

/-- **An example for all hypotheses of the conditional bound**, for every cone: there is a potential
with (i) which has the supergravity form at the point `x = 7/3`. -/
theorem exists_conditional {v p : ℝ} (hv : 0 < v) (hp : 0 < p) :
    ∃ (K : ℝ → ℝ) (X r : ℝ), IsPotentialOn K X ∧ AssumptionOne K X ∧ 0 < r ∧
      HasSupergravityForm K X v p r ∧ 2 * p * r ^ 3 / (2 * π) ^ 2 = 7 / 3 := by
  obtain ⟨K, X, r, h1, h2, -, h3, h4, h5⟩ :=
    exists_conditional_at hv hp (x := 7 / 3) (by norm_num)
  exact ⟨K, X, r, h1, h2, h3, h4, h5⟩

/-- Without a positive metric on the whole segment the weaker bound is false:
`K = X - X²/2 + (13/150) X³` at `X = 19/10`. -/
theorem weak_bound_needs_metric : ∃ (K : ℝ → ℝ) (X : ℝ), 0 < X ∧ ContDiff ℝ ⊤ K ∧ deriv K 0 = 1 ∧
    AssumptionOne' K X ∧ 0 < moment K X ∧ 0 < metricPhi K X ∧ metricPhi K X ≤ moment K X ∧
      -deriv (deriv K) 0 < (1 - metricPhi K X / moment K X) /
        (moment K X * (2 - metricPhi K X / moment K X) ^ 2) := by
  have h1 : deriv (fun X : ℝ => X - X ^ 2 / 2 + 13 / 150 * X ^ 3) =
      fun X => 1 - X + 13 / 50 * X ^ 2 := by
    ext X
    refine (((hasDerivAt_id X).sub ((hasDerivAt_pow 2 X).div_const 2)).add
      ((hasDerivAt_pow 3 X).const_mul (13 / 150))).deriv.trans ?_
    push_cast
    ring
  have h2 : deriv (fun X : ℝ => 1 - X + 13 / 50 * X ^ 2) = fun X => -1 + 13 / 25 * X := by
    ext X
    refine (((hasDerivAt_id X).const_sub 1).add
      ((hasDerivAt_pow 2 X).const_mul (13 / 50))).deriv.trans ?_
    push_cast
    ring
  have h3 : moment (fun X : ℝ => X - X ^ 2 / 2 + 13 / 150 * X ^ 3) =
      fun X => X * (1 - X + 13 / 50 * X ^ 2) := by
    ext X
    rw [moment, h1]
  have h4 : deriv (fun X : ℝ => X * (1 - X + 13 / 50 * X ^ 2)) =
      fun X => 1 - 2 * X + 39 / 50 * X ^ 2 := by
    ext X
    refine ((hasDerivAt_id X).mul (((hasDerivAt_id X).const_sub 1).add
      ((hasDerivAt_pow 2 X).const_mul (13 / 50)))).deriv.trans ?_
    simp only [id_eq, Pi.add_apply]
    push_cast
    ring
  have h5 : metricPhi (fun X : ℝ => X - X ^ 2 / 2 + 13 / 150 * X ^ 3) =
      fun X => X * (1 - 2 * X + 39 / 50 * X ^ 2) := by
    ext X
    rw [metricPhi, h3, h4]
  refine ⟨fun X => X - X ^ 2 / 2 + 13 / 150 * X ^ 3, 19 / 10, by norm_num, by fun_prop, ?_,
    fun Y hY => ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]
    norm_num
  · rw [h1, h2]
    linarith [hY.1]
  · rw [h3]
    norm_num
  · rw [h5]
    norm_num
  · rw [h3, h5]
    norm_num
  · rw [h1, h2, h3, h5]
    norm_num

end Proton
